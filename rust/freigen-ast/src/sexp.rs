//! S-expressions: the reader, with source positions, and the printer, which
//! matches Lean's `Sexp.flat` and `Sexp.pretty` (`Freigen/Ast/Print.lean`)
//! byte for byte.

use std::fmt;

use crate::error::{Error, Span};

/// An S-expression, as the language hooks see and produce it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Sexp {
    Atom(String),
    List(Vec<Sexp>),
}

impl Sexp {
    pub fn atom(s: impl Into<String>) -> Sexp {
        Sexp::Atom(s.into())
    }

    pub fn list(xs: impl IntoIterator<Item = Sexp>) -> Sexp {
        Sexp::List(xs.into_iter().collect())
    }

    pub fn as_atom(&self) -> Option<&str> {
        match self {
            Sexp::Atom(a) => Some(a),
            Sexp::List(_) => None,
        }
    }

    pub fn as_list(&self) -> Option<&[Sexp]> {
        match self {
            Sexp::Atom(_) => None,
            Sexp::List(xs) => Some(xs),
        }
    }

    /// On one line, children separated by single spaces.
    pub fn flat(&self) -> String {
        let mut out = String::new();
        self.write_flat(&mut out);
        out
    }

    fn write_flat(&self, out: &mut String) {
        match self {
            Sexp::Atom(a) => out.push_str(a),
            Sexp::List(xs) => {
                out.push('(');
                for (i, x) in xs.iter().enumerate() {
                    if i > 0 {
                        out.push(' ');
                    }
                    x.write_flat(out);
                }
                out.push(')');
            }
        }
    }

    /// Print within `width` columns where possible. A list that does not fit
    /// keeps its head and its first `hang(head)` children on the first line
    /// (all of them when `hang` says nothing, none when the head is a list),
    /// and puts each remaining child on its own line, indented by two.
    pub fn pretty(&self, hang: &dyn Fn(&str) -> Option<usize>, width: usize) -> String {
        let mut out = String::new();
        self.write_pretty(0, hang, width, &mut out);
        out
    }

    fn write_pretty(&self, ind: usize, hang: &dyn Fn(&str) -> Option<usize>, width: usize, out: &mut String) {
        let f = self.flat();
        if ind + f.chars().count() <= width {
            out.push_str(&f);
            return;
        }
        let Sexp::List(xs) = self else {
            out.push_str(&f);
            return;
        };
        let Some((x, xs)) = xs.split_first() else {
            out.push_str("()");
            return;
        };
        let h = match x {
            Sexp::Atom(a) => hang(a).unwrap_or(xs.len()),
            Sexp::List(_) => 0,
        }
        .min(xs.len());
        let (lead, rest) = xs.split_at(h);
        out.push('(');
        x.write_flat(out);
        for c in lead {
            out.push(' ');
            c.write_flat(out);
        }
        for c in rest {
            out.push('\n');
            out.extend(std::iter::repeat_n(' ', ind + 2));
            c.write_pretty(ind + 2, hang, width, out);
        }
        out.push(')');
    }
}

impl fmt::Display for Sexp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.flat())
    }
}

/// A read S-expression with its position, used by the checker.
#[derive(Clone, Debug)]
pub(crate) struct Node {
    pub span: Span,
    pub kind: NodeKind,
}

#[derive(Clone, Debug)]
pub(crate) enum NodeKind {
    Atom(String),
    List(Vec<Node>),
}

impl Node {
    pub fn to_sexp(&self) -> Sexp {
        match &self.kind {
            NodeKind::Atom(a) => Sexp::Atom(a.clone()),
            NodeKind::List(xs) => Sexp::List(xs.iter().map(Node::to_sexp).collect()),
        }
    }

    pub fn atom(&self) -> Option<&str> {
        match &self.kind {
            NodeKind::Atom(a) => Some(a),
            NodeKind::List(_) => None,
        }
    }

    pub fn list(&self) -> Option<&[Node]> {
        match &self.kind {
            NodeKind::Atom(_) => None,
            NodeKind::List(xs) => Some(xs),
        }
    }

    /// The head atom of a list.
    pub fn head(&self) -> Option<&str> {
        self.list()?.first()?.atom()
    }
}

/// Read one S-expression. Whitespace separates atoms; `;` starts a comment
/// that runs to the end of the line. Comment lines before the expression
/// are returned too, without the `;` and one following space.
pub(crate) fn read(src: &str) -> Result<(Vec<String>, Node), Error> {
    let mut r = Reader { src, pos: 0, line: 1, col: 1, comments: Vec::new() };
    r.skip();
    let leading = std::mem::take(&mut r.comments);
    let node = r.node()?;
    r.skip();
    if r.pos < src.len() {
        return Err(Error::at(r.span(), None, "trailing input after the program"));
    }
    Ok((leading, node))
}

struct Reader<'a> {
    src: &'a str,
    pos: usize,
    line: u32,
    col: u32,
    comments: Vec<String>,
}

impl Reader<'_> {
    fn span(&self) -> Span {
        Span { line: self.line, col: self.col }
    }

    fn peek(&self) -> Option<char> {
        self.src[self.pos..].chars().next()
    }

    fn bump(&mut self) -> Option<char> {
        let c = self.peek()?;
        self.pos += c.len_utf8();
        if c == '\n' {
            self.line += 1;
            self.col = 1;
        } else {
            self.col += 1;
        }
        Some(c)
    }

    /// Skip whitespace and comments, collecting the comments.
    fn skip(&mut self) {
        while let Some(c) = self.peek() {
            if c == ';' {
                self.bump();
                let start = self.pos;
                while self.peek().is_some_and(|c| c != '\n') {
                    self.bump();
                }
                let text = &self.src[start..self.pos];
                self.comments.push(text.strip_prefix(' ').unwrap_or(text).trim_end().to_owned());
            } else if c.is_whitespace() {
                self.bump();
            } else {
                break;
            }
        }
    }

    fn node(&mut self) -> Result<Node, Error> {
        let span = self.span();
        match self.peek() {
            None => Err(Error::at(span, None, "unexpected end of input")),
            Some(')') => Err(Error::at(span, None, "unexpected `)`")),
            Some('(') => {
                self.bump();
                let mut xs = Vec::new();
                loop {
                    self.skip();
                    match self.peek() {
                        Some(')') => {
                            self.bump();
                            return Ok(Node { span, kind: NodeKind::List(xs) });
                        }
                        None => return Err(Error::at(span, None, "unclosed `(`")),
                        Some(_) => xs.push(self.node()?),
                    }
                }
            }
            Some(_) => {
                let start = self.pos;
                while self.peek().is_some_and(|c| !c.is_whitespace() && !"();".contains(c)) {
                    self.bump();
                }
                Ok(Node { span, kind: NodeKind::Atom(self.src[start..self.pos].to_owned()) })
            }
        }
    }
}
