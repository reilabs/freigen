//! The `Language` trait: what a language plugs into the core, mirroring
//! Lean's `Language` and `Language.Print` (`Freigen/Ast/Defs.lean`,
//! `Freigen/Ast/Print.lean`). Each kind of thing a language supplies is read
//! and printed through a trait on its own type, so types can be shared
//! between languages.
//!
//! Contexts, base types and operations are forms: a name followed by
//! parameters, such as `hint`, `field`, `(limb 64)` or `(rangeCheck 8)`. A form without parameters
//! prints as its name alone. Languages read forms with a [`Reader`] and print
//! them with a [`Writer`].
//!
//! Lean's primitives and operations are both operations here: things of the
//! language applied to variables, `(op fAdd v1 v2)`, `(op (rangeCheck 8) v3)`.

use std::convert::Infallible;
use std::fmt::{Debug, Display};
use std::str::FromStr;

use crate::error::{Error, Span};
use crate::sexp::{Node, Sexp};

/// A language: its contexts, base types and operations. Only their syntax:
/// the printed program carries every type, so the core needs no signatures.
/// Blocks are identified by position: Lean prints an operation's blocks in a
/// fixed order.
///
/// The language type itself is only a tag (usually a unit struct); the
/// bounds on it let the syntax tree derive its traits. A language without
/// base types uses [`Infallible`] for them.
pub trait Language: Clone + Debug + PartialEq + Eq {
    type Ctx: Syntax + Clone + Debug + PartialEq + Eq;
    type BaseTp: Syntax + Clone + Debug + PartialEq + Eq;
    /// Operations, applied to variables, with blocks: Lean's primitives and
    /// operations.
    type Op: OpSyntax<Self> + Clone + Debug + PartialEq + Eq;
}

/// Contexts and base types.
pub trait Syntax: Sized {
    fn parse(r: &mut Reader) -> Result<Self, Error>;
    fn print(&self, w: &mut Writer);
}

/// Operations, which belong to a context.
pub trait OpSyntax<L: Language>: Sized {
    /// An operation of context `ctx`.
    fn parse(ctx: &L::Ctx, r: &mut Reader) -> Result<Self, Error>;
    fn print(&self, ctx: &L::Ctx, w: &mut Writer);
}

/// No base types.
impl Syntax for Infallible {
    fn parse(r: &mut Reader) -> Result<Self, Error> {
        Err(r.unknown())
    }

    fn print(&self, _: &mut Writer) {
        match *self {}
    }
}

/// Reads a form, child by child. Errors point at the child that is wrong.
pub struct Reader<'a> {
    /// The whole expression, for `unknown`.
    whole: &'a Node,
    /// What is being read, for `unknown`: "type", "operation".
    what: &'static str,
    /// The context of an operation, for `unknown`.
    ctx: Option<&'a str>,
    items: &'a [Node],
    pos: usize,
}

impl<'a> Reader<'a> {
    pub(crate) fn new(whole: &'a Node, items: &'a [Node], what: &'static str, ctx: Option<&'a str>) -> Reader<'a> {
        Reader { whole, what, ctx, items, pos: 0 }
    }

    fn next(&mut self, what: &str) -> Result<&'a Node, Error> {
        let n = self.items.get(self.pos).ok_or_else(|| {
            let end = self.items.last().map_or(self.whole.span, |n| n.span);
            Error::at(end, None, format!("expected {what} after `{}`", self.whole.to_sexp()))
        })?;
        self.pos += 1;
        Ok(n)
    }

    /// The span of the last child read, or of the whole expression.
    fn span(&self) -> Span {
        self.pos.checked_sub(1).map_or(self.whole.span, |i| self.items[i].span)
    }

    /// The next child, an atom: usually the form's name.
    pub fn atom(&mut self) -> Result<&'a str, Error> {
        let n = self.next("an atom")?;
        n.atom().ok_or_else(|| Error::at(n.span, None, format!("expected an atom, found `{}`", n.to_sexp())))
    }

    /// The next child, a decimal number: a width, or a [`BigUint`](crate::BigUint).
    pub fn number<T: FromStr>(&mut self) -> Result<T, Error> {
        let n = self.next("a number")?;
        let a = n.atom().filter(|a| !a.is_empty() && a.bytes().all(|b| b.is_ascii_digit()));
        let a = a.ok_or_else(|| Error::at(n.span, None, format!("expected a number, found `{}`", n.to_sexp())))?;
        a.parse().map_err(|_| Error::at(n.span, None, format!("number `{a}` out of range")))
    }

    /// The next child, of any shape.
    pub fn sexp(&mut self) -> Result<Sexp, Error> {
        Ok(self.next("an expression")?.to_sexp())
    }

    /// Whether the next child is the atom `a`; if so, it is read.
    pub fn eat(&mut self, a: &str) -> bool {
        let yes = self.items.get(self.pos).and_then(Node::atom) == Some(a);
        self.pos += usize::from(yes);
        yes
    }

    /// The expression is not a form of the language.
    pub fn unknown(&self) -> Error {
        let ctx = self.ctx.map(|c| format!(" in context `{c}`")).unwrap_or_default();
        Error::at(self.whole.span, None, format!("unknown {} `{}`{ctx}", self.what, self.whole.to_sexp()))
    }

    /// Anything else wrong, at the last child read.
    pub fn fail(&self, msg: impl Into<String>) -> Error {
        Error::at(self.span(), None, msg)
    }
}

/// Builds a form, child by child.
#[derive(Default)]
pub struct Writer {
    items: Vec<Sexp>,
}

impl Writer {
    pub fn atom(&mut self, a: impl Into<String>) -> &mut Writer {
        self.items.push(Sexp::atom(a));
        self
    }

    /// A parameter printed as itself: a width, or a [`BigUint`](crate::BigUint).
    pub fn param(&mut self, p: impl Display) -> &mut Writer {
        self.atom(p.to_string())
    }

    pub fn sexp(&mut self, s: Sexp) -> &mut Writer {
        self.items.push(s);
        self
    }

    /// The form alone: its name if it has no parameters, else a list.
    pub(crate) fn into_form(self) -> Sexp {
        match <[Sexp; 1]>::try_from(self.items) {
            Ok([a]) => a,
            Err(xs) => Sexp::List(xs),
        }
    }
}

/// A context or base type as printed.
pub(crate) fn form<T: Syntax>(x: &T) -> Sexp {
    let mut w = Writer::default();
    x.print(&mut w);
    w.into_form()
}
