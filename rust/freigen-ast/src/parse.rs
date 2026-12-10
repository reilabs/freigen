//! Reading a printed program (the grammar in `Freigen/Ast/Print.lean`) into
//! a [`Program`]. Every type is printed at its binder, so reading needs no
//! signatures. Input is assumed to be well formed, as Lean prints it: only
//! the shape of the text is checked, not scoping or types.

use std::collections::HashMap;

use crate::ast::*;
use crate::error::{Error, Span};
use crate::lang::{Language, OpSyntax, Reader, Syntax, form};
use crate::sexp::{Node, read};

/// Read a printed program.
pub fn parse<L: Language>(src: &str) -> Result<Program<L>, Error> {
    let (comments, node) = read(src)?;
    let mut p = Parser::<L> { vars: Vec::new(), ids: HashMap::new(), cur: None };
    let mut prog = p.program(&node)?;
    prog.header = Header { lines: comments };
    Ok(prog)
}

struct Parser<L: Language> {
    vars: Vec<VarInfo<L>>,
    /// Names are bound once, so they identify variables.
    ids: HashMap<String, VarId>,
    /// The variable being bound, for errors.
    cur: Option<String>,
}

type R<T> = Result<T, Error>;

impl<L: Language> Parser<L> {
    fn err(&self, span: Span, msg: impl Into<String>) -> Error {
        Error::at(span, self.cur.clone(), msg)
    }

    /// The children of `(head …)`.
    fn form<'n>(&self, n: &'n Node, head: &str) -> R<&'n [Node]> {
        match n.list() {
            Some(xs) if n.head() == Some(head) => Ok(&xs[1..]),
            _ => Err(self.err(n.span, format!("expected `({head} …)`, found `{}`", n.to_sexp()))),
        }
    }

    /// The children of `(head …)`, at least `k` of them.
    fn form_n<'n>(&self, n: &'n Node, head: &str, k: usize) -> R<&'n [Node]> {
        let xs = self.form(n, head)?;
        if xs.len() < k {
            return Err(self.err(n.span, format!("`{head}` needs {k} children, found {}", xs.len())));
        }
        Ok(xs)
    }

    fn atom<'n>(&self, n: &'n Node, what: &str) -> R<&'n str> {
        n.atom().ok_or_else(|| self.err(n.span, format!("expected {what}, found `{}`", n.to_sexp())))
    }

    fn number(&self, n: &Node) -> R<u32> {
        let a = self.atom(n, "a number")?;
        a.parse().map_err(|_| self.err(n.span, format!("expected a number, found `{a}`")))
    }

    // ---- variables ----

    /// Bind a variable, in reading order.
    fn bind(&mut self, n: &Node, tp: Tp<L>) -> R<VarId> {
        let name = self.atom(n, "a variable name")?;
        let v = VarId(self.vars.len() as u32);
        self.vars.push(VarInfo { name: name.to_owned(), tp });
        self.ids.insert(name.to_owned(), v);
        Ok(v)
    }

    fn var(&self, n: &Node) -> R<VarId> {
        let name = self.atom(n, "a variable")?;
        self.ids.get(name).copied().ok_or_else(|| self.err(n.span, format!("unknown variable `{name}`")))
    }

    fn vars(&self, ns: &[Node]) -> R<Vec<VarId>> {
        ns.iter().map(|n| self.var(n)).collect()
    }

    /// `(x tp)`
    fn param(&mut self, n: &Node) -> R<VarId> {
        match n.list() {
            Some([x, tp]) => {
                let tp = self.tp(tp)?;
                self.bind(x, tp)
            }
            _ => Err(self.err(n.span, format!("expected a parameter `(x tp)`, found `{}`", n.to_sexp()))),
        }
    }

    // ---- language forms ----

    /// Errors from the language, in the binding being read.
    fn located(&self, e: Error) -> Error {
        Error { var: self.cur.clone(), ..e }
    }

    /// A form of the language, `name` or `(name params…)`.
    fn lang_form<T>(
        &self,
        n: &Node,
        what: &'static str,
        ctx: Option<&str>,
        parse: impl FnOnce(&mut Reader) -> R<T>,
    ) -> R<T> {
        let items = n.list().unwrap_or(std::slice::from_ref(n));
        parse(&mut Reader::new(n, items, what, ctx)).map_err(|e| self.located(e))
    }

    fn ctx(&self, n: &Node) -> R<L::Ctx> {
        self.lang_form(n, "context", None, L::Ctx::parse)
    }

    // ---- types and values ----

    fn tp(&self, n: &Node) -> R<Tp<L>> {
        match n.atom() {
            Some("bool") => return Ok(Tp::Bool),
            Some("unit") => return Ok(Tp::Unit),
            _ => {}
        }
        if let Some(xs) = n.list() {
            match (n.head(), &xs[1..]) {
                (Some("int"), [w]) => return Ok(Tp::Int(self.number(w)?)),
                (Some("array"), [a]) => return Ok(Tp::array(self.tp(a)?)),
                (Some("vec"), [len, a]) => return Ok(Tp::vec(self.number(len)?, self.tp(a)?)),
                (Some("prod"), [a, b]) => return Ok(Tp::prod(self.tp(a)?, self.tp(b)?)),
                (Some("sum"), ts) => return Ok(Tp::Sum(ts.iter().map(|t| self.tp(t)).collect::<R<_>>()?)),
                (Some("fn"), [a, b]) => return Ok(Tp::func(self.tp(a)?, self.tp(b)?)),
                _ => {}
            }
        }
        self.lang_form(n, "type", None, L::BaseTp::parse).map(Tp::Base)
    }

    fn val(&self, n: &Node) -> R<Val> {
        let vals = |xs: &[Node]| xs.iter().map(|x| self.val(x)).collect::<R<Vec<_>>>();
        match (&n.atom(), n.list()) {
            (Some("true"), _) => Ok(Val::Bool(true)),
            (Some("false"), _) => Ok(Val::Bool(false)),
            (Some(a), _) => a.parse().map(Val::Int).map_err(|_| self.err(n.span, format!("bad literal `{a}`"))),
            (_, Some([])) => Ok(Val::Unit),
            (_, Some([_, xs @ ..])) => match n.head() {
                Some("array") => Ok(Val::Array(vals(xs)?)),
                Some("vec") => Ok(Val::Vec(vals(xs)?)),
                Some("pair") if xs.len() == 2 => {
                    Ok(Val::Pair(Box::new(self.val(&xs[0])?), Box::new(self.val(&xs[1])?)))
                }
                Some("inj") if xs.len() == 2 => Ok(Val::Inj(self.number(&xs[0])?, Box::new(self.val(&xs[1])?))),
                _ => Err(self.err(n.span, format!("bad literal `{}`", n.to_sexp()))),
            },
            _ => unreachable!("a node is an atom or a list"),
        }
    }

    // ---- programs ----

    fn program(&mut self, n: &Node) -> R<Program<L>> {
        let xs = self.form(n, "program")?;
        let Some((main, defs)) = xs.split_last() else {
            return Err(self.err(n.span, "a program needs a `main`"));
        };
        let defines = defs.iter().map(|d| self.define(d)).collect::<R<_>>()?;
        let main = self.main(main)?;
        Ok(Program {
            header: Header::default(),
            vars: VarTable { vars: std::mem::take(&mut self.vars) },
            defines,
            main,
        })
    }

    /// `(define f ctx (x tp) out stmts…)`
    fn define(&mut self, n: &Node) -> R<Define<L>> {
        let xs = self.form_n(n, "define", 5)?;
        self.cur = xs[0].atom().map(str::to_owned);
        let ctx = self.ctx(&xs[1])?;
        // Bound in reading order: `f`, then the parameter.
        let f = self.bind(&xs[0], Tp::Unit)?;
        let param = self.param(&xs[2])?;
        let out = self.tp(&xs[3])?;
        self.vars[f.0 as usize].tp = Tp::func(self.vars[param.0 as usize].tp.clone(), out.clone());
        let body = self.stmts(n, &xs[4..], &ctx)?;
        self.cur = None;
        Ok(Define { var: f, ctx, param, out, body, span: n.span })
    }

    /// `(main ctx (x tp) out stmts…)`
    fn main(&mut self, n: &Node) -> R<Main<L>> {
        let xs = self.form_n(n, "main", 4)?;
        let ctx = self.ctx(&xs[0])?;
        let param = self.param(&xs[1])?;
        let out = self.tp(&xs[2])?;
        let body = self.stmts(n, &xs[3..], &ctx)?;
        Ok(Main { ctx, param, out, body, span: n.span })
    }

    /// `(let x tp rhs)… (ret x)`
    fn stmts(&mut self, parent: &Node, ns: &[Node], ctx: &L::Ctx) -> R<Stmts<L>> {
        let Some((ret, lets)) = ns.split_last() else {
            return Err(self.err(parent.span, "missing `(ret x)`"));
        };
        let lets = lets.iter().map(|l| self.let_(l, ctx)).collect::<R<Vec<_>>>()?;
        let ret = match self.form(ret, "ret")? {
            [x] => self.var(x)?,
            _ => return Err(self.err(ret.span, "expected `(ret x)`")),
        };
        Ok(Stmts { lets, ret })
    }

    /// A branch: `(ret x)` or `(do (let …)… (ret x))`.
    fn body(&mut self, n: &Node, ctx: &L::Ctx) -> R<Stmts<L>> {
        match n.head() {
            Some("ret") => self.stmts(n, std::slice::from_ref(n), ctx),
            Some("do") => self.stmts(n, &n.list().unwrap()[1..], ctx),
            _ => Err(self.err(n.span, format!("expected `(ret x)` or `(do …)`, found `{}`", n.to_sexp()))),
        }
    }

    fn let_(&mut self, n: &Node, ctx: &L::Ctx) -> R<Let<L>> {
        let [x, tp, rhs] = self.form(n, "let")? else {
            return Err(self.err(n.span, "expected `(let x tp rhs)`"));
        };
        let saved = self.cur.replace(self.atom(x, "a variable name")?.to_owned());
        // Bound before the right-hand side's binders, in reading order.
        let tp = self.tp(tp)?;
        let var = self.bind(x, tp)?;
        let rhs = self.rhs(rhs, ctx)?;
        self.cur = saved;
        Ok(Let { var, rhs, span: n.span })
    }

    /// `(fun (x tp) stmts…)`
    fn fun(&mut self, n: &Node, ctx: &L::Ctx) -> R<(VarId, Stmts<L>)> {
        let xs = self.form_n(n, "fun", 2)?;
        let param = self.param(&xs[0])?;
        let body = self.stmts(n, &xs[1..], ctx)?;
        Ok((param, body))
    }

    fn rhs(&mut self, n: &Node, ctx: &L::Ctx) -> R<Rhs<L>> {
        let Some(xs) = n.list() else {
            return Err(self.err(n.span, format!("expected a right-hand side `(…)`, found `{}`", n.to_sexp())));
        };
        let args = xs.get(1..).unwrap_or_default();
        let builtin = |b| Ok(Rhs::Builtin(b, self.vars(args)?));
        match n.head() {
            Some("lit") => match args {
                [v] => Ok(Rhs::Lit(self.val(v)?)),
                _ => Err(self.err(n.span, "expected `(lit val)`")),
            },
            Some("fun") => {
                let (param, body) = self.fun(n, ctx)?;
                Ok(Rhs::Lam { param, body })
            }
            Some("app") => match args {
                [f, x] => Ok(Rhs::App(self.var(f)?, self.var(x)?)),
                _ => Err(self.err(n.span, "expected `(app f x)`")),
            },
            Some("if") => match args {
                [c, t, e] => Ok(Rhs::If(self.var(c)?, self.body(t, ctx)?, self.body(e, ctx)?)),
                _ => Err(self.err(n.span, "expected `(if c then else)`")),
            },
            Some("match") => match args {
                [s, bs @ ..] => {
                    let scrutinee = self.var(s)?;
                    let branches = bs
                        .iter()
                        .map(|b| self.fun(b, ctx).map(|(param, body)| Branch { param, body }))
                        .collect::<R<_>>()?;
                    Ok(Rhs::Match { scrutinee, branches })
                }
                _ => Err(self.err(n.span, "expected `(match s (fun (x tp) …)…)`")),
            },
            Some("inj") => match args {
                [i, x] => Ok(Rhs::Builtin(Builtin::Inj(self.number(i)?), vec![self.var(x)?])),
                _ => Err(self.err(n.span, "expected `(inj i x)`")),
            },
            Some("loop") => match args {
                [init, f] => {
                    let init = self.var(init)?;
                    let (param, body) = self.fun(f, ctx)?;
                    Ok(Rhs::Loop { init, param, body })
                }
                _ => Err(self.err(n.span, "expected `(loop init (fun (x tp) …))`")),
            },
            Some("op") => {
                let [op, rest @ ..] = args else {
                    return Err(self.err(n.span, "expected `(op op args… blocks…)`"));
                };
                let name = form(ctx).flat();
                let op = self.lang_form(op, "operation", Some(&name), |r| L::Op::parse(ctx, r))?;
                // Arguments are atoms, blocks are lists.
                let k = rest.iter().position(|x| x.list().is_some()).unwrap_or(rest.len());
                let args = self.vars(&rest[..k])?;
                let blocks = rest[k..].iter().map(|b| self.block(b)).collect::<R<_>>()?;
                Ok(Rhs::Op { op, args, blocks })
            }
            Some(h) => match Self::builtin(h) {
                Some(b) => builtin(b),
                None => Err(self.err(n.span, format!("unknown expression `{}`", n.to_sexp()))),
            },
            None => Err(self.err(n.span, format!("unknown expression `{}`", n.to_sexp()))),
        }
    }

    /// `(block name ctx (x tp) stmts…)`
    fn block(&mut self, n: &Node) -> R<BlockBody<L>> {
        let xs = self.form_n(n, "block", 4)?;
        let name = self.atom(&xs[0], "a block name")?.to_owned();
        let ctx = self.ctx(&xs[1])?;
        let param = self.param(&xs[2])?;
        let body = self.stmts(n, &xs[3..], &ctx)?;
        Ok(BlockBody { name, ctx, param, body })
    }

    fn builtin(h: &str) -> Option<Builtin> {
        if let Some(op) = BvOp::from_name(h) {
            return Some(Builtin::Bv(op));
        }
        if let Some(op) = IntOp::from_name(h) {
            return Some(Builtin::Arith(op));
        }
        if let Some(op) = CmpOp::from_name(h) {
            return Some(Builtin::Cmp(op));
        }
        Some(match h {
            "bvCast" => Builtin::Cast,
            "bvSExt" => Builtin::SExt,
            "bvNot" => Builtin::Not,
            "bvNeg" => Builtin::BvNeg,
            "bvULe" => Builtin::BvULe,
            "bvSLe" => Builtin::BvSLe,
            "not" => Builtin::BoolNot,
            "and" => Builtin::BoolAnd,
            "or" => Builtin::BoolOr,
            "bEq" => Builtin::BoolEq,
            "pair" => Builtin::Pair,
            "fst" => Builtin::Fst,
            "snd" => Builtin::Snd,
            "arrEmpty" => Builtin::ArrEmpty,
            "arrPush" => Builtin::ArrPush,
            "arrGet" => Builtin::ArrGet,
            "arrSet" => Builtin::ArrSet,
            "arrLen" => Builtin::ArrLen,
            "vecLit" => Builtin::VecLit,
            "vecGet" => Builtin::VecGet,
            "vecSet" => Builtin::VecSet,
            _ => return None,
        })
    }
}
