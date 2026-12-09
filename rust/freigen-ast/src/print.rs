//! Printing programs, matching Lean's `Program.pretty`
//! (`Freigen/Ast/Print.lean`) byte for byte.

use crate::ast::*;
use crate::lang::{Language, OpSyntax, Writer, form};
use crate::sexp::Sexp;

impl<L: Language> Tp<L> {
    pub fn to_sexp(&self) -> Sexp {
        let a = Sexp::atom;
        match self {
            Tp::Base(b) => form(b),
            Tp::Int(n) => Sexp::list([a("int"), Sexp::atom(n.to_string())]),
            Tp::Bool => a("bool"),
            Tp::Unit => a("unit"),
            Tp::Array(t) => Sexp::list([a("array"), t.to_sexp()]),
            Tp::Vec(n, t) => Sexp::list([a("vec"), Sexp::atom(n.to_string()), t.to_sexp()]),
            Tp::Prod(x, y) => Sexp::list([a("prod"), x.to_sexp(), y.to_sexp()]),
            Tp::Sum(ts) => Sexp::list(std::iter::once(a("sum")).chain(ts.iter().map(Tp::to_sexp))),
            Tp::Fn(x, y) => Sexp::list([a("fn"), x.to_sexp(), y.to_sexp()]),
        }
    }
}

impl Val {
    pub fn to_sexp(&self) -> Sexp {
        match self {
            Val::Int(n) => Sexp::atom(n.to_string()),
            Val::Bool(b) => Sexp::atom(b.to_string()),
            Val::Unit => Sexp::list([]),
            Val::Array(xs) => Sexp::list(std::iter::once(Sexp::atom("array")).chain(xs.iter().map(Val::to_sexp))),
            Val::Vec(xs) => Sexp::list(std::iter::once(Sexp::atom("vec")).chain(xs.iter().map(Val::to_sexp))),
            Val::Pair(x, y) => Sexp::list([Sexp::atom("pair"), x.to_sexp(), y.to_sexp()]),
            Val::Inj(i, x) => Sexp::list([Sexp::atom("inj"), Sexp::atom(i.to_string()), x.to_sexp()]),
        }
    }
}

impl Builtin {
    /// The printed head.
    pub fn name(&self) -> &'static str {
        match self {
            Builtin::Arith(op) => op.name(),
            Builtin::Cmp(op) => op.name(),
            Builtin::Bv(op) => op.name(),
            Builtin::Cast => "bvCast",
            Builtin::SExt => "bvSExt",
            Builtin::Not => "bvNot",
            Builtin::BvNeg => "bvNeg",
            Builtin::BvULe => "bvULe",
            Builtin::BvSLe => "bvSLe",
            Builtin::BoolNot => "not",
            Builtin::BoolAnd => "and",
            Builtin::BoolOr => "or",
            Builtin::BoolEq => "bEq",
            Builtin::Pair => "pair",
            Builtin::Fst => "fst",
            Builtin::Snd => "snd",
            Builtin::Inj(_) => "inj",
            Builtin::ArrEmpty => "arrEmpty",
            Builtin::ArrPush => "arrPush",
            Builtin::ArrGet => "arrGet",
            Builtin::ArrSet => "arrSet",
            Builtin::ArrLen => "arrLen",
            Builtin::VecLit => "vecLit",
            Builtin::VecGet => "vecGet",
            Builtin::VecSet => "vecSet",
        }
    }
}

/// How many children of each form stay on its first line: the header before
/// the statements or sub-bodies (Lean's `astHang`).
pub fn ast_hang(head: &str) -> Option<usize> {
    match head {
        "program" | "do" => Some(0),
        "if" | "match" | "loop" | "fun" => Some(1),
        "let" | "op" => Some(2),
        "block" => Some(3),
        "main" => Some(3),
        "define" => Some(4),
        _ => None,
    }
}

impl<L: Language> Program<L> {
    pub fn to_sexp(&self) -> Sexp {
        let mut items = vec![Sexp::atom("program")];
        for d in &self.defines {
            let mut xs =
                vec![Sexp::atom("define"), self.var(d.var), form(&d.ctx), self.param(d.param), d.out.to_sexp()];
            xs.extend(self.stmts(&d.body, &d.ctx));
            items.push(Sexp::List(xs));
        }
        let m = &self.main;
        let mut xs = vec![Sexp::atom("main"), form(&m.ctx), self.param(m.param), m.out.to_sexp()];
        xs.extend(self.stmts(&m.body, &m.ctx));
        items.push(Sexp::List(xs));
        Sexp::List(items)
    }

    /// The program within `width` columns where possible, without the header.
    pub fn pretty(&self, width: usize) -> String {
        self.to_sexp().pretty(&ast_hang, width)
    }

    /// The printed form: the header comment lines, then the program at
    /// width 80, as Lean prints it. No trailing newline.
    pub fn print(&self) -> String {
        let mut out = String::new();
        for l in &self.header.lines {
            out.push_str(if l.is_empty() { ";" } else { "; " });
            out.push_str(l);
            out.push('\n');
        }
        out.push_str(&self.pretty(80));
        out
    }

    fn var(&self, v: VarId) -> Sexp {
        Sexp::atom(self.vars.name(v))
    }

    fn param(&self, v: VarId) -> Sexp {
        Sexp::list([self.var(v), self.vars.tp(v).to_sexp()])
    }

    fn stmts(&self, s: &Stmts<L>, ctx: &L::Ctx) -> Vec<Sexp> {
        let mut out: Vec<Sexp> = s
            .lets
            .iter()
            .map(|l| Sexp::list([Sexp::atom("let"), self.var(l.var), self.vars.tp(l.var).to_sexp(), self.rhs(l, ctx)]))
            .collect();
        out.push(Sexp::list([Sexp::atom("ret"), self.var(s.ret)]));
        out
    }

    /// A branch: one statement as itself, several as `(do …)`.
    fn body(&self, s: &Stmts<L>, ctx: &L::Ctx) -> Sexp {
        let mut ss = self.stmts(s, ctx);
        if ss.len() == 1 { ss.pop().unwrap() } else { Sexp::list(std::iter::once(Sexp::atom("do")).chain(ss)) }
    }

    fn fun(&self, param: VarId, body: &Stmts<L>, ctx: &L::Ctx) -> Sexp {
        Sexp::list([Sexp::atom("fun"), self.param(param)].into_iter().chain(self.stmts(body, ctx)))
    }

    fn rhs(&self, l: &Let<L>, ctx: &L::Ctx) -> Sexp {
        let a = Sexp::atom;
        match &l.rhs {
            Rhs::Lit(v) => Sexp::list([a("lit"), v.to_sexp()]),
            Rhs::Builtin(Builtin::Inj(i), args) => {
                Sexp::list([a("inj"), Sexp::atom(i.to_string())].into_iter().chain(args.iter().map(|&v| self.var(v))))
            }
            Rhs::Builtin(b, args) => Sexp::list(std::iter::once(a(b.name())).chain(args.iter().map(|&v| self.var(v)))),
            Rhs::Lam { param, body } => self.fun(*param, body, ctx),
            Rhs::App(f, x) => Sexp::list([a("app"), self.var(*f), self.var(*x)]),
            Rhs::If(c, t, e) => Sexp::list([a("if"), self.var(*c), self.body(t, ctx), self.body(e, ctx)]),
            Rhs::Match { scrutinee, branches } => Sexp::list(
                [a("match"), self.var(*scrutinee)]
                    .into_iter()
                    .chain(branches.iter().map(|b| self.fun(b.param, &b.body, ctx))),
            ),
            Rhs::Loop { init, param, body } => Sexp::list([a("loop"), self.var(*init), self.fun(*param, body, ctx)]),
            Rhs::Op { op, args, blocks } => {
                let mut w = Writer::default();
                op.print(ctx, &mut w);
                let mut xs = vec![a("op"), w.into_form()];
                xs.extend(args.iter().map(|&v| self.var(v)));
                for b in blocks {
                    let mut bs = vec![a("block"), a(b.name.as_str()), form(&b.ctx), self.param(b.param)];
                    bs.extend(self.stmts(&b.body, &b.ctx));
                    xs.push(Sexp::List(bs));
                }
                Sexp::List(xs)
            }
        }
    }
}
