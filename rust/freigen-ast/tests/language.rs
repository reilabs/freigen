//! A language with everything the example language lacks: base types (one
//! with syntactic data), operations with several arguments or none, with
//! data, and with two blocks. Its typing is only what the programs below
//! print: `fAdd` adds two fields, `fLit` is a field constant, `rangeCheck`
//! returns `unit`, and `split` runs its blocks `lo` and `hi` in `hint` on a
//! field.

use freigen_ast::{BigUint, Error, Language, OpSyntax, Program, Reader, Rhs, Syntax, Tp, Val, Writer, parse};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Toy;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ctx {
    Constraint,
    Hint,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BaseTp {
    Field,
    Limb(u32),
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Op {
    FAdd,
    FLit(BigUint),
    RangeCheck(u32),
    Split,
}

fn field() -> Tp<Toy> {
    Tp::Base(BaseTp::Field)
}

impl Language for Toy {
    type Ctx = Ctx;
    type BaseTp = BaseTp;
    type Op = Op;
}

impl Syntax for Ctx {
    fn parse(r: &mut Reader) -> Result<Ctx, Error> {
        match r.atom()? {
            "constraint" => Ok(Ctx::Constraint),
            "hint" => Ok(Ctx::Hint),
            _ => Err(r.unknown()),
        }
    }

    fn print(&self, w: &mut Writer) {
        w.atom(match self {
            Ctx::Constraint => "constraint",
            Ctx::Hint => "hint",
        });
    }
}

impl Syntax for BaseTp {
    fn parse(r: &mut Reader) -> Result<BaseTp, Error> {
        match r.atom()? {
            "field" => Ok(BaseTp::Field),
            "limb" => Ok(BaseTp::Limb(r.number()?)),
            _ => Err(r.unknown()),
        }
    }

    fn print(&self, w: &mut Writer) {
        match self {
            BaseTp::Field => w.atom("field"),
            BaseTp::Limb(n) => w.atom("limb").param(n),
        };
    }
}

impl OpSyntax<Toy> for Op {
    fn parse(ctx: &Ctx, r: &mut Reader) -> Result<Op, Error> {
        match (ctx, r.atom()?) {
            (_, "fAdd") => Ok(Op::FAdd),
            (_, "fLit") => Ok(Op::FLit(r.number()?)),
            (Ctx::Constraint, "rangeCheck") => Ok(Op::RangeCheck(r.number()?)),
            (Ctx::Constraint, "split") => Ok(Op::Split),
            _ => Err(r.unknown()),
        }
    }

    fn print(&self, _: &Ctx, w: &mut Writer) {
        match self {
            Op::FAdd => w.atom("fAdd"),
            Op::FLit(n) => w.atom("fLit").param(n),
            Op::RangeCheck(n) => w.atom("rangeCheck").param(n),
            Op::Split => w.atom("split"),
        };
    }
}

#[test]
fn round_trip() {
    let src = "\
; freigen-sexp v1 0123abc
(program
  (define f0 constraint (v1 (prod field (limb 64))) field
    (let v2 field (fst v1))
    (let v3 field (op (fLit 340282366920938463463374607431768211457)))
    (let v4 field (op fAdd v2 v3))
    (let v5 unit (op (rangeCheck 8) v4))
    (ret v4))
  (main constraint (v6 field) (prod field field)
    (let v7 (int 128) (lit 340282366920938463463374607431768211455))
    (let v8 (prod (vec 2 bool) (array unit))
      (lit (pair (vec true false) (array () ()))))
    (let v9 (prod field field)
      (op split v6
        (block lo hint (v10 field) (ret v10))
        (block hi hint (v11 field) (ret v11))))
    (ret v9)))";
    let p: Program<Toy> = parse(src).unwrap();
    assert_eq!(p.print(), src);
    assert_eq!(p.header.lines, ["freigen-sexp v1 0123abc"]);
    assert_eq!(p.vars.tp(p.defines[0].param), &Tp::prod(field(), Tp::Base(BaseTp::Limb(64))));
    let lets = &p.defines[0].body.lets;
    assert!(
        matches!(&lets[1].rhs, Rhs::Op { op: Op::FLit(n), args, blocks } if n.bits() == 129 && args.is_empty() && blocks.is_empty())
    );
    let Rhs::Op { op: Op::FAdd, args, .. } = &lets[2].rhs else { panic!() };
    assert_eq!(args.iter().map(|&v| p.vars.name(v)).collect::<Vec<_>>(), ["v2", "v3"]);
    let Rhs::Lit(Val::Int(n)) = &p.main.body.lets[0].rhs else { panic!() };
    assert_eq!(n.bits(), 128);
    let Rhs::Op { blocks, .. } = &p.main.body.lets[2].rhs else { panic!() };
    assert_eq!(
        blocks.iter().map(|b| (b.name.as_str(), b.ctx)).collect::<Vec<_>>(),
        [("lo", Ctx::Hint), ("hi", Ctx::Hint)]
    );
}

#[test]
fn errors() {
    let e = |src: &str| parse::<Toy>(src).unwrap_err().to_string();
    assert_eq!(
        e("(program (main constraint (v0 field) unit (let v1 unit (op (rangeCheck x) v0)) (ret v1)))"),
        "1:72: in `v1`: expected a number, found `x`"
    );
    assert_eq!(e("(program (main constraint (v0 (limb)) unit (ret v0)))"), "1:32: expected a number after `(limb)`");
    assert_eq!(
        e("(program (main constraint (v0 field) field (let v1 field (op (fLit))) (ret v1)))"),
        "1:63: in `v1`: expected a number after `(fLit)`"
    );
    assert_eq!(
        e("(program (main constraint (v0 field) field (let v1 field (op fFoo v0)) (ret v1)))"),
        "1:62: in `v1`: unknown operation `fFoo` in context `constraint`"
    );
    assert_eq!(
        e("(program (main constraint (v0 field) field (let v1 field (op fAdd v0 v9)) (ret v1)))"),
        "1:70: in `v1`: unknown variable `v9`"
    );
    assert_eq!(
        e("(program (main hint (v0 field) unit (let v1 unit (op split v0)) (ret v1)))"),
        "1:54: in `v1`: unknown operation `split` in context `hint`"
    );
}
