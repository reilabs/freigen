//! The circuit language of `freiwire` (`freiwire/Freiwire/Circuit/Lift.lean`)
//! as a [`Language`] of printed Freigen ASTs.
//!
//! Programs run in the `constraint` context, which builds a circuit over a
//! prime field, and hints run in the `hint` context, which computes witness
//! values. Values are field elements, wires (linear combinations of witnesses)
//! and witness integers, besides the core's types.

#![forbid(unsafe_code)]

use freigen_ast::{BigUint, Error, IntOp, Language, OpSyntax, Reader, Syntax, Writer};

/// The language.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Freiwire;

pub type Program = freigen_ast::Program<Freiwire>;
pub type Tp = freigen_ast::Tp<Freiwire>;

/// Read a printed program.
pub fn parse(src: &str) -> Result<Program, Error> {
    freigen_ast::parse(src)
}

impl Language for Freiwire {
    type Ctx = Ctx;
    type BaseTp = BaseTp;
    type Op = Op;
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ctx {
    /// Circuits: constraints over wires and witness integers.
    Constraint,
    /// Witness computation, on field elements. It has no operations of its
    /// own, only the field and wire ones.
    Hint,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BaseTp {
    /// An element of the prime field, `field`.
    Field,
    /// A wire, `wire`: a linear combination of witnesses, which constraints
    /// talk about.
    Wire,
    /// A witness integer of `n` bits, `(wint n)`. Pure integers are the
    /// core's `(int n)`.
    WInt(u32),
}

/// Lean's primitives (field and wire arithmetic, in any context) and its
/// constraint operations. Arguments are listed in order; a constraint
/// operation takes one argument, a tuple. The integer operations are the
/// checked operations of `Freigen.IntSemantics`: each returns a fresh witness
/// integer holding the result, and the circuit is unsatisfiable where the
/// operation rejects.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Op {
    /// `field, field → field`: `a + b`.
    FAdd,
    /// `field, field → field`: `a - b`.
    FSub,
    /// `field, field → field`: `a * b`.
    FMul,
    /// `field, field → field`: `a / b`; fails if `b = 0`.
    FDiv,
    /// `field → field`: `-a`.
    FNeg,
    /// `field → field`: `a⁻¹`, with `0⁻¹ = 0`.
    FInv,
    /// `field, field → bool`: `a = b`.
    FEq,
    /// `→ field`: the constant `n`, `(fLit n)`.
    FLit(BigUint),
    /// `wire, wire → wire`: `a + b`.
    WAdd,
    /// `wire, wire → wire`: `a - b`.
    WSub,
    /// `wire → wire`: `-a`.
    WNeg,
    /// `field, wire → wire`: `c * w`.
    WScale,
    /// `→ wire`: the constant wire `1`.
    WOne,
    /// `(prod wire (prod wire wire)) → unit`: asserts `a * b = c`.
    AssertR1C,
    /// `wire → unit`: asserts `a < 2^n`, `(rangeCheck n)`.
    RangeCheck(u32),
    /// `(prod wire wire) → unit`: asserts that `a` has `n` bits and `b` is `a`
    /// with its bits spread out, bit `i` of `a` at bit `2i` of `b`,
    /// `(assertSpread n)`.
    AssertSpread(u32),
    /// `(vec ins wire) → (vec outs wire)`: `outs` fresh witnesses, computed by
    /// the block `body` (in `hint`, `(vec ins field) → (vec outs field)`)
    /// from the arguments' values. Nothing constrains them. `(hint ins outs)`.
    Hint { ins: u32, outs: u32 },
    /// `(prod (wint n) (wint n)) → (wint n)`: `op` on witness integers,
    /// `(op n)`.
    IntOp(IntOp, u32),
    /// `(prod (wint n) (int n)) → (wint n)`: `op` with a known right operand,
    /// `(op n pure)`.
    IntOpC(IntOp, u32),
    /// `(wint n) → (wint m)`: the low `m` bits, zero-extended, `(bvCast n m)`.
    IntCast(u32, u32),
    /// `(wint n) → (wint m)`: the low `m` bits, sign-extended,
    /// `(bvSExt n m)`.
    IntSExt(u32, u32),
    /// `(int n) → (wint n)`: a known integer as a witness integer,
    /// `(toWitness n)`.
    IntConst(u32),
    /// `(prod (wint n) (wint n)) → unit`: asserts `a = b`, `(assertEq n)`.
    AssertIntEq(u32),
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
            "wire" => Ok(BaseTp::Wire),
            "wint" => Ok(BaseTp::WInt(r.number()?)),
            _ => Err(r.unknown()),
        }
    }

    fn print(&self, w: &mut Writer) {
        match self {
            BaseTp::Field => w.atom("field"),
            BaseTp::Wire => w.atom("wire"),
            BaseTp::WInt(n) => w.atom("wint").param(n),
        };
    }
}

impl OpSyntax<Freiwire> for Op {
    fn parse(_: &Ctx, r: &mut Reader) -> Result<Op, Error> {
        let name = r.atom()?;
        if let Some(op) = IntOp::from_name(name) {
            let n = r.number()?;
            return Ok(if r.eat("pure") { Op::IntOpC(op, n) } else { Op::IntOp(op, n) });
        }
        Ok(match name {
            "fAdd" => Op::FAdd,
            "fSub" => Op::FSub,
            "fMul" => Op::FMul,
            "fDiv" => Op::FDiv,
            "fNeg" => Op::FNeg,
            "fInv" => Op::FInv,
            "fEq" => Op::FEq,
            "fLit" => Op::FLit(r.number()?),
            "wAdd" => Op::WAdd,
            "wSub" => Op::WSub,
            "wNeg" => Op::WNeg,
            "wScale" => Op::WScale,
            "wOne" => Op::WOne,
            "assertR1C" => Op::AssertR1C,
            "rangeCheck" => Op::RangeCheck(r.number()?),
            "assertSpread" => Op::AssertSpread(r.number()?),
            "hint" => Op::Hint { ins: r.number()?, outs: r.number()? },
            "bvCast" => Op::IntCast(r.number()?, r.number()?),
            "bvSExt" => Op::IntSExt(r.number()?, r.number()?),
            "toWitness" => Op::IntConst(r.number()?),
            "assertEq" => Op::AssertIntEq(r.number()?),
            _ => return Err(r.unknown()),
        })
    }

    fn print(&self, _: &Ctx, w: &mut Writer) {
        match self {
            Op::FAdd => w.atom("fAdd"),
            Op::FSub => w.atom("fSub"),
            Op::FMul => w.atom("fMul"),
            Op::FDiv => w.atom("fDiv"),
            Op::FNeg => w.atom("fNeg"),
            Op::FInv => w.atom("fInv"),
            Op::FEq => w.atom("fEq"),
            Op::FLit(n) => w.atom("fLit").param(n),
            Op::WAdd => w.atom("wAdd"),
            Op::WSub => w.atom("wSub"),
            Op::WNeg => w.atom("wNeg"),
            Op::WScale => w.atom("wScale"),
            Op::WOne => w.atom("wOne"),
            Op::AssertR1C => w.atom("assertR1C"),
            Op::RangeCheck(n) => w.atom("rangeCheck").param(n),
            Op::AssertSpread(n) => w.atom("assertSpread").param(n),
            Op::Hint { ins, outs } => w.atom("hint").param(ins).param(outs),
            Op::IntOp(op, n) => w.atom(op.name()).param(n),
            Op::IntOpC(op, n) => w.atom(op.name()).param(n).atom("pure"),
            Op::IntCast(n, m) => w.atom("bvCast").param(n).param(m),
            Op::IntSExt(n, m) => w.atom("bvSExt").param(n).param(m),
            Op::IntConst(n) => w.atom("toWitness").param(n),
            Op::AssertIntEq(n) => w.atom("assertEq").param(n),
        };
    }
}
