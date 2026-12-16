//! The circuit language of `freiwire` (`freiwire/Freiwire/Circuit/Lift.lean`)
//! as a [`Language`] of printed Freigen ASTs.
//!
//! Programs run in the `constraint` context, which builds a circuit, and
//! hints run in the `hint` context, which computes witness values. Witnesses
//! come in two sorts: witness integers of `n` bits, `(wint n)`, which every
//! backend supports, and native field elements, `fwire`, which only backends
//! over a prime field do. Hints compute on the core's integers and on field
//! elements, `field`.
//!
//! Operations on witnesses are pure: a backend decides how to constrain the
//! values it materializes. Assertions (`assertEq`, `assertEqF`) and checked
//! operations constrain; a checked operation's circuit is unsatisfiable where
//! the operation fails. An unchecked operation may be compiled assuming it
//! does not fail: the source proved it.

#![forbid(unsafe_code)]

use freigen_ast::{BigUint, Error, Language, OpSyntax, Reader, Sexp, Syntax, Writer};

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
    /// Circuits: witnesses and assertions about them.
    Constraint,
    /// Witness computation, on known values: reads witnesses' values.
    Hint,
}

/// A sort of witnesses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sort {
    /// A witness integer of `n` bits, `(wint n)`: its value is in `[0, 2^n)`.
    WInt(u32),
    /// A native field element, `fwire`: an element of the backend's prime
    /// field.
    FWire,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BaseTp {
    /// A witness.
    Wit(Sort),
    /// A known element of the prime field, `field`, in hints.
    Field,
}

/// The type of a hint's results: witnesses, in pairs and vectors. Printed as
/// the type of the results.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Shape {
    Sort(Sort),
    Prod(Box<Shape>, Box<Shape>),
    Vec(u32, Box<Shape>),
}

/// A total operation on witnesses. Witness integer operations wrap, as
/// `BitVec`'s do. Arguments are listed in order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PureOp {
    /// `(wint n), (wint n) → (wint n)`: `a + b mod 2^n`, `(add n)`.
    Add(u32),
    /// `(wint n), (wint n) → (wint n)`: `a - b mod 2^n`, `(sub n)`.
    Sub(u32),
    /// `(wint n), (wint n) → (wint n)`: `a * b mod 2^n`, `(mul n)`.
    Mul(u32),
    /// `(wint n) → (wint n)`: `-a mod 2^n`, `(neg n)`.
    Neg(u32),
    /// `(wint n), (wint n) → (wint n)`: `a / b`, `0` if `b = 0`, `(udiv n)`.
    UDiv(u32),
    /// `(wint n), (wint n) → (wint n)`: `a % b`, `a` if `b = 0`, `(umod n)`.
    UMod(u32),
    /// `(wint n), (wint n) → (wint n)`: bitwise `and`, `(and n)`.
    And(u32),
    /// `(wint n), (wint n) → (wint n)`: bitwise `or`, `(or n)`.
    Or(u32),
    /// `(wint n), (wint n) → (wint n)`: bitwise `xor`, `(xor n)`.
    Xor(u32),
    /// `(wint n) → (wint n)`: bitwise `not`, `(not n)`.
    Not(u32),
    /// `(wint n) → (wint n)`: `a << k mod 2^n`, `(shl n k)`.
    Shl(u32, u32),
    /// `(wint n) → (wint n)`: `a >> k`, `(lshr n k)`.
    Lshr(u32, u32),
    /// `(wint n) → (wint n)`: `a` rotated right by `k`, `(rotr n k)`.
    Rotr(u32, u32),
    /// `(wint n) → (wint k)`: bits `i` to `i + k - 1` of `a`, `(extract n i k)`.
    Extract(u32, u32, u32),
    /// `(wint n), (wint m) → (wint n+m)`: `a` above `b`, `(append n m)`.
    Append(u32, u32),
    /// `(wint n) → (wint m)`: the low `m` bits, zero-extended, `(setWidth n m)`.
    SetWidth(u32, u32),
    /// `(wint n) → (wint m)`: the low `m` bits, sign-extended, `(signExtend n m)`.
    SignExtend(u32, u32),
    /// `(wint n), (wint n) → (wint 1)`: `a = b`, `(eq n)`.
    Eq(u32),
    /// `(wint n), (wint n) → (wint 1)`: `a < b`, `(ult n)`.
    Ult(u32),
    /// `(wint n), (wint n) → (wint 1)`: `a ≤ b`, `(ule n)`.
    Ule(u32),
    /// `(wint 1), (wint n), (wint n) → (wint n)`: `c ? a : b`, `(select n)`.
    Select(u32),
    /// `(wint n) → (wint 2n)`: bit `i` of `a` at bit `2i`, `(spread n)`.
    Spread(u32),
    /// `(wint 2n) → (wint n)`: the even bits, `(evenBits n)`.
    EvenBits(u32),
    /// `(wint 2n) → (wint n)`: the odd bits, `(oddBits n)`.
    OddBits(u32),
    /// `fwire, fwire → fwire`: `a + b`.
    NfAdd,
    /// `fwire, fwire → fwire`: `a - b`.
    NfSub,
    /// `fwire, fwire → fwire`: `a * b`.
    NfMul,
    /// `fwire → fwire`: `-a`.
    NfNeg,
    /// `fwire → fwire`: `a⁻¹`, with `0⁻¹ = 0`.
    NfInv,
    /// `(wint n) → fwire`: `a mod p`, `(toNF n)`.
    ToNF(u32),
    /// `→ (wint n)`: the constant `v`, `(const n v)`.
    Const(u32, BigUint),
    /// `→ fwire`: the constant `k mod p`, `(constNF k)`.
    ConstNF(BigUint),
}

/// An operation that may fail: on witness integers, where the result does not
/// fit; `toWI` where the field element is not below `2^n`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PartialOp {
    /// `(wint n), (wint n) → (wint n)`: `a + b`, `(addNoOvf n)`.
    AddNoOvf(u32),
    /// `(wint n), (wint n) → (wint n)`: `a - b`, `(subNoOvf n)`.
    SubNoOvf(u32),
    /// `(wint n), (wint n) → (wint n)`: `a * b`, `(mulNoOvf n)`.
    MulNoOvf(u32),
    /// `(wint n) → (wint k)`: `a`, if it fits in `k` bits, `(narrow n k)`.
    Narrow(u32, u32),
    /// `fwire → (wint n)`: `a`, if it is below `2^n`, `(toWI n)`.
    ToWI(u32),
}

/// Lean's primitives (in any context) and the contexts' operations. A
/// primitive lists its arguments; an operation takes one argument, a tuple of
/// the arguments (`unit` for none).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Op {
    /// A total operation on witnesses.
    Pure(PureOp),
    /// A partial operation, compiled assuming it does not fail,
    /// `(unchecked op)`.
    Unchecked(PartialOp),
    /// `(int n) → (wint n)`: a known integer as a witness, `(embed n)`.
    Embed(u32),
    /// `field → fwire`: a known field element as a witness, `embedF`.
    EmbedF,
    /// `field, field → field`: `a + b`.
    FAdd,
    /// `field, field → field`: `a - b`.
    FSub,
    /// `field, field → field`: `a * b`.
    FMul,
    /// `field → field`: `-a`.
    FNeg,
    /// `field → field`: `a⁻¹`, with `0⁻¹ = 0`.
    FInv,
    /// `field, field → bool`: `a = b`.
    FEq,
    /// `→ field`: the constant `n`, `(fLit n)`.
    FLit(BigUint),
    /// `(prod (wint n) (wint n)) → unit`: asserts `a = b`, `(assertEq n)`.
    AssertEq(u32),
    /// `(prod fwire fwire) → unit`: asserts `a = b`, `assertEqF`.
    AssertEqF,
    /// A partial operation, on the tuple of its arguments, `(checked op)`: its
    /// result, and the circuit is unsatisfiable where it fails.
    Checked(PartialOp),
    /// `unit → shape`: fresh witnesses, computed by the block `body` (in
    /// `hint`, `unit → ` the values of `shape`). Witness integers are range
    /// checked; nothing else constrains them. `(hint shape)`.
    Hint(Shape),
    /// `unit → bool`: whether the backend has a native prime.
    HasPrime,
    /// `(int k) → bool`: whether the backend's prime is `x`, `(primeEq k)`.
    PrimeEq(u32),
    /// `(int k) → bool`: whether the backend's prime is above `x`, `(primeGt k)`.
    PrimeGt(u32),
    /// `unit → bool`: whether the backend commits to bits natively.
    HasBitCommitments,
    /// `(wint n) → (int n)`, in `hint`: a witness's value, `(read n)`.
    Read(u32),
    /// `fwire → field`, in `hint`: a witness's value, `readF`.
    ReadF,
    /// `unit → t`, in `hint`: witness generation fails, `fail`.
    Fail,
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
            "fwire" => Ok(BaseTp::Wit(Sort::FWire)),
            "wint" => Ok(BaseTp::Wit(Sort::WInt(r.number()?))),
            _ => Err(r.unknown()),
        }
    }

    fn print(&self, w: &mut Writer) {
        match self {
            BaseTp::Field => w.atom("field"),
            BaseTp::Wit(Sort::FWire) => w.atom("fwire"),
            BaseTp::Wit(Sort::WInt(n)) => w.atom("wint").param(n),
        };
    }
}

/// A form's name and parameters: an atom, or a list headed by one.
fn form(s: &Sexp) -> Option<(&str, &[Sexp])> {
    match s {
        Sexp::Atom(a) => Some((a, &[])),
        Sexp::List(xs) => Some((xs.first()?.as_atom()?, &xs[1..])),
    }
}

fn num<T: std::str::FromStr>(s: &Sexp) -> Option<T> {
    s.as_atom().filter(|a| !a.is_empty() && a.bytes().all(|b| b.is_ascii_digit()))?.parse().ok()
}

/// A form `name` with numeric parameters.
fn params(name: &str, ps: &[String]) -> Sexp {
    if ps.is_empty() {
        Sexp::atom(name)
    } else {
        Sexp::list(std::iter::once(Sexp::atom(name)).chain(ps.iter().map(Sexp::atom)))
    }
}

impl Shape {
    fn from_sexp(s: &Sexp) -> Option<Shape> {
        let (name, ps) = form(s)?;
        match (name, ps) {
            ("fwire", []) => Some(Shape::Sort(Sort::FWire)),
            ("wint", [n]) => Some(Shape::Sort(Sort::WInt(num(n)?))),
            ("prod", [a, b]) => Some(Shape::Prod(Box::new(Shape::from_sexp(a)?), Box::new(Shape::from_sexp(b)?))),
            ("vec", [n, a]) => Some(Shape::Vec(num(n)?, Box::new(Shape::from_sexp(a)?))),
            _ => None,
        }
    }

    fn to_sexp(&self) -> Sexp {
        match self {
            Shape::Sort(Sort::FWire) => Sexp::atom("fwire"),
            Shape::Sort(Sort::WInt(n)) => params("wint", &[n.to_string()]),
            Shape::Prod(a, b) => Sexp::list([Sexp::atom("prod"), a.to_sexp(), b.to_sexp()]),
            Shape::Vec(n, a) => Sexp::list([Sexp::atom("vec"), Sexp::atom(n.to_string()), a.to_sexp()]),
        }
    }
}

impl PureOp {
    fn from_form(name: &str, ps: &[Sexp]) -> Option<PureOp> {
        use PureOp::*;
        match (name, ps) {
            ("const", [n, v]) => return Some(Const(num(n)?, num(v)?)),
            ("constNF", [k]) => return Some(ConstNF(num(k)?)),
            _ => {}
        }
        let ns: Vec<u32> = ps.iter().map(num).collect::<Option<_>>()?;
        Some(match (name, ns.as_slice()) {
            ("add", &[n]) => Add(n),
            ("sub", &[n]) => Sub(n),
            ("mul", &[n]) => Mul(n),
            ("neg", &[n]) => Neg(n),
            ("udiv", &[n]) => UDiv(n),
            ("umod", &[n]) => UMod(n),
            ("and", &[n]) => And(n),
            ("or", &[n]) => Or(n),
            ("xor", &[n]) => Xor(n),
            ("not", &[n]) => Not(n),
            ("shl", &[n, k]) => Shl(n, k),
            ("lshr", &[n, k]) => Lshr(n, k),
            ("rotr", &[n, k]) => Rotr(n, k),
            ("extract", &[n, i, k]) => Extract(n, i, k),
            ("append", &[n, m]) => Append(n, m),
            ("setWidth", &[n, m]) => SetWidth(n, m),
            ("signExtend", &[n, m]) => SignExtend(n, m),
            ("eq", &[n]) => Eq(n),
            ("ult", &[n]) => Ult(n),
            ("ule", &[n]) => Ule(n),
            ("select", &[n]) => Select(n),
            ("spread", &[n]) => Spread(n),
            ("evenBits", &[n]) => EvenBits(n),
            ("oddBits", &[n]) => OddBits(n),
            ("nfAdd", []) => NfAdd,
            ("nfSub", []) => NfSub,
            ("nfMul", []) => NfMul,
            ("nfNeg", []) => NfNeg,
            ("nfInv", []) => NfInv,
            ("toNF", &[n]) => ToNF(n),
            _ => return None,
        })
    }

    fn to_sexp(&self) -> Sexp {
        use PureOp::*;
        let (name, ps): (&str, Vec<String>) = match self {
            Add(n) => ("add", vec![n.to_string()]),
            Sub(n) => ("sub", vec![n.to_string()]),
            Mul(n) => ("mul", vec![n.to_string()]),
            Neg(n) => ("neg", vec![n.to_string()]),
            UDiv(n) => ("udiv", vec![n.to_string()]),
            UMod(n) => ("umod", vec![n.to_string()]),
            And(n) => ("and", vec![n.to_string()]),
            Or(n) => ("or", vec![n.to_string()]),
            Xor(n) => ("xor", vec![n.to_string()]),
            Not(n) => ("not", vec![n.to_string()]),
            Shl(n, k) => ("shl", vec![n.to_string(), k.to_string()]),
            Lshr(n, k) => ("lshr", vec![n.to_string(), k.to_string()]),
            Rotr(n, k) => ("rotr", vec![n.to_string(), k.to_string()]),
            Extract(n, i, k) => ("extract", vec![n.to_string(), i.to_string(), k.to_string()]),
            Append(n, m) => ("append", vec![n.to_string(), m.to_string()]),
            SetWidth(n, m) => ("setWidth", vec![n.to_string(), m.to_string()]),
            SignExtend(n, m) => ("signExtend", vec![n.to_string(), m.to_string()]),
            Eq(n) => ("eq", vec![n.to_string()]),
            Ult(n) => ("ult", vec![n.to_string()]),
            Ule(n) => ("ule", vec![n.to_string()]),
            Select(n) => ("select", vec![n.to_string()]),
            Spread(n) => ("spread", vec![n.to_string()]),
            EvenBits(n) => ("evenBits", vec![n.to_string()]),
            OddBits(n) => ("oddBits", vec![n.to_string()]),
            NfAdd => ("nfAdd", vec![]),
            NfSub => ("nfSub", vec![]),
            NfMul => ("nfMul", vec![]),
            NfNeg => ("nfNeg", vec![]),
            NfInv => ("nfInv", vec![]),
            ToNF(n) => ("toNF", vec![n.to_string()]),
            Const(n, v) => ("const", vec![n.to_string(), v.to_string()]),
            ConstNF(k) => ("constNF", vec![k.to_string()]),
        };
        params(name, &ps)
    }
}

impl PartialOp {
    fn from_sexp(s: &Sexp) -> Option<PartialOp> {
        let (name, ps) = form(s)?;
        let n = |i: usize| ps.get(i).and_then(num::<u32>);
        Some(match (name, ps.len()) {
            ("addNoOvf", 1) => PartialOp::AddNoOvf(n(0)?),
            ("subNoOvf", 1) => PartialOp::SubNoOvf(n(0)?),
            ("mulNoOvf", 1) => PartialOp::MulNoOvf(n(0)?),
            ("narrow", 2) => PartialOp::Narrow(n(0)?, n(1)?),
            ("toWI", 1) => PartialOp::ToWI(n(0)?),
            _ => return None,
        })
    }

    fn to_sexp(&self) -> Sexp {
        match self {
            PartialOp::AddNoOvf(n) => params("addNoOvf", &[n.to_string()]),
            PartialOp::SubNoOvf(n) => params("subNoOvf", &[n.to_string()]),
            PartialOp::MulNoOvf(n) => params("mulNoOvf", &[n.to_string()]),
            PartialOp::Narrow(n, k) => params("narrow", &[n.to_string(), k.to_string()]),
            PartialOp::ToWI(n) => params("toWI", &[n.to_string()]),
        }
    }
}

impl OpSyntax<Freiwire> for Op {
    fn parse(_: &Ctx, r: &mut Reader) -> Result<Op, Error> {
        let name = r.atom()?;
        // The rest of the form, read whole: nested forms are read by hand.
        let mut rest = Vec::new();
        while let Ok(s) = r.sexp() {
            rest.push(s);
        }
        let op = match (name, rest.as_slice()) {
            ("unchecked", [o]) => PartialOp::from_sexp(o).map(Op::Unchecked),
            ("checked", [o]) => PartialOp::from_sexp(o).map(Op::Checked),
            ("hint", [s]) => Shape::from_sexp(s).map(Op::Hint),
            ("embed", [n]) => num(n).map(Op::Embed),
            ("embedF", []) => Some(Op::EmbedF),
            ("fAdd", []) => Some(Op::FAdd),
            ("fSub", []) => Some(Op::FSub),
            ("fMul", []) => Some(Op::FMul),
            ("fNeg", []) => Some(Op::FNeg),
            ("fInv", []) => Some(Op::FInv),
            ("fEq", []) => Some(Op::FEq),
            ("fLit", [n]) => num(n).map(Op::FLit),
            ("assertEq", [n]) => num(n).map(Op::AssertEq),
            ("assertEqF", []) => Some(Op::AssertEqF),
            ("hasPrime", []) => Some(Op::HasPrime),
            ("primeEq", [k]) => num(k).map(Op::PrimeEq),
            ("primeGt", [k]) => num(k).map(Op::PrimeGt),
            ("hasBitCommitments", []) => Some(Op::HasBitCommitments),
            ("read", [n]) => num(n).map(Op::Read),
            ("readF", []) => Some(Op::ReadF),
            ("fail", []) => Some(Op::Fail),
            _ => PureOp::from_form(name, &rest).map(Op::Pure),
        };
        op.ok_or_else(|| r.unknown())
    }

    fn print(&self, _: &Ctx, w: &mut Writer) {
        match self {
            Op::Pure(o) => match o.to_sexp() {
                Sexp::Atom(a) => w.atom(a),
                Sexp::List(xs) => {
                    for x in xs {
                        w.sexp(x);
                    }
                    w
                }
            },
            Op::Unchecked(o) => w.atom("unchecked").sexp(o.to_sexp()),
            Op::Checked(o) => w.atom("checked").sexp(o.to_sexp()),
            Op::Hint(s) => w.atom("hint").sexp(s.to_sexp()),
            Op::Embed(n) => w.atom("embed").param(n),
            Op::EmbedF => w.atom("embedF"),
            Op::FAdd => w.atom("fAdd"),
            Op::FSub => w.atom("fSub"),
            Op::FMul => w.atom("fMul"),
            Op::FNeg => w.atom("fNeg"),
            Op::FInv => w.atom("fInv"),
            Op::FEq => w.atom("fEq"),
            Op::FLit(n) => w.atom("fLit").param(n),
            Op::AssertEq(n) => w.atom("assertEq").param(n),
            Op::AssertEqF => w.atom("assertEqF"),
            Op::HasPrime => w.atom("hasPrime"),
            Op::PrimeEq(k) => w.atom("primeEq").param(k),
            Op::PrimeGt(k) => w.atom("primeGt").param(k),
            Op::HasBitCommitments => w.atom("hasBitCommitments"),
            Op::Read(n) => w.atom("read").param(n),
            Op::ReadF => w.atom("readF"),
            Op::Fail => w.atom("fail"),
        };
    }
}
