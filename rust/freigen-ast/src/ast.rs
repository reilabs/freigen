//! The syntax tree. It has the shape of the printed form: a program is a
//! list of definitions and an entry point, and bodies are flat lists of
//! `let`s ending in a returned variable. Every variable is an index into the
//! program's variable table, which holds its printed name and its printed
//! type.

use std::ops::Index;

use num_bigint::BigUint;

use crate::error::Span;
use crate::lang::Language;

/// Object-language types, over the language's base types.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tp<L: Language> {
    Base(L::BaseTp),
    /// An `n`-bit pattern with no sign (Lean's `BitVec n`); operations read
    /// it as they say.
    Int(u32),
    Bool,
    Unit,
    /// Variable-length arrays.
    Array(Box<Tp<L>>),
    /// Vectors of a fixed length.
    Vec(u32, Box<Tp<L>>),
    Prod(Box<Tp<L>>, Box<Tp<L>>),
    /// A tagged union: a value of one of the types, with its index.
    Sum(Vec<Tp<L>>),
    Fn(Box<Tp<L>>, Box<Tp<L>>),
}

impl<L: Language> Tp<L> {
    pub fn prod(a: Tp<L>, b: Tp<L>) -> Tp<L> {
        Tp::Prod(Box::new(a), Box::new(b))
    }

    pub fn array(a: Tp<L>) -> Tp<L> {
        Tp::Array(Box::new(a))
    }

    pub fn vec(n: u32, a: Tp<L>) -> Tp<L> {
        Tp::Vec(n, Box::new(a))
    }

    pub fn func(a: Tp<L>, b: Tp<L>) -> Tp<L> {
        Tp::Fn(Box::new(a), Box::new(b))
    }

    /// No function type anywhere inside (Lean's `Tp.FnFree`).
    pub fn is_fn_free(&self) -> bool {
        match self {
            Tp::Base(_) | Tp::Int(_) | Tp::Bool | Tp::Unit => true,
            Tp::Array(a) | Tp::Vec(_, a) => a.is_fn_free(),
            Tp::Prod(a, b) => a.is_fn_free() && b.is_fn_free(),
            Tp::Sum(ts) => ts.iter().all(Tp::is_fn_free),
            Tp::Fn(..) => false,
        }
    }
}

/// Literal values. Base types have none (their constants are operations).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Val {
    /// The unsigned value of the bit pattern.
    Int(BigUint),
    Bool(bool),
    Unit,
    Array(Vec<Val>),
    Vec(Vec<Val>),
    Pair(Box<Val>, Box<Val>),
    /// The value of a sum's component, by its index.
    Inj(u32, Box<Val>),
}

/// The checked integer operations of `Freigen.IntSemantics` (mavros'
/// `int-semantics`). The arithmetic ones reject results that do not fit;
/// division and remainder reject a zero divisor and `INT_MIN / -1`; shifts
/// reject amounts at or past the width. `And`, `Or`, `Xor` never reject.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum IntOp {
    UAdd,
    SAdd,
    USub,
    SSub,
    UMul,
    SMul,
    UDiv,
    SDiv,
    URem,
    SRem,
    And,
    Or,
    Xor,
    Shl,
    UShr,
    SShr,
}

impl IntOp {
    pub const ALL: [IntOp; 16] = [
        IntOp::UAdd,
        IntOp::SAdd,
        IntOp::USub,
        IntOp::SSub,
        IntOp::UMul,
        IntOp::SMul,
        IntOp::UDiv,
        IntOp::SDiv,
        IntOp::URem,
        IntOp::SRem,
        IntOp::And,
        IntOp::Or,
        IntOp::Xor,
        IntOp::Shl,
        IntOp::UShr,
        IntOp::SShr,
    ];

    /// The printed name (Lean's `IntOp.name`).
    pub fn name(self) -> &'static str {
        match self {
            IntOp::UAdd => "uAdd",
            IntOp::SAdd => "sAdd",
            IntOp::USub => "uSub",
            IntOp::SSub => "sSub",
            IntOp::UMul => "uMul",
            IntOp::SMul => "sMul",
            IntOp::UDiv => "uDiv",
            IntOp::SDiv => "sDiv",
            IntOp::URem => "uRem",
            IntOp::SRem => "sRem",
            IntOp::And => "bvAnd",
            IntOp::Or => "bvOr",
            IntOp::Xor => "bvXor",
            IntOp::Shl => "uShl",
            IntOp::UShr => "uShr",
            IntOp::SShr => "sShr",
        }
    }

    pub fn from_name(s: &str) -> Option<IntOp> {
        IntOp::ALL.into_iter().find(|op| op.name() == s)
    }
}

/// Comparisons of `Freigen.IntSemantics`, which never reject.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CmpOp {
    Eq,
    ULt,
    SLt,
}

impl CmpOp {
    pub const ALL: [CmpOp; 3] = [CmpOp::Eq, CmpOp::ULt, CmpOp::SLt];

    pub fn name(self) -> &'static str {
        match self {
            CmpOp::Eq => "bvEq",
            CmpOp::ULt => "bvULt",
            CmpOp::SLt => "bvSLt",
        }
    }

    pub fn from_name(s: &str) -> Option<CmpOp> {
        CmpOp::ALL.into_iter().find(|op| op.name() == s)
    }
}

/// Lean's binary `BitVec` operations, which are total: arithmetic wraps,
/// division by zero gives `0` and remainder by zero the dividend, and shifts
/// by any amount give `0` (or the sign) past the width.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BvOp {
    Add,
    Sub,
    Mul,
    UDiv,
    UMod,
    SDiv,
    SRem,
    SMod,
    Shl,
    UShr,
    SShr,
}

impl BvOp {
    pub const ALL: [BvOp; 11] = [
        BvOp::Add,
        BvOp::Sub,
        BvOp::Mul,
        BvOp::UDiv,
        BvOp::UMod,
        BvOp::SDiv,
        BvOp::SRem,
        BvOp::SMod,
        BvOp::Shl,
        BvOp::UShr,
        BvOp::SShr,
    ];

    pub fn name(self) -> &'static str {
        match self {
            BvOp::Add => "bvAdd",
            BvOp::Sub => "bvSub",
            BvOp::Mul => "bvMul",
            BvOp::UDiv => "bvUDiv",
            BvOp::UMod => "bvUMod",
            BvOp::SDiv => "bvSDiv",
            BvOp::SRem => "bvSRem",
            BvOp::SMod => "bvSMod",
            BvOp::Shl => "bvShl",
            BvOp::UShr => "bvUShr",
            BvOp::SShr => "bvSShr",
        }
    }

    pub fn from_name(s: &str) -> Option<BvOp> {
        BvOp::ALL.into_iter().find(|op| op.name() == s)
    }
}

/// The core's builtins (Lean's `Ast.Builtin`, without primitives, which are
/// operations here). Widths and element types are in the variable table:
/// integer widths are the operands', and `Cast`, `SExt`, `ArrEmpty` and
/// `VecLit` produce the bound variable's type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Builtin {
    /// A checked operation on two `Int(n)`, which may reject.
    Arith(IntOp),
    /// `Int(n) × Int(n) → Bool`.
    Cmp(CmpOp),
    /// The low bits, zero-extended, `bvCast`.
    Cast,
    /// The low bits, sign-extended, `bvSExt`.
    SExt,
    /// Bitwise complement, `bvNot`.
    Not,
    /// Lean's total operations on two `Int(n)`.
    Bv(BvOp),
    /// Two's complement negation, `bvNeg`.
    BvNeg,
    /// Unsigned `≤`, `bvULe`.
    BvULe,
    /// Signed `≤`, `bvSLe`.
    BvSLe,
    BoolNot,
    BoolAnd,
    BoolOr,
    BoolEq,
    Pair,
    Fst,
    Snd,
    /// The injection into a sum's component, by its index.
    Inj(u32),
    ArrEmpty,
    ArrPush,
    /// Rejects an index out of bounds. The index is `Int(32)`.
    ArrGet,
    /// Rejects an index out of bounds. The index is `Int(32)`.
    ArrSet,
    /// `Int(32)`.
    ArrLen,
    /// A vector of its arguments.
    VecLit,
    /// Rejects an index out of bounds. The index is `Int(32)`.
    VecGet,
    /// Rejects an index out of bounds. The index is `Int(32)`.
    VecSet,
}

/// An index into the program's variable table.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct VarId(pub u32);

/// An index into the program's definitions.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct FnId(pub u32);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VarInfo<L: Language> {
    /// The printed name, such as `v12` or `f3`.
    pub name: String,
    pub tp: Tp<L>,
}

/// Every variable of a program, in binding order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VarTable<L: Language> {
    pub(crate) vars: Vec<VarInfo<L>>,
}

impl<L: Language> VarTable<L> {
    pub fn len(&self) -> usize {
        self.vars.len()
    }

    pub fn is_empty(&self) -> bool {
        self.vars.is_empty()
    }

    pub fn iter(&self) -> impl Iterator<Item = (VarId, &VarInfo<L>)> {
        self.vars.iter().enumerate().map(|(i, v)| (VarId(i as u32), v))
    }

    pub fn name(&self, v: VarId) -> &str {
        &self[v].name
    }

    pub fn tp(&self, v: VarId) -> &Tp<L> {
        &self[v].tp
    }
}

impl<L: Language> Index<VarId> for VarTable<L> {
    type Output = VarInfo<L>;

    fn index(&self, v: VarId) -> &VarInfo<L> {
        &self.vars[v.0 as usize]
    }
}

/// The text's header comment lines, before the program.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Header {
    pub lines: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Program<L: Language> {
    pub header: Header,
    pub vars: VarTable<L>,
    /// In order; a definition may call itself and the ones before it.
    pub defines: Vec<Define<L>>,
    pub main: Main<L>,
}

impl<L: Language> Program<L> {
    pub fn define(&self, f: FnId) -> &Define<L> {
        &self.defines[f.0 as usize]
    }
}

/// A top-level function, bound to `var`, whose body runs in `ctx`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Define<L: Language> {
    pub var: VarId,
    pub ctx: L::Ctx,
    pub param: VarId,
    pub out: Tp<L>,
    pub body: Stmts<L>,
    pub span: Span,
}

/// The entry point.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Main<L: Language> {
    pub ctx: L::Ctx,
    pub param: VarId,
    pub out: Tp<L>,
    pub body: Stmts<L>,
    pub span: Span,
}

/// `let`s, then the returned variable.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Stmts<L: Language> {
    pub lets: Vec<Let<L>>,
    pub ret: VarId,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Let<L: Language> {
    pub var: VarId,
    pub rhs: Rhs<L>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Rhs<L: Language> {
    /// A constant of the bound variable's type.
    Lit(Val),
    Builtin(Builtin, Vec<VarId>),
    /// A local function; it may use the variables in scope.
    Lam {
        param: VarId,
        body: Stmts<L>,
    },
    /// A call of a function value (`Tp::Fn`) on an argument.
    App(VarId, VarId),
    /// The value of the branch taken.
    If(VarId, Stmts<L>, Stmts<L>),
    /// The value of the branch of the scrutinee's component, applied to it.
    /// One branch per component of the sum, in order.
    Match {
        scrutinee: VarId,
        branches: Vec<Branch<L>>,
    },
    /// A do-while loop: the body runs at least once, from `init`, and
    /// returns `(next, keep_going)`; the value is the last `next`.
    Loop {
        init: VarId,
        param: VarId,
        body: Stmts<L>,
    },
    /// An operation of the enclosing context, its arguments, and a body for
    /// each of its blocks, in printed order.
    Op {
        op: L::Op,
        args: Vec<VarId>,
        blocks: Vec<BlockBody<L>>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Branch<L: Language> {
    pub param: VarId,
    pub body: Stmts<L>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlockBody<L: Language> {
    /// The printed name. Blocks are identified by position: Lean prints an
    /// operation's blocks in a fixed order.
    pub name: String,
    pub ctx: L::Ctx,
    pub param: VarId,
    pub body: Stmts<L>,
}
