//! The small language of the Lean AST tests (`Freigen/Ast/Examples/Basic.lean`):
//! contexts `main` and `hint`, no base types, and three operations in `main`:
//!
//! - `print`: prints an `(int 32)`, returns `unit`.
//! - `input`: reads an `(int 32)`.
//! - `hint`: runs its one block, `body`, in `hint` on an `(int 32)` and
//!   returns the block's result.
//!
//! The `hint` context has no operations.

use std::convert::Infallible;

use crate::error::Error;
use crate::lang::{Language, OpSyntax, Reader, Syntax, Writer};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Example;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scope {
    Main,
    Hint,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MainOp {
    Print,
    Input,
    Hint,
}

impl Language for Example {
    type Ctx = Scope;
    type BaseTp = Infallible;
    type Op = MainOp;
}

impl Syntax for Scope {
    fn parse(r: &mut Reader) -> Result<Scope, Error> {
        match r.atom()? {
            "main" => Ok(Scope::Main),
            "hint" => Ok(Scope::Hint),
            _ => Err(r.unknown()),
        }
    }

    fn print(&self, w: &mut Writer) {
        w.atom(match self {
            Scope::Main => "main",
            Scope::Hint => "hint",
        });
    }
}

impl OpSyntax<Example> for MainOp {
    fn parse(ctx: &Scope, r: &mut Reader) -> Result<MainOp, Error> {
        match (ctx, r.atom()?) {
            (Scope::Main, "print") => Ok(MainOp::Print),
            (Scope::Main, "input") => Ok(MainOp::Input),
            (Scope::Main, "hint") => Ok(MainOp::Hint),
            _ => Err(r.unknown()),
        }
    }

    fn print(&self, _: &Scope, w: &mut Writer) {
        w.atom(match self {
            MainOp::Print => "print",
            MainOp::Input => "input",
            MainOp::Hint => "hint",
        });
    }
}
