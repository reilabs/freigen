//! Freigen's printed ASTs: the S-expression reader, the generic syntax tree,
//! its parser and its printer. A language (its contexts, base types and
//! operations) is plugged in through [`Language`].
//!
//! The printed form carries the type of every variable at its binder, so
//! [`parse`] needs only the language's syntax, not its signatures. It assumes
//! well-formed input, as Lean prints it, and checks only the shape of the
//! text: it does not check scoping or types. Functions are first-class, as in
//! Lean.
//!
//! The printed form and its grammar are defined by `Freigen/Ast/Print.lean`;
//! [`Program::print`] reproduces Lean's output byte for byte.

#![forbid(unsafe_code)]

pub mod ast;
mod error;
pub mod example;
pub mod lang;
mod parse;
mod print;
pub mod sexp;

pub use ast::*;
pub use error::{Error, Span};
pub use lang::{Language, OpSyntax, Reader, Syntax, Writer};
pub use num_bigint::BigUint;
pub use parse::parse;
pub use print::ast_hang;
pub use sexp::Sexp;
