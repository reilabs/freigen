//! Text the parser cannot read, with where and why. The parser assumes
//! well-formed programs, so it reports only malformed text: not scoping or
//! typing mistakes.

use freigen_ast::example::Example;
use freigen_ast::{Error, Program, parse};

fn err(src: &str) -> Error {
    match parse::<Example>(src) {
        Ok(p) => panic!("accepted:\n{}", p.print()),
        Err(e) => e,
    }
}

/// The error's message contains `msg`, at `line:col`, in variable `var`.
#[track_caller]
fn rejects(src: &str, at: (u32, u32), var: Option<&str>, msg: &str) {
    let e = err(src);
    assert!(e.msg.contains(msg), "message `{}` lacks `{msg}`", e.msg);
    assert_eq!((e.span.line, e.span.col), at, "{e}");
    assert_eq!(e.var.as_deref(), var, "{e}");
}

fn main_body(body: &str) -> String {
    format!("(program\n  (main main (v0 (int 32)) (int 32)\n{body}))")
}

#[test]
fn display() {
    let e = err(&main_body("    (let v1 (int 32) (bvAdd v0 v9))\n    (ret v1)"));
    assert_eq!(e.to_string(), "3:32: in `v1`: unknown variable `v9`");
    let e = err("(program");
    assert_eq!(e.to_string(), "1:1: unclosed `(`");
}

#[test]
fn reader() {
    rejects("(program (main main (v0 unit) unit (ret v0)))  x", (1, 48), None, "trailing input");
    rejects(")", (1, 1), None, "unexpected `)`");
    rejects("", (1, 1), None, "end of input");
}

#[test]
fn shapes() {
    rejects(&main_body("    (let v1 (bvAdd v0 v0))\n    (ret v1)"), (3, 5), None, "expected `(let x tp rhs)`");
    rejects(&main_body("    (let v1 (int 32) (lit))\n    (ret v1)"), (3, 22), Some("v1"), "expected `(lit val)`");
    rejects(&main_body("    (let v1 (int 32) (lit x))\n    (ret v1)"), (3, 27), Some("v1"), "bad literal `x`");
    rejects(&main_body("    (let v1 (int 32) (frob v0))\n    (ret v1)"), (3, 22), Some("v1"), "unknown expression");
    rejects(&main_body("    (let v1 (int x) (lit 0))\n    (ret v1)"), (3, 18), Some("v1"), "expected a number");
    rejects(&main_body("    (let v1 field (lit 0))\n    (ret v1)"), (3, 13), Some("v1"), "unknown type `field`");
    rejects(&main_body("    (let v1 (int 32) (bvAdd v0 v0))"), (3, 5), None, "expected `(ret …)`");
    rejects("(program (main nowhere (v0 unit) unit (ret v0)))", (1, 16), None, "unknown context `nowhere`");
    rejects("(program)", (1, 1), None, "needs a `main`");
}

#[test]
fn operations() {
    rejects(
        &main_body(
            "    (let v1 (int 32) (op hint v0 (block body hint (v2 (int 32)) (let v3 unit (op print v2)) (ret v2))))\n    (ret v1)",
        ),
        (3, 82),
        Some("v3"),
        "unknown operation `print` in context `hint`",
    );
}

/// Functions are first-class: passed, paired, returned, chosen by a branch,
/// and called from any context, as Lean's typing allows.
#[test]
fn higher_order() {
    let src = "\
(program
  (define f0 main (v1 (prod (fn (int 32) (int 32)) (int 32))) (int 32)
    (let f2 (fn (int 32) (int 32)) (fst v1))
    (let v3 (int 32) (snd v1))
    (let v4 (int 32) (app f2 v3))
    (ret v4))
  (define f5 main (v6 bool) (fn (int 32) (int 32))
    (let f7 (fn (int 32) (int 32))
      (fun (v8 (int 32)) (let v9 (int 32) (bvAdd v8 v8)) (ret v9)))
    (let f10 (fn (int 32) (int 32)) (fun (v11 (int 32)) (ret v11)))
    (let f12 (fn (int 32) (int 32)) (if v6 (ret f7) (ret f10)))
    (ret f12))
  (main main (v13 (int 32)) (int 32)
    (let v14 bool (lit true))
    (let f15 (fn (int 32) (int 32)) (app f5 v14))
    (let v16 (prod (fn (int 32) (int 32)) (int 32)) (pair f15 v13))
    (let v17 (int 32) (app f0 v16))
    (let v18 (array (fn unit unit)) (arrEmpty))
    (let v19 (int 32)
      (op hint v17
        (block body hint (v20 (int 32))
          (let v21 (int 32) (app f0 v16))
          (ret v21))))
    (ret v19)))";
    let p: Program<Example> = parse(src).unwrap();
    assert_eq!(p.print(), src);
}
