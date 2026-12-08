//! Every program printed by Lean for the example language
//! (`rust/fixtures/example`, copied from the `#guard_msgs` outputs of
//! `Freigen/Ast/Examples`) parses, checks, and prints back byte for byte.

use std::fs;
use std::path::PathBuf;

use freigen_ast::example::Example;
use freigen_ast::{Program, Rhs, parse};

fn fixtures() -> Vec<(String, String)> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../fixtures/example");
    let mut out: Vec<_> = fs::read_dir(&dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "sexp"))
        .map(|p| (p.file_name().unwrap().to_string_lossy().into_owned(), fs::read_to_string(&p).unwrap()))
        .collect();
    out.sort();
    assert!(out.len() >= 30, "fixtures missing from {}", dir.display());
    out
}

#[test]
fn round_trip() {
    for (name, src) in fixtures() {
        let p: Program<Example> = parse(&src).unwrap_or_else(|e| panic!("{name}: {e}"));
        let printed = p.print();
        assert_eq!(printed, src.trim_end_matches('\n'), "{name} does not print back");
        let again: Program<Example> = parse(&printed).unwrap();
        assert_eq!(again, p, "{name}: reparse differs");
    }
}

#[test]
fn variables_in_reading_order() {
    // Lean numbers binders in reading order, so the variable table, which is
    // in binding order, lists `v0`/`f0`, `v1`/`f1`, … in turn.
    for (name, src) in fixtures() {
        let p: Program<Example> = parse(&src).unwrap();
        for (id, info) in p.vars.iter() {
            assert_eq!(&info.name[1..], id.0.to_string(), "{name}");
        }
    }
}

#[test]
fn shapes() {
    let src = fs::read_to_string(
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../fixtures/example/macro_double_twice.sexp"),
    )
    .unwrap();
    let p: Program<Example> = parse(&src).unwrap();
    assert_eq!(p.defines.len(), 1);
    let f = p.define(freigen_ast::FnId(0));
    assert_eq!(p.vars.name(f.var), "f0");
    let lets = &p.main.body.lets;
    assert_eq!(lets.len(), 2);
    let Rhs::App(f, _) = lets[0].rhs else { panic!() };
    assert_eq!(f, p.define(freigen_ast::FnId(0)).var);
    assert_eq!(lets[1].span.line, 7);
    assert_eq!(p.vars.name(p.main.body.ret), "v5");
}

#[test]
fn large_program() {
    // Programs the size of a hash circuit check and print quickly.
    let n = 50_000;
    let mut src = String::from("(program\n  (main main (v0 (int 32)) (int 32)\n");
    for i in 1..=n {
        src.push_str(&format!("    (let v{i} (int 32) (bvAdd v{} v0))\n", i - 1));
    }
    src.push_str(&format!("    (ret v{n})))"));
    let start = std::time::Instant::now();
    let p: Program<Example> = parse(&src).unwrap();
    assert_eq!(p.print(), src);
    assert!(start.elapsed().as_secs() < 10, "took {:?}", start.elapsed());
}
