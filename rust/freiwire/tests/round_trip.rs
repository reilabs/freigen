//! Every freiwire fixture (`rust/fixtures/freiwire`, copied from the
//! `#guard_msgs` outputs of `Freiwire/Circuit/Examples/Gadgets.lean` and
//! `Blake2s.lean`) parses and prints back byte for byte, and so does every
//! operation's form.

use std::fs;
use std::path::PathBuf;

use freigen_ast::{IntOp, Rhs};
use freiwire::{BaseTp, Op, Tp, parse};

#[test]
fn fixtures() {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../fixtures/freiwire");
    let mut n = 0;
    for entry in fs::read_dir(&dir).unwrap() {
        let path = entry.unwrap().path();
        let src = fs::read_to_string(&path).unwrap();
        let p = parse(&src).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        assert_eq!(p.print(), src.trim_end_matches('\n'), "{} does not print back", path.display());
        n += 1;
    }
    assert!(n >= 6, "fixtures missing from {}", dir.display());
}

#[test]
fn every_op() {
    let src = "\
(program
  (main constraint (v0 (prod wire (prod (wint 8) (wint 64)))) unit
    (let v1 wire (fst v0))
    (let v2 field (op (fLit 340282366920938463463374607431768211457)))
    (let v3 field (op fAdd v2 v2))
    (let v4 field (op fSub v3 v2))
    (let v5 field (op fMul v4 v4))
    (let v6 field (op fDiv v5 v4))
    (let v7 field (op fNeg v6))
    (let v8 field (op fInv v7))
    (let v9 bool (op fEq v8 v7))
    (let v10 wire (op wAdd v1 v1))
    (let v11 wire (op wSub v10 v1))
    (let v12 wire (op wNeg v11))
    (let v13 wire (op wScale v8 v12))
    (let v14 (prod wire wire) (pair v13 v13))
    (let v15 (prod wire (prod wire wire)) (pair v1 v14))
    (let v16 unit (op assertR1C v15))
    (let v17 unit (op (rangeCheck 8) v1))
    (let v18 unit (op (assertSpread 4) v14))
    (let v19 (vec 1 wire) (vecLit v1))
    (let v20 (vec 1 wire)
      (op (hint 1 1) v19 (block body hint (v21 (vec 1 field)) (ret v21))))
    (let v22 (prod (wint 8) (wint 64)) (snd v0))
    (let v23 (wint 8) (fst v22))
    (let v24 (prod (wint 8) (wint 8)) (pair v23 v23))
    (let v25 (wint 8) (op (sMul 8) v24))
    (let v26 (int 8) (lit 3))
    (let v27 (prod (wint 8) (int 8)) (pair v25 v26))
    (let v28 (wint 8) (op (sShr 8 pure) v27))
    (let v29 (wint 64) (op (bvCast 8 64) v28))
    (let v30 (wint 64) (op (bvSExt 8 64) v28))
    (let v31 (int 64) (lit 18446744073709551615))
    (let v32 (wint 64) (op (toWitness 64) v31))
    (let v33 (prod (wint 64) (wint 64)) (pair v29 v32))
    (let v34 unit (op (assertEq 64) v33))
    (let v35 wire (op wOne))
    (ret v35)))";
    let p = parse(src).unwrap();
    assert_eq!(p.print(), src);
    let ops: Vec<&Op> = p
        .main
        .body
        .lets
        .iter()
        .filter_map(|l| match &l.rhs {
            Rhs::Op { op, .. } => Some(op),
            _ => None,
        })
        .collect();
    assert_eq!(ops.len(), 23);
    assert!(ops.contains(&&Op::IntOpC(IntOp::SShr, 8)));
    assert!(ops.contains(&&Op::Hint { ins: 1, outs: 1 }));
    assert_eq!(p.vars.tp(p.main.body.lets[28].var), &Tp::Base(BaseTp::WInt(64)));
}
