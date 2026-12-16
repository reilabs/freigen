//! Every freiwire fixture (`rust/fixtures/freiwire`, copied from the
//! `#guard_msgs` outputs of the lifted programs in `Freiwire/Circuit/Examples`)
//! parses and prints back byte for byte, and so does every operation's form.

use std::fs;
use std::path::PathBuf;

use freigen_ast::Rhs;
use freiwire::{BaseTp, Op, PartialOp, PureOp, Shape, Sort, Tp, parse};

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
    assert!(n >= 11, "fixtures missing from {}", dir.display());
}

#[test]
fn every_op() {
    let src = "\
(program
  (main constraint (v0 (prod fwire (prod (wint 8) (wint 64)))) unit
    (let v1 fwire (fst v0))
    (let v2 (prod (wint 8) (wint 64)) (snd v0))
    (let v3 (wint 8) (fst v2))
    (let v4 (wint 64) (snd v2))
    (let v5 (wint 8) (op (add 8) v3 v3))
    (let v6 (wint 8) (op (sub 8) v5 v3))
    (let v7 (wint 8) (op (mul 8) v6 v3))
    (let v8 (wint 8) (op (neg 8) v7))
    (let v9 (wint 8) (op (udiv 8) v8 v3))
    (let v10 (wint 8) (op (umod 8) v9 v3))
    (let v11 (wint 8) (op (and 8) v10 v3))
    (let v12 (wint 8) (op (or 8) v11 v3))
    (let v13 (wint 8) (op (xor 8) v12 v3))
    (let v14 (wint 8) (op (not 8) v13))
    (let v15 (wint 8) (op (shl 8 3) v14))
    (let v16 (wint 8) (op (lshr 8 3) v15))
    (let v17 (wint 8) (op (rotr 8 3) v16))
    (let v18 (wint 4) (op (extract 8 2 4) v17))
    (let v19 (wint 12) (op (append 4 8) v18 v17))
    (let v20 (wint 64) (op (setWidth 12 64) v19))
    (let v21 (wint 64) (op (signExtend 12 64) v19))
    (let v22 (wint 1) (op (eq 64) v20 v21))
    (let v23 (wint 1) (op (ult 64) v20 v4))
    (let v24 (wint 1) (op (ule 64) v20 v4))
    (let v25 (wint 64) (op (select 64) v22 v20 v4))
    (let v26 (wint 128) (op (spread 64) v25))
    (let v27 (wint 64) (op (evenBits 64) v26))
    (let v28 (wint 64) (op (oddBits 64) v26))
    (let v29 fwire (op nfAdd v1 v1))
    (let v30 fwire (op nfSub v29 v1))
    (let v31 fwire (op nfMul v30 v1))
    (let v32 fwire (op nfNeg v31))
    (let v33 fwire (op nfInv v32))
    (let v34 fwire (op (toNF 64) v27))
    (let v35 (wint 64) (op (const 64 18446744073709551615)))
    (let v36 fwire (op (constNF 340282366920938463463374607431768211457)))
    (let v37 (wint 8) (op (unchecked (addNoOvf 8)) v3 v3))
    (let v38 (wint 8) (op (unchecked (subNoOvf 8)) v3 v3))
    (let v39 (wint 8) (op (unchecked (mulNoOvf 8)) v3 v3))
    (let v40 (wint 4) (op (unchecked (narrow 8 4)) v3))
    (let v41 (wint 8) (op (unchecked (toWI 8)) v1))
    (let v42 (int 8) (lit 5))
    (let v43 (wint 8) (op (embed 8) v42))
    (let v44 (prod (wint 8) (wint 8)) (pair v43 v3))
    (let v45 unit (op (assertEq 8) v44))
    (let v46 (prod fwire fwire) (pair v1 v33))
    (let v47 unit (op assertEqF v46))
    (let v48 (wint 8) (op (checked (addNoOvf 8)) v44))
    (let v49 (wint 4) (op (checked (narrow 8 4)) v48))
    (let v50 unit (lit ()))
    (let v51 bool (op hasPrime v50))
    (let v52 bool (op (primeEq 8) v42))
    (let v53 bool (op (primeGt 8) v42))
    (let v54 bool (op hasBitCommitments v50))
    (let v55 (prod fwire (vec 2 (wint 8)))
      (op (hint (prod fwire (vec 2 (wint 8)))) v50
        (block body hint (v56 unit)
          (let v57 field (op readF v1))
          (let v58 (int 8) (op (read 8) v3))
          (let v59 field (op (fLit 3)))
          (let v60 field (op fAdd v57 v59))
          (let v61 field (op fSub v60 v59))
          (let v62 field (op fMul v61 v59))
          (let v63 field (op fNeg v62))
          (let v64 field (op fInv v63))
          (let v65 bool (op fEq v64 v57))
          (let v66 fwire (op embedF v64))
          (let v67 (vec 2 (int 8)) (vecLit v58 v58))
          (let v68 (prod field (vec 2 (int 8))) (pair v64 v67))
          (let v69 (prod field (vec 2 (int 8)))
            (if v65
              (ret v68)
              (do
                (let v70 (prod field (vec 2 (int 8))) (op fail v56))
                (ret v70))))
          (ret v69))))
    (ret v50)))";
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
    assert_eq!(ops.len(), 47);
    assert!(ops.contains(&&Op::Pure(PureOp::Extract(8, 2, 4))));
    assert!(ops.contains(&&Op::Checked(PartialOp::Narrow(8, 4))));
    assert!(ops.contains(&&Op::Unchecked(PartialOp::ToWI(8))));
    let shape =
        Shape::Prod(Box::new(Shape::Sort(Sort::FWire)), Box::new(Shape::Vec(2, Box::new(Shape::Sort(Sort::WInt(8))))));
    assert!(ops.contains(&&Op::Hint(shape)));
    assert_eq!(p.vars.tp(p.main.body.lets[25].var), &Tp::Base(BaseTp::Wit(Sort::WInt(128))));
}
