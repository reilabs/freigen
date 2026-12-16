(program
  (main constraint (v0 (prod fwire fwire)) fwire
    (let v1 unit (lit ()))
    (let v2 fwire
      (op (hint fwire) v1
        (block body hint (v3 unit)
          (let v4 fwire (fst v0))
          (let v5 field (op readF v4))
          (let v6 fwire (snd v0))
          (let v7 field (op readF v6))
          (let v8 field (op fInv v7))
          (let v9 field (op fMul v5 v8))
          (ret v9))))
    (let v10 fwire (snd v0))
    (let v11 fwire (op nfMul v2 v10))
    (let v12 fwire (fst v0))
    (let v13 (prod fwire fwire) (pair v11 v12))
    (let v14 unit (op assertEqF v13))
    (ret v2)))
