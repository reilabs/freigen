(program
  (main constraint (v0 (prod fwire (prod fwire fwire))) fwire
    (let v1 fwire (fst v0))
    (let v2 fwire (op nfMul v1 v1))
    (let v3 (prod fwire fwire) (pair v2 v1))
    (let v4 unit (op assertEqF v3))
    (let v5 (prod fwire fwire) (snd v0))
    (let v6 fwire (snd v5))
    (let v7 (prod fwire fwire) (snd v0))
    (let v8 fwire (fst v7))
    (let v9 fwire (op nfSub v8 v6))
    (let v10 fwire (op nfMul v1 v9))
    (let v11 fwire (op nfAdd v6 v10))
    (ret v11)))
