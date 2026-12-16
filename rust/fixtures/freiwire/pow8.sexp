(program
  (main constraint (v0 fwire) fwire
    (let v1 (int 32) (lit 0))
    (let v2 (int 32) (lit 3))
    (let v3 bool (bvULt v1 v2))
    (let v4 fwire
      (if v3
        (do
          (let v5 (prod (int 32) fwire) (pair v1 v0))
          (let v6 (prod (int 32) fwire)
            (loop v5
              (fun (v7 (prod (int 32) fwire))
                (let v8 (int 32) (fst v7))
                (let v9 fwire (snd v7))
                (let v10 fwire (op nfMul v9 v9))
                (let v11 bool (lit true))
                (let v12 (prod fwire bool) (pair v10 v11))
                (let v13 fwire (fst v12))
                (let v14 bool (snd v12))
                (let v15 (int 32) (lit 1))
                (let v16 (int 32) (bvAdd v8 v15))
                (let v17 bool (bvULt v16 v2))
                (let v18 bool (and v14 v17))
                (let v19 (prod (int 32) fwire) (pair v16 v13))
                (let v20 (prod (prod (int 32) fwire) bool) (pair v19 v18))
                (ret v20))))
          (let v21 fwire (snd v6))
          (ret v21))
        (ret v0)))
    (ret v4)))
