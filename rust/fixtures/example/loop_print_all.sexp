(program
  (main main (v0 (int 32)) unit
    (let v1 (int 32) (lit 1))
    (let v2 unit (lit ()))
    (let v3 bool (bvULt v1 v0))
    (let v4 unit
      (if v3
        (do
          (let v5 (prod (int 32) unit) (pair v1 v2))
          (let v6 (prod (int 32) unit)
            (loop v5
              (fun (v7 (prod (int 32) unit))
                (let v8 (int 32) (fst v7))
                (let v9 unit (snd v7))
                (let v10 unit (op print v8))
                (let v11 bool (lit true))
                (let v12 (prod unit bool) (pair v2 v11))
                (let v13 unit (fst v12))
                (let v14 bool (snd v12))
                (let v15 (int 32) (lit 1))
                (let v16 (int 32) (bvAdd v8 v15))
                (let v17 bool (bvULt v16 v0))
                (let v18 bool (and v14 v17))
                (let v19 (prod (int 32) unit) (pair v16 v13))
                (let v20 (prod (prod (int 32) unit) bool) (pair v19 v18))
                (ret v20))))
          (let v21 unit (snd v6))
          (ret v21))
        (ret v2)))
    (let v22 unit (lit ()))
    (ret v22)))
