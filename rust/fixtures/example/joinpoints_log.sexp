(program
  (main main (v0 (int 32)) (int 32)
    (let f1 (fn unit (int 32))
      (fun (v2 unit)
        (let v3 (int 32)
          (op hint v0
            (block body hint (v4 (int 32))
              (let v5 (int 32) (bvMul v4 v4))
              (ret v5))))
        (let f6 (fn unit (int 32)) (fun (v7 unit) (ret v3)))
        (let v8 (int 32) (lit 100))
        (let v9 bool (bvULt v3 v8))
        (let v10 (int 32)
          (if v9
            (do
              (let v11 unit (op print v3))
              (let v12 (int 32) (app f6 v11))
              (ret v12))
            (do
              (let v13 unit (lit ()))
              (let v14 (int 32) (app f6 v13))
              (ret v14))))
        (ret v10)))
    (let v15 (int 32) (lit 0))
    (let v16 bool (bvEq v0 v15))
    (let v17 (int 32)
      (if v16
        (do
          (let v18 (int 32) (lit 0))
          (let v19 unit (op print v18))
          (let v20 (int 32) (app f1 v19))
          (ret v20))
        (do
          (let v21 unit (op print v0))
          (let v22 (int 32) (app f1 v21))
          (ret v22))))
    (ret v17)))
