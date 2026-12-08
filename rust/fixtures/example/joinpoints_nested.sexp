(program
  (main main (v0 (int 32)) (int 32)
    (let f1 (fn unit (int 32)) (fun (v2 unit) (ret v0)))
    (let v3 (int 32) (lit 0))
    (let v4 bool (bvEq v0 v3))
    (let v5 (int 32)
      (if v4
        (do
          (let f6 (fn unit (int 32))
            (fun (v7 unit)
              (let v8 (int 32) (lit 3))
              (let v9 unit (op print v8))
              (let v10 (int 32) (app f1 v9))
              (ret v10)))
          (let v11 (int 32) (lit 1))
          (let v12 bool (bvEq v0 v11))
          (let v13 (int 32)
            (if v12
              (do
                (let v14 (int 32) (lit 1))
                (let v15 unit (op print v14))
                (let v16 (int 32) (app f6 v15))
                (ret v16))
              (do
                (let v17 (int 32) (lit 2))
                (let v18 unit (op print v17))
                (let v19 (int 32) (app f6 v18))
                (ret v19))))
          (ret v13))
        (do
          (let v20 (int 32) (lit 4))
          (let v21 unit (op print v20))
          (let v22 (int 32) (app f1 v21))
          (ret v22))))
    (ret v5)))
