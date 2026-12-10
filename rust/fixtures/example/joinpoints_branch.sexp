(program
  (main main (v0 bool) (int 32)
    (let f1 (fn unit (int 32))
      (fun (v2 unit) (let v3 (int 32) (lit 3)) (ret v3)))
    (let v4 (int 32)
      (if v0
        (do
          (let v5 (int 32) (lit 1))
          (let v6 unit (op print v5))
          (let v7 (int 32) (app f1 v6))
          (ret v7))
        (do
          (let v8 (int 32) (lit 2))
          (let v9 unit (op print v8))
          (let v10 (int 32) (app f1 v9))
          (ret v10))))
    (ret v4)))
