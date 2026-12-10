(program
  (main main (v0 bool) (int 32)
    (let f1 (fn unit (int 32))
      (fun (v2 unit) (let v3 (int 32) (lit 3)) (ret v3)))
    (let v4 unit (lit ()))
    (let v5 (int 32)
      (if v0
        (do (let v6 (int 32) (app f1 v4)) (ret v6))
        (do
          (let v7 (int 32) (app f1 v4))
          (let v8 (int 32) (bvAdd v7 v7))
          (ret v8))))
    (ret v5)))
