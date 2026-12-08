(program
  (main main (v0 (int 32)) (int 32)
    (let v1 (int 32) (lit 0))
    (let v2 bool (bvEq v0 v1))
    (let v3 unit
      (if v2
        (do (let v4 (int 32) (lit 0)) (let v5 unit (op print v4)) (ret v5))
        (do (let v6 unit (op print v0)) (ret v6))))
    (let v7 (int 32)
      (op hint v0
        (block body hint (v8 (int 32)) (let v9 (int 32) (bvMul v8 v8)) (ret v9))))
    (let v10 (int 32) (lit 100))
    (let v11 bool (bvULt v7 v10))
    (let v12 unit
      (if v11
        (do (let v13 unit (op print v7)) (ret v13))
        (do (let v14 unit (lit ())) (ret v14))))
    (ret v7)))
