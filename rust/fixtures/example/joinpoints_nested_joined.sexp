(program
  (main main (v0 (int 32)) (int 32)
    (let v1 (int 32) (lit 0))
    (let v2 bool (bvEq v0 v1))
    (let v3 unit
      (if v2
        (do
          (let v4 (int 32) (lit 1))
          (let v5 bool (bvEq v0 v4))
          (let v6 unit
            (if v5
              (do
                (let v7 (int 32) (lit 1))
                (let v8 unit (op print v7))
                (ret v8))
              (do
                (let v9 (int 32) (lit 2))
                (let v10 unit (op print v9))
                (ret v10))))
          (let v11 (int 32) (lit 3))
          (let v12 unit (op print v11))
          (ret v12))
        (do (let v13 (int 32) (lit 4)) (let v14 unit (op print v13)) (ret v14))))
    (ret v0)))
