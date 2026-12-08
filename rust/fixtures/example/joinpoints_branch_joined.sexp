(program
  (main main (v0 bool) (int 32)
    (let v1 unit
      (if v0
        (do (let v2 (int 32) (lit 1)) (let v3 unit (op print v2)) (ret v3))
        (do (let v4 (int 32) (lit 2)) (let v5 unit (op print v4)) (ret v5))))
    (let v6 (int 32) (lit 3))
    (ret v6)))
