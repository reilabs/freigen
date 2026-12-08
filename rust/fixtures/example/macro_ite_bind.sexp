(program
  (main main (v0 bool) (int 32)
    (let v1 (int 32)
      (if v0
        (do (let v2 (int 32) (lit 1)) (ret v2))
        (do (let v3 (int 32) (lit 2)) (ret v3))))
    (let v4 (int 32) (bvAdd v1 v1))
    (ret v4)))
