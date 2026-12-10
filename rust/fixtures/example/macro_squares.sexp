(program
  (main main (v0 (int 32)) (int 32)
    (let v1 (int 32) (bvMul v0 v0))
    (let v2 (int 32) (bvMul v0 v0))
    (let v3 (int 32) (bvAdd v1 v2))
    (ret v3)))
