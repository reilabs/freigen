(program
  (main main (v0 (int 32)) (int 32)
    (let v1 (int 32)
      (op hint v0
        (block body hint (v2 (int 32)) (let v3 (int 32) (bvMul v2 v2)) (ret v3))))
    (ret v1)))
