(program
  (define f0 main (v1 (int 32)) (int 32)
    (let v2 (int 32) (bvAdd v1 v1))
    (ret v2))
  (main main (v3 (int 32)) (int 32)
    (let v4 (int 32) (app f0 v3))
    (let v5 (int 32) (app f0 v4))
    (ret v5)))
