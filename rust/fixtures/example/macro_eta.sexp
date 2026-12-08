(program
  (define f0 main (v1 (int 32)) (int 32)
    (let v2 (int 32) (lit 1))
    (let v3 (int 32) (bvAdd v1 v2))
    (ret v3))
  (main main (v4 (int 32)) (int 32)
    (let v5 (int 32) (app f0 v4))
    (let v6 (int 32) (app f0 v5))
    (ret v6)))
