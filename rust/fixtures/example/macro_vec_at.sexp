(program
  (main main (v0 (prod (vec 4 (int 32)) (int 32))) (int 32)
    (let v1 (int 32) (snd v0))
    (let v2 (int 32) (lit 4))
    (let v3 bool (bvULt v1 v2))
    (let v4 (int 32)
      (if v3
        (do
          (let v5 (vec 4 (int 32)) (fst v0))
          (let v6 (int 32) (vecGet v5 v1))
          (ret v6))
        (do (let v7 (int 32) (lit 0)) (ret v7))))
    (ret v4)))
