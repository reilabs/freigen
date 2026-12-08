(program
  (main main (v0 (prod (int 32) (int 32))) (int 32)
    (let v1 (int 32) (fst v0))
    (let v2 (int 32) (snd v0))
    (let v3 bool (bvULt v1 v2))
    (let v4 (int 32)
      (if v3
        (do (let v5 (int 32) (snd v0)) (ret v5))
        (do (let v6 (int 32) (fst v0)) (ret v6))))
    (ret v4)))
