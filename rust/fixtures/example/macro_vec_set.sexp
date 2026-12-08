(program
  (main main (v0 (prod (vec 4 (int 32)) (int 32))) (vec 4 (int 32))
    (let v1 (vec 4 (int 32)) (fst v0))
    (let v2 (int 32) (snd v0))
    (let v3 (int 32) (lit 0))
    (let v4 (vec 4 (int 32)) (vecSet v1 v3 v2))
    (let v5 (int 32) (snd v0))
    (let v6 (int 32) (lit 4))
    (let v7 bool (bvULt v5 v6))
    (let v8 (vec 4 (int 32))
      (if v7
        (do
          (let v9 (int 32) (lit 9))
          (let v10 (vec 4 (int 32)) (vecSet v4 v5 v9))
          (ret v10))
        (ret v4)))
    (ret v8)))
