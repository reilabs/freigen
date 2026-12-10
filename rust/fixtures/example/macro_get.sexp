(program
  (main main (v0 (prod (array (int 32)) (int 32))) (int 32)
    (let v1 (int 32) (snd v0))
    (let v2 (array (int 32)) (fst v0))
    (let v3 (int 32) (arrLen v2))
    (let v4 bool (bvULt v1 v3))
    (let v5 (int 32)
      (if v4
        (do
          (let v6 (array (int 32)) (fst v0))
          (let v7 (int 32) (arrGet v6 v1))
          (ret v7))
        (do (let v8 (int 32) (lit 0)) (ret v8))))
    (ret v5)))
