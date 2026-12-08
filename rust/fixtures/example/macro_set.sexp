(program
  (main main (v0 (prod (array (int 32)) (int 32))) (array (int 32))
    (let v1 (int 32) (snd v0))
    (let v2 (array (int 32)) (fst v0))
    (let v3 (int 32) (arrLen v2))
    (let v4 bool (bvULt v1 v3))
    (let v5 (array (int 32))
      (if v4
        (do
          (let v6 (array (int 32)) (fst v0))
          (let v7 (int 32) (lit 7))
          (let v8 (array (int 32)) (arrSet v6 v1 v7))
          (ret v8))
        (do (let v9 (array (int 32)) (fst v0)) (ret v9))))
    (ret v5)))
