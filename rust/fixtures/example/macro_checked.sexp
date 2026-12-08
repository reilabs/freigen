(program
  (main main (v0 (prod (int 8) (int 8))) (int 16)
    (let v1 (int 8) (fst v0))
    (let v2 (int 16) (bvCast v1))
    (let v3 (int 8) (fst v0))
    (let v4 (int 8) (snd v0))
    (let v5 (int 8) (bvNot v4))
    (let v6 bool (bvULe v3 v5))
    (let v7 (int 16)
      (if v6
        (do
          (let v8 (int 8) (snd v0))
          (let v9 (int 8) (uAdd v3 v8))
          (let v10 (int 16) (bvSExt v9))
          (let v11 (int 16) (bvXor v10 v2))
          (ret v11))
        (do
          (let v12 (int 8) (snd v0))
          (let v13 bool (bvSLt v3 v12))
          (let v14 (int 16)
            (if v13 (ret v2) (do (let v15 (int 16) (lit 0)) (ret v15))))
          (ret v14))))
    (ret v7)))
