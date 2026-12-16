(program
  (main constraint (v0 (wint 8)) (wint 8)
    (let v1 (int 8) (lit 7))
    (let v2 bool (op (primeEq 8) v1))
    (let v3 (wint 8)
      (if v2
        (do
          (let v4 fwire (op (toNF 8) v0))
          (let v5 fwire (op nfMul v4 v4))
          (let v6 (wint 8) (op (checked (toWI 8)) v5))
          (ret v6))
        (do (let v7 (wint 8) (op (mul 8) v0 v0)) (ret v7))))
    (ret v3)))
