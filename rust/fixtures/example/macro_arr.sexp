(program
  (main main (v0 (int 32)) (int 32)
    (let v1 (array (int 32)) (arrEmpty))
    (let v2 (array (int 32)) (arrPush v1 v0))
    (let v3 (int 32) (arrLen v2))
    (ret v3)))
