(program
  (main main (v0 bool) (prod bool unit)
    (let v1 bool (lit true))
    (let v2 bool (and v0 v1))
    (let v3 unit (lit ()))
    (let v4 (prod bool unit) (pair v2 v3))
    (ret v4)))
