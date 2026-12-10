(program
  (main constraint (v0 (prod wire wire)) wire
    (let v1 wire (fst v0))
    (let v2 unit (op (rangeCheck 8) v1))
    (let v3 wire (snd v0))
    (let v4 unit (op (rangeCheck 8) v3))
    (let v5 wire (op wAdd v1 v3))
    (let v6 unit (op (rangeCheck 9) v5))
    (ret v5)))
