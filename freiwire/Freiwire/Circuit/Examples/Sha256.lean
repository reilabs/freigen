module

public import Freiwire.Circuit.Lift
public import Freigen.Ast.JoinPoints.Correct
meta import Freiwire.Circuit.Lift
meta import Freigen.Ast.JoinPoints.Correct

public section

set_option linter.concreteInstances false

open Freigen

/-!
The SHA-256 compression function (FIPS 180-4, 6.2.2) on 32-bit witness
integers. `ch` and `maj` use spreads: in a sum of spreads, each 2-bit slot
counts the operands' set bits, so its odd bit is their majority (for two
operands, their `and`), with no carries between slots. The message schedule is
a window of 16 words, shifted each round, so every index is static. Its
printed program is the Rust crate's `sha256` fixture.
-/

namespace Freiwire.Circuit.Examples.Sha256

open Ast Lift

theorem row_lt {r a b : BitVec 32} (hb : b.toNat ≤ 64) (h : r ∈ (a...<b)) : (r / 16).toNat < 4 := by
  have := BitVec.lt_def.mp (Rco.mem_bv.mp h).2
  rw [BitVec.toNat_udiv]
  change r.toNat / 16 < 4
  omega

theorem col_lt (r : BitVec 32) : (r % 16).toNat < 16 := by
  rw [BitVec.toNat_umod]
  change r.toNat % 16 < 16
  omega

variable [ctx : Context]

local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)

/-- The round constants, 16 to a row: literals of 64 elements elaborate into nested `have`s,
which the lift does not read. -/
def K : Vector (Vector (BitVec 32) 16) 4 := #v[
  #v[0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174],
  #v[0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967],
  #v[0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070],
  #v[0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]]

/-- `ch(e, f, g) = (e ∧ f) ⊕ (¬e ∧ g)`, each `and` the odd bits of a sum of spreads. -/
def ch (efg : WI 32 × WI 32 × WI 32) : Circuit (WI 32) := pure <|
  WI.oddBits (efg.1.spread + efg.2.1.spread) ^^^ WI.oddBits ((~~~efg.1).spread + efg.2.2.spread)

/-- `maj(a, b, c)`, the odd bits of the sum of the three spreads. -/
def maj (abc : WI 32 × WI 32 × WI 32) : Circuit (WI 32) := pure <|
  WI.oddBits (abc.1.spread + abc.2.1.spread + abc.2.2.spread)

/-- A round on the working variables, with the schedule word `w` and the constant `k`. -/
def srcRound (x : Vector (WI 32) 8 × WI 32 × BitVec 32) : Circuit (Vector (WI 32) 8) := do
  let s := x.1
  let e := s[4]
  let a := s[0]
  let bigSigma1 := e.rotateRight 6 ^^^ e.rotateRight 11 ^^^ e.rotateRight 25
  let t1 := s[7] + bigSigma1 + (← ch (e, s[5], s[6])) + WI.ofBV x.2.2 + x.2.1
  let bigSigma0 := a.rotateRight 2 ^^^ a.rotateRight 13 ^^^ a.rotateRight 22
  let t2 := bigSigma0 + (← maj (a, s[1], s[2]))
  pure #v[t1 + t2, a, s[1], s[2], s[3] + t1, e, s[5], s[6]]

/-- The window shifted by one word, `w` appended. -/
def shift (x : Vector (WI 32) 16 × WI 32) : Circuit (Vector (WI 32) 16) := do
  let win := x.1
  pure #v[win[1], win[2], win[3], win[4], win[5], win[6], win[7], win[8],
      win[9], win[10], win[11], win[12], win[13], win[14], win[15], x.2]

/-- The compression of the message block `m` into the hash value `h`. -/
def srcCompress (x : Vector (WI 32) 8 × Vector (WI 32) 16) : Circuit (Vector (WI 32) 8) := do
  let mut s := x.1
  let mut win := x.2
  -- Rounds 0 to 15 read the block, rotating the window back to it.
  for hm : r in (0 : BitVec 32)...<16 do
    s ← srcRound (s, win[0], (K[(r / 16).toNat]'(row_lt (by decide) hm))[(r % 16).toNat]'(col_lt r))
    win ← shift (win, win[0])
  -- Rounds 16 to 63 read the schedule, computed as the window shifts.
  for hm : r in (16 : BitVec 32)...<64 do
    let w15 := win[1]
    let w2 := win[14]
    let sigma0 := w15.rotateRight 7 ^^^ w15.rotateRight 18 ^^^ w15 >>> 3
    let sigma1 := w2.rotateRight 17 ^^^ w2.rotateRight 19 ^^^ w2 >>> 10
    let next := sigma1 + win[9] + sigma0 + win[0]
    s ← srcRound (s, win[0], (K[(r / 16).toNat]'(row_lt (by decide) hm))[(r % 16).toNat]'(col_lt r))
    win ← shift (win, next)
  pure #v[x.1[0] + s[0], x.1[1] + s[1], x.1[2] + s[2], x.1[3] + s[3],
    x.1[4] + s[4], x.1[5] + s[5], x.1[6] + s[6], x.1[7] + s[7]]

lift_program liftedSha256 := srcCompress via lift using [K, ch, maj, srcRound, shift]

/--
info: (program
  (define f0 constraint (v1 unit) (vec 4 (vec 16 (int 32)))
    (let v2 (int 32) (lit 1116352408))
    (let v3 (int 32) (lit 1899447441))
    (let v4 (int 32) (lit 3049323471))
    (let v5 (int 32) (lit 3921009573))
    (let v6 (int 32) (lit 961987163))
    (let v7 (int 32) (lit 1508970993))
    (let v8 (int 32) (lit 2453635748))
    (let v9 (int 32) (lit 2870763221))
    (let v10 (int 32) (lit 3624381080))
    (let v11 (int 32) (lit 310598401))
    (let v12 (int 32) (lit 607225278))
    (let v13 (int 32) (lit 1426881987))
    (let v14 (int 32) (lit 1925078388))
    (let v15 (int 32) (lit 2162078206))
    (let v16 (int 32) (lit 2614888103))
    (let v17 (int 32) (lit 3248222580))
    (let v18 (vec 16 (int 32))
      (vecLit v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17))
    (let v19 (int 32) (lit 3835390401))
    (let v20 (int 32) (lit 4022224774))
    (let v21 (int 32) (lit 264347078))
    (let v22 (int 32) (lit 604807628))
    (let v23 (int 32) (lit 770255983))
    (let v24 (int 32) (lit 1249150122))
    (let v25 (int 32) (lit 1555081692))
    (let v26 (int 32) (lit 1996064986))
    (let v27 (int 32) (lit 2554220882))
    (let v28 (int 32) (lit 2821834349))
    (let v29 (int 32) (lit 2952996808))
    (let v30 (int 32) (lit 3210313671))
    (let v31 (int 32) (lit 3336571891))
    (let v32 (int 32) (lit 3584528711))
    (let v33 (int 32) (lit 113926993))
    (let v34 (int 32) (lit 338241895))
    (let v35 (vec 16 (int 32))
      (vecLit v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34))
    (let v36 (int 32) (lit 666307205))
    (let v37 (int 32) (lit 773529912))
    (let v38 (int 32) (lit 1294757372))
    (let v39 (int 32) (lit 1396182291))
    (let v40 (int 32) (lit 1695183700))
    (let v41 (int 32) (lit 1986661051))
    (let v42 (int 32) (lit 2177026350))
    (let v43 (int 32) (lit 2456956037))
    (let v44 (int 32) (lit 2730485921))
    (let v45 (int 32) (lit 2820302411))
    (let v46 (int 32) (lit 3259730800))
    (let v47 (int 32) (lit 3345764771))
    (let v48 (int 32) (lit 3516065817))
    (let v49 (int 32) (lit 3600352804))
    (let v50 (int 32) (lit 4094571909))
    (let v51 (int 32) (lit 275423344))
    (let v52 (vec 16 (int 32))
      (vecLit v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48 v49 v50 v51))
    (let v53 (int 32) (lit 430227734))
    (let v54 (int 32) (lit 506948616))
    (let v55 (int 32) (lit 659060556))
    (let v56 (int 32) (lit 883997877))
    (let v57 (int 32) (lit 958139571))
    (let v58 (int 32) (lit 1322822218))
    (let v59 (int 32) (lit 1537002063))
    (let v60 (int 32) (lit 1747873779))
    (let v61 (int 32) (lit 1955562222))
    (let v62 (int 32) (lit 2024104815))
    (let v63 (int 32) (lit 2227730452))
    (let v64 (int 32) (lit 2361852424))
    (let v65 (int 32) (lit 2428436474))
    (let v66 (int 32) (lit 2756734187))
    (let v67 (int 32) (lit 3204031479))
    (let v68 (int 32) (lit 3329325298))
    (let v69 (vec 16 (int 32))
      (vecLit v53 v54 v55 v56 v57 v58 v59 v60 v61 v62 v63 v64 v65 v66 v67 v68))
    (let v70 (vec 4 (vec 16 (int 32))) (vecLit v18 v35 v52 v69))
    (ret v70))
  (define f71 constraint (v72 (prod (wint 32) (prod (wint 32) (wint 32)))) (wint 32)
    (let v73 (wint 32) (fst v72))
    (let v74 (wint 64) (op (spread 32) v73))
    (let v75 (prod (wint 32) (wint 32)) (snd v72))
    (let v76 (wint 32) (fst v75))
    (let v77 (wint 64) (op (spread 32) v76))
    (let v78 (wint 64) (op (add 64) v74 v77))
    (let v79 (wint 32) (op (oddBits 32) v78))
    (let v80 (wint 32) (fst v72))
    (let v81 (wint 32) (op (not 32) v80))
    (let v82 (wint 64) (op (spread 32) v81))
    (let v83 (prod (wint 32) (wint 32)) (snd v72))
    (let v84 (wint 32) (snd v83))
    (let v85 (wint 64) (op (spread 32) v84))
    (let v86 (wint 64) (op (add 64) v82 v85))
    (let v87 (wint 32) (op (oddBits 32) v86))
    (let v88 (wint 32) (op (xor 32) v79 v87))
    (ret v88))
  (define f89 constraint (v90 (prod (wint 32) (prod (wint 32) (wint 32)))) (wint 32)
    (let v91 (wint 32) (fst v90))
    (let v92 (wint 64) (op (spread 32) v91))
    (let v93 (prod (wint 32) (wint 32)) (snd v90))
    (let v94 (wint 32) (fst v93))
    (let v95 (wint 64) (op (spread 32) v94))
    (let v96 (wint 64) (op (add 64) v92 v95))
    (let v97 (prod (wint 32) (wint 32)) (snd v90))
    (let v98 (wint 32) (snd v97))
    (let v99 (wint 64) (op (spread 32) v98))
    (let v100 (wint 64) (op (add 64) v96 v99))
    (let v101 (wint 32) (op (oddBits 32) v100))
    (ret v101))
  (define f102 constraint (v103 (prod (vec 8 (wint 32)) (prod (wint 32) (int 32)))) (vec 8 (wint 32))
    (let v104 (vec 8 (wint 32)) (fst v103))
    (let v105 (int 32) (lit 4))
    (let v106 (wint 32) (vecGet v104 v105))
    (let v107 (int 32) (lit 0))
    (let v108 (wint 32) (vecGet v104 v107))
    (let v109 (wint 32) (op (rotr 32 6) v106))
    (let v110 (wint 32) (op (rotr 32 11) v106))
    (let v111 (wint 32) (op (xor 32) v109 v110))
    (let v112 (wint 32) (op (rotr 32 25) v106))
    (let v113 (wint 32) (op (xor 32) v111 v112))
    (let v114 (int 32) (lit 5))
    (let v115 (wint 32) (vecGet v104 v114))
    (let v116 (int 32) (lit 6))
    (let v117 (wint 32) (vecGet v104 v116))
    (let v118 (prod (wint 32) (wint 32)) (pair v115 v117))
    (let v119 (prod (wint 32) (prod (wint 32) (wint 32))) (pair v106 v118))
    (let v120 (wint 32) (app f71 v119))
    (let v121 (int 32) (lit 7))
    (let v122 (wint 32) (vecGet v104 v121))
    (let v123 (wint 32) (op (add 32) v122 v113))
    (let v124 (wint 32) (op (add 32) v123 v120))
    (let v125 (prod (wint 32) (int 32)) (snd v103))
    (let v126 (int 32) (snd v125))
    (let v127 (wint 32) (op (embed 32) v126))
    (let v128 (wint 32) (op (add 32) v124 v127))
    (let v129 (prod (wint 32) (int 32)) (snd v103))
    (let v130 (wint 32) (fst v129))
    (let v131 (wint 32) (op (add 32) v128 v130))
    (let v132 (wint 32) (op (rotr 32 2) v108))
    (let v133 (wint 32) (op (rotr 32 13) v108))
    (let v134 (wint 32) (op (xor 32) v132 v133))
    (let v135 (wint 32) (op (rotr 32 22) v108))
    (let v136 (wint 32) (op (xor 32) v134 v135))
    (let v137 (int 32) (lit 1))
    (let v138 (wint 32) (vecGet v104 v137))
    (let v139 (int 32) (lit 2))
    (let v140 (wint 32) (vecGet v104 v139))
    (let v141 (prod (wint 32) (wint 32)) (pair v138 v140))
    (let v142 (prod (wint 32) (prod (wint 32) (wint 32))) (pair v108 v141))
    (let v143 (wint 32) (app f89 v142))
    (let v144 (wint 32) (op (add 32) v136 v143))
    (let v145 (wint 32) (op (add 32) v131 v144))
    (let v146 (int 32) (lit 1))
    (let v147 (wint 32) (vecGet v104 v146))
    (let v148 (int 32) (lit 2))
    (let v149 (wint 32) (vecGet v104 v148))
    (let v150 (int 32) (lit 3))
    (let v151 (wint 32) (vecGet v104 v150))
    (let v152 (wint 32) (op (add 32) v151 v131))
    (let v153 (int 32) (lit 5))
    (let v154 (wint 32) (vecGet v104 v153))
    (let v155 (int 32) (lit 6))
    (let v156 (wint 32) (vecGet v104 v155))
    (let v157 (vec 8 (wint 32))
      (vecLit v145 v108 v147 v149 v152 v106 v154 v156))
    (ret v157))
  (define f158 constraint (v159 (prod (vec 16 (wint 32)) (wint 32))) (vec 16 (wint 32))
    (let v160 (vec 16 (wint 32)) (fst v159))
    (let v161 (int 32) (lit 1))
    (let v162 (wint 32) (vecGet v160 v161))
    (let v163 (int 32) (lit 2))
    (let v164 (wint 32) (vecGet v160 v163))
    (let v165 (int 32) (lit 3))
    (let v166 (wint 32) (vecGet v160 v165))
    (let v167 (int 32) (lit 4))
    (let v168 (wint 32) (vecGet v160 v167))
    (let v169 (int 32) (lit 5))
    (let v170 (wint 32) (vecGet v160 v169))
    (let v171 (int 32) (lit 6))
    (let v172 (wint 32) (vecGet v160 v171))
    (let v173 (int 32) (lit 7))
    (let v174 (wint 32) (vecGet v160 v173))
    (let v175 (int 32) (lit 8))
    (let v176 (wint 32) (vecGet v160 v175))
    (let v177 (int 32) (lit 9))
    (let v178 (wint 32) (vecGet v160 v177))
    (let v179 (int 32) (lit 10))
    (let v180 (wint 32) (vecGet v160 v179))
    (let v181 (int 32) (lit 11))
    (let v182 (wint 32) (vecGet v160 v181))
    (let v183 (int 32) (lit 12))
    (let v184 (wint 32) (vecGet v160 v183))
    (let v185 (int 32) (lit 13))
    (let v186 (wint 32) (vecGet v160 v185))
    (let v187 (int 32) (lit 14))
    (let v188 (wint 32) (vecGet v160 v187))
    (let v189 (int 32) (lit 15))
    (let v190 (wint 32) (vecGet v160 v189))
    (let v191 (wint 32) (snd v159))
    (let v192 (vec 16 (wint 32))
      (vecLit v162 v164 v166 v168 v170 v172 v174 v176 v178 v180 v182 v184 v186 v188 v190 v191))
    (ret v192))
  (main constraint (v193 (prod (vec 8 (wint 32)) (vec 16 (wint 32)))) (vec 8 (wint 32))
    (let v194 (vec 8 (wint 32)) (fst v193))
    (let v195 (vec 16 (wint 32)) (snd v193))
    (let v196 (int 32) (lit 0))
    (let v197 (int 32) (lit 16))
    (let v198 (prod (vec 8 (wint 32)) (vec 16 (wint 32))) (pair v194 v195))
    (let v199 bool (bvULt v196 v197))
    (let v200 (prod (vec 8 (wint 32)) (vec 16 (wint 32)))
      (if v199
        (do
          (let v201 (prod (int 32) (prod (vec 8 (wint 32)) (vec 16 (wint 32))))
            (pair v196 v198))
          (let v202 (prod (int 32) (prod (vec 8 (wint 32)) (vec 16 (wint 32))))
            (loop v201
              (fun (v203 (prod (int 32) (prod (vec 8 (wint 32)) (vec 16 (wint 32)))))
                (let v204 (int 32) (fst v203))
                (let v205 (prod (vec 8 (wint 32)) (vec 16 (wint 32)))
                  (snd v203))
                (let v206 (vec 8 (wint 32)) (fst v205))
                (let v207 (vec 16 (wint 32)) (snd v205))
                (let v208 (int 32) (lit 0))
                (let v209 (wint 32) (vecGet v207 v208))
                (let v210 unit (lit ()))
                (let v211 (vec 4 (vec 16 (int 32))) (app f0 v210))
                (let v212 (int 32) (bvUDiv v204 v197))
                (let v213 (vec 16 (int 32)) (vecGet v211 v212))
                (let v214 (int 32) (bvUMod v204 v197))
                (let v215 (int 32) (vecGet v213 v214))
                (let v216 (prod (wint 32) (int 32)) (pair v209 v215))
                (let v217 (prod (vec 8 (wint 32)) (prod (wint 32) (int 32)))
                  (pair v206 v216))
                (let v218 (vec 8 (wint 32)) (app f102 v217))
                (let v219 (int 32) (lit 0))
                (let v220 (wint 32) (vecGet v207 v219))
                (let v221 (prod (vec 16 (wint 32)) (wint 32)) (pair v207 v220))
                (let v222 (vec 16 (wint 32)) (app f158 v221))
                (let v223 (prod (vec 8 (wint 32)) (vec 16 (wint 32)))
                  (pair v218 v222))
                (let v224 bool (lit true))
                (let v225 (prod (prod (vec 8 (wint 32)) (vec 16 (wint 32))) bool)
                  (pair v223 v224))
                (let v226 (prod (vec 8 (wint 32)) (vec 16 (wint 32)))
                  (fst v225))
                (let v227 bool (snd v225))
                (let v228 (int 32) (lit 1))
                (let v229 (int 32) (bvAdd v204 v228))
                (let v230 bool (bvULt v229 v197))
                (let v231 bool (and v227 v230))
                (let v232 (prod (int 32) (prod (vec 8 (wint 32)) (vec 16 (wint 32))))
                  (pair v229 v226))
                (let v233 (prod (prod (int 32) (prod (vec 8 (wint 32)) (vec 16 (wint 32)))) bool)
                  (pair v232 v231))
                (ret v233))))
          (let v234 (prod (vec 8 (wint 32)) (vec 16 (wint 32))) (snd v202))
          (ret v234))
        (ret v198)))
    (let v235 (vec 8 (wint 32)) (fst v200))
    (let v236 (vec 16 (wint 32)) (snd v200))
    (let v237 (int 32) (lit 16))
    (let v238 (int 32) (lit 64))
    (let v239 (prod (vec 8 (wint 32)) (vec 16 (wint 32))) (pair v235 v236))
    (let v240 bool (bvULt v237 v238))
    (let v241 (prod (vec 8 (wint 32)) (vec 16 (wint 32)))
      (if v240
        (do
          (let v242 (prod (int 32) (prod (vec 8 (wint 32)) (vec 16 (wint 32))))
            (pair v237 v239))
          (let v243 (prod (int 32) (prod (vec 8 (wint 32)) (vec 16 (wint 32))))
            (loop v242
              (fun (v244 (prod (int 32) (prod (vec 8 (wint 32)) (vec 16 (wint 32)))))
                (let v245 (int 32) (fst v244))
                (let v246 (prod (vec 8 (wint 32)) (vec 16 (wint 32)))
                  (snd v244))
                (let v247 (vec 8 (wint 32)) (fst v246))
                (let v248 (vec 16 (wint 32)) (snd v246))
                (let v249 (int 32) (lit 1))
                (let v250 (wint 32) (vecGet v248 v249))
                (let v251 (int 32) (lit 14))
                (let v252 (wint 32) (vecGet v248 v251))
                (let v253 (wint 32) (op (rotr 32 7) v250))
                (let v254 (wint 32) (op (rotr 32 18) v250))
                (let v255 (wint 32) (op (xor 32) v253 v254))
                (let v256 (wint 32) (op (lshr 32 3) v250))
                (let v257 (wint 32) (op (xor 32) v255 v256))
                (let v258 (wint 32) (op (rotr 32 17) v252))
                (let v259 (wint 32) (op (rotr 32 19) v252))
                (let v260 (wint 32) (op (xor 32) v258 v259))
                (let v261 (wint 32) (op (lshr 32 10) v252))
                (let v262 (wint 32) (op (xor 32) v260 v261))
                (let v263 (int 32) (lit 9))
                (let v264 (wint 32) (vecGet v248 v263))
                (let v265 (wint 32) (op (add 32) v262 v264))
                (let v266 (wint 32) (op (add 32) v265 v257))
                (let v267 (int 32) (lit 0))
                (let v268 (wint 32) (vecGet v248 v267))
                (let v269 (wint 32) (op (add 32) v266 v268))
                (let v270 (int 32) (lit 0))
                (let v271 (wint 32) (vecGet v248 v270))
                (let v272 unit (lit ()))
                (let v273 (vec 4 (vec 16 (int 32))) (app f0 v272))
                (let v274 (int 32) (bvUDiv v245 v237))
                (let v275 (vec 16 (int 32)) (vecGet v273 v274))
                (let v276 (int 32) (bvUMod v245 v237))
                (let v277 (int 32) (vecGet v275 v276))
                (let v278 (prod (wint 32) (int 32)) (pair v271 v277))
                (let v279 (prod (vec 8 (wint 32)) (prod (wint 32) (int 32)))
                  (pair v247 v278))
                (let v280 (vec 8 (wint 32)) (app f102 v279))
                (let v281 (prod (vec 16 (wint 32)) (wint 32)) (pair v248 v269))
                (let v282 (vec 16 (wint 32)) (app f158 v281))
                (let v283 (prod (vec 8 (wint 32)) (vec 16 (wint 32)))
                  (pair v280 v282))
                (let v284 bool (lit true))
                (let v285 (prod (prod (vec 8 (wint 32)) (vec 16 (wint 32))) bool)
                  (pair v283 v284))
                (let v286 (prod (vec 8 (wint 32)) (vec 16 (wint 32)))
                  (fst v285))
                (let v287 bool (snd v285))
                (let v288 (int 32) (lit 1))
                (let v289 (int 32) (bvAdd v245 v288))
                (let v290 bool (bvULt v289 v238))
                (let v291 bool (and v287 v290))
                (let v292 (prod (int 32) (prod (vec 8 (wint 32)) (vec 16 (wint 32))))
                  (pair v289 v286))
                (let v293 (prod (prod (int 32) (prod (vec 8 (wint 32)) (vec 16 (wint 32)))) bool)
                  (pair v292 v291))
                (ret v293))))
          (let v294 (prod (vec 8 (wint 32)) (vec 16 (wint 32))) (snd v243))
          (ret v294))
        (ret v239)))
    (let v295 (vec 8 (wint 32)) (fst v241))
    (let v296 (vec 16 (wint 32)) (snd v241))
    (let v297 (vec 8 (wint 32)) (fst v193))
    (let v298 (int 32) (lit 0))
    (let v299 (wint 32) (vecGet v297 v298))
    (let v300 (int 32) (lit 0))
    (let v301 (wint 32) (vecGet v295 v300))
    (let v302 (wint 32) (op (add 32) v299 v301))
    (let v303 (vec 8 (wint 32)) (fst v193))
    (let v304 (int 32) (lit 1))
    (let v305 (wint 32) (vecGet v303 v304))
    (let v306 (int 32) (lit 1))
    (let v307 (wint 32) (vecGet v295 v306))
    (let v308 (wint 32) (op (add 32) v305 v307))
    (let v309 (vec 8 (wint 32)) (fst v193))
    (let v310 (int 32) (lit 2))
    (let v311 (wint 32) (vecGet v309 v310))
    (let v312 (int 32) (lit 2))
    (let v313 (wint 32) (vecGet v295 v312))
    (let v314 (wint 32) (op (add 32) v311 v313))
    (let v315 (vec 8 (wint 32)) (fst v193))
    (let v316 (int 32) (lit 3))
    (let v317 (wint 32) (vecGet v315 v316))
    (let v318 (int 32) (lit 3))
    (let v319 (wint 32) (vecGet v295 v318))
    (let v320 (wint 32) (op (add 32) v317 v319))
    (let v321 (vec 8 (wint 32)) (fst v193))
    (let v322 (int 32) (lit 4))
    (let v323 (wint 32) (vecGet v321 v322))
    (let v324 (int 32) (lit 4))
    (let v325 (wint 32) (vecGet v295 v324))
    (let v326 (wint 32) (op (add 32) v323 v325))
    (let v327 (vec 8 (wint 32)) (fst v193))
    (let v328 (int 32) (lit 5))
    (let v329 (wint 32) (vecGet v327 v328))
    (let v330 (int 32) (lit 5))
    (let v331 (wint 32) (vecGet v295 v330))
    (let v332 (wint 32) (op (add 32) v329 v331))
    (let v333 (vec 8 (wint 32)) (fst v193))
    (let v334 (int 32) (lit 6))
    (let v335 (wint 32) (vecGet v333 v334))
    (let v336 (int 32) (lit 6))
    (let v337 (wint 32) (vecGet v295 v336))
    (let v338 (wint 32) (op (add 32) v335 v337))
    (let v339 (vec 8 (wint 32)) (fst v193))
    (let v340 (int 32) (lit 7))
    (let v341 (wint 32) (vecGet v339 v340))
    (let v342 (int 32) (lit 7))
    (let v343 (wint 32) (vecGet v295 v342))
    (let v344 (wint 32) (op (add 32) v341 v343))
    (let v345 (vec 8 (wint 32))
      (vecLit v302 v308 v314 v320 v326 v332 v338 v344))
    (ret v345)))
-/
#guard_msgs in #eval IO.println (Lift.emit liftedSha256.ast)

/--
info: 'Freiwire.Circuit.Examples.Sha256.liftedSha256.cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms liftedSha256.cert

end Freiwire.Circuit.Examples.Sha256
