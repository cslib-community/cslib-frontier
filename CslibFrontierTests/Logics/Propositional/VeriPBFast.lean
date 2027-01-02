/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.PseudoBoolean.Text
public meta import CslibFrontier.Logics.Propositional.PseudoBoolean.Text
import CslibFrontier.Logics.Propositional.PseudoBoolean.OfLRAT
meta import CslibFrontier.Logics.Propositional.PseudoBoolean.OfLRAT

/-! # Shared VeriPB text fixtures and compiled-checker agreement tests -/

set_option linter.hashCommand false

/-! ## Logics/Propositional/VeriPBAuxFixtures.lean -/

public section
namespace CslibFrontierTests.Logics.Propositional.VeriPBText

/-- The order `u1 ≤ v1` on one bit through the auxiliary variable `$a1`, specified as `¬u1` by two
`red` steps on `$a1`: the definition is `$a1 + v1 >= 1`. Transitivity: the premises are
`S⪯(u, v, a)` (`1`, `2`), `S⪯(v, w, b)` (`3`, `4`), `S⪯(u, w, c)` (`5`, `6`), `O⪯(u, v, a)` (`7`)
and `O⪯(v, w, b)` (`8`), the negated goal is `9`, and their sum `10` is a contradiction.
Reflexivity is numbered after it: the premises `S⪯(u, u, a)` are `11`, `12`, the negated goal is
`13`, and `11 + 13` is a contradiction. -/
@[expose] def notAux : String := "def_order notaux
vars
left u1;
right v1;
aux $a1;
end;
spec
red 1 $a1 1 u1 >= 1 : $a1 -> 1 : subproof
qed;
red 1 ~$a1 1 ~u1 >= 1 : $a1 -> 0 : subproof
qed;
end;
def
1 $a1 1 v1 >= 1;
end;
transitivity
vars
fresh_right w1;
fresh_aux_1 $b1;
fresh_aux_2 $c1;
end;
proof
proofgoal #1
pol 9 5 + 2 + 7 + 4 + 8 +;
qed : 10;
qed;
end;
reflexivity
proof
proofgoal #1
pol 11 13 +;
qed : 14;
qed;
end;
end;
"

/-- A proof for a formula of `m` constraints that defines `notAux` and then takes the steps
`steps`, with no conclusion. -/
def withNotAux (m : ℕ) (steps : String) : String :=
  "pseudo-Boolean proof version 3.0\nf " ++ toString m ++ ";\n" ++ notAux ++ steps ++
    "output NONE;\nconclusion NONE;\nend pseudo-Boolean proof;\n"

/-- `x1 + x2 >= 1`, minimizing `x1 + x2`. -/
@[expose] def sym2Aux : String := "* #variable= 2 #constraint= 1
min: +1 x1 +1 x2 ;
+1 x1 +1 x2 >= 1 ;
"

/-- The symmetric objective `x1 + x2` of `sym2Aux` minimized by `dom` with the swap under
`notAux`, its negated order refuted in `scope geq`, then the solution `x2` of value `1`, whose
improving constraint `8` refutes `1`. -/
@[expose] def domAuxObjProof : String :=
  "pseudo-Boolean proof version 3.0\nf 1;\n" ++ notAux ++ "load_order notaux x1;
dom 1 ~x1 1 x2 >= 1 : x1 -> x2 x2 -> x1 : subproof
scope geq
proofgoal #2
pol 5 4 + 2 +;
qed : 6;
end;
qed;
soli ~x1 x2;
pol 1 8 +;
output NONE;
conclusion BOUNDS 1 : 9 1;
end pseudo-Boolean proof;
"

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB

/-- `u1 ≤ v1` on one bit through the auxiliary variable `$a1` (`notAux` above, as checker
values), over the variables `u1 = 10`, `v1 = 12` and `$a1 = 20`: the specification `$a1 + u1 >= 1`,
`~$a1 + ~u1 >= 1` makes `$a1` the negation of `u1`, and the definition is `$a1 + v1 >= 1`. -/
@[expose] def notAuxO : Order :=
  ⟨[10], [12], [20], [⟨[(1, (20, true)), (1, (10, true))], 1⟩,
    ⟨[(1, (20, false)), (1, (10, false))], 1⟩], [⟨[(1, (20, true)), (1, (12, true))], 1⟩]⟩

/-- The derivation of its specification: `red` steps with the witnesses `$a1 ↦ 1` and `$a1 ↦ 0`
and empty subproofs. -/
@[expose] def notAuxSpec : List SpecStep :=
  [⟨[(20, .one)], some [], none⟩, ⟨[(20, .zero)], some [], none⟩]

/-- Its transitivity proof, with the fresh variables `w1 = 14`, `$b1 = 21` and `$c1 = 22`. -/
@[expose] def notAuxTrans : OrderProof :=
  ⟨[.goal (.hash 1) [.pol [.id 9, .id 5, .add, .id 2, .add, .id 7, .add, .id 4, .add, .id 8,
    .add]] 10], none⟩

/-- Its reflexivity proof, the premises `S⪯(u, u, a)` numbered `11` and `12`. -/
@[expose] def notAuxRefl : OrderProof := ⟨[.goal (.hash 1) [.pol [.id 11, .id 13, .add]] 14], none⟩

/-- The order `lex10` of the VeriPB test instances, elaborated: the lexicographic order on ten
bits, through the auxiliary variables `$a1` … `$a9` (the first bits agree) and `$d1` … `$d10`
(the first bits of `u` are at most those of `v`), specified by 38 `red` steps; the definition is
`$d10 >= 1`. -/
@[expose] def lex10 : String := "def_order lex10
  vars
    left u1 u2 u3 u4 u5 u6 u7 u8 u9 u10;
    right v1 v2 v3 v4 v5 v6 v7 v8 v9 v10;
    aux $a1 $a2 $a3 $a4 $a5 $a6 $a7 $a8 $a9 $d1 $d2 $d3 $d4 $d5 $d6 $d7 $d8 $d9 $d10;
  end;
  spec
red 1 u1 1 ~v1 1 ~$a1 >= 1 : $a1 -> 0 : subproof
    qed;
red 1 ~u1 1 v1 2 $a1 >= 2 : $a1 -> 1 : subproof
    qed;
red 1 u2 1 ~v2 2 $a1 3 ~$a2 >= 3 : $a2 -> 0 : subproof
    qed;
red 1 ~u2 1 v2 2 ~$a1 2 $a2 >= 2 : $a2 -> 1 : subproof
    qed;
red 1 u3 1 ~v3 2 $a2 3 ~$a3 >= 3 : $a3 -> 0 : subproof
    qed;
red 1 ~u3 1 v3 2 ~$a2 2 $a3 >= 2 : $a3 -> 1 : subproof
    qed;
red 1 u4 1 ~v4 2 $a3 3 ~$a4 >= 3 : $a4 -> 0 : subproof
    qed;
red 1 ~u4 1 v4 2 ~$a3 2 $a4 >= 2 : $a4 -> 1 : subproof
    qed;
red 1 u5 1 ~v5 2 $a4 3 ~$a5 >= 3 : $a5 -> 0 : subproof
    qed;
red 1 ~u5 1 v5 2 ~$a4 2 $a5 >= 2 : $a5 -> 1 : subproof
    qed;
red 1 u6 1 ~v6 2 $a5 3 ~$a6 >= 3 : $a6 -> 0 : subproof
    qed;
red 1 ~u6 1 v6 2 ~$a5 2 $a6 >= 2 : $a6 -> 1 : subproof
    qed;
red 1 u7 1 ~v7 2 $a6 3 ~$a7 >= 3 : $a7 -> 0 : subproof
    qed;
red 1 ~u7 1 v7 2 ~$a6 2 $a7 >= 2 : $a7 -> 1 : subproof
    qed;
red 1 u8 1 ~v8 2 $a7 3 ~$a8 >= 3 : $a8 -> 0 : subproof
    qed;
red 1 ~u8 1 v8 2 ~$a7 2 $a8 >= 2 : $a8 -> 1 : subproof
    qed;
red 1 u9 1 ~v9 2 $a8 3 ~$a9 >= 3 : $a9 -> 0 : subproof
    qed;
red 1 ~u9 1 v9 2 ~$a8 2 $a9 >= 2 : $a9 -> 1 : subproof
    qed;
red 1 ~u1 1 v1 1 ~$d1 >= 1 : $d1 -> 0 : subproof
    qed;
red 1 u1 1 ~v1 2 $d1 >= 2 : $d1 -> 1 : subproof
    qed;
red 1 ~u2 1 v2 1 ~$a1 3 $d1 4 ~$d2 >= 4 : $d2 -> 0 : subproof
    qed;
red 1 u2 1 ~v2 1 $a1 3 ~$d1 3 $d2 >= 3 : $d2 -> 1 : subproof
    qed;
red 1 ~u3 1 v3 1 ~$a2 3 $d2 4 ~$d3 >= 4 : $d3 -> 0 : subproof
    qed;
red 1 u3 1 ~v3 1 $a2 3 ~$d2 3 $d3 >= 3 : $d3 -> 1 : subproof
    qed;
red 1 ~u4 1 v4 1 ~$a3 3 $d3 4 ~$d4 >= 4 : $d4 -> 0 : subproof
    qed;
red 1 u4 1 ~v4 1 $a3 3 ~$d3 3 $d4 >= 3 : $d4 -> 1 : subproof
    qed;
red 1 ~u5 1 v5 1 ~$a4 3 $d4 4 ~$d5 >= 4 : $d5 -> 0 : subproof
    qed;
red 1 u5 1 ~v5 1 $a4 3 ~$d4 3 $d5 >= 3 : $d5 -> 1 : subproof
    qed;
red 1 ~u6 1 v6 1 ~$a5 3 $d5 4 ~$d6 >= 4 : $d6 -> 0 : subproof
    qed;
red 1 u6 1 ~v6 1 $a5 3 ~$d5 3 $d6 >= 3 : $d6 -> 1 : subproof
    qed;
red 1 ~u7 1 v7 1 ~$a6 3 $d6 4 ~$d7 >= 4 : $d7 -> 0 : subproof
    qed;
red 1 u7 1 ~v7 1 $a6 3 ~$d6 3 $d7 >= 3 : $d7 -> 1 : subproof
    qed;
red 1 ~u8 1 v8 1 ~$a7 3 $d7 4 ~$d8 >= 4 : $d8 -> 0 : subproof
    qed;
red 1 u8 1 ~v8 1 $a7 3 ~$d7 3 $d8 >= 3 : $d8 -> 1 : subproof
    qed;
red 1 ~u9 1 v9 1 ~$a8 3 $d8 4 ~$d9 >= 4 : $d9 -> 0 : subproof
    qed;
red 1 u9 1 ~v9 1 $a8 3 ~$d8 3 $d9 >= 3 : $d9 -> 1 : subproof
    qed;
red 1 ~u10 1 v10 1 ~$a9 3 $d9 4 ~$d10 >= 4 : $d10 -> 0 : subproof
    qed;
red 1 u10 1 ~v10 1 $a9 3 ~$d9 3 $d10 >= 3 : $d10 -> 1 : subproof
    qed;
  end;
  def
    1 $d10 >= 1;
  end;
  transitivity
    vars
      fresh_right w1 w2 w3 w4 w5 w6 w7 w8 w9 w10;
      fresh_aux_1 $b1 $b2 $b3 $b4 $b5 $b6 $b7 $b8 $b9 $e1 $e2 $e3 $e4 $e5 $e6 $e7 $e8
        $e9 $e10;
      fresh_aux_2 $c1 $c2 $c3 $c4 $c5 $c6 $c7 $c8 $c9 $f1 $f2 $f3 $f4 $f5 $f6 $f7 $f8
        $f9 $f10;
    end;
    proof
      proofgoal #1
        pol 115 4 * 37 +;
        rup 1 $d9 >= 1 : 118 ~;
        pol 118 $d9 w;
        pol 119 4 * 35 +;
        rup 1 $d8 >= 1 : 118 35 ~;
        pol 121 $d8 w;
        pol 122 4 * 33 +;
        rup 1 $d7 >= 1 : 118 35 33 ~;
        pol 124 $d7 w;
        pol 125 4 * 31 +;
        rup 1 $d6 >= 1 : 118 35 33 31 ~;
        pol 127 $d6 w;
        pol 128 4 * 29 +;
        rup 1 $d5 >= 1 : 118 35 33 31 29 ~;
        pol 130 $d5 w;
        pol 131 4 * 27 +;
        rup 1 $d4 >= 1 : 118 35 33 31 29 27 ~;
        pol 133 $d4 w;
        pol 134 4 * 25 +;
        rup 1 $d3 >= 1 : 118 35 33 31 29 27 25 ~;
        pol 136 $d3 w;
        pol 137 4 * 23 +;
        rup 1 $d2 >= 1 : 118 35 33 31 29 27 25 23 ~;
        pol 139 $d2 w;
        pol 140 4 * 21 +;
        rup 1 $d1 >= 1 : 118 35 33 31 29 27 25 23 21 ~;
        pol 142 $d1 w;
        pol 143 19 +;
        pol 116 4 * 75 +;
        rup 1 $e9 >= 1 : 116 75 ~;
        pol 146 $e9 w;
        pol 147 4 * 73 +;
        rup 1 $e8 >= 1 : 116 75 73 ~;
        pol 149 $e8 w;
        pol 150 4 * 71 +;
        rup 1 $e7 >= 1 : 116 75 73 71 ~;
        pol 152 $e7 w;
        pol 153 4 * 69 +;
        rup 1 $e6 >= 1 : 116 75 73 71 69 ~;
        pol 155 $e6 w;
        pol 156 4 * 67 +;
        rup 1 $e5 >= 1 : 116 75 73 71 69 67 ~;
        pol 158 $e5 w;
        pol 159 4 * 65 +;
        rup 1 $e4 >= 1 : 116 75 73 71 69 67 65 ~;
        pol 161 $e4 w;
        pol 162 4 * 63 +;
        rup 1 $e3 >= 1 : 116 75 73 71 69 67 65 63 ~;
        pol 164 $e3 w;
        pol 165 4 * 61 +;
        rup 1 $e2 >= 1 : 116 75 73 71 69 67 65 63 61 ~;
        pol 167 $e2 w;
        pol 168 4 * 59 +;
        rup 1 $e1 >= 1 : 116 75 73 71 69 67 65 63 61 59 ~;
        pol 170 $e1 w;
        pol 171 57 +;
        pol 2 77 + 173 + s;
        pol 40 77 + 145 + s;
        pol 79 u2 w w2 w s;
        pol 176 174 +;
        pol 176 175 +;
        pol 79 $c1 w s;
        pol 178 172 + 179 + 177 2 * + 4 + s;
        pol 177 144 + 179 + 178 2 * + 42 + s;
        pol 81 u3 w w3 w s;
        pol 182 180 +;
        pol 182 181 +;
        pol 81 $c2 w s;
        pol 184 169 + 185 + 183 2 * + 6 + s;
        pol 183 141 + 185 + 184 2 * + 44 + s;
        pol 83 u4 w w4 w s;
        pol 188 186 +;
        pol 188 187 +;
        pol 83 $c3 w s;
        pol 190 166 + 191 + 189 2 * + 8 + s;
        pol 189 138 + 191 + 190 2 * + 46 + s;
        pol 85 u5 w w5 w s;
        pol 194 192 +;
        pol 194 193 +;
        pol 85 $c4 w s;
        pol 196 163 + 197 + 195 2 * + 10 + s;
        pol 195 135 + 197 + 196 2 * + 48 + s;
        pol 87 u6 w w6 w s;
        pol 200 198 +;
        pol 200 199 +;
        pol 87 $c5 w s;
        pol 202 160 + 203 + 201 2 * + 12 + s;
        pol 201 132 + 203 + 202 2 * + 50 + s;
        pol 89 u7 w w7 w s;
        pol 206 204 +;
        pol 206 205 +;
        pol 89 $c6 w s;
        pol 208 157 + 209 + 207 2 * + 14 + s;
        pol 207 129 + 209 + 208 2 * + 52 + s;
        pol 91 u8 w w8 w s;
        pol 212 210 +;
        pol 212 211 +;
        pol 91 $c7 w s;
        pol 214 154 + 215 + 213 2 * + 16 + s;
        pol 213 126 + 215 + 214 2 * + 54 + s;
        pol 93 u9 w w9 w s;
        pol 218 216 +;
        pol 218 217 +;
        pol 93 $c8 w s;
        pol 220 151 + 221 + 219 2 * + 18 + s;
        pol 219 123 + 221 + 220 2 * + 56 + s;
        pol 145 173 +;
        pol 224 96 + s;
        pol 144 172 + 174 + 175 + s 225 3 * +;
        pol 226 98 + s;
        pol 141 169 + 180 + 181 + s 227 3 * +;
        pol 228 100 + s;
        pol 138 166 + 186 + 187 + s 229 3 * +;
        pol 230 102 + s;
        pol 135 163 + 192 + 193 + s 231 3 * +;
        pol 232 104 + s;
        pol 132 160 + 198 + 199 + s 233 3 * +;
        pol 234 106 + s;
        pol 129 157 + 204 + 205 + s 235 3 * +;
        pol 236 108 + s;
        pol 126 154 + 210 + 211 + s 237 3 * +;
        pol 238 110 + s;
        pol 123 151 + 216 + 217 + s 239 3 * +;
        pol 240 112 + s;
        pol 120 148 + 222 + 223 + s 241 3 * +;
        pol 242 114 + s;
        pol 243 117 +;
      qed : 244;
    qed;
  end;
  reflexivity
    proof
      proofgoal #1
        rup >= 1 : 283 264 282 280 278 276 274 272 270 268 266;
      qed : 284;
    qed;
  end;
end;
"

/-- The formula of `dominance_with_aux_vars`: at least one of `x1` … `x10`, and `~x1` … `~x10`. -/
def lex10Opb : String := "* #variable= 10 #constraint= 11
+1 x1 +1 x2 +1 x3 +1 x4 +1 x5 +1 x6 +1 x7 +1 x8 +1 x9 +1 x10 >= 1;
+1 ~x1 >= 1;
+1 ~x2 >= 1;
+1 ~x3 >= 1;
+1 ~x4 >= 1;
+1 ~x5 >= 1;
+1 ~x6 >= 1;
+1 ~x7 >= 1;
+1 ~x8 >= 1;
+1 ~x9 >= 1;
+1 ~x10 >= 1;
"

/-- The formula of the `redundance_non_touching_order` instances: at least one of `x1` …
`x10`. -/
def lex10RedOpb : String := "* #variable= 10 #constraint= 11
+1 x1 +1 x2 +1 x3 +1 x4 +1 x5 +1 x6 +1 x7 +1 x8 +1 x9 +1 x10 >= 1;
"

/-- `dominance_with_aux_vars`, elaborated: auxiliary definitions by `red`, then a `dom` step whose
order goal is proved in `scope leq` and whose negated order is refuted in `scope geq`. -/
def lex10Dom : String := "pseudo-Boolean proof version 3.0\nf 11;\n" ++ lex10 ++
  "load_order lex10 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10;
red 1 x3 1 ~x5 1 ~s1 >= 1 : s1 -> 0 : subproof
qed;
red 1 ~x3 1 x5 2 s1 >= 2 : s1 -> 1 : subproof
qed;
red 1 ~x2 1 x5 2 s1 3 ~s2 >= 3 : s2 -> 0 : subproof
qed;
red 1 x2 1 ~x5 2 ~s1 2 s2 >= 2 : s2 -> 1 : subproof
qed;
red 2 s2 3 ~s3 >= 2 : s3 -> 0 : subproof
qed;
red 2 ~s2 2 s3 >= 1 : s3 -> 1 : subproof
qed;
red 1 ~x3 1 x9 2 s3 3 ~s4 >= 3 : s4 -> 0 : subproof
qed;
red 1 x3 1 ~x9 2 ~s3 2 s4 >= 2 : s4 -> 1 : subproof
qed;
red 1 ~x3 1 x5 1 ~t1 >= 1 : t1 -> 0 : subproof
qed;
red 1 x3 1 ~x5 2 t1 >= 2 : t1 -> 1 : subproof
qed;
red 1 x2 1 ~x5 1 ~s1 3 t1 4 ~t2 >= 4 : t2 -> 0 : subproof
qed;
red 1 ~x2 1 x5 1 s1 3 ~t1 3 t2 >= 3 : t2 -> 1 : subproof
qed;
red 1 ~s2 3 t2 4 ~t3 >= 3 : t3 -> 0 : subproof
qed;
red 1 s2 3 ~t2 3 t3 >= 2 : t3 -> 1 : subproof
qed;
red 1 x3 1 ~x9 1 ~s3 3 t3 4 ~t4 >= 4 : t4 -> 0 : subproof
qed;
red 1 ~x3 1 x9 1 s3 3 ~t3 3 t4 >= 3 : t4 -> 1 : subproof
qed;
red 1 ~s4 3 t4 4 ~t5 >= 3 : t5 -> 0 : subproof
qed;
red 1 s4 3 ~t4 3 t5 >= 2 : t5 -> 1 : subproof
qed;
dom 1 t5 >= 1 : x2 -> x9 x3 -> x5 x5 -> x2 x7 -> x7 x9 -> x3 : subproof
  scope leq
    proofgoal #1
      rup 1 ~$d9 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 $a1 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      pol 51 ~$a1 2 * + s;
      pol 52 89 2 * +;
      rup >= 0 : ~;
      rup >= 0 : ~;
      pol 53 92 2 * +;
      pol 54 93 2 * +;
      rup 1 ~$a3 1 $a4 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 $a3 1 ~$a4 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      pol 57 96 2 * +;
      pol 58 97 2 * +;
      rup 1 ~$a5 1 $a6 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 $a5 1 ~$a6 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      pol 61 100 2 * +;
      pol 62 101 2 * +;
      rup 1 ~$a7 1 $a8 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 $a7 1 ~$a8 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      pol 65 104 2 * +;
      pol 66 105 2 * +;
      rup 1 $d1 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      pol 69 ~$d1 3 * + s;
      pol 72 108 3 * +;
      rup >= 0 : ~;
      rup >= 0 : ~;
      pol 71 111 3 * +;
      pol 72 112 3 * +;
      rup 1 ~$d3 1 $d4 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 $d3 1 ~$d4 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      pol 75 115 3 * +;
      pol 76 116 3 * +;
      rup 1 ~$d5 1 $d6 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 $d5 1 ~$d6 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      pol 79 119 3 * +;
      pol 80 120 3 * +;
      rup 1 $d2 1 ~s1 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 $d3 1 ~s2 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 $d5 1 ~s3 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 $d7 1 ~s4 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 ~$a2 1 t1 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 ~$a3 1 t2 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 ~$a5 1 t3 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 ~$a7 1 t4 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 $d2 1 ~t1 1 t2 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 $d3 1 ~t2 1 t3 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 $d5 1 ~t3 1 t4 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 $d7 1 ~t4 1 t5 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 ~$d2 1 $d3 1 t1 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 ~$d3 1 $d5 1 t2 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 ~$d5 1 $d7 1 t3 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 ~$d7 1 $d9 1 t4 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 $d2 1 t1 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 $d3 1 t2 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 $d5 1 t3 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 $d7 1 t4 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 $d9 1 t5 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
    qed : 144;
  end;
  scope geq
    proofgoal #2
      rup 1 ~$d9 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 $a1 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      pol 147 ~$a1 2 * + s;
      pol 148 185 2 * +;
      rup >= 0 : ~;
      rup >= 0 : ~;
      pol 149 188 2 * +;
      pol 150 189 2 * +;
      rup 1 ~$a3 1 $a4 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 $a3 1 ~$a4 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      pol 153 192 2 * +;
      pol 154 193 2 * +;
      rup 1 ~$a5 1 $a6 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 $a5 1 ~$a6 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      pol 157 196 2 * +;
      pol 158 197 2 * +;
      rup 1 ~$a7 1 $a8 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 $a7 1 ~$a8 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      pol 161 200 2 * +;
      pol 162 201 2 * +;
      rup 1 $d1 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      pol 165 ~$d1 3 * + s;
      pol 168 204 3 * +;
      rup >= 0 : ~;
      rup >= 0 : ~;
      pol 167 207 3 * +;
      pol 168 208 3 * +;
      rup 1 ~$d3 1 $d4 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 $d3 1 ~$d4 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      pol 171 211 3 * +;
      pol 172 212 3 * +;
      rup 1 ~$d5 1 $d6 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 $d5 1 ~$d6 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      pol 175 215 3 * +;
      pol 176 216 3 * +;
      rup 1 ~$a2 1 s1 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 ~$a3 1 s2 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 ~$a5 1 s3 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 ~$a7 1 s4 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 $d2 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 $d3 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 $d5 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup 1 $d7 >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
      rup >= 1 : 11 10 9 8 7 6 5 4 3 2 1;
    qed : 227;
  end;
qed;
output NONE ;
conclusion NONE;
end pseudo-Boolean proof;
"

/-- `redundance_non_touching_order`, elaborated: a `red` step whose witness leaves the order
alone. -/
def lex10Red : String := "pseudo-Boolean proof version 3.0\nf 1;\n" ++ lex10 ++
  "load_order lex10 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10;
red 1 x3 1 ~x5 3 ~s1 >= 3 : s1 -> 0 : subproof
qed;
output NONE ;
conclusion NONE;
end pseudo-Boolean proof;
"

/-- `redundance_non_touching_order_explicit_subproof`, elaborated: the same step with its order
goal proved in `scope leq`. -/
def lex10RedSub : String := "pseudo-Boolean proof version 3.0\nf 1;\n" ++ lex10 ++
  "load_order lex10 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10;
red 1 x3 1 ~x5 3 ~s1 >= 3 : s1 -> 0 : subproof
  scope leq
    proofgoal #2
      rup >= 1 : 41 22 40 38 36 34 32 30 28 26 24;
    qed : 42;
  end;
qed;
output NONE ;
conclusion NONE;
end pseudo-Boolean proof;
"

/-! ## Logics/Propositional/VeriPBDomFixtures.lean -/

/-- The lexicographic order on two bits, `(u1, u2) ⪯ (v1, v2)` when `2 u1 + u2 ≤ 2 v1 + v2`:
the constraint `-2 u1 - u2 + 2 v1 + v2 >= 0`, with `u1, u2, v1, v2` the variables `10`–`13`. -/
@[expose] def lex2 : Order :=
  ⟨[10, 11], [12, 13], [], [],
    [⟨[(2, (10, false)), (1, (11, false)), (2, (12, true)), (1, (13, true))], 3⟩]⟩

/-- Transitivity, with the fresh right variables `14`, `15`: the premises `O⪯(u, v)` and
`O⪯(v, w)` are `1` and `2`, the negated goal `#1` is `3`, and their sum `4` is a
contradiction. -/
@[expose] def lex2Trans : OrderProof :=
  ⟨[.goal (.hash 1) [.pol [.id 1, .id 2, .add, .id 3, .add]] 4], none⟩

/-- Reflexivity, numbered after transitivity: the goal `O⪯(u, u)` is trivial, and its negation
`5` is itself a contradiction. -/
@[expose] def lex2Refl : OrderProof := ⟨[.goal (.hash 1) [] 5], none⟩


/-- PHP(3, 2) in OPB: pigeon `i` in hole `j` is `x(2i+j+1)`. -/
@[expose] def php32 : String := "* #variable= 6 #constraint= 9
+1 x1 +1 x2 >= 1 ;
+1 x3 +1 x4 >= 1 ;
+1 x5 +1 x6 >= 1 ;
+1 ~x1 +1 ~x3 >= 1 ;
+1 ~x1 +1 ~x5 >= 1 ;
+1 ~x3 +1 ~x5 >= 1 ;
+1 ~x2 +1 ~x4 >= 1 ;
+1 ~x2 +1 ~x6 >= 1 ;
+1 ~x4 +1 ~x6 >= 1 ;
"

/-- The lexicographic order on four bits, `u ⪯ v` when `u ≤ v` as binary numbers. Transitivity:
the premises `O⪯(u, v)` and `O⪯(v, w)` are `1` and `2`, the negated goal is `3`, and the sum `4`
is a contradiction. Reflexivity is numbered after it: the negated goal `5` is a contradiction. -/
@[expose] def lex4 : String := "def_order lex4
vars
left u1 u2 u3 u4;
right v1 v2 v3 v4;
aux;
end;
def
-8 u1 -4 u2 -2 u3 -1 u4 8 v1 4 v2 2 v3 1 v4 >= 0;
end;
transitivity
vars
fresh_right w1 w2 w3 w4;
end;
proof
proofgoal #1
pol 1 2 + 3 +;
qed : 4;
qed;
end;
reflexivity
proof
proofgoal #1
qed : 5;
qed;
end;
end;
"

/-- PHP(3, 2) with symmetry breaking (§5.4.2): `lex4` loaded over the variables of pigeons `1`
and `2`, and the lex-leader constraint of swapping them, `z ⪯ z∘σ`, derived by `dom` with the
swap. `¬C` is `10`, goal `#2` adds `O⪯(z, z↾ω)` as `11`, `10 + 11` is the contradiction `12`; the
core goals are the swapped input constraints, which are in the database, and goal `#1` follows
from `¬C`. Then the cutting-planes refutation. VeriPB 3.0.2 and CakePB accept. -/
@[expose] def domPhp32 : String := "pseudo-Boolean proof version 3.0
f 9;
" ++ lex4 ++ "load_order lex4 x1 x2 x3 x4;
dom -6 x1 -3 x2 6 x3 3 x4 >= 0 : x1 -> x3 x2 -> x4 x3 -> x1 x4 -> x2 : subproof
proofgoal #2
pol 10 11 +;
qed : 12;
qed;
pol 4 5 + 6 + 2 d;
pol 7 8 + 9 + 2 d;
pol 1 2 + 3 + 14 + 15 +;
output NONE;
conclusion UNSAT : 16;
end pseudo-Boolean proof;
"

/-! ## Logics/Propositional/VeriPBOutputFixtures.lean -/

/-- The test instance `decision_output` of the VeriPB repository (MIT/Apache-2.0): three
pairwise at-most-one clauses. -/
@[expose] def amo3 : String := "* #variable= 3 #constraint= 3
1 ~x1 1 ~x2 >= 1 ;
1 ~x1 1 ~x3 >= 1 ;
1 ~x2 1 ~x3 >= 1 ;
"

/-- Its proof, elaborated by VeriPB: the cardinality constraint `4`, a fresh variable `y1` defined
by the `red` steps `6` and `8`, and the constraint `9`; the core set is `1`–`4`, `8` and `9`. -/
@[expose] def amo3Proof : String := "pseudo-Boolean proof version 3.0
f 3;
pol 1 2 + 3 + 2 d;
core id 4;
red 1 ~x1 1 ~x2 1 ~x3 3 ~y1 >= 3 : y1 -> 0 : subproof
qed;
red 1 x1 1 x2 1 x3 1 y1 >= 1 : y1 -> 1 : subproof
qed;
core id 8;
pol 4 2 * 6 + 3 d;
core id 9;
output EQUISATISFIABLE FILE;
conclusion NONE;
end pseudo-Boolean proof;
"

/-- The output formula of `decision_output`: the core set, in another order. -/
@[expose] def amo3Out : String := "* #variable= 4 #constraint= 7
1 ~x1 1 ~x2 >= 1 ;
1 ~x1 1 ~x3 >= 1 ;
1 ~x2 1 ~x3 >= 1 ;
1 ~x1 1 ~x2 1 ~x3 >= 2 ;
1 x1 1 x2 1 x3 1 y1 >= 1 ;
1 ~x1 1 ~x2 1 ~x3 1 ~y1 >= 3 ;
"

/-- The test instance `optimization_output_opposing_lits_objective` of the VeriPB repository:
`amo3`, maximizing the number of true variables. -/
@[expose] def amo3Opt : String := "* #variable= 3 #constraint= 3
min: 1 ~x1 1 ~x2 1 ~x3 ;
1 ~x1 1 ~x2 >= 1 ;
1 ~x1 1 ~x3 >= 1 ;
1 ~x2 1 ~x3 >= 1 ;
"

/-- Its proof, elaborated by VeriPB: the objective becomes `y1 + 2` (`obju`), and the optimal
solution, of value `2`, is logged; the improving constraint `14` is `~y1 >= 2`. -/
@[expose] def amo3OptProof : String := "pseudo-Boolean proof version 3.0
f 3;
pol 1 2 + 3 + 2 d;
core id 4;
red 1 ~x1 1 ~x2 1 ~x3 3 ~y1 >= 3 : y1 -> 0 : subproof
qed;
red 1 x1 1 x2 1 x3 1 y1 >= 1 : y1 -> 1 : subproof
qed;
core id 8;
pol 4 2 * 6 + 3 d;
core id 9;
obju new 1 y1 2 : subproof
  proofgoal #1
    pol 10 8 + ;
  qed : 11;
  proofgoal #2
    pol 12 9 + ;
  qed : 13;
qed;
soli x1 ~x2 ~x3 ~y1;
output EQUIOPTIMAL FILE;
conclusion BOUNDS 2 : 14 2;
end pseudo-Boolean proof;
"

/-- The output formula, with the objective `y1 + 2x1 + 2~x1`, that is `y1 + 2`. -/
@[expose] def amo3OptOut : String := "* #variable= 4 #constraint= 8
min: 1 y1 2 x1 2 ~x1 ;
1 ~x1 1 ~x2 >= 1 ;
1 ~x1 1 ~x3 >= 1 ;
1 ~x2 1 ~x3 >= 1 ;
1 ~x1 1 ~x2 1 ~x3 >= 2 ;
1 x1 1 x2 1 x3 1 y1 >= 1 ;
1 ~x1 1 ~x2 1 ~x3 1 ~y1 >= 3 ;
1 ~y1 >= 2 ;
"

/-! ## Logics/Propositional/VeriPBPresFixtures.lean -/

/-- Four constraints over `x1` … `x4`, preserving `x1` and `x3`. -/
def pres4 : String := "* #variable= 5 #constraint= 4
preserved: x1 x3 ;
1 x1 +1 x2 >= 1 ;
1 x2 +1 x3 >= 1 ;
1 x1 +1 x3 +1 x4 >= 1 ;
1 x1 +1 x3 -1 x4 >= 0 ;
"

/-- The same constraints with `x5 ⇔ x1` (`5`, `6`), preserving `x1`, `x3` and `x5`. -/
@[expose] def pres4Rm : String := "* #variable= 5 #constraint= 6
preserved: x1 x3 x5 ;
1 x1 +1 x2 >= 1 ;
1 x2 +1 x3 >= 1 ;
1 x1 +1 x3 +1 x4 >= 1 ;
1 x1 +1 x3 -1 x4 >= 0 ;
1 ~x5 1 x1 >= 1 ;
1 x5 1 ~x1 >= 1 ;
"

/-- A proof for a formula of `m` constraints taking the steps `steps`, with no conclusion. -/
def presProof (m : ℕ) (steps : String) : String :=
  "pseudo-Boolean proof version 3.0\nf " ++ toString m ++ ";\n" ++ steps ++
    "output NONE;\nconclusion NONE;\nend pseudo-Boolean proof;\n"

/-- For `pres4`: define `x5 ⇔ x1` by two `red` steps on `x5`, moved to the core set as `6` and
`8`. -/
def defX5 : String := "red 1 x1 1 ~x5 >= 1 : x5 -> 0 : subproof
qed;
core id 6;
red 1 ~x1 1 x5 >= 1 : x5 -> 1 : subproof
qed;
core id 8;
"

/-- `preserved_add x5 : x1 >= 1` after `defX5`: goal `#1`, `x5 ⇒ x1`, negated as `9`, and goal
`#2`, `x5 ⇐ x1`, negated as `11`, refuted with the core constraints `6` and `8`. -/
def addX5 : String := "preserved_add x5 : 1 x1 >= 1 : subproof
proofgoal #1
pol 9 6 +;
qed : 10;
proofgoal #2
pol 11 8 +;
qed : 12;
qed;
"

/-- For `pres4Rm`: `preserved_rm x5 : x1 >= 1`, goal `#1`, `x5 ⇒ x1`, negated as `7`, and goal
`#2`, `x5 ⇐ x1`, negated as `9`, refuted with the input constraints `5` and `6`. -/
@[expose] def rmX5 : String := "preserved_rm x5 : 1 x1 >= 1 : subproof
proofgoal #1
pol 7 5 +;
qed : 8;
proofgoal #2
pol 9 6 +;
qed : 10;
qed;
"

/-- `red x5 + ~x1 >= 1 : x5 -> x1`, whose witness moves `x5`: it maps the constraint and both
definitions of `x5 ⇔ x1` to trivially true ones, so it is accepted exactly when `x5` is not
preserved. -/
def moveX5 : String := "red 1 x5 1 ~x1 >= 1 : x5 -> x1 : subproof
qed;
"

/-- For `pres4Rm`: log the solution `x1 ~x2 x3 x4 x5`, excluding its projection by `7`, then
remove `x5` by `preserved_rm x5 : x1 >= 1`, whose goals are refuted with `5` and `6`; the one
logged projection gives `ENUMERATION_PARTIAL 1`. VeriPB and CakePB accept. -/
@[expose] def enumAfterRm : String := "pseudo-Boolean proof version 3.0
f 6;
solx x1 ~x2 x3 x4 x5;
preserved_rm x5 : 1 x1 >= 1 : subproof
proofgoal #1
pol 8 5 +;
qed : 9;
proofgoal #2
pol 10 6 +;
qed : 11;
qed;
output NONE;
conclusion ENUMERATION_PARTIAL 1;
end pseudo-Boolean proof;
"

/-- An `EQUIENUMERABLE` output of `pres4Rm` itself, after the steps `steps`. -/
@[expose] def presEnumOut (steps : String) : String :=
  "pseudo-Boolean proof version 3.0\nf 6;\n" ++ steps ++
    "output EQUIENUMERABLE FILE;\nconclusion NONE;\nend pseudo-Boolean proof;\n"

/-- For `pres4Rm`, after `rmX5`: `preserved_add x5 : x1 >= 1` adds `x5` back, its goals negated
as `11` and `13` and refuted with `5` and `6`. -/
def readdX5 : String := "preserved_add x5 : 1 x1 >= 1 : subproof
proofgoal #1
pol 11 5 +;
qed : 12;
proofgoal #2
pol 13 6 +;
qed : 14;
qed;
"

/-- For `pres4Rm`, after `rmX5`: delete the definition `5`, `6` of `x5` by checked deletions with
witnesses on `x5`, which is no longer preserved, numbered `11` and `12`. -/
@[expose] def freeX5 : String := "delc 5 : x5 -> x1 : subproof
qed delc;
delc 6 : x5 -> 1 : subproof
qed delc;
"

/-- The core set after `rmX5` and `freeX5`: the first four constraints, preserving `x1` and
`x3`. -/
def pres4Free : String := "* #variable= 5 #constraint= 4
preserved: x1 x3 ;
1 x1 +1 x2 >= 1 ;
1 x2 +1 x3 >= 1 ;
1 x1 +1 x3 +1 x4 >= 1 ;
1 x1 +1 x3 -1 x4 >= 0 ;
"

/-- `pres4Free` still preserving `x5`, which no constraint mentions any more. -/
@[expose] def pres4FreeX5 : String := "* #variable= 5 #constraint= 4
preserved: x1 x3 x5 ;
1 x1 +1 x2 >= 1 ;
1 x2 +1 x3 >= 1 ;
1 x1 +1 x3 +1 x4 >= 1 ;
1 x1 +1 x3 -1 x4 >= 0 ;
"

/-- For `pres4Rm`, after `rmX5`: `freeX5`, then define `x5 ⇔ ~x1` by two `red` steps on `x5`,
moved to the core set as `14` and `16` (the goal of `14` under the second witness follows from the
negated constraint `15`), and add `x5` back by `preserved_add x5 : ~x1 >= 1`, its goals negated as
`17` and `19` and refuted with `14` and `16`. -/
@[expose] def flipX5 : String := freeX5 ++ "red 1 ~x5 1 ~x1 >= 1 : x5 -> 0 : subproof
qed;
core id 14;
red 1 x5 1 x1 >= 1 : x5 -> 1 : subproof
qed;
core id 16;
preserved_add x5 : 1 ~x1 >= 1 : subproof
proofgoal #1
pol 17 14 +;
qed : 18;
proofgoal #2
pol 19 16 +;
qed : 20;
qed;
epreserved x1 x3 x5;
"

/-- The core set after `rmX5` and `flipX5`: the first four constraints and `x5 ⇔ ~x1`,
preserving `x1`, `x3` and `x5`. -/
@[expose] def pres4Flip : String := "* #variable= 5 #constraint= 6
preserved: x1 x3 x5 ;
1 x1 +1 x2 >= 1 ;
1 x2 +1 x3 >= 1 ;
1 x1 +1 x3 +1 x4 >= 1 ;
1 x1 +1 x3 -1 x4 >= 0 ;
1 ~x5 1 ~x1 >= 1 ;
1 x5 1 x1 >= 1 ;
"

end CslibFrontierTests.Logics.Propositional.VeriPBText
end

/-! ## Logics/Propositional/VeriPBFast.lean -/

public section
namespace CslibFrontierTests.Logics.Propositional.VeriPBFast

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB Cslib.Logic.PL.VeriPB.Text
open CslibFrontierTests.Logics.Propositional.VeriPBText



/-- The compiled and the reference runs of `P` reach the same final state, or both reject. -/
def agree (F : List PBConstr) (obj : Option Objective) (pres : Option (List ℕ))
    (P : RedProof) : Bool :=
  runTopFastState F obj pres P.steps == runTop F obj (State.init F obj pres) P.steps

/-- The proof text `pbp` with its output section, if any, replaced by `output NONE;`, so that
`parseProof` reads it. -/
def noOutput (pbp : String) : String :=
  "\n".intercalate ((pbp.splitOn "\n").map fun l =>
    if l.startsWith "output " then "output NONE;" else l)

/-- `agree` on the OPB instance `opb` and the proof text `pbp`; `false` if either fails to
parse. -/
def agreeOPB (opb pbp : String) : Bool :=
  match parseOPB opb with
  | some I =>
    match parseProof I.constraints.length 1000 (noOutput pbp) with
    | some P => agree I.constraints I.objective I.preserved P
    | none => false
  | none => false

/-- `agree` on the DIMACS formula `cnf` and the proof text `pbp`. -/
def agreeDIMACS (cnf pbp : String) : Bool :=
  match parseDIMACS cnf with
  | some φ =>
    match parseProof φ.length 1000 pbp with
    | some P => agree (φ.map Clause.toPB) none none P
    | none => false
  | none => false

/-! ### Shared fixtures

The other text and redundance fixtures are checked in
`CslibFrontierTests.Logics.Propositional.VeriPBText`. -/

#guard agreeOPB php32 domPhp32
#guard agreeOPB amo3 amo3Proof
#guard agreeOPB amo3Opt amo3OptProof
#guard agreeOPB sym2Aux domAuxObjProof
#guard agreeOPB pres4Rm enumAfterRm
#guard agreeOPB lex10Opb lex10Dom
#guard agreeOPB lex10RedOpb lex10Red
#guard agreeOPB lex10RedOpb lex10RedSub

/-! ### Synthetic proofs -/

/-- The clauses `xᵢ + xᵢ₊₁ ≥ 1` and `~xᵢ + ~xᵢ₊₁ ≥ 1` for `i < n`, numbered `1, …, 2n`. -/
def chain (n : ℕ) : List PBConstr :=
  (List.range n).flatMap fun i =>
    [⟨[(1, (i, true)), (1, (i + 1, true))], 1⟩, ⟨[(1, (i, false)), (1, (i + 1, false))], 1⟩]

/-- Sums of neighbouring clauses, saturated and divided, with deletions of every kind
interleaved, a deletion of a deleted number, a redundance step and strengthening-to-core mode,
which the compiled checker hands to the reference step. -/
def mixed (n : ℕ) : List TopStep :=
  ((List.range n).flatMap fun i =>
    [.step (.pol [.id (2 * i + 1), .id (2 * i + 2), .add, .sat, .div 2]),
      .step (.rup ⟨[(1, (i, true)), (1, (i + 1, true))], 1⟩ [.neg, .id (2 * i + 1)]),
      .deld [2 * n + 2 * i + 2], .step (.del [2 * n + 2 * i + 1])]) ++
  [.delc [1], .core [2], .strengthenToCore true,
    .red ⟨[(1, (1000, true))], 1⟩ [(1000, .one)] none none,
    .strengthenToCore false, .delc [3], .step (.del [5]),
    .step (.rup ⟨[(1, (2, false)), (1, (3, false))], 1⟩ [.neg, .id 6]), .delc [6, 6]]

#guard agree (chain 5) none none ⟨mixed 5, .noClaim⟩
#guard agree (chain 40) none none ⟨mixed 40, .noClaim⟩
#guard agree (chain 40) none none ⟨(mixed 40).dropLast, .noClaim⟩
#guard (runTopFastState (chain 40) none none (mixed 40).dropLast).isSome
#guard (runTopFastState (chain 40) none none (mixed 40)).isNone
#guard agree (chain 3) none none ⟨[.step (.del [7])], .noClaim⟩
#guard agree (chain 3) none none ⟨[.deld [1, 2, 1]], .noClaim⟩
#guard checkRedFast (chain 40) none ⟨mixed 40, .noClaim⟩ ==
  (runTop (chain 40) none (State.init (chain 40) none none) (mixed 40)).isSome

/-! ### Compiled `PBConstr` and `CNF.toVeriPB` backend regressions -/

private def sampleDupConstr : PBConstr :=
  ⟨[(3, (1, true)), (2, (2, false)), (5, (1, false)), (4, (3, true)),
    (2, (2, true)), (1, (4, false)), (3, (4, true))], 5⟩

#guard PBConstr.toLinear sampleDupConstr.terms ==
  PBConstr.toLinearImpl sampleDupConstr.terms
#guard PBConstr.toLinear sampleDupConstr.terms == [(4, 2), (2, 0), (3, 4), (1, -2)]
#guard sampleDupConstr.normalize == sampleDupConstr.normalizeImpl
#guard sampleDupConstr.normalize ==
  ⟨[(2, (4, true)), (4, (3, true)), (2, (1, false))], 0⟩
#guard sampleDupConstr.add sampleDupConstr == sampleDupConstr.addImpl sampleDupConstr
#guard sampleDupConstr.mul 0 == sampleDupConstr.mulImpl 0
#guard sampleDupConstr.mul 0 == ⟨[], 0⟩
#guard sampleDupConstr.mul 3 == sampleDupConstr.mulImpl 3
#guard sampleDupConstr.div 0 == sampleDupConstr.divImpl 0
#guard sampleDupConstr.div 0 == ⟨[], 0⟩
#guard sampleDupConstr.div 2 == sampleDupConstr.divImpl 2
#guard sampleDupConstr.saturate == sampleDupConstr.saturateImpl
#guard (⟨[(5, (1, true)), (2, (2, false))], 1⟩ : PBConstr).saturate ==
  (⟨[(5, (1, true)), (2, (2, false))], 1⟩ : PBConstr).saturateImpl
#guard sampleDupConstr.weaken 3 == sampleDupConstr.weakenImpl 3
#guard sampleDupConstr.weaken 99 == sampleDupConstr.weakenImpl 99
#guard sampleDupConstr.negate == sampleDupConstr.negateImpl

private def bigOverlapConstr (n : ℕ) : PBConstr :=
  let t1 := (List.range n).map fun i => (i + 3, (i, true))
  let t2 := (List.range n).map fun i => (2, (i, false))
  let t3 := (List.range n).map fun i => (1, (i + n, false))
  ⟨t1 ++ t2 ++ t3, 5 * n⟩

private def bigConstrBenchOk (n : ℕ) : Bool :=
  let c := bigOverlapConstr n
  let norm := c.normalize
  let added := c.add c
  let scaled := c.mul 3
  let halved := scaled.div 2
  let sat := halved.saturate
  let wk := sat.weaken 0
  let neg := wk.negate
  norm == c.normalizeImpl &&
    norm.terms.length == 2 * n &&
    norm.degree == 3 * n &&
    added == c.addImpl c &&
    added.terms.length == 2 * n &&
    scaled == c.mulImpl 3 &&
    halved == scaled.divImpl 2 &&
    halved.terms.length == 2 * n &&
    sat == halved.saturateImpl &&
    sat.terms.length == 2 * n &&
    wk == sat.weakenImpl 0 &&
    wk.terms.length == 2 * n - 1 &&
    neg == wk.negateImpl &&
    c.div 0 == ⟨[], 0⟩ &&
    c.mul 0 == ⟨[], 0⟩ &&
    (⟨norm.terms, 0⟩ : PBConstr).saturate == ⟨[], 0⟩

#guard bigConstrBenchOk 600

mutual

private def stepEq : Step → Step → Bool
  | .pol ops₁, .pol ops₂ => ops₁ == ops₂
  | .rup c₁ h₁, .rup c₂ h₂ => c₁ == c₂ && h₁ == h₂
  | .rupSearch c₁, .rupSearch c₂ => c₁ == c₂
  | .pbc c₁ s₁ q₁, .pbc c₂ s₂ q₂ => c₁ == c₂ && stepsEq s₁ s₂ && q₁ == q₂
  | .del d₁, .del d₂ => d₁ == d₂
  | _, _ => false

private def stepsEq : List Step → List Step → Bool
  | [], [] => true
  | s₁ :: t₁, s₂ :: t₂ => stepEq s₁ s₂ && stepsEq t₁ t₂
  | _, _ => false

end

private def proofEq (p₁ p₂ : Proof) : Bool :=
  stepsEq p₁.steps p₂.steps && p₁.conclusion == p₂.conclusion

private def lratEdgeCasesOk : Bool :=
  let shadowCert : List Std.Tactic.BVDecide.LRAT.IntAction :=
    [.addRup 5 #[1] #[5, 99],
     .del #[7, 5, 7, 42],
     .addRup 8 #[-1] #[3],
     .addEmpty 9 #[8, 5]]
  let shadowRen : List (ℕ × ℕ) := [(5, 10), (3, 9), (5, 2), (7, 1)]
  let shadowP := CNF.toVeriPBAux shadowRen 11 shadowCert
  let ratCert : List Std.Tactic.BVDecide.LRAT.IntAction :=
    [.addRup 4 #[1] #[1],
     .addRat 5 #[2] (1, true) #[1] #[],
     .addEmpty 6 #[4]]
  let ratP := CNF.toVeriPBAux [(1, 1)] 2 ratCert
  proofEq shadowP (CNF.toVeriPBAuxImpl shadowRen 11 shadowCert) &&
    stepsEq shadowP.steps
      [.rup (Clause.toPB [(0, true)]) [.neg, .id 10, .id 0],
       .del [11, 10, 2, 1],
       .rup (Clause.toPB [(0, false)]) [.neg, .id 9],
       .rup (Clause.toPB []) [.id 12, .id 0]] &&
    shadowP.conclusion == 13 &&
    proofEq ratP (CNF.toVeriPBAuxImpl [(1, 1)] 2 ratCert) &&
    proofEq ratP ⟨[.rup (Clause.toPB [(0, true)]) [.neg, .id 1]], 0⟩

#guard lratEdgeCasesOk

private def chainLrupFormula (n : ℕ) : CNF ℕ :=
  [(0, true)] ::
    ((List.range n).map fun i => [(i, false), (i + 1, true)]) ++
    [[(n, false)]]

private def chainLrupCert (n : ℕ) : Array Std.Tactic.BVDecide.LRAT.IntAction :=
  let baseId := n + 3
  let rupSteps : List Std.Tactic.BVDecide.LRAT.IntAction := (List.range n).flatMap fun i =>
    let prevId := if i == 0 then 1 else baseId + i - 1
    let impId := i + 2
    let newId := baseId + i
    let step : Std.Tactic.BVDecide.LRAT.IntAction :=
      .addRup newId #[(i + 1 : Int) + 1] #[impId, prevId]
    if i > 0 then [step, .del #[prevId, impId]] else [step]
  let lastUnit := if n == 0 then 1 else baseId + n - 1
  (rupSteps ++ [Std.Tactic.BVDecide.LRAT.Action.addEmpty (baseId + n) #[lastUnit, n + 2]]).toArray

private def lrupBenchOk (n : ℕ) : Bool :=
  let φ := chainLrupFormula n
  let cert := chainLrupCert n
  let P := φ.toVeriPB cert
  proofEq P (φ.toVeriPBImpl cert) &&
    P.steps.length == cert.size &&
    VeriPB.check (φ.map Clause.toPB) P

#guard lrupBenchOk 30
#guard lrupBenchOk 400

end CslibFrontierTests.Logics.Propositional.VeriPBFast
end
