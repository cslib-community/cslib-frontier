/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.BitonicFormula
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Logics.Propositional.CNF.Encoding
import CslibFrontier.Tactic.PolyTime

/-!
# Binary polynomial-time certificates for `LinTable` clause generation

Certifies `ComputableInPolyTime` on binary-encoded natural coordinates (`encNat`) **uniformly in
the transition table `tbl : LinTable`** (encoded by `encLinTable`) for every parameter and clause
generator in `Cslib.Complexity.TimeSpace.LinTable`: `m`, `2 ^ m`, `varBitWidth`,
`numIndepClauses`, `clauseBitWidth (varBitWidth n)`, `frameClause (indepClauseAt n idx)`, and
`frameClause (inputClauseAt n p b sub)`.

Unlike `CslibFrontier.Computability.Complexity.CookLevin.Quasilinear` (whose
`Layout.computableInPolyTime_clauseAt_symbol` fixes the machine parameters statically so the
polynomial degree can depend on the language), uniformity in `encLinTable` yields a single global
polynomial degree `D` across all `NTIME(n)` languages for constant-width streaming `encCNF` bit
access, as needed by downstream windowed-SAT and Williams-style `2 cos(π/7)` time-space lower
bounds, while fixing `tbl` yields the `O((log n)^d)` per-step bounds for streaming reductions.

## Main definitions

* `Cslib.Complexity.TimeSpace.LinTable.encLinTable`: binary encoding of a `LinTable`.
* `Cslib.Complexity.TimeSpace.LinTable.IndepClauseQuery`,
  `Cslib.Complexity.TimeSpace.LinTable.encIndepClauseQuery`: binary query record `(len, idx)` for
  input-independent clauses.
* `Cslib.Complexity.TimeSpace.LinTable.InputClauseQuery`,
  `Cslib.Complexity.TimeSpace.LinTable.encInputClauseQuery`: binary query record
  `(len, pos, bit, sub)` for input-dependent clauses.

## Main results

* `Cslib.Complexity.TimeSpace.LinTable.polyTime_numIndepClauses_univ`,
  `Cslib.Complexity.TimeSpace.LinTable.polyTime_clauseWidth_univ`,
  `Cslib.Complexity.TimeSpace.LinTable.polyTime_frameIndepClause_univ`,
  `Cslib.Complexity.TimeSpace.LinTable.polyTime_frameInputClause_univ`: uniform-in-`tbl` binary
  polynomial-time certificates.
* `Cslib.Complexity.TimeSpace.LinTable.polyTime_numIndepClauses`,
  `Cslib.Complexity.TimeSpace.LinTable.polyTime_clauseWidth`,
  `Cslib.Complexity.TimeSpace.LinTable.polyTime_frameIndepClause`,
  `Cslib.Complexity.TimeSpace.LinTable.polyTime_frameInputClause`: fixed-`tbl` specializations.
-/

public section

namespace Cslib.Complexity.TimeSpace

open _root_.Turing _root_.Turing.MultiTapeTM
open _root_.Turing.MultiTapeTM.ComputableInPolyTime
open Cslib.Logic.PL

namespace LinTable

/-- Binary encoding of `LinTable` (`k, numTr, c₁, c₂` in binary and the 12 Boolean lookup tables
as raw bit strings). -/
enc_structure encLinTable : LinTable where
  k : encNat, numTr : encNat,
  initOk : encBits, acceptOk : encBits, stepStateOk : encBits, outStepOk : encBits,
  inDirOk : encBits, wkDirOk : encBits,
  wkRead0 : encBits, wkRead1 : encBits, wkWrite0 : encBits, wkWrite1 : encBits,
  c₁ : encNat, c₂ : encNat, inRead0 : encBits, inRead1 : encBits

/-- Binary-encoded query `(len, idx)` requesting clause `idx` of the input-independent part of
the formula at input length `len`. -/
structure IndepClauseQuery where
  /-- Input length `n = x.length`. -/
  len : ℕ
  /-- Clause index inside `indepClauseAt`. -/
  idx : ℕ

/-- Binary encoding of `IndepClauseQuery` (`len` and `idx` in binary via `encNat`). -/
enc_structure encIndepClauseQuery : IndepClauseQuery where
  len : encNat, idx : encNat

/-- Binary-encoded query `(len, pos, bit, sub)` requesting clause `sub ∈ {0, 1}` of the input-bit
pair at tape position `pos` and bit value `bit` for input length `len`. -/
structure InputClauseQuery where
  /-- Input length `n = x.length`. -/
  len : ℕ
  /-- Input-tape position `p < x.length`. -/
  pos : ℕ
  /-- Input bit `x[p]`. -/
  bit : Bool
  /-- Sub-clause selector (`0` for presence bit, `1` for value bit). -/
  sub : ℕ

/-- Binary encoding of `InputClauseQuery` (`len`, `pos`, `sub` in binary via `encNat`, `bit` via
`encBool`). -/
enc_structure encInputClauseQuery : InputClauseQuery where
  len : encNat, pos : encNat, bit : encBool, sub : encNat

/-- Named input encoding `(tbl, n)` for uniform parameter certificates. -/
abbrev encTableNat : LinTable × ℕ ↪ List Bool := encProd encLinTable encNat

-- Keep `fun_prop` and `polytime` from unfolding primitive and structure encodings.
attribute [local irreducible] encUnary encNat encLinTable encIndepClauseQuery encInputClauseQuery

/-! ### Local `fun_prop` rules and parameter certificates -/

section PrimRules

variable {α : Type} {e : α ↪ List Bool}

private theorem poly_testBit' {f g : α → ℕ}
    (hf : ComputableInPolyTime f e encNat) (hg : ComputableInPolyTime g e encNat) :
    ComputableInPolyTime (fun x => (f x).testBit (g x)) e encBool :=
  bne (binary_and' (const 1) (binary_shiftRight' hf hg)) (const 0)

private theorem poly_bitsGetD_binary {fL : α → List Bool} {fidx : α → ℕ} (d : Bool)
    (hL : ComputableInPolyTime fL e encBits) (hidx : ComputableInPolyTime fidx e encNat) :
    ComputableInPolyTime (fun x => (fL x).getD (fidx x) d) e encBool :=
  listGetD_binary (encA := encBool) (encL := encBits) d hL hidx

private theorem poly_bitsGetElem?_getD {fL : α → List Bool} {fidx : α → ℕ} {d : Bool}
    (hL : ComputableInPolyTime fL e encBits) (hidx : ComputableInPolyTime fidx e encNat) :
    ComputableInPolyTime (fun x => (fL x)[fidx x]?.getD d) e encBool :=
  (listGetD_binary (encA := encBool) (encL := encBits) d hL hidx).of_enc_eq fun _ =>
    congrArg encBool (List.getD_eq_getElem?_getD ..).symm

private theorem poly_decide_eq_nat {f g : α → ℕ}
    (hf : ComputableInPolyTime f e encNat) (hg : ComputableInPolyTime g e encNat) :
    ComputableInPolyTime (fun x => decide (f x = g x)) e encBool :=
  decide_eq' hf hg

private theorem poly_beq_nat {f g : α → ℕ}
    (hf : ComputableInPolyTime f e encNat) (hg : ComputableInPolyTime g e encNat) :
    ComputableInPolyTime (fun x => f x == g x) e encBool :=
  beq hf hg

private theorem poly_decide_eq_false {f : α → Bool} (hf : ComputableInPolyTime f e encBool) :
    ComputableInPolyTime (fun x => decide (f x = false)) e encBool :=
  (bool_not.comp hf).of_enc_eq fun x => congrArg encBool <| by
    dsimp only [Function.comp_apply]
    cases f x <;> rfl

private theorem poly_ite_eq {β : Type} {eB : β ↪ List Bool} {f g : α → ℕ} {t u : α → β}
    (hf : ComputableInPolyTime f e encNat) (hg : ComputableInPolyTime g e encNat)
    (ht : ComputableInPolyTime t e eB) (hu : ComputableInPolyTime u e eB) :
    ComputableInPolyTime (fun x => if f x = g x then t x else u x) e eB :=
  ((decide_eq' hf hg).ite ht hu).of_enc_eq fun x => congrArg eB <| by
    by_cases h : f x = g x <;> simp [h]

private theorem poly_ite_and {β : Type} {eB : β ↪ List Bool}
    {P Q : α → Prop} [∀ x, Decidable (P x)] [∀ x, Decidable (Q x)] {t u : α → β}
    (hP : ComputableInPolyTime (fun x => decide (P x)) e encBool)
    (hQ : ComputableInPolyTime (fun x => decide (Q x)) e encBool)
    (ht : ComputableInPolyTime t e eB) (hu : ComputableInPolyTime u e eB) :
    ComputableInPolyTime (fun x => if P x ∧ Q x then t x else u x) e eB :=
  ((bool_and' hP hQ).ite ht hu).of_enc_eq fun x => congrArg eB <| by
    by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp, hq]

private theorem poly_ite_le {β : Type} {eB : β ↪ List Bool} {f g : α → ℕ} {t u : α → β}
    (hf : ComputableInPolyTime f e encNat) (hg : ComputableInPolyTime g e encNat)
    (ht : ComputableInPolyTime t e eB) (hu : ComputableInPolyTime u e eB) :
    ComputableInPolyTime (fun x => if f x ≤ g x then t x else u x) e eB :=
  ((binary_le' hf hg).ite ht hu).of_enc_eq fun x => congrArg eB <| by
    by_cases h : f x ≤ g x <;> simp [h]

private theorem poly_ite_lt {β : Type} {eB : β ↪ List Bool} {f g : α → ℕ} {t u : α → β}
    (hf : ComputableInPolyTime f e encNat) (hg : ComputableInPolyTime g e encNat)
    (ht : ComputableInPolyTime t e eB) (hu : ComputableInPolyTime u e eB) :
    ComputableInPolyTime (fun x => if f x < g x then t x else u x) e eB :=
  ((binary_lt' hf hg).ite ht hu).of_enc_eq fun x => congrArg eB <| by
    by_cases h : f x < g x <;> simp [h]

private theorem poly_ite_of_eq {β : Type} {eB : β ↪ List Bool}
    {c : α → Bool} {f f' g : α → β}
    (hc : ComputableInPolyTime c e encBool)
    (hfg : ∀ x, c x = true → f x = f' x)
    (hf' : ComputableInPolyTime f' e eB) (hg : ComputableInPolyTime g e eB) :
    ComputableInPolyTime (fun x => if c x = true then f x else g x) e eB :=
  (hc.ite hf' hg).of_enc_eq fun x => congrArg eB <| by
    split_ifs with h
    · exact hfg x h
    · rfl

private theorem poly_triCl {v₀ v₁ v₂ : α → ℕ} {s₀ s₁ s₂ : α → Bool}
    (hv₀ : ComputableInPolyTime v₀ e encNat) (hs₀ : ComputableInPolyTime s₀ e encBool)
    (hv₁ : ComputableInPolyTime v₁ e encNat) (hs₁ : ComputableInPolyTime s₁ e encBool)
    (hv₂ : ComputableInPolyTime v₂ e encNat) (hs₂ : ComputableInPolyTime s₂ e encBool) :
    ComputableInPolyTime (fun x => triCl (v₀ x, s₀ x) (v₁ x, s₁ x) (v₂ x, s₂ x))
      e (encClause encNat) := by
  polytime [triCl]

private theorem poly_binCl {v₀ v₁ : α → ℕ} {s₀ s₁ : α → Bool}
    (hv₀ : ComputableInPolyTime v₀ e encNat) (hs₀ : ComputableInPolyTime s₀ e encBool)
    (hv₁ : ComputableInPolyTime v₁ e encNat) (hs₁ : ComputableInPolyTime s₁ e encBool) :
    ComputableInPolyTime (fun x => binCl (v₀ x, s₀ x) (v₁ x, s₁ x)) e (encClause encNat) :=
  poly_triCl hv₀ hs₀ hv₁ hs₁ hv₁ hs₁

private theorem poly_unitCl {v : α → ℕ} {s : α → Bool}
    (hv : ComputableInPolyTime v e encNat) (hs : ComputableInPolyTime s e encBool) :
    ComputableInPolyTime (fun x => unitCl (v x, s x)) e (encClause encNat) :=
  poly_triCl hv hs hv hs hv hs

end PrimRules

attribute [local irreducible] unitCl binCl triCl

-- Prioritize binary arithmetic/comparison rules over unary fallbacks in `fun_prop`, and keep
-- `binary_lt'` / `poly_ite_lt` above `binary_le'` / `poly_ite_le` so `<` never unfolds to
-- `Nat.succ`.
attribute [local fun_prop] binary_le' bool_and' bool_or' cons' decide_and decide_or
  poly_testBit' poly_bitsGetD_binary poly_bitsGetElem?_getD
  poly_decide_eq_nat poly_beq_nat poly_decide_eq_false
  poly_ite_eq poly_ite_and poly_ite_le
  poly_triCl poly_binCl poly_unitCl
attribute [local fun_prop high] binary_lt' binary_div' binary_add' binary_sub'
  binary_mul' binary_mod' poly_ite_lt

section ParamCerts

variable {α : Type} {e : α ↪ List Bool}

private theorem poly_rTape {ftbl : α → LinTable} (htbl : ComputableInPolyTime ftbl e encLinTable) :
    ComputableInPolyTime (fun x => (ftbl x).rTape) e encNat := by
  polytime [rTape]

private theorem poly_blk0PerStep {ftbl : α → LinTable}
    (htbl : ComputableInPolyTime ftbl e encLinTable) :
    ComputableInPolyTime (fun x => (ftbl x).blk0PerStep) e encNat := by
  polytime [blk0PerStep]

end ParamCerts

attribute [local irreducible] LinTable.rTape LinTable.blk0PerStep
attribute [local fun_prop] poly_rTape poly_blk0PerStep

private theorem polyTime_m_unary_univ :
    ComputableInPolyTime (fun p : LinTable × ℕ => p.1.m p.2) encTableNat encUnary := by
  have hsz : ComputableInPolyTime
      (fun p : LinTable × ℕ => (p.1.c₁ * p.2 + p.1.c₂ + p.2 + 3).size)
      encTableNat encUnary :=
    binary_size.comp (by polytime)
  have hle : ComputableInPolyTime
      (fun p : LinTable × ℕ => decide (2 ≤ (p.1.c₁ * p.2 + p.1.c₂ + p.2 + 3).size))
      encTableNat encBool := unary_le.comp ((const 2).prod hsz)
  have h : ComputableInPolyTime
      (fun p : LinTable × ℕ =>
        if decide (2 ≤ (p.1.c₁ * p.2 + p.1.c₂ + p.2 + 3).size) then
          (p.1.c₁ * p.2 + p.1.c₂ + p.2 + 3).size
        else 2) encTableNat encUnary := by
    polytime
  refine h.of_enc_eq fun p => congrArg encUnary ?_
  dsimp only [m]
  rcases le_total 2 (p.1.c₁ * p.2 + p.1.c₂ + p.2 + 3).size with hle' | hle'
  · rw [max_eq_right hle', decide_eq_true hle', ite_eq_left rfl]
  · by_cases h2 : 2 ≤ (p.1.c₁ * p.2 + p.1.c₂ + p.2 + 3).size
    · rw [max_eq_right h2, decide_eq_true h2, ite_eq_left rfl]
    · rw [max_eq_left hle', decide_eq_false h2, ite_eq_right Bool.false_ne_true]

section MParamCerts

variable {α : Type} {e : α ↪ List Bool}

private theorem poly_m_unary {ftbl : α → LinTable} {fn : α → ℕ}
    (htbl : ComputableInPolyTime ftbl e encLinTable) (hn : ComputableInPolyTime fn e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).m (fn x)) e encUnary :=
  polyTime_m_unary_univ.comp (htbl.prod hn)

private theorem poly_m {ftbl : α → LinTable} {fn : α → ℕ}
    (htbl : ComputableInPolyTime ftbl e encLinTable) (hn : ComputableInPolyTime fn e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).m (fn x)) e encNat :=
  unary_to_binary.comp (poly_m_unary htbl hn)

private theorem poly_two_pow_m {ftbl : α → LinTable} {fn : α → ℕ}
    (htbl : ComputableInPolyTime ftbl e encLinTable) (hn : ComputableInPolyTime fn e encNat) :
    ComputableInPolyTime (fun x => 2 ^ (ftbl x).m (fn x)) e encNat :=
  binary_two_pow.comp (poly_m_unary htbl hn)

private theorem poly_two_pow_m_succ {ftbl : α → LinTable} {fn : α → ℕ}
    (htbl : ComputableInPolyTime ftbl e encLinTable) (hn : ComputableInPolyTime fn e encNat) :
    ComputableInPolyTime (fun x => 2 ^ ((ftbl x).m (fn x) + 1)) e encNat :=
  (binary_mul' (poly_two_pow_m htbl hn) (const 2)).of_enc_eq fun _ => congrArg encNat (pow_succ 2 _)

end MParamCerts

attribute [local irreducible] LinTable.m
attribute [local fun_prop] poly_m_unary poly_m poly_two_pow_m poly_two_pow_m_succ

section LayoutCerts

variable {α : Type} {e : α ↪ List Bool}

private theorem poly_rSub {ftbl : α → LinTable} {fn : α → ℕ}
    (htbl : ComputableInPolyTime ftbl e encLinTable) (hn : ComputableInPolyTime fn e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).rSub (fn x)) e encNat := by
  polytime [rSub]

private theorem poly_rLay {ftbl : α → LinTable} {fn : α → ℕ}
    (htbl : ComputableInPolyTime ftbl e encLinTable) (hn : ComputableInPolyTime fn e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).rLay (fn x)) e encNat := by
  polytime [rLay]

end LayoutCerts

attribute [local irreducible] LinTable.rSub LinTable.rLay
attribute [local fun_prop] poly_rSub poly_rLay

section VarCerts

variable {α : Type} {e : α ↪ List Bool}

private theorem poly_varBitWidth_unary {ftbl : α → LinTable} {fn : α → ℕ}
    (htbl : ComputableInPolyTime ftbl e encLinTable) (hn : ComputableInPolyTime fn e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).varBitWidth (fn x)) e encUnary := by
  have hmax : ComputableInPolyTime (fun x => (ftbl x).maxRawVar (fn x)) e encNat := by
    polytime [maxRawVar, rBlk]
  exact (binary_size.comp hmax).of_enc_eq fun _ => rfl

private theorem poly_padVar {ftbl : α → LinTable} {fn : α → ℕ}
    (htbl : ComputableInPolyTime ftbl e encLinTable) (hn : ComputableInPolyTime fn e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).padVar (fn x)) e encNat :=
  (binary_two_pow.comp (poly_varBitWidth_unary htbl hn)).of_enc_eq fun _ => rfl

end VarCerts

attribute [local irreducible] LinTable.maxRawVar LinTable.varBitWidth LinTable.padVar
attribute [local fun_prop] poly_varBitWidth_unary poly_padVar

section VarIdxCerts

variable {α : Type} {e : α ↪ List Bool}

private theorem poly_varIdx {ftbl : α → LinTable} {fn fw fb ft fl fs : α → ℕ}
    (htbl : ComputableInPolyTime ftbl e encLinTable) (hn : ComputableInPolyTime fn e encNat)
    (hw : ComputableInPolyTime fw e encNat) (hb : ComputableInPolyTime fb e encNat)
    (ht : ComputableInPolyTime ft e encNat) (hl : ComputableInPolyTime fl e encNat)
    (hs : ComputableInPolyTime fs e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).varIdx (fn x) (fw x) (fb x) (ft x) (fl x) (fs x))
      e encNat := by
  polytime [varIdx, rawVar, rBlk]

private theorem poly_tautCl {ftbl : α → LinTable} {fn : α → ℕ}
    (htbl : ComputableInPolyTime ftbl e encLinTable) (hn : ComputableInPolyTime fn e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).tautCl (fn x)) e (encClause encNat) := by
  polytime [tautCl]

end VarIdxCerts

attribute [local irreducible] LinTable.varIdx LinTable.tautCl
attribute [local fun_prop] poly_varIdx poly_tautCl

/-! ### Uniform clause-gadget and sub-block certificates -/

section TableCerts

variable {α : Type} {e : α ↪ List Bool} {ftbl : α → LinTable} {fn : α → ℕ}
  (htbl : ComputableInPolyTime ftbl e encLinTable) (hn : ComputableInPolyTime fn e encNat)
include htbl hn

private theorem poly_xorCl {fa fb fs foff : α → ℕ}
    (ha : ComputableInPolyTime fa e encNat) (hb : ComputableInPolyTime fb e encNat)
    (hs : ComputableInPolyTime fs e encNat) (hoff : ComputableInPolyTime foff e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).xorCl (fn x) (fa x) (fb x) (fs x) (foff x))
      e (encClause encNat) := by
  polytime [xorCl]

private theorem poly_xnorCl {fa fb fe foff : α → ℕ}
    (ha : ComputableInPolyTime fa e encNat) (hb : ComputableInPolyTime fb e encNat)
    (he : ComputableInPolyTime fe e encNat) (hoff : ComputableInPolyTime foff e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).xnorCl (fn x) (fa x) (fb x) (fe x) (foff x))
      e (encClause encNat) := by
  polytime [xnorCl]

private theorem poly_andCl {fa fb fo foff : α → ℕ}
    (ha : ComputableInPolyTime fa e encNat) (hb : ComputableInPolyTime fb e encNat)
    (ho : ComputableInPolyTime fo e encNat) (hoff : ComputableInPolyTime foff e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).andCl (fn x) (fa x) (fb x) (fo x) (foff x))
      e (encClause encNat) := by
  polytime [andCl]

private theorem poly_andNotCl {fa fb fo foff : α → ℕ}
    (ha : ComputableInPolyTime fa e encNat) (hb : ComputableInPolyTime fb e encNat)
    (ho : ComputableInPolyTime fo e encNat) (hoff : ComputableInPolyTime foff e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).andNotCl (fn x) (fa x) (fb x) (fo x) (foff x))
      e (encClause encNat) := by
  polytime [andNotCl]

private theorem poly_orCl {fa fb fo foff : α → ℕ}
    (ha : ComputableInPolyTime fa e encNat) (hb : ComputableInPolyTime fb e encNat)
    (ho : ComputableInPolyTime fo e encNat) (hoff : ComputableInPolyTime foff e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).orCl (fn x) (fa x) (fb x) (fo x) (foff x))
      e (encClause encNat) := by
  polytime [orCl]

private theorem poly_guardEqCl {fgv fa fb foff : α → ℕ} {fgs : α → Bool}
    (hgv : ComputableInPolyTime fgv e encNat) (hgs : ComputableInPolyTime fgs e encBool)
    (ha : ComputableInPolyTime fa e encNat) (hb : ComputableInPolyTime fb e encNat)
    (hoff : ComputableInPolyTime foff e encNat) :
    ComputableInPolyTime
      (fun x => (ftbl x).guardEqCl (fn x) (fgv x, fgs x) (fa x) (fb x) (foff x))
      e (encClause encNat) := by
  polytime [guardEqCl]

private theorem poly_eqCl {fa fb foff : α → ℕ}
    (ha : ComputableInPolyTime fa e encNat) (hb : ComputableInPolyTime fb e encNat)
    (hoff : ComputableInPolyTime foff e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).eqCl (fn x) (fa x) (fb x) (foff x))
      e (encClause encNat) := by
  polytime [eqCl]

private theorem poly_oneHotCl {fw flen fidx fcsel : α → ℕ} (blkHot blkOr : ℕ)
    (hw : ComputableInPolyTime fw e encNat) (hlen : ComputableInPolyTime flen e encNat)
    (hidx : ComputableInPolyTime fidx e encNat) (hcsel : ComputableInPolyTime fcsel e encNat) :
    ComputableInPolyTime
      (fun x => (ftbl x).oneHotCl (fn x) (fw x) blkHot blkOr (flen x) (fidx x) (fcsel x))
      e (encClause encNat) := by
  polytime [oneHotCl]

end TableCerts

attribute [local irreducible] LinTable.xorCl LinTable.xnorCl LinTable.andCl LinTable.andNotCl
  LinTable.orCl LinTable.guardEqCl LinTable.eqCl LinTable.oneHotCl
attribute [local fun_prop] poly_xorCl poly_xnorCl poly_andCl poly_andNotCl poly_orCl
  poly_guardEqCl poly_eqCl poly_oneHotCl

section SubPhaseCerts

variable {α : Type} {e : α ↪ List Bool} {ftbl : α → LinTable} {fn : α → ℕ}
  (htbl : ComputableInPolyTime ftbl e encLinTable) (hn : ComputableInPolyTime fn e encNat)
include htbl hn

private theorem poly_andEqBoolCl {fa fb fo foff : α → ℕ} {ft : α → Bool}
    (ha : ComputableInPolyTime fa e encNat) (hb : ComputableInPolyTime fb e encNat)
    (ho : ComputableInPolyTime fo e encNat) (ht : ComputableInPolyTime ft e encBool)
    (hoff : ComputableInPolyTime foff e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).andEqBoolCl (fn x) (fa x) (fb x) (fo x) (ft x) (foff x))
      e (encClause encNat) := by
  polytime [andEqBoolCl]

private theorem poly_headStepCl {fp0 fp1 fic0 fic1 fis fdc0 fdc1 fds fst fin fde fc : α → ℕ}
    (hp0 : ComputableInPolyTime fp0 e encNat) (hp1 : ComputableInPolyTime fp1 e encNat)
    (hic0 : ComputableInPolyTime fic0 e encNat) (hic1 : ComputableInPolyTime fic1 e encNat)
    (his : ComputableInPolyTime fis e encNat) (hdc0 : ComputableInPolyTime fdc0 e encNat)
    (hdc1 : ComputableInPolyTime fdc1 e encNat) (hds : ComputableInPolyTime fds e encNat)
    (hst : ComputableInPolyTime fst e encNat) (hin : ComputableInPolyTime fin e encNat)
    (hde : ComputableInPolyTime fde e encNat) (hc : ComputableInPolyTime fc e encNat) :
    ComputableInPolyTime
      (fun x => (ftbl x).headStepCl (fn x) (fp0 x) (fp1 x) (fic0 x) (fic1 x) (fis x)
        (fdc0 x) (fdc1 x) (fds x) (fst x) (fin x) (fde x) (fc x))
      e (encClause encNat) := by
  polytime [headStepCl]

private theorem poly_blk0OutVCl {ft fc : α → ℕ}
    (ht : ComputableInPolyTime ft e encNat) (hc : ComputableInPolyTime fc e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).blk0OutVCl (fn x) (ft x) (fc x))
      e (encClause encNat) := by
  polytime [blk0OutVCl]

private theorem poly_blk1CtrlCl {ft fc : α → ℕ}
    (ht : ComputableInPolyTime ft e encNat) (hc : ComputableInPolyTime fc e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).blk1CtrlCl (fn x) (ft x) (fc x))
      e (encClause encNat) := by
  polytime [blk1CtrlCl]

private theorem poly_blk2CtrlCl {fj ft fc : α → ℕ}
    (hj : ComputableInPolyTime fj e encNat) (ht : ComputableInPolyTime ft e encNat)
    (hc : ComputableInPolyTime fc e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).blk2CtrlCl (fn x) (fj x) (ft x) (fc x))
      e (encClause encNat) := by
  polytime [blk2CtrlCl]

private theorem poly_blk4BitCl {fp fb fc : α → ℕ}
    (hp : ComputableInPolyTime fp e encNat) (hb : ComputableInPolyTime fb e encNat)
    (hc : ComputableInPolyTime fc e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).blk4BitCl (fn x) (fp x) (fb x) (fc x))
      e (encClause encNat) := by
  polytime [blk4BitCl]

private theorem poly_blk4SymCl {fp fc : α → ℕ}
    (hp : ComputableInPolyTime fp e encNat) (hc : ComputableInPolyTime fc e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).blk4SymCl (fn x) (fp x) (fc x))
      e (encClause encNat) := by
  polytime [blk4SymCl]

private theorem poly_sortCmpCl {ftape fL fℓ fi fp fsub fcsel : α → ℕ}
    (htape : ComputableInPolyTime ftape e encNat) (hL : ComputableInPolyTime fL e encNat)
    (hℓ : ComputableInPolyTime fℓ e encNat) (hi : ComputableInPolyTime fi e encNat)
    (hp : ComputableInPolyTime fp e encNat) (hsub : ComputableInPolyTime fsub e encNat)
    (hcsel : ComputableInPolyTime fcsel e encNat) :
    ComputableInPolyTime
      (fun x => (ftbl x).sortCmpCl (fn x) (ftape x) (fL x) (fℓ x) (fi x) (fp x) (fsub x) (fcsel x))
      e (encClause encNat) := by
  polytime [sortCmpCl]

private theorem poly_sortSwapCl {ftape fℓ fi fp fsw fsub fcsel : α → ℕ}
    (htape : ComputableInPolyTime ftape e encNat) (hℓ : ComputableInPolyTime fℓ e encNat)
    (hi : ComputableInPolyTime fi e encNat) (hp : ComputableInPolyTime fp e encNat)
    (hsw : ComputableInPolyTime fsw e encNat) (hsub : ComputableInPolyTime fsub e encNat)
    (hcsel : ComputableInPolyTime fcsel e encNat) :
    ComputableInPolyTime
      (fun x => (ftbl x).sortSwapCl (fn x) (ftape x) (fℓ x) (fi x) (fp x) (fsw x) (fsub x)
        (fcsel x))
      e (encClause encNat) := by
  polytime [sortSwapCl]

private theorem poly_adjStepCl {ftape fL fu fsub fcsel : α → ℕ}
    (htape : ComputableInPolyTime ftape e encNat) (hL : ComputableInPolyTime fL e encNat)
    (hu : ComputableInPolyTime fu e encNat) (hsub : ComputableInPolyTime fsub e encNat)
    (hcsel : ComputableInPolyTime fcsel e encNat) :
    ComputableInPolyTime
      (fun x => (ftbl x).adjStepCl (fn x) (ftape x) (fL x) (fu x) (fsub x) (fcsel x))
      e (encClause encNat) := by
  polytime [adjStepCl]

private theorem poly_blk1PerStep :
    ComputableInPolyTime (fun x => (ftbl x).blk1PerStep (fn x)) e encNat := by
  polytime [blk1PerStep]

private theorem poly_blk2PerStep :
    ComputableInPolyTime (fun x => (ftbl x).blk2PerStep (fn x)) e encNat := by
  polytime [blk2PerStep]

private theorem poly_blk3PerStep :
    ComputableInPolyTime (fun x => (ftbl x).blk3PerStep (fn x)) e encNat := by
  polytime [blk3PerStep]

private theorem poly_blk4PerStep :
    ComputableInPolyTime (fun x => (ftbl x).blk4PerStep (fn x)) e encNat := by
  polytime [blk4PerStep]

end SubPhaseCerts

attribute [local irreducible] LinTable.andEqBoolCl LinTable.headStepCl LinTable.blk0OutVCl
  LinTable.blk1CtrlCl LinTable.blk2CtrlCl LinTable.blk4BitCl LinTable.blk4SymCl
  LinTable.sortCmpCl LinTable.sortSwapCl LinTable.adjStepCl
  LinTable.blk1PerStep LinTable.blk2PerStep LinTable.blk3PerStep LinTable.blk4PerStep
attribute [local fun_prop] poly_andEqBoolCl poly_headStepCl poly_blk0OutVCl poly_blk1CtrlCl
  poly_blk2CtrlCl poly_blk4BitCl poly_blk4SymCl poly_sortCmpCl poly_sortSwapCl poly_adjStepCl
  poly_blk1PerStep poly_blk2PerStep poly_blk3PerStep poly_blk4PerStep

section BlockCerts

variable {α : Type} {e : α ↪ List Bool} {ftbl : α → LinTable} {fn : α → ℕ}
  (htbl : ComputableInPolyTime ftbl e encLinTable) (hn : ComputableInPolyTime fn e encNat)
include htbl hn

private theorem poly_blk1BitCl {ft fb fc : α → ℕ}
    (ht : ComputableInPolyTime ft e encNat) (hb : ComputableInPolyTime fb e encNat)
    (hc : ComputableInPolyTime fc e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).blk1BitCl (fn x) (ft x) (fb x) (fc x))
      e (encClause encNat) := by
  polytime [blk1BitCl]

private theorem poly_blk2BitCl {fj ft fb fc : α → ℕ}
    (hj : ComputableInPolyTime fj e encNat) (ht : ComputableInPolyTime ft e encNat)
    (hb : ComputableInPolyTime fb e encNat) (hc : ComputableInPolyTime fc e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).blk2BitCl (fn x) (fj x) (ft x) (fb x) (fc x))
      e (encClause encNat) := by
  polytime [blk2BitCl]

private theorem poly_blk0Size :
    ComputableInPolyTime (fun x => (ftbl x).blk0Size (fn x)) e encNat := by
  polytime [blk0Size]

private theorem poly_blk1Size :
    ComputableInPolyTime (fun x => (ftbl x).blk1Size (fn x)) e encNat := by
  polytime [blk1Size]

private theorem poly_blk2Size :
    ComputableInPolyTime (fun x => (ftbl x).blk2Size (fn x)) e encNat := by
  polytime [blk2Size]

private theorem poly_blk3Size :
    ComputableInPolyTime (fun x => (ftbl x).blk3Size (fn x)) e encNat := by
  polytime [blk3Size]

private theorem poly_blk4Size :
    ComputableInPolyTime (fun x => (ftbl x).blk4Size (fn x)) e encNat := by
  polytime [blk4Size]

private theorem poly_blk5aSize :
    ComputableInPolyTime (fun x => (ftbl x).blk5aSize (fn x)) e encNat := by
  polytime [blk5aSize]

private theorem poly_blk5bSize :
    ComputableInPolyTime (fun x => (ftbl x).blk5bSize (fn x)) e encNat := by
  polytime [blk5bSize]

private theorem poly_blk6aSize :
    ComputableInPolyTime (fun x => (ftbl x).blk6aSize (fn x)) e encNat := by
  polytime [blk6aSize]

private theorem poly_blk6bSize :
    ComputableInPolyTime (fun x => (ftbl x).blk6bSize (fn x)) e encNat := by
  polytime [blk6bSize]

private theorem poly_sortCl {ftape fL fst fh fi fsub fcsel : α → ℕ}
    (hLle : ∀ x, fL x ≤ (ftbl x).m (fn x) + 1)
    (htape : ComputableInPolyTime ftape e encNat) (hL : ComputableInPolyTime fL e encNat)
    (h2L : ComputableInPolyTime (fun x => 2 ^ fL x) e encNat)
    (hst : ComputableInPolyTime fst e encNat) (hh : ComputableInPolyTime fh e encNat)
    (hi : ComputableInPolyTime fi e encNat) (hsub : ComputableInPolyTime fsub e encNat)
    (hcsel : ComputableInPolyTime fcsel e encNat) :
    ComputableInPolyTime
      (fun x => (ftbl x).sortCl (fn x) (ftape x) (fL x) (fst x) (fh x) (fi x) (fsub x) (fcsel x))
      e (encClause encNat) := by
  have h2h : ComputableInPolyTime (fun x => 2 ^ min ((ftbl x).m (fn x) + 1) (fh x)) e encNat := by
    polytime
  have hnot_bit : ComputableInPolyTime (fun x => !(fi x).testBit (fst x + 1)) e encBool := by
    polytime
  have hnot_eq : ComputableInPolyTime (fun x => !(fst x + 1 == fL x)) e encBool := by
    polytime
  have hbody : ComputableInPolyTime
      (fun x =>
        let L := fL x
        let stage := fst x
        let h := fh x
        let i := fi x
        let sub := fsub x
        let csel := fcsel x
        let ℓ := stage * (stage + 1) / 2 + (stage - h)
        let p := i ^^^ 2 ^ min ((ftbl x).m (fn x) + 1) h
        if csel < 13 then
          if sub < 2 * L + 1 then (ftbl x).sortCmpCl (fn x) (ftape x) L ℓ i p sub csel
          else (ftbl x).tautCl (fn x)
        else if csel < 16 then
          if sub == 0 then
            let swVar := (ftbl x).varIdx (fn x) i 9 (ftape x) ℓ (2 * L + 2)
            let ltVar := (ftbl x).varIdx (fn x) i 9 (ftape x) ℓ (2 * L + 1)
            let asc := (stage + 1 == L) || !(i.testBit (stage + 1))
            if csel == 13 then unitCl ((ftbl x).varIdx (fn x) i 9 (ftape x) ℓ 0, false)
            else if csel == 14 then binCl (swVar, false) (ltVar, asc)
            else binCl (swVar, true) (ltVar, !asc)
          else (ftbl x).tautCl (fn x)
        else
          (ftbl x).sortSwapCl (fn x) (ftape x) ℓ i p
            ((ftbl x).varIdx (fn x) i 9 (ftape x) ℓ (2 * L + 2)) sub (csel - 16))
      e (encClause encNat) := by
    polytime
  dsimp only [sortCl]
  refine poly_ite_of_eq (by polytime) (fun x hc => ?_) hbody (by polytime)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have hpow : 2 ^ fh x = 2 ^ min ((ftbl x).m (fn x) + 1) (fh x) :=
    congrArg (2 ^ ·) (Nat.min_eq_right (by have := hLle x; omega)).symm
  dsimp only
  rw [hpow]

private theorem poly_adjCl {ftape fL fu fsub fcsel : α → ℕ}
    (htape : ComputableInPolyTime ftape e encNat) (hL : ComputableInPolyTime fL e encNat)
    (h2L : ComputableInPolyTime (fun x => 2 ^ fL x) e encNat)
    (hu : ComputableInPolyTime fu e encNat) (hsub : ComputableInPolyTime fsub e encNat)
    (hcsel : ComputableInPolyTime fcsel e encNat) :
    ComputableInPolyTime
      (fun x => (ftbl x).adjCl (fn x) (ftape x) (fL x) (fu x) (fsub x) (fcsel x))
      e (encClause encNat) := by
  polytime [adjCl]

end BlockCerts

attribute [local irreducible] LinTable.blk1BitCl LinTable.blk2BitCl
  LinTable.blk0Size LinTable.blk1Size LinTable.blk2Size LinTable.blk3Size LinTable.blk4Size
  LinTable.blk5aSize LinTable.blk5bSize LinTable.blk6aSize LinTable.blk6bSize
  LinTable.sortCl LinTable.adjCl
attribute [local fun_prop] poly_blk1BitCl poly_blk2BitCl
  poly_blk0Size poly_blk1Size poly_blk2Size poly_blk3Size poly_blk4Size
  poly_blk5aSize poly_blk5bSize poly_blk6aSize poly_blk6bSize

section TopBlockCerts

variable {α : Type} {e : α ↪ List Bool} {ftbl : α → LinTable} {fn : α → ℕ}
  (htbl : ComputableInPolyTime ftbl e encLinTable) (hn : ComputableInPolyTime fn e encNat)
include htbl hn

private theorem poly_blk0Cl {fidx : α → ℕ} (hidx : ComputableInPolyTime fidx e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).blk0Cl (fn x) (fidx x)) e (encClause encNat) := by
  polytime [blk0Cl]

private theorem poly_blk1Cl {fidx : α → ℕ} (hidx : ComputableInPolyTime fidx e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).blk1Cl (fn x) (fidx x)) e (encClause encNat) := by
  polytime [blk1Cl]

private theorem poly_blk2Cl {fidx : α → ℕ} (hidx : ComputableInPolyTime fidx e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).blk2Cl (fn x) (fidx x)) e (encClause encNat) := by
  polytime [blk2Cl]

private theorem poly_blk3Cl {fidx : α → ℕ} (hidx : ComputableInPolyTime fidx e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).blk3Cl (fn x) (fidx x)) e (encClause encNat) := by
  polytime [blk3Cl]

private theorem poly_blk4Cl {fidx : α → ℕ} (hidx : ComputableInPolyTime fidx e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).blk4Cl (fn x) (fidx x)) e (encClause encNat) := by
  polytime [blk4Cl]

private theorem poly_blk5aCl {fidx : α → ℕ} (hidx : ComputableInPolyTime fidx e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).blk5aCl (fn x) (fidx x)) e (encClause encNat) := by
  dsimp only [blk5aCl]
  refine poly_ite_lt (by polytime) (by polytime)
    (poly_sortCl htbl hn (fun _ => Nat.le_succ _) (by polytime) (by polytime) (by polytime)
      (by polytime) (by polytime) (by polytime) (by polytime) (by polytime))
    (by polytime)

private theorem poly_blk5bCl {fidx : α → ℕ} (hidx : ComputableInPolyTime fidx e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).blk5bCl (fn x) (fidx x)) e (encClause encNat) := by
  dsimp only [blk5bCl]
  exact poly_sortCl htbl hn (fun _ => le_rfl) (by polytime) (by polytime) (by polytime)
    (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)

private theorem poly_blk6aCl {fidx : α → ℕ} (hidx : ComputableInPolyTime fidx e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).blk6aCl (fn x) (fidx x)) e (encClause encNat) := by
  dsimp only [blk6aCl]
  refine poly_ite_lt (by polytime) (by polytime)
    (poly_adjCl htbl hn (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
      (by polytime))
    (by polytime)

private theorem poly_blk6bCl {fidx : α → ℕ} (hidx : ComputableInPolyTime fidx e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).blk6bCl (fn x) (fidx x)) e (encClause encNat) := by
  dsimp only [blk6bCl]
  refine poly_ite_lt (by polytime) (by polytime)
    (poly_adjCl htbl hn (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
      (by polytime))
    (by polytime)

end TopBlockCerts

attribute [local irreducible] LinTable.blk0Cl LinTable.blk1Cl LinTable.blk2Cl LinTable.blk3Cl
  LinTable.blk4Cl LinTable.blk5aCl LinTable.blk5bCl LinTable.blk6aCl LinTable.blk6bCl
attribute [local fun_prop] poly_blk0Cl poly_blk1Cl poly_blk2Cl poly_blk3Cl poly_blk4Cl
  poly_blk5aCl poly_blk5bCl poly_blk6aCl poly_blk6bCl

/-! ### Uniform-in-`LinTable` public certificates -/

/-- Uniform binary polynomial-time certificate for `clauseBitWidth (tbl.varBitWidth n)`. -/
theorem polyTime_clauseWidth_univ :
    ComputableInPolyTime (fun p : LinTable × ℕ => clauseBitWidth (p.1.varBitWidth p.2))
      encTableNat encNat := by
  have h : ComputableInPolyTime (fun p : LinTable × ℕ => p.1.varBitWidth p.2)
      encTableNat encNat :=
    unary_to_binary.comp (poly_varBitWidth_unary (fst encLinTable encNat) (snd encLinTable encNat))
  polytime [clauseBitWidth]

/-- Uniform binary polynomial-time certificate for `numIndepClauses`. -/
theorem polyTime_numIndepClauses_univ :
    ComputableInPolyTime (fun p : LinTable × ℕ => p.1.numIndepClauses p.2) encTableNat encNat := by
  polytime [numIndepClauses]

/-- Uniform binary polynomial-time certificate for `indepClauseAt`. -/
private theorem polyTime_indepClauseAt_univ :
    ComputableInPolyTime (fun p : LinTable × IndepClauseQuery => p.1.indepClauseAt p.2.len p.2.idx)
      (encProd encLinTable encIndepClauseQuery) (encClause encNat) := by
  polytime [indepClauseAt]

/-- Uniform binary polynomial-time certificate for `frameClause (indepClauseAt q.len q.idx)`. -/
theorem polyTime_frameIndepClause_univ :
    ComputableInPolyTime
      (fun p : LinTable × IndepClauseQuery => frameClause (p.1.indepClauseAt p.2.len p.2.idx))
      (encProd encLinTable encIndepClauseQuery) encBits :=
  ComputableInPolyTime.delimit.comp (encoding_comp polyTime_indepClauseAt_univ)

/-- Uniform binary polynomial-time certificate for `inputClauseAt`. -/
private theorem polyTime_inputClauseAt_univ :
    ComputableInPolyTime
      (fun p : LinTable × InputClauseQuery =>
        p.1.inputClauseAt p.2.len p.2.pos p.2.bit p.2.sub)
      (encProd encLinTable encInputClauseQuery) (encClause encNat) := by
  polytime [inputClauseAt]

/-- Uniform binary polynomial-time certificate for
`frameClause (inputClauseAt q.len q.pos q.bit q.sub)`. -/
theorem polyTime_frameInputClause_univ :
    ComputableInPolyTime
      (fun p : LinTable × InputClauseQuery =>
        frameClause (p.1.inputClauseAt p.2.len p.2.pos p.2.bit p.2.sub))
      (encProd encLinTable encInputClauseQuery) encBits :=
  ComputableInPolyTime.delimit.comp (encoding_comp polyTime_inputClauseAt_univ)

/-! ### Fixed-`tbl` specializations -/

section FixedTable

variable (tbl : LinTable)

theorem polyTime_numIndepClauses : ComputableInPolyTime tbl.numIndepClauses encNat encNat :=
  (polyTime_numIndepClauses_univ.comp ((const tbl).prod id')).of_enc_eq fun _ =>
    congrArg encNat rfl

theorem polyTime_clauseWidth :
    ComputableInPolyTime (fun n => clauseBitWidth (tbl.varBitWidth n)) encNat encNat :=
  (polyTime_clauseWidth_univ.comp ((const tbl).prod id')).of_enc_eq fun _ =>
    congrArg encNat rfl

theorem polyTime_frameIndepClause :
    ComputableInPolyTime (fun q : IndepClauseQuery => frameClause (tbl.indepClauseAt q.len q.idx))
      encIndepClauseQuery encBits :=
  (polyTime_frameIndepClause_univ.comp ((const tbl).prod id')).of_enc_eq fun _ =>
    congrArg encBits rfl

theorem polyTime_frameInputClause :
    ComputableInPolyTime
      (fun q : InputClauseQuery => frameClause (tbl.inputClauseAt q.len q.pos q.bit q.sub))
      encInputClauseQuery encBits :=
  (polyTime_frameInputClause_univ.comp ((const tbl).prod id')).of_enc_eq fun _ =>
    congrArg encBits rfl

end FixedTable

end LinTable

end Cslib.Complexity.TimeSpace
