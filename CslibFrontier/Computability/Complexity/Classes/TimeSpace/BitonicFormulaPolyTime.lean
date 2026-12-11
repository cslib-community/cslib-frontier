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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Logics.Propositional.CNF.Encoding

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

/-- Raw tuple representation underlying `encLinTable`. -/
private abbrev RawTable :=
  ((ℕ × ℕ) × (ℕ × ℕ)) ×
    (((List Bool × List Bool) × (List Bool × List Bool)) ×
      (((List Bool × List Bool) × (List Bool × List Bool)) ×
        ((List Bool × List Bool) × (List Bool × List Bool))))

private abbrev encRawTable : RawTable ↪ List Bool :=
  encProd
    (encProd (encProd encNat encNat) (encProd encNat encNat))
    (encProd
      (encProd (encProd encBits encBits) (encProd encBits encBits))
      (encProd
        (encProd (encProd encBits encBits) (encProd encBits encBits))
        (encProd (encProd encBits encBits) (encProd encBits encBits))))

private def toRawTable (t : LinTable) : RawTable :=
  (((t.k, t.c₁), (t.c₂, t.numTr)),
    (((t.initOk, t.acceptOk), (t.stepStateOk, t.outStepOk)),
      (((t.inDirOk, t.inRead0), (t.inRead1, t.wkDirOk)),
        ((t.wkRead0, t.wkRead1), (t.wkWrite0, t.wkWrite1)))))

private theorem toRawTable_injective : Function.Injective toRawTable := by
  rintro ⟨k₁, n₁, _, a₁, b₁, c₁, d₁, e₁, i₁, j₁, l₁, m₁, o₁, c₁₁, c₂₁, f₁, g₁⟩
         ⟨k₂, n₂, _, a₂, b₂, c₂, d₂, e₂, i₂, j₂, l₂, m₂, o₂, c₁₂, c₂₂, f₂, g₂⟩ h
  simp only [toRawTable, Prod.mk.injEq] at h
  rcases h with ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩,
    ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩⟩⟩
  rfl

/-- Binary encoding of `LinTable` (`k, c₁, c₂, numTr` in binary and the 12 Boolean lookup tables
as raw bit strings). -/
def encLinTable : LinTable ↪ List Bool :=
  ⟨fun t => encRawTable (toRawTable t), encRawTable.injective.comp toRawTable_injective⟩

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

/-! ### Reusable binary `ComputableInPolyTime` combinators & `LinTable` projections -/

private theorem poly_toRawTable : ComputableInPolyTime toRawTable encLinTable encRawTable :=
  of_eq fun _ => rfl

section Combinators

variable {α : Type} {e : α ↪ List Bool}

section Projections

variable {ft : α → LinTable} (ht : ComputableInPolyTime ft e encLinTable)
include ht

private theorem poly_k : ComputableInPolyTime (fun x => (ft x).k) e encNat :=
  (poly_toRawTable.comp ht).fst'.fst'.fst'

private theorem poly_c₁ : ComputableInPolyTime (fun x => (ft x).c₁) e encNat :=
  (poly_toRawTable.comp ht).fst'.fst'.snd'

private theorem poly_c₂ : ComputableInPolyTime (fun x => (ft x).c₂) e encNat :=
  (poly_toRawTable.comp ht).fst'.snd'.fst'

private theorem poly_numTr : ComputableInPolyTime (fun x => (ft x).numTr) e encNat :=
  (poly_toRawTable.comp ht).fst'.snd'.snd'

private theorem poly_rTape : ComputableInPolyTime (fun x => (ft x).rTape) e encNat :=
  binary_add' (poly_k ht) (const 1)

private theorem poly_blk0PerStep : ComputableInPolyTime (fun x => (ft x).blk0PerStep) e encNat :=
  binary_add' (binary_mul' (poly_numTr ht) (binary_add' (poly_numTr ht) (const 16))) (const 6)

private theorem poly_initOk : ComputableInPolyTime (fun x => (ft x).initOk) e encBits :=
  (poly_toRawTable.comp ht).snd'.fst'.fst'.fst'

private theorem poly_acceptOk : ComputableInPolyTime (fun x => (ft x).acceptOk) e encBits :=
  (poly_toRawTable.comp ht).snd'.fst'.fst'.snd'

private theorem poly_stepStateOk : ComputableInPolyTime (fun x => (ft x).stepStateOk) e encBits :=
  (poly_toRawTable.comp ht).snd'.fst'.snd'.fst'

private theorem poly_outStepOk : ComputableInPolyTime (fun x => (ft x).outStepOk) e encBits :=
  (poly_toRawTable.comp ht).snd'.fst'.snd'.snd'

private theorem poly_inDirOk : ComputableInPolyTime (fun x => (ft x).inDirOk) e encBits :=
  (poly_toRawTable.comp ht).snd'.snd'.fst'.fst'.fst'

private theorem poly_inRead0 : ComputableInPolyTime (fun x => (ft x).inRead0) e encBits :=
  (poly_toRawTable.comp ht).snd'.snd'.fst'.fst'.snd'

private theorem poly_inRead1 : ComputableInPolyTime (fun x => (ft x).inRead1) e encBits :=
  (poly_toRawTable.comp ht).snd'.snd'.fst'.snd'.fst'

private theorem poly_wkDirOk : ComputableInPolyTime (fun x => (ft x).wkDirOk) e encBits :=
  (poly_toRawTable.comp ht).snd'.snd'.fst'.snd'.snd'

private theorem poly_wkRead0 : ComputableInPolyTime (fun x => (ft x).wkRead0) e encBits :=
  (poly_toRawTable.comp ht).snd'.snd'.snd'.fst'.fst'

private theorem poly_wkRead1 : ComputableInPolyTime (fun x => (ft x).wkRead1) e encBits :=
  (poly_toRawTable.comp ht).snd'.snd'.snd'.fst'.snd'

private theorem poly_wkWrite0 : ComputableInPolyTime (fun x => (ft x).wkWrite0) e encBits :=
  (poly_toRawTable.comp ht).snd'.snd'.snd'.snd'.fst'

private theorem poly_wkWrite1 : ComputableInPolyTime (fun x => (ft x).wkWrite1) e encBits :=
  (poly_toRawTable.comp ht).snd'.snd'.snd'.snd'.snd'

end Projections

private theorem poly_div' {f g : α → ℕ}
    (hf : ComputableInPolyTime f e encNat) (hg : ComputableInPolyTime g e encNat) :
    ComputableInPolyTime (fun x => f x / g x) e encNat := binary_div.comp (hf.prod hg)

private theorem poly_mod' {f g : α → ℕ}
    (hf : ComputableInPolyTime f e encNat) (hg : ComputableInPolyTime g e encNat) :
    ComputableInPolyTime (fun x => f x % g x) e encNat := binary_mod.comp (hf.prod hg)

private theorem poly_testBit' {f g : α → ℕ}
    (hf : ComputableInPolyTime f e encNat) (hg : ComputableInPolyTime g e encNat) :
    ComputableInPolyTime (fun x => (f x).testBit (g x)) e encBool := by
  refine (decide_eq' (poly_mod' (binary_shiftRight' hf hg) (const 2)) (const 1)).of_enc_eq
    fun x => congrArg encBool ?_
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]

private theorem poly_ite_prop {β : Type} {eB : β ↪ List Bool}
    {P : α → Prop} [∀ x, Decidable (P x)] {f g : α → β}
    (hc : ComputableInPolyTime (fun x => decide (P x)) e encBool)
    (hf : ComputableInPolyTime f e eB) (hg : ComputableInPolyTime g e eB) :
    ComputableInPolyTime (fun x => if P x then f x else g x) e eB := by
  refine (hc.ite hf hg).of_enc_eq fun x => congrArg eB ?_
  by_cases h : P x <;> simp [h]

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

private theorem poly_bool_not' {f : α → Bool} (hf : ComputableInPolyTime f e encBool) :
    ComputableInPolyTime (fun x => !f x) e encBool := bool_not.comp hf

end Combinators

/-- Uniform polynomial-time lookup `(fL x).getD (fidx x) false` for a computed bit-list `fL` and
a binary-encoded index `fidx`, delegated to `listGetElem?_binary_with`. -/
private theorem poly_bitsGetD_binary {α : Type} {e : α ↪ List Bool}
    {fL : α → List Bool} {fidx : α → ℕ}
    (hL : ComputableInPolyTime fL e encBits)
    (hidx : ComputableInPolyTime fidx e encNat) :
    ComputableInPolyTime (fun x => (fL x).getD (fidx x) false) e encBool :=
  (optionGetDWithInput (listGetElem?_binary_with (bitsToList.comp hL) hidx)
    (const false)).of_enc_eq fun _ => congrArg encBool List.getD_eq_getElem?_getD.symm

section ClauseAndParamCerts

variable {α : Type} {e : α ↪ List Bool}

private theorem poly_triCl {v₀ v₁ v₂ : α → ℕ} {s₀ s₁ s₂ : α → Bool}
    (hv₀ : ComputableInPolyTime v₀ e encNat) (hs₀ : ComputableInPolyTime s₀ e encBool)
    (hv₁ : ComputableInPolyTime v₁ e encNat) (hs₁ : ComputableInPolyTime s₁ e encBool)
    (hv₂ : ComputableInPolyTime v₂ e encNat) (hs₂ : ComputableInPolyTime s₂ e encBool) :
    ComputableInPolyTime (fun x => triCl (v₀ x, s₀ x) (v₁ x, s₁ x) (v₂ x, s₂ x))
      e (encClause encNat) := by
  have hcons := cons (encProd encNat encBool)
  exact hcons.comp ((hv₀.prod hs₀).prod <|
    hcons.comp ((hv₁.prod hs₁).prod <| hcons.comp ((hv₂.prod hs₂).prod (const []))))

private theorem poly_binCl {v₀ v₁ : α → ℕ} {s₀ s₁ : α → Bool}
    (hv₀ : ComputableInPolyTime v₀ e encNat) (hs₀ : ComputableInPolyTime s₀ e encBool)
    (hv₁ : ComputableInPolyTime v₁ e encNat) (hs₁ : ComputableInPolyTime s₁ e encBool) :
    ComputableInPolyTime (fun x => binCl (v₀ x, s₀ x) (v₁ x, s₁ x)) e (encClause encNat) :=
  poly_triCl hv₀ hs₀ hv₁ hs₁ hv₁ hs₁

private theorem poly_unitCl {v : α → ℕ} {s : α → Bool}
    (hv : ComputableInPolyTime v e encNat) (hs : ComputableInPolyTime s e encBool) :
    ComputableInPolyTime (fun x => unitCl (v x, s x)) e (encClause encNat) :=
  poly_triCl hv hs hv hs hv hs

/-! ### Uniform-in-`LinTable` parameter certificates -/

private theorem polyTime_m_unary_univ :
    ComputableInPolyTime (fun p : LinTable × ℕ => p.1.m p.2) encTableNat encUnary := by
  have ht := fst encLinTable encNat
  have hn := snd encLinTable encNat
  have harg : ComputableInPolyTime (fun p : LinTable × ℕ => p.1.c₁ * p.2 + p.1.c₂ + p.2 + 3)
      encTableNat encNat :=
    binary_add' (binary_add' (binary_add' (binary_mul' (poly_c₁ ht) hn) (poly_c₂ ht)) hn)
      (const 3)
  have hsz := binary_size.comp harg
  exact (poly_ite_prop (unary_le.comp ((const 2).prod hsz)) hsz (const 2)).of_enc_eq fun p => by
    refine congrArg encUnary ?_
    dsimp only [m, Function.comp_apply]
    rcases le_total 2 (p.1.c₁ * p.2 + p.1.c₂ + p.2 + 3).size with h | h
    · rw [max_eq_right h, ite_eq_left h]
    · by_cases h2 : 2 ≤ (p.1.c₁ * p.2 + p.1.c₂ + p.2 + 3).size
      · rw [max_eq_right h2, ite_eq_left h2]
      · rw [max_eq_left h, ite_eq_right h2]

private theorem poly_m {ftbl : α → LinTable} {fn : α → ℕ}
    (htbl : ComputableInPolyTime ftbl e encLinTable) (hn : ComputableInPolyTime fn e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).m (fn x)) e encNat :=
  unary_to_binary.comp (polyTime_m_unary_univ.comp (htbl.prod hn))

private theorem poly_two_pow_m {ftbl : α → LinTable} {fn : α → ℕ}
    (htbl : ComputableInPolyTime ftbl e encLinTable) (hn : ComputableInPolyTime fn e encNat) :
    ComputableInPolyTime (fun x => 2 ^ (ftbl x).m (fn x)) e encNat :=
  binary_two_pow.comp (polyTime_m_unary_univ.comp (htbl.prod hn))

private theorem poly_two_pow_m_succ {ftbl : α → LinTable} {fn : α → ℕ}
    (htbl : ComputableInPolyTime ftbl e encLinTable) (hn : ComputableInPolyTime fn e encNat) :
    ComputableInPolyTime (fun x => 2 ^ ((ftbl x).m (fn x) + 1)) e encNat :=
  (binary_mul' (poly_two_pow_m htbl hn) (const 2)).of_enc_eq fun _ => congrArg encNat (pow_succ 2 _)

private theorem poly_rSub {ftbl : α → LinTable} {fn : α → ℕ}
    (htbl : ComputableInPolyTime ftbl e encLinTable) (hn : ComputableInPolyTime fn e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).rSub (fn x)) e encNat :=
  binary_add' (binary_add' (binary_mul' (const 6) (poly_m htbl hn)) (poly_numTr htbl)) (const 24)

private theorem poly_rLay {ftbl : α → LinTable} {fn : α → ℕ}
    (htbl : ComputableInPolyTime ftbl e encLinTable) (hn : ComputableInPolyTime fn e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).rLay (fn x)) e encNat :=
  binary_mul' (binary_add' (poly_m htbl hn) (const 3)) (binary_add' (poly_m htbl hn) (const 3))

private theorem polyTime_varBitWidth_unary_univ :
    ComputableInPolyTime (fun p : LinTable × ℕ => p.1.varBitWidth p.2) encTableNat encUnary := by
  have ht := fst encLinTable encNat
  have hn := snd encLinTable encNat
  exact (binary_size.comp (binary_mul' (binary_mul' (binary_mul'
    (binary_mul' (poly_two_pow_m_succ ht hn) (const rBlk)) (poly_rTape ht))
    (poly_rLay ht hn)) (poly_rSub ht hn))).of_enc_eq fun _ => by
      dsimp only [varBitWidth, maxRawVar, Function.comp_apply]

private theorem poly_padVar {ftbl : α → LinTable} {fn : α → ℕ}
    (htbl : ComputableInPolyTime ftbl e encLinTable) (hn : ComputableInPolyTime fn e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).padVar (fn x)) e encNat :=
  (binary_two_pow.comp (polyTime_varBitWidth_unary_univ.comp (htbl.prod hn))).of_enc_eq fun _ => by
    dsimp only [padVar, Function.comp_apply]

private theorem poly_varIdx {ftbl : α → LinTable} {fn fw fb ft fl fs : α → ℕ}
    (htbl : ComputableInPolyTime ftbl e encLinTable)
    (hn : ComputableInPolyTime fn e encNat) (hw : ComputableInPolyTime fw e encNat)
    (hb : ComputableInPolyTime fb e encNat) (ht : ComputableInPolyTime ft e encNat)
    (hl : ComputableInPolyTime fl e encNat) (hs : ComputableInPolyTime fs e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).varIdx (fn x) (fw x) (fb x) (ft x) (fl x) (fs x))
      e encNat :=
  (binary_add' (poly_padVar htbl hn) (binary_add' (binary_mul' (binary_add' (binary_mul'
    (binary_add' (binary_mul' (binary_add' (binary_mul' hw (const rBlk)) hb) (poly_rTape htbl)) ht)
    (poly_rLay htbl hn)) hl) (poly_rSub htbl hn)) hs)).of_enc_eq fun _ => congrArg encNat rfl

private theorem poly_tautCl {ftbl : α → LinTable} {fn : α → ℕ}
    (htbl : ComputableInPolyTime ftbl e encLinTable) (hn : ComputableInPolyTime fn e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).tautCl (fn x)) e (encClause encNat) :=
  let hp := poly_padVar htbl hn
  poly_triCl hp (const true) hp (const false) hp (const false)

/-- Syntax-directed decomposition for binary `ComputableInPolyTime` expressions over `LinTable`
primitives and base clause constructors. -/
local macro "poly_core_step" : tactic => `(tactic|
  with_reducible first
  | assumption
  | apply ComputableInPolyTime.const
  | apply ComputableInPolyTime.binary_add'
  | apply ComputableInPolyTime.binary_sub'
  | apply ComputableInPolyTime.binary_mul'
  | apply poly_varIdx
  | apply ComputableInPolyTime.ite
  | apply poly_ite_prop
  | apply ComputableInPolyTime.binary_lt'
  | apply ComputableInPolyTime.binary_le'
  | apply ComputableInPolyTime.beq
  | apply ComputableInPolyTime.bool_and'
  | apply poly_div'
  | apply poly_mod'
  | apply poly_tautCl | apply poly_unitCl | apply poly_binCl | apply poly_triCl
  | apply poly_two_pow_m_succ | apply poly_two_pow_m | apply poly_m
  | apply poly_k | apply poly_numTr | apply poly_rTape | apply poly_blk0PerStep
  | apply poly_testBit' | apply ComputableInPolyTime.bool_or' | apply poly_bool_not'
  | apply ComputableInPolyTime.binary_xor' | apply poly_bitsGetD_binary
  | apply poly_initOk | apply poly_acceptOk | apply poly_stepStateOk | apply poly_outStepOk
  | apply poly_inDirOk | apply poly_inRead0 | apply poly_inRead1 | apply poly_wkDirOk
  | apply poly_wkRead0 | apply poly_wkRead1 | apply poly_wkWrite0 | apply poly_wkWrite1
  | apply poly_c₁ | apply poly_c₂ | apply poly_rSub | apply poly_rLay | apply poly_padVar
  | apply ComputableInPolyTime.id'
  | apply ComputableInPolyTime.fst'
  | apply ComputableInPolyTime.snd')

section TableCerts

variable {ftbl : α → LinTable} {fn : α → ℕ}
  (htbl : ComputableInPolyTime ftbl e encLinTable) (hn : ComputableInPolyTime fn e encNat)
include htbl hn

private theorem poly_xorCl {fa fb fs foff : α → ℕ}
    (ha : ComputableInPolyTime fa e encNat) (hb : ComputableInPolyTime fb e encNat)
    (hs : ComputableInPolyTime fs e encNat) (hoff : ComputableInPolyTime foff e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).xorCl (fn x) (fa x) (fb x) (fs x) (foff x))
      e (encClause encNat) := by dsimp only [xorCl]; repeat poly_core_step

private theorem poly_xnorCl {fa fb fe foff : α → ℕ}
    (ha : ComputableInPolyTime fa e encNat) (hb : ComputableInPolyTime fb e encNat)
    (he : ComputableInPolyTime fe e encNat) (hoff : ComputableInPolyTime foff e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).xnorCl (fn x) (fa x) (fb x) (fe x) (foff x))
      e (encClause encNat) := by dsimp only [xnorCl]; repeat poly_core_step

private theorem poly_andCl {fa fb fo foff : α → ℕ}
    (ha : ComputableInPolyTime fa e encNat) (hb : ComputableInPolyTime fb e encNat)
    (ho : ComputableInPolyTime fo e encNat) (hoff : ComputableInPolyTime foff e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).andCl (fn x) (fa x) (fb x) (fo x) (foff x))
      e (encClause encNat) := by dsimp only [andCl]; repeat poly_core_step

private theorem poly_andNotCl {fa fb fo foff : α → ℕ}
    (ha : ComputableInPolyTime fa e encNat) (hb : ComputableInPolyTime fb e encNat)
    (ho : ComputableInPolyTime fo e encNat) (hoff : ComputableInPolyTime foff e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).andNotCl (fn x) (fa x) (fb x) (fo x) (foff x))
      e (encClause encNat) := by dsimp only [andNotCl]; repeat poly_core_step

private theorem poly_andEqBoolCl {fa fb fo foff : α → ℕ} {ft : α → Bool}
    (ha : ComputableInPolyTime fa e encNat) (hb : ComputableInPolyTime fb e encNat)
    (ho : ComputableInPolyTime fo e encNat) (ht : ComputableInPolyTime ft e encBool)
    (hoff : ComputableInPolyTime foff e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).andEqBoolCl (fn x) (fa x) (fb x) (fo x) (ft x) (foff x))
      e (encClause encNat) :=
  ht.ite (poly_andCl htbl hn ha hb ho hoff) (poly_andNotCl htbl hn ha hb ho hoff)

private theorem poly_orCl {fa fb fo foff : α → ℕ}
    (ha : ComputableInPolyTime fa e encNat) (hb : ComputableInPolyTime fb e encNat)
    (ho : ComputableInPolyTime fo e encNat) (hoff : ComputableInPolyTime foff e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).orCl (fn x) (fa x) (fb x) (fo x) (foff x))
      e (encClause encNat) := by dsimp only [orCl]; repeat poly_core_step

private theorem poly_guardEqCl {fgv fa fb foff : α → ℕ} {fgs : α → Bool}
    (hgv : ComputableInPolyTime fgv e encNat) (hgs : ComputableInPolyTime fgs e encBool)
    (ha : ComputableInPolyTime fa e encNat) (hb : ComputableInPolyTime fb e encNat)
    (hoff : ComputableInPolyTime foff e encNat) :
    ComputableInPolyTime
      (fun x => (ftbl x).guardEqCl (fn x) (fgv x, fgs x) (fa x) (fb x) (foff x))
      e (encClause encNat) := by dsimp only [guardEqCl]; repeat poly_core_step

private theorem poly_eqCl {fa fb foff : α → ℕ}
    (ha : ComputableInPolyTime fa e encNat) (hb : ComputableInPolyTime fb e encNat)
    (hoff : ComputableInPolyTime foff e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).eqCl (fn x) (fa x) (fb x) (foff x))
      e (encClause encNat) := by dsimp only [eqCl]; repeat poly_core_step

private theorem poly_oneHotCl {fw flen fidx fcsel : α → ℕ} (blkHot blkOr : ℕ)
    (hw : ComputableInPolyTime fw e encNat) (hlen : ComputableInPolyTime flen e encNat)
    (hidx : ComputableInPolyTime fidx e encNat) (hcsel : ComputableInPolyTime fcsel e encNat) :
    ComputableInPolyTime
      (fun x => (ftbl x).oneHotCl (fn x) (fw x) blkHot blkOr (flen x) (fidx x) (fcsel x))
      e (encClause encNat) := by dsimp only [oneHotCl]; repeat poly_core_step

/-! ### Uniform sub-block size and clause certificates -/

private theorem poly_blk1PerStep :
    ComputableInPolyTime (fun x => (ftbl x).blk1PerStep (fn x)) e encNat := by
  dsimp only [blk1PerStep]; repeat poly_core_step

private theorem poly_blk2PerStep :
    ComputableInPolyTime (fun x => (ftbl x).blk2PerStep (fn x)) e encNat := by
  dsimp only [blk2PerStep]; repeat poly_core_step

private theorem poly_blk3PerStep :
    ComputableInPolyTime (fun x => (ftbl x).blk3PerStep (fn x)) e encNat := by
  dsimp only [blk3PerStep]; repeat poly_core_step

private theorem poly_blk4PerStep :
    ComputableInPolyTime (fun x => (ftbl x).blk4PerStep (fn x)) e encNat := by
  dsimp only [blk4PerStep]; repeat poly_core_step

private theorem poly_blk0Size :
    ComputableInPolyTime (fun x => (ftbl x).blk0Size (fn x)) e encNat := by
  dsimp only [blk0Size]; repeat poly_core_step

private theorem poly_blk1Size :
    ComputableInPolyTime (fun x => (ftbl x).blk1Size (fn x)) e encNat :=
  binary_mul' (poly_two_pow_m htbl hn) (poly_blk1PerStep htbl hn)

private theorem poly_blk2Size :
    ComputableInPolyTime (fun x => (ftbl x).blk2Size (fn x)) e encNat :=
  binary_mul' (binary_mul' (poly_k htbl) (poly_two_pow_m htbl hn)) (poly_blk2PerStep htbl hn)

private theorem poly_blk3Size :
    ComputableInPolyTime (fun x => (ftbl x).blk3Size (fn x)) e encNat :=
  binary_mul' (binary_mul' (poly_k htbl) (poly_two_pow_m htbl hn)) (poly_blk3PerStep htbl hn)

private theorem poly_blk4Size :
    ComputableInPolyTime (fun x => (ftbl x).blk4Size (fn x)) e encNat :=
  binary_mul' (poly_two_pow_m htbl hn) (poly_blk4PerStep htbl hn)

private theorem poly_blk5aSize :
    ComputableInPolyTime (fun x => (ftbl x).blk5aSize (fn x)) e encNat := by
  dsimp only [blk5aSize]; repeat poly_core_step

private theorem poly_blk5bSize :
    ComputableInPolyTime (fun x => (ftbl x).blk5bSize (fn x)) e encNat := by
  dsimp only [blk5bSize]; repeat poly_core_step

private theorem poly_blk6aSize :
    ComputableInPolyTime (fun x => (ftbl x).blk6aSize (fn x)) e encNat := by
  dsimp only [blk6aSize]; repeat poly_core_step

private theorem poly_blk6bSize :
    ComputableInPolyTime (fun x => (ftbl x).blk6bSize (fn x)) e encNat := by
  dsimp only [blk6bSize]; repeat poly_core_step

/-- Extended syntax-directed step including clause gadgets and per-step/block sizes. -/
local macro "poly_cl_step" : tactic => `(tactic|
  with_reducible first
  | poly_core_step
  | apply poly_xorCl | apply poly_xnorCl | apply poly_andCl | apply poly_andNotCl
  | apply poly_andEqBoolCl | apply poly_orCl | apply poly_guardEqCl | apply poly_eqCl
  | apply poly_oneHotCl
  | apply poly_blk1PerStep | apply poly_blk2PerStep | apply poly_blk3PerStep
  | apply poly_blk4PerStep
  | apply poly_blk0Size | apply poly_blk1Size | apply poly_blk2Size | apply poly_blk3Size
  | apply poly_blk4Size | apply poly_blk5aSize | apply poly_blk5bSize
  | apply poly_blk6aSize | apply poly_blk6bSize)

private theorem poly_blk0Cl {fidx : α → ℕ} (hidx : ComputableInPolyTime fidx e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).blk0Cl (fn x) (fidx x)) e (encClause encNat) := by
  dsimp only [blk0Cl]; repeat poly_cl_step

private theorem poly_blk1Cl {fidx : α → ℕ} (hidx : ComputableInPolyTime fidx e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).blk1Cl (fn x) (fidx x)) e (encClause encNat) := by
  dsimp only [blk1Cl]; repeat poly_cl_step

private theorem poly_blk2Cl {fidx : α → ℕ} (hidx : ComputableInPolyTime fidx e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).blk2Cl (fn x) (fidx x)) e (encClause encNat) := by
  dsimp only [blk2Cl]; repeat poly_cl_step

private theorem poly_blk3Cl {fidx : α → ℕ} (hidx : ComputableInPolyTime fidx e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).blk3Cl (fn x) (fidx x)) e (encClause encNat) := by
  dsimp only [blk3Cl]; repeat poly_cl_step

private theorem poly_blk4Cl {fidx : α → ℕ} (hidx : ComputableInPolyTime fidx e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).blk4Cl (fn x) (fidx x)) e (encClause encNat) := by
  dsimp only [blk4Cl]; repeat poly_cl_step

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
  have hmU : ComputableInPolyTime (fun x => (ftbl x).m (fn x) + 1) e encUnary :=
    unary_add.comp ((polyTime_m_unary_univ.comp (htbl.prod hn)).prod (const 1))
  have h2h : ComputableInPolyTime (fun x => 2 ^ min ((ftbl x).m (fn x) + 1) (fh x)) e encNat :=
    binary_two_pow.comp (binary_min_unary' hmU hh)
  dsimp only [sortCl]
  apply poly_ite_of_eq
  · repeat poly_cl_step
  · intro x hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hpow : 2 ^ fh x = 2 ^ min ((ftbl x).m (fn x) + 1) (fh x) :=
      congrArg (2 ^ ·) (Nat.min_eq_right (by have := hLle x; omega)).symm
    rw [hpow]
  · repeat poly_cl_step
  · exact poly_tautCl htbl hn

private theorem poly_adjCl {ftape fL fu fsub fcsel : α → ℕ}
    (htape : ComputableInPolyTime ftape e encNat) (hL : ComputableInPolyTime fL e encNat)
    (h2L : ComputableInPolyTime (fun x => 2 ^ fL x) e encNat)
    (hu : ComputableInPolyTime fu e encNat) (hsub : ComputableInPolyTime fsub e encNat)
    (hcsel : ComputableInPolyTime fcsel e encNat) :
    ComputableInPolyTime
      (fun x => (ftbl x).adjCl (fn x) (ftape x) (fL x) (fu x) (fsub x) (fcsel x))
      e (encClause encNat) := by dsimp only [adjCl]; repeat poly_cl_step

private theorem poly_blk5aCl {fidx : α → ℕ} (hidx : ComputableInPolyTime fidx e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).blk5aCl (fn x) (fidx x)) e (encClause encNat) := by
  dsimp only [blk5aCl]
  apply poly_ite_prop
  · repeat poly_cl_step
  · apply poly_sortCl htbl hn (fun _ => Nat.le_succ _); all_goals repeat poly_cl_step
  · exact poly_tautCl htbl hn

private theorem poly_blk5bCl {fidx : α → ℕ} (hidx : ComputableInPolyTime fidx e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).blk5bCl (fn x) (fidx x)) e (encClause encNat) := by
  dsimp only [blk5bCl]
  apply poly_sortCl htbl hn (fun _ => le_rfl); all_goals repeat poly_cl_step

private theorem poly_blk6aCl {fidx : α → ℕ} (hidx : ComputableInPolyTime fidx e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).blk6aCl (fn x) (fidx x)) e (encClause encNat) := by
  dsimp only [blk6aCl]
  apply poly_ite_prop
  · repeat poly_cl_step
  · apply poly_adjCl htbl hn; all_goals repeat poly_cl_step
  · exact poly_tautCl htbl hn

private theorem poly_blk6bCl {fidx : α → ℕ} (hidx : ComputableInPolyTime fidx e encNat) :
    ComputableInPolyTime (fun x => (ftbl x).blk6bCl (fn x) (fidx x)) e (encClause encNat) := by
  dsimp only [blk6bCl]
  apply poly_ite_prop
  · repeat poly_cl_step
  · apply poly_adjCl htbl hn; all_goals repeat poly_cl_step
  · exact poly_tautCl htbl hn

end TableCerts

end ClauseAndParamCerts

theorem polyTime_clauseWidth_univ :
    ComputableInPolyTime (fun p : LinTable × ℕ => clauseBitWidth (p.1.varBitWidth p.2))
      encTableNat encNat :=
  (binary_add' (binary_mul' (const 24) (unary_to_binary.comp polyTime_varBitWidth_unary_univ))
    (const 55)).of_enc_eq fun _ => by dsimp only [clauseBitWidth, Function.comp_apply]

/-- Uniform binary polynomial-time certificate for `numIndepClauses`. -/
theorem polyTime_numIndepClauses_univ :
    ComputableInPolyTime (fun p : LinTable × ℕ => p.1.numIndepClauses p.2) encTableNat encNat := by
  have ht := fst encLinTable encNat
  have hn := snd encLinTable encNat
  exact binary_add' (binary_add' (binary_add' (binary_add' (binary_add' (binary_add'
    (binary_add' (binary_add' (poly_blk0Size ht hn) (poly_blk1Size ht hn)) (poly_blk2Size ht hn))
    (poly_blk3Size ht hn)) (poly_blk4Size ht hn)) (poly_blk5aSize ht hn)) (poly_blk5bSize ht hn))
    (poly_blk6aSize ht hn)) (poly_blk6bSize ht hn)

/-- Uniform binary polynomial-time certificate for `indepClauseAt`. -/
private theorem polyTime_indepClauseAt_univ :
    ComputableInPolyTime (fun p : LinTable × IndepClauseQuery => p.1.indepClauseAt p.2.len p.2.idx)
      (encProd encLinTable encIndepClauseQuery) (encClause encNat) := by
  have htbl := fst encLinTable encIndepClauseQuery
  have hq := snd encLinTable encIndepClauseQuery
  have hn := encIndepClauseQuery_len_polyTime hq
  have hidx := encIndepClauseQuery_idx_polyTime hq
  have ho1 := poly_blk0Size htbl hn
  have ho2 := binary_add' ho1 (poly_blk1Size htbl hn)
  have ho3 := binary_add' ho2 (poly_blk2Size htbl hn)
  have ho4 := binary_add' ho3 (poly_blk3Size htbl hn)
  have ho5 := binary_add' ho4 (poly_blk4Size htbl hn)
  have ho6 := binary_add' ho5 (poly_blk5aSize htbl hn)
  have ho7 := binary_add' ho6 (poly_blk5bSize htbl hn)
  have ho8 := binary_add' ho7 (poly_blk6aSize htbl hn)
  exact poly_ite_prop (binary_lt' hidx ho1) (poly_blk0Cl htbl hn hidx) <|
    poly_ite_prop (binary_lt' hidx ho2) (poly_blk1Cl htbl hn (binary_sub' hidx ho1)) <|
    poly_ite_prop (binary_lt' hidx ho3) (poly_blk2Cl htbl hn (binary_sub' hidx ho2)) <|
    poly_ite_prop (binary_lt' hidx ho4) (poly_blk3Cl htbl hn (binary_sub' hidx ho3)) <|
    poly_ite_prop (binary_lt' hidx ho5) (poly_blk4Cl htbl hn (binary_sub' hidx ho4)) <|
    poly_ite_prop (binary_lt' hidx ho6) (poly_blk5aCl htbl hn (binary_sub' hidx ho5)) <|
    poly_ite_prop (binary_lt' hidx ho7) (poly_blk5bCl htbl hn (binary_sub' hidx ho6)) <|
    poly_ite_prop (binary_lt' hidx ho8) (poly_blk6aCl htbl hn (binary_sub' hidx ho7))
      (poly_blk6bCl htbl hn (binary_sub' hidx ho8))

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
  have htbl := fst encLinTable encInputClauseQuery
  have hq := snd encLinTable encInputClauseQuery
  have hn := encInputClauseQuery_len_polyTime hq
  have hp := encInputClauseQuery_pos_polyTime hq
  have hb := encInputClauseQuery_bit_polyTime hq
  have hsub := encInputClauseQuery_sub_polyTime hq
  have h2L := binary_mul' (const 2) (binary_add' (poly_m htbl hn) (const 1))
  exact poly_ite_prop (binary_lt' hp (poly_two_pow_m htbl hn))
    ((beq hsub (const 0)).ite
      (poly_unitCl (poly_varIdx htbl hn hp (const 8) (poly_k htbl) (const 0)
        (binary_add' h2L (const 3))) (const true))
      (poly_unitCl (poly_varIdx htbl hn hp (const 8) (poly_k htbl) (const 0)
        (binary_add' h2L (const 4))) hb))
    (poly_tautCl htbl hn)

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
