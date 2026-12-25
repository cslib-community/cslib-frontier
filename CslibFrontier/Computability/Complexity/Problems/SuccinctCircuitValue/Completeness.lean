/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SuccinctCircuitValue
import CslibFrontier.Computability.Complexity.Classes.EXP.SuccinctTableau
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Fin
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# `EXP`-completeness of the succinct circuit value problem

This module proves that `Cslib.Complexity.SuccinctCVP` is `EXP`-hard
(`Cslib.Complexity.SuccinctCVP.polyTimeHard_EXP`), and hence `EXP`-complete
(`Cslib.Complexity.SuccinctCVP.polyTimeComplete_EXP`), under polynomial-time many-one reductions.

Given any problem `A ∈ EXP enc`, `Cslib.Complexity.nonempty_expTableau_of_mem_EXP` supplies a
deterministic multi-tape machine `tm` deciding padded instances
`delimit (enc a) ++ 1 ^ (2 ^ f |enc a|)` of length `n a` within
`T a = CircuitValue.timeBound C d (n a)` steps. Its uniform tableau circuit
(`Cslib.Circuits.Boolean.Tableau.gateCode`) has `n a` input wires and `numGates k State (T a)`
internal De Morgan gates, and every gate index and predecessor wire fits in
`W a = (n a + numGates k State (T a)).size` bits. We show that the per-gate description function
mapping `(a, lowBits (W a) i)` to the `(3 + 2 * W a)`-bit encoding of gate `i` (input constants
below `n a`, tableau gates from `n a` to `n a + numGates - 1`, dummy `false` gates up to
`2 ^ W a - 2`, and a self-conjunction of `Tableau.outWire` at the final gate `2 ^ W a - 1`) is
computable in polynomial time, and compile it uniformly via
`Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily_exact` into a succinct De Morgan
circuit.

As an immediate consequence of `P ⊊ EXP` (`Cslib.Complexity.P_ssubset_EXP`), `SuccinctCVP` does
not belong to `P` (`Cslib.Complexity.SuccinctCVP.notMem_P`).

Background on `EXP`-completeness of succinct circuit value is given in
[PapadimitriouYannakakis1986], [BalcazarLozanoToran1992], and [Papadimitriou94] (bibliographic
context only; primary texts were not inspected locally, so no theorem locators are attributed).

## Main results

* `Cslib.Complexity.SuccinctCVP.polyTimeHard_EXP`: `SuccinctCVP` is `EXP`-hard under
  polynomial-time many-one reductions.
* `Cslib.Complexity.SuccinctCVP.polyTimeComplete_EXP`: `SuccinctCVP` is `EXP`-complete under
  polynomial-time many-one reductions.
* `Cslib.Complexity.SuccinctCVP.notMem_P`: `SuccinctCVP` is not in `P`.

## References

* [C. H. Papadimitriou and M. Yannakakis, *A Note on Succinct Representations of
  Graphs*][PapadimitriouYannakakis1986]
* [J. L. Balcázar, A. Lozano, and J. Torán, *The Complexity of Algorithmic Problems on Succinct
  Instances*][BalcazarLozanoToran1992]
* [C. H. Papadimitriou, *Computational Complexity*][Papadimitriou94]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Complexity.SuccinctCVP

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Tableau
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. Polynomial-time evaluation of uniform tableau gate descriptions -/

section TableauPolyTime

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]

private theorem argsOf_getD_zero (op : Boolean.Op) (a b : ℕ) :
    (argsOf op a b).getD 0 0 = if 2 ≤ op.toNat then a else 0 := by
  rcases op with (_ | _) | _ | _ | _ <;> rfl

private theorem argsOf_getD_one (op : Boolean.Op) (a b : ℕ) :
    (argsOf op a b).getD 1 0 = if 3 ≤ op.toNat then b else 0 := by
  rcases op with (_ | _) | _ | _ | _ <;> rfl

private abbrev Nat4 : Type := (ℕ × ℕ) × (ℕ × ℕ)

private abbrev encNat4 : Nat4 ↪ List Bool :=
  encProd (encProd encNat encNat) (encProd encNat encNat)

omit [Fintype State] [DecidableEq State] in
private theorem computableInPolyTime_guardTest (gd : Guard) :
    ComputableInPolyTime (fun p : Nat4 => gd.test p.1.1 p.1.2 p.2.2) encNat4 encBool := by
  cases gd <;> simp only [Guard.test, numCols] <;> polytime

omit [Fintype State] [DecidableEq State] in
private theorem computableInPolyTime_colSelApply (cs : ColSel) :
    ComputableInPolyTime (fun p : Nat4 => cs.apply p.1.2 p.2.2) encNat4 encNat := by
  cases cs <;> simp only [ColSel.apply] <;> polytime

omit [DecidableEq State] in
private theorem computableInPolyTime_layout {α : Type} {encIn : α ↪ List Bool}
    {T : α → ℕ} (hT : ComputableInPolyTime T encIn encNat) :
    ComputableInPolyTime (fun a => globStart k (T a)) encIn encNat ∧
    ComputableInPolyTime (fun a => gfStart k State (T a)) encIn encNat ∧
    ComputableInPolyTime (fun a => colStart k State (T a)) encIn encNat ∧
    ComputableInPolyTime (fun a => blockSize k State (T a)) encIn encNat := by
  have hgs : ComputableInPolyTime (fun a => globStart k (T a)) encIn encNat := by
    unfold globStart numCols; fun_prop
  have hgf : ComputableInPolyTime (fun a => gfStart k State (T a)) encIn encNat :=
    binary_add' hgs (const (globWidth k State))
  have hcs : ComputableInPolyTime (fun a => colStart k State (T a)) encIn encNat :=
    binary_add' hgf (const (gfWidth State))
  have hbs : ComputableInPolyTime (fun a => blockSize k State (T a)) encIn encNat := by
    unfold blockSize numCols; fun_prop
  exact ⟨hgs, hgf, hcs, hbs⟩

omit [DecidableEq State] in
private theorem computableInPolyTime_locOffset (l : Loc k State)
    {c : Nat4 → ℕ} (hc : ComputableInPolyTime c encNat4 encNat) :
    ComputableInPolyTime (fun p : Nat4 => l.offset p.1.2 (c p)) encNat4 encNat := by
  have hT : ComputableInPolyTime (fun p : Nat4 => p.1.2) encNat4 encNat := by polytime
  obtain ⟨hgs, hgf, hcs, _⟩ := computableInPolyTime_layout (k := k) (State := State) hT
  rcases l with l | l | ⟨f, b, j⟩ | ⟨f, b, j⟩ <;> simp only [Loc.offset] <;> polytime

omit [DecidableEq State] in
private theorem computableInPolyTime_resolve_fixed (r : Ref k State) :
    ComputableInPolyTime (fun p : Nat4 => r.resolve p.1.1 p.1.2 p.2.1 p.2.2) encNat4 encNat := by
  rcases r with _ | _ | _ | ⟨prev, l, cs, gd⟩
  · polytime [Ref.resolve]
  · polytime [Ref.resolve]
  · polytime [Ref.resolve]
  · have hT : ComputableInPolyTime (fun p : Nat4 => p.1.2) encNat4 encNat := by polytime
    have hgd := computableInPolyTime_guardTest gd
    have hbs := (computableInPolyTime_layout (k := k) (State := State) hT).2.2.2
    have hloc := computableInPolyTime_locOffset l (computableInPolyTime_colSelApply cs)
    cases prev <;> simp only [Ref.resolve, wire] <;> polytime

private theorem computableInPolyTime_initBit_fixed (tm : MultiTapeTM k Bool State)
    (l : Loc k State) :
    ComputableInPolyTime (fun p : Nat4 => initBit tm p.1.2 p.2.2 l) encNat4 encBool := by
  rcases l with _ | _ | ⟨f, b, j⟩ | ⟨f, b, j⟩
  · polytime [initBit]
  · polytime [initBit]
  · cases b <;> simp only [initBit] <;> polytime
  · cases b
    · polytime [initBit]
    · cases f <;> simp only [initBit, colInit] <;> polytime

private noncomputable def gateTriple (tm : MultiTapeTM k Bool State) (n T g : ℕ) : ℕ × ℕ × ℕ :=
  let gc := gateCode tm n T g
  (gc.1.toNat, gc.2.getD 0 0, gc.2.getD 1 0)

private theorem computableInPolyTime_gateAt_fixed (tm : MultiTapeTM k Bool State)
    (l : Loc k State) :
    ComputableInPolyTime (fun p : Nat4 =>
      let g := gateAt tm p.1.1 p.1.2 p.2.1 p.2.2 l
      (g.1.toNat, g.2.getD 0 0, g.2.getD 1 0))
      encNat4 (encProd encUnary (encProd encNat encNat)) := by
  have hzero : ComputableInPolyTime (fun p : Nat4 => ((Op.const (initBit tm p.1.2 p.2.2 l)).toNat,
      (0, 0))) encNat4 (encProd encUnary (encProd encNat encNat)) := by
    have h1 := (of_finite (encOut := encUnary) fun b : Bool => (Op.const b).toNat).comp
      (computableInPolyTime_initBit_fixed tm l)
    polytime
  let op := (table tm l).1; let r₁ := (table tm l).2.1; let r₂ := (table tm l).2.2
  have hp1 := computableInPolyTime_resolve_fixed r₁
  have hp2 := computableInPolyTime_resolve_fixed r₂
  have h : ComputableInPolyTime (fun p : Nat4 =>
      if p.2.1 = 0 then ((Op.const (initBit tm p.1.2 p.2.2 l)).toNat, (0, 0))
      else (op.toNat,
        (if 2 ≤ op.toNat then r₁.resolve p.1.1 p.1.2 p.2.1 p.2.2 else 0,
         if 3 ≤ op.toNat then r₂.resolve p.1.1 p.1.2 p.2.1 p.2.2 else 0)))
      encNat4 (encProd encUnary (encProd encNat encNat)) := by
    by_cases h2 : 2 ≤ op.toNat <;> by_cases h3 : 3 ≤ op.toNat <;> simp only [h2, h3, ↓reduceIte] <;>
      polytime
  refine h.of_enc_eq fun p => congrArg _ ?_
  by_cases ht0 : p.2.1 = 0
  · simp [gateAt, ht0]
  · simp only [gateAt, ht0, ↓reduceIte, op, r₁, r₂]
    rw [argsOf_getD_zero, argsOf_getD_one]

private theorem computableInPolyTime_finMod_binary {α : Type} {encIn : α ↪ List Bool}
    {f : α → ℕ} (hf : ComputableInPolyTime f encIn encNat) {B : ℕ} (hB : 0 < B) :
    ComputableInPolyTime (fun a => (⟨f a % B, Nat.mod_lt _ hB⟩ : Fin B))
      encIn (encFinEnum (Fin B)) := by
  have hu : ComputableInPolyTime (fun a => min B (f a % B)) encIn encUnary :=
    binary_min_unary' (by polytime : ComputableInPolyTime (fun _ : α => B) encIn encUnary)
      (binary_mod.comp (hf.prod (const B)))
  refine ((unary_finMod hB (encFinEnum (Fin B))).comp hu).of_enc_eq fun a => ?_
  have hlt : f a % B < B := Nat.mod_lt _ hB
  simp [Nat.min_eq_right hlt.le, Nat.mod_eq_of_lt hlt]

omit [DecidableEq State] in
private theorem globWidth_pos : 0 < globWidth k State := by
  have hcard : 0 < Fintype.card (Attr k State) := Fintype.card_pos_iff.2 ⟨.inMove 0⟩
  have hmul := Nat.mul_le_mul_right (numSit k State + 1) (Nat.one_le_iff_ne_zero.2 hcard.ne')
  simp only [globWidth]; omega

omit [DecidableEq State] in
private theorem computableInPolyTime_posOf_loc :
    ComputableInPolyTime (fun p : ℕ × ℕ => (posOf (k := k) (State := State) p.1 p.2).2)
      (encProd encNat encNat) (encFinite (Loc k State)) := by
  let eNN := encProd encNat encNat; let eL := encFinite (Loc k State)
  have hT : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) eNN encNat := by polytime
  obtain ⟨hgs, hgf, hcs, _⟩ := computableInPolyTime_layout (k := k) (State := State) hT
  have hl1 : ComputableInPolyTime (fun p : ℕ × ℕ => Loc.scan (ScanLoc.ofIdx (p.2 % scanWidth k)))
      eNN eL := (of_finite (encOut := eL) fun i : Fin (scanWidth k) =>
    (Loc.scan (ScanLoc.ofIdx i.val) : Loc k State)).comp
      (computableInPolyTime_finMod_binary (f := fun p : ℕ × ℕ => p.2) (by polytime) scanWidth_pos)
  have hl2 : ComputableInPolyTime
      (fun p : ℕ × ℕ => Loc.glob (GlobLoc.ofIdx ((p.2 - globStart k p.1) % globWidth k State)))
      eNN eL := (of_finite (encOut := eL) fun i : Fin (globWidth k State) =>
    (Loc.glob (GlobLoc.ofIdx i.val) : Loc k State)).comp
      (computableInPolyTime_finMod_binary (f := fun p : ℕ × ℕ => p.2 - globStart k p.1)
        (by polytime) globWidth_pos)
  have hl3 : ComputableInPolyTime (fun p : ℕ × ℕ =>
      let u := (p.2 - gfStart k State p.1) % gfWidth State
      Loc.gf (GFeat.ofIdx (u / 16)) (gadgetB u) (gadgetJ u)) eNN eL :=
    (of_finite (encOut := eL) fun i : Fin (gfWidth State) =>
      (Loc.gf (GFeat.ofIdx (i.val / 16)) (gadgetB i.val) (gadgetJ i.val) : Loc k State)).comp
      (computableInPolyTime_finMod_binary (f := fun p : ℕ × ℕ => p.2 - gfStart k State p.1)
        (by polytime) (by simp [gfWidth]))
  have hl4 : ComputableInPolyTime (fun p : ℕ × ℕ =>
      let u := (p.2 - colStart k State p.1) % colWidth k
      Loc.col (ColFeat.ofIdx (u / 16)) (gadgetB u) (gadgetJ u)) eNN eL :=
    (of_finite (encOut := eL) fun i : Fin (colWidth k) =>
      (Loc.col (ColFeat.ofIdx (i.val / 16)) (gadgetB i.val) (gadgetJ i.val) : Loc k State)).comp
      (computableInPolyTime_finMod_binary (f := fun p : ℕ × ℕ => p.2 - colStart k State p.1)
        (by polytime) (by simp [colWidth]))
  have h : ComputableInPolyTime (fun p : ℕ × ℕ =>
      if p.2 < globStart k p.1 then Loc.scan (ScanLoc.ofIdx (p.2 % scanWidth k))
      else if p.2 < gfStart k State p.1 then
        Loc.glob (GlobLoc.ofIdx ((p.2 - globStart k p.1) % globWidth k State))
      else if p.2 < colStart k State p.1 then
        let u := (p.2 - gfStart k State p.1) % gfWidth State
        Loc.gf (GFeat.ofIdx (u / 16)) (gadgetB u) (gadgetJ u)
      else
        let u := (p.2 - colStart k State p.1) % colWidth k
        Loc.col (ColFeat.ofIdx (u / 16)) (gadgetB u) (gadgetJ u)) eNN eL := by polytime
  refine h.of_enc_eq fun p => congrArg _ ?_
  have hgf_eq : gfStart k State p.1 = globStart k p.1 + globWidth k State := rfl
  have hcs_eq : colStart k State p.1 = gfStart k State p.1 + gfWidth State := rfl
  simp only [posOf]
  split_ifs <;> first
    | rfl
    | simp [Nat.mod_eq_of_lt (show p.2 - globStart k p.1 < globWidth k State by omega)]
    | simp [Nat.mod_eq_of_lt (show p.2 - gfStart k State p.1 < gfWidth State by omega)]

omit [DecidableEq State] in
private theorem computableInPolyTime_posOf_col :
    ComputableInPolyTime (fun p : ℕ × ℕ => (posOf (k := k) (State := State) p.1 p.2).1)
      (encProd encNat encNat) encNat := by
  let eNN := encProd encNat encNat
  have hT : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) eNN encNat := by polytime
  obtain ⟨hgs, _, hcs, _⟩ := computableInPolyTime_layout (k := k) (State := State) hT
  have hd1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 / scanWidth k) eNN encNat :=
    binary_div.comp (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ => (p.2, scanWidth k))
      eNN eNN)
  have hd2 : ComputableInPolyTime (fun p : ℕ × ℕ => (p.2 - colStart k State p.1) / colWidth k)
      eNN encNat := binary_div.comp (by polytime : ComputableInPolyTime
        (fun p : ℕ × ℕ => (p.2 - colStart k State p.1, colWidth k)) eNN eNN)
  have h : ComputableInPolyTime (fun p : ℕ × ℕ =>
      if p.2 < globStart k p.1 then p.2 / scanWidth k
      else if p.2 < colStart k State p.1 then 0
      else (p.2 - colStart k State p.1) / colWidth k) eNN encNat := by polytime
  refine h.of_enc_eq fun p => congrArg _ ?_
  have hgf_le : gfStart k State p.1 ≤ colStart k State p.1 := Nat.le_add_right _ _
  simp only [posOf]; split_ifs <;> first | rfl | omega

private theorem computableInPolyTime_gateTriple (tm : MultiTapeTM k Bool State) :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => gateTriple tm p.1 p.2.1 p.2.2)
      (encProd encNat (encProd encNat encNat))
      (encProd encUnary (encProd encNat encNat)) := by
  let e3 := encProd encNat (encProd encNat encNat); let eNN := encProd encNat encNat
  have hT : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.2.1) e3 encNat := by polytime
  have hB := (computableInPolyTime_layout (k := k) (State := State) hT).2.2.2
  have hdivIn : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ => (p.2.2 - 2, blockSize k State p.2.1)) e3 eNN := by polytime
  have hq : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => (p.2.2 - 2) / blockSize k State p.2.1)
      e3 encNat := binary_div.comp hdivIn
  have hr : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => (p.2.2 - 2) % blockSize k State p.2.1)
      e3 encNat := binary_mod.comp hdivIn
  have hposIn : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ => (p.2.1, (p.2.2 - 2) % blockSize k State p.2.1)) e3 eNN := by polytime
  have hcol : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ =>
      (posOf (k := k) (State := State) p.2.1 ((p.2.2 - 2) % blockSize k State p.2.1)).1)
      e3 encNat := (computableInPolyTime_posOf_col (k := k) (State := State)).comp hposIn
  have hloc : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ =>
      (posOf (k := k) (State := State) p.2.1 ((p.2.2 - 2) % blockSize k State p.2.1)).2)
      e3 (encFinite (Loc k State)) :=
    (computableInPolyTime_posOf_loc (k := k) (State := State)).comp hposIn
  have hargs : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ =>
      ((p.1, p.2.1), ((p.2.2 - 2) / blockSize k State p.2.1,
        (posOf (k := k) (State := State) p.2.1
          ((p.2.2 - 2) % blockSize k State p.2.1)).1))) e3 encNat4 := by polytime
  have hmain := finite_cases (tagEncoding := encFinite (Loc k State)) hloc fun l =>
    (computableInPolyTime_gateAt_fixed tm l).comp hargs
  have hsmall : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ => ((Op.const (decide (p.2.2 = 1))).toNat, (0, 0)))
      e3 (encProd encUnary (encProd encNat encNat)) := by
    have h1 := (of_finite (encOut := encUnary) fun b : Bool => (Op.const b).toNat).comp
      (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => decide (p.2.2 = 1)) e3 encBool)
    polytime
  refine ((binary_lt' (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.2.2) e3 encNat)
    (const 2)).ite hsmall hmain).of_enc_eq fun p => congrArg _ ?_
  by_cases hlt : p.2.2 < 2 <;> simp [gateTriple, gateCode, hlt]

end TableauPolyTime

/-! ### 2. Compiling `ExpTableau` into `SuccinctCVP` -/

section Reduction

variable {α : Type} {enc : α ↪ List Bool} {A : Set α}

private def padInput (et : ExpTableau enc A) (a : α) : List Bool :=
  delimit (enc a) ++ List.replicate (2 ^ et.f (enc a).length) true

private theorem length_padInput (et : ExpTableau enc A) (a : α) :
    (padInput et a).length = et.n a := by simp [padInput, et.n_eq]

private theorem mem_iff_outView_padInput (et : ExpTableau enc A) (a : α) :
    a ∈ A ↔ OutView.ofList (et.tm.runFrom (et.tm.initCfg (padInput et a)) (et.T a)).output =
      OutView.one true := by
  refine ⟨et.accepts a, fun h => (et.satisfiable_iff a).2 ?_⟩
  rw [Tableau.satisfiable_succinctCNF_iff et.tm (et.n_lt a) (et.length_delimit_le a)]
  exact ⟨padInput et a, length_padInput et a, List.prefix_append _ _, h⟩

private theorem mem_iff_tableauVal_outWire (et : ExpTableau enc A) (a : α) :
    a ∈ A ↔
      Tableau.val et.tm (et.T a) (padInput et a)
        (outWire et.k et.State (et.n a) (et.T a)) = true := by
  have hlen : (padInput et a).length = et.n a := length_padInput et a
  have hout := evalOutput_gates et.tm (hlen ▸ et.n_lt a)
  rw [mem_iff_outView_padInput et a]
  rw [← decide_eq_true_iff (p := OutView.ofList _ = OutView.one true), ← hout]
  simp [Tableau.val, evalOutput, hlen]

private def totalWires (et : ExpTableau enc A) (a : α) : ℕ :=
  et.n a + numGates et.k et.State (et.T a)

private def width (et : ExpTableau enc A) (a : α) : ℕ := (totalWires et a).size

private theorem totalWires_lt_two_pow_width (et : ExpTableau enc A) (a : α) :
    totalWires et a < 2 ^ width et a := Nat.lt_size_self _

private def packGate (W tag p₁ p₂ : ℕ) : List Bool :=
  BitString.lowBits 3 tag ++ BitString.lowBits W p₁ ++ BitString.lowBits W p₂

private theorem length_packGate (W tag p₁ p₂ : ℕ) :
    (packGate W tag p₁ p₂).length = 3 + 2 * W := by
  simp only [packGate, List.length_append, BitString.length_lowBits]; omega

private theorem ofBits_packGate_fields {W tag p₁ p₂ : ℕ}
    (htag : tag < 8) (hp₁ : p₁ < 2 ^ W) (hp₂ : p₂ < 2 ^ W) :
    ofBits ((packGate W tag p₁ p₂).take 3) = tag ∧
      ofBits (((packGate W tag p₁ p₂).drop 3).take W) = p₁ ∧
      ofBits (((packGate W tag p₁ p₂).drop (3 + W)).take W) = p₂ := by
  have h1 : (BitString.lowBits 3 tag).length = 3 := BitString.length_lowBits 3 tag
  have h2 : (BitString.lowBits W p₁).length = W := BitString.length_lowBits W p₁
  have h3 : (BitString.lowBits W p₂).length = W := BitString.length_lowBits W p₂
  refine ⟨?_, ?_, ?_⟩
  · rw [packGate, List.append_assoc, List.take_left' h1]; exact ofBits_lowBits htag
  · rw [packGate, List.append_assoc, List.drop_left' h1, List.take_left' h2]
    exact ofBits_lowBits hp₁
  · rw [packGate, List.drop_left' (by simp [h1, h2]), List.take_of_length_le h3.le]
    exact ofBits_lowBits hp₂

private noncomputable def gateSpec (et : ExpTableau enc A) (p : α × List Bool) : List Bool :=
  let a := p.1
  let W := width et a
  let idx := ofBits p.2
  if idx < et.n a then
    let d := delimit (enc a)
    let b := if idx < d.length then d.getD (min d.length idx) false else true
    packGate W (if b then 1 else 0) 0 0
  else if idx < totalWires et a then
    let t := gateTriple et.tm (et.n a) (et.T a) (idx - et.n a)
    packGate W t.1 t.2.1 t.2.2
  else if idx = 2 ^ W - 1 then
    let ow := outWire et.k et.State (et.n a) (et.T a)
    packGate W 3 ow ow
  else
    packGate W 0 0 0

private theorem length_gateSpec (et : ExpTableau enc A) (a : α) (u : List Bool) :
    (gateSpec et (a, u)).length = 3 + 2 * width et a := by
  dsimp only [gateSpec]; split_ifs <;> exact length_packGate _ _ _ _

private theorem computableInPolyTime_n (et : ExpTableau enc A) :
    ComputableInPolyTime et.n enc encNat := by
  have hlen : ComputableInPolyTime (fun a : α => (delimit (enc a)).length) enc encNat :=
    unary_to_binary.comp (by polytime)
  have h2 : ComputableInPolyTime (fun a : α => 2 ^ et.f (enc a).length) enc encNat :=
    binary_two_pow.comp (et.f_polyTime.comp (ComputableInPolyTime.length_bits.comp
      (.of_eq fun _ => rfl)))
  exact (by polytime : ComputableInPolyTime
    (fun a : α => (delimit (enc a)).length + 2 ^ et.f (enc a).length) enc encNat).of_enc_eq
    fun a => by rw [et.n_eq a]

private theorem computableInPolyTime_T (et : ExpTableau enc A) :
    ComputableInPolyTime et.T enc encNat := by
  have hn := computableInPolyTime_n et
  have hpow : ComputableInPolyTime (fun a => (et.n a + 1) ^ et.d) enc encNat :=
    binary_pow' (by polytime) (const et.d)
  exact (binary_add' (binary_add' (binary_mul' (const et.C) hpow) hn) (const 1)).of_enc_eq
    fun a => by rw [et.T_eq a]; rfl

private theorem computableInPolyTime_totalWires (et : ExpTableau enc A) :
    ComputableInPolyTime (totalWires et) enc encNat := by
  have hn := computableInPolyTime_n et
  have hT := computableInPolyTime_T et
  have hbs := (computableInPolyTime_layout (k := et.k) (State := et.State) hT).2.2.2
  unfold totalWires numGates; polytime

private theorem computableInPolyTime_width (et : ExpTableau enc A) :
    ComputableInPolyTime (width et) enc encUnary :=
  binary_size.comp (computableInPolyTime_totalWires et)

private theorem computableInPolyTime_packGate {β : Type} {encIn : β ↪ List Bool}
    {W tag p₁ p₂ : β → ℕ}
    (hW : ComputableInPolyTime W encIn encUnary) (htag : ComputableInPolyTime tag encIn encUnary)
    (hp₁ : ComputableInPolyTime p₁ encIn encNat) (hp₂ : ComputableInPolyTime p₂ encIn encNat) :
    ComputableInPolyTime (fun b => packGate (W b) (tag b) (p₁ b) (p₂ b)) encIn encBits := by
  have htagN : ComputableInPolyTime tag encIn encNat := unary_to_binary.comp htag
  polytime [packGate]

private theorem computableInPolyTime_gateSpec (et : ExpTableau enc A) :
    ComputableInPolyTime (gateSpec et) (encProd enc encBits) encBits := by
  have ha : ComputableInPolyTime Prod.fst (encProd enc encBits) enc := by polytime
  have hn := (computableInPolyTime_n et).comp ha
  have hT := (computableInPolyTime_T et).comp ha
  have htw := (computableInPolyTime_totalWires et).comp ha
  have hW := (computableInPolyTime_width et).comp ha
  have hidx : ComputableInPolyTime (fun p : α × List Bool => ofBits p.2)
      (encProd enc encBits) encNat := Decoder.nat.computableInPolyTime.comp (by polytime)
  have hdelLenU : ComputableInPolyTime (fun p : α × List Bool => (delimit (enc p.1)).length)
      (encProd enc encBits) encUnary := by polytime
  have hget := bitsGetDWithInput (by polytime : ComputableInPolyTime
    (fun p : α × List Bool => delimit (enc p.1)) (encProd enc encBits) encBits)
    (binary_min_unary' hdelLenU hidx) false
  have hb := (binary_lt' hidx (unary_to_binary.comp hdelLenU)).ite hget (const true)
  have hbr1 := computableInPolyTime_packGate hW
    ((of_finite fun b : Bool => if b then (1 : ℕ) else 0).comp hb) (const 0) (const 0)
  have htrArgs : ComputableInPolyTime
      (fun p : α × List Bool => (et.n p.1, et.T p.1, ofBits p.2 - et.n p.1))
      (encProd enc encBits) (encProd encNat (encProd encNat encNat)) := by polytime
  have htr := (computableInPolyTime_gateTriple et.tm).comp htrArgs
  have hbr2 := computableInPolyTime_packGate hW htr.fst' htr.snd'.fst' htr.snd'.snd'
  have how : ComputableInPolyTime
      (fun p : α × List Bool => outWire et.k et.State (et.n p.1) (et.T p.1))
      (encProd enc encBits) encNat := by
    have hloc := (computableInPolyTime_locOffset (k := et.k) (State := et.State)
      (.gf (.out (.one true)) true 7) (c := fun _ => 0) (by polytime)).comp
      (by polytime : ComputableInPolyTime (fun p : α × List Bool =>
        ((et.n p.1, et.T p.1), (0, 0))) (encProd enc encBits) encNat4)
    have hbs := (computableInPolyTime_layout (k := et.k) (State := et.State) hT).2.2.2
    unfold outWire wire; polytime
  have hbr3 := computableInPolyTime_packGate hW (const 3) how how
  have hbr4 := computableInPolyTime_packGate hW (const 0) (const 0) (const 0)
  have hlast : ComputableInPolyTime (fun p : α × List Bool => 2 ^ width et p.1 - 1)
      (encProd enc encBits) encNat := by
    have hpow := binary_two_pow.comp hW; polytime
  exact ((binary_lt' hidx hn).ite hbr1
    ((binary_lt' hidx htw).ite hbr2 ((hidx.decide_eq' hlast).ite hbr3 hbr4))).of_enc_eq fun p => by
    simp [gateSpec]

private theorem gateSpec_input_fields (et : ExpTableau enc A) (a : α) {i : ℕ}
    (hi : i < et.n a) :
    let out := gateSpec et (a, BitString.lowBits (width et a) i)
    let b := (padInput et a)[i]'(hi.trans_eq (length_padInput et a).symm)
    ofBits (out.take 3) = (if b then 1 else 0) ∧
      ofBits ((out.drop 3).take (width et a)) = 0 ∧
      ofBits ((out.drop (3 + width et a)).take (width et a)) = 0 := by
  have hiW : i < 2 ^ width et a :=
    (hi.trans_le (Nat.le_add_right _ _)).trans (totalWires_lt_two_pow_width et a)
  have hb_eq : (if i < (delimit (enc a)).length then
      (delimit (enc a)).getD (min (delimit (enc a)).length i) false else true) =
      (padInput et a)[i]'(hi.trans_eq (length_padInput et a).symm) := by
    by_cases hd : i < (delimit (enc a)).length
    · simp only [padInput, hd, ↓reduceIte, Nat.min_eq_right hd.le, List.getD_eq_getElem _ _ hd,
        List.getElem_append_left hd]
    · simp only [padInput, hd, ↓reduceIte, List.getElem_append_right (Nat.le_of_not_lt hd),
        List.getElem_replicate]
  have hspec : gateSpec et (a, BitString.lowBits (width et a) i) =
      packGate (width et a)
        (if (padInput et a)[i]'(hi.trans_eq (length_padInput et a).symm) then 1 else 0) 0 0 := by
    simp only [gateSpec, ofBits_lowBits hiW, hi, ↓reduceIte, hb_eq]
  rw [hspec]
  exact ofBits_packGate_fields (by split_ifs <;> decide) (Nat.two_pow_pos _) (Nat.two_pow_pos _)

private theorem gateSpec_tableau_fields (et : ExpTableau enc A) (a : α) {i : ℕ}
    (hge : et.n a ≤ i) (hi : i < totalWires et a) :
    let out := gateSpec et (a, BitString.lowBits (width et a) i)
    let gc := gateCode et.tm (et.n a) (et.T a) (i - et.n a)
    ofBits (out.take 3) = gc.1.toNat ∧
      ofBits ((out.drop 3).take (width et a)) = gc.2.getD 0 0 ∧
      ofBits ((out.drop (3 + width et a)).take (width et a)) = gc.2.getD 1 0 := by
  have hiW : i < 2 ^ width et a := hi.trans (totalWires_lt_two_pow_width et a)
  have hwf := gateCode_wf et.tm (n := et.n a) (T := et.T a)
    (show i - et.n a < numGates et.k et.State (et.T a) by simp only [totalWires] at hi; omega)
  have harg_lt (j : ℕ) : (gateCode et.tm (et.n a) (et.T a) (i - et.n a)).2.getD j 0 <
      2 ^ width et a := by
    by_cases hj : j < (gateCode et.tm (et.n a) (et.T a) (i - et.n a)).2.length
    · rw [List.getD_eq_getElem _ _ hj]
      have hmem := hwf.2 _ (List.getElem_mem hj); omega
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]; exact Nat.two_pow_pos _
  have htag_lt : (gateCode et.tm (et.n a) (et.T a) (i - et.n a)).1.toNat < 8 := by
    rcases (gateCode et.tm (et.n a) (et.T a) (i - et.n a)).1 with (_ | _) | _ | _ | _ <;> decide
  have hspec : gateSpec et (a, BitString.lowBits (width et a) i) =
      packGate (width et a)
        (gateCode et.tm (et.n a) (et.T a) (i - et.n a)).1.toNat
        ((gateCode et.tm (et.n a) (et.T a) (i - et.n a)).2.getD 0 0)
        ((gateCode et.tm (et.n a) (et.T a) (i - et.n a)).2.getD 1 0) := by
    simp [gateSpec, ofBits_lowBits hiW, Nat.not_lt.mpr hge, hi, gateTriple]
  rw [hspec]
  exact ofBits_packGate_fields htag_lt (harg_lt 0) (harg_lt 1)

private theorem gateSpec_last_fields (et : ExpTableau enc A) (a : α) :
    let out := gateSpec et (a, BitString.lowBits (width et a) (2 ^ width et a - 1))
    let ow := outWire et.k et.State (et.n a) (et.T a)
    ofBits (out.take 3) = 3 ∧
      ofBits ((out.drop 3).take (width et a)) = ow ∧
      ofBits ((out.drop (3 + width et a)).take (width et a)) = ow := by
  have htw := totalWires_lt_two_pow_width et a
  have hlast : 2 ^ width et a - 1 < 2 ^ width et a := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  have hge_tw : ¬ 2 ^ width et a - 1 < totalWires et a := by omega
  have hge_n : ¬ 2 ^ width et a - 1 < et.n a := by
    have : et.n a ≤ totalWires et a := Nat.le_add_right _ _; omega
  have how_lt : outWire et.k et.State (et.n a) (et.T a) < 2 ^ width et a :=
    (outWire_lt (k := et.k) (State := et.State) (et.n a) (et.T a)).trans htw
  have hspec : gateSpec et (a, BitString.lowBits (width et a) (2 ^ width et a - 1)) =
      packGate (width et a) 3
        (outWire et.k et.State (et.n a) (et.T a))
        (outWire et.k et.State (et.n a) (et.T a)) := by
    simp [gateSpec, ofBits_lowBits hlast, hge_n, hge_tw]
  rw [hspec]
  exact ofBits_packGate_fields (by decide) how_lt how_lt

private theorem gateValid_of_wf {op : Boolean.Op} {args : List ℕ} {i : ℕ}
    (hlen : args.length = Boolean.signature.Arity op) (hlt : ∀ w ∈ args, w < i) :
    (match SuccinctCVPInstance.decodeOp op.toNat with
      | none => false
      | some (.const _) => true
      | some .not => decide (args.getD 0 0 < i)
      | some .and | some .or => decide (args.getD 0 0 < i) && decide (args.getD 1 0 < i)) =
      true := by
  rw [SuccinctCVPInstance.decodeOp_toNat]
  cases op with
  | const _ => rfl
  | not =>
    have h0 : 0 < args.length := by rw [hlen]; decide
    rw [List.getD_eq_getElem _ _ h0, decide_eq_true_eq]
    exact hlt _ (List.getElem_mem h0)
  | and | or =>
    have h0 : 0 < args.length := by rw [hlen]; decide
    have h1 : 1 < args.length := by rw [hlen]; decide
    rw [List.getD_eq_getElem _ _ h0, List.getD_eq_getElem _ _ h1, Bool.and_eq_true,
      decide_eq_true_eq, decide_eq_true_eq]
    exact ⟨hlt _ (List.getElem_mem h0), hlt _ (List.getElem_mem h1)⟩

private theorem gateValid_compiled (et : ExpTableau enc A) (a : α)
    (c : Circuit Boolean.signature (width et a) (3 + 2 * width et a))
    (heval : ∀ u, u.length = width et a → evalCircuitOutputs c.code u = gateSpec et (a, u))
    {i : ℕ} (hi : i < 2 ^ width et a) :
    (SuccinctCVPInstance.mk (width et a) c.code).gateValid i = true := by
  have hgb : (SuccinctCVPInstance.mk (width et a) c.code).gateBits i =
      gateSpec et (a, BitString.lowBits (width et a) i) :=
    heval _ (BitString.length_lowBits (width et a) i)
  unfold SuccinctCVPInstance.gateValid SuccinctCVPInstance.gateOpTag
    SuccinctCVPInstance.gatePred1 SuccinctCVPInstance.gatePred2
  rw [hgb]
  by_cases h1 : i < et.n a
  · obtain ⟨htag, -, -⟩ := gateSpec_input_fields et a h1
    rw [htag]; split_ifs <;> rfl
  · by_cases h2 : i < totalWires et a
    · have hge : et.n a ≤ i := Nat.le_of_not_lt h1
      obtain ⟨htag, hp1, hp2⟩ := gateSpec_tableau_fields et a hge h2
      have hwf := gateCode_wf et.tm (n := et.n a) (T := et.T a)
        (show i - et.n a < numGates et.k et.State (et.T a) by simp only [totalWires] at h2; omega)
      rw [htag, hp1, hp2]
      exact gateValid_of_wf hwf.1 fun w hw => by have := hwf.2 w hw; omega
    · by_cases h3 : i = 2 ^ width et a - 1
      · subst h3
        obtain ⟨htag, hp1, hp2⟩ := gateSpec_last_fields et a
        have how : outWire et.k et.State (et.n a) (et.T a) < 2 ^ width et a - 1 := by
          have := outWire_lt (k := et.k) (State := et.State) (et.n a) (et.T a)
          have := totalWires_lt_two_pow_width et a
          simp only [totalWires] at this; omega
        simp [htag, hp1, hp2, SuccinctCVPInstance.decodeOp, how]
      · have hspec : gateSpec et (a, BitString.lowBits (width et a) i) =
            packGate (width et a) 0 0 0 := by
          simp [gateSpec, ofBits_lowBits hi, h1, h2, h3]
        obtain ⟨htag, -, -⟩ := ofBits_packGate_fields (W := width et a) (tag := 0) (p₁ := 0)
          (p₂ := 0) (by decide) (Nat.two_pow_pos _) (Nat.two_pow_pos _)
        simp [hspec, htag, SuccinctCVPInstance.decodeOp]

private theorem evalGate_compiled_eq_tableauVal (et : ExpTableau enc A) (a : α)
    (c : Circuit Boolean.signature (width et a) (3 + 2 * width et a))
    (heval : ∀ u, u.length = width et a → evalCircuitOutputs c.code u = gateSpec et (a, u))
    {i : ℕ} (hi : i < totalWires et a) :
    (SuccinctCVPInstance.mk (width et a) c.code).evalGate i =
      Tableau.val et.tm (et.T a) (padInput et a) i := by
  let inst : SuccinctCVPInstance := ⟨width et a, c.code⟩
  change inst.evalGate i = _
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have hgb : inst.gateBits i = gateSpec et (a, BitString.lowBits (width et a) i) :=
      heval _ (BitString.length_lowBits (width et a) i)
    rw [SuccinctCVPInstance.evalGate_eq]
    by_cases h1 : i < et.n a
    · obtain ⟨htag, -, -⟩ := gateSpec_input_fields et a h1
      have hop : inst.gateOp i =
          .const ((padInput et a)[i]'(h1.trans_eq (length_padInput et a).symm)) := by
        unfold SuccinctCVPInstance.gateOp SuccinctCVPInstance.gateOpTag
        rw [hgb, htag]; split_ifs with hb <;> simp [hb, SuccinctCVPInstance.decodeOp]
      rw [hop, Op.value, Tableau.val_input et.tm (h1.trans_eq (length_padInput et a).symm)]
    · have hge : et.n a ≤ i := Nat.le_of_not_lt h1
      have hg_lt : i - et.n a < numGates et.k et.State (et.T a) := by
        simp only [totalWires] at hi; omega
      set gc := gateCode et.tm (et.n a) (et.T a) (i - et.n a)
      obtain ⟨htag, hp1, hp2⟩ := gateSpec_tableau_fields et a hge hi
      have hwf : gc.2.length = Boolean.signature.Arity gc.1 ∧
          ∀ w ∈ gc.2, w < et.n a + (i - et.n a) :=
        gateCode_wf et.tm (n := et.n a) (T := et.T a) hg_lt
      have hadd := Tableau.val_add et.tm (T := et.T a) (x := padInput et a) (g := i - et.n a) hg_lt
      rw [length_padInput et a, Nat.add_sub_cancel' hge,
        Op.interpretation_eq_value _ (fun j =>
          gc.2[j]?.elim false (Tableau.val et.tm (et.T a) (padInput et a)))] at hadd
      rw [hadd]
      have hop : inst.gateOp i = gc.1 := by
        unfold SuccinctCVPInstance.gateOp SuccinctCVPInstance.gateOpTag
        rw [hgb, htag, SuccinctCVPInstance.decodeOp_toNat]; rfl
      have hpr1 : inst.gatePred1 i = gc.2.getD 0 0 := by
        unfold SuccinctCVPInstance.gatePred1; rw [hgb]; exact hp1
      have hpr2 : inst.gatePred2 i = gc.2.getD 1 0 := by
        unfold SuccinctCVPInstance.gatePred2; rw [hgb]; exact hp2
      rw [hop, hpr1, hpr2]
      have harg (j : ℕ) (hj : j < gc.2.length) :
          (if gc.2.getD j 0 < i then inst.evalGate (gc.2.getD j 0) else false) =
            gc.2[j]?.elim false (Tableau.val et.tm (et.T a) (padInput et a)) := by
        have hlt : gc.2[j]'hj < i := by have := hwf.2 _ (List.getElem_mem hj); omega
        rw [List.getD_eq_getElem _ _ hj, List.getElem?_eq_getElem hj, ite_eq_left hlt]
        exact ih _ hlt (hlt.trans hi)
      exact Op.value_congr _ (fun ha => harg 0 (by omega)) (fun hb => harg 1 (by omega))

end Reduction

/-! ### 3. `EXP`-hardness, `EXP`-completeness, and separation from `P` -/

private theorem polyTimeHard_EXP_evalLast {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (et : ExpTableau enc A) (a : α)
    (c : Circuit Boolean.signature (width et a) (3 + 2 * width et a))
    (heval : ∀ u, u.length = width et a → evalCircuitOutputs c.code u = gateSpec et (a, u)) :
    (SuccinctCVPInstance.mk (width et a) c.code).evalGate (2 ^ width et a - 1) =
      Tableau.val et.tm (et.T a) (padInput et a) (outWire et.k et.State (et.n a) (et.T a)) := by
  let inst : SuccinctCVPInstance := ⟨width et a, c.code⟩
  change inst.evalGate (2 ^ width et a - 1) = _
  have hgb : inst.gateBits (2 ^ width et a - 1) =
      gateSpec et (a, BitString.lowBits (width et a) (2 ^ width et a - 1)) :=
    heval _ (BitString.length_lowBits (width et a) _)
  obtain ⟨htag, hp1, hp2⟩ := gateSpec_last_fields et a
  have how_tw : outWire et.k et.State (et.n a) (et.T a) < totalWires et a :=
    outWire_lt (k := et.k) (State := et.State) (et.n a) (et.T a)
  have how_last : outWire et.k et.State (et.n a) (et.T a) < 2 ^ width et a - 1 := by
    have := totalWires_lt_two_pow_width et a; omega
  rw [SuccinctCVPInstance.evalGate_eq]
  have hop : inst.gateOp (2 ^ width et a - 1) = .and := by
    unfold SuccinctCVPInstance.gateOp SuccinctCVPInstance.gateOpTag; rw [hgb, htag]; rfl
  have hpr1 : inst.gatePred1 (2 ^ width et a - 1) = outWire et.k et.State (et.n a) (et.T a) := by
    unfold SuccinctCVPInstance.gatePred1; rw [hgb]; exact hp1
  have hpr2 : inst.gatePred2 (2 ^ width et a - 1) = outWire et.k et.State (et.n a) (et.T a) := by
    unfold SuccinctCVPInstance.gatePred2; rw [hgb]; exact hp2
  rw [hop, hpr1, hpr2, Op.value, ite_eq_left how_last, Bool.and_self]
  exact evalGate_compiled_eq_tableauVal et a c heval how_tw

/-- **`SuccinctCVP` is `EXP`-hard** under polynomial-time many-one reductions: every problem in
`EXP` has a succinct exponential tableau (`nonempty_expTableau_of_mem_EXP`), whose uniform gate
description compiles in polynomial time into a well-formed `SuccinctCVPInstance`. -/
theorem polyTimeHard_EXP : PolyTimeHard @EXP encSuccinctCVP SuccinctCVP := by
  intro α enc A hA
  obtain ⟨et⟩ := nonempty_expTableau_of_mem_EXP hA
  have hW := computableInPolyTime_width et
  obtain ⟨cs, _, hcode, _, heval⟩ := CircuitValue.exists_uniformCircuitFamily_exact
    hW (unary_add' (const 3) (unary_mul' (const 2) hW))
    (computableInPolyTime_gateSpec et) (fun a u _ => length_gateSpec et a u)
  refine ⟨fun a => ⟨width et a, (cs a).code⟩, encSuccinctCVP_mk_polyTime hW hcode, fun a => ?_⟩
  have hwf : (SuccinctCVPInstance.mk (width et a) (cs a).code).WellFormed :=
    ⟨(SuccinctCVPInstance.codeValid_eq_true_iff _).2 ⟨cs a, rfl⟩,
      fun i hi => gateValid_compiled et a (cs a) (heval a) hi⟩
  rw [mem_iff_tableauVal_outWire et a]
  simp [SuccinctCVP, hwf, polyTimeHard_EXP_evalLast et a (cs a) (heval a)]

/-- **`SuccinctCVP` is `EXP`-complete** under polynomial-time many-one reductions. -/
theorem polyTimeComplete_EXP : PolyTimeComplete @EXP encSuccinctCVP SuccinctCVP :=
  ⟨mem_EXP, polyTimeHard_EXP⟩

/-- **`SuccinctCVP` is not in `P`**: otherwise every problem in `EXP` would lie in `P`,
contradicting `P ⊊ EXP` (`Cslib.Complexity.P_ssubset_EXP`). -/
theorem notMem_P : SuccinctCVP ∉ P encSuccinctCVP := fun h =>
  let ⟨_, hA, hAP⟩ := Set.exists_of_ssubset P_ssubset_EXP
  hAP ((polyTimeHard_EXP encBits _ hA).mem_P h)

end Cslib.Complexity.SuccinctCVP
