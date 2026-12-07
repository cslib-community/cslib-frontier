/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.CuttingPlanes.MonotoneRealGeneral

/-!
# Tests for `CuttingPlanes.MonotoneRealGeneral`

Concrete non-vacuous witnesses on `Fin 3 → Bool`:
* `U = {![true, true, true]}` (`U.card = 1`, `capU = 1`) and
  `V = {![false, true, true], ![true, false, true], ![true, true, false]}` (`V.card = 3`,
  `cap1 = 1`, `capV = 0`) at `r = 1`, `p = 2`;
* an explicit `MonRealDAG 3 Bool` with `binCount = 2` computing the 3-way conjunction separates
  `U` (`≥ true`) from `V` (`< true`), witnessing non-vacuity of the separation hypotheses;
* `monRealDAG_separating_binCount_lower_bound` forces `1 ≤ D.binCount` for every separating
  `MonRealDAG 3 Bool`, a non-trivial lower bound not forced by `0 ≤ D.binCount`.
-/

public section

namespace CslibFrontierTests.Logics.Propositional.CuttingPlanes.MonotoneRealGeneral

open Cslib.Logic.PL.CuttingPlanes Finset

/-- The all-`true` input vector on `Fin 3`. -/
def uVec : Fin 3 → Bool := ![true, true, true]

/-- The three Hamming-weight-`2` input vectors on `Fin 3`. -/
def vVecs : Fin 3 → Fin 3 → Bool := fun i j => decide (j ≠ i)

/-- Explicit 3-way conjunction circuit with `2` binary gates separating `uVec` from `vVecs`. -/
def and3DAG : MonRealDAG 3 Bool :=
  let g0 : MonRealGate 3 Bool 0 := .var 0 false true (by decide)
  let g1 : MonRealGate 3 Bool 1 := .var 1 false true (by decide)
  let g2 : MonRealGate 3 Bool 2 := .var 2 false true (by decide)
  let g3 : MonRealGate 3 Bool 3 := .bin ⟨0, by decide⟩ ⟨1, by decide⟩ (· && ·)
    (by intro a₁ a₂ b₁ b₂ ha hb; cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all)
  let g4 : MonRealGate 3 Bool 4 := .bin ⟨3, by decide⟩ ⟨2, by decide⟩ (· && ·)
    (by intro a₁ a₂ b₁ b₂ ha hb; cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all)
  { size := 5
    hPos := by decide
    gates := fun i => match i with
      | ⟨0, _⟩ => g0
      | ⟨1, _⟩ => g1
      | ⟨2, _⟩ => g2
      | ⟨3, _⟩ => g3
      | ⟨4, _⟩ => g4 }

private theorem eval_and3DAG (x : Fin 3 → Bool) :
    and3DAG.eval x = (x 0 && x 1 && x 2) := by
  change and3DAG.evalWire x ⟨4, by decide⟩ = _
  rw [and3DAG.evalWire_bin x ⟨4, by decide⟩ ⟨3, by decide⟩ ⟨2, by decide⟩ (· && ·) _ rfl]
  rw [and3DAG.evalWire_bin x ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (· && ·) _ rfl]
  rw [and3DAG.evalWire_var x ⟨0, by decide⟩ 0 false true (by decide) rfl]
  rw [and3DAG.evalWire_var x ⟨1, by decide⟩ 1 false true (by decide) rfl]
  rw [and3DAG.evalWire_var x ⟨2, by decide⟩ 2 false true (by decide) rfl]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl

/-- `and3DAG` has `binCount = 2` and separates `U` (`≥ true`) from `V` (`< true`). -/
example :
    and3DAG.binCount = 2 ∧
    (∀ _a ∈ (Finset.univ : Finset Unit), true ≤ and3DAG.eval uVec) ∧
    (∀ b ∈ (Finset.univ : Finset (Fin 3)), and3DAG.eval (vVecs b) < true) := by
  refine ⟨by decide, fun _ _ => by rw [eval_and3DAG]; decide, fun b _ => ?_⟩
  rw [eval_and3DAG]
  fin_cases b <;> decide

/-- Every `MonRealDAG 3 Bool` separating `U` (`true`) from `V` (`false`) requires at least one
binary gate (`1 ≤ D.binCount`), proved via `monRealDAG_separating_binCount_lower_bound`. -/
example (D : MonRealDAG 3 Bool)
    (hU : ∀ _ : Unit, true ≤ D.eval uVec)
    (hV : ∀ b : Fin 3, D.eval (vVecs b) < true) :
    1 ≤ D.binCount := by
  have hlb := monRealDAG_separating_binCount_lower_bound (m := 3) (r := 1) (p := 2)
    (capU := 1) (capV := 0) (cap1 := 1)
    (uMap := fun _ : Unit => uVec) (vMap := vVecs)
    (U := Finset.univ) (V := Finset.univ) (τ := true)
    (le_refl 1) (le_refl 2)
    (fun _ _ => (Finset.card_filter_le _ _).trans (by simp))
    (fun T hT => by
      have hsub : (Finset.univ.filter fun b : Fin 3 => ∀ c ∈ T, vVecs b c = false) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro b hb
        have hbf := (Finset.mem_filter.1 hb).2
        have hTsub : T ⊆ {b} := fun c hc => by
          have h := hbf c hc
          simp only [vVecs, decide_eq_false_iff_not, ne_eq, not_not] at h
          exact Finset.mem_singleton.2 h
        have := (Finset.card_le_card hTsub).trans_eq (Finset.card_singleton b)
        omega
      simp [hsub])
    (fun c => by
      have hsub : (Finset.univ.filter fun b : Fin 3 => vVecs b c = false) ⊆ {c} := fun b hb => by
        have h := (Finset.mem_filter.1 hb).2
        simp only [vVecs, decide_eq_false_iff_not, ne_eq, not_not] at h
        exact Finset.mem_singleton.2 h.symm
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton c))
    D (fun a _ => hU a) (fun b _ => hV b)
  simp only [Finset.card_univ, Fintype.card_unit, Fintype.card_fin] at hlb
  by_contra h0
  have hzero : D.binCount = 0 := by omega
  simp [hzero] at hlb

end CslibFrontierTests.Logics.Propositional.CuttingPlanes.MonotoneRealGeneral
