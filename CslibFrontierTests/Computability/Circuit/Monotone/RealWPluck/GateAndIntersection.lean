/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.GateAndIntersection
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for `RealWPluck.GateAndIntersection`

Concrete checks for `lemma1_kary_gate_identity`, `lemma3_fanin2_intersection`, and
`lemma3_fanink_intersection` on small weighted and `r`-unspread families.
-/

namespace CslibFrontierTests.RealWPluckGateAndIntersection

open Cslib.Circuits.Monotone.RealWPluck

/-- `lemma1_kary_gate_identity` on a 2-ary `min` gate combining two weighted families on `Fin 2`. -/
example :
    let F₀ : WeightedFamily (Fin 2) :=
      { dom := {∅, {0}}, empty_mem := by simp, weight := fun T => if T = ∅ then 0 else 1 }
    let F₁ : WeightedFamily (Fin 2) :=
      { dom := {∅, {1}}, empty_mem := by simp, weight := fun T => if T = ∅ then 0 else 1 }
    let φ : (Fin 2 → ℝ) → ℝ := fun v => min (v 0) (v 1)
    (WeightedFamily.combine 2 φ ![F₀, F₁]).eval {0, 1} = 1 ∧
      (WeightedFamily.combine 2 φ ![F₀, F₁]).eval {0} = 0 := by
  intro F₀ F₁ φ
  have hφ : IsMonotoneGate 2 φ := fun _ _ hab => min_le_min (hab 0) (hab 1)
  have hev0 : F₀.eval {0, 1} = 1 ∧ F₀.eval {0} = 1 := by
    constructor
    · unfold WeightedFamily.eval F₀
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun T hT => ?_
        have hmem := (Finset.mem_filter.mp hT).left
        rcases Finset.mem_insert.mp hmem with rfl | hT0
        · norm_num
        · rw [Finset.mem_singleton.mp hT0]; simp
      · have h0 : ({0} : Finset (Fin 2)) ∈
            ({∅, {0}} : Finset (Finset (Fin 2))).filter (· ⊆ {0, 1}) := by
          simp
        simpa using Finset.le_sup' (fun T : Finset (Fin 2) => if T = ∅ then (0 : ℝ) else 1) h0
    · unfold WeightedFamily.eval F₀
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun T hT => ?_
        have hmem := (Finset.mem_filter.mp hT).left
        rcases Finset.mem_insert.mp hmem with rfl | hT0
        · norm_num
        · rw [Finset.mem_singleton.mp hT0]; simp
      · simp
  have hev1 : F₁.eval {0, 1} = 1 ∧ F₁.eval {0} = 0 := by
    constructor
    · unfold WeightedFamily.eval F₁
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun T hT => ?_
        have hmem := (Finset.mem_filter.mp hT).left
        rcases Finset.mem_insert.mp hmem with rfl | hT1
        · norm_num
        · rw [Finset.mem_singleton.mp hT1]; simp
      · have h1 : ({1} : Finset (Fin 2)) ∈
            ({∅, {1}} : Finset (Finset (Fin 2))).filter (· ⊆ {0, 1}) := by
          simp
        simpa using Finset.le_sup' (fun T : Finset (Fin 2) => if T = ∅ then (0 : ℝ) else 1) h1
    · unfold WeightedFamily.eval F₁
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun T hT => ?_
        rcases Finset.mem_filter.mp hT with ⟨hmem, hsub⟩
        rcases Finset.mem_insert.mp hmem with rfl | hT1
        · simp
        · rw [Finset.mem_singleton.mp hT1] at hsub
          exact absurd (hsub (Finset.mem_singleton_self 1)) (by decide)
      · have h0 : (∅ : Finset (Fin 2)) ∈
            ({∅, {1}} : Finset (Finset (Fin 2))).filter (· ⊆ {0}) := by
          simp
        simpa using Finset.le_sup' (fun T : Finset (Fin 2) => if T = ∅ then (0 : ℝ) else 1) h0
  constructor
  · rw [lemma1_kary_gate_identity φ hφ ![F₀, F₁] {0, 1}]
    simp [φ, hev0.left, hev1.left]
  · rw [lemma1_kary_gate_identity φ hφ ![F₀, F₁] {0}]
    simp [φ, hev0.right, hev1.right]

/-- `lemma3_fanin2_intersection` and `lemma3_fanink_intersection` yield concrete non-vacuous layer
and potential bounds on `2`-unspread width-`1` families `{∅, {0}}` and `{∅, {1}}`, including the
ungarded `t = 0` and `t = 3` boundaries. -/
example :
    let D₁ : Finset (Finset (Fin 2)) := {∅, {0}}
    let D₂ : Finset (Finset (Fin 2)) := {∅, {1}}
    ((sizeLayer (pairUnionFamily D₁ D₂) 0).card : ℝ) ≤ 1 ∧
      ((sizeLayer (pairUnionFamily D₁ D₂) 1).card : ℝ) ≤ 6 ∧
      ((sizeLayer (pairUnionFamily D₁ D₂) 0).card : ℝ) < 4 ∧
      (familyPotential ((pairUnionFamily D₁ D₂).filter (fun T => T.card ≤ 1)) : ℝ) ≤ 32 / 3 ∧
      ((sizeLayer (kUnionFamily 2 ![D₁, D₂]) 3).card : ℝ) ≤
        (interBoundA 1 2 3 : ℝ) * (2 : ℝ) ^ 3 ∧
      (familyPotential ((kUnionFamily 2 ![D₁, D₂]).filter (fun T => T.card ≤ 1)) : ℝ) < 16 := by
  intro D₁ D₂
  have isUnspread_singleton_pair : ∀ e : Fin 2,
      IsUnspread (2 : ℝ) 1 ({∅, {e}} : Finset (Finset (Fin 2))) := fun e => by
    refine ⟨fun T hT => ?_, fun K s hKs hs1 => ?_⟩
    · rcases Finset.mem_insert.mp hT with rfl | hTe
      · simp
      · rw [Finset.mem_singleton.mp hTe]; simp
    · have hK0 : K = ∅ := Finset.card_eq_zero.mp (by omega)
      have hs : s = 1 := by omega
      subst hK0; subst hs
      have hfilt : ({∅, {e}} : Finset (Finset (Fin 2))).filter (fun T => T.card = 1 ∧ ∅ ⊆ T) =
          {{e}} := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.empty_subset,
          and_true]
        constructor
        · rintro ⟨rfl | rfl, hc⟩
          · simp at hc
          · rfl
        · rintro rfl
          exact ⟨Or.inr rfl, Finset.card_singleton e⟩
      rw [hfilt, Finset.card_singleton, Finset.card_empty]
      norm_num
  have h1 : IsUnspread (2 : ℝ) 1 D₁ := isUnspread_singleton_pair 0
  have h2 : IsUnspread (2 : ℝ) 1 D₂ := isUnspread_singleton_pair 1
  have h2_res := lemma3_fanin2_intersection (r := 2) (by norm_num) h1 h2
  have hk_res := lemma3_fanink_intersection (k := 2) (ℓ := 1) (r := 2)
    (by decide) (by decide) (by norm_num) ![D₁, D₂] (fun i => by fin_cases i <;> assumption)
  refine ⟨?_, ?_, ?_, ?_, (hk_res.left 3).left, ?_⟩
  · have h := (h2_res.left 0 (Nat.zero_le 1)).left
    norm_num at h
    exact_mod_cast h
  · have h := (h2_res.left 1 le_rfl).left
    norm_num at h
    exact_mod_cast h
  · have h := h2_res.right.right 0
    norm_num at h
    exact_mod_cast h
  · have h := h2_res.right.left
    norm_num at h
    exact h
  · have h := hk_res.right.right
    norm_num at h
    exact_mod_cast h

end CslibFrontierTests.RealWPluckGateAndIntersection
