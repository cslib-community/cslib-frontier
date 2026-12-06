/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import CslibFrontier.Probability.AlmostEntropicCone

/-!
# Tests for `CslibFrontier/Probability/AlmostEntropicCone.lean`

Concrete behavioral checks on the closed convex cone structure and finite-family incompleteness
of `AlmostEntropicCone n`:
- Scaling and adding concrete entropic vectors (`0` and `entVec` of a uniform bit tuple) keeps
  them inside `AlmostEntropicCone 4`.
- Applying `exists_polymatroid_not_almostEntropic_of_finset` to a concrete 2-inequality family
  (two Zhang–Yeung functionals) produces a polymatroid satisfying both inequalities yet outside
  `AlmostEntropicCone 4`.
-/

namespace CslibFrontierTests.AlmostEntropicCone

open Cslib.Probability.PMF

/-- Concrete linear functional evaluating `zhangYeungExpr` on `Finset (Fin 4) → ℝ`. -/
private noncomputable def zyLinear (A B C D : Finset (Fin 4)) :
    (Finset (Fin 4) → ℝ) →ₗ[ℝ] ℝ where
  toFun h := zhangYeungExpr h A B C D
  map_add' h₁ h₂ := by
    unfold zhangYeungExpr ingletonExpr vecCondMutualInfo vecMutualInfo
    simp only [Pi.add_apply]
    ring
  map_smul' c h := by
    unfold zhangYeungExpr ingletonExpr vecCondMutualInfo vecMutualInfo
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The two Zhang–Yeung linear functionals on `({0}, {1}, {2}, {3})` and `({0}, {1}, {3}, {2})`
cannot cut out `AlmostEntropicCone 4` inside the Shannon polymatroid cone. -/
example : ∃ h : Finset (Fin 4) → ℝ,
    IsPolymatroid h ∧
    0 ≤ zhangYeungExpr h {0} {1} {2} {3} ∧
    0 ≤ zhangYeungExpr h {0} {1} {3} {2} ∧
    h ∉ AlmostEntropicCone 4 := by
  let w : Fin 2 → (Finset (Fin 4) → ℝ) →ₗ[ℝ] ℝ :=
    ![zyLinear {0} {1} {2} {3}, zyLinear {0} {1} {3} {2}]
  have hw : ∀ i, ∀ h ∈ AlmostEntropicCone 4, 0 ≤ w i h := by
    intro i h hh
    fin_cases i
    · exact zhangYeung_ineq_almostEntropic hh {0} {1} {2} {3}
    · exact zhangYeung_ineq_almostEntropic hh {0} {1} {3} {2}
  obtain ⟨h, hpm, hwh, hnot⟩ := exists_polymatroid_not_almostEntropic_of_finset (le_refl 4) w hw
  exact ⟨h, hpm, hwh 0, hwh 1, hnot⟩

/-- Concrete nonnegative scaling of an entropic uniform-bit vector stays in
`AlmostEntropicCone 4` (with half-bit singleton entropy `1 / 2`). -/
example : (fun S : Finset (Fin 4) => if S = ∅ then (0 : ℝ) else 1 / 2) ∈
    AlmostEntropicCone 4 := by
  let P : PMF (Fin 4 → Bool) := (uniformOfFintype Bool).map (fun b _ => b)
  have hP : entVec P ∈ AlmostEntropicCone 4 := subset_closure ⟨fun _ => Bool, inferInstance, P, rfl⟩
  have hhalf := almostEntropicCone_smul_mem (by norm_num : (0 : ℝ) ≤ 1 / 2) hP
  have heq : ((1 / 2 : ℝ) • entVec P) = fun S : Finset (Fin 4) => if S = ∅ then 0 else 1 / 2 := by
    funext S
    by_cases hS : S = ∅
    · subst hS
      have h0 : entVec P ∅ = 0 := by
        unfold entVec
        exact entropy_eq_zero_of_subsingleton_support _ fun x _ y _ =>
          funext fun ⟨_, hi⟩ => (Finset.notMem_empty _ hi).elim
      simp [h0]
    · simp only [Pi.smul_apply, smul_eq_mul, hS, ↓reduceIte]
      obtain ⟨i₀, hi₀⟩ := Finset.ne_empty_iff_nonempty.mp hS
      have h1 : entVec P S = 1 := by
        unfold entVec P
        rw [PMF.map_comp, entropy_map_of_injective _ (fun b₁ b₂ h => congrFun h ⟨i₀, hi₀⟩),
          entropy_uniform]
        have h2 : (Fintype.card Bool : ℝ) = 2 := by norm_num
        rw [h2, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      rw [h1, mul_one]
  rwa [heq] at hhalf

end CslibFrontierTests.AlmostEntropicCone
