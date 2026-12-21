/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.AlmostEntropicCone
import CslibFrontier.Probability.KinserSubspaceInequality
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Tests for `AlmostEntropicCone` and Kinser's Infinite Family of Subspace-Rank Inequalities

Concrete behavioral checks on:
- The closed convex cone structure and finite-family incompleteness of `AlmostEntropicCone n`:
  scaling concrete entropic vectors keeps them inside `AlmostEntropicCone 4`, and applying
  `exists_polymatroid_not_almostEntropic_of_finset` to two Zhang–Yeung functionals produces a
  polymatroid satisfying both inequalities yet outside `AlmostEntropicCone 4`.
- Kinser's infinite family of subspace-rank inequalities: concrete evaluations of `kinserWitness 5`
  and a `ZMod 2` coordinate-axis subspace arrangement separating `SubspaceRankCone 5` from
  `IngletonCone 5`, both realization branches of `kinserWitness_pullback_mem_subspaceRankCone_of_lt`
  at `n = 5, k = 4`, and the `M₅(h) = ∑ i : Fin 5, h {i}` counterexample separating weak
  single-pullback exclusion from full conical independence.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.AlmostEntropicCone

open Cslib.Probability.PMF
open scoped BigOperators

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
      simp [(entVec_isPolymatroid P).empty_eq]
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

/-! ### Kinser's Infinite Family of Subspace-Rank Inequalities -/

/-- At `n = 4`, Kinser's expression coincides with Ingleton's inequality verbatim. -/
example (h : Finset (Fin 4) → ℝ) :
    kinserExpr (le_refl 4) h = ingletonExpr h {2} {3} {0} {1} :=
  kinserExpr_four_eq_ingleton h

/-- Concrete subspace arrangement over `ZMod 2` (coordinate axes of `Fin 5 → ZMod 2`) and
concrete evaluations of `kinserWitness 5` separating `SubspaceRankCone 5` from `IngletonCone 5`. -/
example :
    (let W : Fin 5 → Submodule (ZMod 2) (Fin 5 → ZMod 2) := fun i =>
      Submodule.span (ZMod 2) {Pi.single i (1 : ZMod 2)}
     0 ≤ kinserExpr (by omega : 4 ≤ 5) (subspaceRankVec W)) ∧
    kinserWitness 5 ∅ = 0 ∧
    kinserWitness 5 {1} = 2 ∧
    kinserWitness 5 {0} = 3 ∧
    kinserWitness 5 {0, 1} = 5 ∧
    kinserWitness 5 {1, 2} = 4 ∧
    kinserWitness 5 ∈ IngletonCone 5 ∧
    kinserWitness 5 ∉ SubspaceRankCone 5 ∧
    kinserExpr (by omega : 4 ≤ 5) (kinserWitness 5) = -1 ∧
    SubspaceRankCone 5 ⊂ IngletonCone 5 ∧
    SubspaceRankCone 6 ⊂ IngletonCone 6 := by
  have h01 : kinserWitness 5 {0, 1} = 5 := by
    have hnotsp : ¬ kinserSpecialPair ({0, 1} : Finset (Fin 5)) := by
      rintro ⟨a, b, hab, heq, hcond⟩
      revert hab heq hcond
      fin_cases a <;> fin_cases b <;> decide
    have hne1 : ({0, 1} : Finset (Fin 5)) ≠ {1} := by decide
    simp [kinserWitness, hne1, hnotsp]
  have h12 : kinserWitness 5 {1, 2} = 4 := by
    have hsp : kinserSpecialPair ({1, 2} : Finset (Fin 5)) :=
      ⟨1, 2, by decide, rfl, Or.inl ⟨rfl, by decide⟩⟩
    have hne1 : ({1, 2} : Finset (Fin 5)) ≠ {1} := by decide
    simp [kinserWitness, hne1, hsp]
  exact ⟨kinser_ineq_of_subspace_rank (by omega : 4 ≤ 5) _, by simp [kinserWitness],
    by simp [kinserWitness], by simp [kinserWitness], h01, h12,
    kinserWitness_mem_ingletonCone (le_refl 5),
    kinserWitness_not_mem_subspaceRankCone (by omega),
    kinserExpr_kinserWitness (by omega),
    subspaceRankCone_ssubset_ingletonCone (le_refl 5),
    subspaceRankCone_ssubset_ingletonCone (by omega)⟩

/-- Both branches of `kinserWitness_pullback_mem_subspaceRankCone_of_lt` at `n = 5, k = 4`:
`fSplit` and `fMulti` both hit `{0}` and `{1}` (requiring the cycle-split realization over `ZMod 2`,
since `{0, 1}` is reached without any single image having rank `5`), while `fDiag` omits `{0}`
(handled by the unsplit diagonal realization). -/
example :
    let fSplit : Fin 4 → Finset (Fin 5) := ![{0}, {1}, {2}, {3}]
    let fMulti : Fin 4 → Finset (Fin 5) := ![{0}, {1}, {1, 2}, {3, 4}]
    let fDiag : Fin 4 → Finset (Fin 5) := ![{1}, {2}, {3}, {4}]
    (fun S : Finset (Fin 4) => kinserWitness 5 (S.biUnion fSplit)) ∈ SubspaceRankCone 4 ∧
    (fun S : Finset (Fin 4) => kinserWitness 5 (S.biUnion fMulti)) ∈ SubspaceRankCone 4 ∧
    (fun S : Finset (Fin 4) => kinserWitness 5 (S.biUnion fDiag)) ∈ SubspaceRankCone 4 ∧
    ({0, 1} : Finset (Fin 4)).biUnion fSplit = ({0, 1} : Finset (Fin 5)) := by
  intro fSplit fMulti fDiag
  refine ⟨kinserWitness_pullback_mem_subspaceRankCone_of_lt (le_refl 5) (by omega) fSplit,
    kinserWitness_pullback_mem_subspaceRankCone_of_lt (le_refl 5) (by omega) fMulti,
    kinserWitness_pullback_mem_subspaceRankCone_of_lt (le_refl 5) (by omega) fDiag, ?_⟩
  decide

/-- Concrete separation between weak single-pullback exclusion and full conical independence:
the trivial sum `M₅(h) = ∑ i : Fin 5, h {i}` of five `k = 1` nonnegativity inequalities ALREADY
cannot equal any single pullback along `f : Fin 4 → Finset (Fin 5)` (since singleton indicators
force surjectivity onto all 5 singletons), YET `M₅` IS a finite nonnegative conical combination of
`k = 1 < 5` valid `SubspaceRankCone 1` inequalities — whereas `kinserExpr (4 ≤ 5)` is ruled out
from ALL finite nonnegative conical combinations of `< 5`-subspace inequalities. -/
example :
    let M5 : (Finset (Fin 5) → ℝ) → ℝ := fun h => ∑ i : Fin 5, h {i}
    (∀ (f : Fin 4 → Finset (Fin 5)) (w : Finset (Fin 4) → ℝ),
      ¬ (∀ h : Finset (Fin 5) → ℝ, h ∅ = 0 →
          ∑ S : Finset (Fin 4), w S * h (S.biUnion f) = M5 h)) ∧
    (∃ (k : Fin 5 → ℕ) (_ : ∀ j : Fin 5, k j < 5)
       (f : ∀ j : Fin 5, Fin (k j) → Finset (Fin 5))
       (w : ∀ j : Fin 5, Finset (Fin (k j)) → ℝ)
       (_ : ∀ j : Fin 5, ∀ g ∈ SubspaceRankCone (k j),
         0 ≤ ∑ S : Finset (Fin (k j)), w j S * g S)
       (c : Fin 5 → ℝ) (_ : ∀ j : Fin 5, 0 ≤ c j),
      ∀ h : Finset (Fin 5) → ℝ,
        ∑ j : Fin 5, c j * ∑ S : Finset (Fin (k j)), w j S * h (S.biUnion (f j)) = M5 h) ∧
    (∀ (ι : Type) (s : Finset ι) (k : ι → ℕ) (_ : ∀ j ∈ s, k j < 5)
       (f : ∀ j : ι, Fin (k j) → Finset (Fin 5))
       (w : ∀ j : ι, Finset (Fin (k j)) → ℝ)
       (_ : ∀ j ∈ s, ∀ g ∈ SubspaceRankCone (k j),
         0 ≤ ∑ S : Finset (Fin (k j)), w j S * g S)
       (c : ι → ℝ) (_ : ∀ j ∈ s, 0 ≤ c j),
      ¬ (∀ h : Finset (Fin 5) → ℝ, IsPolymatroid h →
          ∑ j ∈ s, c j * ∑ S : Finset (Fin (k j)), w j S * h (S.biUnion (f j)) ≤
            kinserExpr (by omega : 4 ≤ 5) h)) := by
  intro M5
  refine ⟨?_, ?_, fun ι s k hk f w hw c hc =>
    kinserExpr_not_conical_comb_of_lt (le_refl 5) s k hk f w hw c hc⟩
  · intro f w heq
    have hsurj : ∀ i : Fin 5, ∃ j : Fin 4, f j = {i} := fun i => by
      let e : Finset (Fin 5) → ℝ := fun S => if S = {i} then 1 else 0
      have he0 : e ∅ = 0 := by simp [e, (Finset.singleton_nonempty i).ne_empty.symm]
      have hM : M5 e = 1 := by
        dsimp only [M5]
        rw [Finset.sum_eq_single i]
        · simp [e]
        · intro j _ hji
          simp [e, Finset.singleton_injective.ne hji]
        · intro h
          exact (h (Finset.mem_univ i)).elim
      have hval := heq e he0
      rw [hM] at hval
      have hexS : ∃ S : Finset (Fin 4), S.biUnion f = {i} := by
        by_contra hno
        push Not at hno
        have h0 : (∑ S : Finset (Fin 4), w S * e (S.biUnion f)) = 0 :=
          Finset.sum_eq_zero fun S _ => by simp [e, hno S]
        linarith
      rcases hexS with ⟨S, hS⟩
      obtain ⟨j, hjS, hji⟩ := Finset.mem_biUnion.mp (hS ▸ Finset.mem_singleton_self i)
      exact ⟨j, Finset.Subset.antisymm (hS ▸ Finset.subset_biUnion_of_mem f hjS)
        (Finset.singleton_subset_iff.mpr hji)⟩
    let g : Fin 5 → Fin 4 := fun i => Classical.choose (hsurj i)
    have hginj : Function.Injective g := fun i₁ i₂ h => by
      have h1 : f (g i₁) = {i₁} := Classical.choose_spec (hsurj i₁)
      have h2 : f (g i₂) = {i₂} := Classical.choose_spec (hsurj i₂)
      rw [h] at h1
      exact Finset.singleton_injective (h1.symm.trans h2)
    have hcard := Fintype.card_le_of_injective g hginj
    simp at hcard
  · refine ⟨fun _ => 1, fun _ => by norm_num, fun j _ => {j},
      fun _ S => if S = {0} then 1 else 0, ?_, fun _ => 1, fun _ => zero_le_one, ?_⟩
    · intro _ g hg
      have hsum : (∑ S : Finset (Fin 1), (if S = {0} then (1 : ℝ) else 0) * g S) = g {0} := by
        rw [Finset.sum_eq_single ({0} : Finset (Fin 1))]
        · simp
        · intro S _ hne
          simp [hne]
        · intro h
          exact (h (Finset.mem_univ _)).elim
      rw [hsum]
      have hpm : IsPolymatroid g := (subspaceRankCone_subset_ingletonCone 1 hg).1
      rw [← hpm.empty_eq]
      exact hpm.mono (Finset.empty_subset _)
    · intro h
      dsimp only [M5]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_mul, Finset.sum_eq_single ({0} : Finset (Fin 1))]
      · simp
      · intro S _ hne
        simp [hne]
      · intro h'
        exact (h' (Finset.mem_univ _)).elim

end CslibFrontierTests.AlmostEntropicCone
