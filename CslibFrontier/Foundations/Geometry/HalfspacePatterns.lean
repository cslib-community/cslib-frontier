/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.Linarith

/-!
# Incidence Patterns of Closed Halfspaces in Euclidean Space

Given `N` closed halfspaces `{x ∈ ℝⁿ | ⟨a_j, x⟩ ≤ b_j}` (`j : Fin N`), the incidence pattern of a
point `x ∈ ℝⁿ` is the subset of indices `j` for which `⟨a_j, x⟩ ≤ b_j`. Using linear dependence of
more than `n` normal vectors in `ℝⁿ` together with the Sauer–Shelah lemma, this module proves that
the family of realizable incidence patterns has VC-dimension at most `n` and cardinality at most
`∑_{k ≤ n} C(N, k) ≤ (N + 1) ^ n`.

## Main definitions

* `Cslib.Geometry.halfspacePattern`: the finset of halfspaces containing `x ∈ ℝⁿ`.
* `Cslib.Geometry.halfspacePatterns`: the finset of all realizable incidence patterns.

## Main results

* `Cslib.Geometry.vcDim_halfspacePatterns_le`: the VC-dimension of `halfspacePatterns a b`
  is at most `n`.
* `Cslib.Geometry.card_halfspace_patterns_le`: `N` closed halfspaces in `ℝⁿ` induce at
  most `(N + 1) ^ n` distinct incidence patterns.
-/

@[expose] public section

namespace Cslib.Geometry

/-- The incidence pattern of `x ∈ ℝⁿ` with respect to `N` closed halfspaces
`⟨a_j, x⟩ ≤ b_j`. -/
noncomputable def halfspacePattern {n N : ℕ}
    (a : Fin N → Fin n → ℝ) (b : Fin N → ℝ) (x : Fin n → ℝ) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun j => a j ⬝ᵥ x ≤ b j

/-- The family of all realizable halfspace incidence patterns in `ℝⁿ`. -/
noncomputable def halfspacePatterns {n N : ℕ}
    (a : Fin N → Fin n → ℝ) (b : Fin N → ℝ) : Finset (Finset (Fin N)) := by
  classical
  exact Finset.univ.filter fun S => ∃ x : Fin n → ℝ, halfspacePattern a b x = S

lemma mem_halfspacePattern_iff {n N : ℕ} {a : Fin N → Fin n → ℝ} {b : Fin N → ℝ}
    {x : Fin n → ℝ} {j : Fin N} :
    j ∈ halfspacePattern a b x ↔ a j ⬝ᵥ x ≤ b j := by
  classical
  simp [halfspacePattern]

lemma mem_halfspacePatterns_iff {n N : ℕ} {a : Fin N → Fin n → ℝ} {b : Fin N → ℝ}
    {S : Finset (Fin N)} :
    S ∈ halfspacePatterns a b ↔ ∃ x : Fin n → ℝ, halfspacePattern a b x = S := by
  classical
  simp [halfspacePatterns]

private lemma sum_choose_Iic_le_pow (n N : ℕ) :
    ∑ k ∈ Finset.Iic n, N.choose k ≤ (N + 1) ^ n := by
  have hIic : Finset.Iic n = Finset.range (n + 1) := by
    ext k; simp
  rw [hIic, add_pow]
  refine Finset.sum_le_sum fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have h1 : N.choose k ≤ N ^ k := by
    have hfac : 1 ≤ k.factorial := Nat.factorial_pos k
    have hmul : k.factorial * N.choose k = N.descFactorial k :=
      (Nat.descFactorial_eq_factorial_mul_choose N k).symm
    have hdesc : N.descFactorial k ≤ N ^ k := Nat.descFactorial_le_pow N k
    calc N.choose k = 1 * N.choose k := (one_mul _).symm
      _ ≤ k.factorial * N.choose k := Nat.mul_le_mul_right _ hfac
      _ = N.descFactorial k := hmul
      _ ≤ N ^ k := hdesc
  have hpos : 1 ≤ n.choose k := Nat.choose_pos hkn
  calc N.choose k ≤ N ^ k := h1
    _ = N ^ k * 1 ^ (n - k) * 1 := by simp
    _ ≤ N ^ k * 1 ^ (n - k) * n.choose k := Nat.mul_le_mul_left _ hpos

/-- The family of halfspace incidence patterns in `ℝⁿ` has VC-dimension at most `n`. -/
theorem vcDim_halfspacePatterns_le {n N : ℕ} (a : Fin N → Fin n → ℝ) (b : Fin N → ℝ) :
    (halfspacePatterns a b).vcDim ≤ n := by
  classical
  rw [Finset.vcDim, Finset.sup_le_iff]
  intro T hT
  rw [Finset.mem_shatterer] at hT
  by_contra hgt
  push Not at hgt
  have hnot_li : ¬LinearIndependent ℝ (fun j : T => a j.val) := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, Module.finrank_fin_fun] at hcard
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot_li
  obtain ⟨c0, hsum0, ⟨j₀, hj₀⟩⟩ := hnot_li
  have hex : ∃ c : T → ℝ, (∑ j : T, c j • a j.val = 0) ∧ ∃ j₁ : T, 0 < c j₁ := by
    rcases lt_or_gt_of_ne hj₀ with hlt | hgt'
    · refine ⟨fun j => -c0 j, ?_, j₀, neg_pos.2 hlt⟩
      simp_rw [neg_smul, Finset.sum_neg_distrib, hsum0, neg_zero]
    · exact ⟨c0, hsum0, j₀, hgt'⟩
  obtain ⟨c, hsum, j₁, hj₁⟩ := hex
  have hdot_zero : ∀ x : Fin n → ℝ, ∑ j : T, c j * (a j.val ⬝ᵥ x) = 0 := by
    intro x
    calc ∑ j : T, c j * (a j.val ⬝ᵥ x)
        = ∑ j : T, (c j • a j.val) ⬝ᵥ x := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [smul_dotProduct, smul_eq_mul]
      _ = (∑ j : T, c j • a j.val) ⬝ᵥ x := by rw [sum_dotProduct]
      _ = 0 ⬝ᵥ x := by rw [hsum]
      _ = 0 := zero_dotProduct x
  by_cases hB : 0 ≤ ∑ j : T, c j * b j.val
  · let R : Finset (Fin N) := T.filter fun j => ∃ hj : j ∈ T, c ⟨j, hj⟩ < 0
    have hRT : R ⊆ T := Finset.filter_subset _ T
    obtain ⟨S, hS_mem, hST⟩ := hT hRT
    obtain ⟨x, rfl⟩ := mem_halfspacePatterns_iff.1 hS_mem
    have hmemR : ∀ j : T, a j.val ⬝ᵥ x ≤ b j.val ↔ c j < 0 := by
      intro j
      have h1 : j.val ∈ T ∩ halfspacePattern a b x ↔ j.val ∈ R := by rw [hST]
      simp only [Finset.mem_inter, mem_halfspacePattern_iff, R, Finset.mem_filter] at h1
      constructor
      · intro hle
        obtain ⟨_, _, hlt⟩ := h1.1 ⟨j.property, hle⟩
        exact hlt
      · intro hlt
        exact (h1.2 ⟨j.property, j.property, hlt⟩).2
    have hle : ∀ j : T, c j * b j.val ≤ c j * (a j.val ⬝ᵥ x) := by
      intro j
      rcases lt_trichotomy (c j) 0 with hneg | hzero | hpos
      · have hax : a j.val ⬝ᵥ x ≤ b j.val := (hmemR j).2 hneg
        exact mul_le_mul_of_nonpos_left hax hneg.le
      · simp [hzero]
      · have hax : ¬(a j.val ⬝ᵥ x ≤ b j.val) := fun h => not_lt.2 hpos.le ((hmemR j).1 h)
        push Not at hax
        exact mul_le_mul_of_nonneg_left hax.le hpos.le
    have hlt_j₁ : c j₁ * b j₁.val < c j₁ * (a j₁.val ⬝ᵥ x) := by
      have hax : ¬(a j₁.val ⬝ᵥ x ≤ b j₁.val) := fun h => not_lt.2 hj₁.le ((hmemR j₁).1 h)
      push Not at hax
      exact mul_lt_mul_of_pos_left hax hj₁
    have hstrict : ∑ j : T, c j * b j.val < ∑ j : T, c j * (a j.val ⬝ᵥ x) :=
      Finset.sum_lt_sum (fun j _ => hle j) ⟨j₁, Finset.mem_univ j₁, hlt_j₁⟩
    rw [hdot_zero x] at hstrict
    linarith
  · push Not at hB
    let R : Finset (Fin N) := T.filter fun j => ∃ hj : j ∈ T, 0 < c ⟨j, hj⟩
    have hRT : R ⊆ T := Finset.filter_subset _ T
    obtain ⟨S, hS_mem, hST⟩ := hT hRT
    obtain ⟨x, rfl⟩ := mem_halfspacePatterns_iff.1 hS_mem
    have hmemR : ∀ j : T, a j.val ⬝ᵥ x ≤ b j.val ↔ 0 < c j := by
      intro j
      have h1 : j.val ∈ T ∩ halfspacePattern a b x ↔ j.val ∈ R := by rw [hST]
      simp only [Finset.mem_inter, mem_halfspacePattern_iff, R, Finset.mem_filter] at h1
      constructor
      · intro hle
        obtain ⟨_, _, hpos⟩ := h1.1 ⟨j.property, hle⟩
        exact hpos
      · intro hpos
        exact (h1.2 ⟨j.property, j.property, hpos⟩).2
    have hle : ∀ j : T, c j * (a j.val ⬝ᵥ x) ≤ c j * b j.val := by
      intro j
      rcases lt_trichotomy (c j) 0 with hneg | hzero | hpos
      · have hax : ¬(a j.val ⬝ᵥ x ≤ b j.val) := fun h => not_lt.2 hneg.le ((hmemR j).1 h)
        push Not at hax
        exact mul_le_mul_of_nonpos_left hax.le hneg.le
      · simp [hzero]
      · have hax : a j.val ⬝ᵥ x ≤ b j.val := (hmemR j).2 hpos
        exact mul_le_mul_of_nonneg_left hax hpos.le
    have hsum_le : ∑ j : T, c j * (a j.val ⬝ᵥ x) ≤ ∑ j : T, c j * b j.val :=
      Finset.sum_le_sum fun j _ => hle j
    rw [hdot_zero x] at hsum_le
    linarith

/-- **Halfspace-pattern bound**: `N` closed halfspaces in `ℝⁿ` induce at most
`∑ k ≤ n, C(N, k) ≤ (N + 1) ^ n` distinct incidence patterns. -/
theorem card_halfspace_patterns_le {n N : ℕ} (a : Fin N → Fin n → ℝ) (b : Fin N → ℝ) :
    (halfspacePatterns a b).card ≤ (N + 1) ^ n := by
  have h1 : (halfspacePatterns a b).card ≤ (halfspacePatterns a b).shatterer.card :=
    Finset.card_le_card_shatterer _
  have h2 : (halfspacePatterns a b).shatterer.card ≤
      ∑ k ∈ Finset.Iic (halfspacePatterns a b).vcDim, N.choose k := by
    simpa [Fintype.card_fin] using
      Finset.card_shatterer_le_sum_vcDim (𝒜 := halfspacePatterns a b)
  have h3 : ∑ k ∈ Finset.Iic (halfspacePatterns a b).vcDim, N.choose k ≤
      ∑ k ∈ Finset.Iic n, N.choose k :=
    Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.2 (vcDim_halfspacePatterns_le a b))
  exact le_trans (le_trans (le_trans h1 h2) h3) (sum_choose_Iic_le_pow n N)

end Cslib.Geometry
