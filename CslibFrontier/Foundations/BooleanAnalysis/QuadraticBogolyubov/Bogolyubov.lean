/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov.CubeFibreCounts
public import CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov.FactorCounting
public import CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov.QuadraticVariety
public import CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov.Regularity
public import CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov.RelativeCounting
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Card

import CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov.VarietyCounts
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Quadratic Bogolyubov Theorem over `𝔽₂ⁿ` (TR26-360 Theorem 1.1, §4, and Appendix F)

This module proves both versions of the **Quadratic Bogolyubov Theorem** over `𝔽₂ⁿ` from
Castro-Silva, Golovnev, Gur, and Wolf (*A Quadratic Bogolyubov Theorem and Quantum Worst-Case
to Average-Case Reductions*, ECCC TR26-360 / arXiv:2612.09000):

## Part 1 — Unconditional Quadratic Bogolyubov Theorem (Theorem 1.1 / Appendix F)

For EVERY `n : ℕ` and every dense subset `A ⊆ 𝔽₂ⁿ` of density `|A| / 2^n ≥ α > 0`, consuming the
unconditional Local Koopman–von Neumann Theorem (`local_koopman_von_neumann_f2`), the `U³`
telescoping lemma (`norm_cubeDualDiagOn_sub_le_seven_u3`), atom equidistribution
(`card_factorAtom_sub_le`), and configuration-space kernel counting
(`norm_cubeDualDiagOn_factor_sub_kernel_le`, `expect_atomKernel_eq_pow_seven`):

* `robust_quadratic_bogolyubov`: produces a nonempty quadratic variety `W ⊆ 𝔽₂ⁿ` of bounded
  complexity `≤ quadBogolyubovComplexity α` and size `|W| ≥ 2 ^ (n - D - 1)` such that for every
  `w ∈ W`, both the affine cube count `T_w(1_A) ≥ α⁷ / 256` and the global punctured-cube density
  `Λ(1_{w + A}) ≥ (α⁷ / 256) · 2 ^ (-3 L)`.
* `quadratic_bogolyubov`: extracts `W ⊆ A + A + A` together with simultaneous 7-point local
  self-correction `q w = ∑_{ω ≠ 0} q (w + ω·x)` for EVERY quadratic polynomial `q : 𝔽₂ⁿ → 𝔽₂`.

## Part 2 — Polynomial-Codimension Pipeline Conditional on Relative `U³` Inverse (§4.1–4.2)

* `RelativeU3InverseHypothesis`: explicit hypothesis formalizing Theorem 4.3 (`thm:relative_U3`)
  without introducing any axiom.
* `quadratic_uniformity_of_relative_u3_inverse` (Theorem 4.7 / `thm:regularisation`): polynomial-
  codimension high-rank quadratic uniformity via density increment (Lemmas 4.5–4.6).
* `robust_quadratic_bogolyubov_of_relative_u3_inverse` (Theorem 4.2 / `thm:robust_QBogo`) and
  `quadratic_bogolyubov_of_relative_u3_inverse` (Theorem 4.1): polynomial-codimension robust
  Quadratic Bogolyubov consuming the unconditional `relative_counting_lemma` (Proposition 4.3)
  and `puncturedCubeExpect_indicator_sub_le` (Lemma 4.4).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.BooleanAnalysis.QuadraticBogolyubov

open Finset Module
open Cslib.BooleanAnalysis.DicksonBent
open Cslib.Fourier
open scoped BigOperators ComplexConjugate

/-! ### Part 1: Unconditional Quadratic Bogolyubov Theorem (Theorem 1.1 / Appendix F) -/

/-- Maximum number of quadratic equations `d(α)` in the unconditional Quadratic Bogolyubov
Theorem over `𝔽₂ⁿ`. -/
@[expose] noncomputable def quadBogolyubovMaxQuads (α : ℝ) : ℕ :=
  PureQuadraticFactor.kvNMaxSteps (α / 4) (α ^ 7 / 2048)

/-- Required factor rank `r(α)` ensuring `2 ^ (6 q - r / 2) ≤ α⁷ / 2048` for all `q ≤ d(α)`. -/
@[expose] noncomputable def quadBogolyubovRank (α : ℝ) : ℕ :=
  12 * quadBogolyubovMaxQuads α + 2 * Nat.clog 2 (Nat.ceil (2048 / α ^ 7) + 1) + 4

/-- Maximum linear codimension `L(α) = d(α) · r(α)` in the unconditional theorem. -/
@[expose] noncomputable def quadBogolyubovMaxCodim (α : ℝ) : ℕ :=
  quadBogolyubovMaxQuads α * quadBogolyubovRank α

/-- Total complexity bound `D(α) = L(α) + d(α)` depending only on `α`. -/
@[expose] noncomputable def quadBogolyubovComplexity (α : ℝ) : ℕ :=
  quadBogolyubovMaxCodim α + quadBogolyubovMaxQuads α

/-- Rank-parameter error bounds for Appendix F: for `q ≤ quadBogolyubovMaxQuads α` and
`0 < α ≤ 1`, both `2 ^ (6 q - r / 2)` and `2 ^ (q - r / 2)` are at most `α⁷ / 2048`, and
`2 ^ (-r / 2) ≤ (1 / 4) * 2 ^ (-q)`. -/
theorem quadBogolyubovRank_error_bounds {α : ℝ} (hα0 : 0 < α) {q : ℕ}
    (hq : q ≤ quadBogolyubovMaxQuads α) :
    let r := quadBogolyubovRank α
    (2 : ℝ) ^ (6 * (q : ℝ) - (r : ℝ) / 2) ≤ α ^ 7 / 2048 ∧
    (2 : ℝ) ^ ((q : ℝ) - (r : ℝ) / 2) ≤ α ^ 7 / 2048 ∧
    (2 : ℝ) ^ (-(r : ℝ) / 2) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(q : ℝ)) := by
  intro r
  set m : ℕ := Nat.clog 2 (Nat.ceil (2048 / α ^ 7) + 1)
  have h2m_ge : 2048 / α ^ 7 ≤ (2 : ℝ) ^ m := by
    have h1 : Nat.ceil (2048 / α ^ 7) + 1 ≤ 2 ^ m :=
      Nat.le_pow_clog (by decide : 1 < 2) _
    have h2 : (Nat.ceil (2048 / α ^ 7) : ℝ) ≤ (2 : ℝ) ^ m := by
      have : Nat.ceil (2048 / α ^ 7) ≤ 2 ^ m := le_trans (Nat.le_succ _) h1
      exact_mod_cast this
    exact (Nat.le_ceil _).trans h2
  have hinv_m : (2 : ℝ) ^ (-(m : ℝ)) ≤ α ^ 7 / 2048 := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_le_iff_one_le_mul₀ (by positivity)]
    have hpos : (0 : ℝ) < α ^ 7 := by positivity
    calc (1 : ℝ) = (2048 / α ^ 7) * (α ^ 7 / 2048) := by field_simp
      _ ≤ (2 : ℝ) ^ m * (α ^ 7 / 2048) :=
          mul_le_mul_of_nonneg_right h2m_ge (by positivity)
      _ = (α ^ 7 / 2048) * (2 : ℝ) ^ m := mul_comm _ _
  have hr_ge : 12 * q + 2 * m + 4 ≤ r := by
    dsimp only [r, quadBogolyubovRank, m]; omega
  refine ⟨?_, ?_, ?_⟩
  · refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_).trans hinv_m
    cast_linarith [hr_ge]
  · refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_).trans hinv_m
    cast_linarith [hr_ge]
  · have hrew : (1 / 4 : ℝ) * (2 : ℝ) ^ (-(q : ℝ)) = (2 : ℝ) ^ (-(q : ℝ) - 2) := by
      have h14 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-(2 : ℝ)) := by norm_num
      rw [h14, ← Real.rpow_add (by norm_num)]; congr 1; ring
    rw [hrew]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    cast_linarith [hr_ge]

/-- Comparison between the ambient affine density `B.affineDensity A` and the uniform atom-mean
`𝔼 b, B.atomDensity A b` via Lemma F.4 (`card_factorAtom_sub_le`). -/
theorem abs_affineDensity_sub_expect_atomDensity_le {n r : ℕ} (B : PureQuadraticFactor n)
    (A : Finset (Fin n → ZMod 2)) (hr : B.RankAtLeast r) :
    |B.affineDensity A - 𝔼 b : Fin B.quadCount → ZMod 2, B.atomDensity A b| ≤
      (2 : ℝ) ^ ((B.quadCount : ℝ) - (r : ℝ) / 2) := by
  classical
  have hpart : (A ∩ B.ambient).card =
      ∑ b : Fin B.quadCount → ZMod 2, (A ∩ B.atom b).card := by
    have hdisj : ((univ : Finset (Fin B.quadCount → ZMod 2)) : Set _).PairwiseDisjoint
        (fun b => A ∩ B.atom b) := fun b₁ _ b₂ _ hne => by
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have h1 := ((B.mem_atom b₁ x).mp (mem_inter.mp hx1).right).right
      have h2 := ((B.mem_atom b₂ x).mp (mem_inter.mp hx2).right).right
      exact hne (funext fun j => (h1 j).symm.trans (h2 j))
    have hcov : (univ : Finset (Fin B.quadCount → ZMod 2)).biUnion (fun b => A ∩ B.atom b) =
        A ∩ B.ambient := by
      ext x; simp only [mem_biUnion, mem_univ, true_and, mem_inter, B.mem_atom,
        PureQuadraticFactor.ambient, mem_filter]
      exact ⟨fun ⟨_, hxA, hdir, _⟩ => ⟨hxA, hdir⟩,
        fun ⟨hxA, hdir⟩ => ⟨fun j => B.quads j x, hxA, hdir, fun _ => rfl⟩⟩
    rw [← hcov, Finset.card_biUnion hdisj]
  have haff : B.affineDensity A =
      ∑ b : Fin B.quadCount → ZMod 2,
        B.atomDensity A b * (((B.atom b).card : ℝ) / (2 ^ Module.finrank (ZMod 2) B.dir : ℝ)) := by
    unfold PureQuadraticFactor.affineDensity relDensity
    rw [hpart, B.card_ambient, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold PureQuadraticFactor.atomDensity relDensity
    by_cases h0 : (B.atom b).card = 0
    · have hA0 : (A ∩ B.atom b).card = 0 :=
        Nat.eq_zero_of_le_zero ((Finset.card_le_card Finset.inter_subset_right).trans h0.le)
      simp [h0, hA0]
    · have hne : ((B.atom b).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
      push_cast; field_simp
  have hexp : (𝔼 b : Fin B.quadCount → ZMod 2, B.atomDensity A b) =
      ∑ b : Fin B.quadCount → ZMod 2,
        B.atomDensity A b * (2 : ℝ) ^ (-(B.quadCount : ℝ)) := by
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [div_eq_mul_inv]; congr 1
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    push_cast; rfl
  rw [haff, hexp, ← Finset.sum_sub_distrib]
  have hsub : ∀ b : Fin B.quadCount → ZMod 2,
      B.atomDensity A b * (((B.atom b).card : ℝ) / (2 ^ Module.finrank (ZMod 2) B.dir : ℝ)) -
        B.atomDensity A b * (2 : ℝ) ^ (-(B.quadCount : ℝ)) =
      B.atomDensity A b *
        (((B.atom b).card : ℝ) / (2 ^ Module.finrank (ZMod 2) B.dir : ℝ) -
          (2 : ℝ) ^ (-(B.quadCount : ℝ))) := fun _ => by ring
  simp_rw [hsub]
  calc |∑ b : Fin B.quadCount → ZMod 2,
          B.atomDensity A b *
            (((B.atom b).card : ℝ) / (2 ^ Module.finrank (ZMod 2) B.dir : ℝ) -
              (2 : ℝ) ^ (-(B.quadCount : ℝ)))|
      ≤ ∑ b : Fin B.quadCount → ZMod 2,
          |B.atomDensity A b *
            (((B.atom b).card : ℝ) / (2 ^ Module.finrank (ZMod 2) B.dir : ℝ) -
              (2 : ℝ) ^ (-(B.quadCount : ℝ)))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : Fin B.quadCount → ZMod 2, (2 : ℝ) ^ (-(r : ℝ) / 2) := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [abs_mul, abs_of_nonneg (B.atomDensity_bounds A b).left]
        have h1 := (B.atomDensity_bounds A b).right
        have h2 := card_factorAtom_sub_le B.origin B.dir B.quads B.quads_deg hr b
        calc B.atomDensity A b *
              |((B.atom b).card : ℝ) / (2 ^ Module.finrank (ZMod 2) B.dir : ℝ) -
                (2 : ℝ) ^ (-(B.quadCount : ℝ))|
            ≤ 1 * (2 : ℝ) ^ (-(r : ℝ) / 2) :=
              mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          _ = (2 : ℝ) ^ (-(r : ℝ) / 2) := one_mul _
    _ = (2 : ℝ) ^ ((B.quadCount : ℝ) - (r : ℝ) / 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
          ← Real.rpow_add (by norm_num)]
        congr 1; ring

/-- Pointwise `0`/`1` reduction for the 7-corner indicator product of a punctured 3-cube
rooted at `w`. -/
theorem indicatorC_seven_prod_eq_ite {n : ℕ} (A : Finset (Fin n → ZMod 2))
    (w : Fin n → ZMod 2) (x : Fin 3 → (Fin n → ZMod 2)) :
    indicatorC A (w + x 0) * indicatorC A (w + x 1) * indicatorC A (w + x 2) *
    indicatorC A (w + (x 0 + x 1)) * indicatorC A (w + (x 0 + x 2)) *
    indicatorC A (w + (x 1 + x 2)) * indicatorC A (w + (x 0 + x 1 + x 2)) =
    Complex.ofReal (if w + x 0 ∈ A ∧ w + x 1 ∈ A ∧ w + x 2 ∈ A ∧
        w + x 0 + x 1 ∈ A ∧ w + x 0 + x 2 ∈ A ∧ w + x 1 + x 2 ∈ A ∧
        w + x 0 + x 1 + x 2 ∈ A then (1 : ℝ) else 0) := by
  classical
  have e12 : w + (x 0 + x 1) = w + x 0 + x 1 := by abel
  have e13 : w + (x 0 + x 2) = w + x 0 + x 2 := by abel
  have e23 : w + (x 1 + x 2) = w + x 1 + x 2 := by abel
  have e123 : w + (x 0 + x 1 + x 2) = w + x 0 + x 1 + x 2 := by abel
  rw [e12, e13, e23, e123]
  dsimp only [indicatorC]
  by_cases h0 : w + x 0 ∈ A; swap; · simp [h0]
  by_cases h1 : w + x 1 ∈ A; swap; · simp [h1]
  by_cases h2 : w + x 2 ∈ A; swap; · simp [h2]
  by_cases h12 : w + x 0 + x 1 ∈ A; swap; · simp [h12]
  by_cases h13 : w + x 0 + x 2 ∈ A; swap; · simp [h13]
  by_cases h23 : w + x 1 + x 2 ∈ A; swap; · simp [h23]
  by_cases h123 : w + x 0 + x 1 + x 2 ∈ A <;> simp [h0, h1, h2, h12, h13, h23, h123]

/-- Global punctured-cube density `Λ(1_{w + A})` dominates `2 ^ (-3 · linCodim) * T_w(1_A)` on any
subspace `V ≤ 𝔽₂ⁿ`. -/
theorem cubeDualDiagOn_indicatorC_le_puncturedCubeExpectDiag {n : ℕ}
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) [Fintype V]
    (A : Finset (Fin n → ZMod 2)) (w : Fin n → ZMod 2) :
    (2 : ℝ) ^ (-(3 * ((n - Module.finrank (ZMod 2) V : ℕ) : ℝ))) *
        (cubeDualDiagOn V (indicatorC A) w).re ≤
      (puncturedCubeExpectDiag (fun x => indicatorC A (w + x))).re := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let g : (Fin 3 → (Fin n → ZMod 2)) → ℝ := fun x =>
    if w + x 0 ∈ A ∧ w + x 1 ∈ A ∧ w + x 2 ∈ A ∧
       w + x 0 + x 1 ∈ A ∧ w + x 0 + x 2 ∈ A ∧ w + x 1 + x 2 ∈ A ∧
       w + x 0 + x 1 + x 2 ∈ A then 1 else 0
  have hLHS_re : (cubeDualDiagOn V (indicatorC A) w).re =
      (∑ x : Fin 3 → V, g (fun i => (x i).val)) / (Fintype.card (Fin 3 → V) : ℝ) := by
    unfold cubeDualDiagOn cubeDualOn
    rw [Fintype.expect_eq_sum_div_card]
    have hrew : (∑ x : Fin 3 → V,
        indicatorC A (w + (x 0).val) * indicatorC A (w + (x 1).val) *
        indicatorC A (w + (x 2).val) * indicatorC A (w + (x 0).val + (x 1).val) *
        indicatorC A (w + (x 0).val + (x 2).val) * indicatorC A (w + (x 1).val + (x 2).val) *
        indicatorC A (w + (x 0).val + (x 1).val + (x 2).val)) =
        ((∑ x : Fin 3 → V, g (fun i => (x i).val) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simpa [g, add_assoc] using indicatorC_seven_prod_eq_ite A w (fun i => (x i).val)
    rw [hrew, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  have hRHS_re : (puncturedCubeExpectDiag (fun x => indicatorC A (w + x))).re =
      (∑ x : Fin 3 → (Fin n → ZMod 2), g x) / (Fintype.card (Fin 3 → (Fin n → ZMod 2)) : ℝ) := by
    unfold puncturedCubeExpectDiag puncturedCubeExpect
    rw [Fintype.expect_eq_sum_div_card]
    have hrew : (∑ x : Fin 3 → (Fin n → ZMod 2),
        indicatorC A (w + x 0) * indicatorC A (w + x 1) * indicatorC A (w + x 2) *
        indicatorC A (w + (x 0 + x 1)) * indicatorC A (w + (x 0 + x 2)) *
        indicatorC A (w + (x 1 + x 2)) * indicatorC A (w + (x 0 + x 1 + x 2))) =
        ((∑ x : Fin 3 → (Fin n → ZMod 2), g x : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun x _ => indicatorC_seven_prod_eq_ite A w x
    rw [hrew, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hLHS_re, hRHS_re]
  have hsum_le : (∑ x : Fin 3 → V, g (fun i => (x i).val)) ≤
      ∑ x : Fin 3 → (Fin n → ZMod 2), g x := by
    let ι : (Fin 3 → V) ↪ (Fin 3 → (Fin n → ZMod 2)) :=
      ⟨fun x i => (x i).val, fun x₁ x₂ h => funext fun i => Subtype.ext (congrFun h i)⟩
    have hmap : (∑ x : Fin 3 → V, g (fun i => (x i).val)) = ∑ x ∈ univ.map ι, g x :=
      (Finset.sum_map univ ι g).symm
    rw [hmap]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => by
      dsimp only [g]; split_ifs <;> norm_num
  have hcard_ratio : (2 : ℝ) ^ (-(3 * ((n - Module.finrank (ZMod 2) V : ℕ) : ℝ))) /
      (Fintype.card (Fin 3 → V) : ℝ) =
      ((Fintype.card (Fin 3 → (Fin n → ZMod 2)) : ℝ))⁻¹ := by
    have hle : Module.finrank (ZMod 2) V ≤ n := by
      simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using Submodule.finrank_le V
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      card_submodule_zmod2, ZMod.card, Real.rpow_neg (by norm_num),
      show (3 * ((n - Module.finrank (ZMod 2) V : ℕ) : ℝ)) =
        ((3 * (n - Module.finrank (ZMod 2) V) : ℕ) : ℝ) by push_cast; rfl,
      Real.rpow_natCast]
    push_cast
    rw [div_eq_mul_inv, ← mul_inv, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1; congr 1; omega
  calc (2 : ℝ) ^ (-(3 * ((n - Module.finrank (ZMod 2) V : ℕ) : ℝ))) *
        ((∑ x : Fin 3 → V, g (fun i => (x i).val)) / (Fintype.card (Fin 3 → V) : ℝ))
      = ((2 : ℝ) ^ (-(3 * ((n - Module.finrank (ZMod 2) V : ℕ) : ℝ))) /
          (Fintype.card (Fin 3 → V) : ℝ)) * (∑ x : Fin 3 → V, g (fun i => (x i).val)) := by ring
    _ = ((Fintype.card (Fin 3 → (Fin n → ZMod 2)) : ℝ))⁻¹ *
          (∑ x : Fin 3 → V, g (fun i => (x i).val)) := by rw [hcard_ratio]
    _ ≤ ((Fintype.card (Fin 3 → (Fin n → ZMod 2)) : ℝ))⁻¹ *
          (∑ x : Fin 3 → (Fin n → ZMod 2), g x) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (∑ x : Fin 3 → (Fin n → ZMod 2), g x) /
          (Fintype.card (Fin 3 → (Fin n → ZMod 2)) : ℝ) := by rw [div_eq_inv_mul]

/-- Lower bound `|B.atomVariety b| ≥ 2 ^ (n - D - 1)` for every atom of a high-rank factor
`B` with `B.linCodim + B.quadCount ≤ D` and `2 ^ (-r / 2) ≤ (1 / 4) * 2 ^ (-B.quadCount)`. -/
theorem card_atomVariety_ge_two_pow {n r D : ℕ} (B : PureQuadraticFactor n)
    (hBr : B.RankAtLeast r) (hcomp : B.linCodim + B.quadCount ≤ D)
    (h14 : (2 : ℝ) ^ (-(r : ℝ) / 2) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(B.quadCount : ℝ)))
    (b : Fin B.quadCount → ZMod 2) :
    (2 : ℝ) ^ ((n : ℝ) - (D : ℝ) - 1) ≤ ((B.atomVariety b).carrier.card : ℝ) := by
  have hatom := (abs_le.mp (card_factorAtom_sub_le B.origin B.dir B.quads B.quads_deg hBr b)).left
  have h34 : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(B.quadCount : ℝ)) ≤
      ((B.atomVariety b).carrier.card : ℝ) / (2 ^ Module.finrank (ZMod 2) B.dir : ℝ) := by
    have h2q : 0 < (2 : ℝ) ^ (-(B.quadCount : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    change -(2 : ℝ) ^ (-(r : ℝ) / 2) ≤
      ((B.atomVariety b).carrier.card : ℝ) / (2 ^ Module.finrank (ZMod 2) B.dir : ℝ) -
        (2 : ℝ) ^ (-(B.quadCount : ℝ)) at hatom
    linarith
  have hVpos : (0 : ℝ) < (2 ^ Module.finrank (ZMod 2) B.dir : ℝ) := by positivity
  have hmul := (le_div_iff₀ hVpos).mp h34
  have hcod := B.linCodim_add_finrank
  have hexp_le : (n : ℝ) - (D : ℝ) - 1 ≤
      (Module.finrank (ZMod 2) B.dir : ℝ) - (B.quadCount : ℝ) - 1 := by
    cast_linarith [hcomp, hcod]
  calc (2 : ℝ) ^ ((n : ℝ) - (D : ℝ) - 1)
      ≤ (2 : ℝ) ^ ((Module.finrank (ZMod 2) B.dir : ℝ) - (B.quadCount : ℝ) - 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(B.quadCount : ℝ)) * (2 ^ Module.finrank (ZMod 2) B.dir : ℝ) := by
        have h12 : (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) := by norm_num
        rw [h12, ← Real.rpow_add (by norm_num), ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
        congr 1; ring
    _ ≤ ((B.atomVariety b).carrier.card : ℝ) := hmul

/-- Local cube-dual lower bound on a single atom `W = B.atomVariety b` from `U³`-uniformity of
`1_A - 𝔼[1_A | B]`, high rank of `B`, and an atom-kernel lower bound `atomKernel ≥ α⁷ / 128`. -/
theorem cubeDualDiagOn_indicatorC_ge_of_factor {n r : ℕ} (B : PureQuadraticFactor n)
    [Fintype B.dir] (A : Finset (Fin n → ZMod 2)) {α : ℝ} (hBr : B.RankAtLeast r)
    {b : Fin B.quadCount → ZMod 2} (hbK : (α / 2) ^ 7 ≤ atomKernel (B.atomDensity A) b)
    (hBu3 : gowersNorm 3 (fun v : B.dir =>
      indicatorC A (B.origin + v.val) - (B.condExpect A (B.origin + v.val) : ℂ)) ≤ α ^ 7 / 2048)
    (herr6 : (2 : ℝ) ^ (6 * (B.quadCount : ℝ) - (r : ℝ) / 2) ≤ α ^ 7 / 2048)
    {w : Fin n → ZMod 2} (hw : w ∈ (B.atomVariety b).carrier) :
    α ^ 7 / 256 ≤ (cubeDualDiagOn B.dir (indicatorC A) w).re := by
  have hw_dir : w + B.origin ∈ B.dir := ((QuadraticVariety.mem_carrier _ w).mp hw).left
  have hw_Φ : (fun j => B.quads j w) = b :=
    funext ((QuadraticVariety.mem_carrier _ w).mp hw).right
  have h1 := norm_cubeDualDiagOn_sub_le_seven_u3 B.dir hw_dir
    (f := indicatorC A) (g := fun z => (B.condExpect A z : ℂ))
    (fun v => by unfold indicatorC; split_ifs <;> simp)
    (fun v => by
      unfold PureQuadraticFactor.condExpect
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (B.atomDensity_bounds A _).left]
      exact (B.atomDensity_bounds A _).right)
  have h2 := norm_cubeDualDiagOn_factor_sub_kernel_le B.dir B.quads B.quads_deg hBr
    (B.atomDensity A) (B.atomDensity_bounds A) w
  have htri : ‖cubeDualDiagOn B.dir (indicatorC A) w - (atomKernel (B.atomDensity A) b : ℂ)‖ ≤
      8 * (α ^ 7 / 2048) := by
    have hsplit : cubeDualDiagOn B.dir (indicatorC A) w - (atomKernel (B.atomDensity A) b : ℂ) =
        (cubeDualDiagOn B.dir (indicatorC A) w -
          cubeDualDiagOn B.dir (fun z => (B.condExpect A z : ℂ)) w) +
        (cubeDualDiagOn B.dir (fun z => (B.condExpect A z : ℂ)) w -
          (atomKernel (B.atomDensity A) b : ℂ)) := by ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have h1' : ‖cubeDualDiagOn B.dir (indicatorC A) w -
        cubeDualDiagOn B.dir (fun z => (B.condExpect A z : ℂ)) w‖ ≤ 7 * (α ^ 7 / 2048) :=
      h1.trans (mul_le_mul_of_nonneg_left hBu3 (by norm_num))
    have h2' : ‖cubeDualDiagOn B.dir (fun z => (B.condExpect A z : ℂ)) w -
        (atomKernel (B.atomDensity A) b : ℂ)‖ ≤ α ^ 7 / 2048 := by
      have h2'' := h2.trans herr6
      simpa [PureQuadraticFactor.condExpect, hw_Φ] using h2''
    linarith
  have hre : |(cubeDualDiagOn B.dir (indicatorC A) w).re - atomKernel (B.atomDensity A) b| ≤
      8 * (α ^ 7 / 2048) := by
    have hsub_re : ((cubeDualDiagOn B.dir (indicatorC A) w -
        (atomKernel (B.atomDensity A) b : ℂ)).re) =
        (cubeDualDiagOn B.dir (indicatorC A) w).re - atomKernel (B.atomDensity A) b := by simp
    rw [← hsub_re]
    exact (Complex.abs_re_le_norm _).trans htri
  have hK_lo : α ^ 7 / 128 ≤ atomKernel (B.atomDensity A) b := by
    have hpow : (α / 2) ^ 7 = α ^ 7 / 128 := by ring
    linarith
  linarith [(abs_le.mp hre).left]

/-- **Theorem 1.1 / Appendix F (`thm:simplified`) of TR26-360 — Unconditional Robust Quadratic
Bogolyubov Theorem over `𝔽₂ⁿ` (for ALL `n : ℕ`)**:
for every dense `A ⊆ 𝔽₂ⁿ` with `|A| / 2^n ≥ α` (`0 < α ≤ 1`), there exists a nonempty quadratic
variety `W ⊆ 𝔽₂ⁿ` of linear codimension `≤ L(α)`, quadratic complexity `≤ d(α)`, total complexity
`≤ D(α) = L(α) + d(α)`, and cardinality `|W| ≥ 2 ^ (n - D(α) - 1)` such that for EVERY `w ∈ W`:
1. `α⁷ / 256 ≤ (T_w(1_A)).re` on `W.dir`, and
2. `(α⁷ / 256) · 2 ^ (-3 L(α)) ≤ (Λ(1_{w + A})).re`. -/
theorem robust_quadratic_bogolyubov {n : ℕ} (A : Finset (Fin n → ZMod 2)) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hdens : α ≤ (A.card : ℝ) / (2 : ℝ) ^ n) :
    ∃ W : QuadraticVariety n,
      W.carrier.Nonempty ∧
      W.linCodim ≤ quadBogolyubovMaxCodim α ∧
      W.quadCount ≤ quadBogolyubovMaxQuads α ∧
      W.complexity ≤ quadBogolyubovComplexity α ∧
      (2 : ℝ) ^ ((n : ℝ) - (quadBogolyubovComplexity α : ℝ) - 1) ≤ (W.carrier.card : ℝ) ∧
      ∀ w ∈ W.carrier,
        (∀ [Fintype W.dir], α ^ 7 / 256 ≤ (cubeDualDiagOn W.dir (indicatorC A) w).re) ∧
        (α ^ 7 / 256) * (2 : ℝ) ^ (-(3 * (quadBogolyubovMaxCodim α : ℝ))) ≤
          (puncturedCubeExpectDiag (fun x => indicatorC A (w + x))).re := by
  classical
  set ε : ℝ := α / 4
  set η : ℝ := α ^ 7 / 2048
  set d : ℕ := quadBogolyubovMaxQuads α
  set r : ℕ := quadBogolyubovRank α
  set L : ℕ := quadBogolyubovMaxCodim α
  set D : ℕ := quadBogolyubovComplexity α
  have hε0 : 0 < ε := by positivity
  have hη0 : 0 < η := by positivity
  have hη_le_half : η ≤ 1 / 2 := by
    have h7 : α ^ 7 ≤ 1 := pow_le_one₀ hα0.le hα1
    dsimp only [η]; linarith
  have hη_le_eps : α ^ 7 / 2048 ≤ α / 4 := by
    have h6 : α ^ 6 ≤ 1 := pow_le_one₀ hα0.le hα1
    have h7 : α ^ 7 ≤ α := by
      calc α ^ 7 = α * α ^ 6 := by ring
        _ ≤ α * 1 := mul_le_mul_of_nonneg_left h6 hα0.le
        _ = α := mul_one α
    linarith
  obtain ⟨B, hBdens, hBq, hBl, hBr, hBu3⟩ :=
    PureQuadraticFactor.local_koopman_von_neumann_f2 A hε0 hη0 hη_le_half r
  have herr := quadBogolyubovRank_error_bounds hα0 hBq
  have hμ_ge : α / 2 ≤ 𝔼 b : Fin B.quadCount → ZMod 2, B.atomDensity A b := by
    have hdiff := (abs_le.mp (abs_affineDensity_sub_expect_atomDensity_le B A hBr)).right
    have h2 : (2 : ℝ) ^ ((B.quadCount : ℝ) - (r : ℝ) / 2) ≤ α ^ 7 / 2048 := herr.right.left
    have hBdens' : (A.card : ℝ) / (2 : ℝ) ^ n - α / 4 ≤ B.affineDensity A := hBdens
    linarith
  have hK_avg : (α / 2) ^ 7 ≤ 𝔼 b : Fin B.quadCount → ZMod 2, atomKernel (B.atomDensity A) b := by
    rw [expect_atomKernel_eq_pow_seven]
    exact pow_le_pow_left₀ (by positivity) hμ_ge 7
  have hex_b : ∃ b : Fin B.quadCount → ZMod 2, (α / 2) ^ 7 ≤ atomKernel (B.atomDensity A) b := by
    by_contra hnone; push Not at hnone
    have hlt : (𝔼 b : Fin B.quadCount → ZMod 2, atomKernel (B.atomDensity A) b) < (α / 2) ^ 7 := by
      rw [Fintype.expect_eq_sum_div_card, div_lt_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
      have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun b _ => hnone b
      simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hsum
    linarith
  obtain ⟨b, hbK⟩ := hex_b
  let W : QuadraticVariety n := B.atomVariety b
  have hcomp_le : B.linCodim + B.quadCount ≤ D := Nat.add_le_add hBl hBq
  have hW_card : (2 : ℝ) ^ ((n : ℝ) - (D : ℝ) - 1) ≤ (W.carrier.card : ℝ) :=
    card_atomVariety_ge_two_pow B hBr hcomp_le herr.right.right b
  have hW_ne : W.carrier.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h0
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) - (D : ℝ) - 1) := Real.rpow_pos_of_pos (by norm_num) _
    rw [h0, Finset.card_empty, Nat.cast_zero] at hW_card
    linarith
  refine ⟨W, hW_ne, hBl, hBq, hcomp_le, hW_card, fun w hw => ?_⟩
  have hTw : ∀ [Fintype W.dir], α ^ 7 / 256 ≤ (cubeDualDiagOn W.dir (indicatorC A) w).re := by
    intro instF
    exact @cubeDualDiagOn_indicatorC_ge_of_factor _ _ B instF A α hBr b hbK
      (@hBu3 instF) herr.left w hw
  refine ⟨hTw, ?_⟩
  have hgl := cubeDualDiagOn_indicatorC_le_puncturedCubeExpectDiag W.dir A w
  have hmono : (2 : ℝ) ^ (-(3 * (L : ℝ))) ≤
      (2 : ℝ) ^ (-(3 * ((n - Module.finrank (ZMod 2) W.dir : ℕ) : ℝ))) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hcod_r : ((n - Module.finrank (ZMod 2) W.dir : ℕ) : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (hBl : (n - Module.finrank (ZMod 2) W.dir : ℕ) ≤ L)
    linarith
  calc (α ^ 7 / 256) * (2 : ℝ) ^ (-(3 * (L : ℝ)))
      = (2 : ℝ) ^ (-(3 * (L : ℝ))) * (α ^ 7 / 256) := mul_comm _ _
    _ ≤ (2 : ℝ) ^ (-(3 * ((n - Module.finrank (ZMod 2) W.dir : ℕ) : ℝ))) *
          (cubeDualDiagOn W.dir (indicatorC A) w).re :=
        mul_le_mul hmono hTw (by positivity) (by positivity)
    _ ≤ (puncturedCubeExpectDiag (fun x => indicatorC A (w + x))).re := hgl

/-- **Theorem 1.1 of TR26-360 — Unconditional Quadratic Bogolyubov Theorem over `𝔽₂ⁿ`**:
every dense `A ⊆ 𝔽₂ⁿ` (`|A| / 2^n ≥ α`, `0 < α ≤ 1`) contains in `A + A + A` a nonempty quadratic
variety `W` of complexity `≤ quadBogolyubovComplexity α` and size `|W| ≥ 2 ^ (n - D(α) - 1)`
such that every `w ∈ W` admits a punctured 3-cube `(w + x₁, …, w + x₁ + x₂ + x₃) ∈ A⁷` giving
simultaneously `w ∈ A + A + A` and 7-point self-correction for EVERY quadratic polynomial `q`. -/
theorem quadratic_bogolyubov {n : ℕ} (A : Finset (Fin n → ZMod 2)) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hdens : α ≤ (A.card : ℝ) / (2 : ℝ) ^ n) :
    ∃ W : QuadraticVariety n,
      W.carrier.Nonempty ∧
      W.complexity ≤ quadBogolyubovComplexity α ∧
      (2 : ℝ) ^ ((n : ℝ) - (quadBogolyubovComplexity α : ℝ) - 1) ≤ (W.carrier.card : ℝ) ∧
      ∀ w ∈ W.carrier,
        ∃ x₁ x₂ x₃ : Fin n → ZMod 2,
          w + x₁ ∈ A ∧ w + x₂ ∈ A ∧ w + x₃ ∈ A ∧
          w + x₁ + x₂ ∈ A ∧ w + x₁ + x₃ ∈ A ∧ w + x₂ + x₃ ∈ A ∧
          w + x₁ + x₂ + x₃ ∈ A ∧
          (w + x₁) + (w + x₂) + (w + x₁ + x₂) = w ∧
          ∀ q : (Fin n → ZMod 2) → ZMod 2, boolAlgDeg q ≤ 2 →
            q w = q (w + x₁) + q (w + x₂) + q (w + x₃) +
              q (w + x₁ + x₂) + q (w + x₁ + x₃) + q (w + x₂ + x₃) + q (w + x₁ + x₂ + x₃) := by
  classical
  obtain ⟨W, hW_ne, _, _, hW_comp, hW_card, hW_rob⟩ :=
    robust_quadratic_bogolyubov A hα0 hα1 hdens
  refine ⟨W, hW_ne, hW_comp, hW_card, fun w hw => ?_⟩
  have hpos : (0 : ℝ) < (cubeDualDiagOn W.dir (indicatorC A) w).re :=
    lt_of_lt_of_le (by positivity) (hW_rob w hw).left
  have hex : ∃ x : Fin 3 → W.dir,
      w + (x 0).val ∈ A ∧ w + (x 1).val ∈ A ∧ w + (x 2).val ∈ A ∧
      w + (x 0).val + (x 1).val ∈ A ∧ w + (x 0).val + (x 2).val ∈ A ∧
      w + (x 1).val + (x 2).val ∈ A ∧ w + (x 0).val + (x 1).val + (x 2).val ∈ A := by
    by_contra hnone; push Not at hnone
    have hzero : cubeDualDiagOn W.dir (indicatorC A) w = 0 := by
      unfold cubeDualDiagOn cubeDualOn
      rw [Fintype.expect_eq_sum_div_card]
      have hs0 : (∑ x : Fin 3 → W.dir,
          indicatorC A (w + (x 0).val) * indicatorC A (w + (x 1).val) *
          indicatorC A (w + (x 2).val) * indicatorC A (w + (x 0).val + (x 1).val) *
          indicatorC A (w + (x 0).val + (x 2).val) * indicatorC A (w + (x 1).val + (x 2).val) *
          indicatorC A (w + (x 0).val + (x 1).val + (x 2).val)) = 0 :=
        Finset.sum_eq_zero fun x _ => by
          have hf := hnone x
          by_cases h0 : w + (x 0).val ∈ A; swap; · simp [indicatorC, h0]
          by_cases h1 : w + (x 1).val ∈ A; swap; · simp [indicatorC, h1]
          by_cases h2 : w + (x 2).val ∈ A; swap; · simp [indicatorC, h2]
          by_cases h12 : w + (x 0).val + (x 1).val ∈ A; swap; · simp [indicatorC, h12]
          by_cases h13 : w + (x 0).val + (x 2).val ∈ A; swap; · simp [indicatorC, h13]
          by_cases h23 : w + (x 1).val + (x 2).val ∈ A; swap; · simp [indicatorC, h23]
          have h123 := hf h0 h1 h2 h12 h13 h23
          simp [indicatorC, h123]
      rw [hs0, zero_div]
    rw [hzero, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨x, h0, h1, h2, h12, h13, h23, h123⟩ := hex
  exact ⟨(x 0).val, (x 1).val, (x 2).val, h0, h1, h2, h12, h13, h23, h123,
    cube_three_vertices_sum w (x 0).val (x 1).val,
    fun q hq => quad_seven_point_recovery hq w (x 0).val (x 1).val (x 2).val⟩

/-! ### Part 2: Section 4 Conditional Polynomial-Codimension Pipeline (§4.1–4.2) -/

/-- **Theorem 4.3 (`thm:relative_U3`) of TR26-360** formulated as an explicit hypothesis
(ZERO custom axioms): constants `C₀, k₀ ≥ 1` such that any `1`-bounded real function on a
quadratic variety `W` of rank `≥ C₀ * (W.quadCount + Nat.clog 2 ⌈1 / ε⌉)` with
`‖f‖_{U³(W)} ≥ ε` correlates at level `ε ^ k₀` with a quadratic phase on `W`. -/
@[expose] def RelativeU3InverseHypothesis (C₀ k₀ : ℕ) : Prop :=
  1 ≤ C₀ ∧ 1 ≤ k₀ ∧
  ∀ {n : ℕ} (W : QuadraticVariety n) (A : Finset (Fin n → ZMod 2)) {ε : ℝ},
    W.carrier.Nonempty → 0 < ε → ε ≤ 1 / 2 →
    W.RankAtLeast (C₀ * (W.quadCount + Nat.clog 2 (Nat.ceil (1 / ε) + 1))) →
    ε ≤ quadBias W A →
    ∃ q : (Fin n → ZMod 2) → ZMod 2, boolAlgDeg q ≤ 2 ∧
      ε ^ k₀ ≤ ‖𝔼 x : W.carrier,
        (indicatorC A x.val - (relDensity W.carrier A : ℂ)) * zmod2SignC (q x.val)‖

/-- **Theorem 4.7 (`thm:regularisation`) of TR26-360 — Quadratic uniformity via density increment**:
assuming `RelativeU3InverseHypothesis C₀ k₀`, for every `C ≥ C₀`, `0 < ε ≤ 1 / 2`, and `A ⊆ 𝔽₂ⁿ`,
there exists a nonempty quadratic variety `W` with `δ_W(A) ≥ |A| / 2^n`, `β_W(A) ≤ ε`,
`W.RankAtLeast (C * (W.quadCount + K))`, `W.quadCount ≤ T`, and
`W.linCodim ≤ C * T * (T + K)` where `T = ⌈4 / ε ^ k₀⌉ + 1` and `K = ⌈log₂(⌈1 / ε⌉ + 1)⌉`. -/
theorem quadratic_uniformity_of_relative_u3_inverse {C₀ k₀ C n : ℕ}
    (hInv : RelativeU3InverseHypothesis C₀ k₀) (hC : C₀ ≤ C)
    (A : Finset (Fin n → ZMod 2)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    let K := Nat.clog 2 (Nat.ceil (1 / ε) + 1)
    let T := Nat.floor (4 / ε ^ k₀) + 1
    ∃ W : QuadraticVariety n,
      W.carrier.Nonempty ∧
      (A.card : ℝ) / (2 : ℝ) ^ n ≤ relDensity W.carrier A ∧
      quadBias W A ≤ ε ∧
      W.RankAtLeast (C * (W.quadCount + K)) ∧
      W.quadCount ≤ T ∧
      W.linCodim ≤ C * T * (T + K) := by
  intro K T
  set γ : ℝ := ε ^ k₀
  have hγ0 : 0 < γ := by positivity
  set Rmax : ℕ := C * (T + K)
  have hstep : ∀ s : ℕ, ∀ U : QuadraticVariety n,
      U.carrier.Nonempty →
      (A.card : ℝ) / (2 : ℝ) ^ n ≤ relDensity U.carrier A →
      U.RankAtLeast (C * (U.quadCount + K)) →
      U.quadCount + s ≤ T →
      1 < relDensity U.carrier A + (s : ℝ) * (γ / 4) →
      ∃ W : QuadraticVariety n,
        W.carrier.Nonempty ∧
        (A.card : ℝ) / (2 : ℝ) ^ n ≤ relDensity W.carrier A ∧
        quadBias W A ≤ ε ∧
        W.RankAtLeast (C * (W.quadCount + K)) ∧
        W.quadCount ≤ U.quadCount + s ∧
        W.linCodim + W.quadCount * Rmax ≤ U.linCodim + U.quadCount * Rmax + s * Rmax := by
    intro s
    induction s with
    | zero =>
      intro U _ _ _ _ hgt
      have hle := relDensity_le_one U.carrier A
      simp only [Nat.cast_zero, zero_mul, add_zero] at hgt
      linarith
    | succ s ih =>
      intro U hU_ne hU_dens hU_rank hq_le hgt
      by_cases hbias : quadBias U A ≤ ε
      · exact ⟨U, hU_ne, hU_dens, hbias, hU_rank, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
      · push Not at hbias
        have hU_rank0 : U.RankAtLeast (C₀ * (U.quadCount + K)) :=
          hU_rank.mono (Nat.mul_le_mul_right _ hC)
        obtain ⟨q, hq_deg, hq_corr⟩ :=
          hInv.right.right U A hU_ne hε0 hε1 hU_rank0 hbias.le
        obtain ⟨b, hUb_ne, _, hUb_dens⟩ :=
          density_increment_of_quad_corr U.carrier A hU_ne hγ0 le_rfl hq_corr
        let U₁ := U.addQuad q hq_deg b
        have hU₁_q : U₁.quadCount = U.quadCount + 1 := rfl
        have hU₁_l : U₁.linCodim = U.linCodim := rfl
        have hU₁_ne : U₁.carrier.Nonempty := by
          simpa [U₁, QuadraticVariety.carrier_addQuad] using hUb_ne
        have hU₁_dens : relDensity U.carrier A + γ / 4 ≤ relDensity U₁.carrier A := by
          simpa [U₁, QuadraticVariety.carrier_addQuad] using hUb_dens
        let R := C * (U₁.quadCount + K)
        have hR_le : R ≤ Rmax := Nat.mul_le_mul_left C (by omega)
        obtain ⟨U₂, hU₂_ne, hU₂_q, hU₂_l, hU₂_r, hU₂_d⟩ :=
          regularisation_step (R := R) U₁ A hU₁_ne
        have hU₂_rank : U₂.RankAtLeast (C * (U₂.quadCount + K)) :=
          hU₂_r.mono (Nat.mul_le_mul_left C (Nat.add_le_add_right hU₂_q K))
        have hU₂_dens : (A.card : ℝ) / (2 : ℝ) ^ n ≤ relDensity U₂.carrier A := by linarith
        have hgt2 : 1 < relDensity U₂.carrier A + (s : ℝ) * (γ / 4) := by
          cast_linarith
        obtain ⟨W, hW_ne, hW_d, hW_b, hW_r, hW_q, hW_l⟩ :=
          ih U₂ hU₂_ne hU₂_dens hU₂_rank (by omega) hgt2
        refine ⟨W, hW_ne, hW_d, hW_b, hW_r, by omega, ?_⟩
        have hdrop : (U₁.quadCount - U₂.quadCount) * R ≤
            (U₁.quadCount - U₂.quadCount) * Rmax := Nat.mul_le_mul_left _ hR_le
        have hinv1 : U₂.linCodim + U₂.quadCount * Rmax ≤
            U.linCodim + U.quadCount * Rmax + Rmax := by
          have hmul_sum : (U₁.quadCount - U₂.quadCount) * Rmax + U₂.quadCount * Rmax =
              U₁.quadCount * Rmax := by
            rw [← add_mul, Nat.sub_add_cancel hU₂_q]
          have hstep1 : U₁.quadCount * Rmax = U.quadCount * Rmax + Rmax := by
            rw [hU₁_q, add_mul, one_mul]
          omega
        have hstep2 : U.linCodim + U.quadCount * Rmax + (s + 1) * Rmax =
            U.linCodim + U.quadCount * Rmax + Rmax + s * Rmax := by ring
        omega
  let U₀ : QuadraticVariety n :=
    { origin := 0, dir := ⊤, quadCount := 0, quads := Fin.elim0,
      quads_deg := fun j => Fin.elim0 j, rhs := Fin.elim0 }
  have hU₀_car : U₀.carrier = univ := by ext x; simp [U₀]
  have hU₀_ne : U₀.carrier.Nonempty := by rw [hU₀_car]; exact Finset.univ_nonempty
  have hU₀_dens : relDensity U₀.carrier A = (A.card : ℝ) / (2 : ℝ) ^ n := by
    rw [hU₀_car, relDensity_univ]
  have hU₀_codim : U₀.linCodim = 0 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    change n - Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) = 0
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Nat.sub_self]
  have hU₀_rank : U₀.RankAtLeast (C * (U₀.quadCount + K)) :=
    QuadraticVariety.rankAtLeast_of_quadCount_zero rfl _
  have hU₀_gt : 1 < relDensity U₀.carrier A + (T : ℝ) * (γ / 4) := by
    have hfl : 4 / γ < (T : ℝ) := by dsimp only [T]; push_cast; exact Nat.lt_floor_add_one _
    have hmul : 1 < (T : ℝ) * (γ / 4) := by
      have h1 : 4 < (T : ℝ) * γ := (div_lt_iff₀ hγ0).mp hfl
      linarith
    linarith [relDensity_nonneg U₀.carrier A]
  obtain ⟨W, hW_ne, hW_d, hW_b, hW_r, hW_q, hW_l⟩ :=
    hstep T U₀ hU₀_ne hU₀_dens.ge hU₀_rank (by simp [U₀]) hU₀_gt
  refine ⟨W, hW_ne, hW_d, hW_b, hW_r, by simpa [U₀] using hW_q, ?_⟩
  have hle : W.linCodim ≤ W.linCodim + W.quadCount * Rmax := Nat.le_add_right _ _
  have h0 : U₀.linCodim + U₀.quadCount * Rmax = 0 := by simp [hU₀_codim, U₀]
  have hmul : T * Rmax = C * T * (T + K) := by dsimp only [Rmax]; ring
  omega

/-- Seven-term telescoping bound over `W₀ = W.translate x₀` consuming the unconditional
Relative Counting Lemma (`relative_counting_lemma`): for `g₀ = (1_{x₀ + A} - δ) 1_{W₀}` and
`g₁ = δ 1_{W₀}`, `‖Λ(g₀ + g₁) - δ⁷ Λ(1_{W₀})‖ ≤ 14 ε ‖Λ(1_{W₀})‖`. -/
theorem puncturedCubeExpect_telescoping_sub_le {n r : ℕ} (W : QuadraticVariety n)
    (A : Finset (Fin n → ZMod 2)) {x₀ : Fin n → ZMod 2} (hx₀ : x₀ ∈ W.carrier)
    (hr : W.RankAtLeast r) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hrank : (2 : ℝ) ^ (-(r : ℝ) / 2) ≤ (ε / 64) ^ 8 * (2 : ℝ) ^ (-(20 * (W.quadCount : ℝ))))
    (hbias : quadBias W A ≤ ε) :
    let W₀ := W.translate x₀
    let δ := relDensity W.carrier A
    ‖puncturedCubeExpectDiag (fun x => indicatorC A (x + x₀) * indicatorC W₀.carrier x) -
      ((δ ^ 7 : ℝ) : ℂ) * puncturedCubeExpectDiag (indicatorC W₀.carrier)‖ ≤
      14 * ε * ‖puncturedCubeExpectDiag (indicatorC W₀.carrier)‖ := by
  classical
  intro W₀ δ
  have h0W₀ : 0 ∈ W₀.carrier := by
    rw [QuadraticVariety.mem_carrier_translate, zero_add]; exact hx₀
  have hrW₀ : W₀.RankAtLeast r := (QuadraticVariety.rankAtLeast_translate_iff W x₀ r).mpr hr
  have hδ_nn : 0 ≤ δ := relDensity_nonneg _ _
  have hδ_le1 : δ ≤ 1 := relDensity_le_one _ _
  let g₀ : (Fin n → ZMod 2) → ℂ := fun x =>
    (indicatorC A (x + x₀) - (δ : ℂ)) * indicatorC W₀.carrier x
  let g₁ : (Fin n → ZMod 2) → ℂ := fun x => (δ : ℂ) * indicatorC W₀.carrier x
  let g01 : (Fin n → ZMod 2) → ℂ := fun x => indicatorC A (x + x₀) * indicatorC W₀.carrier x
  have hg_sum : ∀ x, g₀ x + g₁ x = g01 x := fun x => by dsimp only [g₀, g₁, g01]; ring
  have hg₀_u3 : localGowersU3 W₀ g₀ ≤ ε := by
    have heq : localGowersU3 W₀ g₀ = quadBias W A := by
      unfold quadBias localGowersU3
      have htr := localGowersU3_translate W x₀ (fun x => indicatorC A x - (δ : ℂ))
      unfold localGowersU3 at htr
      rw [← htr]
      congr 1; congr 1; funext x
      dsimp only [g₀, indicatorC]; split_ifs <;> simp
    rw [heq]; exact hbias
  have hscale_g1 : puncturedCubeExpectDiag g₁ =
      ((δ ^ 7 : ℝ) : ℂ) * puncturedCubeExpectDiag (indicatorC W₀.carrier) := by
    unfold puncturedCubeExpectDiag puncturedCubeExpect
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun x _ => by dsimp only [g₁]; push_cast; ring
  let h : Fin 8 → ℂ := fun k =>
    puncturedCubeExpect
      (if (0 : ℕ) < k.val then g01 else g₁) (if (1 : ℕ) < k.val then g01 else g₁)
      (if (2 : ℕ) < k.val then g01 else g₁) (if (3 : ℕ) < k.val then g01 else g₁)
      (if (4 : ℕ) < k.val then g01 else g₁) (if (5 : ℕ) < k.val then g01 else g₁)
      (if (6 : ℕ) < k.val then g01 else g₁)
  have htele : puncturedCubeExpectDiag g01 - puncturedCubeExpectDiag g₁ =
      ∑ k : Fin 7, (h k.succ - h k.castSucc) := by
    have h7 : h 7 - h 0 = ∑ k : Fin 7, (h k.succ - h k.castSucc) := by
      simp [Fin.sum_univ_seven]; ring
    rw [← h7]; rfl
  rw [← hscale_g1, htele]
  have hterm : ∀ k : Fin 7,
      ‖h k.succ - h k.castSucc‖ ≤ 2 * ε * ‖puncturedCubeExpectDiag (indicatorC W₀.carrier)‖ :=
    fun k => by
      let fs : Fin 7 → (Fin n → ZMod 2) → ℂ := fun i =>
        if i.val = k.val then g₀ else if i.val < k.val then g01 else g₁
      have hdiff : h k.succ - h k.castSucc =
          puncturedCubeExpect (fs 0) (fs 1) (fs 2) (fs 3) (fs 4) (fs 5) (fs 6) := by
        unfold h puncturedCubeExpect
        rw [← Finset.expect_sub_distrib]
        refine Finset.expect_congr rfl fun x _ => ?_
        fin_cases k <;> (dsimp only [fs]; norm_num; simp only [← hg_sum]; ring)
      rw [hdiff]
      have hsupp : ∀ i x, x ∉ W₀.carrier → fs i x = 0 := fun i x hx => by
        dsimp only [fs]; split_ifs <;> simp only [g₀, g₁, g01, indicatorC, hx, ite_false, mul_zero]
      have hbdd : ∀ i x, x ∈ W₀.carrier → ‖fs i x‖ ≤ 1 := fun i x hx => by
        dsimp only [fs]; split_ifs
        · dsimp only [g₀]; simp only [indicatorC, hx, ite_true, mul_one]
          split_ifs
          · rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (by linarith)]
            linarith
          · rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ_nn]
            exact hδ_le1
        · dsimp only [g01]; simp only [indicatorC, hx, ite_true, mul_one]
          split_ifs <;> simp
        · dsimp only [g₁]; simp only [indicatorC, hx, ite_true, mul_one, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg hδ_nn]
          exact hδ_le1
      have hrc := relative_counting_lemma W₀ h0W₀ hrW₀ hε0 hε1 hrank fs hsupp hbdd k
      have hfsk : fs k = g₀ := by simp [fs]
      rw [hfsk] at hrc
      refine hrc.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  calc ‖∑ k : Fin 7, (h k.succ - h k.castSucc)‖
      ≤ ∑ k : Fin 7, ‖h k.succ - h k.castSucc‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin 7, (2 * ε * ‖puncturedCubeExpectDiag (indicatorC W₀.carrier)‖) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = 14 * ε * ‖puncturedCubeExpectDiag (indicatorC W₀.carrier)‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- Reality, norm-equality, and lower bound `(1 / 2) * 2 ^ (-3 d₁ - 6 d₂)` for
`puncturedCubeExpectDiag (indicatorC (W.translate x₀).carrier)` when `W.RankAtLeast r` with
`12 * W.quadCount + 2 ≤ r`. -/
theorem puncturedCubeExpectDiag_indicatorC_real_and_lo {n r : ℕ} (W : QuadraticVariety n)
    {x₀ : Fin n → ZMod 2} (hx₀ : x₀ ∈ W.carrier) (hW_rank : W.RankAtLeast r)
    (hr : 12 * W.quadCount + 2 ≤ r) :
    let W₀ := W.translate x₀
    puncturedCubeExpectDiag (indicatorC W₀.carrier) =
      (((puncturedCubeExpectDiag (indicatorC W₀.carrier)).re : ℝ) : ℂ) ∧
    (1 / 2 : ℝ) * (2 : ℝ) ^ (-(3 * (W.linCodim : ℝ)) - 6 * (W.quadCount : ℝ)) ≤
      (puncturedCubeExpectDiag (indicatorC W₀.carrier)).re ∧
    ‖puncturedCubeExpectDiag (indicatorC W₀.carrier)‖ =
      (puncturedCubeExpectDiag (indicatorC W₀.carrier)).re := by
  classical
  intro W₀
  have hL_real : puncturedCubeExpectDiag (indicatorC W₀.carrier) =
      (((puncturedCubeExpectDiag (indicatorC W₀.carrier)).re : ℝ) : ℂ) := by
    unfold puncturedCubeExpectDiag puncturedCubeExpect
    rw [Fintype.expect_eq_sum_div_card]
    have hsumR : (∑ x : Fin 3 → (Fin n → ZMod 2),
        indicatorC W₀.carrier (x 0) * indicatorC W₀.carrier (x 1) * indicatorC W₀.carrier (x 2) *
        indicatorC W₀.carrier (x 0 + x 1) * indicatorC W₀.carrier (x 0 + x 2) *
        indicatorC W₀.carrier (x 1 + x 2) * indicatorC W₀.carrier (x 0 + x 1 + x 2)) =
        (((∑ x : Fin 3 → (Fin n → ZMod 2),
          if x 0 ∈ W₀.carrier ∧ x 1 ∈ W₀.carrier ∧ x 2 ∈ W₀.carrier ∧
             x 0 + x 1 ∈ W₀.carrier ∧ x 0 + x 2 ∈ W₀.carrier ∧ x 1 + x 2 ∈ W₀.carrier ∧
             x 0 + x 1 + x 2 ∈ W₀.carrier then (1 : ℝ) else 0) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold indicatorC
      by_cases h0 : x 0 ∈ W₀.carrier; swap; · simp [h0]
      by_cases h1 : x 1 ∈ W₀.carrier; swap; · simp [h1]
      by_cases h2 : x 2 ∈ W₀.carrier; swap; · simp [h2]
      by_cases h12 : x 0 + x 1 ∈ W₀.carrier; swap; · simp [h12]
      by_cases h13 : x 0 + x 2 ∈ W₀.carrier; swap; · simp [h13]
      by_cases h23 : x 1 + x 2 ∈ W₀.carrier; swap; · simp [h23]
      by_cases h123 : x 0 + x 1 + x 2 ∈ W₀.carrier <;> simp [h0, h1, h2, h12, h13, h23, h123]
    rw [hsumR, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  have hL_lo : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(3 * (W.linCodim : ℝ)) - 6 * (W.quadCount : ℝ)) ≤
      (puncturedCubeExpectDiag (indicatorC W₀.carrier)).re := by
    have h44 := puncturedCubeExpect_indicator_sub_le W hx₀ hW_rank
    have hre := (Complex.abs_re_le_norm _).trans h44
    have hsub_re : (puncturedCubeExpectDiag (indicatorC W₀.carrier) -
        (((2 : ℝ) ^ (-(3 * (W.linCodim : ℝ)) - 6 * (W.quadCount : ℝ)) : ℝ) : ℂ)).re =
        (puncturedCubeExpectDiag (indicatorC W₀.carrier)).re -
          (2 : ℝ) ^ (-(3 * (W.linCodim : ℝ)) - 6 * (W.quadCount : ℝ)) := by simp
    rw [hsub_re] at hre
    have hle_half : (2 : ℝ) ^ (-(3 * (W.linCodim : ℝ)) - (r : ℝ) / 2) ≤
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-(3 * (W.linCodim : ℝ)) - 6 * (W.quadCount : ℝ)) := by
      have h12 : (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) := by norm_num
      rw [h12, ← Real.rpow_add (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      cast_linarith [hr]
    linarith [(abs_le.mp hre).left]
  have hL_nn : 0 ≤ (puncturedCubeExpectDiag (indicatorC W₀.carrier)).re :=
    le_trans (by positivity) hL_lo
  refine ⟨hL_real, hL_lo, ?_⟩
  conv_lhs => rw [hL_real]
  rw [Complex.norm_real, Real.norm_of_nonneg hL_nn]

/-- **Theorem 4.2 (`thm:robust_QBogo`) of TR26-360 — Polynomial-Codimension Robust Quadratic
Bogolyubov Theorem (conditional on `RelativeU3InverseHypothesis C₀ k₀`)**:
for any dense `A ⊆ 𝔽₂ⁿ` (`|A| / 2^n ≥ α`, `0 < α ≤ 1`), there exists a nonempty quadratic variety
`W` of polynomial complexity `d₁ + d₂ = O(C · poly(1 / α))` such that for EVERY `x₀ ∈ W`,
`(Λ(1_{(x₀ + A) ∩ (x₀ + W)})).re ≥ (α⁷ / 4) · 2 ^ (-3 d₁ - 6 d₂)`. -/
theorem robust_quadratic_bogolyubov_of_relative_u3_inverse {C₀ k₀ n : ℕ}
    (hInv : RelativeU3InverseHypothesis C₀ k₀) (A : Finset (Fin n → ZMod 2))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hdens : α ≤ (A.card : ℝ) / (2 : ℝ) ^ n) :
    let ε := α ^ 7 / 112
    let C := max C₀ 40
    let K := Nat.clog 2 (Nat.ceil (1 / ε) + 1)
    let T := Nat.floor (4 / ε ^ k₀) + 1
    ∃ W : QuadraticVariety n,
      W.carrier.Nonempty ∧
      W.quadCount ≤ T ∧
      W.linCodim ≤ C * T * (T + K) ∧
      ∀ x₀ ∈ W.carrier,
        (α ^ 7 / 4) * (2 : ℝ) ^ (-(3 * (W.linCodim : ℝ)) - 6 * (W.quadCount : ℝ)) ≤
          (puncturedCubeExpectDiag
            (fun x => indicatorC A (x + x₀) * indicatorC (W.translate x₀).carrier x)).re := by
  classical
  intro ε C K T
  have hε0 : 0 < ε := by positivity
  have hα7_le1 : α ^ 7 ≤ 1 := pow_le_one₀ hα0.le hα1
  have hε_le : ε ≤ 1 / 112 := by dsimp only [ε]; linarith
  have hε1 : ε ≤ 1 / 2 := by linarith
  have hK_ge : 7 ≤ K := by
    have h112 : (112 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε0]; dsimp only [ε]; linarith
    have hceil : 112 ≤ Nat.ceil (1 / ε) := by exact_mod_cast (h112.trans (Nat.le_ceil _))
    have hle : Nat.ceil (1 / ε) + 1 ≤ 2 ^ K := Nat.le_pow_clog (by decide : 1 < 2) _
    by_contra hlt; push Not at hlt
    have hp : 2 ^ K ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨W, hW_ne, hW_dens, hW_bias, hW_rank, hW_q, hW_l⟩ :=
    quadratic_uniformity_of_relative_u3_inverse hInv (le_max_left C₀ 40) A hε0 hε1
  have h2K : 1 / ε ≤ (2 : ℝ) ^ K := by
    have h1 : Nat.ceil (1 / ε) ≤ 2 ^ K :=
      le_trans (Nat.le_succ _) (Nat.le_pow_clog (by decide : 1 < 2) _)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hinvK : (2 : ℝ) ^ (-(K : ℝ)) ≤ ε := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_le_iff_one_le_mul₀ (by positivity)]
    calc (1 : ℝ) = (1 / ε) * ε := by field_simp
      _ ≤ (2 : ℝ) ^ K * ε := mul_le_mul_of_nonneg_right h2K hε0.le
      _ = ε * (2 : ℝ) ^ K := mul_comm _ _
  set r : ℕ := C * (W.quadCount + K)
  have hr_ge : 40 * W.quadCount + 16 * K + 96 ≤ r := by
    have h1 : 40 * (W.quadCount + K) ≤ r := Nat.mul_le_mul_right _ (le_max_right C₀ 40)
    omega
  have hrank : (2 : ℝ) ^ (-(r : ℝ) / 2) ≤ (ε / 64) ^ 8 * (2 : ℝ) ^ (-(20 * (W.quadCount : ℝ))) := by
    have h64 : ((ε / 64) ^ 8 : ℝ) = ε ^ 8 * (2 : ℝ) ^ (-(48 : ℝ)) := by
      have h1 : ((64 : ℝ) ^ 8)⁻¹ = (2 : ℝ) ^ (-(48 : ℝ)) := by norm_num
      rw [div_pow, div_eq_mul_inv, h1]
    have h8K : (2 : ℝ) ^ (-(8 * (K : ℝ))) ≤ ε ^ 8 := by
      have h1 : (2 : ℝ) ^ (-(8 * (K : ℝ))) = ((2 : ℝ) ^ (-(K : ℝ))) ^ 8 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      rw [h1]; exact pow_le_pow_left₀ (by positivity) hinvK 8
    have hr_real : 40 * (W.quadCount : ℝ) + 16 * (K : ℝ) + 96 ≤ (r : ℝ) := by exact_mod_cast hr_ge
    calc (2 : ℝ) ^ (-(r : ℝ) / 2)
        ≤ (2 : ℝ) ^ (-(8 * (K : ℝ)) + -(48 : ℝ) + -(20 * (W.quadCount : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (2 : ℝ) ^ (-(8 * (K : ℝ))) * (2 : ℝ) ^ (-(48 : ℝ)) *
            (2 : ℝ) ^ (-(20 * (W.quadCount : ℝ))) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
      _ ≤ (ε ^ 8 * (2 : ℝ) ^ (-(48 : ℝ))) * (2 : ℝ) ^ (-(20 * (W.quadCount : ℝ))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h8K (by positivity)) (by positivity)
      _ = (ε / 64) ^ 8 * (2 : ℝ) ^ (-(20 * (W.quadCount : ℝ))) := by rw [h64]
  refine ⟨W, hW_ne, hW_q, hW_l, fun x₀ hx₀ => ?_⟩
  let W₀ := W.translate x₀
  set δ : ℝ := relDensity W.carrier A
  have hδ_ge : α ≤ δ := hdens.trans hW_dens
  have htele := puncturedCubeExpect_telescoping_sub_le W A hx₀ hW_rank hε0 hε1 hrank hW_bias
  obtain ⟨_, hL_lo, hnormL⟩ :=
    puncturedCubeExpectDiag_indicatorC_real_and_lo W hx₀ hW_rank (by omega)
  have hL_nn : 0 ≤ (puncturedCubeExpectDiag (indicatorC W₀.carrier)).re :=
    le_trans (by positivity) hL_lo
  have hre_tele : |(puncturedCubeExpectDiag
      (fun x => indicatorC A (x + x₀) * indicatorC W₀.carrier x)).re -
      δ ^ 7 * (puncturedCubeExpectDiag (indicatorC W₀.carrier)).re| ≤
      14 * ε * (puncturedCubeExpectDiag (indicatorC W₀.carrier)).re := by
    have hsub_re : (puncturedCubeExpectDiag
        (fun x => indicatorC A (x + x₀) * indicatorC W₀.carrier x) -
        ((δ ^ 7 : ℝ) : ℂ) * puncturedCubeExpectDiag (indicatorC W₀.carrier)).re =
        (puncturedCubeExpectDiag
          (fun x => indicatorC A (x + x₀) * indicatorC W₀.carrier x)).re -
          δ ^ 7 * (puncturedCubeExpectDiag (indicatorC W₀.carrier)).re := by
      rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [← hsub_re, ← hnormL]
    exact (Complex.abs_re_le_norm _).trans htele
  have hδ7 : α ^ 7 ≤ δ ^ 7 := pow_le_pow_left₀ hα0.le hδ_ge 7
  have h14ε : 14 * ε = α ^ 7 / 8 := by dsimp only [ε]; ring
  have hdiff_ge : (α ^ 7 / 2) * (puncturedCubeExpectDiag (indicatorC W₀.carrier)).re ≤
      (puncturedCubeExpectDiag
        (fun x => indicatorC A (x + x₀) * indicatorC W₀.carrier x)).re := by
    have h1 := (abs_le.mp hre_tele).left
    nlinarith
  calc (α ^ 7 / 4) * (2 : ℝ) ^ (-(3 * (W.linCodim : ℝ)) - 6 * (W.quadCount : ℝ))
      = (α ^ 7 / 2) * ((1 / 2 : ℝ) *
          (2 : ℝ) ^ (-(3 * (W.linCodim : ℝ)) - 6 * (W.quadCount : ℝ))) := by ring
    _ ≤ (α ^ 7 / 2) * (puncturedCubeExpectDiag (indicatorC W₀.carrier)).re :=
        mul_le_mul_of_nonneg_left hL_lo (by positivity)
    _ ≤ (puncturedCubeExpectDiag
          (fun x => indicatorC A (x + x₀) * indicatorC W₀.carrier x)).re := hdiff_ge

/-- **Theorem 4.1 (`thm:QBogo`) of TR26-360 — Polynomial-Codimension Quadratic Bogolyubov Theorem
(conditional on `RelativeU3InverseHypothesis C₀ k₀`)**:
every dense `A ⊆ 𝔽₂ⁿ` (`|A| / 2^n ≥ α`) contains in `A + A + A` a nonempty quadratic variety `W`
of polynomial codimension `≤ C · T · (T + K) + T` where every `x₀ ∈ W` admits a punctured 3-cube
in `(A ∩ W)⁷` giving simultaneously `x₀ ∈ A + A + A` and 7-point local self-correction for EVERY
quadratic polynomial `q : 𝔽₂ⁿ → 𝔽₂`. -/
theorem quadratic_bogolyubov_of_relative_u3_inverse {C₀ k₀ n : ℕ}
    (hInv : RelativeU3InverseHypothesis C₀ k₀) (A : Finset (Fin n → ZMod 2))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hdens : α ≤ (A.card : ℝ) / (2 : ℝ) ^ n) :
    let ε := α ^ 7 / 112
    let C := max C₀ 40
    let K := Nat.clog 2 (Nat.ceil (1 / ε) + 1)
    let T := Nat.floor (4 / ε ^ k₀) + 1
    ∃ W : QuadraticVariety n,
      W.carrier.Nonempty ∧
      W.complexity ≤ C * T * (T + K) + T ∧
      ∀ x₀ ∈ W.carrier,
        ∃ x₁ x₂ x₃ : Fin n → ZMod 2,
          x₀ + x₁ ∈ A ∩ W.carrier ∧ x₀ + x₂ ∈ A ∩ W.carrier ∧ x₀ + x₃ ∈ A ∩ W.carrier ∧
          x₀ + x₁ + x₂ ∈ A ∩ W.carrier ∧ x₀ + x₁ + x₃ ∈ A ∩ W.carrier ∧
          x₀ + x₂ + x₃ ∈ A ∩ W.carrier ∧ x₀ + x₁ + x₂ + x₃ ∈ A ∩ W.carrier ∧
          (x₀ + x₁) + (x₀ + x₂) + (x₀ + x₁ + x₂) = x₀ ∧
          ∀ q : (Fin n → ZMod 2) → ZMod 2, boolAlgDeg q ≤ 2 →
            q x₀ = q (x₀ + x₁) + q (x₀ + x₂) + q (x₀ + x₃) +
              q (x₀ + x₁ + x₂) + q (x₀ + x₁ + x₃) + q (x₀ + x₂ + x₃) + q (x₀ + x₁ + x₂ + x₃) := by
  classical
  intro ε C K T
  obtain ⟨W, hW_ne, hW_q, hW_l, hW_rob⟩ :=
    robust_quadratic_bogolyubov_of_relative_u3_inverse hInv A hα0 hα1 hdens
  refine ⟨W, hW_ne, Nat.add_le_add hW_l hW_q, fun x₀ hx₀ => ?_⟩
  have hpos : (0 : ℝ) < (puncturedCubeExpectDiag
      (fun x => indicatorC A (x + x₀) * indicatorC (W.translate x₀).carrier x)).re :=
    lt_of_lt_of_le (by positivity) (hW_rob x₀ hx₀)
  have hex : ∃ x : Fin 3 → (Fin n → ZMod 2),
      x₀ + x 0 ∈ A ∩ W.carrier ∧ x₀ + x 1 ∈ A ∩ W.carrier ∧ x₀ + x 2 ∈ A ∩ W.carrier ∧
      x₀ + x 0 + x 1 ∈ A ∩ W.carrier ∧ x₀ + x 0 + x 2 ∈ A ∩ W.carrier ∧
      x₀ + x 1 + x 2 ∈ A ∩ W.carrier ∧ x₀ + x 0 + x 1 + x 2 ∈ A ∩ W.carrier := by
    by_contra hnone; push Not at hnone
    have hzero : puncturedCubeExpectDiag
        (fun x => indicatorC A (x + x₀) * indicatorC (W.translate x₀).carrier x) = 0 := by
      unfold puncturedCubeExpectDiag puncturedCubeExpect
      rw [Fintype.expect_eq_sum_div_card]
      have hterm0 : ∀ y : Fin n → ZMod 2,
          indicatorC A (y + x₀) * indicatorC (W.translate x₀).carrier y =
          indicatorC (A ∩ W.carrier) (x₀ + y) := fun y => by
        have htr : y ∈ (W.translate x₀).carrier ↔ x₀ + y ∈ W.carrier := by
          rw [QuadraticVariety.mem_carrier_translate, add_comm]
        rw [add_comm y x₀]
        unfold indicatorC
        by_cases h1 : x₀ + y ∈ A <;> by_cases h2 : x₀ + y ∈ W.carrier <;>
          simp [htr, h1, h2]
      simp_rw [hterm0]
      have hs0 : (∑ x : Fin 3 → (Fin n → ZMod 2),
          indicatorC (A ∩ W.carrier) (x₀ + x 0) * indicatorC (A ∩ W.carrier) (x₀ + x 1) *
          indicatorC (A ∩ W.carrier) (x₀ + x 2) * indicatorC (A ∩ W.carrier) (x₀ + (x 0 + x 1)) *
          indicatorC (A ∩ W.carrier) (x₀ + (x 0 + x 2)) *
          indicatorC (A ∩ W.carrier) (x₀ + (x 1 + x 2)) *
          indicatorC (A ∩ W.carrier) (x₀ + (x 0 + x 1 + x 2))) = 0 :=
        Finset.sum_eq_zero fun x _ => by
          have e12 : x₀ + (x 0 + x 1) = x₀ + x 0 + x 1 := by abel
          have e13 : x₀ + (x 0 + x 2) = x₀ + x 0 + x 2 := by abel
          have e23 : x₀ + (x 1 + x 2) = x₀ + x 1 + x 2 := by abel
          have e123 : x₀ + (x 0 + x 1 + x 2) = x₀ + x 0 + x 1 + x 2 := by abel
          rw [e12, e13, e23, e123]
          have hf := hnone x
          by_cases h0 : x₀ + x 0 ∈ A ∩ W.carrier; swap; · simp [indicatorC, h0]
          by_cases h1 : x₀ + x 1 ∈ A ∩ W.carrier; swap; · simp [indicatorC, h1]
          by_cases h2 : x₀ + x 2 ∈ A ∩ W.carrier; swap; · simp [indicatorC, h2]
          by_cases h12 : x₀ + x 0 + x 1 ∈ A ∩ W.carrier; swap; · simp [indicatorC, h12]
          by_cases h13 : x₀ + x 0 + x 2 ∈ A ∩ W.carrier; swap; · simp [indicatorC, h13]
          by_cases h23 : x₀ + x 1 + x 2 ∈ A ∩ W.carrier; swap; · simp [indicatorC, h23]
          have h123 := hf h0 h1 h2 h12 h13 h23
          simp [indicatorC, h123]
      rw [hs0, zero_div]
    rw [hzero, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨x, h0, h1, h2, h12, h13, h23, h123⟩ := hex
  exact ⟨x 0, x 1, x 2, h0, h1, h2, h12, h13, h23, h123,
    cube_three_vertices_sum x₀ (x 0) (x 1),
    fun q hq => quad_seven_point_recovery hq x₀ (x 0) (x 1) (x 2)⟩

end Cslib.BooleanAnalysis.QuadraticBogolyubov
