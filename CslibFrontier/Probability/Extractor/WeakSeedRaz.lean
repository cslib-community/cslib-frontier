/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryTrace
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
public import CslibFrontier.Foundations.FieldTheory.Finite.Trinomial
public import CslibFrontier.Probability.Extractor.TwoSource
public import Mathlib.RingTheory.Polynomial.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong weak-seed Raz two-source extractor and sharpness barriers

For a finite field `F` of order `q = 2 ^ ℓ` (`ℓ ≥ 1`), an injective encoding `P : Y → F[X]` of
bounded degree `< D`, and `ZMod 2`-linearly independent output multipliers `e : Fin r → F`, the
weak-seed Raz two-source extractor `weakSeedRaz P e : (F × F) → Y → (Fin r → ZMod 2)` maps
`((α, β), y) ↦ (Tr(e_j * β * P_y(α)))_{j=0}^{r-1}`, where `Tr = binaryTraceFn ℓ` is the Frobenius
trace `F → ZMod 2`.

This module formalizes both the strong extraction upper bound and the matching tightness barriers:

1. **Strong two-source extraction (`isStrongTwoSourceExtractor_weakSeedRaz`):** For `m₂ = 2 * ℓ`,
   `δ ∈ (0, 1 / 2)`, `Y = Fin n → ZMod 2`, `deg(P_y) < ⌈n / ℓ⌉`, every independent pair
   `(X₁, X₂)` with `H∞(X₁) ≥ (1 / 2 + δ) * m₂` and `H∞(X₂) ≥ k₂ ≥ m₂` satisfies
   `dist (X₁, Raz(X₁, X₂)) (X₁, U_r) ≤ (1 / 2) * √(n + 1) * 2 ^ ((r - δ * m₂) / 2)`.
   In particular, when `m₂ ≥ (4 / δ) * log₂(n + 1)` and `r = ⌊(δ / 4) * m₂⌋`, we have
   `1 ≤ r ≤ ℓ` and error `≤ (1 / 2) * 2 ^ (-(δ / 4) * m₂)`.
2. **Subspace-orthogonality counterexample (`weakSeedRaz_subspace_counterexample`):** Whenever
   `{P_y}` contains all constant polynomials `F ⊆ F[X]` (automatic when `ℓ ∣ n`), for every
   `k₂ ≤ ⌊(1 - 2 * δ) * ℓ⌋` there exist flat independent sources `p₁, p₂` with
   `H∞(p₁) = ℓ + ⌈2 * δ * ℓ⌉ ≥ (1 / 2 + δ) * m₂` and `H∞(p₂) = ⌊(1 - 2 * δ) * ℓ⌋ ≥ k₂` such
   that coordinate `0` of `weakSeedRaz` is identically `0` on the support and the statistical
   distance is `≥ 1 / 2` (with exact equality `1 / 2` when `r = 1`).
3. **Error-exponent sharpness (`weakSeedRaz_error_exponent_sharpness`):** Without any
   constant-polynomial assumption, there exists a flat source `p₁` with
   `H∞(p₁) = ℓ + ⌈2 * δ * ℓ⌉ ≥ (1 / 2 + δ) * m₂` such that for *every* independent source `p₂`,
   `dist ≥ (1 - 2 ^ (-r)) * 2 ^ (-⌈2 * δ * ℓ⌉) > (1 / 4) * 2 ^ (-δ * m₂)`.

Both the upper bound and the barriers hook directly into
`Cslib.Probability.IsStrongTwoSourceExtractor` and `Cslib.Probability.IsTwoSourceExtractor`.
Explicit field witnesses use `Cslib.BinaryField` and `Cslib.TrinomialField`.

## Main definitions

* `Cslib.Probability.weakSeedRaz`: `(F × F) → Y → (Fin r → ZMod 2)`.
* `Cslib.Probability.weakSeedRazFlip`: argument-flipped map `Y → (F × F) → (Fin r → ZMod 2)`.

## Main results

* `Cslib.Probability.avg_sq_bias_weakSeedRaz_le`: mean-squared Walsh–Hadamard bias bound.
* `Cslib.Probability.dist_weakSeedRaz_sq_le`: general finite-`Y` strong squared distance bound.
* `Cslib.Probability.isStrongTwoSourceExtractor_weakSeedRaz`: strong extraction bound on
  `Fin n → ZMod 2`.
* `Cslib.Probability.isStrongTwoSourceExtractor_weakSeedRaz_exp`: exponential-error bound for
  `r = ⌊(δ / 4) * m₂⌋`.
* `Cslib.Probability.weakSeedRaz_subspace_counterexample`: `d_TV ≥ 1 / 2` orthogonality barrier.
* `Cslib.Probability.weakSeedRaz_error_exponent_sharpness`: unconditional `> (1/4) * 2^(-δ m₂)`
  error-exponent sharpness bound.
* `Cslib.Probability.exists_const_of_dvd`: automatic constant-polynomial coverage when `ℓ ∣ n`.
-/

@[expose] public section

namespace Cslib.Probability

open Cslib.FieldTheory Cslib.Probability.PMF Finset Polynomial

/-! ### Definition of the weak-seed Raz two-source extractor -/

/-- The weak-seed Raz two-source extractor over a binary field `F` of degree `ℓ`:
`weakSeedRaz ℓ P e (α, β) y j := Tr(e j * β * P_y(α))`. -/
noncomputable def weakSeedRaz {F Y : Type*} [Semiring F] (ℓ : ℕ) {r : ℕ}
    (P : Y → F[X]) (e : Fin r → F) (u : F × F) (y : Y) : Fin r → ZMod 2 :=
  fun j => binaryTraceFn ℓ (e j * u.snd * (P y).eval u.fst)

/-- Argument-flipped `weakSeedRaz` matching `IsStrongTwoSourceExtractor`, whose second argument
(`F × F`) is the revealed source. -/
noncomputable abbrev weakSeedRazFlip {F Y : Type*} [Semiring F] (ℓ : ℕ) {r : ℕ}
    (P : Y → F[X]) (e : Fin r → F) (y : Y) (u : F × F) : Fin r → ZMod 2 :=
  weakSeedRaz ℓ P e u y

/-- The `Fin r → ZMod 2` dot product with `weakSeedRaz` simplifies to a single trace call. -/
theorem dot_weakSeedRaz {F Y : Type*} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    {ℓ r : ℕ} (hcard : Fintype.card F = 2 ^ ℓ) (P : Y → F[X]) (e : Fin r → F)
    (lam : Fin r → ZMod 2) (u : F × F) (y : Y) :
    ∑ j : Fin r, lam j * weakSeedRaz ℓ P e u y j =
      binaryTraceFn ℓ ((∑ j : Fin r, lam j • e j) * u.snd * (P y).eval u.fst) := by
  have hlin : (binaryTrace hcard) ((∑ j : Fin r, lam j • e j) * u.snd * (P y).eval u.fst) =
      ∑ j : Fin r, lam j * binaryTrace hcard (e j * u.snd * (P y).eval u.fst) := by
    rw [Finset.sum_mul, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, smul_mul_assoc, map_smul, smul_eq_mul]
  simpa only [binaryTrace_apply, weakSeedRaz] using hlin.symm

/-! ### Collision-agreement bound for injective low-degree encodings -/

/-- Number of points `α ∈ F` where two distinct polynomials of `natDegree < D` agree is `< D`. -/
private theorem card_eval_eq_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p₁ p₂ : F[X]} (hne : p₁ ≠ p₂) {D : ℕ} (h₁ : p₁.natDegree < D) (h₂ : p₂.natDegree < D) :
    (Finset.univ.filter fun α : F => p₁.eval α = p₂.eval α).card ≤ D - 1 := by
  have hsub_ne : p₁ - p₂ ≠ 0 := sub_ne_zero.mpr hne
  have hsub_deg : (p₁ - p₂).natDegree ≤ D - 1 := by
    refine (Polynomial.natDegree_sub_le p₁ p₂).trans ?_
    exact max_le (Nat.le_sub_one_of_lt h₁) (Nat.le_sub_one_of_lt h₂)
  have hsub : (Finset.univ.filter fun α : F => p₁.eval α = p₂.eval α) ⊆
      (p₁ - p₂).roots.toFinset := by
    intro α hα
    rw [Finset.mem_filter] at hα
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot,
      Polynomial.eval_sub, hα.right, sub_self]
  exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans hsub_deg))

/-- Averaged over uniform `α ∈ F` and independent `y₁, y₂ ~ p₂`, the agreement sum is bounded by
`|F| * ∑ y, p₂(y)² + (D - 1)`. -/
private theorem sum_eval_eq_le {F Y : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype Y] (P : Y → F[X]) (hP : Function.Injective P) {D : ℕ}
    (hdeg : ∀ y, (P y).natDegree < D) (p₂ : PMF Y) :
    (∑ α : F, ∑ y₁ : Y, ∑ y₂ : Y, (p₂ y₁).toReal * (p₂ y₂).toReal *
        if (P y₁).eval α = (P y₂).eval α then (1 : ℝ) else 0) ≤
      (Fintype.card F : ℝ) * (∑ y : Y, (p₂ y).toReal ^ 2) + (D - 1 : ℕ) := by
  classical
  have hswap : (∑ α : F, ∑ y₁ : Y, ∑ y₂ : Y, (p₂ y₁).toReal * (p₂ y₂).toReal *
        if (P y₁).eval α = (P y₂).eval α then (1 : ℝ) else 0) =
      ∑ y₁ : Y, ∑ y₂ : Y, (p₂ y₁).toReal * (p₂ y₂).toReal *
        ((Finset.univ.filter fun α : F => (P y₁).eval α = (P y₂).eval α).card : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    rw [← Finset.mul_sum]
    simp only [Finset.sum_boole]
  rw [hswap]
  have hbound (y₁ y₂ : Y) :
      (p₂ y₁).toReal * (p₂ y₂).toReal *
          ((Finset.univ.filter fun α : F => (P y₁).eval α = (P y₂).eval α).card : ℝ) ≤
        (if y₁ = y₂ then (Fintype.card F : ℝ) * (p₂ y₁).toReal ^ 2 else 0) +
          (p₂ y₁).toReal * (p₂ y₂).toReal * (D - 1 : ℕ) := by
    by_cases h : y₁ = y₂
    · subst h
      simp only [ite_true, Finset.filter_true, Finset.card_univ]
      have hnn : 0 ≤ (p₂ y₁).toReal * (p₂ y₁).toReal * ((D - 1 : ℕ) : ℝ) := by positivity
      linarith [show (p₂ y₁).toReal * (p₂ y₁).toReal * (Fintype.card F : ℝ) =
        (Fintype.card F : ℝ) * (p₂ y₁).toReal ^ 2 by ring]
    · simp only [h, ite_false, zero_add]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      exact_mod_cast card_eval_eq_le (hP.ne h) (hdeg y₁) (hdeg y₂)
  refine (Finset.sum_le_sum fun y₁ _ => Finset.sum_le_sum fun y₂ _ => hbound y₁ y₂).trans_eq ?_
  simp_rw [Finset.sum_add_distrib]
  have h1 : (∑ y₁ : Y, ∑ y₂ : Y,
      if y₁ = y₂ then (Fintype.card F : ℝ) * (p₂ y₁).toReal ^ 2 else 0) =
      (Fintype.card F : ℝ) * ∑ y : Y, (p₂ y).toReal ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y₁ _ => by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h2 : (∑ y₁ : Y, ∑ y₂ : Y, (p₂ y₁).toReal * (p₂ y₂).toReal * ((D - 1 : ℕ) : ℝ)) =
      ((D - 1 : ℕ) : ℝ) := by
    simp_rw [← Finset.sum_mul]
    rw [← Finset.sum_mul_sum, sum_toReal p₂, mul_one, one_mul]
  rw [h1, h2]

/-! ### Average squared bias bound (`L-003` core step) -/

/-- Exact evaluation of the uniform sum over `F × F` of the squared Walsh–Hadamard bias of
`weakSeedRaz` along any nonzero character `lam`. -/
private theorem sum_univ_sq_bias_weakSeedRaz {F Y : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] [Algebra (ZMod 2) F] [Fintype Y] {ℓ r : ℕ} (hcard : Fintype.card F = 2 ^ ℓ)
    (hℓ : 0 < ℓ) (P : Y → F[X]) (e : Fin r → F) (he : LinearIndependent (ZMod 2) e)
    (p₂ : PMF Y) {lam : Fin r → ZMod 2} (hlam : lam ≠ 0) :
    (∑ u : F × F, (∑ y : Y, (p₂ y).toReal *
        zmod2Sign (∑ j : Fin r, lam j * weakSeedRaz ℓ P e u y j)) ^ 2) =
      (Fintype.card F : ℝ) * ∑ α : F, ∑ y₁ : Y, ∑ y₂ : Y,
        (p₂ y₁).toReal * (p₂ y₂).toReal *
          if (P y₁).eval α = (P y₂).eval α then (1 : ℝ) else 0 := by
  let μ : F := ∑ j : Fin r, lam j • e j
  have hμ : μ ≠ 0 := by
    intro h0
    have hall : ∀ j ∈ (Finset.univ : Finset (Fin r)), lam j = 0 :=
      (linearIndependent_iff'.mp he) Finset.univ lam h0
    exact hlam (funext fun j => hall j (Finset.mem_univ j))
  have hterm (α β : F) :
      (∑ y : Y, (p₂ y).toReal * zmod2Sign (∑ j : Fin r, lam j * weakSeedRaz ℓ P e (α, β) y j)) ^ 2 =
        ∑ y₁ : Y, ∑ y₂ : Y, (p₂ y₁).toReal * (p₂ y₂).toReal *
          zmod2Sign (binaryTraceFn ℓ (μ * ((P y₁).eval α + (P y₂).eval α) * β)) := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
    rw [dot_weakSeedRaz hcard P e lam (α, β) y₁, dot_weakSeedRaz hcard P e lam (α, β) y₂]
    have hmul : (p₂ y₁).toReal * zmod2Sign (binaryTraceFn ℓ (μ * β * (P y₁).eval α)) *
        ((p₂ y₂).toReal * zmod2Sign (binaryTraceFn ℓ (μ * β * (P y₂).eval α))) =
        (p₂ y₁).toReal * (p₂ y₂).toReal *
          (zmod2Sign (binaryTraceFn ℓ (μ * β * (P y₁).eval α)) *
            zmod2Sign (binaryTraceFn ℓ (μ * β * (P y₂).eval α))) := by ring
    rw [hmul, ← zmod2Sign_add, ← binaryTraceFn_add hcard]
    congr 2; congr 1; ring
  rw [Fintype.sum_prod_type]
  simp_rw [hterm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  have hswap (y₁ : Y) :
      (∑ β : F, ∑ y₂ : Y, (p₂ y₁).toReal * (p₂ y₂).toReal *
          zmod2Sign (binaryTraceFn ℓ (μ * ((P y₁).eval α + (P y₂).eval α) * β))) =
        ∑ y₂ : Y, ∑ β : F, (p₂ y₁).toReal * (p₂ y₂).toReal *
          zmod2Sign (binaryTraceFn ℓ (μ * ((P y₁).eval α + (P y₂).eval α) * β)) :=
    Finset.sum_comm
  simp_rw [hswap, ← Finset.mul_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y₂ _ => ?_
  rw [sum_zmod2Sign_binaryTraceFn_mul hcard hℓ (μ * ((P y₁).eval α + (P y₂).eval α))]
  have heq : μ * ((P y₁).eval α + (P y₂).eval α) = 0 ↔ (P y₁).eval α = (P y₂).eval α := by
    rw [mul_eq_zero, or_iff_right hμ, CharTwo.add_eq_zero]
  by_cases h : (P y₁).eval α = (P y₂).eval α
  · have h' : μ * ((P y₁).eval α + (P y₂).eval α) = 0 := heq.mpr h
    rw [ite_eq_left h', ite_eq_left h, mul_one]; ring
  · have h' : μ * ((P y₁).eval α + (P y₂).eval α) ≠ 0 := fun hz => h (heq.mp hz)
    rw [ite_eq_right h', ite_eq_right h, mul_zero, mul_zero]

/-- **Mean-squared Walsh–Hadamard bias bound for `weakSeedRaz`**: for every nonzero character
`lam : Fin r → ZMod 2`, independent sources `p₁` (`H∞ ≥ k₁`) and `p₂` (`H∞ ≥ k₂`),
`𝔼_{u ~ p₁} [bias(u, lam)²] ≤ 2 ^ (-k₁) * (2 ^ ℓ * (2 ^ ℓ * 2 ^ (-k₂) + (D - 1)))`. -/
theorem avg_sq_bias_weakSeedRaz_le {F Y : Type*} [Field F] [Fintype F]
    [CharP F 2] [Algebra (ZMod 2) F] [Fintype Y] {ℓ r D : ℕ}
    (hcard : Fintype.card F = 2 ^ ℓ) (hℓ : 0 < ℓ) (P : Y → F[X]) (hP : Function.Injective P)
    (hdeg : ∀ y, (P y).natDegree < D) (e : Fin r → F) (he : LinearIndependent (ZMod 2) e)
    (p₁ : PMF (F × F)) (p₂ : PMF Y) {k₁ k₂ : ℝ}
    (hk₁ : k₁ ≤ minEntropy p₁) (hk₂ : k₂ ≤ minEntropy p₂)
    {lam : Fin r → ZMod 2} (hlam : lam ≠ 0) :
    (∑ u : F × F, (p₁ u).toReal * (∑ y : Y, (p₂ y).toReal *
        zmod2Sign (∑ j : Fin r, lam j * weakSeedRaz ℓ P e u y j)) ^ 2) ≤
      2 ^ (-k₁) * ((2 : ℝ) ^ ℓ * ((2 : ℝ) ^ ℓ * 2 ^ (-k₂) + (D - 1 : ℕ))) := by
  classical
  have hp₁ : ∀ u : F × F, (p₁ u).toReal ≤ 2 ^ (-k₁) := (le_minEntropy_iff p₁).mp hk₁
  have hcol : ∑ y : Y, (p₂ y).toReal ^ 2 ≤ 2 ^ (-k₂) := by
    rw [← collisionProbability_eq_sum]
    exact (collisionProbability_le_rpow_neg_minEntropy p₂).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hk₂))
  have hcardR : (Fintype.card F : ℝ) = (2 : ℝ) ^ ℓ := by
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
  calc
    (∑ u : F × F, (p₁ u).toReal * (∑ y : Y, (p₂ y).toReal *
        zmod2Sign (∑ j : Fin r, lam j * weakSeedRaz ℓ P e u y j)) ^ 2)
      ≤ ∑ u : F × F, 2 ^ (-k₁) * (∑ y : Y, (p₂ y).toReal *
          zmod2Sign (∑ j : Fin r, lam j * weakSeedRaz ℓ P e u y j)) ^ 2 :=
        Finset.sum_le_sum fun u _ =>
          mul_le_mul_of_nonneg_right (hp₁ u) (sq_nonneg _)
    _ = 2 ^ (-k₁) * ∑ u : F × F, (∑ y : Y, (p₂ y).toReal *
          zmod2Sign (∑ j : Fin r, lam j * weakSeedRaz ℓ P e u y j)) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ = 2 ^ (-k₁) * ((Fintype.card F : ℝ) * ∑ α : F, ∑ y₁ : Y, ∑ y₂ : Y,
          (p₂ y₁).toReal * (p₂ y₂).toReal *
            if (P y₁).eval α = (P y₂).eval α then (1 : ℝ) else 0) := by
        rw [sum_univ_sq_bias_weakSeedRaz hcard hℓ P e he p₂ hlam]
    _ ≤ 2 ^ (-k₁) * ((Fintype.card F : ℝ) *
          ((Fintype.card F : ℝ) * (∑ y : Y, (p₂ y).toReal ^ 2) + (D - 1 : ℕ))) := by
        gcongr
        exact sum_eval_eq_le P hP hdeg p₂
    _ ≤ 2 ^ (-k₁) * ((2 : ℝ) ^ ℓ * ((2 : ℝ) ^ ℓ * 2 ^ (-k₂) + (D - 1 : ℕ))) := by
        rw [hcardR]
        gcongr

/-! ### Strong weak-seed Raz two-source extractor (`CT_91 L-003`) -/

/-- General strong two-source extraction squared-distance bound for `weakSeedRaz` over arbitrary
finite `Y` with degree ceiling `< D`. -/
theorem dist_weakSeedRaz_sq_le {F Y : Type*} [Field F] [Fintype F]
    [CharP F 2] [Algebra (ZMod 2) F] [Finite Y] {ℓ r D : ℕ}
    (hcard : Fintype.card F = 2 ^ ℓ) (hℓ : 0 < ℓ) (P : Y → F[X]) (hP : Function.Injective P)
    (hdeg : ∀ y, (P y).natDegree < D) (e : Fin r → F) (he : LinearIndependent (ZMod 2) e)
    (p₁ : PMF (F × F)) (p₂ : PMF Y) {k₁ k₂ : ℝ}
    (hk₁ : k₁ ≤ minEntropy p₁) (hk₂ : k₂ ≤ minEntropy p₂) :
    (2 * dist (p₁.bind fun u => p₂.map fun y => (u, weakSeedRaz ℓ P e u y))
        (p₁.bind fun u => (uniformOfFintype (Fin r → ZMod 2)).map fun z => (u, z))) ^ 2 ≤
      ((2 : ℝ) ^ r - 1) *
        (2 ^ (-k₁) * ((2 : ℝ) ^ ℓ * ((2 : ℝ) ^ ℓ * 2 ^ (-k₂) + (D - 1 : ℕ)))) := by
  classical
  cases nonempty_fintype Y
  have hpair (u : F × F) :
      (p₂.map fun y => (u, weakSeedRaz ℓ P e u y)) =
        (p₂.map (weakSeedRaz ℓ P e u)).map (u, ·) := (PMF.map_comp _ _ _).symm
  simp_rw [hpair]
  have hjensen := dist_bind_pair_sq_le p₁ (fun u => p₂.map (weakSeedRaz ℓ P e u))
    (fun _ => uniformOfFintype (Fin r → ZMod 2))
  have hbias_map (u : F × F) (lam : Fin r → ZMod 2) :
      ∑ z : Fin r → ZMod 2, ((p₂.map (weakSeedRaz ℓ P e u)) z).toReal *
          zmod2Sign (∑ j : Fin r, lam j * z j) =
        ∑ y : Y, (p₂ y).toReal *
          zmod2Sign (∑ j : Fin r, lam j * weakSeedRaz ℓ P e u y j) := by
    simp_rw [map_apply_toReal, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hcard_erase : (((Finset.univ : Finset (Fin r → ZMod 2)).erase 0).card : ℝ) =
      (2 : ℝ) ^ r - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
    have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  calc
    (2 * dist (p₁.bind fun u => (p₂.map (weakSeedRaz ℓ P e u)).map (u, ·))
        (p₁.bind fun u => (uniformOfFintype (Fin r → ZMod 2)).map (u, ·))) ^ 2
      = 4 * dist (p₁.bind fun u => (p₂.map (weakSeedRaz ℓ P e u)).map (u, ·))
          (p₁.bind fun u => (uniformOfFintype (Fin r → ZMod 2)).map (u, ·)) ^ 2 := by ring
    _ ≤ 4 * ∑ u : F × F, (p₁ u).toReal *
          dist (p₂.map (weakSeedRaz ℓ P e u)) (uniformOfFintype (Fin r → ZMod 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left hjensen (by norm_num)
    _ = ∑ u : F × F, (p₁ u).toReal *
          (2 * dist (p₂.map (weakSeedRaz ℓ P e u)) (uniformOfFintype (Fin r → ZMod 2))) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by ring
    _ ≤ ∑ u : F × F, (p₁ u).toReal *
          ∑ lam ∈ (Finset.univ : Finset (Fin r → ZMod 2)).erase 0,
            (∑ y : Y, (p₂ y).toReal *
              zmod2Sign (∑ j : Fin r, lam j * weakSeedRaz ℓ P e u y j)) ^ 2 := by
        refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have h := dist_uniformOfFintype_zmod2_sq_le (p₂.map (weakSeedRaz ℓ P e u))
        simpa only [hbias_map u] using h
    _ = ∑ lam ∈ (Finset.univ : Finset (Fin r → ZMod 2)).erase 0,
          ∑ u : F × F, (p₁ u).toReal *
            (∑ y : Y, (p₂ y).toReal *
              zmod2Sign (∑ j : Fin r, lam j * weakSeedRaz ℓ P e u y j)) ^ 2 := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ ≤ ∑ _lam ∈ (Finset.univ : Finset (Fin r → ZMod 2)).erase 0,
          (2 ^ (-k₁) * ((2 : ℝ) ^ ℓ * ((2 : ℝ) ^ ℓ * 2 ^ (-k₂) + (D - 1 : ℕ)))) :=
        Finset.sum_le_sum fun lam hlam =>
          avg_sq_bias_weakSeedRaz_le hcard hℓ P hP hdeg e he p₁ p₂ hk₁ hk₂
            (Finset.ne_of_mem_erase hlam)
    _ = ((2 : ℝ) ^ r - 1) *
          (2 ^ (-k₁) * ((2 : ℝ) ^ ℓ * ((2 : ℝ) ^ ℓ * 2 ^ (-k₂) + (D - 1 : ℕ)))) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard_erase]

/-- Ceiling integer bound: `⌈n / ℓ⌉ - 1 ≤ n` for all `ℓ ≥ 1`. -/
private theorem ceil_div_sub_one_le (n ℓ : ℕ) (hℓ : 0 < ℓ) :
    Nat.ceil ((n : ℝ) / (ℓ : ℝ)) - 1 ≤ n := by
  have hdiv : (n : ℝ) / (ℓ : ℝ) ≤ n := div_le_self (Nat.cast_nonneg n) (by exact_mod_cast hℓ)
  have hceil : Nat.ceil ((n : ℝ) / (ℓ : ℝ)) ≤ n := Nat.ceil_le.mpr hdiv
  exact le_trans (Nat.sub_le _ 1) hceil

/-- **Strong weak-seed Raz two-source extractor (`CT_91 L-003`).**
For any finite field `F` of order `q = 2 ^ ℓ` (`ℓ ≥ 1`), `m₂ := 2 * ℓ`, real `δ`, `r : ℕ`,
`ZMod 2`-linearly independent `e : Fin r → F`, and injective encoding `P : (Fin n → ZMod 2) → F[X]`
of degree `< ⌈n / ℓ⌉`, `weakSeedRazFlip ℓ P e` is a strong
`(k₂, (1/2 + δ) * m₂, (1/2) * √(n + 1) * 2 ^ ((r - δ * m₂) / 2))`-two-source extractor for
every `k₂ ≥ m₂`. -/
theorem isStrongTwoSourceExtractor_weakSeedRaz {F : Type*} [Field F] [Fintype F]
    [CharP F 2] [Algebra (ZMod 2) F] {n ℓ r : ℕ}
    (hcard : Fintype.card F = 2 ^ ℓ) (hℓ : 0 < ℓ)
    (P : (Fin n → ZMod 2) → F[X]) (hP : Function.Injective P)
    (hdeg : ∀ y, (P y).natDegree < Nat.ceil ((n : ℝ) / (ℓ : ℝ)))
    (e : Fin r → F) (he : LinearIndependent (ZMod 2) e)
    (δ k₂ : ℝ) (hk₂ : (2 * ℓ : ℝ) ≤ k₂) :
    IsStrongTwoSourceExtractor (weakSeedRazFlip ℓ P e) k₂ ((1 / 2 + δ) * (2 * ℓ : ℝ))
      (1 / 2 * Real.sqrt ((n : ℝ) + 1) * 2 ^ (((r : ℝ) - δ * (2 * ℓ : ℝ)) / 2)) := by
  intro p₂ p₁ hp₂ hp₁
  set m₂ : ℝ := (2 * ℓ : ℝ)
  set D : ℕ := Nat.ceil ((n : ℝ) / (ℓ : ℝ))
  have hbase := dist_weakSeedRaz_sq_le hcard hℓ P hP hdeg e he p₁ p₂ hp₁ hp₂
  have hstep1 : (2 : ℝ) ^ ℓ * 2 ^ (-k₂) ≤ 1 := by
    have hk2' : (ℓ : ℝ) ≤ k₂ := by linarith [Nat.cast_nonneg (α := ℝ) ℓ]
    calc (2 : ℝ) ^ ℓ * 2 ^ (-k₂)
        = (2 : ℝ) ^ (ℓ : ℝ) * 2 ^ (-k₂) := by rw [Real.rpow_natCast]
      _ = 2 ^ ((ℓ : ℝ) - k₂) := by rw [← Real.rpow_add two_pos, sub_eq_add_neg]
      _ ≤ 2 ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 1 := Real.rpow_zero 2
  have hD : ((D - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast ceil_div_sub_one_le n ℓ hℓ
  have hinner : (2 : ℝ) ^ ℓ * ((2 : ℝ) ^ ℓ * 2 ^ (-k₂) + (D - 1 : ℕ)) ≤
      (2 : ℝ) ^ ℓ * ((n : ℝ) + 1) := by
    refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hpow_mul : (2 : ℝ) ^ r * (2 ^ (-((1 / 2 + δ) * m₂)) * (2 : ℝ) ^ ℓ) =
      2 ^ ((r : ℝ) - δ * m₂) := by
    rw [← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_natCast (2 : ℝ) ℓ,
      ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 1; simp only [m₂]; ring
  have hsq : (2 * dist (p₁.bind fun u => p₂.map fun y => (u, weakSeedRazFlip ℓ P e y u))
      (p₁.bind fun u => (uniformOfFintype (Fin r → ZMod 2)).map fun z => (u, z))) ^ 2 ≤
      (Real.sqrt ((n : ℝ) + 1) * 2 ^ (((r : ℝ) - δ * m₂) / 2)) ^ 2 := by
    have hnn1 : 0 ≤ (2 : ℝ) ^ r - 1 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      linarith
    calc _ ≤ ((2 : ℝ) ^ r - 1) * (2 ^ (-((1 / 2 + δ) * m₂)) *
                ((2 : ℝ) ^ ℓ * ((2 : ℝ) ^ ℓ * 2 ^ (-k₂) + (D - 1 : ℕ)))) := hbase
      _ ≤ (2 : ℝ) ^ r * (2 ^ (-((1 / 2 + δ) * m₂)) * ((2 : ℝ) ^ ℓ * ((n : ℝ) + 1))) :=
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinner (by positivity))
              hnn1).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = ((n : ℝ) + 1) * ((2 : ℝ) ^ r * (2 ^ (-((1 / 2 + δ) * m₂)) * (2 : ℝ) ^ ℓ)) := by ring
      _ = ((n : ℝ) + 1) * 2 ^ ((r : ℝ) - δ * m₂) := by rw [hpow_mul]
      _ = (Real.sqrt ((n : ℝ) + 1) * 2 ^ (((r : ℝ) - δ * m₂) / 2)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast _ 2,
              ← Real.rpow_mul zero_le_two]
            congr 2; push_cast; ring
  have hle := (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  linarith

/-- Non-strong corollary via `IsStrongTwoSourceExtractor.isTwoSourceExtractor`. -/
theorem isTwoSourceExtractor_weakSeedRaz {F : Type*} [Field F] [Fintype F]
    [CharP F 2] [Algebra (ZMod 2) F] {n ℓ r : ℕ}
    (hcard : Fintype.card F = 2 ^ ℓ) (hℓ : 0 < ℓ)
    (P : (Fin n → ZMod 2) → F[X]) (hP : Function.Injective P)
    (hdeg : ∀ y, (P y).natDegree < Nat.ceil ((n : ℝ) / (ℓ : ℝ)))
    (e : Fin r → F) (he : LinearIndependent (ZMod 2) e)
    (δ k₂ : ℝ) (hk₂ : (2 * ℓ : ℝ) ≤ k₂) :
    IsTwoSourceExtractor (weakSeedRazFlip ℓ P e) k₂ ((1 / 2 + δ) * (2 * ℓ : ℝ))
      (1 / 2 * Real.sqrt ((n : ℝ) + 1) * 2 ^ (((r : ℝ) - δ * (2 * ℓ : ℝ)) / 2)) :=
  (isStrongTwoSourceExtractor_weakSeedRaz hcard hℓ P hP hdeg e he δ k₂ hk₂).isTwoSourceExtractor

/-- Parameter range check for the exponential-error specialization `r := ⌊(δ / 4) * (2 * ℓ)⌋`. -/
theorem weakSeedRaz_outputLen_bounds {n ℓ : ℕ} (hn : 2 ≤ n) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hm₂ : (4 / δ) * Real.logb 2 ((n : ℝ) + 1) ≤ (2 * ℓ : ℝ)) :
    1 ≤ Nat.floor (δ / 4 * (2 * ℓ : ℝ)) ∧ Nat.floor (δ / 4 * (2 * ℓ : ℝ)) ≤ ℓ := by
  have hlog : 1 < Real.logb 2 ((n : ℝ) + 1) := by
    have h2n : (2 : ℝ) < (n : ℝ) + 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hlt := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) h2n
    simpa only [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hlt
  have hge1 : 1 ≤ δ / 4 * (2 * ℓ : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hm₂ (by positivity : 0 ≤ δ / 4)
    have hc : δ / 4 * (4 / δ * Real.logb 2 ((n : ℝ) + 1)) = Real.logb 2 ((n : ℝ) + 1) := by
      field_simp [hδ0.ne']
    linarith
  have hle : δ / 4 * (2 * ℓ : ℝ) ≤ (ℓ : ℝ) := by
    have hℓnn : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
    nlinarith
  refine ⟨Nat.le_floor (by exact_mod_cast hge1), ?_⟩
  have hfl : (Nat.floor (δ / 4 * (2 * ℓ : ℝ)) : ℝ) ≤ (ℓ : ℝ) :=
    (Nat.floor_le (by positivity)).trans hle
  exact_mod_cast hfl

/-- **Exponential-error specialization (`CT_91 L-003` corollary):** when
`m₂ = 2 * ℓ ≥ (4 / δ) * log₂(n + 1)` and `r = ⌊(δ / 4) * m₂⌋`, `weakSeedRazFlip` extracts `r` bits
with statistical distance at most `(1 / 2) * 2 ^ (-(δ / 4) * m₂)`. -/
theorem isStrongTwoSourceExtractor_weakSeedRaz_exp {F : Type*} [Field F] [Fintype F]
    [CharP F 2] [Algebra (ZMod 2) F] {n ℓ : ℕ}
    (hcard : Fintype.card F = 2 ^ ℓ) (hℓ : 0 < ℓ)
    (δ k₂ : ℝ) (hδ0 : 0 < δ) (hm₂ : (4 / δ) * Real.logb 2 ((n : ℝ) + 1) ≤ (2 * ℓ : ℝ))
    (hk₂ : (2 * ℓ : ℝ) ≤ k₂)
    (P : (Fin n → ZMod 2) → F[X]) (hP : Function.Injective P)
    (hdeg : ∀ y, (P y).natDegree < Nat.ceil ((n : ℝ) / (ℓ : ℝ)))
    (e : Fin (Nat.floor (δ / 4 * (2 * ℓ : ℝ))) → F) (he : LinearIndependent (ZMod 2) e) :
    IsStrongTwoSourceExtractor (weakSeedRazFlip ℓ P e) k₂ ((1 / 2 + δ) * (2 * ℓ : ℝ))
      (1 / 2 * 2 ^ (-(δ / 4) * (2 * ℓ : ℝ))) := by
  let r := Nat.floor (δ / 4 * (2 * ℓ : ℝ))
  have hr_le : (r : ℝ) ≤ δ / 4 * (2 * ℓ : ℝ) := Nat.floor_le (by positivity)
  have hlog : Real.logb 2 ((n : ℝ) + 1) ≤ δ / 4 * (2 * ℓ : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hm₂ (by positivity : 0 ≤ δ / 4)
    have hc : δ / 4 * (4 / δ * Real.logb 2 ((n : ℝ) + 1)) = Real.logb 2 ((n : ℝ) + 1) := by
      field_simp [hδ0.ne']
    linarith
  have hsqrt : Real.sqrt ((n : ℝ) + 1) = 2 ^ (Real.logb 2 ((n : ℝ) + 1) / 2) := by
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [Real.sqrt_eq_rpow]
    conv_lhs =>
      rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hn1]
    rw [← Real.rpow_mul zero_le_two]
    congr 1; ring
  have hε : 1 / 2 * Real.sqrt ((n : ℝ) + 1) *
      2 ^ (((r : ℝ) - δ * (2 * ℓ : ℝ)) / 2) ≤ 1 / 2 * 2 ^ (-(δ / 4) * (2 * ℓ : ℝ)) := by
    rw [hsqrt, mul_assoc, ← Real.rpow_add two_pos]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) (by norm_num)
  exact (isStrongTwoSourceExtractor_weakSeedRaz hcard hℓ P hP hdeg e he δ k₂ hk₂).mono
    le_rfl le_rfl hε

/-! ### Explicit existence of polynomial encodings and basis vectors -/

/-- The equivalence between coefficient vectors `Fin D → F` and polynomials of degree `< D`. -/
private noncomputable def polyLtDegreeEquiv (F : Type*) [Field F] (D : ℕ) :
    (Fin D → F) ≃ {f : F[X] // f = 0 ∨ f.natDegree < D} where
  toFun c := ⟨∑ i : Fin D, Polynomial.C (c i) * X ^ i.val, by
    by_cases h : ∑ i : Fin D, Polynomial.C (c i) * X ^ i.val = 0
    · exact Or.inl h
    · right
      rcases Nat.eq_zero_or_pos D with rfl | hD
      · exfalso; exact h (by simp)
      · refine lt_of_le_of_lt (b := D - 1)
          (Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_)
          (Nat.sub_lt hD Nat.zero_lt_one)
        exact (Polynomial.natDegree_C_mul_X_pow_le (c i) i.val).trans
          (Nat.le_sub_one_of_lt i.isLt)⟩
  invFun f i := f.val.coeff i.val
  left_inv c := by
    ext i
    change (Polynomial.lcoeff F i.val) (∑ j : Fin D, Polynomial.C (c j) * X ^ j.val) = c i
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i]
    · simp only [ite_true]
    · intro j _ hj; simp only [Fin.val_ne_of_ne hj.symm, ite_false]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  right_inv f := by
    ext k
    change (Polynomial.lcoeff F k)
      (∑ i : Fin D, Polynomial.C (f.val.coeff i.val) * X ^ i.val) = f.val.coeff k
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k < D
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp only [ite_true]
      · intro j _ hj; simp only [show k ≠ j.val from fun h => hj (Fin.ext h.symm), ite_false]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hsum0 : ∑ i : Fin D, (if k = i.val then f.val.coeff i.val else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have hne : k ≠ i.val := fun h => hk (h ▸ i.isLt)
          simp only [hne, ite_false]
      rw [hsum0]
      rcases f.property with hf | hf
      · rw [hf, Polynomial.coeff_zero]
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_lt_of_le hf (not_lt.mp hk))).symm

/-- When `ℓ ∣ n` and `n ≥ 1`, any injective map `P : (Fin n → ZMod 2) → F[X]` with
`∀ y, (P y).natDegree < n / ℓ` hits *every* constant polynomial `C c`. -/
theorem exists_const_of_dvd {F : Type*} [Field F] [Fintype F] {n ℓ : ℕ}
    (hcard : Fintype.card F = 2 ^ ℓ) (hdvd : ℓ ∣ n) (hn : 0 < n) (hℓ : 0 < ℓ)
    (P : (Fin n → ZMod 2) → F[X]) (hP : Function.Injective P)
    (hdeg : ∀ y, (P y).natDegree < n / ℓ) (c : F) :
    ∃ y : Fin n → ZMod 2, P y = Polynomial.C c := by
  have : Fintype {f : F[X] // f = 0 ∨ f.natDegree < n / ℓ} :=
    Fintype.ofEquiv (Fin (n / ℓ) → F) (polyLtDegreeEquiv F (n / ℓ))
  let g : (Fin n → ZMod 2) → {f : F[X] // f = 0 ∨ f.natDegree < n / ℓ} :=
    fun y => ⟨P y, Or.inr (hdeg y)⟩
  have hginj : Function.Injective g := fun _ _ h => hP (congrArg Subtype.val h)
  have hcards : Fintype.card (Fin n → ZMod 2) =
      Fintype.card {f : F[X] // f = 0 ∨ f.natDegree < n / ℓ} := by
    rw [← Fintype.card_congr (polyLtDegreeEquiv F (n / ℓ)), Fintype.card_fun, Fintype.card_fin,
      ZMod.card, Fintype.card_fun, Fintype.card_fin, hcard, ← pow_mul, Nat.mul_div_cancel' hdvd]
  have hsurj : Function.Surjective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, hcards⟩ |>.right
  have hq : 0 < n / ℓ := Nat.div_pos (Nat.le_of_dvd hn hdvd) hℓ
  obtain ⟨y, hy⟩ := hsurj ⟨Polynomial.C c, Or.inr (by simp [hq])⟩
  exact ⟨y, congrArg Subtype.val hy⟩

/-- Every finite field `F` of size `2 ^ ℓ` admits `ZMod 2`-linearly independent multipliers
`e : Fin r → F` for `r ≤ ℓ` and an injective polynomial encoding `P : (Fin n → ZMod 2) → F[X]`
with `natDegree < ⌈n / ℓ⌉` (for `n ≥ 1`). -/
theorem exists_weakSeedRaz_params {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {n ℓ r : ℕ} (hcard : Fintype.card F = 2 ^ ℓ) (hn : 0 < n) (hℓ : 0 < ℓ) (hr : r ≤ ℓ) :
    (∃ e : Fin r → F, LinearIndependent (ZMod 2) e) ∧
    (∃ P : (Fin n → ZMod 2) → F[X], Function.Injective P ∧
      ∀ y, (P y).natDegree < Nat.ceil ((n : ℝ) / (ℓ : ℝ))) := by
  let b := Module.finBasisOfFinrankEq (ZMod 2) F (finrank_zmod2_eq hcard)
  refine ⟨⟨fun j => b (Fin.castLE hr j),
    b.linearIndependent.comp _ (Fin.castLE_injective hr)⟩, ?_⟩
  set D := Nat.ceil ((n : ℝ) / (ℓ : ℝ))
  have hDpos : 0 < D := Nat.ceil_pos.mpr (by positivity)
  have hle : n ≤ ℓ * D := by
    have hc : (n : ℝ) / (ℓ : ℝ) ≤ (D : ℝ) := Nat.le_ceil _
    have hℓr : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
    exact_mod_cast (div_le_iff₀' hℓr).mp hc
  have : Fintype {f : F[X] // f = 0 ∨ f.natDegree < D} :=
    Fintype.ofEquiv (Fin D → F) (polyLtDegreeEquiv F D)
  have hcard_le : Fintype.card (Fin n → ZMod 2) ≤
      Fintype.card {f : F[X] // f = 0 ∨ f.natDegree < D} := by
    rw [← Fintype.card_congr (polyLtDegreeEquiv F D), Fintype.card_fun, Fintype.card_fin,
      ZMod.card, Fintype.card_fun, Fintype.card_fin, hcard, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hle
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le hcard_le
  refine ⟨fun y => (φ y).val, fun _ _ h => φ.injective (Subtype.ext h), fun y => ?_⟩
  dsimp only
  rcases (φ y).property with h0 | hlt
  · rw [h0, Polynomial.natDegree_zero]; exact hDpos
  · exact hlt

/-! ### Subspace-orthogonality and error-exponent sharpness barriers (`CT_91 L-007`) -/

/-- Exact uniform probability mass that coordinate `0` of a random string equals `0` is `1 / 2`. -/
private theorem uniform_first_zero_mass {r : ℕ} (hr : 0 < r) :
    ((uniformOfFintype (Fin r → ZMod 2)).toOuterMeasure
      {z : Fin r → ZMod 2 | z ⟨0, hr⟩ = 0}).toReal = 1 / 2 := by
  classical
  rw [toOuterMeasure_uniformOfFintype_toReal]
  let e : (Fin (r - 1) → ZMod 2) ≃ {z : Fin r → ZMod 2 // z ⟨0, hr⟩ = 0} :=
    { toFun := fun w => ⟨fun j => if h : j.val = 0 then 0 else w ⟨j.val - 1, by omega⟩, by simp⟩
      invFun := fun z j => z.val ⟨j.val + 1, by omega⟩
      left_inv := fun w => by ext j; simp
      right_inv := fun z => by
        ext j
        by_cases h : j.val = 0
        · have hj : j = ⟨0, hr⟩ := Fin.ext h
          subst hj; simp [z.property]
        · simp [h, show j.val - 1 + 1 = j.val by omega] }
  have hcard_flt : (Finset.univ.filter fun z : Fin r → ZMod 2 => z ⟨0, hr⟩ = 0).card =
      2 ^ (r - 1) := by
    rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
      ZMod.card]
  have hmem : (Finset.univ.filter fun z : Fin r → ZMod 2 =>
      z ∈ {w : Fin r → ZMod 2 | w ⟨0, hr⟩ = 0}) =
      Finset.univ.filter fun z : Fin r → ZMod 2 => z ⟨0, hr⟩ = 0 := rfl
  rw [hmem, hcard_flt, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hrpow : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (r - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hr]
  push_cast
  rw [hrpow]
  field_simp

/-- Flat distribution `uniformOfFinset (univ ×ˢ V)` has min-entropy `ℓ + finrank V`. -/
private theorem minEntropy_univ_prod_subspace {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {ℓ : ℕ} (hcard : Fintype.card F = 2 ^ ℓ)
    (V : Submodule (ZMod 2) F) :
    ∃ (S₁ : Finset (F × F)) (hS₁ : S₁.Nonempty),
      (∀ u, u ∈ S₁ ↔ u.snd ∈ V) ∧
      minEntropy (uniformOfFinset S₁ hS₁) = (ℓ : ℝ) + Module.finrank (ZMod 2) V := by
  classical
  let Vfin : Finset F := Finset.univ.filter (· ∈ V)
  let S₁ : Finset (F × F) := (Finset.univ : Finset F) ×ˢ Vfin
  have hS₁ : S₁.Nonempty := ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_univ _, by simp [Vfin]⟩⟩
  refine ⟨S₁, hS₁, fun u => by simp [S₁, Vfin], ?_⟩
  rw [minEntropy_uniformOfFinset S₁ hS₁, Finset.card_product, Finset.card_univ, hcard]
  have hVcard : Vfin.card = 2 ^ Module.finrank (ZMod 2) V := by
    rw [← Fintype.card_subtype, card_submodule_zmod2 V]
  rw [hVcard, ← pow_add, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_add]

/-- Ceiling-to-floor identity: `ℓ - ⌈2 * δ * ℓ⌉ = ⌊(1 - 2 * δ) * ℓ⌋` for `δ ∈ (0, 1 / 2)`. -/
private theorem sub_ceil_eq_floor {ℓ : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (ℓ - Nat.ceil (2 * δ * ℓ) : ℕ) = Nat.floor ((1 - 2 * δ) * ℓ) ∧
    Nat.ceil (2 * δ * ℓ) ≤ ℓ := by
  have hle : 2 * δ * (ℓ : ℝ) ≤ (ℓ : ℝ) := by
    have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ; nlinarith
  have hceil_le : Nat.ceil (2 * δ * (ℓ : ℝ)) ≤ ℓ := Nat.ceil_le.mpr hle
  refine ⟨le_antisymm ?_ ?_, hceil_le⟩
  · refine Nat.le_floor ?_
    have hc : 2 * δ * (ℓ : ℝ) ≤ Nat.ceil (2 * δ * (ℓ : ℝ)) := Nat.le_ceil _
    rw [Nat.cast_sub hceil_le]; linarith
  · by_contra hlt
    have hfl_le_ℓ : Nat.floor ((1 - 2 * δ) * (ℓ : ℝ)) ≤ ℓ := by
      have h : (Nat.floor ((1 - 2 * δ) * (ℓ : ℝ)) : ℝ) ≤ (ℓ : ℝ) :=
        (Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg ℓ))).trans
          (by nlinarith [Nat.cast_nonneg (α := ℝ) ℓ])
      exact_mod_cast h
    have hf_le : (Nat.floor ((1 - 2 * δ) * (ℓ : ℝ)) : ℝ) ≤ (1 - 2 * δ) * (ℓ : ℝ) :=
      Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg ℓ))
    have hc_le : Nat.ceil (2 * δ * (ℓ : ℝ)) ≤ ℓ - Nat.floor ((1 - 2 * δ) * (ℓ : ℝ)) :=
      Nat.ceil_le.mpr (by rw [Nat.cast_sub hfl_le_ℓ]; linarith)
    omega

/-- Helper: when coordinate `0` of `f u y` is always `0` on `S₁ × S₂`, the joint distribution
is at statistical distance `≥ 1 / 2` from `(p₁, U_r)`. -/
private theorem dist_pair_ge_half_of_first_zero {U Y : Type*} [Fintype U] [Finite Y]
    {r : ℕ} (hr : 0 < r) (f : U → Y → (Fin r → ZMod 2))
    (S₁ : Finset U) (hS₁ : S₁.Nonempty) (S₂ : Finset Y) (hS₂ : S₂.Nonempty)
    (hf0 : ∀ u ∈ S₁, ∀ y ∈ S₂, f u y ⟨0, hr⟩ = 0) :
    1 / 2 ≤ dist ((uniformOfFinset S₁ hS₁).bind fun u =>
        (uniformOfFinset S₂ hS₂).map fun y => (u, f u y))
      ((uniformOfFinset S₁ hS₁).bind fun u =>
        (uniformOfFintype (Fin r → ZMod 2)).map fun z => (u, z)) := by
  classical
  cases nonempty_fintype Y
  let E : Set (U × (Fin r → ZMod 2)) := {p | p.snd ⟨0, hr⟩ = 0}
  let P_j := (uniformOfFinset S₁ hS₁).bind fun u =>
    (uniformOfFinset S₂ hS₂).map fun y => (u, f u y)
  let Q_j := (uniformOfFinset S₁ hS₁).bind fun u =>
    (uniformOfFintype (Fin r → ZMod 2)).map fun z => (u, z)
  have hPE : (P_j.toOuterMeasure E).toReal = 1 := by
    rw [toOuterMeasure_apply_toReal]
    trans ∑ p : U × (Fin r → ZMod 2), (P_j p).toReal
    · refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : p ∈ E
      · simp only [hp, ite_true]
      · have hz : P_j p = 0 := by
          rw [PMF.apply_eq_zero_iff]; intro hm
          rw [PMF.mem_support_bind_iff] at hm; obtain ⟨u, hu, hmu⟩ := hm
          rw [PMF.mem_support_map_iff] at hmu; obtain ⟨y, hy, hpy⟩ := hmu
          subst hpy
          exact hp (hf0 u ((mem_support_uniformOfFinset_iff hS₁ u).mp hu)
            y ((mem_support_uniformOfFinset_iff hS₂ y).mp hy))
        simp only [hp, ite_false, hz, ENNReal.toReal_zero]
    · exact sum_toReal P_j
  have hQE : (Q_j.toOuterMeasure E).toReal = 1 / 2 := by
    rw [toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
    trans ∑ u : U, ((uniformOfFinset S₁ hS₁) u).toReal * (1 / 2)
    · refine Finset.sum_congr rfl fun u _ => ?_
      have hmass (z : Fin r → ZMod 2) : (Q_j (u, z)).toReal =
          ((uniformOfFinset S₁ hS₁) u).toReal * ((uniformOfFintype (Fin r → ZMod 2)) z).toReal := by
        rw [show Q_j (u, z) = (uniformOfFinset S₁ hS₁) u * (uniformOfFintype (Fin r → ZMod 2)) z
          from bind_map_prodMk_apply _ _ (u, z), ENNReal.toReal_mul]
      have hu := uniform_first_zero_mass hr
      rw [toOuterMeasure_apply_toReal] at hu
      rw [← hu, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases h : z ⟨0, hr⟩ = 0
      · have h1 : (u, z) ∈ E := h
        have h2 : z ∈ ({w : Fin r → ZMod 2 | w ⟨0, hr⟩ = 0} : Set _) := h
        simp only [h1, h2, ite_true, hmass z]
      · have h1 : (u, z) ∉ E := h
        have h2 : z ∉ ({w : Fin r → ZMod 2 | w ⟨0, hr⟩ = 0} : Set _) := h
        simp only [h1, h2, ite_false, mul_zero]
    · rw [← Finset.sum_mul, sum_toReal, one_mul]
  have hgap := abs_toOuterMeasure_toReal_sub_le_dist P_j Q_j E
  rw [hPE, hQE] at hgap
  exact le_trans (by norm_num) hgap

/-- Helper: when `r = 1` and `f u y = 0` on `S₁ × S₂`, statistical distance equals `1 / 2`. -/
private theorem dist_pair_eq_half_of_r_one {U Y : Type*} [Fintype U] [Finite Y]
    (f : U → Y → (Fin 1 → ZMod 2)) (S₁ : Finset U) (hS₁ : S₁.Nonempty)
    (S₂ : Finset Y) (hS₂ : S₂.Nonempty)
    (hf0 : ∀ u ∈ S₁, ∀ y ∈ S₂, f u y 0 = 0) :
    dist ((uniformOfFinset S₁ hS₁).bind fun u =>
        (uniformOfFinset S₂ hS₂).map fun y => (u, f u y))
      ((uniformOfFinset S₁ hS₁).bind fun u =>
        (uniformOfFintype (Fin 1 → ZMod 2)).map fun z => (u, z)) = 1 / 2 := by
  classical
  cases nonempty_fintype Y
  have hpair (u : U) : ((uniformOfFinset S₂ hS₂).map fun y => (u, f u y)) =
      ((uniformOfFinset S₂ hS₂).map (f u)).map (u, ·) := (PMF.map_comp _ _ _).symm
  simp_rw [hpair, dist_bind_pair]
  have hsum_pure : dist (PMF.pure (0 : Fin 1 → ZMod 2))
      (uniformOfFintype (Fin 1 → ZMod 2)) = 1 / 2 := by
    rw [dist_eq]
    let z1 : Fin 1 → ZMod 2 := fun _ => 1
    have huniv : (Finset.univ : Finset (Fin 1 → ZMod 2)) = {0, z1} := by decide
    have h01 : (0 : Fin 1 → ZMod 2) ≠ z1 := by decide
    have hcard : (Fintype.card (Fin 1 → ZMod 2) : ℝ) = 2 := by simp
    rw [huniv, Finset.sum_pair h01]
    simp only [PMF.pure_apply, ite_true, h01.symm, ite_false, ENNReal.toReal_one,
      ENNReal.toReal_zero, uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      hcard]
    norm_num
  have hcon : ∑ u : U, ((uniformOfFinset S₁ hS₁) u).toReal *
      dist ((uniformOfFinset S₂ hS₂).map (f u)) (uniformOfFintype (Fin 1 → ZMod 2)) =
      ∑ u : U, ((uniformOfFinset S₁ hS₁) u).toReal * (1 / 2) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : u ∈ S₁
    · have hmap : (uniformOfFinset S₂ hS₂).map (f u) = PMF.pure 0 := by
        ext z
        simp only [PMF.map_apply, PMF.pure_apply, tsum_fintype]
        by_cases hz : z = 0
        · subst hz
          simp only [ite_true]
          trans ∑ y : Y, (uniformOfFinset S₂ hS₂) y
          · refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hy : y ∈ S₂
            · have hfy : f u y = 0 := funext fun j => by fin_cases j; exact hf0 u hu y hy
              simp [hfy]
            · simp [uniformOfFinset_apply, hy]
          · simpa [tsum_fintype] using (uniformOfFinset S₂ hS₂).tsum_coe
        · simp only [hz, ite_false]
          refine Finset.sum_eq_zero fun y _ => ?_
          by_cases hy : y ∈ S₂
          · have hfy : f u y = 0 := funext fun j => by fin_cases j; exact hf0 u hu y hy
            simp [hfy, hz]
          · simp [uniformOfFinset_apply, hy]
      rw [hmap, hsum_pure]
    · simp [uniformOfFinset_apply, hu]
  rw [hcon, ← Finset.sum_mul, sum_toReal, one_mul]

/-- **Subspace-orthogonality counterexample (`CT_91 L-007`, Part 1).**
Whenever the encoding `P` hits all constant polynomials `F ⊆ F[X]`, for every `δ ∈ (0, 1 / 2)`
and every `k₂ ≤ ⌊(1 - 2 * δ) * ℓ⌋`, there exist flat independent sources `p₁` (`S₁ ⊆ F × F`) and
`p₂` (`S₂ ⊆ Y`) with `minEntropy p₁ = ℓ + ⌈2 * δ * ℓ⌉ ≥ (1 / 2 + δ) * (2 * ℓ)` and
`minEntropy p₂ = ⌊(1 - 2 * δ) * ℓ⌋ ≥ k₂` such that coordinate `0` of `weakSeedRaz` vanishes
identically on `S₁ × S₂`, forcing statistical distance `≥ 1 / 2` (and `= 1 / 2` when `r = 1`). -/
theorem weakSeedRaz_subspace_counterexample {F Y : Type*} [Field F] [Fintype F]
    [CharP F 2] [Algebra (ZMod 2) F] [Finite Y] {ℓ r : ℕ}
    (hcard : Fintype.card F = 2 ^ ℓ) (hℓ : 0 < ℓ) (hr : 0 < r)
    (P : Y → F[X]) (hconst : ∀ c : F, ∃ y : Y, P y = Polynomial.C c)
    (e : Fin r → F) (he0 : e ⟨0, hr⟩ ≠ 0)
    {δ k₂ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hk₂ : k₂ ≤ (Nat.floor ((1 - 2 * δ) * (ℓ : ℝ)) : ℝ)) :
    ∃ (S₁ : Finset (F × F)) (hS₁ : S₁.Nonempty) (S₂ : Finset Y) (hS₂ : S₂.Nonempty),
      let p₁ := uniformOfFinset S₁ hS₁
      let p₂ := uniformOfFinset S₂ hS₂
      minEntropy p₁ = (ℓ : ℝ) + Nat.ceil (2 * δ * (ℓ : ℝ)) ∧
      (1 / 2 + δ) * (2 * ℓ : ℝ) ≤ minEntropy p₁ ∧
      minEntropy p₂ = (Nat.floor ((1 - 2 * δ) * (ℓ : ℝ)) : ℝ) ∧
      k₂ ≤ minEntropy p₂ ∧
      (∀ u ∈ S₁, ∀ y ∈ S₂, weakSeedRaz ℓ P e u y ⟨0, hr⟩ = 0) ∧
      1 / 2 ≤ dist (p₁.bind fun u => p₂.map fun y => (u, weakSeedRaz ℓ P e u y))
        (p₁.bind fun u => (uniformOfFintype (Fin r → ZMod 2)).map fun z => (u, z)) ∧
      (r = 1 → dist (p₁.bind fun u => p₂.map fun y => (u, weakSeedRaz ℓ P e u y))
        (p₁.bind fun u => (uniformOfFintype (Fin r → ZMod 2)).map fun z => (u, z)) = 1 / 2) := by
  classical
  have ⟨hfl_nat, hd1_le⟩ := sub_ceil_eq_floor (ℓ := ℓ) hδ0 hδ1
  set d₁ : ℕ := Nat.ceil (2 * δ * (ℓ : ℝ))
  obtain ⟨V, hV⟩ := exists_submodule_finrank_eq hcard hd1_le
  obtain ⟨W, hW_rank, hW_orth⟩ := exists_finrank_scaled_traceOrth hcard hℓ V he0
  obtain ⟨S₁, hS₁, hS₁_mem, hH₁⟩ := minEntropy_univ_prod_subspace hcard V
  let pick : F → Y := fun c => Classical.choose (hconst c)
  have hpick_spec (c : F) : P (pick c) = Polynomial.C c := Classical.choose_spec (hconst c)
  have hpick_inj : Function.Injective pick := fun c₁ c₂ h =>
    Polynomial.C_injective ((hpick_spec c₁).symm.trans ((congrArg P h).trans (hpick_spec c₂)))
  let Wfin : Finset F := Finset.univ.filter (· ∈ W)
  have hW_card : Wfin.card = 2 ^ (ℓ - d₁) := by
    rw [← Fintype.card_subtype, card_submodule_zmod2 W, hW_rank, hV]
  let S₂ : Finset Y := Wfin.image pick
  have hS₂ : S₂.Nonempty := ⟨pick 0, Finset.mem_image.mpr ⟨0, by simp [Wfin], rfl⟩⟩
  have hH₂ : minEntropy (uniformOfFinset S₂ hS₂) = (Nat.floor ((1 - 2 * δ) * (ℓ : ℝ)) : ℝ) := by
    rw [minEntropy_uniformOfFinset S₂ hS₂, Finset.card_image_of_injective _ hpick_inj, hW_card,
      Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    exact_mod_cast hfl_nat
  have hzero : ∀ u ∈ S₁, ∀ y ∈ S₂, weakSeedRaz ℓ P e u y ⟨0, hr⟩ = 0 := by
    intro u hu y hy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy
    simp only [weakSeedRaz, hpick_spec c, Polynomial.eval_C]
    exact hW_orth u.snd ((hS₁_mem u).mp hu) c (Finset.mem_filter.mp hc).right
  refine ⟨S₁, hS₁, S₂, hS₂, by simpa only [hV] using hH₁,
    by rw [hH₁, hV]; linarith [Nat.le_ceil (2 * δ * (ℓ : ℝ))],
    hH₂, hk₂.trans hH₂.symm.le, hzero,
    dist_pair_ge_half_of_first_zero hr (weakSeedRaz ℓ P e) S₁ hS₁ S₂ hS₂ hzero, ?_⟩
  intro hr1; subst hr1
  exact dist_pair_eq_half_of_r_one (weakSeedRaz ℓ P e) S₁ hS₁ S₂ hS₂ hzero

/-- Direct negation of `IsStrongTwoSourceExtractor` at error `< 1 / 2` for `k₂ ≤ ⌊(1 - 2*δ)*ℓ⌋`. -/
theorem not_isStrongTwoSourceExtractor_weakSeedRaz_of_le {F Y : Type*} [Field F] [Fintype F]
    [CharP F 2] [Algebra (ZMod 2) F] [Finite Y] {ℓ r : ℕ}
    (hcard : Fintype.card F = 2 ^ ℓ) (hℓ : 0 < ℓ) (hr : 0 < r)
    (P : Y → F[X]) (hconst : ∀ c : F, ∃ y : Y, P y = Polynomial.C c)
    (e : Fin r → F) (he0 : e ⟨0, hr⟩ ≠ 0)
    {δ k₂ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hk₂ : k₂ ≤ (Nat.floor ((1 - 2 * δ) * (ℓ : ℝ)) : ℝ)) (hε : ε < 1 / 2) :
    ¬ IsStrongTwoSourceExtractor (weakSeedRazFlip ℓ P e) k₂ ((1 / 2 + δ) * (2 * ℓ : ℝ)) ε := by
  intro h
  obtain ⟨S₁, hS₁, S₂, hS₂, _, hH₁, _, hH₂, _, hdist, _⟩ :=
    weakSeedRaz_subspace_counterexample hcard hℓ hr P hconst e he0 hδ0 hδ1 hk₂
  exact not_le.mpr hε (hdist.trans (h (uniformOfFinset S₂ hS₂) (uniformOfFinset S₁ hS₁) hH₂ hH₁))

/-- Outer-measure probability of the event `{((α, β), z) | β = 0 ∧ z = 0}` under a `PMF.bind` on
`F × F`. -/
private theorem toOuterMeasure_zero_pair_eq {F : Type*} [Zero F] [Fintype F] {r : ℕ}
    (p₁ : PMF (F × F)) (K : F × F → PMF (Fin r → ZMod 2)) :
    ((p₁.bind fun u => (K u).map (u, ·)).toOuterMeasure
        {p : (F × F) × (Fin r → ZMod 2) | p.fst.snd = 0 ∧ p.snd = 0}).toReal =
      ∑ α : F, (p₁ (α, 0)).toReal * (K (α, 0) 0).toReal := by
  classical
  let E₀ : Set ((F × F) × (Fin r → ZMod 2)) := {p | p.fst.snd = 0 ∧ p.snd = 0}
  rw [toOuterMeasure_apply_toReal, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_eq_single (0 : F)]
  · rw [Finset.sum_eq_single (0 : Fin r → ZMod 2)]
    · have h0 : ((α, (0 : F)), (0 : Fin r → ZMod 2)) ∈ E₀ := ⟨rfl, rfl⟩
      rw [ite_eq_left h0, bind_map_prodMk_apply, ENNReal.toReal_mul]
    · intro z _ hz
      exact ite_eq_right fun h => hz h.right
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro β _ hβ
    exact Finset.sum_eq_zero fun z _ => ite_eq_right fun h => hβ h.left
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Probability gap on the `β = 0, z = 0` event comparing `(X₁, Raz(X₁, X₂))` and `(X₁, U_r)`. -/
private theorem dist_weakSeedRaz_ge_zero_event {F Y : Type*} [Field F] [Fintype F]
    {ℓ r : ℕ} (P : Y → F[X]) (e : Fin r → F) (p₁ : PMF (F × F)) (p₂ : PMF Y) :
    (1 - (2 : ℝ) ^ (-(r : ℝ))) * (∑ α : F, (p₁ (α, (0 : F))).toReal) ≤
      dist (p₁.bind fun u => p₂.map fun y => (u, weakSeedRaz ℓ P e u y))
        (p₁.bind fun u => (uniformOfFintype (Fin r → ZMod 2)).map fun z => (u, z)) := by
  let E₀ : Set ((F × F) × (Fin r → ZMod 2)) := {p | p.fst.snd = 0 ∧ p.snd = 0}
  let P_j := p₁.bind fun u => (p₂.map (weakSeedRaz ℓ P e u)).map (u, ·)
  let Q_j := p₁.bind fun u => (uniformOfFintype (Fin r → ZMod 2)).map (u, ·)
  have hP_eq : (p₁.bind fun u => p₂.map fun y => (u, weakSeedRaz ℓ P e u y)) = P_j :=
    congrArg (p₁.bind ·) (funext fun u => (PMF.map_comp _ _ _).symm)
  have hmass_P (α : F) : (p₂.map (weakSeedRaz ℓ P e (α, 0)) 0).toReal = 1 := by
    have h0 (y : Y) : weakSeedRaz ℓ P e (α, 0) y = 0 := by
      ext j; simp [weakSeedRaz, binaryTraceFn_zero]
    rw [PMF.map_apply]
    exact (congrArg ENNReal.toReal ((tsum_congr fun y => ite_eq_left (h0 y).symm).trans
      p₂.tsum_coe)).trans ENNReal.toReal_one
  have hPE : (P_j.toOuterMeasure E₀).toReal = ∑ α : F, (p₁ (α, 0)).toReal := by
    have hp := toOuterMeasure_zero_pair_eq p₁ (fun u => p₂.map (weakSeedRaz ℓ P e u))
    rw [show P_j = p₁.bind fun u => (p₂.map (weakSeedRaz ℓ P e u)).map (u, ·) from rfl, hp]
    exact Finset.sum_congr rfl fun α _ => by rw [hmass_P α, mul_one]
  have hQE : (Q_j.toOuterMeasure E₀).toReal =
      (∑ α : F, (p₁ (α, 0)).toReal) * (2 : ℝ) ^ (-(r : ℝ)) := by
    have hq := toOuterMeasure_zero_pair_eq p₁ (fun _ => uniformOfFintype (Fin r → ZMod 2))
    rw [show Q_j = p₁.bind fun u => (uniformOfFintype (Fin r → ZMod 2)).map (u, ·) from rfl, hq,
      ← Finset.sum_mul]
    refine congrArg _ ?_
    rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fun,
      Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      ← Real.rpow_neg zero_le_two]
  have hgap := abs_toOuterMeasure_toReal_sub_le_dist P_j Q_j E₀
  have h1r : 0 ≤ 1 - (2 : ℝ) ^ (-(r : ℝ)) := by
    have : (2 : ℝ) ^ (-(r : ℝ)) ≤ (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (neg_nonpos.mpr (Nat.cast_nonneg r))
    linarith [Real.rpow_zero (2 : ℝ)]
  have hnn : 0 ≤ (1 - (2 : ℝ) ^ (-(r : ℝ))) * ∑ α : F, (p₁ (α, 0)).toReal :=
    mul_nonneg h1r (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  rw [hP_eq]
  calc (1 - (2 : ℝ) ^ (-(r : ℝ))) * ∑ α : F, (p₁ (α, 0)).toReal
      = |(P_j.toOuterMeasure E₀).toReal - (Q_j.toOuterMeasure E₀).toReal| := by
          rw [hPE, hQE, show (∑ α : F, (p₁ (α, 0)).toReal) -
              (∑ α : F, (p₁ (α, 0)).toReal) * (2 : ℝ) ^ (-(r : ℝ)) =
              (1 - (2 : ℝ) ^ (-(r : ℝ))) * ∑ α : F, (p₁ (α, 0)).toReal by ring,
            abs_of_nonneg hnn]
    _ ≤ dist P_j Q_j := hgap

/-- **Error-exponent sharpness (`CT_91 L-007`, Part 2).**
Without *any* assumption that `P` covers constants, there exists a flat source `p₁` on `F × F` with
`minEntropy p₁ = ℓ + ⌈2 * δ * ℓ⌉ ≥ (1 / 2 + δ) * (2 * ℓ)` such that for *every* independent
distribution `p₂` on `Y`,
`dist ≥ (1 - 2 ^ (-r)) * 2 ^ (-⌈2 * δ * ℓ⌉) > (1 / 4) * 2 ^ (-δ * 2 * ℓ)`. -/
theorem weakSeedRaz_error_exponent_sharpness {F Y : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {ℓ r : ℕ}
    (hcard : Fintype.card F = 2 ^ ℓ) (hr : 0 < r)
    (P : Y → F[X]) (e : Fin r → F)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ (S₁ : Finset (F × F)) (hS₁ : S₁.Nonempty),
      let p₁ := uniformOfFinset S₁ hS₁
      minEntropy p₁ = (ℓ : ℝ) + Nat.ceil (2 * δ * (ℓ : ℝ)) ∧
      (1 / 2 + δ) * (2 * ℓ : ℝ) ≤ minEntropy p₁ ∧
      ∀ (p₂ : PMF Y),
        (1 - (2 : ℝ) ^ (-(r : ℝ))) * (2 : ℝ) ^ (-(Nat.ceil (2 * δ * (ℓ : ℝ)) : ℝ)) ≤
          dist (p₁.bind fun u => p₂.map fun y => (u, weakSeedRaz ℓ P e u y))
            (p₁.bind fun u => (uniformOfFintype (Fin r → ZMod 2)).map fun z => (u, z)) ∧
        (1 / 4 : ℝ) * (2 : ℝ) ^ (-(δ * (2 * ℓ : ℝ))) <
          dist (p₁.bind fun u => p₂.map fun y => (u, weakSeedRaz ℓ P e u y))
            (p₁.bind fun u => (uniformOfFintype (Fin r → ZMod 2)).map fun z => (u, z)) := by
  classical
  have hd1_le : Nat.ceil (2 * δ * (ℓ : ℝ)) ≤ ℓ := (sub_ceil_eq_floor (ℓ := ℓ) hδ0 hδ1).right
  set d₁ : ℕ := Nat.ceil (2 * δ * (ℓ : ℝ))
  obtain ⟨V, hV⟩ := exists_submodule_finrank_eq hcard hd1_le
  obtain ⟨S₁, hS₁, hS₁_mem, hH₁⟩ := minEntropy_univ_prod_subspace hcard V
  have hS₁_card : (S₁.card : ℝ) = (2 : ℝ) ^ (ℓ + d₁) := by
    have hlog : Real.logb 2 (S₁.card : ℝ) = (ℓ : ℝ) + d₁ :=
      (minEntropy_uniformOfFinset S₁ hS₁).symm.trans (by simpa [hV] using hH₁)
    have hpow := congrArg (fun x : ℝ => (2 : ℝ) ^ x) hlog
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hS₁.card_pos),
      ← Nat.cast_add, Real.rpow_natCast] at hpow
    exact hpow
  have hmass0 : ∑ α : F, ((uniformOfFinset S₁ hS₁) (α, (0 : F))).toReal =
      (2 : ℝ) ^ (-(d₁ : ℝ)) := by
    have hval (α : F) : ((uniformOfFinset S₁ hS₁) (α, (0 : F))).toReal = (S₁.card : ℝ)⁻¹ := by
      have hm : (α, (0 : F)) ∈ S₁ := (hS₁_mem (α, 0)).mpr V.zero_mem
      simp [uniformOfFinset_apply, hm, ENNReal.toReal_inv]
    simp_rw [hval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, hS₁_card]
    push_cast
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, pow_add]
    field_simp
  refine ⟨S₁, hS₁, by simpa [hV] using hH₁,
    by rw [hH₁, hV]; linarith [Nat.le_ceil (2 * δ * (ℓ : ℝ))], fun p₂ => ?_⟩
  have hlb := dist_weakSeedRaz_ge_zero_event (ℓ := ℓ) P e (uniformOfFinset S₁ hS₁) p₂
  rw [hmass0] at hlb
  refine ⟨hlb, ?_⟩
  have h1r : (1 / 2 : ℝ) ≤ 1 - (2 : ℝ) ^ (-(r : ℝ)) := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hpow : (2 : ℝ) ^ (-(r : ℝ)) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    rw [show (2 : ℝ) ^ (-1 : ℝ) = (1 / 2 : ℝ) by norm_num] at hpow
    linarith
  have hceil_lt : (d₁ : ℝ) < δ * (2 * ℓ : ℝ) + 1 := by
    have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * δ * (ℓ : ℝ) by positivity)
    linarith
  have h2d : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(δ * (2 * ℓ : ℝ))) < (2 : ℝ) ^ (-(d₁ : ℝ)) := by
    calc (1 / 2 : ℝ) * (2 : ℝ) ^ (-(δ * (2 * ℓ : ℝ)))
        = (2 : ℝ) ^ (-1 : ℝ) * (2 : ℝ) ^ (-(δ * (2 * ℓ : ℝ))) := by norm_num
      _ = (2 : ℝ) ^ (-(δ * (2 * ℓ : ℝ) + 1)) := by
          rw [← Real.rpow_add two_pos]; congr 1; ring
      _ < (2 : ℝ) ^ (-(d₁ : ℝ)) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  calc (1 / 4 : ℝ) * (2 : ℝ) ^ (-(δ * (2 * ℓ : ℝ)))
      = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(δ * (2 * ℓ : ℝ)))) := by ring
    _ < (1 / 2 : ℝ) * (2 : ℝ) ^ (-(d₁ : ℝ)) := mul_lt_mul_of_pos_left h2d (by norm_num)
    _ ≤ (1 - (2 : ℝ) ^ (-(r : ℝ))) * (2 : ℝ) ^ (-(d₁ : ℝ)) :=
        mul_le_mul_of_nonneg_right h1r (by positivity)
    _ ≤ _ := hlb

/-! ### Explicit field specializations (`TrinomialField` and `BinaryField`) -/

/-- The strong weak-seed Raz two-source extractor instantiated on the explicit binary cyclotomic
field `Cslib.TrinomialField s` of order `2 ^ (2 * 3 ^ s)`. -/
theorem isStrongTwoSourceExtractor_weakSeedRaz_trinomialField (s n r : ℕ)
    (P : (Fin n → ZMod 2) → (TrinomialField s)[X]) (hP : Function.Injective P)
    (hdeg : ∀ y, (P y).natDegree < Nat.ceil ((n : ℝ) / ((2 * 3 ^ s : ℕ) : ℝ)))
    (e : Fin r → TrinomialField s) (he : LinearIndependent (ZMod 2) e)
    (δ k₂ : ℝ) (hk₂ : (2 * (2 * 3 ^ s : ℕ) : ℝ) ≤ k₂) :
    IsStrongTwoSourceExtractor (weakSeedRazFlip (2 * 3 ^ s) P e) k₂
      ((1 / 2 + δ) * (2 * (2 * 3 ^ s : ℕ) : ℝ))
      (1 / 2 * Real.sqrt ((n : ℝ) + 1) *
        2 ^ (((r : ℝ) - δ * (2 * (2 * 3 ^ s : ℕ) : ℝ)) / 2)) :=
  isStrongTwoSourceExtractor_weakSeedRaz (TrinomialField.card s) (by positivity)
    P hP hdeg e he δ k₂ hk₂

/-- The strong weak-seed Raz two-source extractor instantiated on the explicit binary field
`Cslib.BinaryField ℓ` of order `2 ^ ℓ` (`ℓ ≥ 1`). -/
theorem isStrongTwoSourceExtractor_weakSeedRaz_binaryField {ℓ : ℕ} (hℓ : 0 < ℓ) (n r : ℕ)
    (P : (Fin n → ZMod 2) → (BinaryField ℓ)[X]) (hP : Function.Injective P)
    (hdeg : ∀ y, (P y).natDegree < Nat.ceil ((n : ℝ) / (ℓ : ℝ)))
    (e : Fin r → BinaryField ℓ) (he : LinearIndependent (ZMod 2) e)
    (δ k₂ : ℝ) (hk₂ : (2 * ℓ : ℝ) ≤ k₂) :
    IsStrongTwoSourceExtractor (weakSeedRazFlip ℓ P e) k₂
      ((1 / 2 + δ) * (2 * ℓ : ℝ))
      (1 / 2 * Real.sqrt ((n : ℝ) + 1) * 2 ^ (((r : ℝ) - δ * (2 * ℓ : ℝ)) / 2)) :=
  isStrongTwoSourceExtractor_weakSeedRaz (BinaryField.card hℓ.ne') hℓ
    P hP hdeg e he δ k₂ hk₂

end Cslib.Probability
