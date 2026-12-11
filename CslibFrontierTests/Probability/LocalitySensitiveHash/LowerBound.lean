/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module

-- upstream: local-only (tests)

import CslibFrontier.Probability.LocalitySensitiveHash.BitSampling
import CslibFrontier.Probability.LocalitySensitiveHash.LowerBound
import CslibFrontier.Probability.LocalitySensitiveHash.PStable
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option linter.privateModule false

/-!
# Tests for O'Donnell–Wu–Zhou and hypercontractive LSH lower bounds

End-to-end non-vacuity and concrete-family client witnesses for all public theorems in
`CslibFrontier.Probability.LocalitySensitiveHash.LowerBound`:

* Finite-dimension collision-probability bounds (`isLocalitySensitive_hamming_rpow_le`,
  `isLocalitySensitive_hamming_zero_rpow_le`) instantiated on bit sampling
  (`isLocalitySensitive_bitSampling`), including a negative-`p₁` boundary witness and an
  `ι = Empty` exclusion check for the `[Nonempty ι]` guard.
* Explicit finite-dimension exponent bound (`lshExponent_hamming_ge`) on bit sampling at general
  radii `(r₁, r₂)`.
* O'Donnell–Wu–Zhou optimal `1 / c - η` (`lshExponent_hamming_ge_inv_sub`) and hypercontractive
  `1 / (2 c - 1) - η` (`lshExponent_hamming_ge_hypercontractive`) Hamming bounds applied directly
  to bit sampling (`isLocalitySensitive_bitSampling`).
* O'Donnell–Wu–Zhou optimal `1 / c² - η` (`lshExponent_euclidean_measure_ge_inv_sq_sub`) and
  hypercontractive `1 / (2 c² - 1) - η` (`lshExponent_euclidean_measure_ge_hypercontractive`)
  measure-seed Euclidean bounds applied directly to Gaussian `p = 2` LSH
  (`isLocalitySensitive_p2StableHash`), yielding explicit lower bounds on the `p2StableProb`
  exponent at arbitrary radii `R = 1` and `R = 3`.
* Discrete `PMF`-seed Euclidean bounds (`lshExponent_euclidean_ge_inv_sq_sub`,
  `lshExponent_euclidean_ge_hypercontractive`) witnessed by a concrete coin-flip constant/identity
  hash family on `EuclideanSpace ℝ (Fin d)`.
-/

namespace Cslib.Tests.LSHLowerBound

open Cslib.Probability

/-- For any `δ > 0` and `target > 0`, choosing `d` large enough makes
`Real.exp (-2 * d * δ ^ 2) ≤ target`. -/
private theorem exists_nat_exp_le {δ target : ℝ} (hδ : 0 < δ) (ht : 0 < target) :
    ∃ d : ℕ, 0 < d ∧ Real.exp (-2 * (d : ℝ) * δ ^ 2) ≤ target := by
  let d : ℕ := ⌈Real.log (1 / target) / (2 * δ ^ 2)⌉₊ + 1
  refine ⟨d, Nat.succ_pos _, ?_⟩
  have hle : Real.log (1 / target) / (2 * δ ^ 2) ≤ (d : ℝ) := by
    have h1 : Real.log (1 / target) / (2 * δ ^ 2) ≤ (⌈Real.log (1 / target) / (2 * δ ^ 2)⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h2 : (⌈Real.log (1 / target) / (2 * δ ^ 2)⌉₊ : ℝ) ≤ (d : ℝ) := by
      simp only [d, Nat.cast_add, Nat.cast_one]
      linarith
    exact h1.trans h2
  have hmul : Real.log (1 / target) ≤ (d : ℝ) * (2 * δ ^ 2) :=
    (div_le_iff₀ (by positivity)).mp hle
  rw [one_div, Real.log_inv] at hmul
  calc Real.exp (-2 * (d : ℝ) * δ ^ 2)
      ≤ Real.exp (Real.log target) := Real.exp_le_exp.mpr (by linarith)
    _ = target := Real.exp_log ht

/-- Helper converting `isLocalitySensitive_bitSampling` at proportional radii `a * d, b * d`
(`0 < d`) to `d`-independent probabilities `1 - a, 1 - b`. -/
private theorem isLocalitySensitive_bitSampling_prop {d : ℕ} [Nonempty (Fin d)] (a b : ℝ) :
    IsLocalitySensitive
      (collisionProb (PMF.uniformOfFintype (Fin d)) (fun i (z : Fin d → Bool) => z i))
      (fun x y => (hammingDist x y : ℝ) ≤ a * (d : ℝ))
      (fun x y => b * (d : ℝ) ≤ (hammingDist x y : ℝ)) (1 - a) (1 - b) := by
  have hd : 0 < d := Fintype.card_fin d ▸ Fintype.card_pos
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have h := isLocalitySensitive_bitSampling (n := Fin d) (β := Bool) (a * (d : ℝ)) (b * (d : ℝ))
  have ha : 1 - a * (d : ℝ) / (Fintype.card (Fin d) : ℝ) = 1 - a := by
    rw [Fintype.card_fin]
    field_simp [hd0]
  have hb : 1 - b * (d : ℝ) / (Fintype.card (Fin d) : ℝ) = 1 - b := by
    rw [Fintype.card_fin]
    field_simp [hd0]
  rwa [ha, hb] at h

/-- Helper re-expressing `isLocalitySensitive_p2StableHash` using `dist` on
`EuclideanSpace ℝ (Fin d)`. -/
private theorem isLocalitySensitive_p2StableHash_dist {d : ℕ} {r R c : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hc : 1 < c) :
    IsLocalitySensitive
      (measureCollisionProb
        ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).prod (uniformInterval r))
        (p2StableHash r))
      (fun x y => dist x y ≤ R) (fun x y => c * R ≤ dist x y)
      (p2StableProb r R) (p2StableProb r (c * R)) := by
  have h := isLocalitySensitive_p2StableHash (E := EuclideanSpace ℝ (Fin d)) hr R (d₂ := c * R)
    (by positivity)
  exact
    { le_of_near := fun x y hxy => h.le_of_near x y (by rwa [← dist_eq_norm])
      le_of_far := fun x y hxy => h.le_of_far x y (by rwa [← dist_eq_norm]) }

/-- Coin-flip Euclidean hash family: collapses all inputs to `none` on `true` and preserves `some x`
on `false`. -/
private def coinEuclideanHash (d : ℕ) :
    Bool → EuclideanSpace ℝ (Fin d) → Option (EuclideanSpace ℝ (Fin d))
  | true, _ => none
  | false, x => some x

/-- For any `0 < R` and `1 < c`, `coinEuclideanHash d` under a fair coin is
`(R, c * R, 1 / 2, 1 / 2)`-locality-sensitive for Euclidean distance. -/
private theorem isLocalitySensitive_coinEuclideanHash {d : ℕ} {R c : ℝ}
    (hR : 0 < R) (hc : 1 < c) :
    IsLocalitySensitive
      (collisionProb (PMF.uniformOfFintype Bool) (coinEuclideanHash d))
      (fun x y => dist x y ≤ R) (fun x y => c * R ≤ dist x y) (1 / 2) (1 / 2) := by
  have hcoll (x y : EuclideanSpace ℝ (Fin d)) (hxy : x ≠ y) :
      collisionProb (PMF.uniformOfFintype Bool) (coinEuclideanHash d) x y = 1 / 2 := by
    classical
    rw [collisionProb, PMF.toOuterMeasure_uniformOfFintype_toReal]
    have hfilt : (Finset.univ.filter fun b : Bool =>
        coinEuclideanHash d b x = coinEuclideanHash d b y) = {true} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      cases b
      · simp [coinEuclideanHash, hxy]
      · simp [coinEuclideanHash]
    simp only [Set.mem_ofPred_eq, hfilt, Finset.card_singleton, Nat.cast_one, Fintype.card_bool,
      Nat.cast_ofNat]
  refine ⟨fun x y _ => ?_, fun x y hfar => ?_⟩
  · by_cases hxy : x = y
    · subst hxy
      rw [collisionProb_self]
      norm_num
    · rw [hcoll x y hxy]
  · have hne : x ≠ y := by
      intro heq
      subst heq
      rw [dist_self] at hfar
      nlinarith
    rw [hcoll x y hne]

/-- Finite-dimension collision-probability bounds (`isLocalitySensitive_hamming_rpow_le` and
`isLocalitySensitive_hamming_zero_rpow_le`) instantiated on bit sampling over `Fin 4 → Bool`,
plus a `p₁ < 0` boundary witness showing `0 ≤ p₁` is not required. -/
example :
    (3 / 4 : ℝ) * (1 - Real.exp (-2 * (1 - 4 * ((1 - 1 / 2) / 2)) ^ 2 / 4)) ≤
      ((3 / 4 : ℝ) + Real.exp (-2 * (4 * ((1 - 1 / 4) / 2) - 1) ^ 2 / 4)) ^
        (Real.log (1 / 2) / Real.log (1 / 4)) ∧
    (3 / 4 : ℝ) * (1 - Real.exp (-2 * (1 - 4 * ((1 - 1 / 2) / 2)) ^ 2 / 4)) ≤
      ((3 / 4 : ℝ) + Real.exp (-2 * ((4 : ℝ) / 2 - 1) ^ 2 / 4)) ^
        ((1 - (1 / 2 : ℝ)) / (1 + (1 / 2 : ℝ))) ∧
    (-1 : ℝ) * (1 - Real.exp (-2 * (1 - 4 * ((1 - 1 / 2) / 2)) ^ 2 / 4)) ≤
      ((3 / 4 : ℝ) + Real.exp (-2 * (4 * ((1 - 1 / 4) / 2) - 1) ^ 2 / 4)) ^
        (Real.log (1 / 2) / Real.log (1 / 4)) := by
  have hLSH : IsLocalitySensitive
      (collisionProb (PMF.uniformOfFintype (Fin 4)) (fun i (z : Fin 4 → Bool) => z i))
      (fun x y => (hammingDist x y : ℝ) ≤ 1) (fun x y => 1 ≤ (hammingDist x y : ℝ))
      (3 / 4) (3 / 4) := by
    have h := isLocalitySensitive_bitSampling (n := Fin 4) (β := Bool) 1 1
    simp only [Fintype.card_fin, Nat.cast_ofNat] at h
    have h34 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
    rwa [h34] at h
  have hLSH_neg : IsLocalitySensitive
      (collisionProb (PMF.uniformOfFintype (Fin 4)) (fun i (z : Fin 4 → Bool) => z i))
      (fun x y => (hammingDist x y : ℝ) ≤ 1) (fun x y => 1 ≤ (hammingDist x y : ℝ))
      (-1) (3 / 4) :=
    { le_of_near := fun x y _ => (by linarith : (-1 : ℝ) ≤ 0).trans (collisionProb_nonneg _ _ _ _)
      le_of_far := hLSH.le_of_far }
  have h1 := isLocalitySensitive_hamming_rpow_le hLSH (ρ₁ := 1 / 2) (ρ₂ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp; norm_num) (by simp; norm_num)
  have h2 := isLocalitySensitive_hamming_zero_rpow_le hLSH (ρ₁ := 1 / 2)
    (by norm_num) (by norm_num) (by simp; norm_num) (by simp; norm_num)
  have h3 := isLocalitySensitive_hamming_rpow_le hLSH_neg (ρ₁ := 1 / 2) (ρ₂ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp; norm_num) (by simp; norm_num)
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- Boundary check for `[Nonempty ι]`: the degenerate `ι = Empty` witness satisfies every other
hypothesis of `isLocalitySensitive_hamming_rpow_le` and `isLocalitySensitive_hamming_zero_rpow_le`,
and both theorems reject it because `Empty` has no `Nonempty` instance. -/
example : ¬ Nonempty Empty := by
  have hLSH : IsLocalitySensitive
      (collisionProb (PMF.pure ()) (fun (_ : Unit) (_ : Empty → Bool) => ()))
      (fun x y => (hammingDist x y : ℝ) ≤ 1) (fun x y => (0 : ℝ) ≤ (hammingDist x y : ℝ)) 1 1 :=
    { le_of_near := fun x y _ => by simp [collisionProb]
      le_of_far := fun x y _ => by simp [collisionProb] }
  have hρ_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hρ_lt : (1 / 2 : ℝ) < 1 := by norm_num
  have hr₁ : (Fintype.card Empty : ℝ) * ((1 - (1 / 2 : ℝ)) / 2) ≤ 1 := by norm_num
  have hr₂ : (0 : ℝ) ≤ (Fintype.card Empty : ℝ) * ((1 - (1 / 2 : ℝ)) / 2) := by norm_num
  have hr₂_zero : (0 : ℝ) ≤ (Fintype.card Empty : ℝ) / 2 := by norm_num
  fail_if_success
    have _ := isLocalitySensitive_hamming_rpow_le hLSH (ρ₁ := 1 / 2) (ρ₂ := 1 / 2)
      hρ_pos hρ_lt le_rfl hρ_lt.le hr₁ hr₂
  fail_if_success
    have _ := isLocalitySensitive_hamming_zero_rpow_le hLSH (ρ₁ := 1 / 2)
      hρ_pos.le hρ_lt.le hr₁ hr₂_zero
  exact not_nonempty_iff.mpr inferInstance

/-- Explicit finite-dimension exponent bound (`lshExponent_hamming_ge`) applied to bit sampling at
general radii `r₁ = d / 4`, `r₂ = 3 d / 8` with `ρ₁ = 3 / 4`, `ρ₂ = 1 / 8`. -/
example :
    Real.log (3 / 4) / Real.log (1 / 8) - 2 * Real.log 2 / Real.log (1 / (5 / 8)) ≤
      Real.log (1 / (3 / 4)) / Real.log (1 / (5 / 8)) := by
  obtain ⟨d, hd, hexp⟩ := exists_nat_exp_le (δ := 1 / 16) (target := 1 / 2)
    (by norm_num) (by norm_num)
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hLSH := isLocalitySensitive_bitSampling_prop (d := d) (1 / 4) (3 / 8)
  have hp1 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
  have hp2 : (1 : ℝ) - 3 / 8 = 5 / 8 := by norm_num
  rw [hp1, hp2] at hLSH
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have he₁ : Real.exp (-2 * (1 / 4 * (d : ℝ) -
      (Fintype.card (Fin d) : ℝ) * ((1 - 3 / 4) / 2)) ^ 2 / Fintype.card (Fin d)) ≤ 1 / 2 := by
    have harg : -2 * (1 / 4 * (d : ℝ) - (Fintype.card (Fin d) : ℝ) * ((1 - 3 / 4) / 2)) ^ 2 /
        Fintype.card (Fin d) ≤ -2 * (d : ℝ) * (1 / 16) ^ 2 := by
      rw [Fintype.card_fin]
      have hrew : -2 * (1 / 4 * (d : ℝ) - (d : ℝ) * ((1 - 3 / 4) / 2)) ^ 2 / (d : ℝ) =
          -2 * (d : ℝ) * (1 / 8) ^ 2 := by
        field_simp [hd0]
        ring
      rw [hrew]
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    exact (Real.exp_le_exp.mpr harg).trans hexp
  have he₂ : Real.exp (-2 * ((Fintype.card (Fin d) : ℝ) * ((1 - 1 / 8) / 2) -
      3 / 8 * (d : ℝ)) ^ 2 / Fintype.card (Fin d)) ≤ 5 / 8 := by
    have harg : -2 * ((Fintype.card (Fin d) : ℝ) * ((1 - 1 / 8) / 2) - 3 / 8 * (d : ℝ)) ^ 2 /
        Fintype.card (Fin d) = -2 * (d : ℝ) * (1 / 16) ^ 2 := by
      rw [Fintype.card_fin]
      field_simp [hd0]
      ring
    rw [harg]
    exact hexp.trans (by norm_num)
  exact lshExponent_hamming_ge hLSH (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by rw [Fintype.card_fin]; nlinarith [Nat.cast_nonneg (α := ℝ) d])
    (by rw [Fintype.card_fin]; nlinarith [Nat.cast_nonneg (α := ℝ) d])
    he₁ he₂

/-- O'Donnell–Wu–Zhou optimal Hamming bound (`lshExponent_hamming_ge_inv_sub`) applied directly to
bit sampling at `c = 2`, `η = 1 / 4`. -/
example :
    (1 / 4 : ℝ) ≤ Real.log (1 / (1 - 1 / 1024)) / Real.log (1 / (1 - 1 / 512)) := by
  set α : ℝ := min (1 / (8 * (2 : ℝ))) ((1 / 4 : ℝ) / (64 * (2 : ℝ) ^ 2))
  set δ : ℝ := α * min (1 / 4 : ℝ) ((1 / 4 : ℝ) / 8)
  have hα : α = 1 / 1024 := by norm_num [α]
  have hδ_pos : 0 < δ := by norm_num [δ, hα]
  obtain ⟨d, hd, hnotTiny⟩ := exists_nat_exp_le hδ_pos
    (show (0 : ℝ) < (1 - 2 * α) * Real.exp (-(4 * Real.log 2 / (1 / 4))) by
      rw [hα]
      positivity)
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hLSH := isLocalitySensitive_bitSampling_prop (d := d) α (2 * α)
  have hres := lshExponent_hamming_ge_inv_sub (c := 2) (η := 1 / 4)
    (p₁ := 1 - α) (p₂ := 1 - 2 * α)
    (by norm_num) (by norm_num) (by rw [hα]; norm_num) (by rw [hα]; norm_num)
    (by simpa only [mul_assoc] using hLSH) hnotTiny
  rw [hα] at hres
  have h2 : (2 : ℝ) * (1 / 1024) = 1 / 512 := by norm_num
  rw [h2] at hres
  linarith

/-- Hypercontractive Hamming bound (`lshExponent_hamming_ge_hypercontractive`) applied directly to
bit sampling at `c = 2`, `η = 1 / 6`. -/
example :
    (1 / 6 : ℝ) ≤ Real.log (1 / (145 / 192)) / Real.log (1 / (49 / 96)) := by
  set δ : ℝ := min (1 / (8 * (2 : ℝ))) ((1 / 6 : ℝ) / 16)
  have hδ : δ = 1 / 96 := by norm_num [δ]
  have hδ_pos : 0 < δ := by
    rw [hδ]
    norm_num
  obtain ⟨d, hd, hnotTiny⟩ := exists_nat_exp_le hδ_pos
    (show (0 : ℝ) < (49 / 96 : ℝ) * Real.exp (-(4 * Real.log 2 / (1 / 6))) by positivity)
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hLSH := isLocalitySensitive_bitSampling_prop (d := d)
    ((1 / 2 - δ) / 2) (2 * ((1 / 2 - δ) / 2))
  have hp1 : 1 - (1 / 2 - δ) / 2 = 145 / 192 := by
    rw [hδ]
    norm_num
  have hp2 : 1 - 2 * ((1 / 2 - δ) / 2) = 49 / 96 := by
    rw [hδ]
    norm_num
  rw [hp1, hp2] at hLSH
  have hres := lshExponent_hamming_ge_hypercontractive (c := 2) (η := 1 / 6)
    (p₁ := 145 / 192) (p₂ := 49 / 96)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa only [mul_assoc] using hLSH) hnotTiny
  linarith

/-- O'Donnell–Wu–Zhou optimal Euclidean `ℓ₂` bound (`lshExponent_euclidean_measure_ge_inv_sq_sub`)
applied directly to Gaussian `p = 2` LSH (`isLocalitySensitive_p2StableHash`) at width `r = 1`,
radius `R = 1`, factor `c = 2`, and `η = 1 / 8`. -/
example :
    (1 / 8 : ℝ) ≤ Real.log (1 / p2StableProb 1 1) / Real.log (1 / p2StableProb 1 2) := by
  have hp₁ : 0 < p2StableProb 1 1 := p2StableProb_pos (by norm_num) (by norm_num)
  have hp₂0 : 0 < p2StableProb 1 2 := p2StableProb_pos (by norm_num) (by norm_num)
  have hp₂1 : p2StableProb 1 2 < 1 :=
    (p2StableProb_strictAnti (r := 1) (c₁ := 0) (c₂ := 2) (by norm_num) le_rfl
      (by norm_num)).trans_eq (p2StableProb_zero 1)
  set δ : ℝ := min (1 / (8 * (2 : ℝ) ^ 2)) ((1 / 8 : ℝ) / (64 * (2 : ℝ) ^ 4)) *
    min (1 / 4 : ℝ) ((1 / 8 : ℝ) / 8)
  have hδ_pos : 0 < δ := by norm_num [δ]
  obtain ⟨d, _, hnotTiny⟩ := exists_nat_exp_le hδ_pos
    (show (0 : ℝ) < p2StableProb 1 2 * Real.exp (-(4 * Real.log 2 / (1 / 8))) by positivity)
  have : MeasureTheory.IsProbabilityMeasure (uniformInterval 1) :=
    isProbabilityMeasure_uniformInterval (by norm_num)
  have hLSH := isLocalitySensitive_p2StableHash_dist (d := d) (r := 1) (R := 1) (c := 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hres := lshExponent_euclidean_measure_ge_inv_sq_sub (R := 1) (c := 2) (η := 1 / 8)
    (by norm_num) (by norm_num) (by norm_num) hp₁ (by simpa only [mul_one] using hp₂1)
    (measurableSet_p2StableHash_eq (E := EuclideanSpace ℝ (Fin d)) 1) hLSH
    (by simpa only [mul_one] using hnotTiny)
  rw [mul_one] at hres
  linarith

/-- Hypercontractive Euclidean `ℓ₂` bound (`lshExponent_euclidean_measure_ge_hypercontractive`)
applied directly to Gaussian `p = 2` LSH (`isLocalitySensitive_p2StableHash`) at width `r = 1`,
arbitrary radius `R = 3`, factor `c = 2`, and `η = 1 / 14`. -/
example :
    (1 / 14 : ℝ) ≤ Real.log (1 / p2StableProb 1 3) / Real.log (1 / p2StableProb 1 6) := by
  have hp₁ : 0 < p2StableProb 1 3 := p2StableProb_pos (by norm_num) (by norm_num)
  have hp₂0 : 0 < p2StableProb 1 6 := p2StableProb_pos (by norm_num) (by norm_num)
  have hp₂1 : p2StableProb 1 6 < 1 :=
    (p2StableProb_strictAnti (r := 1) (c₁ := 0) (c₂ := 6) (by norm_num) le_rfl
      (by norm_num)).trans_eq (p2StableProb_zero 1)
  set δ : ℝ := min (1 / (8 * (2 : ℝ) ^ 2)) ((1 / 14 : ℝ) / 16)
  have hδ_pos : 0 < δ := by norm_num [δ]
  obtain ⟨d, _, hnotTiny⟩ := exists_nat_exp_le hδ_pos
    (show (0 : ℝ) < p2StableProb 1 6 * Real.exp (-(4 * Real.log 2 / (1 / 14))) by positivity)
  have : MeasureTheory.IsProbabilityMeasure (uniformInterval 1) :=
    isProbabilityMeasure_uniformInterval (by norm_num)
  have hLSH := isLocalitySensitive_p2StableHash_dist (d := d) (r := 1) (R := 3) (c := 2)
    (by norm_num) (by norm_num) (by norm_num)
  have h23 : (2 : ℝ) * 3 = 6 := by norm_num
  have hres := lshExponent_euclidean_measure_ge_hypercontractive (R := 3) (c := 2) (η := 1 / 14)
    (by norm_num) (by norm_num) (by norm_num) hp₁ (by rwa [h23])
    (measurableSet_p2StableHash_eq (E := EuclideanSpace ℝ (Fin d)) 1) hLSH (by rwa [h23])
  rw [h23] at hres
  linarith

/-- Discrete `PMF`-seed Euclidean `ℓ₂` bounds (`lshExponent_euclidean_ge_inv_sq_sub` and
`lshExponent_euclidean_ge_hypercontractive`) witnessed by `coinEuclideanHash` at radii `R = 2` and
`R = 5`. -/
example :
    (1 / 8 : ℝ) ≤ Real.log (1 / (1 / 2)) / Real.log (1 / (1 / 2)) ∧
    (1 / 14 : ℝ) ≤ Real.log (1 / (1 / 2)) / Real.log (1 / (1 / 2)) := by
  set δ₁ : ℝ := min (1 / (8 * (2 : ℝ) ^ 2)) ((1 / 8 : ℝ) / (64 * (2 : ℝ) ^ 4)) *
    min (1 / 4 : ℝ) ((1 / 8 : ℝ) / 8)
  set δ₂ : ℝ := min (1 / (8 * (2 : ℝ) ^ 2)) ((1 / 14 : ℝ) / 16)
  obtain ⟨d₁, _, hnotTiny₁⟩ := exists_nat_exp_le (show 0 < δ₁ by norm_num [δ₁])
    (show (0 : ℝ) < (1 / 2) * Real.exp (-(4 * Real.log 2 / (1 / 8))) by positivity)
  obtain ⟨d₂, _, hnotTiny₂⟩ := exists_nat_exp_le (show 0 < δ₂ by norm_num [δ₂])
    (show (0 : ℝ) < (1 / 2) * Real.exp (-(4 * Real.log 2 / (1 / 14))) by positivity)
  have h1 := lshExponent_euclidean_ge_inv_sq_sub (R := 2) (c := 2) (η := 1 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (isLocalitySensitive_coinEuclideanHash (d := d₁) (by norm_num) (by norm_num)) hnotTiny₁
  have h2 := lshExponent_euclidean_ge_hypercontractive (R := 5) (c := 2) (η := 1 / 14)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (isLocalitySensitive_coinEuclideanHash (d := d₂) (by norm_num) (by norm_num)) hnotTiny₂
  exact ⟨le_trans (by norm_num) h1, le_trans (by norm_num) h2⟩

end Cslib.Tests.LSHLowerBound
