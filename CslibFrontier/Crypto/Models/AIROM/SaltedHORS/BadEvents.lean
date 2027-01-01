/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedHORS.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedHORS.Planting
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bit-Fixing Bad-Event Bounds for Salted HORS

Bounds the probabilities that a `P`-bit-fixing oracle `O : BitFixingOracle (Salt x Fin t x K) R P`
fixes some secret-key coordinate `(a, i, sk i)` (`prob_badKey_le`) or fixes some salt-`a` entry to
the corresponding planted public-key element `y i` (`prob_badY_le`). Private-imported by
`CslibFrontier.Crypto.Models.AIROM.SaltedHORS.Reduction`.
-/

namespace Cslib.Crypto.AIROM.SaltedHORS

open Cslib.Probability
open scoped NNReal ENNReal Probability

/-- Probability over uniform `(a, sk)` that some `(a, i, sk i)` lies in `O.fixed` is at most
`P / (|Salt| * |K|)`. -/
public theorem prob_badKey_le {Salt K R : Type} {t P : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    (O : BitFixingOracle (Salt × Fin t × K) R P) :
    (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
      ∑ sk : Fin t → K, (uniformOracle (Fin t) K sk).toReal *
        (if ∃ i : Fin t, (a, i, sk i) ∈ O.fixed then (1 : ℝ) else 0) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) := by
  have hind (a : Salt) (sk : Fin t → K) :
      (if ∃ i : Fin t, (a, i, sk i) ∈ O.fixed then (1 : ℝ) else 0) ≤
        ∑ i : Fin t, if (a, i, sk i) ∈ O.fixed then (1 : ℝ) else 0 := by
    by_cases h : ∃ i : Fin t, (a, i, sk i) ∈ O.fixed
    · obtain ⟨i₀, hi₀⟩ := h
      exact (ite_eq_left ⟨i₀, hi₀⟩).trans_le ((ite_eq_left hi₀).symm.trans_le
        (Finset.single_le_sum (f := fun i : Fin t => if (a, i, sk i) ∈ O.fixed then (1 : ℝ) else 0)
          (fun _ _ => by positivity) (Finset.mem_univ i₀)))
    · rw [ite_eq_right h]
      positivity
  have hinner (a : Salt) (i : Fin t) :
      ∑ sk : Fin t → K, (uniformOracle (Fin t) K sk).toReal *
        (if (a, i, sk i) ∈ O.fixed then (1 : ℝ) else 0) =
        (Fintype.card K : ℝ)⁻¹ * ∑ x : K, if (a, i, x) ∈ O.fixed then (1 : ℝ) else 0 := by
    rw [← skDist_none]
    calc ∑ sk, (skDist (fun _ => none) sk).toReal *
            (if (a, i, sk i) ∈ O.fixed then (1 : ℝ) else 0)
        = ∑ sk, ∑ x : K, (skDist (fun _ => none) sk).toReal *
            ((if sk i = x then (1 : ℝ) else 0) * (if (a, i, x) ∈ O.fixed then (1 : ℝ) else 0)) :=
          Finset.sum_congr rfl fun sk _ => by
            rw [Finset.sum_eq_single (sk i)]
            · simp
            · intro x _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
      _ = ∑ x : K, (∑ sk, (skDist (fun _ => none) sk).toReal *
            (if sk i = x then (1 : ℝ) else 0)) *
            (if (a, i, x) ∈ O.fixed then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun sk _ => by ring
      _ = _ := by simp_rw [skDist_marginal_eq (fun _ => none) rfl, ← Finset.mul_sum]
  have hcard :
      ∑ a : Salt, ∑ i : Fin t, ∑ x : K, (if (a, i, x) ∈ O.fixed then (1 : ℝ) else 0) =
        (O.fixed.card : ℝ) := by
    rw [show (∑ a : Salt, ∑ i : Fin t, ∑ x : K, (if (a, i, x) ∈ O.fixed then (1 : ℝ) else 0)) =
      ∑ u : Salt × Fin t × K, if u ∈ O.fixed then (1 : ℝ) else 0 by
        simp_rw [Fintype.sum_prod_type]]
    simp
  calc _ ≤ (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ sk : Fin t → K,
          (uniformOracle (Fin t) K sk).toReal *
            ∑ i : Fin t, if (a, i, sk i) ∈ O.fixed then (1 : ℝ) else 0 := by
          gcongr with a _ sk _
          exact hind a sk
    _ = (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ i : Fin t, (Fintype.card K : ℝ)⁻¹ *
          ∑ x : K, if (a, i, x) ∈ O.fixed then (1 : ℝ) else 0 := by
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => (hinner a i).trans (Finset.mul_sum _ _ _)
    _ = (O.fixed.card : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) := by
          simp_rw [← Finset.mul_sum, hcard]
          ring
    _ ≤ _ := by
          gcongr
          exact_mod_cast O.card_le

/-- Probability over uniform `(a, y)` that some `(ua, ui, ux) ∈ O.fixed` with `ua = a` satisfies
`O.vals (ua, ui, ux) = y ui` is at most `P / (|Salt| * |R|)`. -/
public theorem prob_badY_le {Salt K R : Type} {t P : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype R] [Nonempty R] [DecidableEq R]
    (O : BitFixingOracle (Salt × Fin t × K) R P) :
    (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
      ∑ y : Fin t → R, (uniformOracle (Fin t) R y).toReal *
        (if ∃ u ∈ O.fixed, (match u with | (ua, ui, ux) => ua = a ∧ O.vals (ua, ui, ux) = y ui)
          then (1 : ℝ) else 0) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) := by
  have hind (a : Salt) (y : Fin t → R) :
      (if ∃ u ∈ O.fixed, (match u with | (ua, ui, ux) => ua = a ∧ O.vals (ua, ui, ux) = y ui)
        then (1 : ℝ) else 0) ≤
        ∑ u ∈ O.fixed,
          if (match u with | (ua, ui, ux) => ua = a ∧ O.vals (ua, ui, ux) = y ui)
          then (1 : ℝ) else 0 := by
    by_cases h : ∃ u ∈ O.fixed,
        (match u with | (ua, ui, ux) => ua = a ∧ O.vals (ua, ui, ux) = y ui)
    · obtain ⟨u₀, hu₀, hcond⟩ := h
      exact (ite_eq_left ⟨u₀, hu₀, hcond⟩).trans_le ((ite_eq_left hcond).symm.trans_le
        (Finset.single_le_sum
          (f := fun u => if (match u with | (ua, ui, ux) => ua = a ∧ O.vals (ua, ui, ux) = y ui)
            then (1 : ℝ) else 0)
          (fun _ _ => by positivity) hu₀))
    · rw [ite_eq_right h]
      positivity
  have hsingle (u : Salt × Fin t × K) :
      ∑ y : Fin t → R, (uniformOracle (Fin t) R y).toReal *
        (if y u.2.1 = O.vals u then (1 : ℝ) else 0) = (Fintype.card R : ℝ)⁻¹ := by
    rw [← skDist_none]
    exact skDist_marginal_eq _ rfl (O.vals u)
  calc _ ≤ (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ y : Fin t → R,
          (uniformOracle (Fin t) R y).toReal *
            ∑ u ∈ O.fixed,
              if (match u with | (ua, ui, ux) => ua = a ∧ O.vals (ua, ui, ux) = y ui)
              then (1 : ℝ) else 0 := by
          gcongr with a _ y _
          exact hind a y
    _ = (Fintype.card Salt : ℝ)⁻¹ * ∑ u ∈ O.fixed, ∑ y : Fin t → R,
          (uniformOracle (Fin t) R y).toReal * (if y u.2.1 = O.vals u then (1 : ℝ) else 0) := by
          congr 1
          simp_rw [Finset.mul_sum]
          refine (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ⟨ua, ui, ux⟩ _ => Finset.sum_comm.trans ?_
          exact Finset.sum_congr rfl fun y _ => by
            rw [Finset.sum_eq_single ua]
            · simp [eq_comm]
            · intro a _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
    _ = (O.fixed.card : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) := by
          simp_rw [hsingle, Finset.sum_const, nsmul_eq_mul]
          ring
    _ ≤ _ := by
          gcongr
          exact_mod_cast O.card_le

end Cslib.Crypto.AIROM.SaltedHORS
