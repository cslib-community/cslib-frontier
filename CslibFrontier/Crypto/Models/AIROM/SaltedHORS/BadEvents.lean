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

private theorem ite_exists_le_sum {ι : Type} (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
    (if ∃ i ∈ s, p i then (1 : ℝ) else 0) ≤ ∑ i ∈ s, if p i then (1 : ℝ) else 0 := by
  by_cases h : ∃ i ∈ s, p i
  · obtain ⟨i₀, hi₀, hp₀⟩ := h
    exact (ite_eq_left ⟨i₀, hi₀, hp₀⟩).trans_le ((ite_eq_left hp₀).symm.trans_le
      (Finset.single_le_sum (f := fun i => if p i then (1 : ℝ) else 0)
        (fun _ _ => by positivity) hi₀))
  · rw [ite_eq_right h]
    positivity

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
    simpa only [Finset.mem_univ, true_and] using
      ite_exists_le_sum (Finset.univ : Finset (Fin t)) fun i => (a, i, sk i) ∈ O.fixed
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
            simp only [mul_ite, mul_one, mul_zero]
            rw [Finset.sum_congr rfl fun x _ => show
              (if (a, i, x) ∈ O.fixed then
                if sk i = x then (skDist (fun _ => none) sk).toReal else 0 else 0) =
              if sk i = x then
                (if (a, i, x) ∈ O.fixed then (skDist (fun _ => none) sk).toReal else 0) else 0 by
                split_ifs <;> rfl]
            simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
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

/-- Probability over uniform `(a, y)` that some `(ua, ui, ux)` in `O.fixed` with `ua = a` satisfies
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
  have hsingle (u : Salt × Fin t × K) :
      ∑ y : Fin t → R, (uniformOracle (Fin t) R y).toReal *
        (if y (match u with | (_, ui, _) => ui) = O.vals u then (1 : ℝ) else 0) =
        (Fintype.card R : ℝ)⁻¹ := by
    rcases u with ⟨ua, ui, ux⟩
    rw [← skDist_none]
    exact skDist_marginal_eq _ rfl (O.vals (ua, ui, ux))
  calc _ ≤ (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ y : Fin t → R,
          (uniformOracle (Fin t) R y).toReal *
            ∑ u ∈ O.fixed,
              if (match u with | (ua, ui, ux) => ua = a ∧ O.vals (ua, ui, ux) = y ui)
              then (1 : ℝ) else 0 := by
          gcongr with a _ y _
          exact ite_exists_le_sum O.fixed fun u =>
            match u with | (ua, ui, ux) => ua = a ∧ O.vals (ua, ui, ux) = y ui
    _ = (Fintype.card Salt : ℝ)⁻¹ * ∑ u ∈ O.fixed, ∑ y : Fin t → R,
          (uniformOracle (Fin t) R y).toReal *
            (if y (match u with | (_, ui, _) => ui) = O.vals u then (1 : ℝ) else 0) := by
          congr 1
          simp_rw [Finset.mul_sum]
          refine (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ⟨ua, ui, ux⟩ _ => Finset.sum_comm.trans ?_
          exact Finset.sum_congr rfl fun y _ => by
            simp only [ite_and, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
              eq_comm]
    _ = (O.fixed.card : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) := by
          simp_rw [hsingle, Finset.sum_const, nsmul_eq_mul]
          ring
    _ ≤ _ := by
          gcongr
          exact_mod_cast O.card_le

end Cslib.Crypto.AIROM.SaltedHORS
