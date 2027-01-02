/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.Product.Resample

/-!
# Fresh-Point Averages of a Uniform Random Function

Finite-sum bound for a uniform random function `f : X -> K` used by the salted symmetric
(MAC-style) forward-secure signature proofs: a fresh coordinate outside two observed ones is hit
with probability at most `1 / |K|` even when the fresh point is chosen adaptively from the observed
values (via the one-coordinate resampling identity `Cslib.Probability.PMF.sum_pi_mul_update`).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedForwardSig.freshHit`: indicator that `f` maps a claimed point to the
  claimed value.

## Main results

* `Cslib.Crypto.AIROM.SaltedForwardSig.sum_uniformOracle_freshHit_le`: adaptive fresh-point hit
  bound `1 / |K|`.
-/

namespace Cslib.Crypto.AIROM.SaltedForwardSig

open Cslib.Probability

variable {X K : Type} [Fintype X] [DecidableEq X] [Fintype K] [Nonempty K]

/-- Indicator that `f` maps the claimed point to the claimed value (`0` when nothing is
claimed). -/
@[expose] public noncomputable def freshHit [DecidableEq K] (f : X → K) : Option (X × K) → ℝ
  | none => 0
  | some (x, t) => if f x = t then 1 else 0

omit [Fintype X] [Fintype K] [Nonempty K] in
private theorem freshHit_update [DecidableEq K] (f : X → K) (x : X) (t s : K) :
    freshHit (Function.update f x s) (some (x, t)) = if s = t then 1 else 0 := by
  simp [freshHit]

/-- **Adaptive fresh-point hit bound.** If the observation weights `W (f x1) (f x2)` form a
sub-probability over outcomes `v`, and each outcome claims a point outside `{x1, x2}`, then the
claimed value is hit with probability at most `1 / |K|`. -/
public theorem sum_uniformOracle_freshHit_le [DecidableEq K] {V : Type} [Fintype V] (x₁ x₂ : X)
    (W : K → K → V → ℝ) (hW0 : ∀ u s v, 0 ≤ W u s v) (hW1 : ∀ u s, ∑ v, W u s v ≤ 1)
    (pt : V → Option (X × K)) (hpt : ∀ v x t, pt v = some (x, t) → x ≠ x₁ ∧ x ≠ x₂) :
    ∑ f, (uniformOracle X K f).toReal * ∑ v, W (f x₁) (f x₂) v * freshHit f (pt v) ≤
      (Fintype.card K : ℝ)⁻¹ := by
  have hK : (0 : ℝ) < (Fintype.card K : ℝ)⁻¹ := by
    have : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
    positivity
  have hv (v : V) : ∑ f, (uniformOracle X K f).toReal * (W (f x₁) (f x₂) v * freshHit f (pt v)) ≤
      (Fintype.card K : ℝ)⁻¹ * ∑ f, (uniformOracle X K f).toReal * W (f x₁) (f x₂) v := by
    rcases hp : pt v with _ | ⟨x, t⟩
    · simp only [freshHit, mul_zero, Finset.sum_const_zero]
      exact mul_nonneg hK.le (Finset.sum_nonneg fun f _ => mul_nonneg ENNReal.toReal_nonneg
        (hW0 _ _ _))
    · obtain ⟨h1, h2⟩ := hpt v x t hp
      have hres := Probability.PMF.sum_pi_mul_update (fun _ : X => PMF.uniformOfFintype K) x
        fun f => W (f x₁) (f x₂) v * freshHit f (some (x, t))
      simp only [Probability.PMF.pi_uniformOfFintype] at hres
      rw [uniformOracle, hres, Finset.mul_sum]
      refine (Finset.sum_congr rfl fun f _ => ?_).le
      simp only [Probability.PMF.uniformOfFintype_apply_toReal, Function.update_of_ne h1.symm,
        Function.update_of_ne h2.symm, freshHit_update, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq' Finset.univ t, Finset.mem_univ, ↓reduceIte]
      ring
  calc _ = ∑ v, ∑ f, (uniformOracle X K f).toReal * (W (f x₁) (f x₂) v * freshHit f (pt v)) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ v, (Fintype.card K : ℝ)⁻¹ *
        ∑ f, (uniformOracle X K f).toReal * W (f x₁) (f x₂) v := Finset.sum_le_sum fun v _ => hv v
    _ = (Fintype.card K : ℝ)⁻¹ *
        ∑ f, (uniformOracle X K f).toReal * ∑ v, W (f x₁) (f x₂) v := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ ≤ (Fintype.card K : ℝ)⁻¹ * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ hK.le
        exact Probability.PMF.sum_mul_le _ _ 1 fun f => hW1 _ _
    _ = _ := mul_one _

end Cslib.Crypto.AIROM.SaltedForwardSig
