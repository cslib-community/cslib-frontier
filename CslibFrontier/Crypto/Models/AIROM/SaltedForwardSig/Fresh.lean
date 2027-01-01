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
import CslibFrontier.Probability.Product

/-!
# Fresh-Point Averages of a Uniform Random Function

Finite-sum identities for a uniform random function `f : X -> K` used by the salted symmetric
(MAC-style) forward-secure signature proofs: resampling one coordinate preserves every average,
two distinct coordinates are independent and uniform, and a fresh coordinate outside two observed
ones is hit with probability at most `1 / |K|` even when the fresh point is chosen adaptively from
the observed values.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedForwardSig.freshHit`: indicator that `f` maps a claimed point to the
  claimed value.

## Main results

* `Cslib.Crypto.AIROM.SaltedForwardSig.sum_uniformOracle_resample`: one-coordinate resampling.
* `Cslib.Crypto.AIROM.SaltedForwardSig.sum_uniformOracle_eval`: single-coordinate marginal.
* `Cslib.Crypto.AIROM.SaltedForwardSig.sum_uniformOracle_pair`: two-coordinate marginal.
* `Cslib.Crypto.AIROM.SaltedForwardSig.sum_uniformOracle_freshHit_le`: adaptive fresh-point hit
  bound `1 / |K|`.
-/

namespace Cslib.Crypto.AIROM.SaltedForwardSig

open Cslib.Probability

variable {X K : Type} [Fintype X] [DecidableEq X] [Fintype K] [Nonempty K]

/-- Resampling one coordinate `y` of a uniform random function preserves every average. -/
public theorem sum_uniformOracle_resample (y : X) (Ψ : (X → K) → ℝ) :
    ∑ f, (uniformOracle X K f).toReal * Ψ f =
      ∑ f, (uniformOracle X K f).toReal *
        ((Fintype.card K : ℝ)⁻¹ * ∑ t, Ψ (Function.update f y t)) := by
  classical
  have hupd : (PMF.uniformOfFintype K).bind
      (fun t => (uniformOracle X K).map fun g => Function.update g y t) = uniformOracle X K := by
    simpa [uniformOracle] using Probability.PMF.uniformOfFintype_update y (γ := K)
  have hrew := congrArg (fun ν : PMF (X → K) => ∑ g, (ν g).toReal * Ψ g) hupd.symm
  simp only [Probability.PMF.sum_bind_mul, Probability.PMF.sum_map_mul,
    Probability.PMF.uniformOfFintype_apply_toReal] at hrew
  rw [hrew]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Single-coordinate marginal of a uniform random function. -/
public theorem sum_uniformOracle_eval (y : X) (φ : K → ℝ) :
    ∑ f, (uniformOracle X K f).toReal * φ (f y) = (Fintype.card K : ℝ)⁻¹ * ∑ t, φ t := by
  rw [sum_uniformOracle_resample y]
  simp_rw [Function.update_self]
  rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]

/-- Two distinct coordinates of a uniform random function are independent and uniform. -/
public theorem sum_uniformOracle_pair {x₁ x₂ : X} (hx : x₁ ≠ x₂) (Φ : K → K → ℝ) :
    ∑ f, (uniformOracle X K f).toReal * Φ (f x₁) (f x₂) =
      (Fintype.card K : ℝ)⁻¹ * ∑ u, (Fintype.card K : ℝ)⁻¹ * ∑ s, Φ u s := by
  rw [sum_uniformOracle_resample x₁]
  simp_rw [Function.update_self, Function.update_of_ne hx.symm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h := sum_uniformOracle_eval (K := K) x₂ (Φ u)
  calc _ = (Fintype.card K : ℝ)⁻¹ * ∑ f, (uniformOracle X K f).toReal * Φ u (f x₂) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [h, Finset.mul_sum, Finset.mul_sum]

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
      rw [sum_uniformOracle_resample x, Finset.mul_sum]
      refine (Finset.sum_congr rfl fun f _ => ?_).le
      simp only [Function.update_of_ne h1.symm, Function.update_of_ne h2.symm, freshHit_update,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq' Finset.univ t, Finset.mem_univ,
        ↓reduceIte]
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
