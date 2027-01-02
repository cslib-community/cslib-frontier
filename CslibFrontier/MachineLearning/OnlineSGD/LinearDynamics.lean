/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.OnlineSGD.Drift
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Linear-Network Dynamics for One-Pass SGD

Third layer of the Online SGD order-parameter ODE limit stack tracked in #25617 (building on
`CslibFrontier.MachineLearning.OnlineSGD.Drift`), crediting [SaadSolla1995] and
[GoldtAdvaniSaxeKrzakalaZdeborova2019] for the linear-network specialization, critical learning
rate, width scaling, and two-layer readout drift identity (no specific theorem number or locator
claimed).

Specializing `driftField` to linear activation `g = id, g' ≡ 1` yields a closed scalar ODE for the
generalization error `genErrorOP id (m α)` whenever second-layer weights are fixed (`ηv = 0`), with
exact exponential convergence to `linEgAsymp ηw (v(0) ⬝ᵥ v(0)) σ` for `0 < ηw (v(0) ⬝ᵥ v(0)) < 2`
(exact for all `σ : ℝ`) and divergence to `+∞` for `ηw (v(0) ⬝ᵥ v(0)) ≥ 2` and `σ ≠ 0`. We also
establish the unnormalized (`v = 1`) vs. normalized (`v = 1 / K`) soft committee machine
width-scaling laws, the small-learning-rate expansion, and the two-layer readout drift identity
`∑_i v_i f_v(i) = -2 ηv ε_g`.

## Main definitions

* `Cslib.MachineLearning.OnlineSGD.linEgAsymp`: exact asymptotic generalization error
  `ηw * vSq * σ² / (4 - 2 * ηw * vSq)` for fixed-readout linear networks on `0 < ηw * vSq < 2`.

## Main results

* `opV_eq_init`: for any activation `(g, g')` and `ηv = 0`, readout weights `opV (m α)` stay
  constant along ODE trajectories on `[0, ∞)`.
* `lin_genErrorOP_hasDerivWithinAt`, `lin_genError_trajectory`, `lin_genError_trajectory_crit`:
  closed scalar ODE and exact trajectories on `[0, ∞)` for `ηv = 0`.
* `lin_genError_tendsto`, `lin_genError_tendsto_atTop`: sharp stability threshold
  `ηw * (v(0) ⬝ᵥ v(0)) = 2` separating exponential convergence from divergence.
* `linEgAsymp_strictMono`, `lin_scm_eg_strictMono_K`, `lin_scm_eg_small_eta`,
  `lin_norm_scm_eg_eq`, `lin_norm_scm_eg_strictAnti_K`, `lin_two_layer_v_dot_driftV`: soft
  committee machine width scaling, small-learning-rate expansion, and two-layer readout drift
  identity.

## References

* [D. Saad and S. A. Solla, *On-line learning in soft committee machines*][SaadSolla1995],
  Phys. Rev. E 52(4), 4225–4243.
* [S. Goldt, M. S. Advani, A. M. Saxe, F. Krzakala, and L. Zdeborová, *Dynamics of stochastic
  gradient descent for two-layer neural networks in the teacher-student
  setup*][GoldtAdvaniSaxeKrzakalaZdeborova2019], NeurIPS 32, 6979–6989.
-/

public noncomputable section

namespace Cslib.MachineLearning.OnlineSGD

open Filter Matrix Set
open scoped BigOperators Topology

/-! ## 1. Exact Closed Scalar ODE and Stability Threshold (`ηv = 0`) -/

section ScalarDynamics

/-- Exact asymptotic generalization error `ηw * vSq * σ² / (4 - 2 * ηw * vSq)` of a linear
two-layer network with fixed readout weights (`ηv = 0`, `vSq = v ⬝ᵥ v`). Intended domain:
`0 < ηw * vSq < 2` (for which the expression is nonnegative, and strictly positive whenever
`σ ≠ 0`). Out of domain: at `ηw * vSq = 2`, division by `0` in `ℝ` yields `0`; for
`ηw * vSq ≤ 0` or `ηw * vSq > 2`, the rational formula evaluates literally. -/
def linEgAsymp (ηw vSq σ : ℝ) : ℝ :=
  ηw * vSq * σ ^ 2 / (4 - 2 * ηw * vSq)

/-- Defining equation of `linEgAsymp`. -/
theorem linEgAsymp_def (ηw vSq σ : ℝ) :
    linEgAsymp ηw vSq σ = ηw * vSq * σ ^ 2 / (4 - 2 * ηw * vSq) := by rfl

private lemma hasDerivWithinAt_opV_zero {K M : ℕ} {g g' : ℝ → ℝ} {p : SgdParams} (hηv : p.ηv = 0)
    {m : ℝ → OrderParams K M} {s : Set ℝ} {t : ℝ}
    (hd : HasDerivWithinAt m (driftField g g' p (m t)) s t) (i : Fin K) :
    HasDerivWithinAt (fun u => opV (m u) i) 0 s t := by
  have h : HasDerivWithinAt (fun u => opV (m u) i)
      (opV (driftField g g' p (m t)) i) s t := by
    simpa only [opV_apply] using
      hasDerivWithinAt_pi.mp hd (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))
  rwa [opV_driftField, driftV_of_etaV_zero g hηv, Pi.zero_apply] at h

private lemma lin_genError_drift_algebra {K M : ℕ} (p : SgdParams) {m : OrderParams K M}
    (hm : IsValidOP m) :
    (1 / 2 : ℝ) * (∑ i : Fin K, ∑ k : Fin K,
        opV m i * opV m k * driftQ id (fun _ => 1) p m i k) -
      (∑ i : Fin K, ∑ n : Fin M,
        opV m i * opVStar m n * driftR id (fun _ => 1) p m i n) =
    -p.ηw * (opV m ⬝ᵥ opV m) * (2 - p.ηw * (opV m ⬝ᵥ opV m)) * genErrorOP id m +
      (1 / 2 : ℝ) * p.ηw ^ 2 * (opV m ⬝ᵥ opV m) ^ 2 * p.σ ^ 2 := by
  set vSq : ℝ := opV m ⬝ᵥ opV m
  have hv2 : ∑ i : Fin K, opV m i ^ 2 = vSq := by
    simp only [vSq, dotProduct, sq]
  set vQv : ℝ := ∑ i : Fin K, ∑ k : Fin K, opV m i * opV m k * opQ m i k
  set vRv : ℝ := ∑ i : Fin K, ∑ n : Fin M, opV m i * opVStar m n * opR m i n
  set vTv : ℝ := ∑ n : Fin M, ∑ l : Fin M, opVStar m n * opVStar m l * opT m n l
  have hR_sum : ∑ i : Fin K, ∑ n : Fin M,
      opV m i * opVStar m n * driftR id (fun _ => 1) p m i n =
      p.ηw * vSq * (vTv - vRv) := by
    have h1 (i : Fin K) (n : Fin M) :
        opV m i * opVStar m n * driftR id (fun _ => 1) p m i n =
          (p.ηw * opV m i ^ 2) *
            ((∑ l : Fin M, opVStar m n * opVStar m l * opT m n l) -
              (∑ j : Fin K, opV m j * opVStar m n * opR m j n)) := by
      rw [driftR_id p hm i n]
      have ha : opVStar m n * ∑ l : Fin M, opVStar m l * opT m n l =
          ∑ l : Fin M, opVStar m n * opVStar m l * opT m n l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have hb : opVStar m n * ∑ j : Fin K, opV m j * opR m j n =
          ∑ j : Fin K, opV m j * opVStar m n * opR m j n := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [← ha, ← hb]
      ring
    simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [show ∑ n : Fin M, ∑ j : Fin K, opV m j * opVStar m n * opR m j n = vRv from
      Finset.sum_comm, ← Finset.mul_sum, hv2]
  have hQ_sum : ∑ i : Fin K, ∑ k : Fin K,
      opV m i * opV m k * driftQ id (fun _ => 1) p m i k =
      2 * p.ηw * vSq * (vRv - vQv) +
        p.ηw ^ 2 * vSq ^ 2 * (2 * genErrorOP id m + p.σ ^ 2) := by
    let a : Fin K → ℝ := fun k =>
      opV m k * ((∑ l : Fin M, opVStar m l * opR m k l) -
        (∑ j : Fin K, opV m j * opQ m k j))
    have ha_sum : ∑ k : Fin K, a k = vRv - vQv := by
      simp only [a, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib, vRv, vQv]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    have hterm (i k : Fin K) :
        opV m i * opV m k * driftQ id (fun _ => 1) p m i k =
          p.ηw * (opV m i ^ 2 * a k) + p.ηw * (a i * opV m k ^ 2) +
            (p.ηw ^ 2 * (2 * genErrorOP id m + p.σ ^ 2)) * (opV m i ^ 2 * opV m k ^ 2) := by
      rw [driftQ_id p hm i k]
      simp only [a]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [ha_sum, hv2]
    ring
  rw [hQ_sum, hR_sum, genErrorOP_id hm]
  ring

/-- Exact closed scalar ODE for `genErrorOP id (m u)` along any PSD-valued linear-network ODE
trajectory with fixed second-layer weights (`p.ηv = 0`). -/
theorem lin_genErrorOP_hasDerivWithinAt {K M : ℕ} {p : SgdParams} (hηv : p.ηv = 0)
    {m : ℝ → OrderParams K M} {s : Set ℝ} {t : ℝ} (ht : t ∈ s)
    (hval : ∀ u ∈ s, IsValidOP (m u))
    (hd : HasDerivWithinAt m (driftField id (fun _ => 1) p (m t)) s t) :
    let vSq := opV (m t) ⬝ᵥ opV (m t)
    HasDerivWithinAt (fun u => genErrorOP id (m u))
      (-p.ηw * vSq * (2 - p.ηw * vSq) * genErrorOP id (m t) +
        (1 / 2 : ℝ) * p.ηw ^ 2 * vSq ^ 2 * p.σ ^ 2) s t := by
  intro vSq
  have hv := hasDerivWithinAt_opV_zero hηv hd
  have hvS (n : Fin M) : HasDerivWithinAt (fun u => opVStar (m u) n) 0 s t := by
    have h : HasDerivWithinAt (fun u => opVStar (m u) n)
        (opVStar (driftField id (fun _ => 1) p (m t)) n) s t := by
      simpa only [opVStar_apply] using
        hasDerivWithinAt_pi.mp hd (Sum.inr (Sum.inr (Sum.inr (Sum.inl n))))
    rwa [opVStar_driftField, Pi.zero_apply] at h
  have hT (n l : Fin M) : HasDerivWithinAt (fun u => opT (m u) n l) 0 s t := by
    have h : HasDerivWithinAt (fun u => opT (m u) n l)
        (opT (driftField id (fun _ => 1) p (m t)) n l) s t := by
      simpa only [opT_apply] using
        hasDerivWithinAt_pi.mp hd (Sum.inr (Sum.inr (Sum.inl (n, l))))
    rwa [opT_driftField, Matrix.zero_apply] at h
  have hQ (i k : Fin K) : HasDerivWithinAt (fun u => opQ (m u) i k)
      (driftQ id (fun _ => 1) p (m t) i k) s t := by
    simpa only [opQ_apply, ← opQ_driftField id (fun _ => 1) p (m t)] using
      hasDerivWithinAt_pi.mp hd (Sum.inr (Sum.inl (i, k)))
  have hR (i : Fin K) (n : Fin M) : HasDerivWithinAt (fun u => opR (m u) i n)
      (driftR id (fun _ => 1) p (m t) i n) s t := by
    simpa only [opR_apply, ← opR_driftField id (fun _ => 1) p (m t)] using
      hasDerivWithinAt_pi.mp hd (Sum.inl (i, n))
  have hdQ := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivWithinAt.fun_sum (u := Finset.univ) fun k _ =>
      (((hv i).mul (hv k)).mul (hQ i k)).congr_deriv (by ring :
        (0 * opV (m t) k + opV (m t) i * 0) * opQ (m t) i k +
          opV (m t) i * opV (m t) k * driftQ id (fun _ => 1) p (m t) i k =
        opV (m t) i * opV (m t) k * driftQ id (fun _ => 1) p (m t) i k)
  have hdT := HasDerivWithinAt.fun_sum (u := Finset.univ) fun n _ =>
    HasDerivWithinAt.fun_sum (u := Finset.univ) fun l _ =>
      (((hvS n).mul (hvS l)).mul (hT n l)).congr_deriv (by ring :
        (0 * opVStar (m t) l + opVStar (m t) n * 0) * opT (m t) n l +
          opVStar (m t) n * opVStar (m t) l * 0 = 0)
  have hdR := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivWithinAt.fun_sum (u := Finset.univ) fun n _ =>
      (((hv i).mul (hvS n)).mul (hR i n)).congr_deriv (by ring :
        (0 * opVStar (m t) n + opV (m t) i * 0) * opR (m t) i n +
          opV (m t) i * opVStar (m t) n * driftR id (fun _ => 1) p (m t) i n =
        opV (m t) i * opVStar (m t) n * driftR id (fun _ => 1) p (m t) i n)
  have hpoly := ((hdQ.const_mul (1 / 2 : ℝ)).add (hdT.const_mul (1 / 2 : ℝ))).sub hdR
  refine (hpoly.congr (fun u hu => genErrorOP_id (hval u hu))
    (genErrorOP_id (hval t ht))).congr_deriv ?_
  simp only [Finset.sum_const_zero, mul_zero, add_zero]
  exact lin_genError_drift_algebra p (hval t ht)

private lemma eq_of_hasDerivWithinAt_zero_Ici {f : ℝ → ℝ}
    (hf : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f 0 (Ici 0) t) {α : ℝ} (hα : 0 ≤ α) :
    f α = f 0 := by
  have h := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := fun _ => (0 : ℝ)) (C := 0) hf (fun _ _ => by simp)
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hα)
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  exact h

/-- When `p.ηv = 0`, `opV (m α)` is constant along any ODE trajectory on `[0, ∞)`, for arbitrary
activations `g, g' : ℝ → ℝ`. -/
theorem opV_eq_init {K M : ℕ} {g g' : ℝ → ℝ} {p : SgdParams} (hηv : p.ηv = 0)
    {m : ℝ → OrderParams K M}
    (hd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt m (driftField g g' p (m t)) (Ici 0) t)
    {α : ℝ} (hα : 0 ≤ α) :
    opV (m α) = opV (m 0) := by
  ext i
  exact eq_of_hasDerivWithinAt_zero_Ici (f := fun t => opV (m t) i)
    (fun t ht => hasDerivWithinAt_opV_zero hηv (hd t ht) i) hα

/-- Exact closed-form generalization-error trajectory for a linear network with fixed second-layer
weights (`p.ηv = 0`) whenever `ηw * (v(0) ⬝ᵥ v(0)) ≠ 2` (valid for all `σ : ℝ` and `α ≥ 0`). -/
theorem lin_genError_trajectory {K M : ℕ} {p : SgdParams} (hηv : p.ηv = 0)
    {m : ℝ → OrderParams K M} (hval : ∀ t ∈ Ici (0 : ℝ), IsValidOP (m t))
    (hd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt m (driftField id (fun _ => 1) p (m t)) (Ici 0) t)
    (hne : p.ηw * (opV (m 0) ⬝ᵥ opV (m 0)) ≠ 2) {α : ℝ} (hα : 0 ≤ α) :
    let vSq := opV (m 0) ⬝ᵥ opV (m 0)
    let a := p.ηw * vSq * (2 - p.ηw * vSq)
    genErrorOP id (m α) = linEgAsymp p.ηw vSq p.σ +
      Real.exp (-a * α) * (genErrorOP id (m 0) - linEgAsymp p.ηw vSq p.σ) := by
  intro vSq a
  set eStar := linEgAsymp p.ηw vSq p.σ
  have hden : 4 - 2 * p.ηw * vSq ≠ 0 := fun h => hne (by linarith only [h])
  have hfp : a * eStar = (1 / 2 : ℝ) * p.ηw ^ 2 * vSq ^ 2 * p.σ ^ 2 := by
    simp only [a, eStar, linEgAsymp_def]
    rw [mul_div_assoc', div_eq_iff hden]
    ring
  let φ : ℝ → ℝ := fun t => Real.exp (a * t) * (genErrorOP id (m t) - eStar)
  have hφd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt φ 0 (Ici 0) t := fun t ht => by
    have he := lin_genErrorOP_hasDerivWithinAt hηv ht hval (hd t ht)
    rw [opV_eq_init hηv hd ht] at he
    have hexp : HasDerivWithinAt (fun u : ℝ => Real.exp (a * u)) (Real.exp (a * t) * a)
        (Ici 0) t := by
      have h := ((hasDerivAt_id t).const_mul a).exp.hasDerivWithinAt (s := Ici 0)
      simp only [id_eq, mul_one] at h
      exact h
    refine (hexp.mul (he.sub_const eStar)).congr_deriv ?_
    change Real.exp (a * t) * a * (genErrorOP id (m t) - eStar) +
      Real.exp (a * t) * (-p.ηw * vSq * (2 - p.ηw * vSq) * genErrorOP id (m t) +
        (1 / 2 : ℝ) * p.ηw ^ 2 * vSq ^ 2 * p.σ ^ 2) = 0
    rw [← hfp]
    simp only [a]
    ring
  have hc := eq_of_hasDerivWithinAt_zero_Ici hφd hα
  simp only [φ, mul_zero, Real.exp_zero, one_mul] at hc
  have hmul := congrArg (Real.exp (-a * α) * ·) hc
  rw [← mul_assoc, ← Real.exp_add, show -a * α + a * α = 0 by ring, Real.exp_zero,
    one_mul] at hmul
  linarith only [hmul]

/-- Exact linear-growth trajectory at the critical threshold `ηw * (v(0) ⬝ᵥ v(0)) = 2`. -/
theorem lin_genError_trajectory_crit {K M : ℕ} {p : SgdParams} (hηv : p.ηv = 0)
    {m : ℝ → OrderParams K M} (hval : ∀ t ∈ Ici (0 : ℝ), IsValidOP (m t))
    (hd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt m (driftField id (fun _ => 1) p (m t)) (Ici 0) t)
    (hcrit : p.ηw * (opV (m 0) ⬝ᵥ opV (m 0)) = 2) {α : ℝ} (hα : 0 ≤ α) :
    genErrorOP id (m α) = genErrorOP id (m 0) + 2 * p.σ ^ 2 * α := by
  let φ : ℝ → ℝ := fun t => genErrorOP id (m t) - (2 * p.σ ^ 2) * t
  have hφd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt φ 0 (Ici 0) t := fun t ht => by
    have he := lin_genErrorOP_hasDerivWithinAt hηv ht hval (hd t ht)
    rw [opV_eq_init hηv hd ht] at he
    have hl : HasDerivWithinAt (fun u : ℝ => (2 * p.σ ^ 2) * u) (2 * p.σ ^ 2) (Ici 0) t := by
      have h := ((hasDerivAt_id t).const_mul (2 * p.σ ^ 2)).hasDerivWithinAt (s := Ici 0)
      simp only [id_eq, mul_one] at h
      exact h
    refine (he.sub hl).congr_deriv ?_
    have hsq : p.ηw ^ 2 * (opV (m 0) ⬝ᵥ opV (m 0)) ^ 2 = 4 := by
      rw [← mul_pow, hcrit]
      norm_num
    rw [show -p.ηw * (opV (m 0) ⬝ᵥ opV (m 0)) = -(p.ηw * (opV (m 0) ⬝ᵥ opV (m 0))) by ring,
      hcrit, show (1 / 2 : ℝ) * p.ηw ^ 2 * (opV (m 0) ⬝ᵥ opV (m 0)) ^ 2 * p.σ ^ 2 =
        (1 / 2 : ℝ) * (p.ηw ^ 2 * (opV (m 0) ⬝ᵥ opV (m 0)) ^ 2) * p.σ ^ 2 by ring, hsq]
    ring
  have hc := eq_of_hasDerivWithinAt_zero_Ici hφd hα
  simp only [φ, mul_zero, sub_zero] at hc
  linarith only [hc]

/-- Exact exponential convergence of linear-network generalization error on
`0 < ηw * (v(0) ⬝ᵥ v(0)) < 2` (valid for all `σ : ℝ`). -/
theorem lin_genError_tendsto {K M : ℕ} {p : SgdParams} (hηv : p.ηv = 0)
    {m : ℝ → OrderParams K M} (hval : ∀ t ∈ Ici (0 : ℝ), IsValidOP (m t))
    (hd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt m (driftField id (fun _ => 1) p (m t)) (Ici 0) t)
    (hpos : 0 < p.ηw * (opV (m 0) ⬝ᵥ opV (m 0))) (hlt : p.ηw * (opV (m 0) ⬝ᵥ opV (m 0)) < 2) :
    Tendsto (fun α => genErrorOP id (m α)) atTop
      (𝓝 (linEgAsymp p.ηw (opV (m 0) ⬝ᵥ opV (m 0)) p.σ)) := by
  set vSq := opV (m 0) ⬝ᵥ opV (m 0)
  set a := p.ηw * vSq * (2 - p.ηw * vSq)
  have ha : 0 < a := mul_pos hpos (by linarith only [hlt])
  have hexp : Tendsto (fun α : ℝ => Real.exp (-a * α)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
  have hlim : Tendsto (fun α : ℝ => linEgAsymp p.ηw vSq p.σ +
      Real.exp (-a * α) * (genErrorOP id (m 0) - linEgAsymp p.ηw vSq p.σ)) atTop
      (𝓝 (linEgAsymp p.ηw vSq p.σ)) := by
    simpa using (tendsto_const_nhds (x := linEgAsymp p.ηw vSq p.σ)).add
      (hexp.mul_const (genErrorOP id (m 0) - linEgAsymp p.ηw vSq p.σ))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with α hα
  exact (lin_genError_trajectory hηv hval hd hlt.ne hα).symm

/-- Divergence of linear-network generalization error to `+∞` at and above the stability threshold
`ηw * (v(0) ⬝ᵥ v(0)) ≥ 2` whenever `σ ≠ 0`. -/
theorem lin_genError_tendsto_atTop {K M : ℕ} {p : SgdParams} (hηv : p.ηv = 0)
    {m : ℝ → OrderParams K M} (hval : ∀ t ∈ Ici (0 : ℝ), IsValidOP (m t))
    (hd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt m (driftField id (fun _ => 1) p (m t)) (Ici 0) t)
    (hge : 2 ≤ p.ηw * (opV (m 0) ⬝ᵥ opV (m 0))) (hσ : p.σ ≠ 0) :
    Tendsto (fun α => genErrorOP id (m α)) atTop atTop := by
  have hσ2 : 0 < p.σ ^ 2 := sq_pos_of_ne_zero hσ
  rcases eq_or_lt_of_le hge with hcrit | hgt
  · have hlim : Tendsto (fun α : ℝ => genErrorOP id (m 0) + 2 * p.σ ^ 2 * α) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop (by linarith only [hσ2]))
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with α hα
    exact (lin_genError_trajectory_crit hηv hval hd hcrit.symm hα).symm
  · set vSq := opV (m 0) ⬝ᵥ opV (m 0)
    set a := p.ηw * vSq * (2 - p.ηw * vSq)
    have hna : 0 < -a := by
      have : a < 0 := mul_neg_of_pos_of_neg (by linarith only [hgt]) (by linarith only [hgt])
      linarith only [this]
    have heStar_neg : linEgAsymp p.ηw vSq p.σ < 0 := by
      rw [linEgAsymp_def]
      exact div_neg_of_pos_of_neg (mul_pos (by linarith only [hgt]) hσ2) (by linarith only [hgt])
    have hdiff_pos : 0 < genErrorOP id (m 0) - linEgAsymp p.ηw vSq p.σ := by
      linarith only [genErrorOP_nonneg id (m 0), heStar_neg]
    have hexp : Tendsto (fun α : ℝ => Real.exp (-a * α)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hna)
    have hlim : Tendsto (fun α : ℝ => linEgAsymp p.ηw vSq p.σ +
        Real.exp (-a * α) * (genErrorOP id (m 0) - linEgAsymp p.ηw vSq p.σ)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (hexp.atTop_mul_const hdiff_pos)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with α hα
    exact (lin_genError_trajectory hηv hval hd hgt.ne' hα).symm

end ScalarDynamics

/-! ## 2. Soft Committee Machine Width Scaling and Two-Layer Readout Drift -/

section WidthScalingAndTwoLayer

/-- Strict monotonicity of `linEgAsymp η · σ` in `vSq` on the stability region `η * v₂ < 2`
when `η > 0` and `σ ≠ 0`. -/
theorem linEgAsymp_strictMono {η σ v₁ v₂ : ℝ} (hη : 0 < η) (hσ : σ ≠ 0)
    (hv : v₁ < v₂) (hlt : η * v₂ < 2) :
    linEgAsymp η v₁ σ < linEgAsymp η v₂ σ := by
  have hd2 : 0 < 4 - 2 * η * v₂ := by linarith only [hlt]
  have hd1 : 0 < 4 - 2 * η * v₁ := by
    have := mul_lt_mul_of_pos_left hv hη
    linarith only [hlt, this]
  simp only [linEgAsymp_def]
  rw [div_lt_div_iff₀ hd1 hd2]
  have hdiff : η * v₂ * σ ^ 2 * (4 - 2 * η * v₁) - η * v₁ * σ ^ 2 * (4 - 2 * η * v₂) =
      4 * η * σ ^ 2 * (v₂ - v₁) := by ring
  have hpos : 0 < 4 * η * σ ^ 2 * (v₂ - v₁) :=
    mul_pos (mul_pos (by linarith only [hη]) (sq_pos_of_ne_zero hσ)) (by linarith only [hv])
  linarith only [hdiff, hpos]

/-- For an unnormalized linear soft committee machine (`v = 1`), `linEgAsymp η K σ` is strictly
increasing in the student width `K` on the stability region `η * K < 2` when `η > 0` and `σ ≠ 0`. -/
theorem lin_scm_eg_strictMono_K {η σ : ℝ} (hη : 0 < η) (hσ : σ ≠ 0)
    {K₁ K₂ : ℕ} (hK : K₁ < K₂) (hlt : η * (K₂ : ℝ) < 2) :
    linEgAsymp η (K₁ : ℝ) σ < linEgAsymp η (K₂ : ℝ) σ :=
  linEgAsymp_strictMono hη hσ (Nat.cast_lt.mpr hK) hlt

/-- Small-learning-rate expansion of `linEgAsymp`: exact remainder identity and explicit `O(η²)`
bound whenever `η * K ≤ 1`. -/
theorem lin_scm_eg_small_eta (η K σ : ℝ) (h1 : η * K ≤ 1) :
    linEgAsymp η K σ - (1 / 4 : ℝ) * η * σ ^ 2 * K =
        η ^ 2 * σ ^ 2 * K ^ 2 / (4 * (2 - η * K)) ∧
      |linEgAsymp η K σ - (1 / 4 : ℝ) * η * σ ^ 2 * K| ≤
        (σ ^ 2 * K ^ 2 / 4) * η ^ 2 := by
  have hd : 0 < 2 - η * K := by linarith only [h1]
  have hid : linEgAsymp η K σ - (1 / 4 : ℝ) * η * σ ^ 2 * K =
      η ^ 2 * σ ^ 2 * K ^ 2 / (4 * (2 - η * K)) := by
    simp only [linEgAsymp_def]
    rw [show 4 - 2 * η * K = 2 * (2 - η * K) by ring]
    field_simp [hd.ne']
    ring
  refine ⟨hid, ?_⟩
  rw [hid, abs_of_nonneg (by positivity)]
  have hge : (4 : ℝ) ≤ 4 * (2 - η * K) := by linarith only [h1]
  exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) hge).trans_eq (by ring)

/-- Normalized linear soft committee machine (`v_k = 1 / K`, `K ≥ 1`): `v ⬝ᵥ v = 1 / K` and
`linEgAsymp η (v ⬝ᵥ v) σ = η * σ² / (4 * K - 2 * η)`. -/
theorem lin_norm_scm_eg_eq {K : ℕ} (hK : 1 ≤ K) (η σ : ℝ) :
    let v : Fin K → ℝ := fun _ => 1 / (K : ℝ)
    v ⬝ᵥ v = 1 / (K : ℝ) ∧
      linEgAsymp η (v ⬝ᵥ v) σ = η * σ ^ 2 / (4 * (K : ℝ) - 2 * η) := by
  intro v
  have hKp : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hv : v ⬝ᵥ v = 1 / (K : ℝ) := by
    simp only [v, dotProduct, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hKp.ne']
  refine ⟨hv, ?_⟩
  rw [hv, linEgAsymp_def]
  by_cases hd : 4 * (K : ℝ) - 2 * η = 0
  · have hd' : 4 - 2 * η * (1 / (K : ℝ)) = 0 := by
      field_simp [hKp.ne']
      linarith only [hd]
    rw [hd, hd', div_zero, div_zero]
  · have hd' : 4 - 2 * η * (1 / (K : ℝ)) ≠ 0 := fun h => hd (by
      have := congrArg (· * (K : ℝ)) h
      field_simp [hKp.ne'] at this
      linarith only [this])
    field_simp [hKp.ne', hd, hd']

/-- For a `1 / K`-normalized linear soft committee machine, `linEgAsymp η (1 / K) σ` strictly
decreases with `K` on `η < 2 * K₁` when `K₁ ≥ 1`, `η > 0`, and `σ ≠ 0`. -/
theorem lin_norm_scm_eg_strictAnti_K {η σ : ℝ} (hη : 0 < η) (hσ : σ ≠ 0)
    {K₁ K₂ : ℕ} (hK₁ : 1 ≤ K₁) (hK : K₁ < K₂) (hlt : η < 2 * (K₁ : ℝ)) :
    linEgAsymp η (1 / (K₂ : ℝ)) σ < linEgAsymp η (1 / (K₁ : ℝ)) σ := by
  have hK₁p : (0 : ℝ) < (K₁ : ℝ) := Nat.cast_pos.mpr hK₁
  refine linEgAsymp_strictMono hη hσ (one_div_lt_one_div_of_lt hK₁p (Nat.cast_lt.mpr hK)) ?_
  rw [mul_one_div, div_lt_iff₀ hK₁p]
  exact hlt

/-- Two-layer linear readout drift identity: at any valid `m` with `driftR = 0`, `ηw ≠ 0`, and
`opV m ≠ 0`, `∑_i v_i f_v(i) = -2 * ηv * genErrorOP id m`. -/
theorem lin_two_layer_v_dot_driftV {K M : ℕ} {p : SgdParams} (hηw : p.ηw ≠ 0)
    {m : OrderParams K M} (hm : IsValidOP m) (hv : opV m ≠ 0)
    (hR : driftR id (fun _ => 1) p m = 0) :
    ∑ i : Fin K, opV m i * driftV id p m i = -2 * p.ηv * genErrorOP id m := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin K, opV m i₀ ≠ 0 := Function.ne_iff.mp hv
  have hvR (n : Fin M) :
      ∑ j : Fin K, opV m j * opR m j n = ∑ l : Fin M, opVStar m l * opT m n l := by
    have h := congrFun (congrFun hR i₀) n
    rw [driftR_id p hm i₀ n, Matrix.zero_apply] at h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero hηw hi₀))).symm
  have hsumR : ∑ i : Fin K, ∑ n : Fin M, opV m i * opVStar m n * opR m i n =
      ∑ n : Fin M, ∑ l : Fin M, opVStar m n * opVStar m l * opT m n l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [show ∑ i : Fin K, opV m i * opVStar m n * opR m i n =
        opVStar m n * ∑ i : Fin K, opV m i * opR m i n by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring,
      hvR n, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hlhs : ∑ i : Fin K, opV m i * driftV id p m i =
      p.ηv * ((∑ i : Fin K, ∑ n : Fin M, opV m i * opVStar m n * opR m i n) -
        (∑ i : Fin K, ∑ j : Fin K, opV m i * opV m j * opQ m i j)) := by
    simp_rw [driftV_id p hm]
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hlhs, genErrorOP_id hm, hsumR]
  ring

/-- Non-vacuity witness: for `K = M = 1` and `p = ⟨1, 0, 0⟩`, the explicit PSD-valued trajectory
`m(t) = (1, e^{-t} • 1 + 1, 1, 1, 1)` solves the linear ODE on `[0, ∞)` with
`genErrorOP id (m 0) = 1 / 2` and converges to `linEgAsymp 1 1 0 = 0`. -/
private example :
    ∃ m : ℝ → OrderParams 1 1,
      (∀ t ∈ Ici (0 : ℝ), IsValidOP (m t)) ∧
      genErrorOP id (m 0) = 1 / 2 ∧
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt m (driftField id (fun _ => 1) ⟨1, 0, 0⟩ (m t)) (Ici 0) t) ∧
      Tendsto (fun α => genErrorOP id (m α)) atTop (𝓝 0) := by
  let m : ℝ → OrderParams 1 1 := fun t =>
    mkOrderParams 1 (Real.exp (-t) • (1 : Matrix (Fin 1) (Fin 1) ℝ) + 1) 1 (fun _ => 1) (fun _ => 1)
  have hval (t : ℝ) : IsValidOP (m t) := by
    have hdiag := Matrix.fromBlocks_posSemidef_diagonal
      (Real.exp (-t) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (Matrix.PosSemidef.one.smul (Real.exp_pos (-t)).le) Matrix.PosSemidef.one
    let L : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromBlocks 1 1 0 1
    have hcov : L * Matrix.fromBlocks (Real.exp (-t) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 1 * Lᴴ =
        opCov (m t) := by
      simp only [L, m, opCov_def, opQ_mk, opR_mk, opT_mk,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.fromBlocks_transpose,
        Matrix.transpose_one, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [isValidOP_iff, ← hcov]
    exact hdiag.mul_mul_conjTranspose_same L
  have heg (t : ℝ) : genErrorOP id (m t) = Real.exp (-t) / 2 := by
    rw [genErrorOP_id (hval t)]
    simp only [m, opQ_mk, opR_mk, opT_mk, opV_mk, opVStar_mk, Fin.sum_univ_one, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    ring
  have hd (t : ℝ) (_ : t ∈ Ici (0 : ℝ)) :
      HasDerivWithinAt m (driftField id (fun _ => 1) ⟨1, 0, 0⟩ (m t)) (Ici 0) t := by
    refine hasDerivWithinAt_pi.mpr fun idx => ?_
    rcases idx with ⟨i, n⟩ | (⟨i, k⟩ | (⟨_, _⟩ | (_ | i)))
    · obtain rfl := Subsingleton.elim i 0
      obtain rfl := Subsingleton.elim n 0
      have h0 : driftR id (fun _ => 1) ⟨1, 0, 0⟩ (m t) 0 0 = 0 := by
        rw [driftR_id _ (hval t)]
        simp only [m, opR_mk, opT_mk, opV_mk, opVStar_mk, Fin.sum_univ_one, Matrix.one_apply_eq]
        ring
      simp only [← opR_apply, m, opR_mk, opR_driftField, h0]
      exact hasDerivWithinAt_const t (Ici 0) _
    · obtain rfl := Subsingleton.elim i 0
      obtain rfl := Subsingleton.elim k 0
      have hQd : driftQ id (fun _ => 1) ⟨1, 0, 0⟩ (m t) 0 0 = -Real.exp (-t) := by
        rw [driftQ_id _ (hval t), heg t]
        simp only [m, opQ_mk, opR_mk, opV_mk, opVStar_mk, Fin.sum_univ_one, Matrix.add_apply,
          Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
        ring
      simp only [← opQ_apply, m, opQ_mk, opQ_driftField, hQd, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul]
      exact ((((hasDerivAt_id' t).neg.exp.mul_const 1).add_const 1).congr_deriv
        (by simp)).hasDerivWithinAt
    · simp only [← opT_apply, m, opT_mk, opT_driftField, Matrix.zero_apply]
      exact hasDerivWithinAt_const t (Ici 0) _
    · simp only [← opVStar_apply, m, opVStar_mk, opVStar_driftField, Pi.zero_apply]
      exact hasDerivWithinAt_const t (Ici 0) _
    · simp only [← opV_apply, m, opV_mk, opV_driftField,
        driftV_of_etaV_zero id (p := ⟨1, 0, 0⟩) rfl, Pi.zero_apply]
      exact hasDerivWithinAt_const t (Ici 0) _
  have hv0 : opV (m 0) ⬝ᵥ opV (m 0) = 1 := by
    simp only [m, opV_mk, dotProduct, Fin.sum_univ_one]
    norm_num
  have hpos : 0 < (1 : ℝ) * (opV (m 0) ⬝ᵥ opV (m 0)) := by
    rw [hv0]
    norm_num
  have hlt : (1 : ℝ) * (opV (m 0) ⬝ᵥ opV (m 0)) < 2 := by
    rw [hv0]
    norm_num
  have hlim := lin_genError_tendsto rfl (fun t _ => hval t) hd hpos hlt
  rw [hv0, linEgAsymp_def] at hlim
  have h0val : (1 : ℝ) * 1 * 0 ^ 2 / (4 - 2 * 1 * 1) = 0 := by norm_num
  rw [h0val] at hlim
  exact ⟨m, fun t _ => hval t, by rw [heg 0, neg_zero, Real.exp_zero], hd, hlim⟩

end WidthScalingAndTwoLayer

end Cslib.MachineLearning.OnlineSGD
