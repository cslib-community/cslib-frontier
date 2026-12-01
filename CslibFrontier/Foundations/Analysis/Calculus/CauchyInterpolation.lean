/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cauchy Remainder Theorem for Lagrange Interpolation

This module formalizes classical real-analysis results directly from Mathlib's Rolle's theorem
(`exists_deriv_eq_zero`) and Lagrange interpolation (`Lagrange.interpolate`), together with a
self-contained exponential-sum approximation corollary:

1. **Iterated Rolle's theorem** (`Cslib.Analysis.exists_iteratedDeriv_eq_zero_of_zeros`): by
   induction on the derivative order, if `g : ℝ → ℝ` is `C^(n + 1)` and vanishes at `n + 2`
   strictly increasing points `t 0 < t 1 < ⋯ < t (Fin.last (n + 1))`, then
   `iteratedDeriv (n + 1) g` vanishes at some strictly interior point
   `ξ ∈ (t 0, t (Fin.last (n + 1)))`.
2. **Cauchy remainder formula for Lagrange interpolation**
   (`Cslib.Analysis.exists_sub_interpolate_eq_iteratedDeriv`): for `f : ℝ → ℝ` of class
   `C^(d + 1)`, strictly increasing nodes `nodes : Fin (d + 1) → ℝ`, and any `x : ℝ`, applying
   iterated Rolle's theorem to `t ↦ f t - p.eval t - c * w.eval t` (with Lagrange interpolant `p`,
   monic nodal polynomial `w = Lagrange.nodal Finset.univ nodes`, and
   `c = (f x - p.eval x) / w.eval x` when `x` is not a node) yields
   `ξ ∈ [min x (nodes 0), max x (nodes (Fin.last d))]` such that
   `f x - p.eval x = (iteratedDeriv (d + 1) f ξ / (d + 1)!) * ∏ i, (x - nodes i)`. Analytic
   iterated derivatives of real polynomials are evaluated via a single bridge to
   `Polynomial.derivative^[n]`, using Mathlib's `Polynomial.iterate_derivative_eq_zero` and
   `Polynomial.coeff_iterate_derivative`.
3. **Exponential-sum uniform interpolation bound on `[0, 1]`**
   (`Cslib.Analysis.abs_sub_interpolate_expSum_le`): a direct self-contained corollary of the
   Cauchy remainder formula for real-valued finite exponential sums
   `f(θ) = (∑ r ∈ S, c r * Complex.exp (Complex.I * (ω r * θ))).re`, interpolating at `d` equally
   spaced nodes `i / d ∈ [0, 1)` together with an anchor node `m ≥ 1` (for any `d : ℕ`).

## Main results

* `Cslib.Analysis.exists_iteratedDeriv_eq_zero_of_zeros`: iterated Rolle's theorem with an
  interior zero in `(t 0, t (Fin.last (n + 1)))`.
* `Cslib.Analysis.exists_sub_interpolate_eq_iteratedDeriv`: Cauchy remainder formula for
  Lagrange interpolation.
* `Cslib.Analysis.abs_sub_interpolate_expSum_le`: uniform approximation bound on `[0, 1]`
  for finite exponential sums with an anchor node at `m ≥ 1`.
-/

public section

namespace Cslib.Analysis

open Polynomial Finset
open scoped Polynomial

/-- **Iterated Rolle's theorem**: if `g : ℝ → ℝ` is `C^(n + 1)` and vanishes at `n + 2` strictly
increasing points `t 0 < t 1 < ⋯ < t (Fin.last (n + 1))`, then `iteratedDeriv (n + 1) g` has a
zero in the open interval `(t 0, t (Fin.last (n + 1)))`. -/
theorem exists_iteratedDeriv_eq_zero_of_zeros :
    ∀ {n : ℕ} {g : ℝ → ℝ} {t : Fin (n + 2) → ℝ},
      ContDiff ℝ (n + 1) g →
      StrictMono t →
      (∀ i, g (t i) = 0) →
      ∃ ξ ∈ Set.Ioo (t 0) (t (Fin.last (n + 1))), iteratedDeriv (n + 1) g ξ = 0
  | 0, g, t, hg, ht, hz => by
      have hdiff : Differentiable ℝ g := hg.differentiable one_ne_zero
      obtain ⟨ξ, hξ, hzero⟩ := exists_deriv_eq_zero
        (ht (by decide : (0 : Fin 2) < Fin.last 1))
        hdiff.continuous.continuousOn ((hz 0).trans (hz (Fin.last 1)).symm)
      exact ⟨ξ, hξ, by simpa [iteratedDeriv_one] using hzero⟩
  | n + 1, g, t, hg, ht, hz => by
      have hdiff : Differentiable ℝ g := hg.differentiable (by norm_num)
      have hstep : ∀ i : Fin (n + 2),
          ∃ s ∈ Set.Ioo (t i.castSucc) (t i.succ), deriv g s = 0 := fun i =>
        exists_deriv_eq_zero (ht Fin.castSucc_lt_succ) hdiff.continuous.continuousOn
          ((hz i.castSucc).trans (hz i.succ).symm)
      choose s hs hds using hstep
      have hs_mono : StrictMono s := fun i j hij => by
        have h1 : s i < t i.succ := (hs i).2
        have h2 : t i.succ ≤ t j.castSucc :=
          ht.monotone (show (i : ℕ) + 1 ≤ (j : ℕ) from hij)
        have h3 : t j.castSucc < s j := (hs j).1
        linarith
      have hdg : ContDiff ℝ (n + 1) (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
      obtain ⟨ξ, hξ, hzero⟩ := exists_iteratedDeriv_eq_zero_of_zeros hdg hs_mono hds
      refine ⟨ξ, ⟨?_, ?_⟩, ?_⟩
      · exact lt_trans (by simpa only [Fin.castSucc_zero] using (hs 0).1) hξ.1
      · exact lt_trans hξ.2 (by simpa only [Fin.succ_last] using (hs (Fin.last (n + 1))).2)
      · rwa [iteratedDeriv_succ']

/-- Analytic `iteratedDeriv` of `p.eval` agrees with evaluation of the formal iterated polynomial
derivative `Polynomial.derivative^[n] p`. -/
private theorem iteratedDeriv_eval (n : ℕ) (p : ℝ[X]) (x : ℝ) :
    iteratedDeriv n (fun t => p.eval t) x = (Polynomial.derivative^[n] p).eval x := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hderiv : deriv (fun t => p.eval t) = fun t => p.derivative.eval t :=
      funext fun t => p.deriv
    rw [hderiv, ih]

/-- Helper: every real polynomial is `C^n` as a function `ℝ → ℝ`. -/
private theorem contDiff_eval_poly (p : ℝ[X]) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun t : ℝ => p.eval t) := by
  simpa [Polynomial.aeval_def] using Polynomial.contDiff_aeval (𝕜 := ℝ) p n

/-- **Cauchy remainder theorem for Lagrange interpolation**: for `f : ℝ → ℝ` of class `C^(d + 1)`,
strictly increasing nodes `nodes : Fin (d + 1) → ℝ`, and any point `x : ℝ`, letting
`p = Lagrange.interpolate Finset.univ nodes (fun i => f (nodes i))`, there exists
`ξ ∈ [min x (nodes 0), max x (nodes (Fin.last d))]` such that
`f x - p.eval x = (iteratedDeriv (d + 1) f ξ / (d + 1)!) * ∏ i, (x - nodes i)`. -/
theorem exists_sub_interpolate_eq_iteratedDeriv {d : ℕ} {f : ℝ → ℝ}
    {nodes : Fin (d + 1) → ℝ} (hf : ContDiff ℝ (d + 1) f) (hnodes : StrictMono nodes) (x : ℝ) :
    ∃ ξ ∈ Set.Icc (min x (nodes 0)) (max x (nodes (Fin.last d))),
      f x - (Lagrange.interpolate Finset.univ nodes (fun i => f (nodes i))).eval x =
        (iteratedDeriv (d + 1) f ξ / ((d + 1).factorial : ℝ)) *
          ∏ i : Fin (d + 1), (x - nodes i) := by
  let fvals : Fin (d + 1) → ℝ := fun i => f (nodes i)
  let p : ℝ[X] := Lagrange.interpolate Finset.univ nodes fvals
  by_cases hx : ∃ i : Fin (d + 1), x = nodes i
  · obtain ⟨i, rfl⟩ := hx
    have hval : p.eval (nodes i) = f (nodes i) :=
      Lagrange.eval_interpolate_at_node fvals hnodes.injective.injOn (Finset.mem_univ i)
    have hprod : ∏ j : Fin (d + 1), (nodes i - nodes j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    refine ⟨nodes i, ⟨min_le_left _ _, le_max_left _ _⟩, ?_⟩
    rw [hval, sub_self, hprod, mul_zero]
  · push Not at hx
    let w : ℝ[X] := Lagrange.nodal Finset.univ nodes
    have hw_eval : ∀ t, w.eval t = ∏ i : Fin (d + 1), (t - nodes i) := fun t => by
      simp [w, Lagrange.eval_nodal]
    have hwx_ne : w.eval x ≠ 0 := by
      rw [hw_eval]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hx i)
    let c : ℝ := (f x - p.eval x) / w.eval x
    let g : ℝ → ℝ := fun t => f t - p.eval t - c * w.eval t
    have hp_cd : ContDiff ℝ (d + 1) (fun t => p.eval t) := contDiff_eval_poly p _
    have hw_cd : ContDiff ℝ (d + 1) (fun t => w.eval t) := contDiff_eval_poly w _
    have hg : ContDiff ℝ (d + 1) g := (hf.sub hp_cd).sub (contDiff_const.mul hw_cd)
    -- Build the `d + 2` distinct roots of `g` and sort them strictly increasingly.
    let pts : Fin (d + 2) → ℝ := Fin.snoc nodes x
    have hpts_inj : Function.Injective pts := by
      intro a b
      refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) b
      · intro _; rfl
      · intro hab
        simp only [pts, Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact absurd hab (hx j)
      · intro hab
        simp only [pts, Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact absurd hab.symm (hx i)
      · intro hab
        simp only [pts, Fin.snoc_castSucc] at hab
        exact congrArg Fin.castSucc (hnodes.injective hab)
    let σ : Equiv.Perm (Fin (d + 2)) := Tuple.sort pts
    let t : Fin (d + 2) → ℝ := pts ∘ σ
    have ht_mono : StrictMono t := (Tuple.monotone_sort pts).strictMono_of_injective
      (hpts_inj.comp σ.injective)
    have hg_zero : ∀ j : Fin (d + 2), g (t j) = 0 := by
      intro j
      change g (pts (σ j)) = 0
      refine Fin.lastCases ?_ (fun i => ?_) (σ j)
      · simp only [pts, Fin.snoc_last, g, c]
        field_simp [hwx_ne]
        ring
      · simp only [pts, Fin.snoc_castSucc, g]
        have h1 : p.eval (nodes i) = f (nodes i) :=
          Lagrange.eval_interpolate_at_node fvals hnodes.injective.injOn (Finset.mem_univ i)
        have h2 : w.eval (nodes i) = 0 := by
          rw [hw_eval]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
        simp [h1, h2]
    obtain ⟨ξ, hξ, hzero⟩ := exists_iteratedDeriv_eq_zero_of_zeros hg ht_mono hg_zero
    have hmin_le : min x (nodes 0) ≤ t 0 := by
      change min x (nodes 0) ≤ pts (σ 0)
      refine Fin.lastCases ?_ (fun i => ?_) (σ 0)
      · simp [pts]
      · simp only [pts, Fin.snoc_castSucc]
        exact le_trans (min_le_right _ _) (hnodes.monotone (Fin.zero_le i))
    have hmax_ge : t (Fin.last (d + 1)) ≤ max x (nodes (Fin.last d)) := by
      change pts (σ (Fin.last (d + 1))) ≤ max x (nodes (Fin.last d))
      refine Fin.lastCases ?_ (fun i => ?_) (σ (Fin.last (d + 1)))
      · simp [pts]
      · simp only [pts, Fin.snoc_castSucc]
        exact le_trans (hnodes.monotone (Fin.le_last i)) (le_max_right _ _)
    have hp_deg : p.natDegree < d + 1 :=
      Nat.lt_succ_of_le <| Polynomial.natDegree_le_of_degree_le <| by
        simpa only [Finset.card_univ, Fintype.card_fin, add_tsub_cancel_right] using
          Lagrange.degree_interpolate_le (s := Finset.univ) fvals hnodes.injective.injOn
    have hp_deriv : iteratedDeriv (d + 1) (fun t => p.eval t) ξ = 0 := by
      rw [iteratedDeriv_eval, Polynomial.iterate_derivative_eq_zero hp_deg, Polynomial.eval_zero]
    have hw_mon : w.Monic := Lagrange.nodal_monic
    have hw_deg : w.natDegree = d + 1 := by
      simp [w, Lagrange.natDegree_nodal]
    have hw_deriv : iteratedDeriv (d + 1) (fun t => w.eval t) ξ = ((d + 1).factorial : ℝ) := by
      rw [iteratedDeriv_eval]
      have hdeg0 : (Polynomial.derivative^[d + 1] w).natDegree = 0 :=
        Nat.eq_zero_of_le_zero <| (natDegree_iterate_derivative w (d + 1)).trans (by omega)
      have hcoeff : w.coeff (d + 1) = 1 := hw_deg ▸ hw_mon.leadingCoeff
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.eval_C,
        Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, hcoeff,
        nsmul_eq_mul, mul_one]
    have hdg_eq : iteratedDeriv (d + 1) g ξ =
        iteratedDeriv (d + 1) f ξ - c * ((d + 1).factorial : ℝ) := by
      have h1 : iteratedDeriv (d + 1) g ξ =
          iteratedDeriv (d + 1) (fun t => f t - p.eval t) ξ -
            iteratedDeriv (d + 1) (fun t => c * w.eval t) ξ :=
        iteratedDeriv_sub (hf.sub hp_cd).contDiffAt
          (contDiff_const.mul hw_cd).contDiffAt
      have h2 : iteratedDeriv (d + 1) (fun t => f t - p.eval t) ξ =
          iteratedDeriv (d + 1) f ξ - iteratedDeriv (d + 1) (fun t => p.eval t) ξ :=
        iteratedDeriv_sub hf.contDiffAt hp_cd.contDiffAt
      rw [h1, h2, hp_deriv, sub_zero, iteratedDeriv_const_mul_field, hw_deriv]
    rw [hdg_eq] at hzero
    have hfac_ne : ((d + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hc_eq : c = iteratedDeriv (d + 1) f ξ / ((d + 1).factorial : ℝ) := by
      rw [eq_div_iff hfac_ne]
      linarith
    refine ⟨ξ, ⟨le_trans hmin_le hξ.1.le, le_trans hξ.2.le hmax_ge⟩, ?_⟩
    have hfx : f x - p.eval x = c * w.eval x := by
      simp only [c]
      exact (div_mul_cancel₀ _ hwx_ne).symm
    rw [hfx, hc_eq, hw_eval]

/-- The `k`-th iterated derivative of `t ↦ (c * exp (I * (ω * t))).re` is bounded in absolute
value by `‖c‖ * |ω| ^ k`. -/
private theorem abs_iteratedDeriv_re_mul_exp_le (c : ℂ) (ω : ℝ) :
    ∀ (k : ℕ) (t : ℝ),
      |iteratedDeriv k (fun s : ℝ => (c * Complex.exp (Complex.I * ((ω * s : ℝ) : ℂ))).re) t| ≤
        ‖c‖ * |ω| ^ k := by
  intro k
  -- Express as real part of the `k`-th complex derivative `c * (I * ω) ^ k * exp (I * ω * t)`.
  have hderiv : ∀ (n : ℕ) (a : ℂ) (t : ℝ),
      iteratedDeriv n (fun s : ℝ => (a * Complex.exp (Complex.I * ((ω * s : ℝ) : ℂ))).re) t =
        (a * (Complex.I * (ω : ℂ)) ^ n *
          Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))).re := by
    intro n
    induction n with
    | zero => intro a t; simp
    | succ n ih =>
      intro a t
      rw [iteratedDeriv_succ']
      have h1 : ∀ s : ℝ,
          deriv (fun u : ℝ => (a * Complex.exp (Complex.I * ((ω * u : ℝ) : ℂ))).re) s =
            ((a * (Complex.I * (ω : ℂ))) *
              Complex.exp (Complex.I * ((ω * s : ℝ) : ℂ))).re := by
        intro s
        have hlin : HasDerivAt (fun u : ℝ => Complex.I * ((ω * u : ℝ) : ℂ))
            (Complex.I * (ω : ℂ)) s := by
          have h0 : HasDerivAt (fun u : ℝ => ((ω * u : ℝ) : ℂ)) ((ω : ℂ)) s := by
            have := ((hasDerivAt_id s).const_mul ω).ofReal_comp
            simpa using this
          simpa using h0.const_mul Complex.I
        have hexp : HasDerivAt
            (fun u : ℝ => a * Complex.exp (Complex.I * ((ω * u : ℝ) : ℂ)))
            (a * (Complex.exp (Complex.I * ((ω * s : ℝ) : ℂ)) * (Complex.I * (ω : ℂ)))) s :=
          (hlin.cexp).const_mul a
        have hre : HasDerivAt
            (fun u : ℝ => (a * Complex.exp (Complex.I * ((ω * u : ℝ) : ℂ))).re)
            (a * (Complex.exp (Complex.I * ((ω * s : ℝ) : ℂ)) * (Complex.I * (ω : ℂ)))).re s :=
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hexp
        rw [hre.deriv]
        congr 1
        ring
      have hfun : deriv (fun u : ℝ => (a * Complex.exp (Complex.I * ((ω * u : ℝ) : ℂ))).re) =
          fun s : ℝ => ((a * (Complex.I * (ω : ℂ))) *
            Complex.exp (Complex.I * ((ω * s : ℝ) : ℂ))).re := funext h1
      rw [hfun, ih (a * (Complex.I * (ω : ℂ))) t]
      congr 1
      ring
  intro t
  rw [hderiv k c t]
  calc |(c * (Complex.I * (ω : ℂ)) ^ k * Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))).re|
      ≤ ‖c * (Complex.I * (ω : ℂ)) ^ k * Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))‖ :=
        Complex.abs_re_le_norm _
    _ = ‖c‖ * ‖(Complex.I * (ω : ℂ)) ^ k‖ * ‖Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))‖ := by
        simp
    _ = ‖c‖ * |ω| ^ k := by
        have hexp1 : ‖Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))‖ = 1 := by
          rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
        rw [hexp1, mul_one, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs]

/-- **Exponential-sum Lagrange interpolation bound on `[0, 1]`**:
Given a real-valued finite exponential sum `f(θ) = Re (∑_{r ∈ S} c_r exp(i ω_r θ))`,
degree `d : ℕ`, and `m ≥ 1`, there exists a real polynomial `p` of degree at most `d` such that
`p.eval m = f m` and for all `θ ∈ [0, 1]`,
`|f θ - p.eval θ| ≤ (∑_{r ∈ S} ‖c_r‖ * |ω_r| ^ (d + 1)) * m / (d + 1)!`. -/
theorem abs_sub_interpolate_expSum_le {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ω : ι → ℝ)
    (d : ℕ) {m : ℝ} (hm : 1 ≤ m) :
    ∃ p : ℝ[X], p.natDegree ≤ d ∧
      p.eval m = (∑ r ∈ S, c r * Complex.exp (Complex.I * ((ω r * m : ℝ) : ℂ))).re ∧
      ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        |(∑ r ∈ S, c r * Complex.exp (Complex.I * ((ω r * θ : ℝ) : ℂ))).re - p.eval θ| ≤
          (∑ r ∈ S, ‖c r‖ * |ω r| ^ (d + 1)) * m / ((d + 1).factorial : ℝ) := by
  let term : ι → ℝ → ℝ := fun r θ =>
    (c r * Complex.exp (Complex.I * ((ω r * θ : ℝ) : ℂ))).re
  let f : ℝ → ℝ := fun θ => ∑ r ∈ S, term r θ
  have hf_eq : ∀ θ, f θ = (∑ r ∈ S, c r * Complex.exp (Complex.I * ((ω r * θ : ℝ) : ℂ))).re := by
    intro θ
    simp [f, term]
  have hterm_smooth : ∀ r, ContDiff ℝ (d + 1) (term r) := by
    intro r
    have hlin : ContDiff ℝ (d + 1) (fun θ : ℝ => Complex.I * ((ω r * θ : ℝ) : ℂ)) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id))
    exact Complex.reCLM.contDiff.comp (contDiff_const.mul hlin.cexp)
  have hf_smooth : ContDiff ℝ (d + 1) f := ContDiff.sum fun r _ => hterm_smooth r
  -- Choose `d` equally spaced nodes in `[0, 1)` plus the anchor node `m ≥ 1`.
  let nodes : Fin (d + 1) → ℝ := fun i =>
    if (i : ℕ) < d then (i : ℝ) / (d : ℝ) else m
  have hnodes_mono : StrictMono nodes := by
    intro i j hij
    by_cases hj : (j : ℕ) < d
    · have hi : (i : ℕ) < d := lt_trans hij hj
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      simp only [nodes, hi, hj, ↓reduceIte]
      exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hd_pos
    · have hi : (i : ℕ) < d := by omega
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      simp only [nodes, hi, hj, ↓reduceIte]
      have h1 : (i : ℝ) / (d : ℝ) < 1 := by
        rw [div_lt_one hd_pos]
        exact Nat.cast_lt.mpr hi
      linarith
  let fvals : Fin (d + 1) → ℝ := fun i => f (nodes i)
  let p : ℝ[X] := Lagrange.interpolate Finset.univ nodes fvals
  have hp_deg : p.natDegree ≤ d :=
    Polynomial.natDegree_le_of_degree_le <| by
      simpa only [Finset.card_univ, Fintype.card_fin, add_tsub_cancel_right] using
        Lagrange.degree_interpolate_le (s := Finset.univ) fvals hnodes_mono.injective.injOn
  have hp_m : p.eval m = f m := by
    have hlast : nodes (Fin.last d) = m := by simp [nodes]
    have hval := Lagrange.eval_interpolate_at_node fvals hnodes_mono.injective.injOn
      (Finset.mem_univ (Fin.last d))
    simpa [p, fvals, hlast] using hval
  refine ⟨p, hp_deg, by rw [hp_m, hf_eq], fun θ hθ => ?_⟩
  rw [← hf_eq θ]
  obtain ⟨ξ, _, hrem⟩ := exists_sub_interpolate_eq_iteratedDeriv hf_smooth hnodes_mono θ
  have hfac_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hp_eq : p = Lagrange.interpolate Finset.univ nodes (fun i => f (nodes i)) := rfl
  rw [hp_eq, hrem, abs_mul, abs_div, abs_of_pos hfac_pos]
  have hderiv_bound : |iteratedDeriv (d + 1) f ξ| ≤ ∑ r ∈ S, ‖c r‖ * |ω r| ^ (d + 1) := by
    have hf_fun : f = ∑ r ∈ S, term r := by
      ext θ
      simp [f]
    have hsum : iteratedDeriv (d + 1) f ξ = ∑ r ∈ S, iteratedDeriv (d + 1) (term r) ξ := by
      rw [hf_fun]
      exact iteratedDeriv_sum (I := S) (f := term) fun r _ => (hterm_smooth r).contDiffAt
    rw [hsum]
    calc |∑ r ∈ S, iteratedDeriv (d + 1) (term r) ξ|
        ≤ ∑ r ∈ S, |iteratedDeriv (d + 1) (term r) ξ| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ S, ‖c r‖ * |ω r| ^ (d + 1) :=
          sum_le_sum fun r _ => abs_iteratedDeriv_re_mul_exp_le (c r) (ω r) (d + 1) ξ
  have hprod_bound : |∏ i : Fin (d + 1), (θ - nodes i)| ≤ m := by
    rw [Finset.abs_prod, Fin.prod_univ_castSucc]
    have hlast : |θ - nodes (Fin.last d)| ≤ m := by
      have hnl : nodes (Fin.last d) = m := by simp [nodes]
      rw [hnl, abs_of_nonpos (by linarith [hθ.2])]
      linarith [hθ.1]
    have hinit : ∏ i : Fin d, |θ - nodes i.castSucc| ≤ 1 := by
      refine Finset.prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => ?_
      have hi : (i.castSucc : ℕ) < d := i.isLt
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hni0 : 0 ≤ nodes i.castSucc := by
        simp only [nodes, hi, ↓reduceIte]
        positivity
      have hni1 : nodes i.castSucc ≤ 1 := by
        simp only [nodes, hi, ↓reduceIte]
        rw [div_le_one hd_pos]
        exact Nat.cast_le.mpr (le_of_lt i.isLt)
      rw [abs_le]
      constructor <;> linarith [hθ.1, hθ.2]
    calc (∏ i : Fin d, |θ - nodes i.castSucc|) * |θ - nodes (Fin.last d)|
        ≤ 1 * m := mul_le_mul hinit hlast (abs_nonneg _) zero_le_one
      _ = m := one_mul m
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul hderiv_bound hprod_bound (abs_nonneg _)
      (sum_nonneg fun r _ => mul_nonneg (norm_nonneg _) (by positivity)))
    hfac_pos.le

end Cslib.Analysis
