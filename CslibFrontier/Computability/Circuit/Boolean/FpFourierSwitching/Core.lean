/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Harmonic analysis and `p`-ary decision trees on `𝔽_p^n`

This module develops discrete Fourier analysis over `(Fin n → ZMod p)` using Mathlib's standard
additive character `ZMod.stdAddChar`, together with `p`-ary decision trees `FpTree p n` and
Fourier restriction identities needed for the Fourier-analytic switching lemma over `𝔽_p`
[Tal2017], [LinialMansourNisan1993], [ODonnell2014].

## Main definitions

* `Cslib.Circuits.Boolean.FpFourierSwitching.chiFp`: additive character `χ_α(x)` on `(ZMod p)^n`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.fpFourierCoeff`: normalized Fourier coefficient
  `f̂(α) = p⁻ⁿ ∑_x f(x) χ_{-α}(x)`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.freqSupp`: frequency support `{i | α i ≠ 0}`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.fpFourierTail`: `L₂` Fourier tail weight `W^{≥k}[f]`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.fpFourierLevelL1`: level-`k` `L₁` Fourier mass.
* `Cslib.Circuits.Boolean.FpFourierSwitching.fpFourierL1`: total `L₁` Fourier mass.
* `Cslib.Circuits.Boolean.FpFourierSwitching.FpTree`: `p`-ary decision tree with complex leaves.

## Main results

* `Cslib.Circuits.Boolean.FpFourierSwitching.sum_chiFp`: character orthogonality on `(ZMod p)^n`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.fpFourier_inversion`: Fourier inversion on
  `(ZMod p)^n`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.fpParseval`: Parseval's identity on `(ZMod p)^n`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.avg_fpFourierTail_restrictFp`: exact `L₂` Fourier
  tail transfer under random restrictions.
* `Cslib.Circuits.Boolean.FpFourierSwitching.fpFourierCoeff_eval_eq_zero_of_depth_lt`: `p`-ary
  decision trees of depth `< k` have zero Fourier weight at degree `≥ k`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.fpFourierLevelL1_eval_le_choose`: Tal-style level-`k`
  `L₁` Fourier bound `C(d, k) (p - 1)^k` for `p`-ary decision trees of depth `d`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.fp_fourier_switching_levelL1_of_pointwise`:
  Tal-style parametric level-`k` `L₁` Fourier switching reduction.

## References

* [N. Linial, Y. Mansour, N. Nisan, *Constant depth circuits, Fourier transform, and
  learnability*][LinialMansourNisan1993]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [A. Tal, *Tight bounds on the Fourier spectrum of `AC⁰`*][Tal2017]
-/

public section

namespace Cslib.Circuits.Boolean.FpFourierSwitching

open Finset AddChar ComplexConjugate

variable {p n : ℕ}

/-- Additive character `χ_α(x) = ∏ᵢ exp(2πi xᵢ αᵢ / p)` on `(ZMod p)^n`. -/
@[expose] noncomputable def chiFp [NeZero p] (α x : Fin n → ZMod p) : ℂ :=
  ∏ i, ZMod.stdAddChar (x i * α i)

/-- Normalized Fourier coefficient `f̂(α) = p⁻ⁿ ∑_x f(x) χ_{-α}(x)` on `(ZMod p)^n`. -/
@[expose] noncomputable def fpFourierCoeff [NeZero p] (f : (Fin n → ZMod p) → ℂ)
    (α : Fin n → ZMod p) : ℂ :=
  ((p : ℂ) ^ n)⁻¹ * ∑ x, f x * chiFp (-α) x

/-- Support `{i | α i ≠ 0}` of a frequency vector `α : Fin n → ZMod p`. -/
@[expose] def freqSupp (α : Fin n → ZMod p) : Finset (Fin n) :=
  univ.filter (α · ≠ 0)

/-- `L₂` Fourier tail weight `W^{≥k}[f] = ∑_{|α|₀ ≥ k} ‖f̂(α)‖²`. -/
@[expose] noncomputable def fpFourierTail [NeZero p] (f : (Fin n → ZMod p) → ℂ) (k : ℕ) : ℝ :=
  ∑ α with k ≤ #(freqSupp α), ‖fpFourierCoeff f α‖ ^ 2

/-- Level-`k` `L₁` Fourier mass `L_{1,k}[f] = ∑_{|α|₀ = k} ‖f̂(α)‖`. -/
@[expose] noncomputable def fpFourierLevelL1 [NeZero p] (f : (Fin n → ZMod p) → ℂ) (k : ℕ) : ℝ :=
  ∑ α with #(freqSupp α) = k, ‖fpFourierCoeff f α‖

/-- Total `L₁` Fourier mass `L₁[f] = ∑_α ‖f̂(α)‖`. -/
@[expose] noncomputable def fpFourierL1 [NeZero p] (f : (Fin n → ZMod p) → ℂ) : ℝ :=
  ∑ α, ‖fpFourierCoeff f α‖

/-- `p`-ary decision tree over `Fin n → ZMod p` with complex leaves. -/
inductive FpTree (p n : ℕ) where
  | leaf (v : ℂ)
  | branch (i : Fin n) (c : ZMod p → FpTree p n)

/-- Evaluate `t : FpTree p n` on `x`. -/
@[expose] def FpTree.eval : FpTree p n → (Fin n → ZMod p) → ℂ
  | .leaf v, _ => v
  | .branch i c, x => (c (x i)).eval x

/-- Query depth of `t : FpTree p n`. -/
@[expose] def FpTree.depth [NeZero p] : FpTree p n → ℕ
  | .leaf _ => 0
  | .branch _ c => 1 + univ.sup fun a => (c a).depth

/-- Specialize coordinate `i` to value `a` throughout `t : FpTree p n`, eliminating queries to
coordinate `i` without increasing query depth. -/
@[expose] def FpTree.subst (i : Fin n) (a : ZMod p) : FpTree p n → FpTree p n
  | .leaf v => .leaf v
  | .branch j c => if j = i then (c a).subst i a else .branch j fun b => (c b).subst i a

theorem chiFp_comm [NeZero p] (α x : Fin n → ZMod p) : chiFp α x = chiFp x α :=
  prod_congr rfl fun i _ => by rw [mul_comm]

theorem chiFp_add_left [NeZero p] (α β x : Fin n → ZMod p) :
    chiFp (α + β) x = chiFp α x * chiFp β x := by
  simp only [chiFp, Pi.add_apply, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by rw [mul_add, map_add_eq_mul]

theorem chiFp_sub_left [NeZero p] (α β x : Fin n → ZMod p) :
    chiFp (α - β) x = chiFp α x * chiFp (-β) x := by
  rw [sub_eq_add_neg, chiFp_add_left]

private lemma chiFp_sub_left_eq [NeZero p] (x y α : Fin n → ZMod p) :
    chiFp (x - y) α = chiFp (-α) y * chiFp α x := by
  simp only [chiFp, Pi.sub_apply, Pi.neg_apply, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by
    rw [← map_add_eq_mul]
    congr 1
    ring

theorem chiFp_neg_conj [NeZero p] (α x : Fin n → ZMod p) :
    conj (chiFp (-α) x) = chiFp α x := by
  simp only [chiFp, Pi.neg_apply, map_prod]
  exact prod_congr rfl fun i _ => by rw [← map_neg_eq_conj, mul_neg, neg_neg]

theorem norm_chiFp [NeZero p] (α x : Fin n → ZMod p) : ‖chiFp α x‖ = 1 := by
  simp only [chiFp, norm_prod]
  exact prod_eq_one fun i _ => Circle.norm_coe _

theorem chiFp_piecewise [NeZero p] (α : Fin n → ZMod p) (J : Finset (Fin n))
    (x z : Fin n → ZMod p) :
    chiFp α (J.piecewise x z) = chiFp (J.piecewise α 0) x * chiFp (Jᶜ.piecewise α 0) z := by
  simp only [chiFp, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ J <;> simp [hi]

theorem freqSupp_piecewise_zero (α : Fin n → ZMod p) (J : Finset (Fin n)) :
    freqSupp (J.piecewise α 0) = freqSupp α ∩ J := by
  ext i
  by_cases hi : i ∈ J <;> simp [freqSupp, hi]

/-- **Character orthogonality on `(ZMod p)^n`**: `∑_x χ_α(x) = p^n` if `α = 0` and `0` otherwise. -/
theorem sum_chiFp [NeZero p] (α : Fin n → ZMod p) :
    ∑ x : Fin n → ZMod p, chiFp α x = if α = 0 then (p : ℂ) ^ n else 0 := by
  simp only [chiFp]
  rw [← Fintype.prod_sum fun i a => ZMod.stdAddChar (a * α i)]
  simp_rw [sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card, Nat.cast_ite, Nat.cast_zero]
  by_cases hα : α = 0
  · simp [hα]
  · obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := Function.ne_iff.1 hα
    rw [ite_eq_right_iff.2 fun h => absurd h hα]
    exact prod_eq_zero (mem_univ i) (by simp [hi])

/-- Fourier coefficients of an additive character `χ_α`. -/
theorem fpFourierCoeff_chiFp [NeZero p] (α β : Fin n → ZMod p) :
    fpFourierCoeff (chiFp α) β = if β = α then 1 else 0 := by
  have hp : (p : ℂ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne p))
  rw [fpFourierCoeff]
  have hsum : ∑ x, chiFp α x * chiFp (-β) x = if β = α then (p : ℂ) ^ n else 0 := by
    simp_rw [← chiFp_sub_left, sum_chiFp, sub_eq_zero, eq_comm]
  rw [hsum]
  split_ifs <;> simp [hp]

/-- **Fourier inversion on `(ZMod p)^n`**: every function equals its Fourier expansion. -/
theorem fpFourier_inversion [NeZero p] (f : (Fin n → ZMod p) → ℂ) (x : Fin n → ZMod p) :
    f x = ∑ α, fpFourierCoeff f α * chiFp α x := by
  have hp : (p : ℂ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne p))
  have h1 : ∑ α, fpFourierCoeff f α * chiFp α x =
      ((p : ℂ) ^ n)⁻¹ * ∑ y, f y * ∑ α, chiFp (x - y) α := by
    simp only [fpFourierCoeff, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    refine sum_congr rfl fun α _ => ?_
    rw [chiFp_sub_left_eq]
    ring
  rw [h1]
  simp_rw [sum_chiFp, sub_eq_zero, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  field_simp [hp]

/-- **Parseval's identity on `(ZMod p)^n`**: `∑_α ‖f̂(α)‖² = p⁻ⁿ ∑_x ‖f(x)‖²`. -/
theorem fpParseval [NeZero p] (f : (Fin n → ZMod p) → ℂ) :
    ∑ α, ‖fpFourierCoeff f α‖ ^ 2 = ((p : ℝ) ^ n)⁻¹ * ∑ x, ‖f x‖ ^ 2 := by
  have hp : (p : ℂ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne p))
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj', fpFourierCoeff, map_mul, map_inv₀, map_pow,
    Complex.conj_natCast, map_sum, chiFp_neg_conj]
  have hre : ∑ α, (((p : ℂ) ^ n)⁻¹ * ∑ y, f y * chiFp (-α) y) *
      (((p : ℂ) ^ n)⁻¹ * ∑ z, conj (f z) * chiFp α z) =
      ((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ n)⁻¹ *
      ∑ y, ∑ z, f y * conj (f z) * ∑ α, chiFp (z - y) α := by
    have hstep : ∑ α, (((p : ℂ) ^ n)⁻¹ * ∑ y, f y * chiFp (-α) y) *
        (((p : ℂ) ^ n)⁻¹ * ∑ z, conj (f z) * chiFp α z) =
        ((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ n)⁻¹ *
        ∑ α, ∑ y, ∑ z, f y * conj (f z) * chiFp (z - y) α := by
      rw [mul_sum]
      refine sum_congr rfl fun α _ => ?_
      rw [show ∀ a b c : ℂ, a * b * (a * c) = a * a * (b * c) by intros; ring, sum_mul_sum]
      refine congrArg _ (sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_)
      rw [chiFp_sub_left_eq]
      ring
    rw [hstep, sum_comm]
    refine congrArg _ (sum_congr rfl fun y _ => ?_)
    rw [sum_comm]
    exact sum_congr rfl fun z _ => (mul_sum ..).symm
  rw [hre]
  simp_rw [sum_chiFp, sub_eq_zero, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, ← sum_mul]
  field_simp [hp]

/-- For a bounded function `‖f x‖ ≤ 1`, every `L₂` Fourier tail weight is at most `1`. -/
theorem fpFourierTail_le_one [NeZero p] (f : (Fin n → ZMod p) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (k : ℕ) : fpFourierTail f k ≤ 1 := by
  have hp : (0 : ℝ) < (p : ℝ) ^ n :=
    pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))) _
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _).trans ?_
  rw [fpParseval]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (g := fun _ => (1 : ℝ)) fun x _ => by
    nlinarith [hf x, norm_nonneg (f x)]) (inv_nonneg.2 hp.le)).trans_eq ?_
  simp [Fintype.card_pi, ZMod.card, hp.ne']

/-- The total `L₁` Fourier mass is the sum of the level-`k` `L₁` masses for `0 ≤ k ≤ n`. -/
theorem sum_fpFourierLevelL1 [NeZero p] (f : (Fin n → ZMod p) → ℂ) :
    ∑ k ∈ range (n + 1), fpFourierLevelL1 f k = fpFourierL1 f := by
  simp only [fpFourierLevelL1, fpFourierL1]
  rw [← sum_fiberwise_of_maps_to (g := fun α : Fin n → ZMod p => #(freqSupp α))
    (t := range (n + 1)) fun α _ =>
      mem_range.2 (Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin n)))]

/-- Any bounded function `‖f x‖ ≤ 1` has `fpFourierLevelL1 f k ≤ p ^ n`. -/
theorem fpFourierLevelL1_le_pow [NeZero p] (f : (Fin n → ZMod p) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (k : ℕ) : fpFourierLevelL1 f k ≤ (p : ℝ) ^ n := by
  have hp : (0 : ℝ) < (p : ℝ) ^ n :=
    pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))) _
  refine (sum_le_sum (g := fun _ => (1 : ℝ)) fun β _ => ?_).trans ?_
  · rw [fpFourierCoeff, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum
      (g := fun _ => (1 : ℝ)) fun x _ => by
        rw [norm_mul, norm_chiFp, mul_one]; exact hf x))
      (inv_nonneg.2 hp.le)).trans_eq ?_
    simp [Fintype.card_pi, ZMod.card, hp.ne']
  · rw [sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (card_filter_le _ _).trans_eq (by simp [Fintype.card_pi, ZMod.card])

/-- **Fourier coefficients of a restriction**: restricting outside `J` to `z` collects all
frequencies `α` agreeing with `β` on `J`, twisted by `χ_{α|_{Jᶜ}}(z)`. -/
theorem fpFourierCoeff_piecewise [NeZero p] (f : (Fin n → ZMod p) → ℂ) (J : Finset (Fin n))
    (z β : Fin n → ZMod p) :
    fpFourierCoeff (fun x => f (J.piecewise x z)) β =
      ∑ α with J.piecewise α 0 = β, fpFourierCoeff f α * chiFp (Jᶜ.piecewise α 0) z := by
  have hp : (p : ℂ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne p))
  have hexp (x : Fin n → ZMod p) : f (J.piecewise x z) * chiFp (-β) x =
      ∑ α, fpFourierCoeff f α * chiFp (Jᶜ.piecewise α 0) z * chiFp (J.piecewise α 0 - β) x := by
    rw [fpFourier_inversion f (J.piecewise x z), sum_mul]
    refine sum_congr rfl fun α _ => ?_
    rw [chiFp_piecewise, chiFp_sub_left]
    ring
  rw [fpFourierCoeff]
  simp_rw [hexp]
  rw [sum_comm, mul_sum, sum_filter]
  refine sum_congr rfl fun α _ => ?_
  rw [← mul_sum, sum_chiFp]
  simp only [sub_eq_zero]
  split_ifs
  · field_simp [hp]
  · simp

private lemma eq_of_piecewise_eq {α₁ α₂ : Fin n → ZMod p} {J : Finset (Fin n)}
    (hJ : J.piecewise α₁ 0 = J.piecewise α₂ 0)
    (hJc : Jᶜ.piecewise (α₁ - α₂) 0 = 0) : α₁ = α₂ := by
  ext i
  by_cases hi : i ∈ J
  · have h := congrFun hJ i
    simpa [hi] using h
  · have h := congrFun hJc i
    have hsub : α₁ i - α₂ i = 0 := by simpa [hi] using h
    exact sub_eq_zero.1 hsub

/-- **Expected squared Fourier coefficient of a restriction**: averaging over the fixed
coordinates `z` kills cross-terms by character orthogonality. -/
theorem avg_fpFourierCoeff_piecewise_sq [NeZero p] (f : (Fin n → ZMod p) → ℂ)
    (J : Finset (Fin n)) (β : Fin n → ZMod p) :
    ((p : ℝ) ^ n)⁻¹ * ∑ z, ‖fpFourierCoeff (fun x => f (J.piecewise x z)) β‖ ^ 2 =
      ∑ α with J.piecewise α 0 = β, ‖fpFourierCoeff f α‖ ^ 2 := by
  have hp : (p : ℂ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne p))
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj', fpFourierCoeff_piecewise, map_sum, map_mul]
  have hconj (α z : Fin n → ZMod p) :
      conj (chiFp (Jᶜ.piecewise α 0) z) = chiFp (-(Jᶜ.piecewise α 0)) z := by
    have h := chiFp_neg_conj (-(Jᶜ.piecewise α 0)) z
    simpa using h
  simp_rw [hconj, sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun α₁ hα₁ => ?_
  rw [sum_comm, mul_sum, sum_eq_single_of_mem α₁ hα₁]
  · have h0 : ∑ z : Fin n → ZMod p,
        fpFourierCoeff f α₁ * chiFp (Jᶜ.piecewise α₁ 0) z *
        (conj (fpFourierCoeff f α₁) * chiFp (-(Jᶜ.piecewise α₁ 0)) z) =
        fpFourierCoeff f α₁ * conj (fpFourierCoeff f α₁) * (p : ℂ) ^ n := by
      have hterm (z : Fin n → ZMod p) :
          fpFourierCoeff f α₁ * chiFp (Jᶜ.piecewise α₁ 0) z *
          (conj (fpFourierCoeff f α₁) * chiFp (-(Jᶜ.piecewise α₁ 0)) z) =
          fpFourierCoeff f α₁ * conj (fpFourierCoeff f α₁) * chiFp 0 z := by
        have hc : chiFp (Jᶜ.piecewise α₁ 0) z * chiFp (-(Jᶜ.piecewise α₁ 0)) z = chiFp 0 z := by
          rw [← chiFp_add_left, add_neg_cancel]
        calc _ = fpFourierCoeff f α₁ * conj (fpFourierCoeff f α₁) *
              (chiFp (Jᶜ.piecewise α₁ 0) z * chiFp (-(Jᶜ.piecewise α₁ 0)) z) := by ring
          _ = _ := by rw [hc]
      simp_rw [hterm, ← mul_sum, sum_chiFp, ite_true]
    rw [h0]
    field_simp [hp]
  · intro α₂ hα₂ hne
    have hdiff : Jᶜ.piecewise (α₁ - α₂) 0 ≠ 0 := fun h =>
      hne (eq_of_piecewise_eq ((mem_filter.1 hα₁).2.trans (mem_filter.1 hα₂).2.symm) h).symm
    have hterm (z : Fin n → ZMod p) :
        fpFourierCoeff f α₁ * chiFp (Jᶜ.piecewise α₁ 0) z *
        (conj (fpFourierCoeff f α₂) * chiFp (-(Jᶜ.piecewise α₂ 0)) z) =
        fpFourierCoeff f α₁ * conj (fpFourierCoeff f α₂) *
          chiFp (Jᶜ.piecewise (α₁ - α₂) 0) z := by
      have hpw : Jᶜ.piecewise (α₁ - α₂) 0 = Jᶜ.piecewise α₁ 0 + -(Jᶜ.piecewise α₂ 0) := by
        ext i; by_cases hi : i ∈ J <;> simp [hi, sub_eq_add_neg]
      rw [hpw, chiFp_add_left]
      ring
    simp_rw [hterm, ← mul_sum, sum_chiFp, ite_eq_right_iff.2 fun h => absurd h hdiff, mul_zero]

/-- **Restriction `L₂` Fourier tail transfer**: averaging the degree-`≥ s` Fourier tail of
`f|_{J, z}` over uniform `z : Fin n → ZMod p` equals the Fourier weight of `f` on frequencies
meeting `J` in at least `s` coordinates. -/
theorem avg_fpFourierTail_restrictFp [NeZero p] (f : (Fin n → ZMod p) → ℂ)
    (J : Finset (Fin n)) (s : ℕ) :
    ((p : ℝ) ^ n)⁻¹ * ∑ z, fpFourierTail (fun x => f (J.piecewise x z)) s =
      ∑ α with s ≤ #(freqSupp α ∩ J), ‖fpFourierCoeff f α‖ ^ 2 := by
  simp only [fpFourierTail]
  rw [sum_comm, mul_sum]
  simp_rw [avg_fpFourierCoeff_piecewise_sq]
  calc ∑ β with s ≤ #(freqSupp β), ∑ α with J.piecewise α 0 = β, ‖fpFourierCoeff f α‖ ^ 2
      = ∑ β with s ≤ #(freqSupp β), ∑ α,
          if J.piecewise α 0 = β then ‖fpFourierCoeff f α‖ ^ 2 else 0 := by
        simp only [sum_filter]
    _ = ∑ α, ∑ β with s ≤ #(freqSupp β),
          if J.piecewise α 0 = β then ‖fpFourierCoeff f α‖ ^ 2 else 0 := sum_comm
    _ = ∑ α with s ≤ #(freqSupp α ∩ J), ‖fpFourierCoeff f α‖ ^ 2 := by
        rw [sum_filter]
        refine sum_congr rfl fun α _ => ?_
        rw [sum_ite_eq]
        simp [freqSupp_piecewise_zero]

/-- Averaging a restricted Fourier coefficient over `z` recovers `f̂(β)` when `supp β ⊆ J` and `0`
otherwise. -/
theorem avg_fpFourierCoeff_piecewise [NeZero p] (f : (Fin n → ZMod p) → ℂ)
    (J : Finset (Fin n)) (β : Fin n → ZMod p) :
    ((p : ℂ) ^ n)⁻¹ * ∑ z, fpFourierCoeff (fun x => f (J.piecewise x z)) β =
      if freqSupp β ⊆ J then fpFourierCoeff f β else 0 := by
  have hp : (p : ℂ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne p))
  simp_rw [fpFourierCoeff_piecewise]
  rw [sum_comm, mul_sum]
  have hterm (α : Fin n → ZMod p) :
      ((p : ℂ) ^ n)⁻¹ * ∑ z, fpFourierCoeff f α * chiFp (Jᶜ.piecewise α 0) z =
        if Jᶜ.piecewise α 0 = 0 then fpFourierCoeff f α else 0 := by
    rw [← mul_sum, sum_chiFp]
    split_ifs
    · field_simp [hp]
    · simp
  simp_rw [hterm]
  split_ifs with hβ
  · have hβJ : J.piecewise β 0 = β := by
      ext i; by_cases hi : i ∈ J
      · simp [hi]
      · simp only [Finset.piecewise_eq_of_notMem _ _ _ hi, Pi.zero_apply]
        by_contra hne
        exact hi (hβ (mem_filter.2 ⟨mem_univ i, Ne.symm hne⟩))
    have hmem : β ∈ univ.filter (fun α : Fin n → ZMod p => J.piecewise α 0 = β) :=
      mem_filter.2 ⟨mem_univ β, hβJ⟩
    rw [sum_eq_single_of_mem β hmem]
    · have h0 : Jᶜ.piecewise β 0 = 0 := by
        ext i; by_cases hi : i ∈ J
        · simp [hi]
        · have hi' : i ∈ Jᶜ := mem_compl.2 hi
          simp only [Finset.piecewise_eq_of_mem _ _ _ hi', Pi.zero_apply]
          by_contra hne
          exact hi (hβ (mem_filter.2 ⟨mem_univ i, hne⟩))
      simp [h0]
    · intro α hα hne
      refine ite_eq_right_iff.2 fun h0 => absurd ?_ hne
      ext i
      by_cases hi : i ∈ J
      · have h := congrFun (mem_filter.1 hα).2 i; simpa [hi] using h
      · have h1 := congrFun h0 i
        have h2 : β i = 0 := by
          by_contra hbi; exact hi (hβ (mem_filter.2 ⟨mem_univ i, hbi⟩))
        simpa [hi, h2] using h1
  · refine sum_eq_zero fun α hα => ite_eq_right_iff.2 fun h0 => absurd ?_ hβ
    intro i hi
    by_contra hiJ
    have h1 := congrFun (mem_filter.1 hα).2 i
    have hbi : β i = 0 := by simpa [hiJ] using h1.symm
    exact (mem_filter.1 hi).2 hbi

/-- Triangle inequality for the restricted Fourier coefficient average when `freqSupp β ⊆ J`. -/
private theorem norm_fpFourierCoeff_le_avg_piecewise [NeZero p] (f : (Fin n → ZMod p) → ℂ)
    (J : Finset (Fin n)) {β : Fin n → ZMod p} (hβ : freqSupp β ⊆ J) :
    ‖fpFourierCoeff f β‖ ≤
      ((p : ℝ) ^ n)⁻¹ * ∑ z, ‖fpFourierCoeff (fun x => f (J.piecewise x z)) β‖ := by
  have h := avg_fpFourierCoeff_piecewise f J β
  rw [ite_eq_left_iff.2 fun h' => absurd hβ h'] at h
  rw [← h, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

/-! ### `p`-ary decision trees and Fourier degree / `L₁` bounds -/

theorem FpTree.depth_subst_le [NeZero p] (t : FpTree p n) (i : Fin n) (a : ZMod p) :
    (t.subst i a).depth ≤ t.depth := by
  induction t with
  | leaf v => simp [FpTree.subst, FpTree.depth]
  | branch j c ih =>
    simp only [FpTree.subst]
    split_ifs with hji
    · exact (ih a).trans ((le_sup (f := fun b => (c b).depth) (mem_univ a)).trans
        (Nat.le_add_left _ _))
    · simp only [FpTree.depth]
      exact Nat.add_le_add_left (Finset.sup_mono_fun fun b _ => ih b) 1

theorem FpTree.eval_subst (t : FpTree p n) (i : Fin n) (a : ZMod p) (x : Fin n → ZMod p) :
    (t.subst i a).eval x = t.eval (Function.update x i a) := by
  induction t with
  | leaf v => simp [FpTree.subst, FpTree.eval]
  | branch j c ih =>
    simp only [FpTree.subst]
    split_ifs with hji
    · subst hji
      simp [FpTree.eval, ih a]
    · simp [FpTree.eval, Function.update_of_ne hji, ih]

private lemma sum_update_involution [NeZero p] (i : Fin n) (F : (Fin n → ZMod p) → ℂ) :
    ∑ a : ZMod p, ∑ y : Fin n → ZMod p, F (Function.update y i a) =
      (p : ℂ) * ∑ x : Fin n → ZMod p, F x := by
  let e : (ZMod p × (Fin n → ZMod p)) ≃ (ZMod p × (Fin n → ZMod p)) :=
    { toFun := fun q => (q.2 i, Function.update q.2 i q.1)
      invFun := fun q => (q.2 i, Function.update q.2 i q.1)
      left_inv := fun ⟨a, y⟩ => by ext <;> simp
      right_inv := fun ⟨a, y⟩ => by ext <;> simp }
  have hbij : ∑ q : ZMod p × (Fin n → ZMod p), F (Function.update q.2 i q.1) =
      ∑ q : ZMod p × (Fin n → ZMod p), F q.2 :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  rw [← Fintype.sum_prod_type', hbij, Fintype.sum_prod_type]
  simp [ZMod.card]

/-- Exact recurrence for Fourier coefficients of a `p`-ary branching node using coordinate
specialization. -/
theorem fpFourierCoeff_branch [NeZero p] (i : Fin n) (c : ZMod p → FpTree p n)
    (β : Fin n → ZMod p) :
    fpFourierCoeff (FpTree.branch i c).eval β =
      (p : ℂ)⁻¹ * ∑ a : ZMod p, ZMod.stdAddChar (-(a * β i)) *
        fpFourierCoeff ((c a).subst i a).eval (Function.update β i 0) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  have h1 := sum_update_involution i fun x => (FpTree.branch i c).eval x * chiFp (-β) x
  have hterm (a : ZMod p) (y : Fin n → ZMod p) :
      (FpTree.branch i c).eval (Function.update y i a) * chiFp (-β) (Function.update y i a) =
        ZMod.stdAddChar (-(a * β i)) *
          (((c a).subst i a).eval y * chiFp (-(Function.update β i 0)) y) := by
    have hev : (FpTree.branch i c).eval (Function.update y i a) = ((c a).subst i a).eval y := by
      simp [FpTree.eval, FpTree.eval_subst]
    have hchi : chiFp (-β) (Function.update y i a) =
        ZMod.stdAddChar (-(a * β i)) * chiFp (-(Function.update β i 0)) y := by
      simp only [chiFp, Pi.neg_apply]
      rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ _ (mem_univ i)]
      have hrest : ∏ j ∈ univ.erase i, ZMod.stdAddChar ((Function.update y i a) j * -β j) =
          ∏ j ∈ univ.erase i, ZMod.stdAddChar (y j * -(Function.update β i 0) j) :=
        prod_congr rfl fun j hj => by
          have hji : j ≠ i := (mem_erase.1 hj).1
          simp [Function.update_of_ne hji]
      rw [hrest, Function.update_self, Function.update_self, neg_zero, mul_zero, map_zero_eq_one,
        one_mul, mul_neg]
    rw [hev, hchi]
    ring
  simp_rw [hterm, ← mul_sum] at h1
  have hsum : ∑ x, (FpTree.branch i c).eval x * chiFp (-β) x =
      (p : ℂ)⁻¹ * ∑ a : ZMod p, ZMod.stdAddChar (-(a * β i)) *
        ∑ y, ((c a).subst i a).eval y * chiFp (-(Function.update β i 0)) y := by
    rw [← h1.symm, inv_mul_cancel_left₀ hp]
  rw [fpFourierCoeff, hsum, mul_left_comm]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [fpFourierCoeff]
  ring

/-- Substituting a branch value strictly decreases the depth of a branching `FpTree`. -/
theorem FpTree.depth_subst_lt_branch [NeZero p] (i : Fin n) (c : ZMod p → FpTree p n)
    (a : ZMod p) : ((c a).subst i a).depth < (FpTree.branch i c).depth :=
  (FpTree.depth_subst_le (c a) i a).trans_lt (by
    simp only [FpTree.depth]; linarith [le_sup (f := fun b => (c b).depth) (mem_univ a)])

/-- **Low Fourier degree of `p`-ary decision trees**: a `p`-ary decision tree of depth `< |supp β|`
has zero Fourier coefficient at `β`. -/
theorem fpFourierCoeff_eval_eq_zero_of_depth_lt [NeZero p] :
    ∀ (t : FpTree p n) {β : Fin n → ZMod p}, t.depth < #(freqSupp β) →
      fpFourierCoeff t.eval β = 0
  | .leaf v, β, hlt => by
    have hne : β ≠ 0 := by
      intro h0
      simp [h0, freqSupp, FpTree.depth] at hlt
    rw [fpFourierCoeff]
    simp only [FpTree.eval, ← mul_sum, sum_chiFp, neg_eq_zero,
      ite_eq_right_iff.2 fun h => absurd h hne, mul_zero]
  | .branch i c, β, hlt => by
    rw [fpFourierCoeff_branch]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun a _ => mul_eq_zero_of_right _ ?_)
    have hsub : freqSupp (Function.update β i 0) = (freqSupp β).erase i := by
      ext j
      by_cases hji : j = i <;> simp [freqSupp, hji]
    have hcard : #(freqSupp β) - 1 ≤ #(freqSupp (Function.update β i 0)) := by
      rw [hsub]
      exact Nat.le_trans (Nat.sub_le_sub_right (le_refl _) 1) pred_card_le_card_erase
    have hd : ((c a).subst i a).depth < #(freqSupp (Function.update β i 0)) := by
      have ha := FpTree.depth_subst_lt_branch i c a
      omega
    exact fpFourierCoeff_eval_eq_zero_of_depth_lt ((c a).subst i a) hd
termination_by t => t.depth
decreasing_by exact FpTree.depth_subst_lt_branch i c a

private lemma card_freqSupp_fiber (p n : ℕ) [NeZero p] (S : Finset (Fin n)) :
    #(univ.filter fun α : Fin n → ZMod p => freqSupp α = S) = (p - 1) ^ #S := by
  have hcard : #(univ.filter fun α : Fin n → ZMod p => freqSupp α = S) =
      ∏ i : Fin n, #(if i ∈ S then univ.erase (0 : ZMod p) else {(0 : ZMod p)}) := by
    rw [← Fintype.card_piFinset]
    congr 1
    ext α
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Finset.ext_iff, freqSupp]
    refine ⟨fun h i => ?_, fun h i => ?_⟩
    · by_cases hi : i ∈ S
      · simp only [hi, ite_true, mem_erase, mem_univ, and_true]; exact (h i).2 hi
      · have h0 : α i = 0 := by by_contra hne; exact hi ((h i).1 hne)
        simp [hi, h0]
    · have hi := h i
      by_cases hS : i ∈ S
      · simp only [hS, ite_true, mem_erase, mem_univ, and_true, iff_true] at hi ⊢; exact hi
      · simp only [hS, ite_false, mem_singleton, iff_false, not_not] at hi ⊢; exact hi
  rw [hcard]
  have hprod : ∏ i : Fin n, #(if i ∈ S then univ.erase (0 : ZMod p) else {(0 : ZMod p)}) =
      ∏ i : Fin n, if i ∈ S then p - 1 else 1 :=
    prod_congr rfl fun i _ => by by_cases hi : i ∈ S <;> simp [hi, ZMod.card]
  rw [hprod, prod_ite, prod_const, prod_const_one, mul_one, filter_mem_eq_inter, univ_inter]

/-- Number of frequency vectors `α : Fin n → ZMod p` with `|supp α| = k` and `supp α ⊆ J`. -/
theorem card_freqSupp_eq_subset (p n k : ℕ) [NeZero p] (J : Finset (Fin n)) :
    #(univ.filter fun α : Fin n → ZMod p => #(freqSupp α) = k ∧ freqSupp α ⊆ J) =
      (#J).choose k * (p - 1) ^ k := by
  have hpart :
      #(univ.filter fun α : Fin n → ZMod p => #(freqSupp α) = k ∧ freqSupp α ⊆ J) =
      ∑ S ∈ J.powersetCard k,
        #(univ.filter fun α : Fin n → ZMod p => freqSupp α = S) := by
    rw [← card_biUnion]
    · congr 1
      ext α
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_powersetCard]
      exact ⟨fun ⟨hc, hsub⟩ => ⟨freqSupp α, ⟨hsub, hc⟩, rfl⟩,
        fun ⟨_, ⟨hsub, hc⟩, hEq⟩ => hEq ▸ ⟨hc, hsub⟩⟩
    · intro S _ T _ hST
      exact disjoint_left.2 fun α hαS hαT =>
        hST ((mem_filter.1 hαS).2.symm.trans (mem_filter.1 hαT).2)
  rw [hpart, sum_congr rfl fun S hS => by
      rw [card_freqSupp_fiber p n S, (mem_powersetCard.1 hS).2],
    sum_const, card_powersetCard, smul_eq_mul]

private lemma norm_fpFourierCoeff_branch_le [NeZero p] (i : Fin n) (c : ZMod p → FpTree p n)
    (β : Fin n → ZMod p) :
    ‖fpFourierCoeff (FpTree.branch i c).eval β‖ ≤
      (p : ℝ)⁻¹ * ∑ a : ZMod p,
        ‖fpFourierCoeff ((c a).subst i a).eval (Function.update β i 0)‖ := by
  rw [fpFourierCoeff_branch, norm_mul, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_))
    (by positivity)
  rw [norm_mul]
  have h1 : ‖(ZMod.stdAddChar (-(a * β i)) : ℂ)‖ = 1 := Circle.norm_coe _
  rw [h1, one_mul]

/-- Frequencies with `β i = 0` at level `k` of a branching tree are bounded by the child average. -/
private theorem fpFourierLevelL1_branch_eq_zero_le [NeZero p] (i : Fin n) (c : ZMod p → FpTree p n)
    (k : ℕ) :
    ∑ β ∈ (univ.filter fun β : Fin n → ZMod p => #(freqSupp β) = k) with β i = 0,
      ‖fpFourierCoeff (FpTree.branch i c).eval β‖ ≤
      (p : ℝ)⁻¹ * ∑ a : ZMod p, fpFourierLevelL1 ((c a).subst i a).eval k :=
  calc ∑ β ∈ (univ.filter fun β : Fin n → ZMod p => #(freqSupp β) = k) with β i = 0,
          ‖fpFourierCoeff (FpTree.branch i c).eval β‖
      ≤ ∑ β ∈ (univ.filter fun β : Fin n → ZMod p => #(freqSupp β) = k) with β i = 0,
          (p : ℝ)⁻¹ * ∑ a, ‖fpFourierCoeff ((c a).subst i a).eval β‖ :=
        sum_le_sum fun β hβ => by
          have h0 : Function.update β i 0 = β := by
            rw [← (mem_filter.1 hβ).2]
            exact Function.update_eq_self i β
          simpa [h0] using norm_fpFourierCoeff_branch_le i c β
    _ ≤ ∑ β with #(freqSupp β) = k, (p : ℝ)⁻¹ * ∑ a, ‖fpFourierCoeff ((c a).subst i a).eval β‖ :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = (p : ℝ)⁻¹ * ∑ a, fpFourierLevelL1 ((c a).subst i a).eval k := by
        rw [← mul_sum, sum_comm]
        rfl

/-- Frequencies with `β i ≠ 0` at level `k' + 1` of a branching tree are bounded by `(p - 1)` times
the child average at level `k'`. -/
private theorem fpFourierLevelL1_branch_ne_zero_le [NeZero p] (i : Fin n) (c : ZMod p → FpTree p n)
    (k' : ℕ) :
    ∑ β ∈ (univ.filter fun β : Fin n → ZMod p => #(freqSupp β) = k' + 1) with β i ≠ 0,
      ‖fpFourierCoeff (FpTree.branch i c).eval β‖ ≤
      ((p : ℝ) - 1) * ((p : ℝ)⁻¹ * ∑ a : ZMod p, fpFourierLevelL1 ((c a).subst i a).eval k') := by
  let S := univ.filter fun β : Fin n → ZMod p => #(freqSupp β) = k' + 1
  let T := univ.filter fun γ : Fin n → ZMod p => #(freqSupp γ) = k' ∧ γ i = 0
  have hbij : ∑ β ∈ S with β i ≠ 0,
        ((p : ℝ)⁻¹ * ∑ a, ‖fpFourierCoeff ((c a).subst i a).eval (Function.update β i 0)‖) =
      ∑ q ∈ (univ.erase (0 : ZMod p)) ×ˢ T,
        ((p : ℝ)⁻¹ * ∑ a, ‖fpFourierCoeff ((c a).subst i a).eval q.2‖) := by
    refine sum_bij (fun β _ => (β i, Function.update β i 0)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro β hβ
      have hβS := mem_filter.1 hβ
      have hcard := (mem_filter.1 hβS.1).2
      have hi : i ∈ freqSupp β := mem_filter.2 ⟨mem_univ i, hβS.2⟩
      have hsub : freqSupp (Function.update β i 0) = (freqSupp β).erase i := by
        ext j
        by_cases hji : j = i <;> simp [freqSupp, hji]
      refine mem_product.2 ⟨mem_erase.2 ⟨hβS.2, mem_univ _⟩,
        mem_filter.2 ⟨mem_univ _, ?_, Function.update_self ..⟩⟩
      rw [hsub, card_erase_of_mem hi, hcard]
      simp
    · intro β₁ _ β₂ _ heq
      ext j
      by_cases hji : j = i
      · subst hji
        exact congrArg Prod.fst heq
      · have hj := congrFun (congrArg Prod.snd heq) j
        simpa [Function.update_of_ne hji] using hj
    · intro ⟨r, γ⟩ hq
      have hq' := mem_product.1 hq
      have hr : r ≠ 0 := (mem_erase.1 hq'.1).1
      have hγ1 : #(freqSupp γ) = k' := (mem_filter.1 hq'.2).2.1
      have hγ2 : γ i = 0 := (mem_filter.1 hq'.2).2.2
      refine ⟨Function.update γ i r, ?_, ?_⟩
      · have hsup : freqSupp (Function.update γ i r) = insert i (freqSupp γ) := by
          ext j
          by_cases hji : j = i <;> simp [freqSupp, hji, hr]
        have hiγ : i ∉ freqSupp γ := by simp [freqSupp, hγ2]
        refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, by simp [hr]⟩
        rw [hsup, card_insert_of_notMem hiγ, hγ1]
      · ext
        · simp
        · rename_i j
          by_cases hji : j = i <;> simp [hji, hγ2]
  calc ∑ β ∈ S with β i ≠ 0, ‖fpFourierCoeff (FpTree.branch i c).eval β‖
      ≤ ∑ β ∈ S with β i ≠ 0, (p : ℝ)⁻¹ * ∑ a,
          ‖fpFourierCoeff ((c a).subst i a).eval (Function.update β i 0)‖ :=
        sum_le_sum fun β _ => norm_fpFourierCoeff_branch_le i c β
    _ = ∑ q ∈ (univ.erase (0 : ZMod p)) ×ˢ T,
          ((p : ℝ)⁻¹ * ∑ a, ‖fpFourierCoeff ((c a).subst i a).eval q.2‖) := hbij
    _ = ((p : ℝ) - 1) * ∑ γ ∈ T,
          ((p : ℝ)⁻¹ * ∑ a, ‖fpFourierCoeff ((c a).subst i a).eval γ‖) := by
        rw [sum_product]
        simp only [sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, nsmul_eq_mul,
          Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (NeZero.ne p)), Nat.cast_one]
    _ ≤ ((p : ℝ) - 1) * ∑ γ with #(freqSupp γ) = k',
          ((p : ℝ)⁻¹ * ∑ a, ‖fpFourierCoeff ((c a).subst i a).eval γ‖) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_
          fun _ _ _ => by positivity) ?_
        · intro γ hγ
          exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hγ).2.1⟩
        · exact sub_nonneg.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p))
    _ = ((p : ℝ) - 1) * ((p : ℝ)⁻¹ * ∑ a, fpFourierLevelL1 ((c a).subst i a).eval k') := by
        rw [← mul_sum, sum_comm]
        rfl

/-- Uniform upper bound on the branch-average of substituted child `L_{1,m}` masses given a
per-child `C(depth, m) * C₀` bound. -/
private theorem avg_fpFourierLevelL1_subst_choose_le [NeZero p] (i : Fin n)
    (c : ZMod p → FpTree p n)
    (hv : ∀ x, ‖(FpTree.branch i c).eval x‖ ≤ 1) {m : ℕ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hrec : ∀ a : ZMod p, (∀ x, ‖((c a).subst i a).eval x‖ ≤ 1) →
      fpFourierLevelL1 ((c a).subst i a).eval m ≤ (((c a).subst i a).depth.choose m : ℝ) * C₀) :
    (p : ℝ)⁻¹ * ∑ a : ZMod p, fpFourierLevelL1 ((c a).subst i a).eval m ≤
      ((univ.sup fun b : ZMod p => (c b).depth).choose m : ℝ) * C₀ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))
  have hchild (a : ZMod p) : fpFourierLevelL1 ((c a).subst i a).eval m ≤
      ((univ.sup fun b : ZMod p => (c b).depth).choose m : ℝ) * C₀ := by
    have ha_d : ((c a).subst i a).depth ≤ univ.sup fun b : ZMod p => (c b).depth :=
      (FpTree.depth_subst_le (c a) i a).trans (le_sup (f := fun b => (c b).depth) (mem_univ a))
    have ha_v : ∀ x, ‖((c a).subst i a).eval x‖ ≤ 1 := fun x => by
      rw [FpTree.eval_subst]; simpa [FpTree.eval] using hv (Function.update x i a)
    exact (hrec a ha_v).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.choose_le_choose m ha_d)) hC₀)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => hchild a) (by positivity)).trans_eq ?_
  rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hp_pos.ne',
    one_mul]

/-- Parametric level-`k` `L₁` Fourier switching reduction from pointwise restriction bounds. -/
theorem fp_fourier_switching_levelL1_of_pointwise {k : ℕ} [NeZero p]
    (f : (Fin n → ZMod p) → ℂ) (μ : Finset (Fin n) → ℝ) (hμ : ∀ J, 0 ≤ μ J)
    (bad : Finset (Fin n) → Finset (Fin n → ZMod p)) {γ δ : ℝ}
    (shB : ℝ) (badB : Finset (Fin n) → ℝ)
    (h_hit : ∀ α : Fin n → ZMod p, #(freqSupp α) = k → γ ≤ ∑ J with freqSupp α ⊆ J, μ J)
    (hpt : ∀ J z, fpFourierLevelL1 (f <| J.piecewise · z) k ≤
      shB + if z ∈ bad J then badB J else 0)
    (h_sw : ∑ J, μ J * (shB + (((p : ℝ) ^ n)⁻¹ * (#(bad J) : ℝ)) * badB J) ≤ δ) :
    γ * fpFourierLevelL1 f k ≤ δ := by
  have hp : (0 : ℝ) < (p : ℝ) ^ n :=
    pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))) _
  calc γ * fpFourierLevelL1 f k
      = ∑ α with #(freqSupp α) = k, γ * ‖fpFourierCoeff f α‖ := by rw [fpFourierLevelL1, mul_sum]
    _ ≤ ∑ α with #(freqSupp α) = k, (∑ J with freqSupp α ⊆ J, μ J) * ‖fpFourierCoeff f α‖ :=
        sum_le_sum fun α hα => mul_le_mul_of_nonneg_right (h_hit α (mem_filter.1 hα).2)
          (norm_nonneg _)
    _ = ∑ J, μ J * ∑ α with #(freqSupp α) = k,
          if freqSupp α ⊆ J then ‖fpFourierCoeff f α‖ else 0 := by
        trans ∑ α with #(freqSupp α) = k,
            ∑ J, if freqSupp α ⊆ J then μ J * ‖fpFourierCoeff f α‖ else 0
        · exact sum_congr rfl fun α _ => by rw [sum_filter, sum_mul]; simp_rw [ite_mul, zero_mul]
        · rw [sum_comm]; simp_rw [mul_sum, mul_ite, mul_zero]
    _ ≤ ∑ J, μ J * (((p : ℝ) ^ n)⁻¹ * ∑ z, fpFourierLevelL1 (f <| J.piecewise · z) k) := by
        refine sum_le_sum fun J _ => mul_le_mul_of_nonneg_left ?_ (hμ J)
        simp_rw [fpFourierLevelL1]
        rw [sum_comm, mul_sum]
        refine sum_le_sum fun α _ => ?_
        split_ifs with hα
        · exact norm_fpFourierCoeff_le_avg_piecewise f J hα
        · positivity
    _ ≤ δ := (sum_le_sum fun J _ => mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
        (sum_le_sum fun z _ => hpt J z) (inv_nonneg.2 hp.le)).trans_eq (by
          simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_pi, ZMod.card, prod_const,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, sum_ite, filter_mem_eq_inter,
            univ_inter, mul_add]
          field_simp [hp.ne']; ring)) (hμ J)).trans h_sw

private lemma fpFourierLevelL1_branch_le [NeZero p] (i : Fin n) (c : ZMod p → FpTree p n)
    (k : ℕ) :
    fpFourierLevelL1 (FpTree.branch i c).eval k ≤
      (p : ℝ)⁻¹ * ∑ a : ZMod p, fpFourierLevelL1 ((c a).subst i a).eval k +
      (match k with
        | 0 => 0
        | k' + 1 => ((p : ℝ) - 1) *
            ((p : ℝ)⁻¹ * ∑ a : ZMod p, fpFourierLevelL1 ((c a).subst i a).eval k')) := by
  let S := univ.filter fun β : Fin n → ZMod p => #(freqSupp β) = k
  rw [show fpFourierLevelL1 (FpTree.branch i c).eval k =
      (∑ β ∈ S with β i = 0, ‖fpFourierCoeff (FpTree.branch i c).eval β‖) +
      (∑ β ∈ S with β i ≠ 0, ‖fpFourierCoeff (FpTree.branch i c).eval β‖) from
    (sum_filter_add_sum_filter_not S (fun β => β i = 0) _).symm]
  refine add_le_add (fpFourierLevelL1_branch_eq_zero_le i c k) ?_
  cases k with
  | zero =>
    refine (sum_eq_zero fun β hβ => ?_).le
    have hcard : #(freqSupp β) = 0 := (mem_filter.1 (mem_filter.1 hβ).1).2
    have hi : i ∈ freqSupp β := mem_filter.2 ⟨mem_univ i, (mem_filter.1 hβ).2⟩
    exact absurd (card_pos.2 ⟨i, hi⟩) (by omega)
  | succ k' => exact fpFourierLevelL1_branch_ne_zero_le i c k'

private lemma fpFourierLevelL1_leaf_le_choose [NeZero p] (v : ℂ) (hv : ‖v‖ ≤ 1) (k : ℕ) :
    fpFourierLevelL1 (FpTree.leaf (p := p) (n := n) v).eval k ≤
      ((FpTree.leaf (p := p) (n := n) v).depth.choose k : ℝ) * ((p : ℝ) - 1) ^ k := by
  cases k with
  | zero =>
    have h0 : (univ.filter fun α : Fin n → ZMod p => #(freqSupp α) = 0) = {0} := by
      ext α
      simp only [mem_filter, mem_univ, true_and, mem_singleton, card_eq_zero, freqSupp,
        filter_eq_empty_iff]
      exact ⟨fun h => funext fun i => not_not.1 (h (x := i) trivial), fun h _ _ => by simp [h]⟩
    rw [fpFourierLevelL1, h0, sum_singleton, FpTree.depth, Nat.choose_zero_right, Nat.cast_one,
      pow_zero, mul_one, fpFourierCoeff]
    simp only [FpTree.eval, neg_zero, ← mul_sum, sum_chiFp, ite_true]
    have hp : (p : ℂ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne p))
    rw [mul_comm v, ← mul_assoc, inv_mul_cancel₀ hp, one_mul]
    exact hv
  | succ k' =>
    have hzero : fpFourierLevelL1 (FpTree.leaf (p := p) (n := n) v).eval (k' + 1) = 0 :=
      sum_eq_zero fun α hα => by
        have hlt : (FpTree.leaf (p := p) (n := n) v).depth < #(freqSupp α) := by
          simp [(mem_filter.1 hα).2, FpTree.depth]
        rw [fpFourierCoeff_eval_eq_zero_of_depth_lt (.leaf v) hlt, norm_zero]
    rw [hzero, FpTree.depth, Nat.choose_zero_succ, Nat.cast_zero, zero_mul]

/-- **Level-`k` `L₁` Fourier bound for `p`-ary decision trees**: generalizing Tal's Boolean
`C(d, k)` bound, any `p`-ary decision tree of depth `d` with `‖t.eval x‖ ≤ 1` satisfies
`L_{1,k}[t] ≤ C(d, k) (p - 1)^k`. -/
theorem fpFourierLevelL1_eval_le_choose [NeZero p] :
    ∀ (t : FpTree p n), (∀ x, ‖t.eval x‖ ≤ 1) → ∀ k : ℕ,
      fpFourierLevelL1 t.eval k ≤ (t.depth.choose k : ℝ) * ((p : ℝ) - 1) ^ k
  | .leaf v, hv, k => fpFourierLevelL1_leaf_le_choose v (hv 0) k
  | .branch i c, hv, k => by
    have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 :=
      sub_nonneg.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p))
    set d := univ.sup fun a : ZMod p => (c a).depth
    have hdepth : (FpTree.branch i c).depth = d + 1 := by simp [FpTree.depth, d, add_comm]
    have havg (m : ℕ) : (p : ℝ)⁻¹ * ∑ a : ZMod p, fpFourierLevelL1 ((c a).subst i a).eval m ≤
        (d.choose m : ℝ) * ((p : ℝ) - 1) ^ m :=
      avg_fpFourierLevelL1_subst_choose_le i c hv (by positivity) fun a ha_v =>
        fpFourierLevelL1_eval_le_choose ((c a).subst i a) ha_v m
    refine (fpFourierLevelL1_branch_le i c k).trans ?_
    cases k with
    | zero => simpa [hdepth] using havg 0
    | succ k' =>
      rw [hdepth, Nat.choose_succ_succ, Nat.cast_add, add_mul]
      calc (p : ℝ)⁻¹ * ∑ a, fpFourierLevelL1 ((c a).subst i a).eval (k' + 1) +
            ((p : ℝ) - 1) * ((p : ℝ)⁻¹ * ∑ a, fpFourierLevelL1 ((c a).subst i a).eval k')
          ≤ (d.choose (k' + 1) : ℝ) * ((p : ℝ) - 1) ^ (k' + 1) +
            ((p : ℝ) - 1) * ((d.choose k' : ℝ) * ((p : ℝ) - 1) ^ k') :=
            add_le_add (havg (k' + 1)) (mul_le_mul_of_nonneg_left (havg k') hp1)
        _ = (d.choose k' : ℝ) * ((p : ℝ) - 1) ^ (k' + 1) +
            (d.choose (k' + 1) : ℝ) * ((p : ℝ) - 1) ^ (k' + 1) := by ring
termination_by t => t.depth
decreasing_by exact FpTree.depth_subst_lt_branch i c a

/-- **Total `L₁` Fourier bound for `p`-ary decision trees**: `L₁[t] ≤ p ^ t.depth`. -/
theorem fpFourierL1_eval_le_pow [NeZero p] (t : FpTree p n) (hv : ∀ x, ‖t.eval x‖ ≤ 1) :
    fpFourierL1 t.eval ≤ (p : ℝ) ^ t.depth := by
  have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 :=
    sub_nonneg.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p))
  rw [← sum_fpFourierLevelL1]
  have hle : ∑ k ∈ range (n + 1), fpFourierLevelL1 t.eval k ≤
      ∑ k ∈ range (t.depth + 1), (t.depth.choose k : ℝ) * ((p : ℝ) - 1) ^ k := by
    have hsplit : ∑ k ∈ range (n + 1), fpFourierLevelL1 t.eval k ≤
        ∑ k ∈ range (n + 1), (t.depth.choose k : ℝ) * ((p : ℝ) - 1) ^ k :=
      sum_le_sum fun k _ => fpFourierLevelL1_eval_le_choose t hv k
    refine hsplit.trans ?_
    rcases le_or_gt n t.depth with hnd | hdn
    · exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hnd))
        fun _ _ _ => by positivity
    · rw [← sum_subset (range_mono (Nat.succ_le_succ hdn.le))]
      intro k _ hk
      have hgt : t.depth < k := Nat.lt_of_not_ge (by simpa [mem_range] using hk)
      simp [Nat.choose_eq_zero_of_lt hgt]
  refine hle.trans_eq ?_
  have hbin := add_pow ((p : ℝ) - 1) (1 : ℝ) t.depth
  simp only [sub_add_cancel, one_pow, mul_one] at hbin
  rw [hbin]
  exact sum_congr rfl fun k _ => by ring

end Cslib.Circuits.Boolean.FpFourierSwitching
