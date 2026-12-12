/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.SmallBias
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.RealExpect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Even-moment concentration for small-bias distributions

For a `(2 * k)`-wise `δ`-biased distribution `X` on the cube `ι → Bool`, expanding
`E[(∑ i, signVal (x i)) ^ (2 * k)]` against characters `χ_S` counts walks on the cube ending at
`S`. Under the uniform distribution, any walk of length `m + 1` ending at `S` with `i ∈ S` must
flip coordinate `i` at least once; deleting one occurrence of `i` maps it to a walk of length `m`
ending at `S ∆ {i}` with multiplicity at most `m + 1`. This elementary recurrence gives the
uniform even-moment bound `(2 * k * |ι|) ^ k`, and each `(2 * k)`-wise `δ`-bias error contributes
at most `δ * |ι| ^ (2 * k)` (`Cslib.BitString.IsKWiseSmallBias.sum_toReal_mul_sum_signVal_pow_le`).

Combining this moment bound with linear composition
(`Cslib.BitString.IsSmallBias.isKWiseSmallBias_map_dotProduct`) yields simultaneous concentration
over a finite family of `(2 * k)`-wise linearly independent Boolean parity observations
(`Cslib.BitString.IsSmallBias.exists_mem_support_forall_abs_sum_signVal_lt`).

## Main results

* `Cslib.BitString.IsKWiseSmallBias.sum_toReal_mul_sum_signVal_pow_le`: even moments of the sign
  sum under a `(2 * k)`-wise `δ`-biased distribution are at most
  `(2 * k * |ι|) ^ k + δ * |ι| ^ (2 * k)`.
* `Cslib.BitString.sum_ne_zero_of_surjective_dotProduct`: surjectivity of a Boolean linear
  evaluation map implies every nonempty subset of rows has nonzero sum.
* `Cslib.BitString.IsSmallBias.exists_mem_support_forall_abs_sum_signVal_lt`: simultaneous
  moment-method concentration over a finite family of `(2 * k)`-wise linearly independent parity
  observations of a `δ`-biased distribution.
-/

public section

namespace Cslib.BitString

open Finset Probability Cslib.Probability.PMF
open scoped BigOperators

section Moments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def signedMoment (X : PMF (ι → Bool)) (S : Finset ι) (k : ℕ) : ℝ :=
  ∑ x, (X x).toReal * (chi ℝ S x * (∑ i, signVal (x i)) ^ k)

private theorem signedMoment_succ (X : PMF (ι → Bool)) (S : Finset ι) (k : ℕ) :
    signedMoment X S (k + 1) = ∑ i : ι, signedMoment X (symmDiff S {i}) k := by
  unfold signedMoment
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [pow_succ', ← mul_assoc, mul_sum, sum_mul, ← chi_singleton, chi_mul_chi]

private theorem signedMoment_zero (X : PMF (ι → Bool)) (S : Finset ι) :
    signedMoment X S 0 = bias X S := by
  simp only [signedMoment, pow_zero, mul_one, bias]

private theorem signedMoment_uniform_zero (S : Finset ι) :
    signedMoment (PMF.uniformOfFintype (ι → Bool)) S 0 = if S = ∅ then 1 else 0 := by
  rw [signedMoment_zero, bias_uniformOfFintype]

private theorem signedMoment_uniform_nonneg (S : Finset ι) (k : ℕ) :
    0 ≤ signedMoment (PMF.uniformOfFintype (ι → Bool)) S k := by
  induction k generalizing S with
  | zero => rw [signedMoment_uniform_zero]; split <;> simp
  | succ k ih =>
    rw [signedMoment_succ]
    exact sum_nonneg fun i _ => ih _

private theorem signedMoment_uniform_erase (S : Finset ι) (i : ι) (hi : i ∈ S) (k : ℕ) :
    signedMoment (PMF.uniformOfFintype (ι → Bool)) S (k + 1) ≤
      (k + 1 : ℝ) * signedMoment (PMF.uniformOfFintype (ι → Bool)) (symmDiff S {i}) k := by
  have h₀ (T : Finset ι) (ht : i ∈ T) :
      signedMoment (PMF.uniformOfFintype (ι → Bool)) T 0 = 0 := by
    rw [signedMoment_uniform_zero, ite_eq_right (ne_empty_of_mem ht)]
  have hnext (S : Finset ι) (hi : i ∈ S) (j : ι) (hj : j ≠ i) : i ∈ symmDiff S {j} := by
    simp [symmDiff, hi, Ne.symm hj]
  induction k generalizing S with
  | zero =>
    rw [signedMoment_succ]
    simp only [Nat.cast_zero, zero_add, one_mul]
    rw [sum_eq_single_of_mem i (mem_univ i) (fun j _ hj => h₀ _ (hnext S hi j hj))]
  | succ k ih =>
    let R := symmDiff S {i}
    rw [signedMoment_succ]
    calc
      _ ≤ ∑ j : ι, ((if j = i then signedMoment (PMF.uniformOfFintype (ι → Bool)) R (k + 1)
            else 0) +
          (k + 1 : ℝ) * signedMoment (PMF.uniformOfFintype (ι → Bool)) (symmDiff R {j}) k) := by
        refine sum_le_sum fun j _ => ?_
        by_cases hj : j = i
        · subst j
          rw [ite_eq_left rfl]
          exact le_add_of_nonneg_right
            (mul_nonneg (by positivity) (signedMoment_uniform_nonneg _ _))
        · rw [ite_eq_right hj, zero_add]
          have hm := ih _ (hnext S hi j hj)
          rw [symmDiff_right_comm] at hm
          exact hm
      _ = _ := by
        rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ i), ← mul_sum, ← signedMoment_succ]
        change signedMoment (PMF.uniformOfFintype (ι → Bool)) R (k + 1) + _ =
          (↑(k + 1) + 1 : ℝ) * signedMoment (PMF.uniformOfFintype (ι → Bool)) R (k + 1)
        push_cast
        ring

private theorem signedMoment_uniform_even (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    signedMoment (PMF.uniformOfFintype (ι → Bool)) (∅ : Finset ι) (2 * k) ≤
      (2 * k * (Fintype.card ι : ℝ)) ^ k := by
  induction k with
  | zero => simp [signedMoment_uniform_zero]
  | succ k ih =>
    rw [Nat.mul_succ, signedMoment_succ]
    calc
      _ ≤ ∑ _i : ι, ((2 * k : ℕ) + 1 : ℝ) *
            signedMoment (PMF.uniformOfFintype (ι → Bool)) (∅ : Finset ι) (2 * k) := by
        refine sum_le_sum fun i _ => ?_
        have he : symmDiff (∅ : Finset ι) {i} = {i} := by simp [symmDiff]
        rw [he]
        simpa only [symmDiff_self, bot_eq_empty] using
          signedMoment_uniform_erase {i} i (mem_singleton_self i) (2 * k)
      _ ≤ (2 * ↑(k + 1) * (Fintype.card ι : ℝ)) ^ (k + 1) := by
        rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, pow_succ']
        push_cast
        refine mul_le_mul ?_ (ih.trans ?_) (signedMoment_uniform_nonneg _ _) (by positivity)
        · nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
        · gcongr
          linarith

private theorem signedMoment_le {X : PMF (ι → Bool)} {m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hX : IsKWiseSmallBias m δ X) (S : Finset ι) (k : ℕ) (hSk : #S + k ≤ m) :
    signedMoment X S k ≤
      signedMoment (PMF.uniformOfFintype (ι → Bool)) S k + δ * (Fintype.card ι : ℝ) ^ k := by
  induction k generalizing S with
  | zero =>
    rw [signedMoment_zero, signedMoment_uniform_zero, pow_zero, mul_one]
    by_cases h : S = ∅
    · subst S
      simp [hδ]
    · rw [ite_eq_right h, zero_add]
      exact (le_abs_self _).trans (hX S (ne_empty_iff_nonempty.mp h) (by omega))
  | succ k ih =>
    rw [signedMoment_succ, signedMoment_succ]
    refine (sum_le_sum fun i (_ : i ∈ univ) => ih (symmDiff S {i}) ?_).trans_eq ?_
    · have hcard : #(symmDiff S {i}) ≤ #S + 1 :=
        (card_le_card symmDiff_subset_union).trans (card_union_le S {i})
      omega
    · rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, pow_succ]
      ring

/-- A `(2 * k)`-wise `δ`-biased distribution has the same `2 k`-th sign-sum moment bound as uniform
independent signs up to `δ * |ι| ^ (2 * k)`. -/
theorem IsKWiseSmallBias.sum_toReal_mul_sum_signVal_pow_le {X : PMF (ι → Bool)}
    {δ : ℝ} {k : ℕ} (hX : IsKWiseSmallBias (2 * k) δ X) (hδ : 0 ≤ δ) :
    ∑ x, (X x).toReal * (∑ i, signVal (x i)) ^ (2 * k) ≤
      (2 * k * (Fintype.card ι : ℝ)) ^ k + δ * (Fintype.card ι : ℝ) ^ (2 * k) := by
  have h := (signedMoment_le hδ hX ∅ (2 * k) (by simp)).trans
    (add_le_add (signedMoment_uniform_even ι k) (le_refl _))
  simpa only [signedMoment, chi_empty, one_mul] using h

end Moments

/-- Surjectivity of a Boolean linear evaluation map `x ↦ (i ↦ c i ⬝ᵥ x)` certifies that every
nonempty subset of rows `c i` has nonzero sum. -/
theorem sum_ne_zero_of_surjective_dotProduct {κ ι : Type*} [Fintype κ] (c : ι → κ → Bool)
    (hc : Function.Surjective fun x : κ → Bool => fun i => c i ⬝ᵥ x)
    (T : Finset ι) (hT : T.Nonempty) : ∑ i ∈ T, c i ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ := hT
  obtain ⟨x, hx⟩ := hc (fun j => if j = i then 1 else 0)
  intro hz
  have h : (∑ j ∈ T, c j) ⬝ᵥ x = 1 := by
    rw [sum_dotProduct]
    exact (sum_congr rfl fun j _ => congrFun hx j).trans (by simp [hi])
  rw [hz, zero_dotProduct] at h
  exact zero_ne_one h

/-- Simultaneous moment-method concentration on a finite collection of `(2 * k)`-wise linearly
independent Boolean linear observations of a `δ`-biased distribution `X`: if the moment-method
union bound holds, some point in `X.support` has sign-sum strictly below `a` on every observation
family `c j`. This is a nonuniform existence statement within `X.support`, without a search-time
guarantee. -/
theorem IsSmallBias.exists_mem_support_forall_abs_sum_signVal_lt {κ ι J : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [Fintype J]
    {X : PMF (κ → Bool)} {δ : ℝ} (hX : IsSmallBias δ X) (hδ : 0 ≤ δ)
    (c : J → ι → κ → Bool) (k : ℕ)
    (hc : ∀ j (T : Finset ι), T.Nonempty → #T ≤ 2 * k → ∑ i ∈ T, c j i ≠ 0)
    {a : ℝ} (ha : 0 ≤ a)
    (hbudget : Fintype.card J * ((2 * k * (Fintype.card ι : ℝ)) ^ k +
      δ * (Fintype.card ι : ℝ) ^ (2 * k)) < a ^ (2 * k)) :
    ∃ x ∈ X.support, ∀ j, |∑ i, signVal (c j i ⬝ᵥ x)| < a := by
  classical
  let Y (x : κ → Bool) (j : J) := ∑ i, signVal (c j i ⬝ᵥ x)
  let B := (2 * k * (Fintype.card ι : ℝ)) ^ k + δ * (Fintype.card ι : ℝ) ^ (2 * k)
  have hm (j : J) : ∑ x, (X x).toReal * Y x j ^ (2 * k) ≤ B := by
    have h := (hX.isKWiseSmallBias_map_dotProduct (hc j)).sum_toReal_mul_sum_signVal_pow_le hδ
    simpa only [sum_map_mul] using h
  have ht : ∑ x, (X x).toReal * ∑ j, Y x j ^ (2 * k) ≤ Fintype.card J * B := by
    have hswap : ∑ x, (X x).toReal * ∑ j, Y x j ^ (2 * k) =
        ∑ j, ∑ x, (X x).toReal * Y x j ^ (2 * k) := by
      simp_rw [mul_sum]
      exact Finset.sum_comm
    rw [hswap]
    exact (sum_le_sum fun j _ => hm j).trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul])
  by_contra! hall
  have hlow : a ^ (2 * k) ≤ ∑ x, (X x).toReal * ∑ j, Y x j ^ (2 * k) :=
    le_sum_toReal_mul_of_support X fun x hx => by
      obtain ⟨j, hj⟩ := hall x hx
      have hpow : a ^ (2 * k) ≤ Y x j ^ (2 * k) := by
        rw [← (even_two_mul k).pow_abs (Y x j)]
        exact pow_le_pow_left₀ ha hj _
      exact hpow.trans (single_le_sum (f := fun j => Y x j ^ (2 * k))
        (fun j _ => (even_two_mul k).pow_nonneg _) (mem_univ j))
  exact hbudget.not_ge (hlow.trans ht)

end Cslib.BitString
