/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.SmallBias
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.FieldTheory.Finite.Subfield
import CslibFrontier.Tactic.NatDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The powering construction of small-bias spaces

Let `F` be a field with `2 ^ m` elements, written as `m`-bit strings by an additive bijection
`bits : F ≃+ BitString m`. The *powering sample space* of Alon, Goldreich, Håstad and Peralta
[Alon, Goldreich, Håstad and Peralta, §5, Construction 3, p. 10][AlonGoldreichHastadPeralta1992]
(June 14, 1992 version) maps a seed
`(x, y) ∈ F × F`, which is `2 m` bits, to the `n` bits `⟨bits (x ^ i), bits y⟩`, `i < n`, where
`⟨u, v⟩ = u ⬝ᵥ v` is the inner product of bit strings modulo two
(`Cslib.BitString.powering`).

The parity of the bits in a set `S` is `⟨bits (p_S x), bits y⟩` for the polynomial
`p_S = ∑_{i ∈ S} X ^ i`. For a fixed `x` with `p_S x ≠ 0` this is an unbiased bit over the
uniform `y`, and with `p_S x = 0` it is constantly zero, so the bias at `S` is the fraction of roots
of `p_S` in `F` (`Cslib.BitString.bias_powering`). A nonempty `S` gives a nonzero `p_S` of degree
less than `n`, so the powering space is `((n - 1) / 2 ^ m)`-biased
(`Cslib.BitString.isSmallBias_powering`).
Fields with `2 ^ m` elements exist for every `m ≠ 0`, so `2 m` uniform bits can be stretched to
`n` bits with bias at most `(n - 1) / 2 ^ m`
(`Cslib.BitString.exists_isSmallBias_uniformOfFintype_map`).

These are statements about distributions; computing the sample space efficiently needs arithmetic
in `F`, which is not certified here.

## Main definitions

* `Cslib.BitString.powering`: the powering sample space.

## Main results

* `Cslib.BitString.IsSmallBias.expect_sum_signVal_pow_le` bounds even moments by pairing.
* `Cslib.BitString.exists_short_seed_forall_linear_observations` gives simultaneous control
  over surjective observation maps using the same powering generator.

* `Cslib.BitString.bias_powering`: the bias of the powering space at `S` is the fraction of roots
  of `∑_{i ∈ S} X ^ i`.
* `Cslib.BitString.isSmallBias_powering`: the powering space is `((n - 1) / |F|)`-biased.
* `Cslib.BitString.exists_isSmallBias_uniformOfFintype_map`: `2 m` uniform bits stretch to `n` bits
  with bias at most `(n - 1) / 2 ^ m`.

## References

* [N. Alon, O. Goldreich, J. Håstad, R. Peralta, *Simple constructions of almost `k`-wise
  independent random variables*][AlonGoldreichHastadPeralta1992]
-/

@[expose] public section

namespace Cslib.BitString

open Finset Probability
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] {m : ℕ}

/-- The *powering sample space* of Alon, Goldreich, Håstad and Peralta
[Alon, Goldreich, Håstad and Peralta, §5, Construction 3, p. 10][AlonGoldreichHastadPeralta1992]
(June 14, 1992 version): the seed
`(x, y) ∈ F × F` gives the `n` bits `⟨bits (x ^ i), bits y⟩`, `i < n`, inner products of bit
strings modulo two. -/
def powering (bits : F ≃+ BitString m) (n : ℕ) (s : F × F) : BitString n :=
  fun i => bits (s.1 ^ (i : ℕ)) ⬝ᵥ bits s.2

variable (bits : F ≃+ BitString m) {n : ℕ}

omit [Fintype F] in
/-- The character of `S` at a point of the powering space is the sign of the inner product of
`bits (∑_{i ∈ S} x ^ i)` with `bits y`. -/
private theorem chi_powering (S : Finset (Fin n)) (s : F × F) :
    chi ℝ S (powering bits n s) = signVal (bits (∑ i ∈ S, s.1 ^ (i : ℕ)) ⬝ᵥ bits s.2) := by
  rw [chi_eq_signVal_parityOn, parityOn_eq_sum, map_sum, sum_dotProduct]
  rfl

/-- The inner product of `bits a` with the bits of a uniformly random field element is unbiased
unless `a = 0`. -/
theorem expect_signVal_dotProduct [DecidableEq F] (a : F) :
    𝔼 y, signVal (bits a ⬝ᵥ bits y) = if a = 0 then 1 else 0 := by
  rw [Fintype.expect_equiv bits.toEquiv (fun y => signVal (bits a ⬝ᵥ bits y))
    (fun v => signVal (bits a ⬝ᵥ v)) fun _ => rfl]
  simp only [signVal_dotProduct, expect_chi]
  congr 1
  rw [eq_iff_iff, filter_eq_empty_iff, ← map_eq_zero_iff bits bits.injective, funext_iff]
  simp only [mem_univ, true_implies, Bool.not_eq_true, Pi.zero_apply]
  rfl

/-- The bias of the powering space at `S` is the fraction of the roots of `∑_{i ∈ S} X ^ i` in
`F`. -/
theorem bias_powering [DecidableEq F] (S : Finset (Fin n)) :
    bias ((PMF.uniformOfFintype (F × F)).map (powering bits n)) S =
      dens {x : F | ∑ i ∈ S, x ^ (i : ℕ) = 0} := by
  rw [bias_uniformOfFintype_map, Fintype.expect_prod_type]
  simp only [chi_powering, expect_signVal_dotProduct]
  exact Fintype.expect_boole _

/-- A nonempty sum of distinct powers `x ^ i`, `i < n`, vanishes at fewer than `n` points of a
field. -/
theorem card_filter_sum_pow_eq_zero_le [DecidableEq F] {S : Finset (Fin n)}
    (hS : S.Nonempty) :
    #{x : F | ∑ i ∈ S, x ^ (i : ℕ) = 0} ≤ n - 1 := by
  classical
  set P : Polynomial F := ∑ i ∈ S, Polynomial.X ^ (i : ℕ)
  have hP : P ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := hS
    intro h
    have hcoeff := congrArg (·.coeff (i₀ : ℕ)) h
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Fin.val_inj,
      Polynomial.coeff_zero] at hcoeff
    rw [sum_ite_eq, ite_eq_left hi₀] at hcoeff
    exact one_ne_zero hcoeff
  have hdeg : P.natDegree ≤ n - 1 := by nat_degree
  exact (Polynomial.card_le_natDegree_of_forall_eval_eq_zero hP fun x hx => by
    simpa [P, Polynomial.eval_finsetSum] using hx).trans hdeg

/-- **The powering space has small bias** [Alon, Goldreich, Håstad and Peralta, §5, Proposition 3,
p. 10][AlonGoldreichHastadPeralta1992] (June 14, 1992 version): it is `((n - 1) / |F|)`-biased. -/
theorem isSmallBias_powering :
    IsSmallBias ((n - 1 : ℕ) / Fintype.card F : ℝ)
      ((PMF.uniformOfFintype (F × F)).map (powering bits n)) := fun S hS => by
  classical
  rw [bias_powering, abs_of_nonneg (by positivity), dens, NNRat.cast_div, NNRat.cast_natCast,
    NNRat.cast_natCast]
  gcongr
  exact_mod_cast card_filter_sum_pow_eq_zero_le (F := F) hS

/-- **Small-bias spaces from the powering construction**: for every `m ≠ 0` there is a map from
`2 m` bits to `n` bits whose image of the uniform distribution is `((n - 1) / 2 ^ m)`-biased. -/
theorem exists_isSmallBias_uniformOfFintype_map (n : ℕ) {m : ℕ} (hm : m ≠ 0) :
    ∃ g : BitString (2 * m) → BitString n,
      IsSmallBias ((n - 1 : ℕ) / 2 ^ m : ℝ) ((PMF.uniformOfFintype _).map g) := by
  obtain ⟨F, _, _, _, hF⟩ := exists_field_card_eq_two_pow hm
  classical
  obtain ⟨bits⟩ := nonempty_addEquiv_bitString hF
  let e : BitString (2 * m) ≃ F × F :=
    ((Equiv.arrowCongr (finCongr (two_mul m)) (Equiv.refl Bool)).trans
      ((Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
        (Equiv.sumArrowEquivProdArrow _ _ _))).trans
      (Equiv.prodCongr bits.toEquiv.symm bits.toEquiv.symm)
  refine ⟨powering bits n ∘ e, fun S hS => ?_⟩
  have h := isSmallBias_powering bits (n := n) S hS
  rw [bias_uniformOfFintype_map, hF] at h
  push_cast at h
  rwa [bias_uniformOfFintype_map, Fintype.expect_equiv e
    (fun s => chi ℝ S ((powering bits n ∘ e) s)) (fun s => chi ℝ S (powering bits n s))
    fun _ => rfl]

/-! ### Simultaneous concentration for linear observations of a short seed

For a fixed pivot grid, a Fourier coefficient indexed by `S` counts walks on the cube
that end at `S`. A distinguished coordinate of `S` must be flipped at least once.
Deleting one occurrence costs a factor at most the length of the walk. This bounds
even moments without enumerating pair partitions. -/

section Moments

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]

private noncomputable def signedMoment (g : σ → ι → Bool) (S : Finset ι) (k : ℕ) : ℝ :=
  𝔼 s, chi ℝ S (g s) * (∑ i, signVal (g s i)) ^ k

private theorem signedMoment_succ (g : σ → ι → Bool) (S : Finset ι) (k : ℕ) :
    signedMoment g S (k + 1) = ∑ i : ι, signedMoment g (symmDiff S {i}) k := by
  unfold signedMoment
  rw [← expect_sum_comm]
  refine expect_congr rfl fun s _ => ?_
  simp only [pow_succ', ← mul_assoc, mul_sum, sum_mul, ← chi_singleton, chi_mul_chi]

private theorem signedMoment_zero (S : Finset ι) :
    signedMoment id S 0 = if S = ∅ then 1 else 0 := by
  simp only [signedMoment, id_eq, pow_zero, mul_one, expect_chi]

private theorem signedMoment_nonneg (S : Finset ι) (k : ℕ) :
    0 ≤ signedMoment id S k := by
  induction k generalizing S with
  | zero => rw [signedMoment_zero]; split <;> simp
  | succ k ih =>
    rw [signedMoment_succ]
    exact sum_nonneg fun i _ => ih _

private theorem signedMoment_erase (S : Finset ι) (i : ι) (hi : i ∈ S) (k : ℕ) :
    signedMoment id S (k + 1) ≤ (k + 1 : ℝ) * signedMoment id (symmDiff S {i}) k := by
  have h₀ (T : Finset ι) (ht : i ∈ T) : signedMoment id T 0 = 0 := by
    rw [signedMoment_zero, if_neg (ne_empty_of_mem ht)]
  have hnext (S : Finset ι) (hi : i ∈ S) (j : ι) (hj : j ≠ i) : i ∈ symmDiff S {j} := by
    simp [symmDiff, hi, Ne.symm hj]
  induction k generalizing S with
  | zero =>
    rw [signedMoment_succ]
    simp only [Nat.cast_zero, zero_add, one_mul]
    rw [sum_eq_single_of_mem i (mem_univ i) (fun j _ hj => h₀ _ (hnext S hi j))]
  | succ k ih =>
    let R := symmDiff S {i}
    rw [signedMoment_succ]
    calc
      _ ≤ ∑ j : ι, ((if j = i then signedMoment id R (k + 1) else 0) +
          (k + 1 : ℝ) * signedMoment id (symmDiff R {j}) k) := by
        refine sum_le_sum fun j _ => ?_
        by_cases hj : j = i
        · subst j
          rw [if_pos rfl]
          exact le_add_of_nonneg_right (mul_nonneg (by positivity) (signedMoment_nonneg _ _))
        · rw [if_neg hj, zero_add]
          have hm := ih _ (hnext S hi j)
          rw [symmDiff_right_comm] at hm
          exact hm
      _ = _ := by
        rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ i), ← mul_sum, ← signedMoment_succ]
        change signedMoment id R (k + 1) + _ =
          (↑(k + 1) + 1 : ℝ) * signedMoment id R (k + 1)
        push_cast
        ring

private theorem signedMoment_even (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    signedMoment id (∅ : Finset ι) (2 * k) ≤ (2 * k * (Fintype.card ι : ℝ)) ^ k := by
  induction k with
  | zero => simp [signedMoment_zero]
  | succ k ih =>
    rw [Nat.mul_succ, signedMoment_succ]
    calc
      _ ≤ ∑ _i : ι, ((2 * k : ℕ) + 1 : ℝ) * signedMoment id (∅ : Finset ι) (2 * k) := by
        refine sum_le_sum fun i _ => ?_
        have he : symmDiff (∅ : Finset ι) {i} = {i} := by simp [symmDiff]
        rw [he]
        simpa only [symmDiff_self, bot_eq_empty] using
          signedMoment_erase {i} i (mem_singleton_self i) (2 * k)
      _ ≤ (2 * ↑(k + 1) * (Fintype.card ι : ℝ)) ^ (k + 1) := by
        rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, pow_succ']
        push_cast
        refine mul_le_mul ?_ (ih.trans ?_) (signedMoment_nonneg _ _) (by positivity)
        · nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
        · gcongr
          linarith

private theorem signedMoment_le [Nonempty σ] (g : σ → ι → Bool) {δ : ℝ} (hδ : 0 ≤ δ)
    (hg : IsSmallBias δ ((PMF.uniformOfFintype σ).map g)) (S : Finset ι) (k : ℕ) :
    signedMoment g S k ≤ signedMoment id S k + δ * (Fintype.card ι : ℝ) ^ k := by
  induction k generalizing S with
  | zero =>
    rw [signedMoment_zero]
    simp only [signedMoment, pow_zero, mul_one]
    by_cases h : S = ∅
    · subst S
      simp [expect_const univ_nonempty, hδ]
    · rw [if_neg h, zero_add, ← bias_uniformOfFintype_map]
      exact (le_abs_self _).trans (hg S (nonempty_iff_ne_empty.mpr h))
  | succ k ih =>
    rw [signedMoment_succ, signedMoment_succ]
    refine (sum_le_sum fun i (_ : i ∈ univ) => ih (symmDiff S {i})).trans_eq ?_
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, pow_succ]
    ring

/-- A `δ`-biased sample has the same even-moment bound as uniform signs up to
`δ M^(2k)`, where `M` is the number of observed bits. -/
theorem IsSmallBias.expect_sum_signVal_pow_le [Nonempty σ] {g : σ → ι → Bool}
    {δ : ℝ} (hg : IsSmallBias δ ((PMF.uniformOfFintype σ).map g)) (hδ : 0 ≤ δ) (k : ℕ) :
    𝔼 s, (∑ i, signVal (g s i)) ^ (2 * k) ≤
      (2 * k * (Fintype.card ι : ℝ)) ^ k + δ * (Fintype.card ι : ℝ) ^ (2 * k) := by
  have h := (signedMoment_le g hδ hg ∅ (2 * k)).trans
    (add_le_add (signedMoment_even ι k) (le_refl _))
  simpa only [signedMoment, chi_empty, one_mul] using h

/-- Surjectivity of a Boolean evaluation map certifies that every nonempty mask
on its outputs pulls back to a nonzero parity of its inputs. -/
theorem sum_ne_zero_of_surjective_dotProduct {n : ℕ} (c : ι → BitString n)
    (hc : Function.Surjective fun x : BitString n => fun i => c i ⬝ᵥ x)
    (T : Finset ι) (hT : T.Nonempty) : ∑ i ∈ T, c i ≠ 0 := by
  obtain ⟨i, hi⟩ := hT
  obtain ⟨x, hx⟩ := hc (fun j => if j = i then 1 else 0)
  intro hz
  have h : (∑ j ∈ T, c j) ⬝ᵥ x = 1 := by
    rw [sum_dotProduct]
    exact (sum_congr rfl (fun j _ => congrFun hx j)).trans (by simp [hi])
  rw [hz, zero_dotProduct] at h
  exact zero_ne_one h

/-- Simultaneous concentration on a finite collection of surjective Boolean linear
observations. The small-bias source can be fixed before the family is chosen.
For a pivot grid, `ι` indexes the cells, `n` counts coefficients and `J` indexes the
grids. The bound concerns existence of a good seed, without a search-time guarantee. -/
theorem IsSmallBias.exists_seed_forall_abs_sum_signVal_lt {n : ℕ} [Nonempty σ]
    {g : σ → BitString n} {δ : ℝ} (hg : IsSmallBias δ ((PMF.uniformOfFintype σ).map g))
    (hδ : 0 ≤ δ) {J : Type*} [Fintype J] (c : J → ι → BitString n)
    (hc : ∀ j, Function.Surjective fun x : BitString n => fun i => c j i ⬝ᵥ x)
    (k : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (hbudget : Fintype.card J * ((2 * k * (Fintype.card ι : ℝ)) ^ k +
      δ * (Fintype.card ι : ℝ) ^ (2 * k)) < a ^ (2 * k)) :
    ∃ s, ∀ j, |∑ i, signVal (c j i ⬝ᵥ g s)| < a := by
  let Y (s : σ) (j : J) := ∑ i, signVal (c j i ⬝ᵥ g s)
  let B := (2 * k * (Fintype.card ι : ℝ)) ^ k +
    δ * (Fintype.card ι : ℝ) ^ (2 * k)
  have hm (j : J) : 𝔼 s, Y s j ^ (2 * k) ≤ B := by
    have h := isKWiseSmallBias_card_iff.mp (hg.isKWiseSmallBias_map_dotProduct
      (c := c j) (fun T hT _ => sum_ne_zero_of_surjective_dotProduct (c j) (hc j) T hT))
    rw [PMF.map_comp] at h
    exact h.expect_sum_signVal_pow_le hδ k
  have ht : 𝔼 s, ∑ j, Y s j ^ (2 * k) ≤ Fintype.card J * B := by
    rw [expect_sum_comm]
    simpa only [sum_const, card_univ, nsmul_eq_mul] using
      sum_le_sum fun j (_ : j ∈ univ) => hm j
  obtain ⟨s, _, hs⟩ := exists_le_of_expect_le univ_nonempty ht
  refine ⟨s, fun j => ?_⟩
  by_contra! hj
  have hle : a ^ (2 * k) ≤ Y s j ^ (2 * k) := by
    rw [← (even_two_mul k).pow_abs (Y s j)]
    exact pow_le_pow_left₀ ha hj _
  exact (not_lt_of_ge (hle.trans ((single_le_sum
    (f := fun j => Y s j ^ (2 * k)) (fun j _ => (even_two_mul k).pow_nonneg _)
    (mem_univ j)).trans hs))) hbudget

/-- A generator on `2 m` bits with a good seed for every family meeting the moment
budget. In particular the output length `n` contributes through `(n - 1) / 2^m`. -/
theorem exists_short_seed_forall_linear_observations (n : ℕ) {m : ℕ} (hm : m ≠ 0)
    (J ι : Type*) [Fintype J] [Fintype ι] [DecidableEq ι] :
    ∃ g : BitString (2 * m) → BitString n, ∀ c : J → ι → BitString n,
      (∀ j, Function.Surjective fun x : BitString n => fun i => c j i ⬝ᵥ x) →
      ∀ (k : ℕ) (a : ℝ), 0 ≤ a →
      Fintype.card J * ((2 * k * (Fintype.card ι : ℝ)) ^ k +
        ((n - 1 : ℕ) / 2 ^ m : ℝ) * (Fintype.card ι : ℝ) ^ (2 * k)) < a ^ (2 * k) →
      ∃ s, ∀ j, |∑ i, signVal (c j i ⬝ᵥ g s)| < a := by
  obtain ⟨g, hg⟩ := exists_isSmallBias_uniformOfFintype_map n hm
  exact ⟨g, fun c hc k _ ha hb =>
    hg.exists_seed_forall_abs_sum_signVal_lt (by positivity) c hc k ha hb⟩

end Moments

end Cslib.BitString
