/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ProbabilisticPoly.SparsityLowerBounds.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import CslibFrontier.Foundations.Probability.FinDistCoin
import CslibFrontier.Computability.Circuit.Boolean.ProbabilisticPoly.RealOr.LowerBound
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log

/-!
# A probabilistic polynomial of logarithmic degree for OR

The construction of Beigel, Reingold and Spielman and of Tarui computes `1 - OR_n` as a product
of factors `1 - ∑_{i ∈ A} xᵢ`, each summed over an independent random sample `A` of the
coordinates. A factor is right at the all-false point, and it vanishes whenever its sample picks up
exactly one `1` of the input. The sampling rate `1 / (4 · 2ᵃ)` isolates a one with probability at
least `3 / 16` when the input has between `2ᵃ` and `2 · 2ᵃ` ones, so `4 t` factors at each of the
`s` scales `a < s`, with `n < 2 ˢ`, are all wrong with probability at most `2⁻ᵗ`. This gives a
probabilistic polynomial for `OR_n` of degree `4 s t` and error `2⁻ᵗ`, over every commutative ring
(`Cslib.Circuits.Boolean.ProbabilisticPoly.exists_probPoly_orBool_of_lt_two_pow`), and so of
degree at most `16 log₂ n` at error `1/3`
(`Cslib.Circuits.Boolean.ProbabilisticPoly.exists_probPoly_orBool_degreeLe_logb`). Over the reals
this matches the lower bound `log₂ n / 3300` of
`CslibFrontier.Computability.Circuit.Boolean.ProbabilisticPoly.RealOr.LowerBound` up to the
constant.

This is the classical construction of Section 1 of [AnthropicCryptoNotes2026OrProbabilisticDegree],
due to [BeigelReingoldSpielman1991] and [Tarui1993].

## Main results

* `Cslib.Circuits.Boolean.ProbabilisticPoly.le_prob_isolates`: a sample at rate `q` isolates one
  of `w` ones with probability at least `w q (1 - w q)`.
* `Cslib.Circuits.Boolean.ProbabilisticPoly.exists_probPoly_orBool_of_lt_two_pow`: degree `4 s t`
  and error `2⁻ᵗ`.
* `Cslib.Circuits.Boolean.ProbabilisticPoly.exists_probPoly_orBool_degreeLe_logb`: degree at most
  `16 log₂ n` at error `1/3`.

## References

* [Claude (Anthropic crypto-notes 000209), *The probabilistic degree of OR over the reals is
  logarithmic*, Section 1][AnthropicCryptoNotes2026OrProbabilisticDegree]
* [R. Beigel, N. Reingold, D. Spielman, *The perceptron strikes back*][BeigelReingoldSpielman1991]
* [J. Tarui, *Probabilistic polynomials, AC⁰ functions and the polynomial-time
  hierarchy*][Tarui1993]
-/

public section

namespace Cslib.Circuits.Boolean.ProbabilisticPoly

open Finset Real Cslib.Probability

variable {n : ℕ}

/-- The sample `A` picks up exactly one `1` of `x`. -/
def Isolates (A x : Fin n → Bool) : Prop :=
  ∃ i, ∀ j, (A j && x j) = true ↔ j = i

/-- A sample at rate `q` isolates one of the `w` ones of `x` with probability at least
`w q (1 - w q)`. -/
theorem le_prob_isolates {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (x : Fin n → Bool) :
    #{i | x i = true} * q * (1 - #{i | x i = true} * q) ≤
      (FinDist.pi fun _ : Fin n => FinDist.coin q h0 h1).prob (Isolates · x) := by
  classical
  set X : Finset (Fin n) := {i | x i = true}
  let only (i : Fin n) (A : Fin n → Bool) : Prop := ∀ j, j ∈ X → A j = decide (j = i)
  have each (i) (hi : i ∈ X) :
      q * (1 - #X * q) ≤ (FinDist.pi fun _ : Fin n => FinDist.coin q h0 h1).prob (only i) := by
    rw [FinDist.prob_pi_forall (fun _ => FinDist.coin q h0 h1)
      (fun j b => j ∈ X → b = decide (j = i))]
    have hterm (j : Fin n) : (FinDist.coin q h0 h1).prob (fun b => j ∈ X → b = decide (j = i)) =
        if j ∈ X then (if j = i then q else 1 - q) else 1 := by
      by_cases hj : j ∈ X
      · simp only [hj, true_implies, ite_true, FinDist.prob, Fintype.sum_bool, FinDist.coin_pmf]
        by_cases hji : j = i <;> simp [hji]
      · simp only [hj, false_implies, FinDist.prob_true, ite_false]
    simp only [hterm]
    rw [prod_ite, prod_const_one, mul_one, ← mul_prod_erase _ _ (mem_filter.2 ⟨mem_univ i, hi⟩)]
    simp only [ite_true]
    rw [prod_congr rfl (g := fun _ => 1 - q) fun j hj => by
      rw [ite_eq_right (ne_of_mem_erase hj)], prod_const]
    have hcard : #((univ.filter fun j => j ∈ X).erase i) ≤ #X :=
      card_erase_le.trans (card_le_card fun j hj => (mem_filter.1 hj).2)
    have bern : 1 - #X * q ≤ (1 - q) ^ #X :=
      calc 1 - #X * q = 1 + #X * -q := by ring
        _ ≤ (1 + -q) ^ #X := one_add_mul_le_pow (by linarith) #X
        _ = (1 - q) ^ #X := by ring
    gcongr
    exact bern.trans (pow_le_pow_of_le_one (by linarith) (by linarith) hcard)
  -- The events `only i` are disjoint, and each one isolates `i`.
  have hsum : ∑ i ∈ X, (FinDist.pi fun _ : Fin n => FinDist.coin q h0 h1).prob (only i) ≤
      (FinDist.pi fun _ : Fin n => FinDist.coin q h0 h1).prob (Isolates · x) := by
    simp only [FinDist.prob_eq_expect_ite]
    rw [← FinDist.expect_sum]
    refine FinDist.expect_mono _ fun A => ?_
    by_cases hA : Isolates A x
    · rw [ite_eq_left hA]
      rw [sum_boole]
      exact_mod_cast card_le_one.2 fun i hi j hj => by
        simp only [mem_filter, only] at hi hj
        have := hi.2 i hi.1
        have := hj.2 i hi.1
        simp_all
    · rw [ite_eq_right hA]
      refine (sum_eq_zero fun i hi => ite_eq_right fun honly => hA ⟨i, fun j => ?_⟩).le
      constructor
      · intro hj
        simp only [Bool.and_eq_true] at hj
        have := honly j (by simpa [X] using hj.2)
        simpa [hj.1] using this.symm
      · rintro rfl
        have := honly j hi
        simp only [decide_true] at this
        simp only [this, Bool.true_and]
        simpa [X] using hi
  calc _ ≤ ∑ i ∈ X, q * (1 - #X * q) := by simp [mul_assoc]
    _ ≤ _ := (sum_le_sum each).trans hsum

variable (n) in
/-- Independent samples for `s` scales with `4 t` samples at each: scale `a` is sampled at rate
`1 / (4 · 2ᵃ)`. -/
noncomputable def orSamples (s t : ℕ) : FinDist ℝ (Fin s × Fin (4 * t) → Fin n → Bool) :=
  FinDist.pi fun a => FinDist.pi fun _ => FinDist.coin (1 / (4 * 2 ^ a.1.val))
    (by positivity) ((div_le_one (by positivity)).2 (by
      have : (1 : ℝ) ≤ 2 ^ a.1.val := one_le_pow₀ one_le_two
      linarith))

/-- If the input has a one and `n < 2 ˢ`, then very likely some sample isolates a one. -/
theorem prob_none_isolates_le {s : ℕ} {x : Fin n → Bool} (hx : 1 ≤ #{i | x i = true})
    (covers : n < 2 ^ s) (t : ℕ) :
    (orSamples n s t).prob (fun A => ∀ a, ¬Isolates (A a) x) ≤ 1 / 2 ^ t := by
  classical
  set w := #{i | x i = true}
  -- The scale `a = ⌊log₂ w⌋` of the weight.
  have hw : w ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
  let a : Fin s := ⟨Nat.log 2 w, (Nat.log_lt_iff_lt_pow one_lt_two (by omega)).2 (by omega)⟩
  have below : 2 ^ a.val ≤ w := Nat.pow_log_le_self 2 (by omega)
  have above : w < 2 * 2 ^ a.val := by
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self one_lt_two w
  let miss (b : Fin s) : ℝ := (FinDist.pi fun _ : Fin n => FinDist.coin (1 / (4 * 2 ^ b.val))
    (by positivity) ((div_le_one (by positivity)).2 (by
      have : (1 : ℝ) ≤ 2 ^ b.val := one_le_pow₀ one_le_two
      linarith))).prob fun A => ¬Isolates A x
  have right_scale : miss a ≤ 13 / 16 := by
    have hit := le_prob_isolates (q := 1 / (4 * 2 ^ a.val)) (by positivity)
      ((div_le_one (by positivity)).2 (by
        have : (1 : ℝ) ≤ 2 ^ a.val := one_le_pow₀ one_le_two
        linarith)) x
    have hb : (2 : ℝ) ^ a.val ≤ w := by exact_mod_cast below
    have ha : (w : ℝ) ≤ 2 * 2 ^ a.val := by exact_mod_cast above.le
    have hpos : (0 : ℝ) < 2 ^ a.val := by positivity
    have low : 1 / 4 ≤ (w : ℝ) * (1 / (4 * 2 ^ a.val)) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      linarith
    have high : (w : ℝ) * (1 / (4 * 2 ^ a.val)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    simp only [miss, FinDist.prob_compl]
    nlinarith [mul_nonneg (sub_nonneg.2 low) (sub_nonneg.2 high)]
  have nonneg (b : Fin s) : 0 ≤ miss b := FinDist.prob_nonneg _ _
  calc _ = ∏ b : Fin s × Fin (4 * t), miss b.1 := by
        rw [orSamples, FinDist.prob_pi_forall _ fun b A => ¬Isolates A x]
    _ = ∏ b : Fin s, miss b ^ (4 * t) := by
        rw [Fintype.prod_prod_type]
        simp
    _ ≤ miss a ^ (4 * t) := by
        rw [← mul_prod_erase _ _ (mem_univ a)]
        exact mul_le_of_le_one_right (pow_nonneg (nonneg a) _)
          (prod_le_one₀ (fun b _ => pow_nonneg (nonneg b) _) fun b _ =>
            pow_le_one₀ (nonneg b) (FinDist.prob_le_one _ _))
    _ ≤ (13 / 16) ^ (4 * t) := pow_le_pow_left₀ (nonneg a) right_scale _
    _ ≤ 1 / 2 ^ t := by
        rw [pow_mul, ← one_div_pow]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) t

universe u

variable (R : Type u) [CommRing R]

/-- **The construction of Beigel, Reingold and Spielman and of Tarui.** Over every commutative
ring, if `n < 2 ˢ` then `OR_n` has a probabilistic polynomial of degree `4 s t` and error `2⁻ᵗ`. -/
theorem exists_probPoly_orBool_of_lt_two_pow {s : ℕ} (covers : n < 2 ^ s) (t : ℕ) :
    ∃ P : ProbPoly.{u, 0, 0} R (Fin n), P.DegreeLe (s * (4 * t)) ∧
      P.ComputesWithError 0 1 (orBool n) (1 / 2 ^ t) := by
  classical
  let factor (S : Fin n → Bool) : MvPolynomial (Fin n) R :=
    1 - ∑ i ∈ univ.filter (S · = true), MvPolynomial.X i
  let poly (A : Fin s × Fin (4 * t) → Fin n → Bool) : MvPolynomial (Fin n) R :=
    1 - ∏ b, factor (A b)
  have hfactor (S : Fin n → Bool) : (factor S).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
  have heval (A : Fin s × Fin (4 * t) → Fin n → Bool) (x : Fin n → Bool) :
      MvPolynomial.eval (encodeBits 0 1 x) (poly A) =
        1 - ∏ b, (1 - ∑ i ∈ univ.filter (A b · = true), encodeBit (0 : R) 1 (x i)) := by
    simp [poly, factor, encodeBits_apply]
  refine ⟨ProbPoly.ofFinDist (orSamples n s t) poly, fun A _ => ?_, fun x => ?_⟩
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ b, (factor (A b)).totalDegree ≤ ∑ _b : Fin s × Fin (4 * t), 1 :=
          sum_le_sum fun b _ => hfactor (A b)
      _ = s * (4 * t) := by simp
  · -- The error is the probability that the polynomial is wrong at `x`.
    have herr : (ProbPoly.ofFinDist (orSamples n s t) poly).errorProb 0 1 (orBool n) x =
        (orSamples n s t).prob fun A =>
          MvPolynomial.eval (encodeBits 0 1 x) (poly A) ≠ encodeBit 0 1 (orBool n x) := by
      simp only [ProbPoly.errorProb, FinDist.prob]
      refine sum_congr rfl fun A _ => ?_
      split_ifs <;> first | rfl | simp_all [ProbPoly.ofFinDist]
    rw [herr]
    by_cases hzero : ∀ i, x i = false
    · have hx : orBool n x = false := by simp [orBool, hzero]
      refine le_trans (le_of_eq ?_) (by positivity)
      refine (FinDist.prob_congr _ fun A => ?_).trans (FinDist.prob_false _)
      simp [heval, hx, hzero]
    · have hx : orBool n x = true := by
        simp only [orBool, decide_eq_true_eq]
        simpa using hzero
      have hone : 1 ≤ #{i | x i = true} := by
        obtain ⟨i, hi⟩ := not_forall.1 hzero
        exact card_pos.2 ⟨i, by simpa using hi⟩
      refine le_trans (FinDist.prob_mono _ fun A wrong b ⟨i, alone⟩ => wrong ?_)
        (prob_none_isolates_le hone covers t)
      have hsum : ∑ j ∈ univ.filter (A b · = true), encodeBit (0 : R) 1 (x j) = 1 := by
        rw [sum_eq_single_of_mem i]
        · have := (alone i).2 rfl
          simp only [Bool.and_eq_true] at this
          simp [this.2]
        · have := (alone i).2 rfl
          simp only [Bool.and_eq_true] at this
          simpa using this.1
        · intro j hj ne
          have hAj : A b j = true := by simpa using hj
          have : x j = false := by
            by_contra h
            exact ne ((alone j).1 (by simpa [hAj] using h))
          simp [this]
      rw [heval, hx, prod_eq_zero (mem_univ b) (by rw [hsum, sub_self]), sub_zero,
        encodeBit_true]

/-- **An `O(log n)` upper bound at constant error.** Over every commutative ring, `OR_n` with
`n ≥ 2` has a probabilistic polynomial with error `1/3` and degree at most `16 log₂ n`. -/
theorem exists_probPoly_orBool_degreeLe_logb (hn : 2 ≤ n) :
    ∃ d : ℕ, (d : ℝ) ≤ 16 * logb 2 n ∧ ∃ P : ProbPoly.{u, 0, 0} R (Fin n), P.DegreeLe d ∧
      P.ComputesWithError 0 1 (orBool n) (1 / 3) := by
  obtain ⟨P, hdeg, herr⟩ := exists_probPoly_orBool_of_lt_two_pow R
    (Nat.lt_pow_succ_log_self one_lt_two n) 2
  refine ⟨(Nat.log 2 n + 1) * (4 * 2), ?_, P, hdeg, fun x => (herr x).trans (by norm_num)⟩
  have one : (1 : ℝ) ≤ Nat.log 2 n := mod_cast Nat.log_pos one_lt_two hn
  have floor : (Nat.log 2 n : ℝ) ≤ logb 2 n := natLog_le_logb _ 2
  push_cast
  linarith

-- Non-vacuity of the lower bound: the construction meets its hypotheses over the reals, so the
-- real probabilistic degree of `OR_n` at error `1/3` lies between `log₂ n / 3300` and
-- `16 log₂ n`.
example (hn : 2 ≤ n) : ∃ d : ℕ, logb 2 n / 3300 ≤ d ∧ (d : ℝ) ≤ 16 * logb 2 n ∧
    ∃ P : ProbPoly.{0, 0, 0} ℝ (Fin n), P.DegreeLe d ∧
      P.ComputesWithError 0 1 (orBool n) (1 / 3) := by
  obtain ⟨d, hd, P, hdeg, herr⟩ := exists_probPoly_orBool_degreeLe_logb ℝ hn
  exact ⟨d, ProbPoly.logb_div_le_degree_of_computesWithError_orBool hn hdeg herr, hd, P, hdeg,
    herr⟩

end Cslib.Circuits.Boolean.ProbabilisticPoly
