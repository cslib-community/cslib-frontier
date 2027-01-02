/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ReedMuller
public import CslibFrontier.Foundations.Data.MvPolynomial.Multilinear
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.Data.Code.ReedMullerExtension
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Majority logic decoding of binary Reed–Muller codes

Let `P` be a polynomial of degree at most `#S` over `𝔽₂`. Fix the variables outside `S` and sum the
values of `P` over all assignments to the variables in `S`. The result is the coefficient of
`∏ i ∈ S, X i`, whatever the fixed values are. So a word that disagrees with `P` in few places gives
the right coefficient for most choices of the fixed values, and a majority vote finds it.

The majority logic decoder of Reed finds the coefficients of a polynomial of degree at most `r` in
this way, from degree `r` down to degree `0`. It subtracts the part found so far before each level.
It corrects every pattern of fewer than `2 ^ (m - r) / 2` errors, half the distance of the code.

## Main definitions

* `Cslib.Code.subcubePoint`: the point with given coordinates in `S` and outside `S`.
* `Cslib.Code.majorityCoeff`: the majority vote for one coefficient.
* `Cslib.Code.majorityLogicDecode`: the decoder. It returns the table of coefficients.

## Main results

* `Cslib.Code.sum_eval_subcubePoint`: a subcube sum is a coefficient.
* `Cslib.Code.card_filter_exists_subcubePoint_ne_le`: few errors meet few subcubes.
* `Cslib.Code.majorityCoeff_eq_coeff`: one vote is correct.
* `Cslib.Code.majorityLogicDecode_correct`,
  `Cslib.Code.majorityLogicDecode_correct_of_lt_minDist`: the decoder is correct.

## References

* [V. Guruswami, A. Rudra, M. Sudan, *Essential Coding Theory*][GuruswamiRudraSudan2025],
  Section 13.2
-/

@[expose] public section

namespace Cslib.Code

open Finset MvPolynomial Cslib.ForMathlib.MvPolynomial

variable {m : ℕ}

/-! ### Subcubes -/

section Subcube

variable {R : Type*}

/-- The point `(S ← a, Sᶜ ← b)` whose coordinates in `S` are given by `a` and whose coordinates
outside `S` are given by `b` [GuruswamiRudraSudan2025, Definition 13.2.3, p. 279]. The coordinates
are indexed by the elements of `S` and of its complement. -/
def subcubePoint (S : Finset (Fin m)) (a : {i // i ∈ S} → R) (b : {i // i ∉ S} → R) : Fin m → R :=
  fun i => if h : i ∈ S then a ⟨i, h⟩ else b ⟨i, h⟩

theorem subcubePoint_of_mem {S : Finset (Fin m)} (a : {i // i ∈ S} → R) (b : {i // i ∉ S} → R)
    {i : Fin m} (h : i ∈ S) : subcubePoint S a b i = a ⟨i, h⟩ := dite_eq_left h

theorem subcubePoint_of_notMem {S : Finset (Fin m)} (a : {i // i ∈ S} → R) (b : {i // i ∉ S} → R)
    {i : Fin m} (h : i ∉ S) : subcubePoint S a b i = b ⟨i, h⟩ := dite_eq_right h

/-- At most `e` of the subcubes `Sᶜ ← b` contain one of `e` disagreements
[GuruswamiRudraSudan2025, Exercise 13.11, p. 287]. -/
theorem card_filter_exists_subcubePoint_ne_le [Fintype R] [DecidableEq R]
    (f g : (Fin m → R) → R) (S : Finset (Fin m)) :
    #{b : {i // i ∉ S} → R | ∃ a, f (subcubePoint S a b) ≠ g (subcubePoint S a b)} ≤
      hammingDist f g := by
  rw [hammingDist]
  refine (card_le_card fun b hb => ?_).trans
    (card_image_le (f := fun (x : Fin m → R) (i : {i // i ∉ S}) => x i.val))
  obtain ⟨a, ha⟩ := (mem_filter.mp hb).2
  exact mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, ha⟩,
    funext fun i => subcubePoint_of_notMem a b i.property⟩

end Subcube

/-! ### Multilinear representatives -/

/-- Every polynomial of degree at most `r` over `𝔽₂` has the values of a multilinear polynomial of
degree at most `r`. -/
theorem exists_multilinearEval_eq {r : ℕ} {P : MvPolynomial (Fin m) (ZMod 2)}
    (hP : P.totalDegree ≤ r) :
    ∃ c : Finset (Fin m) → ZMod 2, (∀ S, r < #S → c S = 0) ∧
      ∀ x, eval x P = multilinearEval c x := by
  refine ⟨fun S => ∑ d ∈ P.support with d.support = S, P.coeff d, fun S hS => ?_, fun x => ?_⟩
  · refine sum_eq_zero fun d hd => ?_
    obtain ⟨hdP, rfl⟩ := mem_filter.mp hd
    have h1 := (le_totalDegree hdP).trans hP
    have h2 : #d.support ≤ d.sum fun _ e => e := by
      rw [Finsupp.sum, card_eq_sum_ones]
      exact sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    omega
  · have hpow (a : ZMod 2) {k : ℕ} (hk : k ≠ 0) : a ^ k = a := by
      rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) a with rfl | rfl <;> simp [hk]
    simp only [multilinearEval, sum_mul]
    rw [eval_eq, ← sum_fiberwise P.support fun d => d.support]
    refine sum_congr rfl fun S _ => sum_congr rfl fun d hd => ?_
    obtain rfl := (mem_filter.mp hd).2
    exact congrArg _ (prod_congr rfl fun i hi => hpow _ (Finsupp.mem_support_iff.mp hi))

/-! ### Subcube sums -/

/-- **A subcube sum is a coefficient.** Let `P` be a polynomial over `𝔽₂` of degree at most `#S`.
For every assignment `b` of the variables outside `S`, the sum of the values of `P` over the
assignments of the variables in `S` is the coefficient of `∏ i ∈ S, X i`
[GuruswamiRudraSudan2025, Proposition 13.2.1, p. 278]. -/
theorem sum_eval_subcubePoint {P : MvPolynomial (Fin m) (ZMod 2)} {S : Finset (Fin m)}
    (hP : P.totalDegree ≤ #S) (b : {i // i ∉ S} → ZMod 2) :
    ∑ a, eval (subcubePoint S a b) P = P.coeff (setExponent S) := by
  have hpow (k : ℕ) : ∑ x : ZMod 2, x ^ k = if k = 0 then 0 else 1 := by
    rcases eq_or_ne k 0 with rfl | hk
    · decide
    · rw [show (univ : Finset (ZMod 2)) = {0, 1} from rfl, sum_pair (by decide)]
      simp [hk]
  have hmono (d : Fin m →₀ ℕ) : ∑ a, ∏ i, subcubePoint S a b i ^ d i =
      (∏ i : {i // i ∈ S}, if d i = 0 then 0 else 1) * ∏ i : {i // i ∉ S}, b i ^ d i := by
    have h (a : {i // i ∈ S} → ZMod 2) : ∏ i, subcubePoint S a b i ^ d i =
        (∏ i : {i // i ∈ S}, a i ^ d i) * ∏ i : {i // i ∉ S}, b i ^ d i := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ S)]
      congr 1
      · exact prod_congr (by ext; simp) fun i _ => by rw [subcubePoint_of_mem a b i.property]
      · exact prod_congr (by ext; simp) fun i _ => by rw [subcubePoint_of_notMem a b i.property]
    simp_rw [h, ← sum_mul, ← hpow]
    rw [Fintype.prod_sum]
  simp_rw [eval_eq', sum_comm (s := univ), ← mul_sum, hmono]
  rw [sum_eq_single (setExponent S)]
  · have h1 : ∏ i : {i // i ∈ S}, (if setExponent S i = 0 then (0 : ZMod 2) else 1) = 1 :=
      prod_eq_one fun i _ => by simp [setExponent_apply, i.property]
    have h2 : ∏ i : {i // i ∉ S}, b i ^ setExponent S i = 1 :=
      prod_eq_one fun i _ => by simp [setExponent_apply, i.property]
    rw [h1, h2, mul_one, mul_one]
  · intro d hd hne
    by_cases hall : ∀ i ∈ S, d i ≠ 0
    · refine absurd ?_ hne
      have hle : ∑ i, d i ≤ #S := by
        rw [← Finsupp.sum_fintype d (fun _ e => e) fun _ => rfl]
        exact (le_totalDegree hd).trans hP
      have hge (i : Fin m) : setExponent S i ≤ d i := by
        rw [setExponent_apply]
        split_ifs with h
        · exact Nat.one_le_iff_ne_zero.mpr (hall i h)
        · exact Nat.zero_le _
      have hsum : ∑ i, setExponent S i = #S := by simp [setExponent_apply]
      refine Finsupp.ext fun i => ?_
      exact ((sum_eq_sum_iff_of_le fun i _ => hge i).mp
        (le_antisymm (sum_le_sum fun i _ => hge i) (hle.trans_eq hsum.symm)) i (mem_univ i)).symm
    · push Not at hall
      obtain ⟨i, hi, h0⟩ := hall
      rw [prod_eq_zero (mem_univ (⟨i, hi⟩ : {i // i ∈ S})) (by simp [h0]), zero_mul, mul_zero]
  · intro h
    rw [notMem_support_iff.mp h, zero_mul]

/-! ### The decoder -/

/-- The majority, over all assignments `b` of the variables outside `S`, of the sums of `f` over
the subcubes `Sᶜ ← b`. A tie gives `0`. -/
def majorityCoeff (f : (Fin m → ZMod 2) → ZMod 2) (S : Finset (Fin m)) : ZMod 2 :=
  if Fintype.card ({i // i ∉ S} → ZMod 2) <
      2 * #{b : {i // i ∉ S} → ZMod 2 | ∑ a, f (subcubePoint S a b) = 1} then 1 else 0

/-- **One majority vote.** If `f` disagrees with a polynomial `P` of degree at most `#S` in fewer
than half as many points as there are subcubes, then the majority of the subcube sums of `f` is the
coefficient of `∏ i ∈ S, X i` in `P` [GuruswamiRudraSudan2025, Exercise 13.9, p. 287]. -/
theorem majorityCoeff_eq_coeff {f : (Fin m → ZMod 2) → ZMod 2} {P : MvPolynomial (Fin m) (ZMod 2)}
    {S : Finset (Fin m)} (hP : P.totalDegree ≤ #S)
    (he : 2 * hammingDist f (fun x => eval x P) < 2 ^ (m - #S)) :
    majorityCoeff f S = P.coeff (setExponent S) := by
  have hcard : Fintype.card ({i // i ∉ S} → ZMod 2) = 2 ^ (m - #S) := by
    simp [ZMod.card]
  have hbad := card_filter_exists_subcubePoint_ne_le f (fun x => eval x P) S
  have hgood {b : {i // i ∉ S} → ZMod 2}
      (h : ∑ a, f (subcubePoint S a b) ≠ P.coeff (setExponent S)) :
      ∃ a, f (subcubePoint S a b) ≠ eval (subcubePoint S a b) P := by
    by_contra! hb
    exact h (by simp_rw [hb]; exact sum_eval_subcubePoint hP b)
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset ({i // i ∉ S} → ZMod 2)))
    fun b => ∑ a, f (subcubePoint S a b) = 1
  rw [card_univ, hcard] at hsplit
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rw [majorityCoeff, hcard]
  rcases h01 (P.coeff (setExponent S)) with h | h
  · have := (card_le_card fun b hb => mem_filter.mpr ⟨mem_univ b, hgood (by
      rw [(mem_filter.mp hb).2, h]; decide)⟩ :
      #{b : {i // i ∉ S} → ZMod 2 | ∑ a, f (subcubePoint S a b) = 1} ≤ _).trans hbad
    rw [h, ite_eq_right (by omega)]
  · have := (card_le_card fun b hb => mem_filter.mpr ⟨mem_univ b, hgood (by
      rw [h]; exact (mem_filter.mp hb).2)⟩ :
      #{b : {i // i ∉ S} → ZMod 2 | ¬ ∑ a, f (subcubePoint S a b) = 1} ≤ _).trans hbad
    rw [h, ite_eq_left (by omega)]

/-- One level of the decoder: subtract the part found so far, and vote for the coefficients of
degree `t`. -/
def majorityLevel (f : (Fin m → ZMod 2) → ZMod 2) (t : ℕ) (c : Finset (Fin m) → ZMod 2) :
    Finset (Fin m) → ZMod 2 :=
  fun S => if #S = t then majorityCoeff (fun x => f x - multilinearEval c x) S else c S

/-- The levels `n - 1, …, 0` of the decoder, in this order. -/
def majorityLevels (f : (Fin m → ZMod 2) → ZMod 2) :
    ℕ → (Finset (Fin m) → ZMod 2) → Finset (Fin m) → ZMod 2
  | 0, c => c
  | t + 1, c => majorityLevels f t (majorityLevel f t c)

/-- **The majority logic decoder** for the binary Reed–Muller code of degree `r`
[GuruswamiRudraSudan2025, Algorithm 13.2.1, p. 280]. From degree `r` down to degree `0`, it finds
the coefficients of each degree by majority votes on the word minus the part already found. The
output is the table of coefficients of a multilinear polynomial. -/
def majorityLogicDecode (r : ℕ) (f : (Fin m → ZMod 2) → ZMod 2) : Finset (Fin m) → ZMod 2 :=
  majorityLevels f (r + 1) 0

private theorem majorityLevels_eq {f : (Fin m → ZMod 2) → ZMod 2} {q : Finset (Fin m) → ZMod 2}
    (n : ℕ) (he : 2 * hammingDist f (multilinearEval q) < 2 ^ (m - (n - 1))) :
    majorityLevels f n (fun S => if n ≤ #S then q S else 0) = q := by
  induction n with
  | zero => simp [majorityLevels]
  | succ t ih =>
    rw [Nat.add_sub_cancel] at he
    have hstep : majorityLevel f t (fun S => if t + 1 ≤ #S then q S else 0) =
        fun S => if t ≤ #S then q S else 0 := by
      funext S
      rw [majorityLevel]
      split_ifs with h1 h2 h3 h4
      · have hdeg : (multilinearPolynomial fun T => if t + 1 ≤ #T then 0 else q T).totalDegree
            ≤ #S := totalDegree_multilinearPolynomial_le fun T hT => ite_eq_left (by omega)
        have hdist : hammingDist (fun x => f x - multilinearEval (fun S =>
            if t + 1 ≤ #S then q S else 0) x) (fun x => eval x (multilinearPolynomial fun T =>
              if t + 1 ≤ #T then 0 else q T)) = hammingDist f (multilinearEval q) := by
          simp only [hammingDist, eval_multilinearPolynomial]
          congr 1
          refine filter_congr fun x _ => not_congr ?_
          rw [sub_eq_iff_eq_add]
          have : multilinearEval q x = multilinearEval (fun T => if t + 1 ≤ #T then 0 else q T) x +
              multilinearEval (fun T => if t + 1 ≤ #T then q T else 0) x := by
            simp only [multilinearEval, ← sum_add_distrib, ← add_mul]
            refine sum_congr rfl fun T _ => ?_
            split_ifs <;> simp
          rw [this]
        rw [majorityCoeff_eq_coeff hdeg (by rw [hdist, h1]; exact he), coeff_multilinearPolynomial,
          ite_eq_right (by omega)]
      all_goals first | rfl | omega
    rw [majorityLevels, hstep]
    exact ih (he.trans_le (Nat.pow_le_pow_right two_pos (by omega)))

/-- On a word within half the distance of a multilinear polynomial of degree at most `r`, the
majority logic decoder returns exactly the coefficients of that polynomial. -/
theorem majorityLogicDecode_eq {r : ℕ} {f : (Fin m → ZMod 2) → ZMod 2}
    {c : Finset (Fin m) → ZMod 2} (hc : ∀ S, r < #S → c S = 0)
    (he : 2 * hammingDist f (multilinearEval c) < 2 ^ (m - r)) : majorityLogicDecode r f = c := by
  have h := majorityLevels_eq (f := f) (q := c) (r + 1) (by simpa using he)
  rwa [show (fun S : Finset (Fin m) => if r + 1 ≤ #S then c S else 0) = 0 from funext fun S => by
    split_ifs with hS
    · exact hc S hS
    · rfl] at h

/-- **Correctness of the majority logic decoder** [GuruswamiRudraSudan2025, Lemma 13.2.5, p. 279].
If a word disagrees with a polynomial `Q` of degree at most `r` in fewer than `2 ^ (m - r) / 2`
points, then the decoder outputs a polynomial of degree at most `r` with the values of `Q`. -/
theorem majorityLogicDecode_correct {r : ℕ} {f : (Fin m → ZMod 2) → ZMod 2}
    {Q : MvPolynomial (Fin m) (ZMod 2)} (hQ : Q.totalDegree ≤ r)
    (he : 2 * hammingDist f (fun x => eval x Q) < 2 ^ (m - r)) :
    (multilinearPolynomial (majorityLogicDecode r f)).totalDegree ≤ r ∧
      ∀ x, eval x (multilinearPolynomial (majorityLogicDecode r f)) = eval x Q := by
  obtain ⟨c, hc, hQc⟩ := exists_multilinearEval_eq hQ
  rw [show (fun x => eval x Q) = multilinearEval c from funext hQc] at he
  rw [majorityLogicDecode_eq hc he]
  exact ⟨totalDegree_multilinearPolynomial_le hc, fun x => by
    rw [eval_multilinearPolynomial, hQc]⟩

/-- **The majority logic decoder corrects up to half the distance** [GuruswamiRudraSudan2025,
Theorem 13.2.6, p. 280, correctness part]: if twice the number of errors is below the distance of
the binary Reed–Muller code of degree `r`, then the decoder returns the codeword. This theorem makes
no claim about the running time. -/
theorem majorityLogicDecode_correct_of_lt_minDist {r : ℕ}
    {f g : (Fin m → ZMod 2) → ZMod 2} (hg : g ∈ reedMuller (ZMod 2) m r)
    (he : ((2 * hammingDist f g : ℕ) : ℕ∞) <
      minDist (reedMuller (ZMod 2) m r : Set ((Fin m → ZMod 2) → ZMod 2))) :
    multilinearEval (majorityLogicDecode r f) = g := by
  obtain ⟨Q, hQ, rfl⟩ := mem_reedMuller.mp hg
  rw [minDist_reedMuller_zmod_two, Nat.cast_lt] at he
  funext x
  rw [← eval_multilinearPolynomial]
  exact (majorityLogicDecode_correct hQ he).2 x

end Cslib.Code
