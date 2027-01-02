/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.CornacchiaPellPowersHurwitzAndJacobiFourSquares.JacobiFourSquares
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Normalized representations of a prime as a sum of four squares

Let `p` be a prime with `p % 4 = 1`. In every representation of `p` as an ordered sum of four
integer squares exactly one of the four integers is odd. By Jacobi's theorem there are `8 (p + 1)`
representations, so `p + 1` of them have their odd integer in the first place and positive. These
representations index the generators of the Cayley graphs of Lubotzky, Phillips and Sarnak.

## Main definitions

* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.oddFirstReps`: the normalized representations.

## Main results

* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.card_oddFirstReps`: [Roth2006],
  Corollary 13.16.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006]
-/

public section

open Finset

namespace Cslib.NumberTheory.QuadraticFormsAndFourSquares

/-- The quadruples `(a, b, c, d)` of integers with `a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n` for which `a`
is odd and positive and `b`, `c`, `d` are even ([Roth2006], §13.5, p. 410). -/
@[expose] def oddFirstReps (n : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  (fourSquareReps n).filter fun (a, b, c, d) => 0 < a ∧ Odd a ∧ Even b ∧ Even c ∧ Even d

private theorem sq_emod_four (a : ℤ) : a ^ 2 % 4 = if Odd a then 1 else 0 := by
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h; ring_nf; omega
  · obtain ⟨k, rfl⟩ := Int.not_odd_iff_even.1 h; ring_nf; omega

/-- In a sum of four squares congruent to one modulo four, exactly one term is odd. -/
private theorem count_odd {a b c d : ℤ} {n : ℕ} (hn : n % 4 = 1)
    (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n) :
    (if Odd a then 1 else 0) + (if Odd b then 1 else 0) + (if Odd c then 1 else 0) +
      (if Odd d then 1 else 0) = 1 := by
  have ha := sq_emod_four a
  have hb := sq_emod_four b
  have hc := sq_emod_four c
  have hd := sq_emod_four d
  have hn' : (n : ℤ) % 4 = 1 := by omega
  split_ifs at * <;> omega

/-- For `n % 4 = 1`, one eighth of the representations of `n` as an ordered sum of four squares are
normalized. -/
theorem fourSquareCount_eq_eight_mul_card_oddFirstReps {n : ℕ} (hn : n % 4 = 1) :
    fourSquareCount n = 8 * #(oddFirstReps n) := by
  have hmem {a b c d : ℤ} : (a, b, c, d) ∈ fourSquareReps n ↔
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n := mem_fourSquareReps_iff
  have h₁ : fourSquareCount n = ∑ q ∈ fourSquareReps n,
      ((if Odd q.1 then 1 else 0) + (if Odd q.2.1 then 1 else 0) +
        (if Odd q.2.2.1 then 1 else 0) + (if Odd q.2.2.2 then 1 else 0)) := by
    rw [fourSquareCount, card_eq_sum_ones]
    exact sum_congr rfl fun ⟨a, b, c, d⟩ hq => (count_odd hn (hmem.1 hq)).symm
  have hswap (f : ℤ × ℤ × ℤ × ℤ → ℤ × ℤ × ℤ × ℤ) (hf : ∀ q, f (f q) = q)
      (hf' : ∀ q ∈ fourSquareReps n, f q ∈ fourSquareReps n) (g : ℤ × ℤ × ℤ × ℤ → ℕ) :
      ∑ q ∈ fourSquareReps n, g (f q) = ∑ q ∈ fourSquareReps n, g q :=
    sum_bij' (fun q _ => f q) (fun q _ => f q) hf' hf' (fun q _ => hf q) (fun q _ => hf q)
      fun _ _ => rfl
  have h₂ := hswap (fun q => (q.2.1, q.1, q.2.2.1, q.2.2.2)) (fun _ => rfl)
    (fun ⟨a, b, c, d⟩ h => hmem.2 (by rw [← hmem.1 h]; ring)) fun q => if Odd q.1 then 1 else 0
  have h₃ := hswap (fun q => (q.2.2.1, q.2.1, q.1, q.2.2.2)) (fun _ => rfl)
    (fun ⟨a, b, c, d⟩ h => hmem.2 (by rw [← hmem.1 h]; ring)) fun q => if Odd q.1 then 1 else 0
  have h₄ := hswap (fun q => (q.2.2.2, q.2.1, q.2.2.1, q.1)) (fun _ => rfl)
    (fun ⟨a, b, c, d⟩ h => hmem.2 (by rw [← hmem.1 h]; ring)) fun q => if Odd q.1 then 1 else 0
  have h₅ := hswap (fun q => (-q.1, q.2)) (fun ⟨a, q⟩ => by simp)
    (fun ⟨a, b, c, d⟩ h => hmem.2 (by rw [← hmem.1 h]; ring))
    fun q => if Odd q.1 ∧ 0 < q.1 then 1 else 0
  have h₆ : ∑ q ∈ fourSquareReps n, (if Odd q.1 then 1 else 0) =
      ∑ q ∈ fourSquareReps n, (if Odd q.1 ∧ 0 < q.1 then 1 else 0) +
        ∑ q ∈ fourSquareReps n, (if Odd (-q.1) ∧ 0 < -q.1 then 1 else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun ⟨a, b, c, d⟩ _ => ?_
    simp only [odd_neg]
    by_cases ha : Odd a
    · have : a ≠ 0 := by rintro rfl; simp at ha
      rcases lt_or_gt_of_ne this with h | h
      · simp [ha, h.not_gt, h]
      · simp [ha, h.not_gt, h]
    · simp [ha]
  have h₇ : ∑ q ∈ fourSquareReps n, (if Odd q.1 ∧ 0 < q.1 then 1 else 0) =
      #(oddFirstReps n) := by
    rw [← Finset.card_filter, oddFirstReps]
    refine congrArg card (filter_congr fun ⟨a, b, c, d⟩ hq => ?_)
    have h := count_odd hn (hmem.1 hq)
    constructor
    · rintro ⟨ha, hpos⟩
      rw [ite_eq_left ha] at h
      refine ⟨hpos, ha, ?_, ?_, ?_⟩ <;> rw [← Int.not_odd_iff_even] <;> intro h' <;>
        rw [ite_eq_left h'] at h <;> omega
    · exact fun h => ⟨h.2.1, h.1⟩
  rw [h₁, sum_add_distrib, sum_add_distrib, sum_add_distrib]
  simp only at h₂ h₃ h₄ h₅
  rw [h₂, h₃, h₄, h₆, h₅, h₇]
  ring

/-- **[Roth2006], Corollary 13.16**: a prime `p` with `p % 4 = 1` has `p + 1` representations as a
sum of four squares in which the first integer is odd and positive and the others are even. -/
theorem card_oddFirstReps {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    #(oddFirstReps p) = p + 1 := by
  have h := fourSquareCount_eq_eight_mul_card_oddFirstReps hp4
  rw [fourSquareCount_odd (Nat.odd_iff.2 (by omega))] at h
  have hdiv : (Icc 1 p).filter (· ∣ p) = {1, p} := by
    ext d
    simp only [mem_filter, mem_Icc, mem_insert, mem_singleton, Nat.dvd_prime hp]
    have := hp.one_lt
    omega
  rw [hdiv, sum_pair hp.one_lt.ne] at h
  omega

end Cslib.NumberTheory.QuadraticFormsAndFourSquares
