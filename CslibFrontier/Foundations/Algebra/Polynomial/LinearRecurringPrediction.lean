/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Polynomial.LinearRecurringSequence

/-!
# Predicting the outputs of a linear feedback shift register from a window

A linear feedback shift register (LFSR) of length `L` over a field `K` produces a sequence `u`
that solves a linear recurrence `E` of order `L` (Mathlib's `LinearRecurrence`). Its state at
time `n` is `(u n, …, u (n + L - 1))`, and a bit computed from the state by a linear function,
`d n = ∑ cᵢ u (n + i)`, is term `n` of `aeval shift p u` for the polynomial `p = ∑ cᵢ X ^ i`
(`Cslib.LinearRecurringSeq.aeval_shift_apply`). Such a bit sequence solves the same recurrence
(`LinearRecurrence.IsSolution.aeval_shift`), so its linear complexity is at most `L`.

When the last tap is nonzero (the constant term of the characteristic polynomial, `-E.coeffs 0`
by `LinearRecurrence.charPoly_coeff_zero`, does not vanish), any `2L` consecutive bits determine
the whole bit sequence, earlier and later bits alike
(`Cslib.LinearRecurringSeq.aeval_shift_eq_of_forall_lt_two_mul_add`). The taps and the linear
function need not be known: two registers of length at most `L`, with any taps and any linear
output functions, whose bit sequences agree on `2L` consecutive positions have equal bit
sequences. Equivalently, there is one predictor, a function of the observed window only, that
returns the whole bit sequence of every such register
(`Cslib.LinearRecurringSeq.exists_predictor`). This is the uniqueness half of Massey's theorem
for the first `2L` terms [Massey, Theorem 2 and Corollary, p. 125][Massey1969], moved to any
window by running the recurrence backwards (`Cslib.LinearRecurringSeq.eq_of_forall_lt_two_mul_add`);
the Berlekamp–Massey algorithm, which computes the predictor, is not part of this file.

In a random-delay countermeasure whose delays are linear functions of the state of a plain LFSR
(issue #11009, milestone 3), an attacker who reads `2L` consecutive delay bits from the traces
can therefore predict every other delay bit. The statement assumes that the observed bits are
consecutive outputs of the register, as when the register runs on the clock of the observations.

## Main results

* `LinearRecurrence.charPoly_coeff_zero`: the constant term of the characteristic polynomial of
  a recurrence of positive order is `-E.coeffs 0`.
* `LinearRecurrence.IsSolution.aeval_shift`: a linear function of the state of a solution solves
  the same recurrence.
* `Cslib.LinearRecurringSeq.aeval_shift_eq_of_forall_lt_two_mul_add`: linear output bits of two
  LFSRs of length at most `L` with nonzero last taps that agree on `2L` consecutive positions are
  equal.
* `Cslib.LinearRecurringSeq.exists_predictor`: a single function of the `2L` observed bits
  predicts every such bit sequence.

## References

* [J. L. Massey, *Shift-register synthesis and BCH decoding*][Massey1969], Theorem 2 and its
  Corollary, p. 125.
-/

public section

open Polynomial

namespace LinearRecurrence

variable {K : Type*} [Field K]

/-- **The constant term of the characteristic polynomial** of a recurrence of positive order is
`-E.coeffs 0`: it is nonzero exactly when the oldest term of the state enters the feedback, the
*last tap* of the shift register. -/
theorem charPoly_coeff_zero (E : LinearRecurrence K) (hE : 0 < E.order) :
    E.charPoly.coeff 0 = -E.coeffs ⟨0, hE⟩ := by
  rw [charPoly, coeff_sub, finsetSum_coeff, Finset.sum_eq_single ⟨0, hE⟩
    (fun i _ hi => coeff_monomial_of_ne _ fun h => hi (Fin.ext h.symm))
    (by simp)]
  simp [coeff_monomial, hE.ne']

/-- **A linear function of the state solves the same recurrence**: if `u` solves `E`, so does
`aeval shift p u`, whose term `n` is `∑ cᵢ u (n + i)` for `p = ∑ cᵢ X ^ i`. -/
theorem IsSolution.aeval_shift {E : LinearRecurrence K} {u : ℕ → K} (hu : E.IsSolution u)
    (p : K[X]) : E.IsSolution (aeval Cslib.LinearRecurringSeq.shift p u) := by
  rw [E.isSolution_iff_aeval_shift] at hu ⊢
  rw [← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp, hu, map_zero]

end LinearRecurrence

namespace Cslib.LinearRecurringSeq

variable {K : Type*} [Field K]

/-- **Any `2L` consecutive linear output bits of an LFSR determine all of them**: let `u` and `v`
be outputs of linear recurrences `E` and `F` of order at most `L` with nonzero last taps (nonzero
constant terms of the characteristic polynomials), with unknown taps, and let `p` and `q` be
linear functions of the state. If the bit sequences `aeval shift p u` and `aeval shift q v`
agree on the positions `m, …, m + 2L - 1`, they agree everywhere, before the window as well as
after it. Over `𝔽₂` these are the delay bits of a plain LFSR, and `2L` of them predict all the
others [Massey, Theorem 2 and Corollary, p. 125][Massey1969]. -/
theorem aeval_shift_eq_of_forall_lt_two_mul_add {E F : LinearRecurrence K}
    (hE : E.charPoly.coeff 0 ≠ 0) (hF : F.charPoly.coeff 0 ≠ 0) {L : ℕ} (hEL : E.order ≤ L)
    (hFL : F.order ≤ L) {u v : ℕ → K} (hu : E.IsSolution u) (hv : F.IsSolution v) (p q : K[X])
    (m : ℕ) (h : ∀ i < 2 * L, aeval shift p u (m + i) = aeval shift q v (m + i)) :
    aeval shift p u = aeval shift q v :=
  eq_of_isSolution_of_forall_lt_two_mul_add hE hF hEL hFL (hu.aeval_shift p) (hv.aeval_shift q)
    m h

/-- **The attacker's predictor is a function of the window**: for a length bound `L` and a window
position `m`, one function `predict` of the `2L` bits observed at `m, …, m + 2L - 1` returns the
whole bit sequence `aeval shift p u` of every LFSR `u` of length at most `L` with nonzero last
tap, whatever its taps `E` and its linear output function `p`. -/
theorem exists_predictor (L m : ℕ) : ∃ predict : (Fin (2 * L) → K) → ℕ → K,
    ∀ E : LinearRecurrence K, E.charPoly.coeff 0 ≠ 0 → E.order ≤ L →
      ∀ u, E.IsSolution u → ∀ p : K[X],
        predict (fun i => aeval shift p u (m + i)) = aeval shift p u := by
  classical
  let Out (d : ℕ → K) : Prop := ∃ (E : LinearRecurrence K) (u : ℕ → K) (p : K[X]),
    E.charPoly.coeff 0 ≠ 0 ∧ E.order ≤ L ∧ E.IsSolution u ∧ d = aeval shift p u
  refine ⟨fun w => if h : ∃ d, Out d ∧ (fun i : Fin (2 * L) => d (m + i)) = w then h.choose
    else 0, fun E hE hEL u hu p => ?_⟩
  have h : ∃ d, Out d ∧ (fun i : Fin (2 * L) => d (m + i)) =
      fun i : Fin (2 * L) => aeval shift p u (m + i) := ⟨_, ⟨E, u, p, hE, hEL, hu, rfl⟩, rfl⟩
  dsimp only
  split_ifs
  obtain ⟨⟨F, v, q, hF, hFL, hv, hd⟩, hw⟩ := h.choose_spec
  rw [hd] at hw ⊢
  exact aeval_shift_eq_of_forall_lt_two_mul_add hF hE hFL hEL hv hu q p m fun i hi =>
    congrFun hw ⟨i, hi⟩

end Cslib.LinearRecurringSeq
