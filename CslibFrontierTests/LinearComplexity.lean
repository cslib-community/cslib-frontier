/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module

public import CslibFrontier.Foundations.FieldTheory.Finite.LinearComplexity
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryPolynomial

/-!
# Tests for linear complexity

Two shift-register sequences over `𝔽₂` of period `127`, with the irreducible characteristic
polynomials `p₁ = X ^ 7 + X ^ 6 + 1` and `p₂ = X ^ 7 + X + 1` and the state `1`, have certified
linear complexity `7`. Their sum has minimal polynomial `p₁ p₂`, both from the theorem on
distinct irreducible polynomials and from a certificate of its own, so its linear complexity is
`14`. The hypotheses of the theorem matter: a sum of two nonzero sequences with the same
polynomial `p₁` has linear complexity `7`, and a zero summand adds nothing. A wrong claim for
the sum is rejected, and a sequence of period `4` that no irreducible polynomial generates has a
certificate too.

The period words and the certificates were computed by an untrusted script (Berlekamp–Massey
for the polynomial, Gaussian elimination for the Hankel inverse), which is not part of the
library. Each kernel check takes under 0.3 s.
-/

public section

namespace CslibFrontierTests.LinearComplexity

open Cslib Cslib.LinearRecurringSeq Polynomial

/-- `X ^ 7 + X ^ 6 + 1`. -/
abbrev p₁ : ℕ := 0b11000001

/-- `X ^ 7 + X + 1`. -/
abbrev p₂ : ℕ := 0b10000011

/-- One period of the sequence with characteristic polynomial `p₁` and first terms
`1, 0, 0, 0, 0, 0, 0`. -/
def w₁ : ℕ := 4040834931373573182622934195791118209

/-- One period of the sequence with characteristic polynomial `p₂` and first terms
`1, 0, 0, 0, 0, 0, 0`. -/
def w₂ : ℕ := 168363426675789975674233829124643250305

/-- One period of the sequence with characteristic polynomial `p₁` and first terms
`1, 0, 1, 0, 1, 0, 1`. -/
def x₁ : ℕ := 167503989922316372984526455981787244117

/-- The first sequence. -/
abbrev u₁ : ℕ → ZMod 2 := periodicSeq 127 w₁

/-- The second sequence. -/
abbrev u₂ : ℕ → ZMod 2 := periodicSeq 127 w₂

/-- The third sequence, with the polynomial of the first. -/
abbrev v₁ : ℕ → ZMod 2 := periodicSeq 127 x₁

/-! ### Single shift registers -/

/-- The certificate for `u₁`. -/
def cert₁ : PeriodicMinpolyCert := ⟨127, w₁, p₁, [1, 96, 48, 24, 12, 6, 2]⟩

/-- The certificate for `u₂`. -/
def cert₂ : PeriodicMinpolyCert := ⟨127, w₂, p₂, [1, 64, 32, 16, 8, 4, 2]⟩

/-- The certificate for `v₁`. -/
def certV₁ : PeriodicMinpolyCert := ⟨127, x₁, p₁, [98, 49, 120, 60, 30, 15, 5]⟩

theorem cert₁_check : cert₁.check = true := by decide +kernel

theorem cert₂_check : cert₂.check = true := by decide +kernel

theorem certV₁_check : certV₁.check = true := by decide +kernel

theorem minpoly_u₁ : minpoly u₁ = polyOfCode p₁ := cert₁.minpoly_eq cert₁_check

theorem minpoly_u₂ : minpoly u₂ = polyOfCode p₂ := cert₂.minpoly_eq cert₂_check

theorem minpoly_v₁ : minpoly v₁ = polyOfCode p₁ := certV₁.minpoly_eq certV₁_check

theorem linearComplexity_u₁ : linearComplexity u₁ = 7 :=
  (cert₁.linearComplexity_eq cert₁_check).trans (by decide +kernel)

theorem linearComplexity_u₂ : linearComplexity u₂ = 7 :=
  (cert₂.linearComplexity_eq cert₂_check).trans (by decide +kernel)

theorem irreducible_p₁ : Irreducible (polyOfCode p₁) :=
  (isIrreducibleCode_iff _).1 (by decide +kernel)

theorem irreducible_p₂ : Irreducible (polyOfCode p₂) :=
  (isIrreducibleCode_iff _).1 (by decide +kernel)

/-- The irreducible-polynomial theorem gives the same minimal polynomial from the recurrence
alone. -/
example : minpoly u₁ = polyOfCode p₁ :=
  minpoly_eq_of_irreducible irreducible_p₁ (monic_polyOfCode (by decide))
    (minpoly_dvd_iff.1 minpoly_u₁.dvd) fun h => by
      have := congrFun h 0
      revert this
      decide +kernel

/-! ### The sum of two shift registers -/

/-- **The sum of the two registers has minimal polynomial `p₁ p₂` and linear complexity
`7 + 7`**, from `minpoly_sum_of_irreducible`. -/
theorem minpoly_u₁_add_u₂ :
    minpoly (u₁ + u₂) = polyOfCode p₁ * polyOfCode p₂ ∧ linearComplexity (u₁ + u₂) = 7 + 7 := by
  have h := minpoly_sum_of_irreducible Finset.univ ![polyOfCode p₁, polyOfCode p₂] ![u₁, u₂]
    (fun i _ => by fin_cases i <;> simp [irreducible_p₁, irreducible_p₂])
    (fun i _ => by fin_cases i <;> exact monic_polyOfCode (by decide))
    (fun i _ j _ hij => by
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd (polyOfCode_injective hij) (by decide))
    (fun i _ => by
      fin_cases i
      · exact minpoly_dvd_iff.1 minpoly_u₁.dvd
      · exact minpoly_dvd_iff.1 minpoly_u₂.dvd)
    (fun i _ h => by
      have := congrFun h 0
      fin_cases i <;> revert this <;> decide +kernel)
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h
  rw [h.1, h.2, natDegree_polyOfCode (by decide), natDegree_polyOfCode (by decide),
    ← Nat.log2_eq_log_two, ← Nat.log2_eq_log_two]
  exact ⟨rfl, by decide +kernel⟩

/-- The certificate for `u₁ + u₂`: the polynomial `25027` is `p₁ p₂`. -/
def certSum : PeriodicMinpolyCert := ⟨127, w₁ ^^^ w₂, 25027,
  [8739, 979, 12552, 6276, 3138, 1569, 4562, 10954, 14150, 7075, 15664, 7832, 3916, 9605]⟩

theorem certSum_check : certSum.check = true := by decide +kernel

/-- **The certified linear complexity of the sum is `7 + 7`**, checked directly. -/
theorem linearComplexity_u₁_add_u₂ : linearComplexity (u₁ + u₂) = 14 := by
  rw [periodicSeq_add]
  exact (certSum.linearComplexity_eq certSum_check).trans (by decide +kernel)

/-- **A rejected claim**: the sum does not have linear complexity `7` with polynomial `p₁`; the
check fails with the certificate of `u₁`, and the claim is false. -/
theorem certSum_wrong : ({ certSum with poly := p₁, rows := cert₁.rows } :
    PeriodicMinpolyCert).check = false := by decide +kernel

theorem minpoly_u₁_add_u₂_ne : minpoly (u₁ + u₂) ≠ polyOfCode p₁ := by
  rw [minpoly_u₁_add_u₂.1]
  intro h
  have := congrArg natDegree h
  rw [natDegree_mul (polyOfCode_ne_zero_and_natDegree (by decide)).1
    (polyOfCode_ne_zero_and_natDegree (by decide)).1] at this
  rw [natDegree_polyOfCode (by decide), natDegree_polyOfCode (by decide),
    ← Nat.log2_eq_log_two, ← Nat.log2_eq_log_two] at this
  revert this
  decide +kernel

/-- A wrong Hankel inverse is rejected even with the right polynomial. -/
theorem certSum_wrong_rows : ({ certSum with rows := certSum.rows.reverse } :
    PeriodicMinpolyCert).check = false := by decide +kernel

/-! ### The hypotheses matter -/

/-- The certificate for `u₁ + v₁`, two sequences with the same polynomial `p₁`. -/
def certMerge : PeriodicMinpolyCert := ⟨127, w₁ ^^^ x₁, p₁, [44, 22, 11, 101, 82, 41, 88]⟩

theorem certMerge_check : certMerge.check = true := by decide +kernel

/-- **Equal polynomials merge**: `u₁` and `v₁` are nonzero with minimal polynomial `p₁`, but
their sum has linear complexity `7`, not `14`. -/
theorem linearComplexity_u₁_add_v₁ : linearComplexity (u₁ + v₁) = 7 := by
  rw [periodicSeq_add]
  exact (certMerge.linearComplexity_eq certMerge_check).trans (by decide +kernel)

/-- **A zero state removes a component**: the zero sequence satisfies the recurrence of `p₂`,
but adding it leaves the linear complexity of `u₁` at `7`. -/
theorem linearComplexity_u₁_add_zero :
    aeval shift (polyOfCode p₂) (0 : ℕ → ZMod 2) = 0 ∧ linearComplexity (u₁ + 0) = 7 :=
  ⟨map_zero _, by rw [add_zero, linearComplexity_u₁]⟩

/-! ### A sequence that is not a single register with irreducible polynomial -/

/-- The sequence `1, 0, 0, 0, 1, 0, 0, 0, …` of period `4` has minimal polynomial
`X⁴ + 1 = (X + 1)⁴`. -/
def certPeriod4 : PeriodicMinpolyCert := ⟨4, 1, 0b10001, [1, 8, 4, 2]⟩

theorem certPeriod4_check : certPeriod4.check = true := by decide +kernel

theorem linearComplexity_period4 : linearComplexity (periodicSeq 4 1) = 4 :=
  (certPeriod4.linearComplexity_eq certPeriod4_check).trans (by decide +kernel)

end CslibFrontierTests.LinearComplexity
