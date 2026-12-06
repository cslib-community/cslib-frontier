/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.Formula
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.GeneralABP
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.Determinant
import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.Nisan

/-!
# Exponential lower bounds for the non-commutative determinant and permanent

The Nisan matrices `M_{k,n-k}` of the non-commutative permanent and determinant of an `n × n`
matrix have rank exactly `C(n, k)`
(`Cslib.Circuits.Arithmetic.rank_nisanMatrix_noncommPermanent`), and those of any polynomial
weakly equivalent to them have rank at least `C(n, k)`
(`Cslib.Circuits.Arithmetic.choose_le_rank_nisanMatrix_of_weaklyEquivalent`). Their sum over
`k ≤ n` is `2 ^ n`. Hence, by Nisan's theorem and its formula version, every algebraic branching
program for a polynomial weakly equivalent to the permanent or determinant has at least `2 ^ n`
vertices, the bound is attained by the permanent and the determinant themselves, and a formula
has at least `2 ^ n / 2` leaves.

## Main results

* `Cslib.Circuits.Arithmetic.NoncommABP.two_pow_le_size_of_weaklyEquivalent`,
  `Cslib.BranchingPrograms.LabelledBP.two_pow_le_of_weaklyEquivalent`: a homogeneous layered ABP,
  or a general one, for a polynomial weakly equivalent to the permanent or determinant has at least
  `2 ^ n` vertices.
* `Cslib.Circuits.Arithmetic.NoncommABP.isLeast_size_noncommPermanent`,
  `Cslib.Circuits.Arithmetic.NoncommABP.isLeast_size_cayleyDeterminant`, and the general versions
  `Cslib.BranchingPrograms.LabelledBP.isLeast_nodes_noncommPermanent`,
  `Cslib.BranchingPrograms.LabelledBP.isLeast_nodes_cayleyDeterminant`: the least size is exactly
  `2 ^ n`.
* `Cslib.Circuits.Formula.two_pow_le_two_mul_leafCount_of_weaklyEquivalent_noncommPermanent`,
  `Cslib.Circuits.Formula.two_pow_le_two_mul_leafCount_of_weaklyEquivalent_cayleyDeterminant`
  ([Nisan1991NonCommutative], Theorem 2): a formula whose polynomial is weakly equivalent to the
  permanent or determinant has `2 ^ n ≤ 2 * ℓ` for its `ℓ` leaves, and
  `2 ^ n ≤ 2 * F.size + 2` for its size.

**Scope.** The polynomials live in the free algebra on `Fin (n * n)`, the variable `n * i + j`
being the entry in row `i` and column `j` (`finProdFinEquiv`), as in
`Cslib.Circuits.Arithmetic.noncommPermanent`; a formula's inputs are identified with the entries in
the same way. The bounds are over every field, and the statements are explicit: the source states
the formula bound as `2 ^ Ω(n)`. Lemmas 2 and 3 of the source are
`Cslib.Circuits.Arithmetic.rank_nisanMatrix_noncommPermanent` and
`Cslib.Circuits.Arithmetic.choose_le_rank_nisanMatrix_of_weaklyEquivalent`. The leaf count
`ℓ` includes constants, as in `Cslib.Circuits.Formula.leafCount`.

## References

* [N. Nisan, *Lower bounds for non-commutative computation*][Nisan1991NonCommutative], §4
  (Theorem 2).
-/

public section

namespace Cslib.Circuits.Arithmetic

open FreeAlgebra

variable {K : Type*} [Field K] {n : ℕ}

section Sums

/-- The ranks of the Nisan matrices of a polynomial weakly equivalent to the permanent add up to at
least `2 ^ n`. -/
theorem two_pow_le_sum_rank_nisanMatrix_of_weaklyEquivalent {f : FreeAlgebra K (Fin (n * n))}
    (hf : WeaklyEquivalent f (noncommPermanent K n)) :
    2 ^ n ≤ ∑ k ∈ Finset.range (n + 1), (nisanMatrix k (n - k) f).rank :=
  (Nat.sum_range_choose n).symm.le.trans <| Finset.sum_le_sum fun k hk =>
    choose_le_rank_nisanMatrix_of_weaklyEquivalent hf (by have := Finset.mem_range.1 hk; omega)

private theorem sum_rank_nisanMatrix_noncommPermanent :
    ∑ k ∈ Finset.range (n + 1), (nisanMatrix k (n - k) (noncommPermanent K n)).rank = 2 ^ n :=
  (Finset.sum_congr rfl fun k hk => rank_nisanMatrix_noncommPermanent
    (by have := Finset.mem_range.1 hk; omega)).trans (Nat.sum_range_choose n)

private theorem sum_rank_nisanMatrix_cayleyDeterminant :
    ∑ k ∈ Finset.range (n + 1), (nisanMatrix k (n - k) (cayleyDeterminant K n)).rank = 2 ^ n :=
  (Finset.sum_congr rfl fun k hk => rank_nisanMatrix_cayleyDeterminant
    (by have := Finset.mem_range.1 hk; omega)).trans (Nat.sum_range_choose n)

end Sums

section Layered

/-- **A homogeneous layered ABP for a polynomial weakly equivalent to the permanent or determinant
has at least `2 ^ n` vertices** ([Nisan1991NonCommutative], Theorem 2, for ABPs). -/
theorem NoncommABP.two_pow_le_size_of_weaklyEquivalent {f : FreeAlgebra K (Fin (n * n))}
    (hf : WeaklyEquivalent f (noncommPermanent K n)) (A : NoncommABP K (Fin (n * n)) n)
    (hA : A.polynomial = f) : 2 ^ n ≤ A.size :=
  (two_pow_le_sum_rank_nisanMatrix_of_weaklyEquivalent hf).trans
    (hA ▸ A.sum_rank_nisanMatrix_le_size)

/-- **The least size of a homogeneous layered ABP for the non-commutative permanent of an `n × n`
matrix is `2 ^ n`.** -/
theorem NoncommABP.isLeast_size_noncommPermanent (hn : n ≠ 0) :
    IsLeast {s | ∃ A : NoncommABP K (Fin (n * n)) n,
      A.polynomial = noncommPermanent K n ∧ A.size = s} (2 ^ n) := by
  simpa only [sum_rank_nisanMatrix_noncommPermanent] using
    NoncommABP.isLeast_size isHomogeneous_noncommPermanent noncommPermanent_ne_zero hn

/-- **The least size of a homogeneous layered ABP for the non-commutative determinant of an
`n × n` matrix is `2 ^ n`.** -/
theorem NoncommABP.isLeast_size_cayleyDeterminant (hn : n ≠ 0) :
    IsLeast {s | ∃ A : NoncommABP K (Fin (n * n)) n,
      A.polynomial = cayleyDeterminant K n ∧ A.size = s} (2 ^ n) := by
  simpa only [sum_rank_nisanMatrix_cayleyDeterminant] using
    NoncommABP.isLeast_size isHomogeneous_cayleyDeterminant cayleyDeterminant_ne_zero hn

end Layered

end Cslib.Circuits.Arithmetic

namespace Cslib.BranchingPrograms.LabelledBP

open FreeAlgebra Cslib.Circuits.Arithmetic

variable {K : Type*} [Field K] {n s : ℕ}

/-- **A general ABP for a polynomial weakly equivalent to the permanent or determinant has at
least `2 ^ n` vertices.** -/
theorem two_pow_le_of_weaklyEquivalent
    (P : LabelledBP (NoncommAffineForm K (Fin (n * n))) s)
    (hP : WeaklyEquivalent (P.value NoncommAffineForm.value) (noncommPermanent K n)) :
    2 ^ n ≤ s := by
  obtain ⟨r, h⟩ := P.exists_rep
  exact (two_pow_le_sum_rank_nisanMatrix_of_weaklyEquivalent hP).trans
    ((sum_rank_nisanMatrix_le_card h (isHomogeneous_of_weaklyEquivalent hP)).trans_eq
      (Fintype.card_fin s))

/-- **The least number of vertices of a general ABP for the non-commutative permanent of an
`n × n` matrix is `2 ^ n`.** -/
theorem isLeast_nodes_noncommPermanent (hn : n ≠ 0) :
    IsLeast {s | ∃ P : LabelledBP (NoncommAffineForm K (Fin (n * n))) s,
      P.value NoncommAffineForm.value = noncommPermanent K n} (2 ^ n) := by
  simpa only [sum_rank_nisanMatrix_noncommPermanent] using
    isLeast_nodes_value_eq isHomogeneous_noncommPermanent noncommPermanent_ne_zero hn

/-- **The least number of vertices of a general ABP for the non-commutative determinant of an
`n × n` matrix is `2 ^ n`.** -/
theorem isLeast_nodes_cayleyDeterminant (hn : n ≠ 0) :
    IsLeast {s | ∃ P : LabelledBP (NoncommAffineForm K (Fin (n * n))) s,
      P.value NoncommAffineForm.value = cayleyDeterminant K n} (2 ^ n) := by
  simpa only [sum_rank_nisanMatrix_cayleyDeterminant] using
    isLeast_nodes_value_eq isHomogeneous_cayleyDeterminant cayleyDeterminant_ne_zero hn

end Cslib.BranchingPrograms.LabelledBP

namespace Cslib.Circuits.Formula

open FreeAlgebra Cslib.Circuits.Arithmetic

variable {K : Type*} [Field K] {n : ℕ}

/-- **A formula weakly equivalent to the permanent has exponentially many leaves**
([Nisan1991NonCommutative], Theorem 2): a formula `F` with the `n * n` inputs `n * i + j`, the
entries of an `n × n` matrix, whose polynomial is weakly equivalent to the non-commutative
permanent has `2 ^ n ≤ 2 * ℓ` for its `ℓ` leaves. -/
theorem two_pow_le_two_mul_leafCount_of_weaklyEquivalent_noncommPermanent
    (F : Formula (arithSignature K) (n * n))
    (hF : WeaklyEquivalent F.noncommPolynomial (noncommPermanent K n)) : 2 ^ n ≤ 2 * F.leafCount :=
  (two_pow_le_sum_rank_nisanMatrix_of_weaklyEquivalent hF).trans
    (sum_rank_nisanMatrix_le_two_mul_leafCount F (isHomogeneous_of_weaklyEquivalent hF))

/-- **A formula weakly equivalent to the determinant has exponentially many leaves**
([Nisan1991NonCommutative], Theorem 2): a formula `F` with the `n * n` inputs `n * i + j`, the
entries of an `n × n` matrix, whose polynomial is weakly equivalent to the non-commutative
determinant has `2 ^ n ≤ 2 * ℓ` for its `ℓ` leaves. -/
theorem two_pow_le_two_mul_leafCount_of_weaklyEquivalent_cayleyDeterminant
    (F : Formula (arithSignature K) (n * n))
    (hF : WeaklyEquivalent F.noncommPolynomial (cayleyDeterminant K n)) :
    2 ^ n ≤ 2 * F.leafCount :=
  two_pow_le_two_mul_leafCount_of_weaklyEquivalent_noncommPermanent F
    (hF.trans weaklyEquivalent_cayleyDeterminant_noncommPermanent)

/-- A formula weakly equivalent to the permanent has `2 ^ n ≤ 2 * F.size + 2` for its number of
operation nodes. -/
theorem two_pow_le_two_mul_size_add_two_of_weaklyEquivalent_noncommPermanent
    (F : Formula (arithSignature K) (n * n))
    (hF : WeaklyEquivalent F.noncommPolynomial (noncommPermanent K n)) :
    2 ^ n ≤ 2 * F.size + 2 :=
  (two_pow_le_sum_rank_nisanMatrix_of_weaklyEquivalent hF).trans
    (sum_rank_nisanMatrix_le_two_mul_size_add_two F (isHomogeneous_of_weaklyEquivalent hF))

/-- A formula weakly equivalent to the determinant has `2 ^ n ≤ 2 * F.size + 2` for its number of
operation nodes. -/
theorem two_pow_le_two_mul_size_add_two_of_weaklyEquivalent_cayleyDeterminant
    (F : Formula (arithSignature K) (n * n))
    (hF : WeaklyEquivalent F.noncommPolynomial (cayleyDeterminant K n)) :
    2 ^ n ≤ 2 * F.size + 2 :=
  two_pow_le_two_mul_size_add_two_of_weaklyEquivalent_noncommPermanent F
    (hF.trans weaklyEquivalent_cayleyDeterminant_noncommPermanent)

end Cslib.Circuits.Formula
