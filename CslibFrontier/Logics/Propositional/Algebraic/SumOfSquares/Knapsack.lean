/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.SubsetSum
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Basic
import CslibFrontier.Foundations.BooleanAnalysis.Mobius
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.CNF
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Grigoriev's sum-of-squares degree lower bound for the knapsack problem

The unit-weight `0/1` knapsack equation `X₁ + … + Xₙ = r` with the Boolean axioms
`Xᵢ² - Xᵢ = 0` is represented in this library by
`[Algebraic.subsetSumPoly (fun _ => 1) r] ++ Algebraic.boolAxioms ι F`
([Grigoriev, equation (0.7), p. 4][Grigoriev2001Knapsack]). Over a strictly ordered field `F`
(such as `ℚ` or `ℝ`), [Grigoriev, p. 5][Grigoriev2001Knapsack] establishes the following bounds on
the degree of a static Positivstellensatz (sum-of-squares) refutation:

* **Outside `[0, n]` (`r < 0` or `n < r`):** degree `2` suffices
  (`SOS.refutableInDegree_two_subsetSumPoly_one_of_lt_zero`,
  `SOS.refutableInDegree_two_subsetSumPoly_one_of_card_lt`, [Grigoriev, p. 5]
  [Grigoriev2001Knapsack]). Together with the `⌈n/2⌉` polynomial-calculus degree lower bound
  `PC.not_refutableInDegree_subsetSumPoly`, this witnesses the separation between static
  Positivstellensatz and polynomial calculus noted on p. 5 of [Grigoriev][Grigoriev2001Knapsack].
* **Inside `(0, n)` (`k < r < n - k` for `k : ℕ`):** [Grigoriev, Theorem (i) and Remark 0.8,
  p. 5][Grigoriev2001Knapsack] proves the staircase lower bound: there is no sum-of-squares
  refutation of degree at most `min n (2 * k + 3)` (`SOS.not_refutableInDegree_subsetSumPoly_one`),
  i.e., every refutation has degree at least `2 * k + 4` when `0 ≤ k ≤ (n - 3) / 2` and at least
  `n + 1` when `k ≥ (n - 2) / 2`.

In the paragraph immediately following Remark 0.8 (p. 5), Grigoriev asks how close these lower
bounds are to upper bounds. As **additional results proved directly in this formalization** (not
proved in Remark 0.8), we establish matching upper bounds and exact degree thresholds for every
non-integer `r`:

* **Exact degree outside `[0, n]`:** for `n ≥ 1`, evaluation at the fractional point `xᵢ = r / n`
  rules out degree `1`, yielding `RefutableInDegree … d ↔ 2 ≤ d`
  (`SOS.refutableInDegree_subsetSumPoly_one_iff_of_lt_zero_or_card_lt`).
* **Matching interior upper bound and exact threshold (`j < r < j + 1`, `j < n`):** letting
  `k = min j (n - 1 - j)`, explicit falling-factorial sums of squares (with the symmetry
  `Xᵢ ↦ 1 - Xᵢ`) give a degree-`2 * k + 4` refutation and Nullstellensatz completeness gives a
  degree-`n + 1` refutation, matching Grigoriev's lower bound to the exact integer
  (`SOS.refutableInDegree_subsetSumPoly_one_iff_of_lt_succ`).

## Proof outline

The lower bound is proved directly through Grigoriev's permutation-symmetric pseudo-expectation
`SOS.knapsackPseudoExpectation`:

1. **Symmetric moments:** Reducing each monomial `X^m` modulo `Xᵢ² - Xᵢ = 0` to its support
   `m.support : Finset ι`, the linear functional `knapsackLinearMap r` assigns
   `fallingFact r s / fallingFact n s` where `s = #m.support`. It maps `1` to `1`, annihilates
   every multiple of `Xᵢ² - Xᵢ`, and annihilates `q * (r - ∑ᵢ Xᵢ)` whenever `deg(q * (r - ∑ᵢ Xᵢ))
   ≤ n`.
2. **Johnson-scheme harmonic decomposition:** On coefficient functions `Finset ι → F`, the raising
   and lowering operators `upOp` and `downOp` satisfy
   `(downOp ∘ upOp - upOp ∘ downOp) g S = (n - 2 * #S) * g S`. Every multilinear function of
   degree at most `d` (`2 * d ≤ n`) therefore decomposes modulo the knapsack relation
   `r • g - mulSumX g` into harmonic components `H t` (`0 ≤ t ≤ d`, `downOp (H t) = 0`).
3. **Harmonic orthogonality and exact eigenvalues:** Binomial inversion on the subset lattice
   reduces the bilinear form on harmonic components to a forward difference of `knapsackMoment`,
   which evaluates by induction to `0` for distinct degrees and to
   `λ_t(r) = (r)_t (n - r)_t / (n)_{2t}` on degree-`t` harmonics. Under `k < r < n - k` and
   `t ≤ k + 1`, `2 * t ≤ n`, every factor in `λ_t(r)` is strictly positive, proving positive
   semidefiniteness up to degree `min n (2 * k + 3)`.

## Scope notes

* Part (i) (equations-only static Positivstellensatz `PS_>`, formalized here as
  `Cslib.Logic.PL.SOS` = `Cslib.Logic.PL.SOS.Psatz ∅`) is formalized over any strictly ordered
  field `F`, generalizing the source's `ℝ`. In `SOS.Refutation`, square terms carry nonnegative
  scalar weights `C c * s ^ 2` (`c ≥ 0`), which coincides with Grigoriev's unweighted sums of
  squares over `ℝ` (and yields at least as strong a lower bound over non-real-closed strictly
  ordered fields such as `ℚ`).
* Positivstellensatz refutations with the explicit `0/1` box inequalities `Xᵢ ≥ 0`, `1 - Xᵢ ≥ 0`
  (`Cslib.Logic.PL.SOS.Psatz`) and part (ii) (dynamic Positivstellensatz calculus `PC_>`) are not
  formalized here.

## Main definitions

* `Cslib.Logic.PL.SOS.knapsackPseudoExpectation`: Grigoriev's permutation-symmetric
  pseudo-expectation of degree `d ≤ min n (2 * k + 3)` for `k < r < n - k` (with explicit monomial
  evaluation `Cslib.Logic.PL.SOS.knapsackPseudoExpectation_monomial`).

## Main results

* `Cslib.Logic.PL.SOS.not_refutableInDegree_subsetSumPoly_one`: **Grigoriev's theorem (part (i))**
  [Grigoriev, Theorem (i) and Remark 0.8, p. 5][Grigoriev2001Knapsack]: for `k < r < n - k`, there
  is no sum-of-squares refutation of degree at most `min n (2 * k + 3)`.
* `Cslib.Logic.PL.SOS.refutableInDegree_two_subsetSumPoly_one_of_lt_zero`,
  `Cslib.Logic.PL.SOS.refutableInDegree_two_subsetSumPoly_one_of_card_lt`: degree-`2`
  sum-of-squares refutations for `r < 0` and `n < r`
  [Grigoriev, p. 5][Grigoriev2001Knapsack].
* `Cslib.Logic.PL.SOS.refutableInDegree_subsetSumPoly_one_iff_of_lt_zero_or_card_lt`,
  `Cslib.Logic.PL.SOS.refutableInDegree_subsetSumPoly_one_iff_of_lt_succ`: additional exact degree
  characterizations proved directly in this formalization for every non-integer `r` (`2 ≤ d`
  outside `[0, n]`, and `min (2 * min j (n - 1 - j) + 4) (n + 1) ≤ d` for `j < r < j + 1`).

## References

* [D. Grigoriev, *Complexity of Positivstellensatz proofs for the knapsack*][Grigoriev2001Knapsack]
* [R. Impagliazzo, P. Pudlák, J. Sgall, *Lower bounds for the polynomial calculus and the Gröbner
  basis algorithm*][ImpagliazzoPudlakSgall1999]
-/

public section

namespace Cslib.Logic.PL.SOS

open MvPolynomial Finset Algebraic

section FallingFact

variable {F : Type*} [Field F]

/-- Falling factorial `x (x - 1) ⋯ (x - s + 1)`. -/
private def fallingFact (x : F) : ℕ → F
  | 0 => 1
  | s + 1 => fallingFact x s * (x - s)

private lemma fallingFact_succ (x : F) (s : ℕ) :
    fallingFact x (s + 1) = fallingFact x s * (x - s) := rfl

private lemma fallingFact_eq_prod (x : F) (s : ℕ) :
    fallingFact x s = ∏ j ∈ Finset.range s, (x - j) := by
  induction s with
  | zero => simp [fallingFact]
  | succ s ih => rw [fallingFact_succ, ih, Finset.prod_range_succ]

private lemma fallingFact_pos_of_forall_lt [LinearOrder F] [IsStrictOrderedRing F]
    {x : F} {s : ℕ} (h : ∀ j < s, (j : F) < x) :
    0 < fallingFact x s := by
  induction s with
  | zero => exact zero_lt_one
  | succ s ih =>
    rw [fallingFact_succ]
    exact mul_pos (ih fun j hj => h j (Nat.lt_succ_of_lt hj))
      (sub_pos.2 (h s (Nat.lt_succ_self s)))

private lemma fallingFact_nat_pos [LinearOrder F] [IsStrictOrderedRing F]
    {n s : ℕ} (hs : s ≤ n) : 0 < fallingFact (n : F) s :=
  fallingFact_pos_of_forall_lt fun _ hj => Nat.cast_lt.2 (Nat.lt_of_lt_of_le hj hs)

private lemma fallingFact_nat_ne_zero [LinearOrder F] [IsStrictOrderedRing F]
    {n s : ℕ} (hs : s ≤ n) : fallingFact (n : F) s ≠ 0 :=
  (fallingFact_nat_pos hs).ne'

/-- Symmetric knapsack moment `(r)_s / (n)_s`. -/
private noncomputable def knapsackMoment (n : ℕ) (r : F) (s : ℕ) : F :=
  fallingFact r s / fallingFact (n : F) s

private lemma knapsackMoment_zero (n : ℕ) (r : F) : knapsackMoment n r 0 = 1 := by
  simp [knapsackMoment, fallingFact]

private lemma knapsackMoment_succ {n s : ℕ} (r : F) :
    knapsackMoment n r (s + 1) = knapsackMoment n r s * ((r - s) / ((n : F) - s)) := by
  simp only [knapsackMoment, fallingFact_succ]
  rw [div_mul_div_comm]

private lemma knapsackMoment_recurrence [LinearOrder F] [IsStrictOrderedRing F]
    {n s : ℕ} (r : F) (hs : s < n) :
    ((n - s : ℕ) : F) * knapsackMoment n r (s + 1) = (r - s) * knapsackMoment n r s := by
  rw [knapsackMoment_succ r, Nat.cast_sub hs.le]
  have hne : (n : F) - (s : F) ≠ 0 := sub_ne_zero.2 (Nat.cast_lt.2 hs).ne'
  field_simp [hne]

/-- Alternating forward difference `∑_{j=0}^k (-1)^j C(k, j) M(a + j)` evaluates to
`(r)_a (n - r)_k / (n)_{a + k}` whenever `a + k ≤ n`. -/
private lemma knapsackMoment_forward_diff [LinearOrder F] [IsStrictOrderedRing F]
    {n : ℕ} (r : F) :
    ∀ k a : ℕ, a + k ≤ n →
      ∑ j ∈ range (k + 1), (-1 : F) ^ j * (Nat.choose k j : F) * knapsackMoment n r (a + j) =
        fallingFact r a * fallingFact ((n : F) - r) k / fallingFact (n : F) (a + k)
  | 0, a, h => by simp [knapsackMoment, fallingFact]
  | k + 1, a, h => by
    have hstep :
        ∑ j ∈ range (k + 2),
            (-1 : F) ^ j * (Nat.choose (k + 1) j : F) * knapsackMoment n r (a + j) =
          (∑ j ∈ range (k + 1),
              (-1 : F) ^ j * (Nat.choose k j : F) * knapsackMoment n r (a + j)) -
            ∑ j ∈ range (k + 1),
              (-1 : F) ^ j * (Nat.choose k j : F) * knapsackMoment n r (a + 1 + j) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ, Finset.sum_range_succ' _ k,
        Finset.sum_range_succ _ k]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, one_mul,
        add_zero, Nat.choose_succ_succ, Nat.cast_add]
      have hmid :
          ∑ x ∈ range k,
              (-1 : F) ^ (x + 1) * ((Nat.choose k x : F) + (Nat.choose k (x + 1) : F)) *
                knapsackMoment n r (a + (x + 1)) =
            (∑ x ∈ range k,
                (-1 : F) ^ (x + 1) * (Nat.choose k (x + 1) : F) *
                  knapsackMoment n r (a + (x + 1))) -
              ∑ x ∈ range k,
                (-1 : F) ^ x * (Nat.choose k x : F) *
                  knapsackMoment n r (a + 1 + x) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [show a + (x + 1) = a + 1 + x by omega, pow_succ]
        ring
      rw [hmid, show a + (k + 1) = a + 1 + k by omega, pow_succ]
      ring
    rw [hstep, knapsackMoment_forward_diff r k a (by omega),
      knapsackMoment_forward_diff r k (a + 1) (by omega)]
    have h1 : fallingFact (n : F) (a + k) ≠ 0 := fallingFact_nat_ne_zero (by omega)
    have h2 : (n : F) - ((a + k : ℕ) : F) ≠ 0 := sub_ne_zero.2 (Nat.cast_lt.2 (by omega)).ne'
    rw [show a + 1 + k = a + k + 1 by omega, show a + (k + 1) = a + k + 1 by omega,
      fallingFact_succ (n : F) (a + k), fallingFact_succ r a, fallingFact_succ ((n : F) - r) k]
    field_simp [h1, h2]
    push_cast
    ring

end FallingFact

section LinearFunctional

variable {ι F : Type*} [Field F]

private lemma support_card_le_degree (m : ι →₀ ℕ) : m.support.card ≤ m.degree := by
  change m.support.card ≤ ∑ i ∈ m.support, m i
  calc
    m.support.card = ∑ _i ∈ m.support, 1 := by simp
    _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i hi =>
        Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi))

variable [Fintype ι]

/-- Grigoriev's permutation-symmetric linear functional on `MvPolynomial ι F`: each monomial
`X^m` is reduced modulo `Xᵢ² - Xᵢ = 0` to its support `m.support` and mapped to
`knapsackMoment (Fintype.card ι) r #m.support`. -/
private noncomputable def knapsackLinearMap (r : F) : MvPolynomial ι F →ₗ[F] F :=
  (basisMonomials ι F).constr F fun m => knapsackMoment (Fintype.card ι) r m.support.card

private lemma knapsackLinearMap_monomial (r : F) (m : ι →₀ ℕ) (c : F) :
    knapsackLinearMap r (monomial m c) = c * knapsackMoment (Fintype.card ι) r m.support.card := by
  rw [show monomial m c = c • basisMonomials ι F m by simp [smul_monomial],
    map_smul, knapsackLinearMap, Module.Basis.constr_basis, smul_eq_mul]

private lemma knapsackLinearMap_one (r : F) : knapsackLinearMap (ι := ι) r 1 = 1 := by
  rw [← C_1, ← monomial_zero', knapsackLinearMap_monomial]
  simp [knapsackMoment_zero]

private lemma knapsackLinearMap_mul_boolAxiom (r : F) (q : MvPolynomial ι F) (i : ι) :
    knapsackLinearMap r (q * boolAxiom i) = 0 := by
  classical
  induction q using MvPolynomial.induction_on' with
  | monomial m c =>
    have h1 : monomial m c * (X i : MvPolynomial ι F) ^ 2 =
        monomial (m + Finsupp.single i 2) c := by
      rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one]
    have h2 : monomial m c * (X i : MvPolynomial ι F) =
        monomial (m + Finsupp.single i 1) c := by
      rw [X, monomial_mul_monomial, mul_one]
    rw [boolAxiom, mul_sub, h1, h2, map_sub, knapsackLinearMap_monomial,
      knapsackLinearMap_monomial]
    have hsupp : (m + Finsupp.single i 2).support = (m + Finsupp.single i 1).support := by
      ext j
      simp [Finsupp.mem_support_iff, Finsupp.single_apply]
    rw [hsupp, sub_self]
  | add p q hp hq =>
    rw [add_mul, map_add, hp, hq, add_zero]

private lemma knapsackLinearMap_monomial_mul_subsetSumPoly_one [LinearOrder F]
    [IsStrictOrderedRing F] (r : F) (m : ι →₀ ℕ) (c : F)
    (hm : m.support.card < Fintype.card ι) :
    knapsackLinearMap r (monomial m c * subsetSumPoly (fun _ : ι => (1 : F)) r) = 0 := by
  classical
  rw [subsetSumPoly, mul_sub, mul_sum]
  simp only [map_one, one_mul, map_sub, map_sum]
  have hC : monomial m c * (C r : MvPolynomial ι F) = monomial m (c * r) := by
    rw [C_eq_smul_one, mul_smul_comm, mul_one, smul_monomial, smul_eq_mul, mul_comm]
  rw [hC, knapsackLinearMap_monomial]
  have hX (i : ι) :
      knapsackLinearMap r (monomial m c * X i) =
        c * knapsackMoment (Fintype.card ι) r (insert i m.support).card := by
    rw [X, monomial_mul_monomial, mul_one, knapsackLinearMap_monomial]
    have hs : (m + Finsupp.single i 1).support = insert i m.support := by
      ext j
      simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply, mem_insert]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, Ne.symm hji]
    rw [hs]
  simp_rw [hX]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ m.support)]
  have h1 :
      ∑ i ∈ Finset.univ with i ∈ m.support,
          c * knapsackMoment (Fintype.card ι) r (insert i m.support).card =
        (m.support.card : F) * (c * knapsackMoment (Fintype.card ι) r m.support.card) := by
    have hcong :
        ∑ i ∈ Finset.univ with i ∈ m.support,
            c * knapsackMoment (Fintype.card ι) r (insert i m.support).card =
          ∑ _i ∈ m.support, c * knapsackMoment (Fintype.card ι) r m.support.card := by
      rw [show (Finset.univ.filter (· ∈ m.support)) = m.support by ext; simp]
      exact Finset.sum_congr rfl fun i hi => by rw [insert_eq_of_mem hi]
    rw [hcong, Finset.sum_const, nsmul_eq_mul]
  have h2 :
      ∑ i ∈ Finset.univ with i ∉ m.support,
          c * knapsackMoment (Fintype.card ι) r (insert i m.support).card =
        ((Fintype.card ι - m.support.card : ℕ) : F) *
          (c * knapsackMoment (Fintype.card ι) r (m.support.card + 1)) := by
    have hcong :
        ∑ i ∈ Finset.univ with i ∉ m.support,
            c * knapsackMoment (Fintype.card ι) r (insert i m.support).card =
          ∑ _i ∈ Finset.univ \ m.support,
            c * knapsackMoment (Fintype.card ι) r (m.support.card + 1) := by
      rw [show (Finset.univ.filter (· ∉ m.support)) = Finset.univ \ m.support by ext; simp]
      exact Finset.sum_congr rfl fun i hi => by
        rw [card_insert_of_notMem (mem_sdiff.1 hi).2]
    rw [hcong, Finset.sum_const, nsmul_eq_mul, card_sdiff_of_subset (subset_univ _), card_univ]
  rw [h1, h2]
  linear_combination -c * knapsackMoment_recurrence r hm

private lemma totalDegree_subsetSumPoly_one [Nonempty ι] (r : F) :
    (subsetSumPoly (fun _ : ι => (1 : F)) r).totalDegree = 1 := by
  classical
  refine le_antisymm (totalDegree_subsetSumPoly_le _ _) ?_
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hmem : Finsupp.single i₀ 1 ∈ (subsetSumPoly (fun _ : ι => (1 : F)) r).support := by
    rw [mem_support_iff, subsetSumPoly]
    simp only [map_one, one_mul]
    have hsub : (C r - ∑ i : ι, (X i : MvPolynomial ι F)).coeff (Finsupp.single i₀ 1) =
        (C r : MvPolynomial ι F).coeff (Finsupp.single i₀ 1) -
          (∑ i : ι, (X i : MvPolynomial ι F)).coeff (Finsupp.single i₀ 1) := by
      simp [AddMonoidAlgebra.coeff_sub]
    rw [hsub, coeff_C, coeff_sum]
    simp only [coeff_X]
    rw [ite_eq_right (Finsupp.single_ne_zero.2 one_ne_zero).symm]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro j _ hji
      rw [ite_eq_right]
      intro h
      have h' := congrArg (fun f => f j) h
      simp [Ne.symm hji] at h'
    · simp
  have hle := le_totalDegree hmem
  simpa using hle

private lemma knapsackLinearMap_mul_subsetSumPoly_one [Nonempty ι] [LinearOrder F]
    [IsStrictOrderedRing F] (r : F) (q : MvPolynomial ι F)
    (hq : (q * subsetSumPoly (fun _ : ι => (1 : F)) r).totalDegree ≤ Fintype.card ι) :
    knapsackLinearMap r (q * subsetSumPoly (fun _ : ι => (1 : F)) r) = 0 := by
  by_cases hq0 : q = 0
  · simp [hq0]
  have hs0 : subsetSumPoly (fun _ : ι => (1 : F)) r ≠ 0 := by
    intro h
    have := totalDegree_subsetSumPoly_one (ι := ι) r
    rw [h, totalDegree_zero] at this
    omega
  have hdeg : q.totalDegree < Fintype.card ι := by
    rw [totalDegree_mul_of_isDomain hq0 hs0, totalDegree_subsetSumPoly_one] at hq
    omega
  rw [q.as_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  exact knapsackLinearMap_monomial_mul_subsetSumPoly_one r m (q.coeff m)
    ((support_card_le_degree m).trans_lt ((le_totalDegree hm).trans_lt hdeg))

end LinearFunctional

section HarmonicPSD

variable {ι F : Type*} [Field F]

/-- Multilinearized coefficients of a polynomial modulo `Xᵢ² - Xᵢ = 0`. -/
private noncomputable def mlCoeff [DecidableEq ι] (p : MvPolynomial ι F) (S : Finset ι) : F :=
  ∑ m ∈ p.support with m.support = S, p.coeff m

private lemma mlCoeff_eq_zero_of_totalDegree_lt [DecidableEq ι] (p : MvPolynomial ι F)
    {S : Finset ι} (hS : p.totalDegree < S.card) : mlCoeff p S = 0 := by
  refine Finset.sum_eq_zero fun m hm => ?_
  have ⟨hm1, hm2⟩ := mem_filter.1 hm
  subst hm2
  have := (support_card_le_degree m).trans (le_totalDegree hm1)
  omega

/-- Symmetric knapsack bilinear form on multilinear coefficient functions `Finset ι → F`. -/
private noncomputable def knapsackBilin [Fintype ι] [DecidableEq ι] (r : F) :
    (Finset ι → F) →ₗ[F] (Finset ι → F) →ₗ[F] F :=
  LinearMap.mk₂ F
    (fun f g => ∑ S : Finset ι, ∑ T : Finset ι,
      f S * g T * knapsackMoment (Fintype.card ι) r (S ∪ T).card)
    (fun _ _ _ => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun _ _ _ => by simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

private lemma knapsackBilin_apply [Fintype ι] [DecidableEq ι] (r : F) (f g : Finset ι → F) :
    knapsackBilin r f g =
      ∑ S : Finset ι, ∑ T : Finset ι, f S * g T * knapsackMoment (Fintype.card ι) r (S ∪ T).card :=
  rfl

private lemma knapsackLinearMap_mul_eq_bilin [Fintype ι] [DecidableEq ι] (r : F)
    (p q : MvPolynomial ι F) :
    knapsackLinearMap r (p * q) = knapsackBilin r (mlCoeff p) (mlCoeff q) := by
  have hsupp (m₁ m₂ : ι →₀ ℕ) : (m₁ + m₂).support = m₁.support ∪ m₂.support := by
    ext i
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, mem_union]
    omega
  calc
    knapsackLinearMap r (p * q)
      = knapsackLinearMap r ((∑ m₁ ∈ p.support, monomial m₁ (p.coeff m₁)) *
          ∑ m₂ ∈ q.support, monomial m₂ (q.coeff m₂)) := by rw [← p.as_sum, ← q.as_sum]
    _ = ∑ m₁ ∈ p.support, ∑ m₂ ∈ q.support,
          p.coeff m₁ * q.coeff m₂ *
            knapsackMoment (Fintype.card ι) r (m₁.support ∪ m₂.support).card := by
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, map_sum, monomial_mul_monomial, knapsackLinearMap_monomial, hsupp]
    _ = ∑ S : Finset ι, ∑ m₁ ∈ p.support with m₁.support = S,
          ∑ T : Finset ι, ∑ m₂ ∈ q.support with m₂.support = T,
            p.coeff m₁ * q.coeff m₂ * knapsackMoment (Fintype.card ι) r (S ∪ T).card := by
        rw [← Finset.sum_fiberwise p.support (fun m => m.support)]
        refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun m₁ hm₁ => ?_
        rw [← Finset.sum_fiberwise q.support (fun m => m.support)]
        refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun m₂ hm₂ => ?_
        rw [(mem_filter.1 hm₁).2, (mem_filter.1 hm₂).2]
    _ = knapsackBilin r (mlCoeff p) (mlCoeff q) := by
        simp only [knapsackBilin_apply, mlCoeff]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]

/-- Johnson raising operator on coefficient functions `Finset ι → F`:
`(upOp g) S = ∑ i ∈ S, g (S.erase i)`. -/
private def upOp [DecidableEq ι] : Module.End F (Finset ι → F) where
  toFun g S := ∑ i ∈ S, g (S.erase i)
  map_add' _ _ := by ext S; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext S; simp [Finset.mul_sum]

/-- Johnson lowering operator on coefficient functions `Finset ι → F`:
`(downOp g) S = ∑ i ∉ S, g (insert i S)`. -/
private def downOp [Fintype ι] [DecidableEq ι] : Module.End F (Finset ι → F) where
  toFun g S := ∑ i ∈ Finset.univ \ S, g (insert i S)
  map_add' _ _ := by ext S; simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext S
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]

/-- Action of multiplication by `∑ i, X i` on multilinear coefficients:
`(mulSumX g) S = |S| * g S + upOp g S`. -/
private def mulSumX [DecidableEq ι] : Module.End F (Finset ι → F) where
  toFun g S := (S.card : F) * g S + upOp g S
  map_add' _ _ := by ext S; simp [map_add]; ring
  map_smul' _ _ := by ext S; simp [map_smul]; ring

/-- `upOp` and `downOp` are adjoint with respect to the standard inner product on `Finset ι → F`. -/
private lemma sum_upOp_mul [Fintype ι] [DecidableEq ι] (g φ : Finset ι → F) :
    ∑ S : Finset ι, upOp g S * φ S = ∑ U : Finset ι, g U * downOp φ U := by
  simp only [upOp, downOp, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Finset.mul_sum]
  have h1 (S : Finset ι) : ∑ i ∈ S, g (S.erase i) * φ S =
      ∑ i : ι, if i ∈ S then g (S.erase i) * φ S else 0 := by
    rw [← Finset.sum_filter]; simp
  have h2 (U : Finset ι) : ∑ i ∈ Finset.univ \ U, g U * φ (insert i U) =
      ∑ i : ι, if i ∉ U then g U * φ (insert i U) else 0 := by
    rw [← Finset.sum_filter, show Finset.univ.filter (· ∉ U) = Finset.univ \ U by ext; simp]
  simp_rw [h1, h2]
  rw [Finset.sum_comm]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← Finset.sum_filter]
  exact Finset.sum_nbij' (insert i ·) (·.erase i)
    (fun _ hU => by simp [mem_filter] at hU ⊢)
    (fun _ hS => by simp [mem_filter] at hS ⊢)
    (fun _ hU => erase_insert (mem_filter.1 hU).2)
    (fun _ hS => insert_erase (mem_filter.1 hS).2)
    (fun _ hU => by rw [erase_insert (mem_filter.1 hU).2])

/-- The knapsack relation `r • g - mulSumX g` is left-orthogonal to `h` whenever every pair of
supports `(S, T)` satisfies `|S ∪ T| < n`. -/
private lemma knapsackBilin_sub_mulSumX_left [Fintype ι] [DecidableEq ι]
    [LinearOrder F] [IsStrictOrderedRing F] (r : F) (g h : Finset ι → F)
    (hdeg : ∀ S T : Finset ι, g S ≠ 0 → h T ≠ 0 → (S ∪ T).card < Fintype.card ι) :
    knapsackBilin r (r • g - mulSumX g) h = 0 := by
  rw [knapsackBilin_apply, Finset.sum_comm]
  refine Finset.sum_eq_zero fun T _ => ?_
  by_cases hT : h T = 0
  · simp [hT]
  let φ : Finset ι → F := fun S => knapsackMoment (Fintype.card ι) r (S ∪ T).card
  have hfactor :
      ∑ S : Finset ι, (r • g - mulSumX g) S * h T * φ S =
        h T * (∑ S : Finset ι, (r - (S.card : F)) * g S * φ S -
          ∑ S : Finset ι, upOp g S * φ S) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulSumX, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  rw [hfactor, sum_upOp_mul g φ, ← Finset.sum_sub_distrib]
  suffices hzero : ∑ U : Finset ι, ((r - (U.card : F)) * g U * φ U - g U * downOp φ U) = 0 by
    rw [hzero, mul_zero]
  refine Finset.sum_eq_zero fun U _ => ?_
  by_cases hU : g U = 0
  · simp [hU]
  have hlt : (U ∪ T).card < Fintype.card ι := hdeg U T hU hT
  have hsplit : downOp φ U =
      ((T \ U).card : F) * knapsackMoment (Fintype.card ι) r (U ∪ T).card +
        ((Fintype.card ι - (U ∪ T).card : ℕ) : F) *
          knapsackMoment (Fintype.card ι) r ((U ∪ T).card + 1) := by
    change ∑ i ∈ Finset.univ \ U, φ (insert i U) = _
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ \ U) (· ∈ T),
      show (Finset.univ \ U).filter (· ∈ T) = T \ U by ext; simp [and_comm],
      show (Finset.univ \ U).filter (· ∉ T) = Finset.univ \ (U ∪ T) by ext; simp [not_or]]
    have hs1 : ∑ i ∈ T \ U, φ (insert i U) = ((T \ U).card : F) * φ U := by
      have hcongr : ∑ i ∈ T \ U, φ (insert i U) = ∑ _i ∈ T \ U, φ U :=
        Finset.sum_congr rfl fun i hi => by
          simp only [φ, insert_union, insert_eq_of_mem (mem_union_right U (mem_sdiff.1 hi).1)]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hs2 : ∑ i ∈ Finset.univ \ (U ∪ T), φ (insert i U) =
        ((Fintype.card ι - (U ∪ T).card : ℕ) : F) *
          knapsackMoment (Fintype.card ι) r ((U ∪ T).card + 1) := by
      have hcongr : ∑ i ∈ Finset.univ \ (U ∪ T), φ (insert i U) =
          ∑ _i ∈ Finset.univ \ (U ∪ T), knapsackMoment (Fintype.card ι) r ((U ∪ T).card + 1) :=
        Finset.sum_congr rfl fun i hi => by
          simp only [φ, insert_union, card_insert_of_notMem (mem_sdiff.1 hi).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_sdiff_of_subset (subset_univ _), card_univ]
    rw [hs1, hs2]
  have hcardF : (U.card : F) + ((T \ U).card : F) = ((U ∪ T).card : F) := by
    exact_mod_cast show U.card + (T \ U).card = (U ∪ T).card by
      rw [← card_union_of_disjoint disjoint_sdiff_self_right, union_sdiff_self_eq_union]
  rw [hsplit, knapsackMoment_recurrence r hlt]
  dsimp only [φ]
  linear_combination -g U * knapsackMoment (Fintype.card ι) r (U ∪ T).card * hcardF

private lemma knapsackBilin_comm [Fintype ι] [DecidableEq ι] (r : F) (f g : Finset ι → F) :
    knapsackBilin r f g = knapsackBilin r g f := by
  rw [knapsackBilin_apply, knapsackBilin_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun S _ => by
    rw [union_comm, mul_comm (f S)]

/-- Commutator `[downOp, upOp] g S = (n - 2 |S|) * g S` on the Boolean lattice. -/
private lemma downOp_upOp_sub_upOp_downOp [Fintype ι] [DecidableEq ι]
    (g : Finset ι → F) (S : Finset ι) :
    downOp (upOp g) S - upOp (downOp g) S =
      ((Fintype.card ι : F) - 2 * (S.card : F)) * g S := by
  have h1 :
      downOp (upOp g) S =
        ((Fintype.card ι - S.card : ℕ) : F) * g S +
          ∑ i ∈ Finset.univ \ S, ∑ j ∈ S, g (insert i (S.erase j)) := by
    simp only [downOp, upOp, LinearMap.coe_mk, AddHom.coe_mk]
    have hterm (i : ι) (hi : i ∈ Finset.univ \ S) :
        ∑ j ∈ insert i S, g ((insert i S).erase j) =
          g S + ∑ j ∈ S, g (insert i (S.erase j)) := by
      have hiS : i ∉ S := (mem_sdiff.1 hi).2
      rw [Finset.sum_insert hiS, erase_insert hiS]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := fun h => hiS (h ▸ hj)
      have heq : (insert i S).erase j = insert i (S.erase j) := by
        ext x
        simp only [mem_erase, mem_insert]
        by_cases hx : x = i
        · subst hx; simp [hji.symm]
        · simp [hx]
      rw [heq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      card_sdiff_of_subset (subset_univ _), card_univ]
  have h2 :
      upOp (downOp g) S =
        (S.card : F) * g S +
          ∑ j ∈ S, ∑ i ∈ Finset.univ \ S, g (insert i (S.erase j)) := by
    simp only [upOp, downOp, LinearMap.coe_mk, AddHom.coe_mk]
    have hterm (j : ι) (hj : j ∈ S) :
        ∑ i ∈ Finset.univ \ S.erase j, g (insert i (S.erase j)) =
          g S + ∑ i ∈ Finset.univ \ S, g (insert i (S.erase j)) := by
      have hset : Finset.univ \ S.erase j = insert j (Finset.univ \ S) := by
        ext i; simp only [mem_sdiff, mem_univ, true_and, mem_erase, not_and, mem_insert]
        by_cases hij : i = j
        · subst hij; simp [hj]
        · simp [hij]
      rw [hset, Finset.sum_insert (by simp [hj]), insert_erase hj]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [h1, h2, Finset.sum_comm (s := Finset.univ \ S),
    Nat.cast_sub (card_le_univ S)]
  ring

/-- A coefficient function `g : Finset ι → F` is homogeneous of degree `m`. -/
private def IsHomog (m : ℕ) (g : Finset ι → F) : Prop :=
  ∀ S : Finset ι, S.card ≠ m → g S = 0

/-- A coefficient function `h : Finset ι → F` is harmonic of degree `t`: homogeneous of degree
`t` and in the kernel of `downOp`. -/
private def IsHarmonic [Fintype ι] [DecidableEq ι] (t : ℕ) (h : Finset ι → F) : Prop :=
  IsHomog t h ∧ downOp h = 0

private lemma isHomog_upOp [DecidableEq ι] {m : ℕ} {g : Finset ι → F} (hg : IsHomog m g) :
    IsHomog (m + 1) (upOp g) := by
  intro S hS
  refine Finset.sum_eq_zero fun i hi => hg _ ?_
  have := card_erase_add_one hi
  omega

private lemma isHomog_downOp [Fintype ι] [DecidableEq ι] {m : ℕ} {g : Finset ι → F}
    (hg : IsHomog (m + 1) g) :
    IsHomog m (downOp g) := by
  intro S hS
  refine Finset.sum_eq_zero fun i hi => hg _ ?_
  rw [card_insert_of_notMem (mem_sdiff.1 hi).2]
  omega

private lemma isHomog_sub {m : ℕ} {f g : Finset ι → F} (hf : IsHomog m f) (hg : IsHomog m g) :
    IsHomog m (f - g) := fun S hS => by simp [hf S hS, hg S hS]

private lemma isHomog_smul {m : ℕ} (c : F) {g : Finset ι → F} (hg : IsHomog m g) :
    IsHomog m (c • g) := fun S hS => by simp [hg S hS]

private lemma isHomog_sum {α : Type*} (s : Finset α) {m : ℕ} (f : α → Finset ι → F)
    (hf : ∀ a ∈ s, IsHomog m (f a)) : IsHomog m (∑ a ∈ s, f a) := by
  intro S hS
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun a ha => hf a ha S hS

private lemma isHomog_pow_upOp [DecidableEq ι] {t : ℕ} {h : Finset ι → F} (hh : IsHomog t h) :
    ∀ a : ℕ, IsHomog (t + a) ((upOp ^ a) h)
  | 0 => hh
  | a + 1 => by
    rw [pow_succ', mul_apply_eq_comp, ← Nat.add_assoc]
    exact isHomog_upOp (isHomog_pow_upOp hh a)

/-- Eigenvalue of `downOp ∘ upOp` on `(upOp ^ a) h` for a harmonic `h` of degree `t`. -/
private lemma downOp_pow_upOp_harmonic [Fintype ι] [DecidableEq ι]
    {t : ℕ} {h : Finset ι → F} (hh : IsHarmonic t h) :
    ∀ a : ℕ,
      downOp ((upOp ^ (a + 1)) h) =
        (((a + 1 : ℕ) : F) * ((Fintype.card ι : F) - 2 * (t : F) - (a : F))) • (upOp ^ a) h
  | 0 => by
    ext S
    have hcomm := downOp_upOp_sub_upOp_downOp h S
    rw [hh.2, map_zero, Pi.zero_apply, sub_zero] at hcomm
    simp only [zero_add, pow_one, pow_zero, one_apply_eq_self, Pi.smul_apply, smul_eq_mul]
    by_cases hS : S.card = t
    · rw [hcomm, hS]; push_cast; ring
    · rw [hcomm, hh.1 S hS]; ring
  | a + 1 => by
    ext S
    have hcomm := downOp_upOp_sub_upOp_downOp ((upOp ^ (a + 1)) h) S
    have ih := downOp_pow_upOp_harmonic hh a
    have hhom := isHomog_pow_upOp hh.1 (a + 1)
    rw [pow_succ' upOp (a + 1), mul_apply_eq_comp]
    have hval : downOp (upOp ((upOp ^ (a + 1)) h)) S =
        upOp (downOp ((upOp ^ (a + 1)) h)) S +
          ((Fintype.card ι : F) - 2 * (S.card : F)) * ((upOp ^ (a + 1)) h) S := by
      linear_combination hcomm
    rw [hval, ih, map_smul, ← mul_apply_eq_comp, ← pow_succ']
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hS : S.card = t + (a + 1)
    · rw [hS]; push_cast; ring
    · rw [hhom S hS]; ring

/-- Every homogeneous function of degree `m` with `2 * m ≤ n` decomposes into `upOp`-powers of
harmonics of degrees `0, …, m`. -/
private lemma exists_homog_harmonic_decomp [Fintype ι] [DecidableEq ι]
    [LinearOrder F] [IsStrictOrderedRing F] :
    ∀ m : ℕ, 2 * m ≤ Fintype.card ι → ∀ g : Finset ι → F, IsHomog m g →
      ∃ H : ℕ → (Finset ι → F),
        (∀ t ≤ m, IsHarmonic t (H t)) ∧
        g = ∑ t ∈ range (m + 1), (upOp ^ (m - t)) (H t)
  | 0, _, g, hg => by
    refine ⟨fun _ => g, fun t ht => ?_, by simp⟩
    obtain rfl : t = 0 := by omega
    exact ⟨hg, by
      ext S
      exact Finset.sum_eq_zero fun i hi =>
        hg _ (by rw [card_insert_of_notMem (mem_sdiff.1 hi).2]; omega)⟩
  | m + 1, hm, g, hg => by
    obtain ⟨H', hH', hdown⟩ :=
      exists_homog_harmonic_decomp m (by omega) (downOp g) (isHomog_downOp hg)
    let coeff (t : ℕ) : F :=
      (((m - t + 1 : ℕ) : F) * ((Fintype.card ι : F) - 2 * (t : F) - ((m - t : ℕ) : F)))⁻¹
    let u : Finset ι → F := ∑ t ∈ range (m + 1), coeff t • (upOp ^ (m - t)) (H' t)
    have hcoeff_ne (t : ℕ) (ht : t ≤ m) :
        (((m - t + 1 : ℕ) : F) *
          ((Fintype.card ι : F) - 2 * (t : F) - ((m - t : ℕ) : F))) ≠ 0 := by
      refine mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) ?_
      have hltF : ((2 * t + (m - t) : ℕ) : F) < (Fintype.card ι : F) := Nat.cast_lt.2 (by omega)
      push_cast at hltF; linarith
    have hdu : downOp (upOp u) = downOp g := by
      rw [hdown, map_sum, map_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htm : t ≤ m := Nat.lt_succ_iff.1 (mem_range.1 ht)
      rw [map_smul, map_smul, ← mul_apply_eq_comp upOp (upOp ^ (m - t)), ← pow_succ',
        downOp_pow_upOp_harmonic (hH' t htm) (m - t), smul_smul,
        inv_mul_cancel₀ (hcoeff_ne t htm), one_smul]
    have hu_hom : IsHomog m u := isHomog_sum _ _ fun t ht => by
      have htm : t ≤ m := Nat.lt_succ_iff.1 (mem_range.1 ht)
      have := isHomog_pow_upOp (hH' t htm).1 (m - t)
      rw [show t + (m - t) = m by omega] at this
      exact isHomog_smul _ this
    let htop : Finset ι → F := g - upOp u
    have htop_harm : IsHarmonic (m + 1) htop :=
      ⟨isHomog_sub hg (isHomog_upOp hu_hom), by rw [map_sub, hdu, sub_self]⟩
    refine ⟨fun t => if t = m + 1 then htop else coeff t • H' t, fun t ht => ?_, ?_⟩
    · by_cases htm : t = m + 1
      · subst htm; simpa using htop_harm
      · have htm' : t ≤ m := by omega
        simp only [htm, ↓reduceIte]
        exact ⟨isHomog_smul _ (hH' t htm').1, by rw [map_smul, (hH' t htm').2, smul_zero]⟩
    · rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, one_apply_eq_self, ↓reduceIte]
      have htail : ∑ t ∈ range (m + 1),
          (upOp ^ (m + 1 - t)) (if t = m + 1 then htop else coeff t • H' t) = upOp u := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have htm : t ≤ m := Nat.lt_succ_iff.1 (mem_range.1 ht)
        rw [ite_eq_right (by omega : t ≠ m + 1), show m + 1 - t = (m - t) + 1 by omega,
          pow_succ', mul_apply_eq_comp, map_smul, map_smul]
      rw [htail]; simp [htop]

/-- Every homogeneous function `g` of degree `m + 1` with `2 * (m + 1) ≤ n` splits as
`g = h + upOp u` with `h` harmonic of degree `m + 1` and `u` homogeneous of degree `m`. -/
private lemma exists_harmonic_add_upOp [Fintype ι] [DecidableEq ι]
    [LinearOrder F] [IsStrictOrderedRing F] {m : ℕ} (hm : 2 * (m + 1) ≤ Fintype.card ι)
    {g : Finset ι → F} (hg : IsHomog (m + 1) g) :
    ∃ h u : Finset ι → F, IsHarmonic (m + 1) h ∧ IsHomog m u ∧ g = h + upOp u := by
  obtain ⟨H, hH, hsum⟩ := exists_homog_harmonic_decomp (m + 1) hm g hg
  refine ⟨H (m + 1), ∑ t ∈ range (m + 1), (upOp ^ (m - t)) (H t), hH (m + 1) le_rfl, ?_, ?_⟩
  · refine isHomog_sum _ _ fun t ht => ?_
    have htm : t ≤ m := Nat.lt_succ_iff.1 (mem_range.1 ht)
    have := isHomog_pow_upOp (hH t (by omega)).1 (m - t)
    rwa [show t + (m - t) = m by omega] at this
  · rw [hsum, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_apply_eq_self, add_comm,
      map_sum]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    have htm : t ≤ m := Nat.lt_succ_iff.1 (mem_range.1 ht)
    rw [show m + 1 - t = (m - t) + 1 by omega, pow_succ', mul_apply_eq_comp]

/-- For homogeneous `u` of degree `m`, `upOp u = (r - m) • u - (r • u - mulSumX u)`. -/
private lemma upOp_eq_sub_knapsack_rel [DecidableEq ι] (r : F) {m : ℕ} {u : Finset ι → F}
    (hu : IsHomog m u) :
    upOp u = (r - (m : F)) • u - (r • u - mulSumX u) := by
  ext S
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulSumX, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hS : S.card = m
  · rw [hS]; ring
  · rw [hu S hS]; ring

/-- Every coefficient function `f` supported on subsets of size `≤ d` (`2 * d ≤ n`) decomposes
modulo `r • err - mulSumX err` (with `err` supported on `< d`) into harmonic components
`H 0, …, H d`. -/
private lemma exists_knapsack_harmonic_decomp [Fintype ι] [DecidableEq ι]
    [LinearOrder F] [IsStrictOrderedRing F] (r : F) :
    ∀ d : ℕ, 2 * d ≤ Fintype.card ι → ∀ f : Finset ι → F,
      (∀ S, d < S.card → f S = 0) →
      ∃ (H : ℕ → (Finset ι → F)) (err : Finset ι → F),
        (∀ t ≤ d, IsHarmonic t (H t)) ∧
        (∀ S, d ≤ S.card → err S = 0) ∧
        f = (∑ t ∈ range (d + 1), H t) + (r • err - mulSumX err)
  | 0, _, f, hf => by
    have hf0 : IsHomog 0 f := fun S hS => hf S (Nat.pos_of_ne_zero hS)
    have hharm : IsHarmonic 0 f := ⟨hf0, by
      ext S
      refine Finset.sum_eq_zero fun i hi => hf0 _ ?_
      rw [card_insert_of_notMem (mem_sdiff.1 hi).2]; omega⟩
    refine ⟨fun _ => f, 0, fun t ht => by
      have : t = 0 := by omega
      subst this; exact hharm, fun _ _ => rfl, ?_⟩
    simp
  | d + 1, hd, f, hf => by
    let ftop : Finset ι → F := fun S => if S.card = d + 1 then f S else 0
    let flow : Finset ι → F := fun S => if S.card = d + 1 then 0 else f S
    have hft : IsHomog (d + 1) ftop := fun S hS => ite_eq_right hS
    have hf_split : f = ftop + flow := by
      ext S; by_cases hS : S.card = d + 1 <;> simp [ftop, flow, hS]
    obtain ⟨htop, u, htop_harm, hu_hom, hftop_eq⟩ := exists_harmonic_add_upOp hd hft
    let g : Finset ι → F := flow + (r - (d : F)) • u
    have hg_deg : ∀ S, d < S.card → g S = 0 := by
      intro S hS
      have h1 : flow S = 0 := by
        by_cases h : S.card = d + 1
        · simp [flow, h]
        · simp [flow, h, hf S (by omega)]
      have h2 : u S = 0 := hu_hom S (by omega)
      simp [g, h1, h2]
    obtain ⟨Hlow, errlow, hHlow, herrlow, hg_eq⟩ :=
      exists_knapsack_harmonic_decomp r d (by omega) g hg_deg
    refine ⟨fun t => if t = d + 1 then htop else Hlow t, errlow - u, ?_, ?_, ?_⟩
    · intro t ht
      by_cases h : t = d + 1
      · subst h; simpa using htop_harm
      · simpa [h] using hHlow t (by omega)
    · intro S hS
      simp [herrlow S (by omega), hu_hom S (by omega)]
    · rw [Finset.sum_range_succ, ite_eq_left rfl]
      have hsum_low :
          ∑ t ∈ range (d + 1), (if t = d + 1 then htop else Hlow t) =
            ∑ t ∈ range (d + 1), Hlow t :=
        Finset.sum_congr rfl fun t ht => ite_eq_right (by have := mem_range.1 ht; omega)
      have hgoal : ftop + flow = htop + g - (r • u - mulSumX u) := by
        rw [hftop_eq, upOp_eq_sub_knapsack_rel r hu_hom]
        ext S; simp [g]; ring
      rw [hsum_low, smul_sub, map_sub, hf_split, hgoal, hg_eq]
      ext S; simp; ring

/-- For a harmonic function `h` of degree `t`, its sum over all supersets of any strictly smaller
set `U` vanishes. -/
private lemma harmonic_subset_sum_zero [Fintype ι] [DecidableEq ι]
    [LinearOrder F] [IsStrictOrderedRing F] {t : ℕ} {h : Finset ι → F} (hh : IsHarmonic t h) :
    ∀ k : ℕ, ∀ U : Finset ι, U.card + k + 1 = t →
      ∑ T ∈ Finset.univ with U ⊆ T, h T = 0
  | 0, U, hU => by
    have hdown : ∑ i ∈ Finset.univ \ U, h (insert i U) = 0 := congrFun hh.2 U
    rw [← Finset.sum_filter_of_ne (p := fun T => T.card = t) fun T _ hT =>
      not_ne_iff.1 (mt (hh.1 T) hT), Finset.filter_filter, ← hdown]
    symm
    refine Finset.sum_bij (fun i _ => insert i U) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨subset_insert _ _, by rw [card_insert_of_notMem (mem_sdiff.1 hi).2]; omega⟩
    · intro i₁ hi₁ i₂ _ h
      exact (mem_insert.1 (h ▸ mem_insert_self i₁ U)).resolve_right (mem_sdiff.1 hi₁).2
    · intro T hT
      simp only [mem_filter, mem_univ, true_and] at hT
      obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (by rw [card_sdiff_of_subset hT.1]; omega)
      have hiT : i ∈ T \ U := hi ▸ mem_singleton_self i
      refine ⟨i, mem_sdiff.2 ⟨mem_univ i, (mem_sdiff.1 hiT).2⟩, ?_⟩
      rw [← union_sdiff_of_subset hT.1, hi, union_comm, singleton_union]
    · intro _ _; rfl
  | k + 1, U, hU => by
    have h0 : ∑ i ∈ Finset.univ \ U, ∑ T ∈ Finset.univ with insert i U ⊆ T, h T = 0 :=
      Finset.sum_eq_zero fun i hi =>
        harmonic_subset_sum_zero hh k (insert i U)
          (by rw [card_insert_of_notMem (mem_sdiff.1 hi).2]; omega)
    have hswap : ∑ i ∈ Finset.univ \ U, ∑ T ∈ Finset.univ with insert i U ⊆ T, h T =
        ((k + 2 : ℕ) : F) * ∑ T ∈ Finset.univ with U ⊆ T, h T := by
      simp_rw [Finset.sum_filter, insert_subset_iff]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases hUT : U ⊆ T
      · by_cases hTc : T.card = t
        · simp only [hUT, and_true, ↓reduceIte, ← Finset.sum_filter,
            show (Finset.univ \ U).filter (· ∈ T) = T \ U by ext; simp [and_comm],
            Finset.sum_const, nsmul_eq_mul, card_sdiff_of_subset hUT, hTc,
            show t - U.card = k + 2 by omega]
        · simp [hh.1 T hTc]
      · simp [hUT]
    rw [hswap] at h0
    exact (mul_eq_zero.1 h0).resolve_left (Nat.cast_ne_zero.2 (by omega))

private lemma subsetMobius_knapsackMoment [Fintype ι] [LinearOrder F] [IsStrictOrderedRing F]
    (r : F) {t : ℕ} {U : Finset ι} (hU : U.card = t) (ht : 2 * t ≤ Fintype.card ι) :
    Cslib.BitString.subsetMobius (fun V : Finset ι =>
        knapsackMoment (Fintype.card ι) r (t + t - V.card)) U =
      fallingFact r t * fallingFact ((Fintype.card ι : F) - r) t /
        fallingFact (Fintype.card ι : F) (2 * t) := by
  simp only [Cslib.BitString.subsetMobius, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [Finset.sum_powerset_apply_card (f := fun m => (-1 : F) ^ (U.card - m) *
        knapsackMoment (Fintype.card ι) r (t + t - m)), hU,
    ← Finset.sum_range_reflect (fun j => Nat.choose t j •
        ((-1 : F) ^ (t - j) * knapsackMoment (Fintype.card ι) r (t + t - j))) (t + 1)]
  convert knapsackMoment_forward_diff (n := Fintype.card ι) r t t (by omega) using 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hjt : j ≤ t := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [show t + 1 - 1 - j = t - j by omega, show t - (t - j) = j by omega,
      show t + t - (t - j) = t + j by omega, Nat.choose_symm hjt, nsmul_eq_mul]
    ring
  · rw [two_mul]

/-- Exact evaluation of `knapsackBilin` on two harmonic functions: orthogonal for distinct degrees,
and equal to `((r)_t (n - r)_t / (n)_{2t}) * ∑_{|U|=t} g U * h U` when `t₁ = t₂ = t`. -/
private lemma knapsackBilin_harmonic_eq [Fintype ι] [DecidableEq ι]
    [LinearOrder F] [IsStrictOrderedRing F] (r : F) {t₁ t₂ : ℕ} {g h : Finset ι → F}
    (hg : IsHarmonic t₁ g) (hh : IsHarmonic t₂ h) (ht : t₁ + t₂ ≤ Fintype.card ι) :
    knapsackBilin r g h =
      if t₁ = t₂ then
        (fallingFact r t₁ * fallingFact ((Fintype.card ι : F) - r) t₁ /
          fallingFact (Fintype.card ι : F) (2 * t₁)) *
          ∑ U ∈ Finset.univ with U.card = t₁, g U * h U
      else 0 := by
  let f : Finset ι → F := fun V => knapsackMoment (Fintype.card ι) r (t₁ + t₂ - V.card)
  let w : Finset ι → F := Cslib.BitString.subsetMobius f
  have hbilin : knapsackBilin r g h =
      ∑ U : Finset ι, w U * ((∑ S ∈ Finset.univ with U ⊆ S, g S) *
        ∑ T ∈ Finset.univ with U ⊆ T, h T) := by
    have h1 : knapsackBilin r g h = ∑ S : Finset ι, ∑ T : Finset ι, ∑ U : Finset ι,
        w U * ((if U ⊆ S then g S else 0) * (if U ⊆ T then h T else 0)) := by
      refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
      by_cases hS : S.card = t₁
      · by_cases hT : T.card = t₂
        · have hcard : (S ∪ T).card = t₁ + t₂ - (S ∩ T).card := by
            have := card_union_add_card_inter S T; omega
          rw [hcard, show knapsackMoment (Fintype.card ι) r (t₁ + t₂ - (S ∩ T).card) =
            ∑ U ∈ (S ∩ T).powerset, w U from
              (Cslib.BitString.sum_powerset_subsetMobius f (S ∩ T)).symm, Finset.mul_sum,
            ← Finset.sum_filter_of_ne (p := fun U => U ⊆ S ∧ U ⊆ T) (s := Finset.univ)
              (fun _ _ h => by simp_all),
            show Finset.univ.filter (fun U => U ⊆ S ∧ U ⊆ T) = (S ∩ T).powerset by
              ext U; simp [subset_inter_iff]]
          exact Finset.sum_congr rfl fun U hU => by
            have ⟨h1, h2⟩ := subset_inter_iff.1 (mem_powerset.1 hU)
            simp [h1, h2, mul_comm]
        · simp [hh.1 T hT]
      · simp [hg.1 S hS]
    rw [h1]
    simp_rw [Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
    symm
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun S _ => Finset.sum_comm
  have hvanish {t : ℕ} {φ : Finset ι → F} (hφ : IsHarmonic t φ) {U : Finset ι} (hne : U.card ≠ t) :
      ∑ S ∈ Finset.univ with U ⊆ S, φ S = 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact harmonic_subset_sum_zero hφ (t - U.card - 1) U (by omega)
    · exact Finset.sum_eq_zero fun S hS =>
        hφ.1 S (by have := card_le_card (mem_filter.1 hS).2; omega)
  have hsing {t : ℕ} {φ : Finset ι → F} (hφ : IsHarmonic t φ) {U : Finset ι} (hU : U.card = t) :
      ∑ S ∈ Finset.univ with U ⊆ S, φ S = φ U :=
    Finset.sum_eq_single U (fun S hS hne => hφ.1 S (by
      have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨(mem_filter.1 hS).2, hne.symm⟩)
      omega)) (by simp)
  rw [hbilin]
  by_cases hteq : t₁ = t₂
  · subst hteq
    rw [ite_eq_left rfl, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun U _ => ?_
    by_cases hU : U.card = t₁
    · rw [ite_eq_left hU, hsing hg hU, hsing hh hU]
      exact congrArg (· * (g U * h U)) (subsetMobius_knapsackMoment r hU (by omega))
    · rw [ite_eq_right hU, hvanish hg hU, zero_mul, mul_zero]
  · rw [ite_eq_right hteq]
    refine Finset.sum_eq_zero fun U _ => ?_
    by_cases hU : U.card = t₁
    · rw [hvanish hh (by omega), mul_zero, mul_zero]
    · rw [hvanish hg hU, zero_mul, mul_zero]

/-- Positive semidefiniteness of `knapsackLinearMap r` on squares of degree `≤ min n (2k + 3)`
whenever `k < r < n - k`. -/
private lemma knapsackLinearMap_sq_nonneg [Fintype ι]
    [LinearOrder F] [IsStrictOrderedRing F] {k : ℕ} {r : F}
    (hr₁ : (k : F) < r) (hr₂ : r < (Fintype.card ι : F) - (k : F))
    (s : MvPolynomial ι F) (hs : 2 * s.totalDegree ≤ min (Fintype.card ι) (2 * k + 3)) :
    0 ≤ knapsackLinearMap r (s ^ 2) := by
  classical
  rw [sq, knapsackLinearMap_mul_eq_bilin]
  let d := s.totalDegree
  have hd_n : 2 * d ≤ Fintype.card ι := hs.trans (min_le_left _ _)
  have hd_k : d ≤ k + 1 := by
    have : 2 * d ≤ 2 * k + 3 := hs.trans (min_le_right _ _)
    omega
  obtain ⟨H, err, hH, herr, hdecomp⟩ :=
    exists_knapsack_harmonic_decomp r d hd_n (mlCoeff s)
      (fun S hS => mlCoeff_eq_zero_of_totalDegree_lt s hS)
  let Hsum : Finset ι → F := ∑ t ∈ range (d + 1), H t
  have hHsum_deg (S : Finset ι) (hS : d < S.card) : Hsum S = 0 := by
    dsimp only [Hsum]
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun t ht => (hH t (Nat.lt_succ_iff.1 (mem_range.1 ht))).1 S ?_
    have := mem_range.1 ht; omega
  have hR_left : knapsackBilin r (r • err - mulSumX err) (mlCoeff s) = 0 := by
    refine knapsackBilin_sub_mulSumX_left r err (mlCoeff s) fun S T hS hT => ?_
    have hSc : S.card < d := by by_contra h; exact hS (herr S (not_lt.1 h))
    have hTc : T.card ≤ d := by
      by_contra h; exact hT (mlCoeff_eq_zero_of_totalDegree_lt s (not_le.1 h))
    exact (card_union_le S T).trans_lt (by omega)
  have hR_right : knapsackBilin r Hsum (r • err - mulSumX err) = 0 := by
    rw [knapsackBilin_comm]
    refine knapsackBilin_sub_mulSumX_left r err Hsum fun S T hS hT => ?_
    have hSc : S.card < d := by by_contra h; exact hS (herr S (not_lt.1 h))
    have hTc : T.card ≤ d := by by_contra h; exact hT (hHsum_deg T (not_le.1 h))
    exact (card_union_le S T).trans_lt (by omega)
  have heq : knapsackBilin r (mlCoeff s) (mlCoeff s) = knapsackBilin r Hsum Hsum := by
    calc
      knapsackBilin r (mlCoeff s) (mlCoeff s)
        = knapsackBilin r (Hsum + (r • err - mulSumX err)) (mlCoeff s) := by rw [← hdecomp]
      _ = knapsackBilin r Hsum (mlCoeff s) := by
          rw [map_add, LinearMap.add_apply, hR_left, add_zero]
      _ = knapsackBilin r Hsum (Hsum + (r • err - mulSumX err)) := by rw [← hdecomp]
      _ = knapsackBilin r Hsum Hsum := by rw [map_add, hR_right, add_zero]
  rw [heq, map_sum]
  refine Finset.sum_nonneg fun t₂ ht₂ => ?_
  rw [map_sum, LinearMap.sum_apply]
  have ht₂d : t₂ ≤ d := Nat.lt_succ_iff.1 (mem_range.1 ht₂)
  refine Finset.sum_nonneg fun t₁ ht₁ => ?_
  have ht₁d : t₁ ≤ d := Nat.lt_succ_iff.1 (mem_range.1 ht₁)
  rw [knapsackBilin_harmonic_eq r (hH t₁ ht₁d) (hH t₂ ht₂d) (by omega)]
  by_cases hteq : t₁ = t₂
  · subst hteq
    rw [ite_eq_left rfl]
    have h1 : 0 < fallingFact r t₁ :=
      fallingFact_pos_of_forall_lt fun j hj => by
        have hjk : (j : F) ≤ (k : F) := Nat.cast_le.2 (by omega)
        linarith
    have h2 : 0 < fallingFact ((Fintype.card ι : F) - r) t₁ :=
      fallingFact_pos_of_forall_lt fun j hj => by
        have hjk : (j : F) ≤ (k : F) := Nat.cast_le.2 (by omega)
        linarith
    have h3 : 0 < fallingFact (Fintype.card ι : F) (2 * t₁) := fallingFact_nat_pos (by omega)
    exact mul_nonneg (div_nonneg (mul_nonneg h1.le h2.le) h3.le)
      (Finset.sum_nonneg fun U _ => mul_self_nonneg _)
  · rw [ite_eq_right hteq]

end HarmonicPSD

section LowerBound

variable {ι F : Type*} [Fintype ι] [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- **Grigoriev's permutation-symmetric pseudo-expectation** for the unit-weight `0/1` knapsack
system `X₁ + … + Xₙ = r` (`k < r < n - k`) up to degree `d ≤ min n (2 * k + 3)`
([Grigoriev, Theorem (i), p. 5][Grigoriev2001Knapsack]). -/
noncomputable def knapsackPseudoExpectation {k d : ℕ} {r : F}
    (hr₁ : (k : F) < r) (hr₂ : r < (Fintype.card ι : F) - (k : F))
    (hd : d ≤ min (Fintype.card ι) (2 * k + 3)) :
    PseudoExpectation ([subsetSumPoly (fun _ : ι => (1 : F)) r] ++ boolAxioms ι F) d := by
  classical
  haveI : Nonempty ι := by
    have hpos : (0 : F) < (Fintype.card ι : F) := by
      have hk0 : (0 : F) ≤ (k : F) := Nat.cast_nonneg k
      linarith
    exact Fintype.card_pos_iff.1 (Nat.cast_pos.1 hpos)
  exact
    { toLinearMap := knapsackLinearMap r
      map_one := knapsackLinearMap_one r
      map_sq_nonneg := fun s hs => knapsackLinearMap_sq_nonneg hr₁ hr₂ s (hs.trans hd)
      map_mul_eq_zero := fun f hf q hq => by
        rcases List.mem_append.1 hf with hf | hf
        · obtain rfl := List.mem_singleton.1 hf
          exact knapsackLinearMap_mul_subsetSumPoly_one r q
            (hq.trans (hd.trans (min_le_left _ _)))
        · obtain ⟨i, rfl⟩ := mem_boolAxioms.1 hf
          exact knapsackLinearMap_mul_boolAxiom r q i }

/-- **Grigoriev's permutation-symmetric pseudo-expectation** evaluates each monomial `c * X^m` using
only the support size `#m.support`:
`c * (∏ j < #m.support, (r - j)) / (∏ j < #m.support, (n - j))`. -/
theorem knapsackPseudoExpectation_monomial {k d : ℕ} {r : F}
    (hr₁ : (k : F) < r) (hr₂ : r < (Fintype.card ι : F) - (k : F))
    (hd : d ≤ min (Fintype.card ι) (2 * k + 3)) (m : ι →₀ ℕ) (c : F) :
    (knapsackPseudoExpectation (ι := ι) hr₁ hr₂ hd).toLinearMap (monomial m c) =
      c * ((∏ j ∈ Finset.range m.support.card, (r - j)) /
        ∏ j ∈ Finset.range m.support.card, ((Fintype.card ι : F) - j)) := by
  classical
  change knapsackLinearMap r (monomial m c) = _
  rw [knapsackLinearMap_monomial, knapsackMoment, fallingFact_eq_prod, fallingFact_eq_prod]

/-- **Grigoriev's knapsack sum-of-squares degree lower bound**
([Grigoriev, Theorem (i), p. 5][Grigoriev2001Knapsack]): over any strictly ordered field `F`,
for `k : ℕ` with `k < r < n - k`, the unit-weight `0/1` knapsack system `X₁ + … + Xₙ = r` has
no static Positivstellensatz (sum-of-squares) refutation of degree at most `min n (2 * k + 3)`. -/
theorem not_refutableInDegree_subsetSumPoly_one {k d : ℕ} {r : F}
    (hr₁ : (k : F) < r) (hr₂ : r < (Fintype.card ι : F) - (k : F))
    (hd : d ≤ min (Fintype.card ι) (2 * k + 3)) :
    ¬ RefutableInDegree ([subsetSumPoly (fun _ : ι => (1 : F)) r] ++ boolAxioms ι F) d :=
  (knapsackPseudoExpectation hr₁ hr₂ hd).not_refutableInDegree

end LowerBound

section UpperBounds

variable {ι F : Type*} [Field F]

/-- Every Nullstellensatz refutation of degree at most `d` is a sum-of-squares refutation of
degree at most `d` (with no square terms). -/
private theorem refutableInDegree_of_ns [LinearOrder F] {G : List (MvPolynomial ι F)} {d : ℕ}
    (h : NS.RefutableInDegree G d) : RefutableInDegree G d := by
  obtain ⟨P, hP, hdeg⟩ := h
  refine Refutation.refutableInDegree
    { mult := fun i => -P i
      squares := []
      eq := by
        simp only [List.map_nil, List.sum_nil, add_zero, neg_mul, Finset.sum_neg_distrib]
        rw [show ∑ i, P i * G.get i = ∑ i, G.get i * P i from
          Finset.sum_congr rfl fun i _ => mul_comm _ _, hP]
      totalDegree_mul_le := fun i => by
        by_cases hi : P i = 0
        · simp [hi]
        · exact (totalDegree_mul _ _).trans (by
            rw [totalDegree_neg, add_comm]
            exact NS.degree_le_iff.1 hdeg i hi)
      weight_nonneg := fun _ hp => by cases hp
      two_mul_totalDegree_le := fun _ hp => by cases hp }

/-- Variable-complement involution `X i ↦ 1 - X i` on `MvPolynomial ι F`. -/
private noncomputable def flipAlgHom : MvPolynomial ι F →ₐ[F] MvPolynomial ι F :=
  aeval fun i : ι => (1 - X i : MvPolynomial ι F)

private lemma totalDegree_one_sub_X_le (i : ι) :
    (1 - X i : MvPolynomial ι F).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_one]; omega)
    ((totalDegree_X (R := F) i).le))

private lemma flipAlgHom_boolAxiom (i : ι) :
    flipAlgHom (boolAxiom i : MvPolynomial ι F) = boolAxiom i := by
  simp only [flipAlgHom, boolAxiom, map_sub, map_pow, aeval_X]
  ring

private lemma flipAlgHom_subsetSumPoly_one [Fintype ι] (r : F) :
    flipAlgHom (subsetSumPoly (fun _ : ι => (1 : F)) r) =
      -subsetSumPoly (fun _ : ι => (1 : F)) ((Fintype.card ι : F) - r) := by
  simp only [flipAlgHom, subsetSumPoly, map_one, one_mul, map_sub, aeval_C, algebraMap_eq,
    map_sum, aeval_X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, map_natCast]
  ring

/-- Symmetry `r ↦ n - r` of sum-of-squares refutability for the unit-weight knapsack system,
realized by the degree-preserving automorphism `Xᵢ ↦ 1 - Xᵢ`. -/
private theorem refutableInDegree_subsetSumPoly_one_sub [Fintype ι] [LinearOrder F] {r : F} {d : ℕ}
    (h : RefutableInDegree ([subsetSumPoly (fun _ : ι => (1 : F)) ((Fintype.card ι : F) - r)] ++
      boolAxioms ι F) d) :
    RefutableInDegree ([subsetSumPoly (fun _ : ι => (1 : F)) r] ++ boolAxioms ι F) d := by
  obtain ⟨ref⟩ := refutableInDegree_iff.1 h
  let G₁ := [subsetSumPoly (fun _ : ι => (1 : F)) ((Fintype.card ι : F) - r)] ++ boolAxioms ι F
  let G₂ := [subsetSumPoly (fun _ : ι => (1 : F)) r] ++ boolAxioms ι F
  let g (i : Fin G₁.length) : MvPolynomial ι F :=
    if i.val = 0 then -flipAlgHom (ref.mult i) else flipAlgHom (ref.mult i)
  let f (i : Fin G₁.length) : MvPolynomial ι F :=
    if i.val = 0 then subsetSumPoly (fun _ : ι => (1 : F)) r else G₁.get i
  have hget_tail (i : Fin G₁.length) (h0 : i.val ≠ 0) : G₁.get i ∈ boolAxioms ι F := by
    cases i with
    | mk v hv =>
      cases v with
      | zero => exact (h0 rfl).elim
      | succ k =>
        have hk : k < (boolAxioms ι F).length := by
          simp only [G₁, List.length_append, List.length_singleton] at hv; omega
        have hget : G₁.get ⟨k + 1, hv⟩ = (boolAxioms ι F)[k]'hk := rfl
        exact hget ▸ List.getElem_mem hk
  have hf_mem (i : Fin G₁.length) : f i ∈ G₂ := by
    by_cases h0 : i.val = 0
    · simp [f, h0, G₂]
    · simp only [f, h0, ↓reduceIte]
      exact List.mem_append_right _ (hget_tail i h0)
  have hmul_eq (i : Fin G₁.length) : g i * f i = flipAlgHom (ref.mult i * G₁.get i) := by
    by_cases h0 : i.val = 0
    · have hget0 : G₁.get i = subsetSumPoly (fun _ : ι => (1 : F)) ((Fintype.card ι : F) - r) := by
        cases i with | mk v hv =>
          simp only at h0; subst h0; rfl
      simp only [g, f, h0, ↓reduceIte, hget0, map_mul, flipAlgHom_subsetSumPoly_one, sub_sub_cancel]
      ring
    · obtain ⟨j, hj⟩ := mem_boolAxioms.1 (hget_tail i h0)
      simp only [g, f, h0, ↓reduceIte, ← hj, map_mul, flipAlgHom_boolAxiom]
  have hdeg_flip (p : MvPolynomial ι F) : (flipAlgHom p).totalDegree ≤ p.totalDegree :=
    totalDegree_aeval_le (fun i => totalDegree_one_sub_X_le (F := F) i) p
  refine RefutableInDegree.of_sum g f hf_mem (fun i => ?_)
    (ref.squares.map fun p => (p.1, flipAlgHom p.2)) (fun p hp => ?_) (fun p hp => ?_) ?_
  · rw [hmul_eq]
    exact (hdeg_flip _).trans (ref.totalDegree_mul_le i)
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact ref.weight_nonneg q hq
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact (Nat.mul_le_mul_left 2 (hdeg_flip q.2)).trans
      (ref.two_mul_totalDegree_le q hq)
  · have hsq_eq :
        ((ref.squares.map fun p => (p.1, flipAlgHom p.2)).map fun p => C p.1 * p.2 ^ 2).sum =
          flipAlgHom (ref.squares.map fun p => C p.1 * p.2 ^ 2).sum := by
      rw [map_list_sum, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun p _ => ?_
      simp only [Function.comp_apply, map_mul, map_pow, flipAlgHom, aeval_C, algebraMap_eq]
    rw [Finset.sum_congr rfl fun i _ => hmul_eq i, ← map_sum, hsq_eq, ← map_add, ref.eq,
      map_neg, map_one]

/-- **Degree-`2` refutation for `r < 0`** ([Grigoriev, p. 5][Grigoriev2001Knapsack]):
`(-r)⁻¹ * ((r - ∑ Xᵢ) - ∑ (Xᵢ² - Xᵢ) + ∑ Xᵢ²) = -1`. -/
theorem refutableInDegree_two_subsetSumPoly_one_of_lt_zero [Fintype ι]
    [LinearOrder F] [IsStrictOrderedRing F] {r : F} (hr : r < 0) :
    RefutableInDegree ([subsetSumPoly (fun _ : ι => (1 : F)) r] ++ boolAxioms ι F) 2 := by
  let c : F := (-r)⁻¹
  have hc : 0 < c := inv_pos.2 (neg_pos.2 hr)
  let L : List (MvPolynomial ι F × MvPolynomial ι F) :=
    (C c, subsetSumPoly (fun _ : ι => (1 : F)) r) ::
      Finset.univ.toList.map fun i => (C (-c), boolAxiom i)
  let sqs : List (F × MvPolynomial ι F) :=
    Finset.univ.toList.map fun i => (c, X i)
  refine RefutableInDegree.of_list L (fun p hp => ?_) sqs (fun p hp => ?_) (fun p hp => ?_) ?_
  · rcases List.mem_cons.1 hp with rfl | hp
    · refine ⟨by simp, (totalDegree_mul _ _).trans ?_⟩
      rw [totalDegree_C, zero_add]
      exact (totalDegree_subsetSumPoly_le _ _).trans (by omega)
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hp
      refine ⟨List.mem_append_right _ (boolAxiom_mem_boolAxioms i), (totalDegree_mul _ _).trans ?_⟩
      rw [totalDegree_C, zero_add]
      exact totalDegree_boolAxiom_le i
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hp
    exact hc.le
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hp
    exact Nat.mul_le_mul_left 2 (totalDegree_X (R := F) i).le
  · simp only [L, sqs, List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
      Finset.sum_map_toList, subsetSumPoly, boolAxiom, map_one, one_mul, map_neg, neg_mul,
      Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib]
    have hcr : C c * C r = (-1 : MvPolynomial ι F) := by
      rw [← map_mul, show c * r = -1 by
        have h1 : (-r)⁻¹ * (-r) = 1 := inv_mul_cancel₀ (neg_ne_zero.2 hr.ne)
        dsimp only [c]; linear_combination -h1]
      simp
    rw [Finset.mul_sum]
    linear_combination hcr

/-- **Degree-`2` refutation for `n < r`** ([Grigoriev, p. 5][Grigoriev2001Knapsack]), obtained from
the `r < 0` refutation by the symmetry `Xᵢ ↦ 1 - Xᵢ`. -/
theorem refutableInDegree_two_subsetSumPoly_one_of_card_lt [Fintype ι]
    [LinearOrder F] [IsStrictOrderedRing F] {r : F}
    (hr : (Fintype.card ι : F) < r) :
    RefutableInDegree ([subsetSumPoly (fun _ : ι => (1 : F)) r] ++ boolAxioms ι F) 2 :=
  refutableInDegree_subsetSumPoly_one_sub
    (refutableInDegree_two_subsetSumPoly_one_of_lt_zero (sub_neg.2 hr))

/-- For `n ≥ 1` and any `r`, there is no degree-`1` sum-of-squares refutation (the fractional
point `xᵢ = r / n` gives a degree-`1` pseudo-expectation). -/
private theorem not_refutableInDegree_one_subsetSumPoly_one [Fintype ι] [Nonempty ι]
    [LinearOrder F] [IsStrictOrderedRing F] (r : F) :
    ¬ RefutableInDegree ([subsetSumPoly (fun _ : ι => (1 : F)) r] ++ boolAxioms ι F) 1 := by
  let x : ι → F := fun _ => r / (Fintype.card ι : F)
  have hcard_ne : (Fintype.card ι : F) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let E : PseudoExpectation ([subsetSumPoly (fun _ : ι => (1 : F)) r] ++ boolAxioms ι F) 1 :=
    { toLinearMap := (aeval x).toLinearMap
      map_one := by simp
      map_sq_nonneg := fun s _ => by simp [sq_nonneg]
      map_mul_eq_zero := fun f hf q hq => by
        rcases List.mem_append.1 hf with hf | hf
        · obtain rfl := List.mem_singleton.1 hf
          simp only [AlgHom.toLinearMap_apply, map_mul, aeval_eq_eval, subsetSumPoly, map_sub,
            eval_C, map_sum, map_one, one_mul, eval_X, x, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          rw [mul_div_cancel₀ _ hcard_ne, sub_self, mul_zero]
        · have hf' : f ∈ Psatz.booleanAxioms ι F := by
            rw [← setOf_mem_boolAxioms]; exact hf
          rw [Psatz.eq_zero_of_totalDegree_mul_le_one hf' hq, map_zero] }
  exact E.not_refutableInDegree

/-- **Exact sum-of-squares degree outside `[0, n]`:** for `n ≥ 1` and `r < 0` or `n < r`, the
unit-weight `0/1` knapsack system has a sum-of-squares refutation of degree at most `d` if and only
if `2 ≤ d`. The degree-`2` upper bound is [Grigoriev, p. 5][Grigoriev2001Knapsack]; the matching
degree-`1` impossibility (via the fractional point `xᵢ = r / n`) is an additional library result
proved here. -/
theorem refutableInDegree_subsetSumPoly_one_iff_of_lt_zero_or_card_lt [Fintype ι] [Nonempty ι]
    [LinearOrder F] [IsStrictOrderedRing F]
    {r : F} (hr : r < 0 ∨ (Fintype.card ι : F) < r) {d : ℕ} :
    RefutableInDegree ([subsetSumPoly (fun _ : ι => (1 : F)) r] ++ boolAxioms ι F) d ↔ 2 ≤ d := by
  constructor
  · intro h
    by_contra hd
    exact not_refutableInDegree_one_subsetSumPoly_one r (h.mono (by omega))
  · intro hd
    rcases hr with hr | hr
    · exact (refutableInDegree_two_subsetSumPoly_one_of_lt_zero hr).mono hd
    · exact (refutableInDegree_two_subsetSumPoly_one_of_card_lt hr).mono hd

/-- Falling-factorial polynomial `P (P - 1) ⋯ (P - s + 1)`. -/
private noncomputable def fallingPoly (P : MvPolynomial ι F) : ℕ → MvPolynomial ι F
  | 0 => 1
  | s + 1 => fallingPoly P s * (P - C (s : F))

private lemma totalDegree_fallingPoly_sum_X_le [Fintype ι] :
    ∀ m : ℕ, (fallingPoly (∑ i : ι, (X i : MvPolynomial ι F)) m).totalDegree ≤ m
  | 0 => by simp [fallingPoly]
  | m + 1 => (totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_fallingPoly_sum_X_le m)
      ((totalDegree_sub _ _).trans (max_le
        (totalDegree_finsetSum_le fun i _ => (totalDegree_X (R := F) i).le)
        (by rw [totalDegree_C]; omega))))

/-- `fallingPoly (∑ Xᵢ) m - C (fallingFact r m)` is a multiple of `subsetSumPoly (fun _ => 1) r`
of total degree at most `m`. -/
private lemma exists_mul_subsetSumPoly_eq_fallingPoly_sub [Fintype ι] (r : F) :
    ∀ m : ℕ, ∃ q : MvPolynomial ι F,
      q * subsetSumPoly (fun _ : ι => (1 : F)) r =
        C (fallingFact r m) - fallingPoly (∑ i : ι, X i) m ∧
      (q * subsetSumPoly (fun _ : ι => (1 : F)) r).totalDegree ≤ m
  | 0 => ⟨0, by simp [fallingFact, fallingPoly], by simp⟩
  | m + 1 => by
    obtain ⟨q, hq, hqdeg⟩ := exists_mul_subsetSumPoly_eq_fallingPoly_sub r m
    let S : MvPolynomial ι F := ∑ i : ι, X i
    have hS : S.totalDegree ≤ 1 :=
      totalDegree_finsetSum_le fun i _ => (totalDegree_X (R := F) i).le
    have hSm : (S - C (m : F)).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le hS (by rw [totalDegree_C]; omega))
    refine ⟨q * (S - C (m : F)) + C (fallingFact r m), ?_, ?_⟩
    · have hsub : subsetSumPoly (fun _ : ι => (1 : F)) r = C r - S := by
        simp [subsetSumPoly, S]
      rw [add_mul, mul_right_comm, hq, hsub]
      simp only [fallingFact_succ, fallingPoly, map_mul, map_sub, map_natCast, S]
      ring
    · rw [add_mul, mul_right_comm]
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (totalDegree_mul _ _).trans (by omega)
      · exact (totalDegree_mul _ _).trans (by
          rw [totalDegree_C, zero_add]
          exact (totalDegree_subsetSumPoly_le _ _).trans (by omega))

/-- By the Combinatorial Nullstellensatz on `{0, 1} ^ ι`,
`fallingPoly (∑ Xᵢ) m - m! * ∑_{|T|=m} (∏_{i ∈ T} Xᵢ)²` is a Boolean-axiom combination of
degree at most `2 * m`. -/
private lemma exists_boolAxiom_linComb_fallingPoly_sub_sq [Fintype ι] (m : ℕ) :
    ∃ b : ι → MvPolynomial ι F,
      (∀ i, (b i * boolAxiom i).totalDegree ≤ 2 * m) ∧
      fallingPoly (∑ i : ι, X i) m -
        C (m.factorial : F) * ∑ T ∈ Finset.univ.powersetCard m, (∏ i ∈ T, X i) ^ 2 =
        ∑ i : ι, b i * boolAxiom i := by
  classical
  let g : MvPolynomial ι F := fallingPoly (∑ i : ι, X i) m -
    C (m.factorial : F) * ∑ T ∈ Finset.univ.powersetCard m, (∏ i ∈ T, X i) ^ 2
  have hG : ∀ z : ι → F, (∀ i, z i ∈ ({0, 1} : Finset F)) → eval z g = 0 := by
    intro z hz
    let A := Finset.univ.filter fun i => z i = 1
    have hz_mem (i : ι) : z i = 0 ∨ z i = 1 := by simpa using hz i
    have hsum : ∑ i : ι, z i = (A.card : F) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => z i = 1),
        Finset.sum_congr rfl fun i hi => (mem_filter.1 hi).2, Finset.sum_const, nsmul_eq_mul,
        mul_one, Finset.sum_eq_zero fun i hi => (hz_mem i).resolve_right (mem_filter.1 hi).2,
        add_zero]
    have hfall : ∀ k, eval z (fallingPoly (∑ i : ι, X i) k) = (A.card.descFactorial k : F) := by
      intro k; induction k with
      | zero => simp [fallingPoly]
      | succ k ih =>
        rw [fallingPoly, map_mul, ih, map_sub, map_sum, eval_C]
        simp only [eval_X, hsum, Nat.descFactorial_succ]
        by_cases hk : k ≤ A.card
        · rw [Nat.cast_mul, Nat.cast_sub hk]; ring
        · simp [Nat.descFactorial_eq_zero_iff_lt.2 (by omega : A.card < k)]
    have hsq : ∑ T ∈ Finset.univ.powersetCard m, (∏ i ∈ T, z i) ^ 2 = (A.card.choose m : F) := by
      have hterm (T : Finset ι) : (∏ i ∈ T, z i) ^ 2 = if T ⊆ A then 1 else 0 := by
        by_cases hTA : T ⊆ A
        · rw [ite_eq_left hTA, Finset.prod_eq_one fun i hi => (mem_filter.1 (hTA hi)).2, one_pow]
        · obtain ⟨i, hiT, hiA⟩ := not_subset.1 hTA
          rw [ite_eq_right hTA,
            Finset.prod_eq_zero hiT ((hz_mem i).resolve_right (by simpa [A] using hiA)),
            zero_pow two_ne_zero]
      simp_rw [hterm, ← Finset.sum_filter,
        show (Finset.univ.powersetCard m).filter (· ⊆ A) = A.powersetCard m by
          ext T; simp [mem_powersetCard, and_comm],
        Finset.sum_const, nsmul_eq_mul, mul_one, card_powersetCard]
    simp only [g, map_sub, map_mul, eval_C, map_sum, map_pow, map_prod, eval_X, hfall, hsq,
      ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose, sub_self]
  obtain ⟨b, hb, hbeq⟩ := combinatorial_nullstellensatz_exists_linearCombination
    (fun _ => ({0, 1} : Finset F)) (fun _ => Finset.insert_nonempty _ _) g hG
  have hprod (i : ι) : ∏ r ∈ ({0, 1} : Finset F), (X i - C r : MvPolynomial ι F) = boolAxiom i := by
    rw [Finset.prod_pair zero_ne_one, boolAxiom, C_0, C_1, sub_zero]; ring
  simp only [hprod] at hb hbeq
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at hbeq
  have hgdeg : g.totalDegree ≤ 2 * m :=
    (totalDegree_sub _ _).trans (max_le ((totalDegree_fallingPoly_sum_X_le m).trans (by omega))
      ((totalDegree_mul _ _).trans (by
        rw [totalDegree_C, zero_add]
        refine totalDegree_finsetSum_le fun T hT => (totalDegree_pow _ _).trans ?_
        have hTdeg : (∏ i ∈ T, (X i : MvPolynomial ι F)).totalDegree ≤ T.card :=
          (totalDegree_finsetProd _ _).trans (by simp)
        rw [(mem_powersetCard.1 hT).2] at hTdeg; omega)))
  exact ⟨b, fun i => mul_comm (boolAxiom i) (b i) ▸ (hb i).trans hgdeg,
    by simpa [g, smul_eq_mul] using hbeq⟩

/-- Degree-`2j + 4` falling-factorial sum-of-squares refutation for `j < r < j + 1`. -/
private theorem refutableInDegree_two_mul_add_four_of_lt_succ [Fintype ι]
    [LinearOrder F] [IsStrictOrderedRing F] {j : ℕ} {r : F}
    (hr₁ : (j : F) < r) (hr₂ : r < (j + 1 : F)) :
    RefutableInDegree ([subsetSumPoly (fun _ : ι => (1 : F)) r] ++ boolAxioms ι F)
      (2 * j + 4) := by
  classical
  set m := j + 2
  have hneg : fallingFact r m < 0 := by
    rw [show m = (j + 1) + 1 by rfl, fallingFact_succ]
    exact mul_neg_of_pos_of_neg
      (fallingFact_pos_of_forall_lt fun t ht => by
        have htj : (t : F) ≤ (j : F) := Nat.cast_le.2 (by omega); linarith)
      (by push_cast; linarith)
  let c : F := (-fallingFact r m)⁻¹
  have hc : 0 < c := inv_pos.2 (neg_pos.2 hneg)
  obtain ⟨q, hq, hqdeg⟩ := exists_mul_subsetSumPoly_eq_fallingPoly_sub (ι := ι) r m
  obtain ⟨b, hbdeg, hb⟩ := exists_boolAxiom_linComb_fallingPoly_sub_sq (ι := ι) (F := F) m
  let mult : Option ι → MvPolynomial ι F := Option.elim' (C c * q) (fun i => C c * b i)
  let poly : Option ι → MvPolynomial ι F :=
    Option.elim' (subsetSumPoly (fun _ : ι => (1 : F)) r) boolAxiom
  let sqs : List (F × MvPolynomial ι F) :=
    (Finset.univ.powersetCard m).toList.map fun T => (c * (m.factorial : F), ∏ i ∈ T, X i)
  refine RefutableInDegree.of_sum mult poly ?_ ?_ sqs ?_ ?_ ?_
  · rintro (_ | i)
    · simp [poly]
    · exact List.mem_append_right _ (boolAxiom_mem_boolAxioms i)
  · rintro (_ | i)
    · simp only [mult, poly, Option.elim'_none, mul_assoc]
      exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; omega)
    · simp only [mult, poly, Option.elim'_some, mul_assoc]
      exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; have := hbdeg i; omega)
  · intro p hp
    obtain ⟨T, _, rfl⟩ := List.mem_map.1 hp
    exact mul_nonneg hc.le (Nat.cast_nonneg _)
  · intro p hp
    obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hp
    have hTdeg : (∏ i ∈ T, (X i : MvPolynomial ι F)).totalDegree ≤ m := by
      rw [← (mem_powersetCard.1 (Finset.mem_toList.1 hT)).2]
      exact (totalDegree_finsetProd _ _).trans (by simp)
    dsimp only; omega
  · rw [Fintype.sum_option]
    simp only [mult, poly, sqs, Option.elim'_none, Option.elim'_some, List.map_map,
      Function.comp_def, Finset.sum_map_toList, map_mul, mul_assoc, ← Finset.mul_sum, hq, ← hb]
    have hcf : C c * C (fallingFact r m) = (-1 : MvPolynomial ι F) := by
      rw [← map_mul, show c * fallingFact r m = -1 by
        have h1 : (-fallingFact r m)⁻¹ * (-fallingFact r m) = 1 :=
          inv_mul_cancel₀ (neg_ne_zero.2 hneg.ne)
        dsimp only [c]; linear_combination -h1]
      simp
    linear_combination hcf

/-- **Exact sum-of-squares degree threshold inside `(0, n)`:** over any strictly ordered field `F`,
for `j < n` and `j < r < j + 1`, letting `k = min j (n - 1 - j)`, the unit-weight `0/1` knapsack
system `X₁ + … + Xₙ = r` has a sum-of-squares refutation of degree at most `d` if and only if
`min (2 * k + 4) (n + 1) ≤ d`. The lower-bound direction is
[Grigoriev, Theorem (i) and Remark 0.8, p. 5][Grigoriev2001Knapsack]; the matching interior upper
bound (by explicit falling-factorial sums of squares with the symmetry `Xᵢ ↦ 1 - Xᵢ`, together with
Nullstellensatz completeness in degree `n + 1`) and the resulting exact characterization are
additional results proved directly here, answering the tightness question Grigoriev raises
immediately after Remark 0.8 on p. 5. -/
theorem refutableInDegree_subsetSumPoly_one_iff_of_lt_succ [Fintype ι]
    [LinearOrder F] [IsStrictOrderedRing F] {j : ℕ} (hj : j < Fintype.card ι)
    {r : F} (hr₁ : (j : F) < r) (hr₂ : r < (j + 1 : F)) {d : ℕ} :
    RefutableInDegree ([subsetSumPoly (fun _ : ι => (1 : F)) r] ++ boolAxioms ι F) d ↔
      min (2 * min j (Fintype.card ι - 1 - j) + 4) (Fintype.card ι + 1) ≤ d := by
  set n := Fintype.card ι
  set k := min j (n - 1 - j)
  constructor
  · intro h
    by_contra hd
    have hd' : d ≤ min n (2 * k + 3) := by omega
    have hk₁ : (k : F) < r := lt_of_le_of_lt (Nat.cast_le.2 (min_le_left _ _)) hr₁
    have hk₂ : r < (n : F) - (k : F) := by
      have hkn : k + j + 1 ≤ n := by omega
      have hknF : ((k + j + 1 : ℕ) : F) ≤ (n : F) := Nat.cast_le.2 hkn
      push_cast at hknF
      linarith
    exact not_refutableInDegree_subsetSumPoly_one hk₁ hk₂ hd' h
  · intro hd
    rcases le_or_gt (2 * k + 4) (n + 1) with hle | hgt
    · have h2k : 2 * k + 4 ≤ d := by omega
      rcases le_total j (n - 1 - j) with hjk | hjk
      · have hk : k = j := min_eq_left hjk
        rw [hk] at h2k
        exact (refutableInDegree_two_mul_add_four_of_lt_succ hr₁ hr₂).mono h2k
      · have hk : k = n - 1 - j := min_eq_right hjk
        have hr₁' : (k : F) < (n : F) - r := by
          have : k + j + 1 = n := by omega
          have hF : ((k + j + 1 : ℕ) : F) = (n : F) := by exact_mod_cast this
          push_cast at hF; linarith
        have hr₂' : (n : F) - r < (k + 1 : F) := by
          have : k + j + 1 = n := by omega
          have hF : ((k + j + 1 : ℕ) : F) = (n : F) := by exact_mod_cast this
          push_cast at hF; linarith
        exact (refutableInDegree_subsetSumPoly_one_sub
          (refutableInDegree_two_mul_add_four_of_lt_succ hr₁' hr₂')).mono h2k
    · have hn1 : n + 1 ≤ d := by omega
      have hnosol :
          ∀ x : ι → Bool, ¬ IsBoolSolution [subsetSumPoly (fun _ : ι => (1 : F)) r] x := by
        intro x hx
        rw [isBoolSolution_subsetSumPoly_iff] at hx
        have hsum : ∑ i : ι, (1 : F) * Cslib.BitString.bitVal F (x i) =
            ((Finset.univ.filter fun i => x i = true).card : F) := by
          simp only [one_mul, Cslib.BitString.bitVal]
          rw [Finset.sum_boole]
        rw [hsum] at hx
        set c := (Finset.univ.filter fun i => x i = true).card
        have h1 : j < c := Nat.cast_lt.1 (hx ▸ hr₁)
        have h2 : c < j + 1 := Nat.cast_lt.1 (by
          have : (c : F) < (j : F) + 1 := hx ▸ hr₂
          exact_mod_cast this)
        omega
      have hns := NS.refutableInDegree_of_forall_not_isBoolSolution (D := 1)
        (by simpa using totalDegree_subsetSumPoly_le (fun _ : ι => (1 : F)) r) hnosol
      exact (refutableInDegree_of_ns hns).mono hn1

end UpperBounds

end Cslib.Logic.PL.SOS
