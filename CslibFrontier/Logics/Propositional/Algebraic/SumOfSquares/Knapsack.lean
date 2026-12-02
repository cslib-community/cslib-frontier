/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.SubsetSum
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Basic
import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.CNF
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
  field `F`, generalizing the source's `ℝ`.
* Positivstellensatz refutations with the explicit `0/1` box inequalities `Xᵢ ≥ 0`, `1 - Xᵢ ≥ 0`
  (`Cslib.Logic.PL.SOS.Psatz`) and part (ii) (dynamic Positivstellensatz calculus `PC_>`) are not
  formalized here.

## Main definitions

* `Cslib.Logic.PL.SOS.knapsackPseudoExpectation`: Grigoriev's permutation-symmetric
  pseudo-expectation of degree `d ≤ min n (2 * k + 3)` for `k < r < n - k`.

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

/-- Binomial inversion of forward differences:
`∑_{j=0}^c C(c, j) ∑_{l=0}^j (-1)^l C(j, l) g(a - j + l) = g(a - c)` for `c ≤ a`. -/
private lemma binomial_inv_forward_diff (g : ℕ → F) (a c : ℕ) (hc : c ≤ a) :
    ∑ j ∈ range (c + 1), (Nat.choose c j : F) *
        (∑ l ∈ range (j + 1), (-1 : F) ^ l * (Nat.choose j l : F) * g (a - j + l)) =
      g (a - c) := by
  -- Reindex each inner sum by `u = j - l` (`l = j - u`, `a - j + l = a - u`).
  have hinner (j : ℕ) (hj : j ≤ c) :
      ∑ l ∈ range (j + 1), (-1 : F) ^ l * (Nat.choose j l : F) * g (a - j + l) =
        ∑ u ∈ range (c + 1),
          if u ≤ j then (-1 : F) ^ (j - u) * (Nat.choose j u : F) * g (a - u) else 0 := by
    rw [← Finset.sum_filter, show (range (c + 1)).filter (· ≤ j) = range (j + 1) by
      ext u; simp only [mem_filter, mem_range]; omega]
    rw [← Finset.sum_range_reflect (fun u => (-1 : F) ^ (j - u) * (Nat.choose j u : F) * g (a - u))
      (j + 1)]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hlj : l ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hl)
    have h1 : j + 1 - 1 - l = j - l := by omega
    have h2 : j - (j - l) = l := by omega
    have h3 : a - (j - l) = a - j + l := by omega
    rw [h1, h2, h3, Nat.choose_symm hlj]
  calc
    ∑ j ∈ range (c + 1), (Nat.choose c j : F) *
        (∑ l ∈ range (j + 1), (-1 : F) ^ l * (Nat.choose j l : F) * g (a - j + l))
      = ∑ j ∈ range (c + 1), ∑ u ∈ range (c + 1),
          if u ≤ j then
            (Nat.choose c j : F) * ((-1 : F) ^ (j - u) * (Nat.choose j u : F) * g (a - u))
          else 0 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hinner j (Nat.lt_succ_iff.1 (mem_range.1 hj)), Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    _ = ∑ u ∈ range (c + 1),
          (∑ j ∈ range (c + 1),
            if u ≤ j then (Nat.choose c j : F) * (Nat.choose j u : F) * (-1 : F) ^ (j - u) else 0) *
          g (a - u) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    _ = ∑ u ∈ range (c + 1), (if u = c then (1 : F) else 0) * g (a - u) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        congr 1
        have huc : u ≤ c := Nat.lt_succ_iff.1 (mem_range.1 hu)
        rw [← Finset.sum_filter]
        have hbij :
            ∑ j ∈ (range (c + 1)).filter (u ≤ ·),
                (Nat.choose c j : F) * (Nat.choose j u : F) * (-1 : F) ^ (j - u) =
              (Nat.choose c u : F) *
                ∑ m ∈ range (c - u + 1), (Nat.choose (c - u) m : F) * (-1 : F) ^ m := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun j _ => j - u) ?_ ?_ ?_ ?_
          · intro j hj
            simp only [mem_filter, mem_range] at hj ⊢; omega
          · intro j₁ hj₁ j₂ hj₂ h
            simp only [mem_filter, mem_range] at hj₁ hj₂; omega
          · intro m hm
            refine ⟨u + m, ?_, by omega⟩
            simp only [mem_filter, mem_range] at hm ⊢; omega
          · intro j hj
            simp only [mem_filter, mem_range] at hj
            have hmul : Nat.choose c j * Nat.choose j u =
                Nat.choose c u * Nat.choose (c - u) (j - u) :=
              Nat.choose_mul (by omega)
            rw [← Nat.cast_mul, hmul, Nat.cast_mul]
            ring
        rw [hbij]
        by_cases h : u = c
        · subst h; simp
        · rw [ite_eq_right h]
          have hpos : 0 < c - u := by omega
          have halt :
              ∑ m ∈ range (c - u + 1), (Nat.choose (c - u) m : F) * (-1 : F) ^ m =
                ((-1 : F) + (1 : F)) ^ (c - u) := by
            rw [add_pow]
            refine Finset.sum_congr rfl fun m _ => by rw [one_pow, mul_one, mul_comm]
          rw [halt, neg_add_cancel, zero_pow hpos.ne', mul_zero]
    _ = g (a - c) := by
        simp [Finset.sum_ite_eq']

end FallingFact

section LinearFunctional

variable {ι F : Type*} [Field F]

private lemma support_card_le_degree (m : ι →₀ ℕ) : m.support.card ≤ m.degree := by
  change m.support.card ≤ ∑ i ∈ m.support, m i
  calc
    m.support.card = ∑ _i ∈ m.support, 1 := by simp
    _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i hi =>
        Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi))

variable [Fintype ι] [DecidableEq ι]

/-- Grigoriev's permutation-symmetric linear functional on `MvPolynomial ι F`: each monomial
`X^m` is reduced modulo `Xᵢ² - Xᵢ = 0` to its support `m.support` and mapped to
`knapsackMoment (Fintype.card ι) r #m.support`. -/
private noncomputable def knapsackLinearMap (r : F) : MvPolynomial ι F →ₗ[F] F where
  toFun p := ∑ m ∈ p.support, p.coeff m * knapsackMoment (Fintype.card ι) r m.support.card
  map_add' p q := by
    let U := p.support ∪ q.support
    have hsub (f : MvPolynomial ι F) (hf : f.support ⊆ U) :
        ∑ m ∈ f.support, f.coeff m * knapsackMoment (Fintype.card ι) r m.support.card =
          ∑ m ∈ U, f.coeff m * knapsackMoment (Fintype.card ι) r m.support.card :=
      Finset.sum_subset hf fun m _ hm => by
        rw [notMem_support_iff.1 hm, zero_mul]
    rw [hsub (p + q) support_add, hsub p subset_union_left, hsub q subset_union_right,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by
      have hadd : (p + q).coeff m = p.coeff m + q.coeff m := by
        simp [AddMonoidAlgebra.coeff_add]
      rw [hadd, add_mul]
  map_smul' c p := by
    simp only [RingHom.id_apply, smul_eq_mul]
    have hsmul (m : ι →₀ ℕ) : (c • p).coeff m = c * p.coeff m := by
      simp [AddMonoidAlgebra.coeff_smul]
    have hsub : (c • p).support ⊆ p.support := fun m hm => by
      rw [mem_support_iff, hsmul] at hm
      exact mem_support_iff.2 (right_ne_zero_of_mul hm)
    rw [Finset.sum_subset hsub (fun m _ hm => by
      rw [notMem_support_iff.1 hm, zero_mul]), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by rw [hsmul, mul_assoc]

private lemma knapsackLinearMap_monomial (r : F) (m : ι →₀ ℕ) (c : F) :
    knapsackLinearMap r (monomial m c) = c * knapsackMoment (Fintype.card ι) r m.support.card := by
  by_cases hc : c = 0
  · subst hc; simp [knapsackLinearMap]
  · simp [knapsackLinearMap, hc]

private lemma knapsackLinearMap_one (r : F) : knapsackLinearMap (ι := ι) r 1 = 1 := by
  rw [← C_1, ← monomial_zero', knapsackLinearMap_monomial]
  simp [knapsackMoment_zero]

private lemma knapsackLinearMap_mul_boolAxiom (r : F) (q : MvPolynomial ι F) (i : ι) :
    knapsackLinearMap r (q * boolAxiom i) = 0 := by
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
  rw [h1, h2, knapsackMoment_succ r, Nat.cast_sub (le_of_lt hm)]
  have hne : (Fintype.card ι : F) - (m.support.card : F) ≠ 0 :=
    sub_ne_zero.2 (Nat.cast_lt.2 hm).ne'
  field_simp [hne]
  ring

omit [DecidableEq ι] in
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
private noncomputable def knapsackBilin [Fintype ι] [DecidableEq ι] (r : F)
    (f g : Finset ι → F) : F :=
  ∑ S : Finset ι, ∑ T : Finset ι, f S * g T * knapsackMoment (Fintype.card ι) r (S ∪ T).card

private lemma knapsackBilin_add_left [Fintype ι] [DecidableEq ι] (r : F)
    (f₁ f₂ g : Finset ι → F) :
    knapsackBilin r (f₁ + f₂) g = knapsackBilin r f₁ g + knapsackBilin r f₂ g := by
  simp only [knapsackBilin, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma knapsackBilin_add_right [Fintype ι] [DecidableEq ι] (r : F)
    (f g₁ g₂ : Finset ι → F) :
    knapsackBilin r f (g₁ + g₂) = knapsackBilin r f g₁ + knapsackBilin r f g₂ := by
  simp only [knapsackBilin, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

private lemma knapsackBilin_sum_left [Fintype ι] [DecidableEq ι] {α : Type*} (s : Finset α)
    (r : F) (f : α → Finset ι → F) (g : Finset ι → F) :
    knapsackBilin r (∑ a ∈ s, f a) g = ∑ a ∈ s, knapsackBilin r (f a) g := by
  classical
  induction s using Finset.induction with
  | empty => simp [knapsackBilin]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, knapsackBilin_add_left, ih, Finset.sum_insert ha]

private lemma knapsackBilin_sum_right [Fintype ι] [DecidableEq ι] {α : Type*} (s : Finset α)
    (r : F) (f : Finset ι → F) (g : α → Finset ι → F) :
    knapsackBilin r f (∑ a ∈ s, g a) = ∑ a ∈ s, knapsackBilin r f (g a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [knapsackBilin]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, knapsackBilin_add_right, ih, Finset.sum_insert ha]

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
        simp only [knapsackBilin, mlCoeff]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]

/-- Johnson raising operator on coefficient functions `Finset ι → F`:
`(upOp g) S = ∑ i ∈ S, g (S.erase i)`. -/
private def upOp [DecidableEq ι] (g : Finset ι → F) (S : Finset ι) : F :=
  ∑ i ∈ S, g (S.erase i)

/-- Johnson lowering operator on coefficient functions `Finset ι → F`:
`(downOp g) S = ∑ i ∉ S, g (insert i S)`. -/
private def downOp [Fintype ι] [DecidableEq ι] (g : Finset ι → F) (S : Finset ι) : F :=
  ∑ i ∈ Finset.univ \ S, g (insert i S)

/-- Action of multiplication by `∑ i, X i` on multilinear coefficients:
`(mulSumX g) S = |S| * g S + upOp g S`. -/
private def mulSumX [DecidableEq ι] (g : Finset ι → F) (S : Finset ι) : F :=
  (S.card : F) * g S + upOp g S

private lemma upOp_smul [DecidableEq ι] (c : F) (g : Finset ι → F) :
    upOp (c • g) = c • upOp g := by
  ext S; simp [upOp, Finset.mul_sum]

private lemma upOp_zero [DecidableEq ι] : upOp (ι := ι) (F := F) 0 = 0 := by
  ext S; simp [upOp]

private lemma upOp_sum [DecidableEq ι] {α : Type*} (s : Finset α) (f : α → Finset ι → F) :
    upOp (∑ a ∈ s, f a) = ∑ a ∈ s, upOp (f a) := by
  ext S; simp only [upOp, Finset.sum_apply]; exact Finset.sum_comm

private lemma downOp_sub [Fintype ι] [DecidableEq ι] (f g : Finset ι → F) :
    downOp (f - g) = downOp f - downOp g := by
  ext S; simp [downOp, Finset.sum_sub_distrib]

private lemma downOp_smul [Fintype ι] [DecidableEq ι] (c : F) (g : Finset ι → F) :
    downOp (c • g) = c • downOp g := by
  ext S; simp only [downOp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

private lemma downOp_sum [Fintype ι] [DecidableEq ι] {α : Type*} (s : Finset α)
    (f : α → Finset ι → F) :
    downOp (∑ a ∈ s, f a) = ∑ a ∈ s, downOp (f a) := by
  ext S; simp only [downOp, Finset.sum_apply]; exact Finset.sum_comm

private lemma mulSumX_sub [DecidableEq ι] (f g : Finset ι → F) :
    mulSumX (f - g) = mulSumX f - mulSumX g := by
  ext S
  simp only [mulSumX, upOp, Pi.sub_apply, Finset.sum_sub_distrib]
  ring

private lemma mulSumX_zero [DecidableEq ι] : mulSumX (ι := ι) (F := F) 0 = 0 := by
  ext S; simp [mulSumX, upOp]

/-- The knapsack relation `r • g - mulSumX g` is left-orthogonal to `h` whenever every pair of
supports `(S, T)` satisfies `|S ∪ T| < n`. -/
private lemma knapsackBilin_sub_mulSumX_left [Fintype ι] [DecidableEq ι]
    [LinearOrder F] [IsStrictOrderedRing F] (r : F) (g h : Finset ι → F)
    (hdeg : ∀ S T : Finset ι, g S ≠ 0 → h T ≠ 0 → (S ∪ T).card < Fintype.card ι) :
    knapsackBilin r (r • g - mulSumX g) h = 0 := by
  -- Rewrite `∑_S (upOp g S) * M(|S ∪ T|)` by changing variables `S = insert i U` (`i ∉ U`).
  have hup (T : Finset ι) :
      ∑ S : Finset ι, upOp g S * knapsackMoment (Fintype.card ι) r (S ∪ T).card =
        ∑ U : Finset ι, g U *
          ∑ i ∈ Finset.univ \ U,
            knapsackMoment (Fintype.card ι) r (insert i U ∪ T).card := by
    simp only [upOp, Finset.sum_mul]
    calc
      ∑ S : Finset ι, ∑ i ∈ S, g (S.erase i) * knapsackMoment (Fintype.card ι) r (S ∪ T).card
        = ∑ S : Finset ι, ∑ i : ι,
            if i ∈ S then g (S.erase i) * knapsackMoment (Fintype.card ι) r (S ∪ T).card else 0 :=
          Finset.sum_congr rfl fun S _ => by rw [← Finset.sum_filter]; simp
      _ = ∑ i : ι, ∑ S ∈ Finset.univ.filter (i ∈ ·),
            g (S.erase i) * knapsackMoment (Fintype.card ι) r (S ∪ T).card := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
      _ = ∑ i : ι, ∑ U ∈ Finset.univ.filter (i ∉ ·),
            g U * knapsackMoment (Fintype.card ι) r (insert i U ∪ T).card := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_bij (fun S _ => S.erase i) ?_ ?_ ?_ ?_
          · intro S hS; simp [mem_filter] at hS ⊢
          · intro S₁ hS₁ S₂ hS₂ h
            rw [← insert_erase (mem_filter.1 hS₁).2, ← insert_erase (mem_filter.1 hS₂).2, h]
          · intro U hU
            refine ⟨insert i U, by simp, erase_insert (mem_filter.1 hU).2⟩
          · intro S hS; rw [insert_erase (mem_filter.1 hS).2]
      _ = ∑ i : ι, ∑ U : Finset ι,
            if i ∉ U then g U * knapsackMoment (Fintype.card ι) r (insert i U ∪ T).card else 0 :=
          Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
      _ = ∑ U : Finset ι, g U *
            ∑ i ∈ Finset.univ \ U, knapsackMoment (Fintype.card ι) r (insert i U ∪ T).card := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun U _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          have hfil : Finset.univ.filter (fun i : ι => i ∉ U) = Finset.univ \ U := by ext; simp
          rw [hfil]
  rw [knapsackBilin, Finset.sum_comm]
  refine Finset.sum_eq_zero fun T _ => ?_
  by_cases hT : h T = 0
  · simp [hT]
  have hfactor :
      ∑ S : Finset ι, (r • g - mulSumX g) S * h T *
          knapsackMoment (Fintype.card ι) r (S ∪ T).card =
        h T * (∑ S : Finset ι, (r - (S.card : F)) * g S *
            knapsackMoment (Fintype.card ι) r (S ∪ T).card -
          ∑ S : Finset ι, upOp g S * knapsackMoment (Fintype.card ι) r (S ∪ T).card) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulSumX]
    ring
  rw [hfactor, hup T, ← Finset.sum_sub_distrib]
  suffices hzero :
      ∑ U : Finset ι,
          ((r - (U.card : F)) * g U * knapsackMoment (Fintype.card ι) r (U ∪ T).card -
            g U * ∑ i ∈ Finset.univ \ U,
              knapsackMoment (Fintype.card ι) r (insert i U ∪ T).card) = 0 by
    rw [hzero, mul_zero]
  refine Finset.sum_eq_zero fun U _ => ?_
  by_cases hU : g U = 0
  · simp [hU]
  have hlt : (U ∪ T).card < Fintype.card ι := hdeg U T hU hT
  -- Split `univ \ U` into `T \ U` (where `insert i U ∪ T = U ∪ T`) and `univ \ (U ∪ T)`
  -- (where `insert i U ∪ T = insert i (U ∪ T)` has cardinality `(U ∪ T).card + 1`).
  have hsplit :
      ∑ i ∈ Finset.univ \ U, knapsackMoment (Fintype.card ι) r (insert i U ∪ T).card =
        ((T \ U).card : F) * knapsackMoment (Fintype.card ι) r (U ∪ T).card +
          ((Fintype.card ι - (U ∪ T).card : ℕ) : F) *
            knapsackMoment (Fintype.card ι) r ((U ∪ T).card + 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ \ U) (· ∈ T)]
    have hf1 : (Finset.univ \ U).filter (· ∈ T) = T \ U := by ext i; simp [and_comm]
    have hf2 : (Finset.univ \ U).filter (· ∉ T) = Finset.univ \ (U ∪ T) := by
      ext i; simp [not_or]
    rw [hf1, hf2]
    have hs1 :
        ∑ i ∈ T \ U, knapsackMoment (Fintype.card ι) r (insert i U ∪ T).card =
          ((T \ U).card : F) * knapsackMoment (Fintype.card ι) r (U ∪ T).card := by
      have : ∀ i ∈ T \ U, insert i U ∪ T = U ∪ T := fun i hi => by
        rw [insert_union, insert_eq_of_mem (mem_union_right U (mem_sdiff.1 hi).1)]
      rw [Finset.sum_congr rfl fun i hi => by rw [this i hi], Finset.sum_const, nsmul_eq_mul]
    have hs2 :
        ∑ i ∈ Finset.univ \ (U ∪ T), knapsackMoment (Fintype.card ι) r (insert i U ∪ T).card =
          ((Fintype.card ι - (U ∪ T).card : ℕ) : F) *
            knapsackMoment (Fintype.card ι) r ((U ∪ T).card + 1) := by
      have : ∀ i ∈ Finset.univ \ (U ∪ T), (insert i U ∪ T).card = (U ∪ T).card + 1 := fun i hi => by
        rw [insert_union, card_insert_of_notMem (mem_sdiff.1 hi).2]
      rw [Finset.sum_congr rfl fun i hi => by rw [this i hi], Finset.sum_const, nsmul_eq_mul,
        card_sdiff_of_subset (subset_univ _), card_univ]
    rw [hs1, hs2]
  have hcard : U.card + (T \ U).card = (U ∪ T).card := by
    rw [← card_union_of_disjoint disjoint_sdiff_self_right, union_sdiff_self_eq_union]
  have hcardF : (U.card : F) + ((T \ U).card : F) = ((U ∪ T).card : F) := by
    exact_mod_cast hcard
  rw [hsplit, knapsackMoment_succ r, Nat.cast_sub (le_of_lt hlt)]
  have hne : (Fintype.card ι : F) - ((U ∪ T).card : F) ≠ 0 :=
    sub_ne_zero.2 (Nat.cast_lt.2 hlt).ne'
  field_simp [hne]
  rw [← hcardF]
  ring

private lemma knapsackBilin_comm [Fintype ι] [DecidableEq ι] (r : F) (f g : Finset ι → F) :
    knapsackBilin r f g = knapsackBilin r g f := by
  rw [knapsackBilin, Finset.sum_comm]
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
    simp only [downOp, upOp]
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
    simp only [upOp, downOp]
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

private lemma isHomog_iterate_upOp [DecidableEq ι] {t : ℕ} {h : Finset ι → F} (hh : IsHomog t h) :
    ∀ a : ℕ, IsHomog (t + a) (upOp^[a] h)
  | 0 => hh
  | a + 1 => by
    rw [Function.iterate_succ_apply', ← Nat.add_assoc]
    exact isHomog_upOp (isHomog_iterate_upOp hh a)

/-- Eigenvalue of `downOp ∘ upOp` on `upOp^[a] h` for a harmonic `h` of degree `t`. -/
private lemma downOp_upOp_iterate_harmonic [Fintype ι] [DecidableEq ι]
    {t : ℕ} {h : Finset ι → F} (hh : IsHarmonic t h) :
    ∀ a : ℕ,
      downOp (upOp^[a + 1] h) =
        (((a + 1 : ℕ) : F) * ((Fintype.card ι : F) - 2 * (t : F) - (a : F))) • upOp^[a] h
  | 0 => by
    ext S
    have hcomm := downOp_upOp_sub_upOp_downOp h S
    rw [hh.2, upOp_zero, Pi.zero_apply, sub_zero] at hcomm
    change downOp (upOp h) S = _
    simp only [Function.iterate_zero, id_eq, Pi.smul_apply, smul_eq_mul]
    by_cases hS : S.card = t
    · rw [hcomm, hS]; push_cast; ring
    · rw [hcomm, hh.1 S hS]; ring
  | a + 1 => by
    ext S
    have hcomm := downOp_upOp_sub_upOp_downOp (upOp^[a + 1] h) S
    have ih := downOp_upOp_iterate_harmonic hh a
    have hhom := isHomog_iterate_upOp hh.1 (a + 1)
    rw [Function.iterate_succ_apply' upOp (a + 1)]
    have hval : downOp (upOp (upOp^[a + 1] h)) S =
        upOp (downOp (upOp^[a + 1] h)) S +
          ((Fintype.card ι : F) - 2 * (S.card : F)) * (upOp^[a + 1] h) S := by
      linear_combination hcomm
    rw [hval, ih, upOp_smul]
    simp only [Pi.smul_apply, smul_eq_mul, ← Function.iterate_succ_apply' upOp a]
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
        g = ∑ t ∈ range (m + 1), upOp^[m - t] (H t)
  | 0, _, g, hg => by
    refine ⟨fun _ => g, fun t ht => ?_, by simp⟩
    have ht0 : t = 0 := by omega
    subst ht0
    refine ⟨hg, ?_⟩
    ext S
    refine Finset.sum_eq_zero fun i hi => hg _ ?_
    rw [card_insert_of_notMem (mem_sdiff.1 hi).2]
    omega
  | m + 1, hm, g, hg => by
    obtain ⟨H', hH', hdown⟩ :=
      exists_homog_harmonic_decomp m (by omega) (downOp g) (isHomog_downOp hg)
    let coeff (t : ℕ) : F :=
      (((m - t + 1 : ℕ) : F) * ((Fintype.card ι : F) - 2 * (t : F) - ((m - t : ℕ) : F)))⁻¹
    let u : Finset ι → F :=
      ∑ t ∈ range (m + 1), coeff t • upOp^[m - t] (H' t)
    have hcoeff_ne (t : ℕ) (ht : t ≤ m) :
        (((m - t + 1 : ℕ) : F) *
          ((Fintype.card ι : F) - 2 * (t : F) - ((m - t : ℕ) : F))) ≠ 0 := by
      apply mul_ne_zero
      · exact Nat.cast_ne_zero.2 (by omega)
      · have hlt : 2 * t + (m - t) < Fintype.card ι := by omega
        have hltF : ((2 * t + (m - t) : ℕ) : F) < (Fintype.card ι : F) := Nat.cast_lt.2 hlt
        push_cast at hltF
        linarith
    have hdu : downOp (upOp u) = downOp g := by
      rw [hdown, upOp_sum, downOp_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htm : t ≤ m := Nat.lt_succ_iff.1 (mem_range.1 ht)
      rw [upOp_smul, downOp_smul, ← Function.iterate_succ_apply' upOp (m - t),
        downOp_upOp_iterate_harmonic (hH' t htm) (m - t), smul_smul,
        inv_mul_cancel₀ (hcoeff_ne t htm), one_smul]
    have hu_hom : IsHomog m u := by
      refine isHomog_sum _ _ fun t ht => ?_
      have htm : t ≤ m := Nat.lt_succ_iff.1 (mem_range.1 ht)
      have := isHomog_iterate_upOp (hH' t htm).1 (m - t)
      rw [show t + (m - t) = m by omega] at this
      exact isHomog_smul _ this
    let htop : Finset ι → F := g - upOp u
    have htop_harm : IsHarmonic (m + 1) htop :=
      ⟨isHomog_sub hg (isHomog_upOp hu_hom), by rw [downOp_sub, hdu, sub_self]⟩
    refine ⟨fun t => if t = m + 1 then htop else coeff t • H' t, fun t ht => ?_, ?_⟩
    · by_cases htm : t = m + 1
      · subst htm; simpa using htop_harm
      · simp only [htm, ↓reduceIte]
        have htm' : t ≤ m := by omega
        exact ⟨isHomog_smul _ (hH' t htm').1, by rw [downOp_smul, (hH' t htm').2, smul_zero]⟩
    · rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Function.iterate_zero, id_eq, ↓reduceIte]
      have htail :
          ∑ t ∈ range (m + 1),
              upOp^[m + 1 - t] (if t = m + 1 then htop else coeff t • H' t) = upOp u := by
        rw [upOp_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have htm : t ≤ m := Nat.lt_succ_iff.1 (mem_range.1 ht)
        rw [ite_eq_right (by omega : t ≠ m + 1), show m + 1 - t = (m - t) + 1 by omega,
          Function.iterate_succ_apply', upOp_smul]
        generalize m - t = k
        induction k with
        | zero => simp [upOp_smul]
        | succ k ih => rw [Function.iterate_succ_apply', ih, upOp_smul,
            Function.iterate_succ_apply']
      rw [htail]
      simp [htop]

/-- Every homogeneous function `g` of degree `m + 1` with `2 * (m + 1) ≤ n` splits as
`g = h + upOp u` with `h` harmonic of degree `m + 1` and `u` homogeneous of degree `m`. -/
private lemma exists_harmonic_add_upOp [Fintype ι] [DecidableEq ι]
    [LinearOrder F] [IsStrictOrderedRing F] {m : ℕ} (hm : 2 * (m + 1) ≤ Fintype.card ι)
    {g : Finset ι → F} (hg : IsHomog (m + 1) g) :
    ∃ h u : Finset ι → F, IsHarmonic (m + 1) h ∧ IsHomog m u ∧ g = h + upOp u := by
  obtain ⟨H, hH, hsum⟩ := exists_homog_harmonic_decomp (m + 1) hm g hg
  refine ⟨H (m + 1), ∑ t ∈ range (m + 1), upOp^[m - t] (H t), hH (m + 1) le_rfl, ?_, ?_⟩
  · refine isHomog_sum _ _ fun t ht => ?_
    have htm : t ≤ m := Nat.lt_succ_iff.1 (mem_range.1 ht)
    have := isHomog_iterate_upOp (hH t (by omega)).1 (m - t)
    rwa [show t + (m - t) = m by omega] at this
  · rw [hsum, Finset.sum_range_succ, Nat.sub_self, Function.iterate_zero, id_eq, add_comm, upOp_sum]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    have htm : t ≤ m := Nat.lt_succ_iff.1 (mem_range.1 ht)
    rw [show m + 1 - t = (m - t) + 1 by omega, Function.iterate_succ_apply']

/-- For homogeneous `u` of degree `m`, `upOp u = (r - m) • u - (r • u - mulSumX u)`. -/
private lemma upOp_eq_sub_knapsack_rel [DecidableEq ι] (r : F) {m : ℕ} {u : Finset ι → F}
    (hu : IsHomog m u) :
    upOp u = (r - (m : F)) • u - (r • u - mulSumX u) := by
  ext S
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulSumX]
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
    simp [mulSumX_zero]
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
      rw [hsum_low, smul_sub, mulSumX_sub, hf_split, hgoal, hg_eq]
      ext S; simp; ring

/-- For a harmonic function `h` of degree `t`, its sum over all degree-`t` supersets of any
strictly smaller set `U` vanishes. -/
private lemma harmonic_subset_sum_zero [Fintype ι] [DecidableEq ι]
    [LinearOrder F] [IsStrictOrderedRing F] {t : ℕ} {h : Finset ι → F} (hh : IsHarmonic t h) :
    ∀ k : ℕ, ∀ U : Finset ι, U.card + k + 1 = t →
      ∑ T ∈ Finset.univ with U ⊆ T ∧ T.card = t, h T = 0
  | 0, U, hU => by
    have hdown := congrFun hh.2 U
    rw [Pi.zero_apply] at hdown
    rw [← hdown, downOp]
    symm
    refine Finset.sum_bij (fun i _ => insert i U) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨subset_insert _ _, by rw [card_insert_of_notMem (mem_sdiff.1 hi).2]; omega⟩
    · intro i₁ hi₁ i₂ hi₂ h
      have h1 : i₁ ∉ U := (mem_sdiff.1 hi₁).2
      have : i₁ ∈ insert i₂ U := h ▸ mem_insert_self i₁ U
      exact (mem_insert.1 this).resolve_right h1
    · intro T hT
      simp only [mem_filter, mem_univ, true_and] at hT
      have hdiff : (T \ U).card = 1 := by rw [card_sdiff_of_subset hT.1]; omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hdiff
      have hiT : i ∈ T \ U := hi ▸ mem_singleton_self i
      refine ⟨i, mem_sdiff.2 ⟨mem_univ i, (mem_sdiff.1 hiT).2⟩, ?_⟩
      rw [← union_sdiff_of_subset hT.1, hi, union_comm, singleton_union]
    · intro _ _; rfl
  | k + 1, U, hU => by
    -- Sum over `i ∉ U` of the IH for `insert i U` equals `(k + 2) * ∑_{T ⊇ U, |T|=t} h T`.
    have h0 :
        ∑ i ∈ Finset.univ \ U,
          ∑ T ∈ Finset.univ with insert i U ⊆ T ∧ T.card = t, h T = 0 :=
      Finset.sum_eq_zero fun i hi =>
        harmonic_subset_sum_zero hh k (insert i U) (by
          rw [card_insert_of_notMem (mem_sdiff.1 hi).2]; omega)
    have hswap :
        ∑ i ∈ Finset.univ \ U,
          ∑ T ∈ Finset.univ with insert i U ⊆ T ∧ T.card = t, h T =
        (((k + 2 : ℕ) : F)) * ∑ T ∈ Finset.univ with U ⊆ T ∧ T.card = t, h T := by
      calc
        ∑ i ∈ Finset.univ \ U, ∑ T ∈ Finset.univ with insert i U ⊆ T ∧ T.card = t, h T
          = ∑ i ∈ Finset.univ \ U, ∑ T : Finset ι,
              if U ⊆ T ∧ T.card = t ∧ i ∈ T then h T else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun T _ => ?_
            simp only [insert_subset_iff]
            by_cases h1 : U ⊆ T <;> by_cases h2 : T.card = t <;> by_cases h3 : i ∈ T <;>
              simp [h1, h2, h3]
        _ = ∑ T : Finset ι,
              if U ⊆ T ∧ T.card = t then ((T \ U).card : F) * h T else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun T _ => ?_
            by_cases hT : U ⊆ T ∧ T.card = t
            · simp only [hT, true_and, ↓reduceIte, ← Finset.sum_filter]
              have hf : (Finset.univ \ U).filter (· ∈ T) = T \ U := by ext i; simp [and_comm]
              rw [hf, Finset.sum_const, nsmul_eq_mul]
            · rw [ite_eq_right hT]
              exact Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hT ⟨h.1, h.2.1⟩
        _ = (((k + 2 : ℕ) : F)) * ∑ T ∈ Finset.univ with U ⊆ T ∧ T.card = t, h T := by
            rw [Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun T _ => ?_
            by_cases hT : U ⊆ T ∧ T.card = t
            · rw [ite_eq_left hT, ite_eq_left hT, card_sdiff_of_subset hT.1, hT.2,
                show t - U.card = k + 2 by omega]
            · simp [hT]
    rw [hswap] at h0
    exact (mul_eq_zero.1 h0).resolve_left (Nat.cast_ne_zero.2 (by omega))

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
  let w (j : ℕ) : F :=
    ∑ l ∈ range (j + 1), (-1 : F) ^ l * (Nat.choose j l : F) *
      knapsackMoment (Fintype.card ι) r (t₁ + t₂ - j + l)
  have hmoment (S T : Finset ι) (hS : S.card = t₁) (hT : T.card = t₂) :
      knapsackMoment (Fintype.card ι) r (S ∪ T).card = ∑ U ∈ (S ∩ T).powerset, w U.card := by
    have hcard_union : (S ∪ T).card = t₁ + t₂ - (S ∩ T).card := by
      have := card_union_add_card_inter S T
      omega
    have hinter_le : (S ∩ T).card ≤ t₁ + t₂ := by
      have := card_le_card (inter_subset_left (s₁ := S) (s₂ := T))
      omega
    rw [hcard_union, ← binomial_inv_forward_diff (knapsackMoment (Fintype.card ι) r) (t₁ + t₂)
      (S ∩ T).card hinter_le]
    symm
    rw [← Finset.sum_fiberwise_of_maps_to (t := range ((S ∩ T).card + 1)) (g := Finset.card)
      (fun U hU => mem_range.2 (Nat.lt_succ_of_le (card_le_card (mem_powerset.1 hU))))]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfil : ((S ∩ T).powerset.filter fun U => U.card = j) = (S ∩ T).powersetCard j := by
      ext U; simp [mem_powersetCard, mem_powerset]
    rw [hfil, Finset.sum_congr rfl fun U hU => by rw [(mem_powersetCard.1 hU).2],
      Finset.sum_const, nsmul_eq_mul, card_powersetCard]
  -- Restrict bilinear form to `|S| = t₁`, `|T| = t₂`, expand `M(|S ∪ T|)` via `w`, and swap sums.
  have hbilin :
      knapsackBilin r g h =
        ∑ U : Finset ι, w U.card *
          ((∑ S ∈ Finset.univ with U ⊆ S ∧ S.card = t₁, g S) *
            ∑ T ∈ Finset.univ with U ⊆ T ∧ T.card = t₂, h T) := by
    calc
      knapsackBilin r g h
        = ∑ S ∈ Finset.univ with S.card = t₁, ∑ T ∈ Finset.univ with T.card = t₂,
            g S * h T * ∑ U ∈ (S ∩ T).powerset, w U.card := by
          rw [knapsackBilin, Finset.sum_filter]
          refine Finset.sum_congr rfl fun S _ => ?_
          by_cases hS : S.card = t₁
          · rw [ite_eq_left hS, Finset.sum_filter]
            refine Finset.sum_congr rfl fun T _ => ?_
            by_cases hT : T.card = t₂
            · rw [ite_eq_left hT, hmoment S T hS hT]
            · rw [ite_eq_right hT, hh.1 T hT, mul_zero, zero_mul]
          · rw [ite_eq_right hS]
            exact Finset.sum_eq_zero fun T _ => by rw [hg.1 S hS, zero_mul, zero_mul]
      _ = ∑ S : Finset ι, ∑ T : Finset ι, ∑ U : Finset ι,
            if (U ⊆ S ∧ S.card = t₁) ∧ (U ⊆ T ∧ T.card = t₂) then
              w U.card * (g S * h T)
            else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun S _ => ?_
          by_cases hS : S.card = t₁
          · rw [ite_eq_left hS, Finset.sum_filter]
            refine Finset.sum_congr rfl fun T _ => ?_
            by_cases hT : T.card = t₂
            · rw [ite_eq_left hT, Finset.mul_sum]
              have hfil : Finset.univ.filter (fun U : Finset ι => U ⊆ S ∧ U ⊆ T) =
                  (S ∩ T).powerset := by ext U; simp [subset_inter_iff]
              rw [← hfil, Finset.sum_filter]
              refine Finset.sum_congr rfl fun U _ => ?_
              by_cases hU : U ⊆ S ∧ U ⊆ T
              · simp [hS, hT, hU.1, hU.2, mul_comm]
              · simp only [hS, hT, and_true]
                rw [ite_eq_right hU, ite_eq_right hU]
            · simp [hT]
          · simp [hS]
      _ = ∑ U : Finset ι, w U.card *
            ((∑ S ∈ Finset.univ with U ⊆ S ∧ S.card = t₁, g S) *
              ∑ T ∈ Finset.univ with U ⊆ T ∧ T.card = t₂, h T) := by
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext T
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun U _ => ?_
          rw [Finset.sum_comm]
          simp only [Finset.sum_filter]
          conv_rhs =>
            arg 2
            rw [Finset.sum_mul]
          conv_rhs => rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => ?_
          conv_rhs =>
            arg 2
            rw [Finset.mul_sum]
          conv_rhs => rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T _ => ?_
          by_cases h1 : U ⊆ S ∧ S.card = t₁ <;> by_cases h2 : U ⊆ T ∧ T.card = t₂ <;>
            simp [h1, h2]
  rw [hbilin]
  -- Every term `U` with `U.card ≠ t₁` or `U.card ≠ t₂` vanishes!
  have hterm_zero (U : Finset ι) (hU : U.card ≠ t₁ ∨ U.card ≠ t₂) :
      w U.card * ((∑ S ∈ Finset.univ with U ⊆ S ∧ S.card = t₁, g S) *
        ∑ T ∈ Finset.univ with U ⊆ T ∧ T.card = t₂, h T) = 0 := by
    have hvanish {t : ℕ} {f : Finset ι → F} (hf : IsHarmonic t f) (hne : U.card ≠ t) :
        ∑ S ∈ Finset.univ with U ⊆ S ∧ S.card = t, f S = 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact harmonic_subset_sum_zero hf (t - U.card - 1) U (by omega)
      · refine Finset.sum_eq_zero fun S hS => ?_
        have ⟨h1, h2⟩ := (mem_filter.1 hS).2
        have := card_le_card h1
        omega
    rcases hU with h1 | h2
    · rw [hvanish hg h1, zero_mul, mul_zero]
    · rw [hvanish hh h2, mul_zero, mul_zero]
  by_cases hteq : t₁ = t₂
  · subst hteq
    rw [ite_eq_left rfl]
    have hwt :
        w t₁ = fallingFact r t₁ * fallingFact ((Fintype.card ι : F) - r) t₁ /
          fallingFact (Fintype.card ι : F) (2 * t₁) := by
      have hfd := knapsackMoment_forward_diff (n := Fintype.card ι) r t₁ t₁ (by omega)
      simp only [w]
      rw [show t₁ + t₁ - t₁ = t₁ by omega, hfd, two_mul]
    rw [← hwt, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun U _ => ?_
    by_cases hU : U.card = t₁
    · rw [ite_eq_left hU, hU]
      have hsing : Finset.univ.filter (fun S : Finset ι => U ⊆ S ∧ S.card = t₁) = {U} := by
        ext S
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun ⟨hsub, hcard⟩ => (eq_of_subset_of_card_le hsub (by omega)).symm,
          fun h => by subst h; exact ⟨Subset.rfl, hU⟩⟩
      rw [hsing, Finset.sum_singleton, Finset.sum_singleton]
    · rw [ite_eq_right hU, hterm_zero U (Or.inl hU)]
  · rw [ite_eq_right hteq]
    refine Finset.sum_eq_zero fun U _ => hterm_zero U ?_
    by_cases hU : U.card = t₁
    · exact Or.inr (by omega)
    · exact Or.inl hU

/-- Positive semidefiniteness of `knapsackLinearMap r` on squares of degree `≤ min n (2k + 3)`
whenever `k < r < n - k`. -/
private lemma knapsackLinearMap_sq_nonneg [Fintype ι] [DecidableEq ι]
    [LinearOrder F] [IsStrictOrderedRing F] {k : ℕ} {r : F}
    (hr₁ : (k : F) < r) (hr₂ : r < (Fintype.card ι : F) - (k : F))
    (s : MvPolynomial ι F) (hs : 2 * s.totalDegree ≤ min (Fintype.card ι) (2 * k + 3)) :
    0 ≤ knapsackLinearMap r (s ^ 2) := by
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
      _ = knapsackBilin r Hsum (mlCoeff s) := by rw [knapsackBilin_add_left, hR_left, add_zero]
      _ = knapsackBilin r Hsum (Hsum + (r • err - mulSumX err)) := by rw [← hdecomp]
      _ = knapsackBilin r Hsum Hsum := by rw [knapsackBilin_add_right, hR_right, add_zero]
  rw [heq, knapsackBilin_sum_left]
  refine Finset.sum_nonneg fun t₁ ht₁ => ?_
  rw [knapsackBilin_sum_right]
  have ht₁d : t₁ ≤ d := Nat.lt_succ_iff.1 (mem_range.1 ht₁)
  refine Finset.sum_nonneg fun t₂ ht₂ => ?_
  have ht₂d : t₂ ≤ d := Nat.lt_succ_iff.1 (mem_range.1 ht₂)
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

private lemma totalDegree_finsetProd_le {α : Type*} (s : Finset α)
    (f : α → MvPolynomial ι F) :
    (∏ a ∈ s, f a).totalDegree ≤ ∑ a ∈ s, (f a).totalDegree := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private lemma list_toList_map_sum {α : Type*} (s : Finset α) (f : α → MvPolynomial ι F) :
    (s.toList.map f).sum = ∑ a ∈ s, f a := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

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

private lemma totalDegree_flipAlgHom_le (p : MvPolynomial ι F) :
    (flipAlgHom p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [monomial_eq, map_mul, map_finsuppProd]
  have hC : flipAlgHom (C (p.coeff m) : MvPolynomial ι F) = C (p.coeff m) := by
    simp [flipAlgHom, algebraMap_eq]
  rw [hC]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  simp only [Finsupp.prod, map_pow]
  have hprod :
      (∏ i ∈ m.support, (flipAlgHom (X i : MvPolynomial ι F)) ^ m i).totalDegree ≤
        ∑ i ∈ m.support, m i := by
    refine (totalDegree_finsetProd_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (totalDegree_pow _ _).trans ?_
    simp only [flipAlgHom, aeval_X]
    exact (Nat.mul_le_mul_left (m i) (totalDegree_one_sub_X_le (F := F) i)).trans (Nat.mul_one _).le
  exact hprod.trans (le_totalDegree hm)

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
  refine RefutableInDegree.of_sum g f hf_mem (fun i => ?_)
    (ref.squares.map fun p => (p.1, flipAlgHom p.2)) (fun p hp => ?_) (fun p hp => ?_) ?_
  · rw [hmul_eq]
    exact (totalDegree_flipAlgHom_le _).trans (ref.totalDegree_mul_le i)
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact ref.weight_nonneg q hq
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact (Nat.mul_le_mul_left 2 (totalDegree_flipAlgHom_le q.2)).trans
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
  · simp only [L, sqs, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
    have hsum1 : (Finset.univ.toList.map fun i : ι => C (-c) * boolAxiom i).sum =
        ∑ i : ι, C (-c) * (X i ^ 2 - X i) := by
      rw [list_toList_map_sum]; rfl
    have hsum2 : (Finset.univ.toList.map fun i : ι => C c * (X i : MvPolynomial ι F) ^ 2).sum =
        ∑ i : ι, C c * X i ^ 2 :=
      list_toList_map_sum Finset.univ _
    rw [hsum1, hsum2, subsetSumPoly]
    simp only [map_one, one_mul, map_neg, neg_mul, Finset.sum_neg_distrib, mul_sub,
      Finset.sum_sub_distrib]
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

/-- Polynomial combinations of `boolAxioms ι F` of bounded product degree. -/
private def IsBoolCombo [Fintype ι] (d : ℕ) (p : MvPolynomial ι F) : Prop :=
  ∃ L : List (MvPolynomial ι F × MvPolynomial ι F),
    (∀ t ∈ L, t.2 ∈ boolAxioms ι F ∧ (t.1 * t.2).totalDegree ≤ d) ∧
    (L.map fun t => t.1 * t.2).sum = p

private lemma isBoolCombo_zero [Fintype ι] (d : ℕ) : IsBoolCombo (ι := ι) (F := F) d 0 :=
  ⟨[], by simp, rfl⟩

private lemma isBoolCombo_single [Fintype ι] {d : ℕ} (q : MvPolynomial ι F) (i : ι)
    (hdeg : (q * boolAxiom i).totalDegree ≤ d) :
    IsBoolCombo d (q * boolAxiom i) :=
  ⟨[(q, boolAxiom i)], by simpa using ⟨boolAxiom_mem_boolAxioms i, hdeg⟩, by simp⟩

private lemma isBoolCombo_add [Fintype ι] {d : ℕ} {p₁ p₂ : MvPolynomial ι F}
    (h₁ : IsBoolCombo d p₁) (h₂ : IsBoolCombo d p₂) : IsBoolCombo d (p₁ + p₂) := by
  obtain ⟨L₁, hL₁, hs₁⟩ := h₁
  obtain ⟨L₂, hL₂, hs₂⟩ := h₂
  refine ⟨L₁ ++ L₂, fun t ht => (List.mem_append.1 ht).elim (hL₁ t) (hL₂ t), ?_⟩
  rw [List.map_append, List.sum_append, hs₁, hs₂]

private lemma isBoolCombo_sub [Fintype ι] {d : ℕ} {p₁ p₂ : MvPolynomial ι F}
    (h₁ : IsBoolCombo d p₁) (h₂ : IsBoolCombo d p₂) : IsBoolCombo d (p₁ - p₂) := by
  obtain ⟨L₂, hL₂, hs₂⟩ := h₂
  have hneg : IsBoolCombo d (-p₂) := by
    refine ⟨L₂.map fun t => (-t.1, t.2), fun t ht => ?_, ?_⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
      exact ⟨(hL₂ u hu).1, by rw [neg_mul, totalDegree_neg]; exact (hL₂ u hu).2⟩
    · rw [List.map_map, ← hs₂]
      clear hL₂ hs₂
      induction L₂ with
      | nil => simp
      | cons a l ih => simp [ih]; ring
  simpa [sub_eq_add_neg] using isBoolCombo_add h₁ hneg

private lemma isBoolCombo_mul_left [Fintype ι] {d₁ d₂ : ℕ} (q : MvPolynomial ι F)
    (hq : q.totalDegree ≤ d₁) {p : MvPolynomial ι F} (hp : IsBoolCombo d₂ p) :
    IsBoolCombo (d₁ + d₂) (q * p) := by
  obtain ⟨L, hL, hs⟩ := hp
  refine ⟨L.map fun t => (q * t.1, t.2), fun t ht => ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact ⟨(hL u hu).1, by
      rw [mul_assoc]
      exact (totalDegree_mul _ _).trans (Nat.add_le_add hq (hL u hu).2)⟩
  · rw [List.map_map, ← hs]
    clear hL hs
    induction L with
    | nil => simp
    | cons a l ih => simp [mul_add, mul_assoc, ih]

private lemma isBoolCombo_mono [Fintype ι] {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {p : MvPolynomial ι F}
    (hp : IsBoolCombo d₁ p) : IsBoolCombo d₂ p := by
  obtain ⟨L, hL, hs⟩ := hp
  exact ⟨L, fun t ht => ⟨(hL t ht).1, (hL t ht).2.trans hd⟩, hs⟩

private lemma isBoolCombo_sum [Fintype ι] {α : Type*} (s : Finset α) {d : ℕ}
    (f : α → MvPolynomial ι F) (hf : ∀ a ∈ s, IsBoolCombo d (f a)) :
    IsBoolCombo d (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isBoolCombo_zero d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isBoolCombo_add (hf a (mem_insert_self a s))
      (ih fun b hb => hf b (mem_insert_of_mem hb))

private lemma totalDegree_prod_X_le (T : Finset ι) :
    (∏ i ∈ T, (X i : MvPolynomial ι F)).totalDegree ≤ T.card := by
  refine (totalDegree_finsetProd_le _ _).trans ?_
  calc
    ∑ i ∈ T, (X i : MvPolynomial ι F).totalDegree ≤ ∑ _i ∈ T, 1 :=
      Finset.sum_le_sum fun i _ => (totalDegree_X (R := F) i).le
    _ = T.card := by simp

/-- `(∏_{i ∈ T} Xᵢ)² - ∏_{i ∈ T} Xᵢ` is a Boolean-axiom combination of degree `≤ 2 |T|`. -/
private lemma isBoolCombo_prod_X_sq_sub [Fintype ι] (T : Finset ι) :
    IsBoolCombo (2 * T.card)
      ((∏ i ∈ T, (X i : MvPolynomial ι F)) ^ 2 - ∏ i ∈ T, X i) := by
  classical
  induction T using Finset.induction with
  | empty => simpa using isBoolCombo_zero 0
  | insert a T ha ih =>
    let P : MvPolynomial ι F := ∏ i ∈ T, X i
    rw [Finset.prod_insert ha, card_insert_of_notMem ha]
    have hsplit : (X a * P) ^ 2 - X a * P = P ^ 2 * boolAxiom a + X a * (P ^ 2 - P) := by
      simp only [boolAxiom]; ring
    rw [hsplit]
    have h1 : IsBoolCombo (2 * (T.card + 1)) (P ^ 2 * boolAxiom a) :=
      isBoolCombo_single (P ^ 2) a ((totalDegree_mul _ _).trans (by
        have hP := (totalDegree_pow P 2).trans (Nat.mul_le_mul_left 2 (totalDegree_prod_X_le T))
        have hB := totalDegree_boolAxiom_le (R := F) a
        omega))
    have h2 : IsBoolCombo (2 * (T.card + 1)) (X a * (P ^ 2 - P)) :=
      isBoolCombo_mono (by omega)
        (isBoolCombo_mul_left (X a) (totalDegree_X (R := F) a).le ih)
    exact isBoolCombo_add h1 h2

/-- `fallingPoly (∑ Xᵢ) s - s! * ∑_{|T|=s} ∏_{i ∈ T} Xᵢ` is a Boolean-axiom combination of
degree at most `s`. -/
private lemma isBoolCombo_fallingPoly_sub_elemSymm [Fintype ι] :
    ∀ s : ℕ, IsBoolCombo s
      (fallingPoly (∑ i : ι, X i) s -
        C (s.factorial : F) * ∑ T ∈ Finset.univ.powersetCard s, ∏ i ∈ T, X i)
  | 0 => by simp [fallingPoly, isBoolCombo_zero]
  | s + 1 => by
    classical
    let S : MvPolynomial ι F := ∑ i : ι, X i
    let E (m : ℕ) : MvPolynomial ι F := ∑ T ∈ Finset.univ.powersetCard m, ∏ i ∈ T, X i
    have ih := isBoolCombo_fallingPoly_sub_elemSymm s
    have hstep :
        (E s) * (S - C (s : F)) - C ((s + 1 : ℕ) : F) * E (s + 1) =
          ∑ T ∈ Finset.univ.powersetCard s,
            ∑ j ∈ T, (∏ i ∈ T.erase j, X i) * boolAxiom j := by
      have hT (T : Finset ι) (hT : T ∈ Finset.univ.powersetCard s) :
          (∏ i ∈ T, (X i : MvPolynomial ι F)) * (S - C (s : F)) =
            (∑ j ∈ T, (∏ i ∈ T.erase j, X i) * boolAxiom j) +
              ∑ j ∈ Finset.univ \ T, ∏ i ∈ insert j T, X i := by
        have hcard : T.card = s := (mem_powersetCard.1 hT).2
        have hSsplit : S = (∑ j ∈ T, X j) + ∑ j ∈ Finset.univ \ T, X j := by
          simp only [S]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T)]
          have h1 : Finset.univ.filter (· ∈ T) = T := by ext; simp
          have h2 : Finset.univ.filter (· ∉ T) = Finset.univ \ T := by ext; simp
          rw [h1, h2]
        rw [hSsplit, show (∑ j ∈ T, (X j : MvPolynomial ι F)) + (∑ j ∈ Finset.univ \ T, X j) -
          C (s : F) = (∑ j ∈ T, (X j - 1)) + ∑ j ∈ Finset.univ \ T, X j by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard,
            map_natCast]; ring]
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun j hj => ?_
          rw [← Finset.mul_prod_erase T _ hj, boolAxiom]; ring
        · refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.prod_insert (mem_sdiff.1 hj).2, mul_comm]
      have hdouble :
          ∑ T ∈ Finset.univ.powersetCard s, ∑ j ∈ Finset.univ \ T,
              ∏ i ∈ insert j T, (X i : MvPolynomial ι F) =
            C ((s + 1 : ℕ) : F) * E (s + 1) := by
        calc
          ∑ T ∈ Finset.univ.powersetCard s, ∑ j ∈ Finset.univ \ T,
              ∏ i ∈ insert j T, (X i : MvPolynomial ι F)
            = ∑ T ∈ Finset.univ.powersetCard s, ∑ U ∈ Finset.univ.powersetCard (s + 1),
                if T ⊆ U then ∏ i ∈ U, (X i : MvPolynomial ι F) else 0 := by
              refine Finset.sum_congr rfl fun T hT => ?_
              have hcard := (mem_powersetCard.1 hT).2
              rw [← Finset.sum_filter]
              refine Finset.sum_bij (fun j _ => insert j T) ?_ ?_ ?_ ?_
              · intro j hj
                simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
                exact ⟨by rw [card_insert_of_notMem (mem_sdiff.1 hj).2, hcard], subset_insert _ _⟩
              · intro j₁ hj₁ j₂ hj₂ h
                have h1 : j₁ ∉ T := (mem_sdiff.1 hj₁).2
                have : j₁ ∈ insert j₂ T := h ▸ mem_insert_self j₁ T
                exact (mem_insert.1 this).resolve_right h1
              · intro U hU
                simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hU
                have hdiff : (U \ T).card = 1 := by
                  rw [card_sdiff_of_subset hU.2, hU.1, hcard]; omega
                obtain ⟨j, hj⟩ := Finset.card_eq_one.1 hdiff
                have hjU : j ∈ U \ T := hj ▸ mem_singleton_self j
                refine ⟨j, mem_sdiff.2 ⟨mem_univ j, (mem_sdiff.1 hjU).2⟩, ?_⟩
                rw [← union_sdiff_of_subset hU.2, hj, union_comm, singleton_union]
              · intro _ _; rfl
          _ = ∑ U ∈ Finset.univ.powersetCard (s + 1),
                ((U.powersetCard s).card : MvPolynomial ι F) * ∏ i ∈ U, X i := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun U _ => ?_
              rw [← Finset.sum_filter]
              have hfil : (Finset.univ.powersetCard s).filter (· ⊆ U) = U.powersetCard s := by
                ext T; simp [mem_powersetCard, and_comm]
              rw [hfil, Finset.sum_const, nsmul_eq_mul]
          _ = C ((s + 1 : ℕ) : F) * E (s + 1) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun U hU => ?_
              rw [card_powersetCard, (mem_powersetCard.1 hU).2, Nat.choose_succ_self_right,
                map_natCast]
      rw [Finset.sum_mul, Finset.sum_congr rfl hT, Finset.sum_add_distrib, hdouble]
      ring
    have hcombo_step : IsBoolCombo (s + 1)
        (E s * (S - C (s : F)) - C ((s + 1 : ℕ) : F) * E (s + 1)) := by
      rw [hstep]
      refine isBoolCombo_sum _ _ fun T hT => isBoolCombo_sum _ _ fun j hj => ?_
      have hcard := (mem_powersetCard.1 hT).2
      refine isBoolCombo_single _ j ((totalDegree_mul _ _).trans ?_)
      have h1 : (∏ i ∈ T.erase j, (X i : MvPolynomial ι F)).totalDegree ≤ (T.erase j).card :=
        totalDegree_prod_X_le (T.erase j)
      have h2 := card_erase_add_one hj
      have h3 := totalDegree_boolAxiom_le (R := F) j
      omega
    have hSm : (S - C (s : F)).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le
        (totalDegree_finsetSum_le fun i _ => (totalDegree_X (R := F) i).le)
        (by rw [totalDegree_C]; omega))
    have hident :
        fallingPoly S (s + 1) - C ((s + 1).factorial : F) * E (s + 1) =
          (S - C (s : F)) * (fallingPoly S s - C (s.factorial : F) * E s) +
            C (s.factorial : F) * (E s * (S - C (s : F)) - C ((s + 1 : ℕ) : F) * E (s + 1)) := by
      simp only [fallingPoly, Nat.factorial_succ, Nat.cast_mul, map_mul]
      ring
    rw [hident]
    refine isBoolCombo_add ?_ ?_
    · exact isBoolCombo_mono (by omega) (isBoolCombo_mul_left (S - C (s : F)) hSm ih)
    · exact isBoolCombo_mono (by omega)
        (isBoolCombo_mul_left (C (s.factorial : F))
          (totalDegree_C (s.factorial : F)).le hcombo_step)

/-- Degree-`2j + 4` falling-factorial sum-of-squares refutation for `j < r < j + 1`. -/
private theorem refutableInDegree_two_mul_add_four_of_lt_succ [Fintype ι]
    [LinearOrder F] [IsStrictOrderedRing F] {j : ℕ} {r : F}
    (hr₁ : (j : F) < r) (hr₂ : r < (j + 1 : F)) :
    RefutableInDegree ([subsetSumPoly (fun _ : ι => (1 : F)) r] ++ boolAxioms ι F)
      (2 * j + 4) := by
  classical
  set m := j + 2 with hm_def
  have hneg : fallingFact r m < 0 := by
    rw [show m = (j + 1) + 1 by rfl, fallingFact_succ]
    have hpos : 0 < fallingFact r (j + 1) :=
      fallingFact_pos_of_forall_lt fun t ht => by
        have htj : (t : F) ≤ (j : F) := Nat.cast_le.2 (by omega)
        linarith
    have hlast : r - ((j + 1 : ℕ) : F) < 0 := by push_cast; linarith
    exact mul_neg_of_pos_of_neg hpos hlast
  let c : F := (-fallingFact r m)⁻¹
  have hc : 0 < c := inv_pos.2 (neg_pos.2 hneg)
  obtain ⟨q, hq, hqdeg⟩ := exists_mul_subsetSumPoly_eq_fallingPoly_sub (ι := ι) r m
  have hcb1 : IsBoolCombo (2 * m)
      (fallingPoly (∑ i : ι, X i) m -
        C (m.factorial : F) * ∑ T ∈ Finset.univ.powersetCard m, ∏ i ∈ T, X i) :=
    isBoolCombo_mono (by omega) (isBoolCombo_fallingPoly_sub_elemSymm m)
  have hcb2 : IsBoolCombo (2 * m)
      (C (m.factorial : F) *
        ∑ T ∈ Finset.univ.powersetCard m,
          ((∏ i ∈ T, (X i : MvPolynomial ι F)) ^ 2 - ∏ i ∈ T, X i)) :=
    isBoolCombo_mono (by omega)
      (isBoolCombo_mul_left (C (m.factorial : F)) (totalDegree_C (m.factorial : F)).le
        (isBoolCombo_sum (d := 2 * m) _ _ fun T hT => by
          rw [← (mem_powersetCard.1 hT).2]
          exact isBoolCombo_prod_X_sq_sub T))
  have hcb : IsBoolCombo (2 * m)
      (C c * (fallingPoly (∑ i : ι, X i) m -
        C (m.factorial : F) *
          ∑ T ∈ Finset.univ.powersetCard m, (∏ i ∈ T, (X i : MvPolynomial ι F)) ^ 2)) := by
    have hsub := isBoolCombo_sub hcb1 hcb2
    have halg :
        (fallingPoly (∑ i : ι, X i) m -
          C (m.factorial : F) * ∑ T ∈ Finset.univ.powersetCard m, ∏ i ∈ T, X i) -
        C (m.factorial : F) *
          ∑ T ∈ Finset.univ.powersetCard m,
            ((∏ i ∈ T, (X i : MvPolynomial ι F)) ^ 2 - ∏ i ∈ T, X i) =
        fallingPoly (∑ i : ι, X i) m -
          C (m.factorial : F) *
            ∑ T ∈ Finset.univ.powersetCard m, (∏ i ∈ T, (X i : MvPolynomial ι F)) ^ 2 := by
      rw [Finset.sum_sub_distrib, mul_sub]; ring
    rw [halg] at hsub
    exact isBoolCombo_mono (by omega)
      (isBoolCombo_mul_left (C c) (totalDegree_C c).le hsub)
  obtain ⟨L, hL, hLsum⟩ := hcb
  let Lall := (C c * q, subsetSumPoly (fun _ : ι => (1 : F)) r) :: L
  let sqs : List (F × MvPolynomial ι F) :=
    (Finset.univ.powersetCard m).toList.map fun T => (c * (m.factorial : F), ∏ i ∈ T, X i)
  refine RefutableInDegree.of_list Lall (fun p hp => ?_) sqs (fun p hp => ?_) (fun p hp => ?_) ?_
  · rcases List.mem_cons.1 hp with rfl | hp
    · refine ⟨by simp, ?_⟩
      dsimp only
      rw [mul_assoc]
      exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; omega)
    · exact ⟨List.mem_append_right _ (hL p hp).1, (hL p hp).2.trans (by omega)⟩
  · obtain ⟨T, _, rfl⟩ := List.mem_map.1 hp
    exact mul_nonneg hc.le (Nat.cast_nonneg _)
  · obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hp
    dsimp only
    have hcard := (mem_powersetCard.1 (Finset.mem_toList.1 hT)).2
    have := totalDegree_prod_X_le (F := F) T
    omega
  · have hsqs :
        (sqs.map fun p => C p.1 * p.2 ^ 2).sum =
          C c * (C (m.factorial : F) *
            ∑ T ∈ Finset.univ.powersetCard m, (∏ i ∈ T, (X i : MvPolynomial ι F)) ^ 2) := by
      simp only [sqs, List.map_map, Function.comp_def, map_mul]
      rw [list_toList_map_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => by ring
    simp only [Lall, List.map_cons, List.sum_cons]
    rw [hLsum, hsqs, mul_assoc, hq]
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
