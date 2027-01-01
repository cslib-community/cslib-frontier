/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.LinearCode
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Dimension
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.SchwartzZippel
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Exact learning of degree-`ℓ` `𝔽₂`-polynomials from random examples

Proves [O'Donnell, Exercise 6.30(a), p. 167][ODonnell2014] in full and certifies the standard
Word RAM linear-solver core of Exercise 6.30(b)–(c) on the monomial-evaluated sample system
(generalizing Exercise 3.43 in `LinearExamples` from linear functions to `𝔽₂`-polynomials
`ZMod 2` of degree at most `ℓ`):

1. **Part (a) (Sample uniqueness):** By Exercise 6.11 (`card_ne_zero_ge_of_mem_lowDegree`), any
   two distinct functions `p, q ∈ lowDegree (ZMod 2) (Fin n) ℓ` agree on at most a `1 - 2⁻ℓ`
   fraction of `{0, 1}ⁿ` (`uniform_agree_le_of_mem_lowDegree`). Since there are
   `2 ^ monomialCount n ℓ` degree-`≤ ℓ` polynomials and `monomialCount n ℓ ≤ 2 * n ^ ℓ` for
   `1 ≤ n`, a union bound over `m` i.i.d. uniform examples gives ambiguity probability at most
   `2 ^ monomialCount n ℓ * (1 - 2⁻ℓ) ^ m` (`uniform_exists_ne_forall_eq_le_lowDegree`), which is
   at most `δ` for all `n, ℓ : ℕ` and `0 < δ` whenever `m ≥ 2 * 2 ^ ℓ * (n ^ ℓ + Real.log (1 / δ))`
   (`uniform_exists_ne_forall_eq_le_of_sample_bound`, universal constant `C = 2`).
2. **Part (b) (Word RAM linear-solver core in time `O(n)^{3ℓ}`):** Expressing `m` examples
   `(x i, p (x i))` as the linear system `monomialMatrix n ℓ x *ᵥ c = fun i => p (x i)` over the
   `N = monomialCount n ℓ` degree-`≤ ℓ` monomials and invoking `FieldElimination.solve_tall` from
   `Algorithms.WordRAM.LinearCode` (`wordRAM_exactLearn_lowDegree_exec`) certifies exact consistency
   (`failed = 0`), full-rank uniqueness (`rankReg = N` iff `p` is uniquely determined), and exact
   zero-error recovery of every monomial coefficient of `p` (`Outputs`) whenever `rankReg = N`. At
   `m = sampleCountConst n ℓ = ⌈2 * 2^ℓ * (n^ℓ + log 10)⌉`, `N ≤ m`, the failure probability is at
   most `1 / 10` (`uniform_sampleCountConst_failure_le`), and for `1 ≤ n` the Word RAM instruction
   count is at most `11600 * 4 ^ ℓ * n ^ (3 * ℓ)` (`cost_lowDegree_const_le`).
3. **Part (c) (Confidence boosting to `1 - δ` in Word RAM time `O(n)^{3ℓ} · log(1 / δ)`):**
   Running `T = trialCount δ = max 1 ⌈log(1 / δ) / log 2⌉` independent trials of
   `FieldElimination.program` on batches of size `sampleCountHalf n ℓ = ⌈2 * 2^ℓ * (n^ℓ + log 2)⌉`
   (`wordRAM_boosted_exactLearn_lowDegree_exec`) and selecting any full-rank trial (`rankReg = N`)
   guarantees deterministic zero error on success, fails with probability at most `(1 / 2) ^ T ≤ δ`
   (`uniform_boosted_lowDegree_failure_le`, for all `n, ℓ : ℕ`, `0 < δ`), and for `1 ≤ n` and
   `0 < δ ≤ 1 / 2` uses at most `11100 * 4 ^ ℓ * n ^ (3 * ℓ) * Real.log (1 / δ)` total Word RAM
   instructions (`boosted_lowDegree_cost_le`).

## Scope

The Word RAM instruction bounds in parts (b) and (c) certify `FieldElimination.program` via
`FieldElimination.solve_tall` on the monomial-evaluated sample system (`monomialMatrix`), matching
the batch-input model of `LinearExamples`; the `O(m · N · ℓ) ≤ O(n)^{2ℓ}` (for fixed `ℓ`)
monomial-evaluation preprocessing, a single combined randomized multi-trial Word RAM loop,
circuit-output decoding, and the optional fast-matrix-multiplication remark (`O(n)^{ωℓ}`) are
outside this module. External callers invoking `FieldElimination.Input` or `exists_input` over
`ZMod 2` should bring `Fact (Nat.Prime 2)` (e.g., `haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩`)
into scope.

## Main definitions

* `Cslib.MachineLearning.UniformLearning.monomialCount`,
  `Cslib.MachineLearning.UniformLearning.monomialEquiv`,
  `Cslib.MachineLearning.UniformLearning.evalLowDegreePoly`: canonical enumeration and evaluation
  of degree-`≤ ℓ` `𝔽₂`-polynomials.
* `Cslib.MachineLearning.UniformLearning.zmod2EquivFin2`,
  `Cslib.MachineLearning.UniformLearning.monomialMatrix`: `ZMod 2 ≃ Fin 2` word encoding and
  monomial-evaluation design matrix for `FieldElimination.system`.
* `Cslib.MachineLearning.UniformLearning.sampleCountConst`,
  `Cslib.MachineLearning.UniformLearning.sampleCountHalf`,
  `Cslib.MachineLearning.UniformLearning.trialCount`: sample and trial budgets for parts (b)–(c).

## Main results

* `Cslib.MachineLearning.UniformLearning.uniform_agree_le_of_mem_lowDegree`,
  `Cslib.MachineLearning.UniformLearning.uniform_exists_ne_forall_eq_le_lowDegree`,
  `Cslib.MachineLearning.UniformLearning.uniform_exists_ne_forall_eq_le_of_sample_bound`:
  Exercise 6.30(a).
* `Cslib.MachineLearning.UniformLearning.wordRAM_exactLearn_lowDegree_exec`,
  `Cslib.MachineLearning.UniformLearning.uniform_sampleCountConst_failure_le`,
  `Cslib.MachineLearning.UniformLearning.cost_lowDegree_const_le`: Exercise 6.30(b).
* `Cslib.MachineLearning.UniformLearning.wordRAM_boosted_exactLearn_lowDegree_exec`,
  `Cslib.MachineLearning.UniformLearning.uniform_boosted_lowDegree_failure_le`,
  `Cslib.MachineLearning.UniformLearning.boosted_lowDegree_cost_le`: Exercise 6.30(c).

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, §6.6, Exercise 6.30, p. 167][ODonnell2014]
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open BitString Finset Cslib.Probability Cslib.WordRAM.FieldElimination
open scoped BigOperators Matrix

/-- Local primality fact equipping `ZMod 2` with its `Field` instance for `FieldElimination`. -/
local instance fact_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### Monomial basis and polynomial evaluation over `ZMod 2` -/

section MonomialBasis

/-- Number of multilinear monomials of degree at most `ℓ` in `n` variables. -/
@[expose] def monomialCount (n ℓ : ℕ) : ℕ :=
  #{S : Finset (Fin n) | #S ≤ ℓ}

/-- Canonical enumeration of subsets of `Fin n` of size at most `ℓ`. -/
@[expose] noncomputable def monomialEquiv (n ℓ : ℕ) :
    Fin (monomialCount n ℓ) ≃ {S : Finset (Fin n) // #S ≤ ℓ} :=
  (Fintype.equivFinOfCardEq (by simp [monomialCount, Fintype.card_subtype])).symm

/-- Evaluate the degree-`≤ ℓ` `𝔽₂`-polynomial with coefficient vector `c` at `x : BitString n`. -/
@[expose] noncomputable def evalLowDegreePoly (n ℓ : ℕ) (c : Fin (monomialCount n ℓ) → ZMod 2)
    (x : BitString n) : ZMod 2 :=
  ∑ j : Fin (monomialCount n ℓ), c j * monomial (ZMod 2) (monomialEquiv n ℓ j).val x

/-- Every polynomial `evalLowDegreePoly n ℓ c` lies in `lowDegree (ZMod 2) (Fin n) ℓ`. -/
theorem evalLowDegreePoly_mem_lowDegree (n ℓ : ℕ) (c : Fin (monomialCount n ℓ) → ZMod 2) :
    evalLowDegreePoly n ℓ c ∈ lowDegree (ZMod 2) (Fin n) ℓ := by
  have heq : evalLowDegreePoly n ℓ c =
      ∑ j : Fin (monomialCount n ℓ), c j • monomial (ZMod 2) (monomialEquiv n ℓ j).val := by
    funext x
    simp [evalLowDegreePoly, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (monomial_mem_lowDegree (R := ZMod 2) (monomialEquiv n ℓ j).property)

/-- Distinct coefficient vectors define distinct degree-`≤ ℓ` functions on `{0, 1}ⁿ`. -/
theorem evalLowDegreePoly_injective (n ℓ : ℕ) :
    Function.Injective (evalLowDegreePoly n ℓ) := by
  have hli := (linearIndependent_monomial (K := ZMod 2) (ι := Fin n)).comp
    (fun j : Fin (monomialCount n ℓ) => (monomialEquiv n ℓ j).val)
    (Subtype.val_injective.comp (monomialEquiv n ℓ).injective)
  intro c₁ c₂ h
  have h0 : ∑ j : Fin (monomialCount n ℓ),
      (c₁ j - c₂ j) • monomial (ZMod 2) (monomialEquiv n ℓ j).val = 0 := by
    funext x
    have hx := congrFun h x
    simp only [evalLowDegreePoly] at hx
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
      sum_sub_distrib, hx, sub_self]
  have hzero := (Fintype.linearIndependent_iff.1 hli) (fun j => c₁ j - c₂ j) h0
  exact funext fun j => sub_eq_zero.1 (hzero j)

/-- A function lies in `lowDegree (ZMod 2) (Fin n) ℓ` iff it equals `evalLowDegreePoly n ℓ c`
for some coefficient vector `c`. -/
theorem mem_lowDegree_iff_exists_evalLowDegreePoly {n ℓ : ℕ} {f : BitString n → ZMod 2} :
    f ∈ lowDegree (ZMod 2) (Fin n) ℓ ↔ ∃ c, evalLowDegreePoly n ℓ c = f := by
  constructor
  · intro hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨S, hS, rfl⟩
      classical
      let j := (monomialEquiv n ℓ).symm ⟨S, hS⟩
      refine ⟨Pi.single j 1, funext fun x => ?_⟩
      simp [evalLowDegreePoly, Pi.single_apply, j]
    · exact ⟨0, funext fun x => by simp [evalLowDegreePoly]⟩
    · rintro g₁ g₂ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
      exact ⟨c₁ + c₂, funext fun x => by simp [evalLowDegreePoly, add_mul, sum_add_distrib]⟩
    · rintro r g _ ⟨c, rfl⟩
      exact ⟨r • c, funext fun x => by simp [evalLowDegreePoly, mul_sum, mul_assoc]⟩
  · rintro ⟨c, rfl⟩
    exact evalLowDegreePoly_mem_lowDegree n ℓ c

/-- For `1 ≤ n` and any `ℓ : ℕ`, `monomialCount n ℓ ≤ 2 * n ^ ℓ`. -/
theorem monomialCount_le_two_mul_pow {n ℓ : ℕ} (hn : 1 ≤ n) :
    monomialCount n ℓ ≤ 2 * n ^ ℓ := by
  classical
  rw [monomialCount, card_filter_card_le_eq_sum_choose, Fintype.card_fin]
  by_cases hn1 : n = 1
  · rw [hn1]
    have hle : ∑ k ∈ range (ℓ + 1), (1 : ℕ).choose k ≤ ∑ k ∈ range 2, (1 : ℕ).choose k := by
      refine sum_le_sum_of_ne_zero fun k _ hk => mem_range.2 ?_
      by_contra hge
      exact hk (Nat.choose_eq_zero_of_lt (by omega))
    simpa [sum_range_succ] using hle
  · have hn2 : 2 ≤ n := by omega
    have hch : ∑ k ∈ range (ℓ + 1), n.choose k ≤ ∑ k ∈ range (ℓ + 1), n ^ k :=
      sum_le_sum fun k _ => by
        rw [Nat.choose_eq_descFactorial_div_factorial]
        exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow n k)
    have hgeom : (n - 1) * ∑ k ∈ range (ℓ + 1), n ^ k ≤ n ^ (ℓ + 1) := by
      have hg : ∀ d : ℕ, ∑ k ∈ range (d + 1), n ^ k * (n - 1) + 1 = n ^ (d + 1) := by
        intro d
        induction d with
        | zero =>
          simp
          omega
        | succ d ih =>
          rw [sum_range_succ, add_right_comm, ih,
            show n ^ (d + 1) + n ^ (d + 1) * (n - 1) = n ^ (d + 1) * (1 + (n - 1)) by ring,
            show 1 + (n - 1) = n by omega, ← pow_succ]
      have hgl := hg ℓ
      rw [mul_sum]
      have hcomm : ∑ k ∈ range (ℓ + 1), (n - 1) * n ^ k = ∑ k ∈ range (ℓ + 1), n ^ k * (n - 1) :=
        sum_congr rfl fun k _ => mul_comm _ _
      omega
    have hmul : (n - 1) * ∑ k ∈ range (ℓ + 1), n ^ k ≤ (n - 1) * (2 * n ^ ℓ) := by
      refine hgeom.trans ?_
      rw [pow_succ, mul_comm (n ^ ℓ) n, ← mul_assoc]
      exact Nat.mul_le_mul_right (n ^ ℓ) (by omega)
    exact hch.trans (Nat.le_of_mul_le_mul_left hmul (by omega))

end MonomialBasis

/-! ### Exercise 6.30(a): Uniqueness from uniform random examples -/

section SampleUniqueness

/-- Distinct degree-`≤ ℓ` `𝔽₂`-polynomials agree on at most a `1 - 2⁻ℓ` fraction of `{0, 1}ⁿ`,
by Exercise 6.11 (`card_ne_zero_ge_of_mem_lowDegree`). -/
theorem uniform_agree_le_of_mem_lowDegree {n ℓ : ℕ} {p q : BitString n → ZMod 2}
    (hp : p ∈ lowDegree (ZMod 2) (Fin n) ℓ) (hq : q ∈ lowDegree (ZMod 2) (Fin n) ℓ)
    (hqp : q ≠ p) :
    ((PMF.uniformOfFintype (BitString n)).toOuterMeasure {x | q x = p x}).toReal ≤
      1 - 1 / (2 : ℝ) ^ ℓ := by
  have hsub : q - p ∈ lowDegree (ZMod 2) (Fin n) ℓ := Submodule.sub_mem _ hq hp
  have hne : ∃ x, (q - p) x ≠ 0 := by
    by_contra h
    push Not at h
    exact hqp (funext fun x => sub_eq_zero.1 (h x))
  have hsz := card_ne_zero_ge_of_mem_lowDegree hsub hne
  rw [Fintype.card_fin] at hsz
  have hne_card : 2 ^ (n - ℓ) ≤ #{x : BitString n | q x ≠ p x} := by
    convert hsz using 2
    ext x
    simp [sub_ne_zero]
  have hcompl : #{x : BitString n | q x = p x} + #{x : BitString n | q x ≠ p x} = 2 ^ n := by
    simpa [Fintype.card_fun] using
      card_filter_add_card_filter_not (s := (univ : Finset (BitString n))) (fun x => q x = p x)
  have hdiv : (1 : ℝ) / 2 ^ ℓ ≤ (#{x : BitString n | q x ≠ p x} : ℝ) / 2 ^ n := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    by_cases hℓn : ℓ ≤ n
    · have hpow : (2 : ℕ) ^ n = 2 ^ (n - ℓ) * 2 ^ ℓ := by
        rw [← pow_add, Nat.sub_add_cancel hℓn]
      have hnat : 2 ^ n ≤ #{x : BitString n | q x ≠ p x} * 2 ^ ℓ := by
        rw [hpow]
        exact Nat.mul_le_mul_right _ hne_card
      exact_mod_cast hnat
    · have hpos : 1 ≤ #{x : BitString n | q x ≠ p x} := by
        have h0 : 1 ≤ 2 ^ (n - ℓ) := Nat.one_le_two_pow
        omega
      have hpow : (2 : ℕ) ^ n ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by omega) (by omega)
      have hnat : 2 ^ n ≤ #{x : BitString n | q x ≠ p x} * 2 ^ ℓ :=
        hpow.trans (Nat.le_mul_of_pos_left _ hpos)
      exact_mod_cast hnat
  rw [PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hcard_eq : (#{x : BitString n | q x = p x} : ℝ) =
      (2 : ℝ) ^ n - (#{x : BitString n | q x ≠ p x} : ℝ) := by
    have : (#{x : BitString n | q x = p x} : ℝ) + (#{x : BitString n | q x ≠ p x} : ℝ) =
        (2 : ℝ) ^ n := by exact_mod_cast hcompl
    linarith
  simp only [Set.mem_ofPred_eq, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [hcard_eq, sub_div, div_self (by positivity)]
  linarith

private theorem uniform_agree_all_lowDegree_le {n ℓ m : ℕ} {p q : BitString n → ZMod 2}
    (hp : p ∈ lowDegree (ZMod 2) (Fin n) ℓ) (hq : q ∈ lowDegree (ZMod 2) (Fin n) ℓ)
    (hqp : q ≠ p) :
    (PMF.uniformOfFintype (Fin m → BitString n)).toOuterMeasure {x | ∀ j, q (x j) = p (x j)} ≤
      ENNReal.ofReal ((1 - 1 / (2 : ℝ) ^ ℓ) ^ m) := by
  rw [← PMF.iid_uniformOfFintype]
  change (PMF.iid _ m).toOuterMeasure {x | ∀ j, x j ∈ {y : BitString n | q y = p y}} ≤ _
  rw [PMF.toOuterMeasure_iid_forall]
  have hle := uniform_agree_le_of_mem_lowDegree hp hq hqp
  have h1 : (PMF.uniformOfFintype (BitString n)).toOuterMeasure {y | q y = p y} ≤
      ENNReal.ofReal (1 - 1 / (2 : ℝ) ^ ℓ) := by
    rw [← ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hle
  have hnn : 0 ≤ 1 - 1 / (2 : ℝ) ^ ℓ := by
    have h12 : (1 : ℝ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num)
    have : 1 / (2 : ℝ) ^ ℓ ≤ 1 := div_le_one_of_le₀ h12 (by positivity)
    linarith
  exact (pow_le_pow_left h1 m).trans (by rw [ENNReal.ofReal_pow hnn])

/-- **Finite-sample ambiguity bound** [O'Donnell, Exercise 6.30(a), p. 167][ODonnell2014]: on `m`
independent uniform examples, the probability that some degree-`≤ ℓ` polynomial `q ≠ p` agrees
with `p` on all `m` examples is at most `2 ^ monomialCount n ℓ * (1 - 2⁻ℓ) ^ m`. -/
theorem uniform_exists_ne_forall_eq_le_lowDegree {n ℓ : ℕ} {p : BitString n → ZMod 2}
    (hp : p ∈ lowDegree (ZMod 2) (Fin n) ℓ) (m : ℕ) :
    (PMF.uniformOfFintype (Fin m → BitString n)).toOuterMeasure
        {x | ∃ q ∈ lowDegree (ZMod 2) (Fin n) ℓ, q ≠ p ∧ ∀ j, q (x j) = p (x j)} ≤
      ENNReal.ofReal ((2 : ℝ) ^ monomialCount n ℓ * (1 - 1 / (2 : ℝ) ^ ℓ) ^ m) := by
  classical
  let S : Finset (Fin (monomialCount n ℓ) → ZMod 2) :=
    univ.filter fun c => evalLowDegreePoly n ℓ c ≠ p
  have he : {x : Fin m → BitString n |
        ∃ q ∈ lowDegree (ZMod 2) (Fin n) ℓ, q ≠ p ∧ ∀ j, q (x j) = p (x j)} =
      ⋃ c ∈ S, {x | ∀ j, evalLowDegreePoly n ℓ c (x j) = p (x j)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_filter, mem_univ, true_and, S]
    constructor
    · rintro ⟨q, hq, hqp, hall⟩
      obtain ⟨c, rfl⟩ := mem_lowDegree_iff_exists_evalLowDegreePoly.1 hq
      exact ⟨c, hqp, hall⟩
    · rintro ⟨c, hcp, hall⟩
      exact ⟨evalLowDegreePoly n ℓ c, evalLowDegreePoly_mem_lowDegree n ℓ c, hcp, hall⟩
  rw [he]
  refine (MeasureTheory.measure_biUnion_finset_le S _).trans ?_
  have hsum : ∑ c ∈ S, (PMF.uniformOfFintype (Fin m → BitString n)).toOuterMeasure
        {x | ∀ j, evalLowDegreePoly n ℓ c (x j) = p (x j)} ≤
      ∑ _c ∈ S, ENNReal.ofReal ((1 - 1 / (2 : ℝ) ^ ℓ) ^ m) :=
    Finset.sum_le_sum fun c hc =>
      uniform_agree_all_lowDegree_le hp (evalLowDegreePoly_mem_lowDegree n ℓ c) (mem_filter.1 hc).2
  refine hsum.trans ?_
  rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hS : #S ≤ 2 ^ monomialCount n ℓ := by
    simpa [Fintype.card_fun] using card_le_univ S
  have hnn : 0 ≤ (1 - 1 / (2 : ℝ) ^ ℓ) ^ m := by
    have h12 : (1 : ℝ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num)
    have : 1 / (2 : ℝ) ^ ℓ ≤ 1 := div_le_one_of_le₀ h12 (by positivity)
    exact pow_nonneg (by linarith) m
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) hnn

/-- **Exercise 6.30(a) (Uniqueness from `C · 2^ℓ · (n^ℓ + log(1/δ))` random examples)**
[O'Donnell, Exercise 6.30(a), p. 167][ODonnell2014]: for all `n, ℓ : ℕ`, `0 < δ`, and
`m ≥ 2 * 2^ℓ * (n^ℓ + Real.log (1 / δ))` (universal constant `C = 2`), except with probability at
most `δ`, `p` is the unique degree-`≤ ℓ` `𝔽₂`-polynomial consistent with all `m` examples. -/
theorem uniform_exists_ne_forall_eq_le_of_sample_bound {n ℓ m : ℕ} {δ : ℝ}
    {p : BitString n → ZMod 2} (hδ0 : 0 < δ)
    (hp : p ∈ lowDegree (ZMod 2) (Fin n) ℓ)
    (hm : 2 * (2 : ℝ) ^ ℓ * ((n : ℝ) ^ ℓ + Real.log (1 / δ)) ≤ m) :
    (PMF.uniformOfFintype (Fin m → BitString n)).toOuterMeasure
        {x | ∃ q ∈ lowDegree (ZMod 2) (Fin n) ℓ, q ≠ p ∧ ∀ j, q (x j) = p (x j)} ≤
      ENNReal.ofReal δ := by
  by_cases hδ1 : 1 ≤ δ
  · classical
    rw [← ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal
    rw [PMF.toOuterMeasure_uniformOfFintype_toReal]
    exact (div_le_one_of_le₀ (by exact_mod_cast (card_filter_le univ _).trans_eq card_univ)
      (Nat.cast_nonneg _)).trans hδ1
  have hδlt : δ < 1 := lt_of_not_ge hδ1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hlogpos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).2 hδlt)
    have hmpos : 0 < m := by
      exact_mod_cast lt_of_lt_of_le
        (mul_pos (by positivity) (add_pos_of_nonneg_of_pos (by positivity) hlogpos)) hm
    have hemp : {x : Fin m → BitString 0 |
          ∃ q ∈ lowDegree (ZMod 2) (Fin 0) ℓ, q ≠ p ∧ ∀ j, q (x j) = p (x j)} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro q _ hqp hall
      refine hqp (funext fun y => ?_)
      rw [Subsingleton.elim y (x ⟨0, hmpos⟩)]
      exact hall ⟨0, hmpos⟩
    simp [hemp]
  refine (uniform_exists_ne_forall_eq_le_lowDegree hp m).trans (ENNReal.ofReal_le_ofReal ?_)
  have h01 : 0 ≤ 1 - 1 / (2 : ℝ) ^ ℓ :=
    sub_nonneg.2 (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
  have hexp1 : (1 - 1 / (2 : ℝ) ^ ℓ) ^ m ≤ Real.exp (-(m : ℝ) / (2 : ℝ) ^ ℓ) := by
    calc (1 - 1 / (2 : ℝ) ^ ℓ) ^ m
        ≤ (Real.exp (-(1 / (2 : ℝ) ^ ℓ))) ^ m :=
          pow_le_pow_left₀ h01 (by linarith [Real.add_one_le_exp (-(1 / (2 : ℝ) ^ ℓ))]) m
      _ = Real.exp (-(m : ℝ) / (2 : ℝ) ^ ℓ) := by
          rw [← Real.exp_natCast_mul]
          congr 1
          ring
  have hN : (monomialCount n ℓ : ℝ) ≤ 2 * (n : ℝ) ^ ℓ := by
    exact_mod_cast monomialCount_le_two_mul_pow hn
  have hlog2 : Real.log 2 ≤ 1 := le_of_lt (Real.log_two_lt_d9.trans (by norm_num))
  have hlogδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).2 hδlt.le)
  have hdiv : 2 * ((n : ℝ) ^ ℓ + Real.log (1 / δ)) ≤ (m : ℝ) / (2 : ℝ) ^ ℓ :=
    (le_div_iff₀ (by positivity)).2 (by linarith)
  have h2N : (2 : ℝ) ^ monomialCount n ℓ = Real.exp (monomialCount n ℓ * Real.log 2) := by
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  calc (2 : ℝ) ^ monomialCount n ℓ * (1 - 1 / (2 : ℝ) ^ ℓ) ^ m
      ≤ Real.exp (monomialCount n ℓ * Real.log 2) * Real.exp (-(m : ℝ) / (2 : ℝ) ^ ℓ) := by
        rw [h2N]
        exact mul_le_mul_of_nonneg_left hexp1 (Real.exp_pos _).le
    _ = Real.exp (monomialCount n ℓ * Real.log 2 - (m : ℝ) / (2 : ℝ) ^ ℓ) := by
        rw [← Real.exp_add, sub_eq_add_neg, neg_div]
    _ ≤ Real.exp (-Real.log (1 / δ)) :=
        Real.exp_le_exp.2 (by nlinarith)
    _ = δ := by
        rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]

end SampleUniqueness

/-! ### Exercise 6.30(b)–(c): Exact Word RAM learning in `O(n)^{3ℓ}` and `O(n)^{3ℓ} · log(1/δ)` -/

section WordRAMLearning

/-- Explicit word encoding `ZMod 2 ≃ Fin 2` for `FieldElimination.program` over `𝔽₂`. -/
@[expose] def zmod2EquivFin2 : ZMod 2 ≃ Fin 2 :=
  (ZMod.finEquiv 2).toEquiv.symm

/-- Monomial-evaluation design matrix for sample inputs `x : Fin m → BitString n`: entry `(i, j)`
evaluates the `j`-th degree-`≤ ℓ` monomial at `x i`. -/
@[expose] noncomputable def monomialMatrix (n ℓ : ℕ) {m : ℕ} (x : Fin m → BitString n) :
    Matrix (Fin m) (Fin (monomialCount n ℓ)) (ZMod 2) :=
  fun i j => monomial (ZMod 2) (monomialEquiv n ℓ j).val (x i)

/-- Matrix-vector multiplication by `monomialMatrix n ℓ x` evaluates `evalLowDegreePoly n ℓ c` at
every sample point `x i`. -/
theorem mulVec_monomialMatrix (n ℓ : ℕ) {m : ℕ} (x : Fin m → BitString n)
    (c : Fin (monomialCount n ℓ) → ZMod 2) (i : Fin m) :
    (monomialMatrix n ℓ x *ᵥ c) i = evalLowDegreePoly n ℓ c (x i) := by
  simp [Matrix.mulVec, dotProduct, monomialMatrix, evalLowDegreePoly, mul_comm]

/-- For `p ∈ lowDegree (ZMod 2) (Fin n) ℓ`, the linear system
`monomialMatrix n ℓ x *ᵥ c = fun i => p (x i)` has a unique solution iff `p` is uniquely determined
among degree-`≤ ℓ` `𝔽₂`-polynomials by its values on `x`. -/
theorem existsUnique_mulVec_monomialMatrix_iff {n ℓ m : ℕ} {p : BitString n → ZMod 2}
    (hp : p ∈ lowDegree (ZMod 2) (Fin n) ℓ) (x : Fin m → BitString n) :
    (∃! c, monomialMatrix n ℓ x *ᵥ c = fun i => p (x i)) ↔
      ∀ q ∈ lowDegree (ZMod 2) (Fin n) ℓ, (∀ i, q (x i) = p (x i)) → q = p := by
  obtain ⟨cp, hcp⟩ := mem_lowDegree_iff_exists_evalLowDegreePoly.1 hp
  have hcp_sol : monomialMatrix n ℓ x *ᵥ cp = fun i => p (x i) :=
    funext fun i => (mulVec_monomialMatrix n ℓ x cp i).trans (congrFun hcp (x i))
  constructor
  · rintro ⟨c₀, _, hc₀u⟩ q hq hagree
    obtain ⟨cq, hcq⟩ := mem_lowDegree_iff_exists_evalLowDegreePoly.1 hq
    have hcq_sol : monomialMatrix n ℓ x *ᵥ cq = fun i => p (x i) :=
      funext fun i => (mulVec_monomialMatrix n ℓ x cq i).trans
        ((congrFun hcq (x i)).trans (hagree i))
    have hce : cq = cp := (hc₀u cq hcq_sol).trans (hc₀u cp hcp_sol).symm
    rw [← hcq, hce, hcp]
  · intro huniq
    refine ⟨cp, hcp_sol, fun c hc => ?_⟩
    have hagree : ∀ i, evalLowDegreePoly n ℓ c (x i) = p (x i) := fun i =>
      (mulVec_monomialMatrix n ℓ x c i).symm.trans (congrFun hc i)
    have hce : evalLowDegreePoly n ℓ c = p :=
      huniq _ (evalLowDegreePoly_mem_lowDegree n ℓ c) hagree
    exact evalLowDegreePoly_injective n ℓ (hce.trans hcp.symm)

/-- **Word RAM execution and exact recovery for degree-`≤ ℓ` `𝔽₂`-polynomials**
[O'Donnell, Exercise 6.30(b), p. 167][ODonnell2014]: when `monomialCount n ℓ ≤ m`, running
`FieldElimination.program` (via `FieldElimination.solve_tall`) on the sample system
`system (monomialMatrix n ℓ x) (fun i => p (x i)) 1` terminates within
`FieldElimination.cost m (2 * m) (monomialCount n ℓ)` instructions, always reports consistency
(`failed = 0`), sets `rankReg = monomialCount n ℓ` iff the sample uniquely determines `p`, and on
`rankReg = monomialCount n ℓ` writes every exact monomial coefficient of `p` to the output block
(`Outputs`). -/
theorem wordRAM_exactLearn_lowDegree_exec {n ℓ m w : ℕ} {p : BitString n → ZMod 2}
    (hp : p ∈ lowDegree (ZMod 2) (Fin n) ℓ) (hNm : monomialCount n ℓ ≤ m)
    (x : Fin m → BitString n) {state : Cslib.WordRAM.Data 22}
    (hinput : Input zmod2EquivFin2
      (system (s := monomialCount n ℓ) (monomialMatrix n ℓ x) (fun i => p (x i)) 1)
      m (m + monomialCount n ℓ) state)
    (hw : Cslib.WordRAM.Fits w
      (room (2 ^ 4) m (m + monomialCount n ℓ) (monomialCount n ℓ))) :
    ∃ y, Cslib.WordRAM.ExecWithin w program state y (cost m (2 * m) (monomialCount n ℓ)) ∧
      y.regs failed = 0 ∧
      (y.regs rankReg = monomialCount n ℓ ↔
        ∀ q ∈ lowDegree (ZMod 2) (Fin n) ℓ, (∀ i, q (x i) = p (x i)) → q = p) ∧
      (y.regs rankReg = monomialCount n ℓ →
        ∀ c, evalLowDegreePoly n ℓ c = p → Outputs zmod2EquivFin2 m (monomialCount n ℓ) y c) := by
  obtain ⟨cp, hcp⟩ := mem_lowDegree_iff_exists_evalLowDegreePoly.1 hp
  have hcp_sol : monomialMatrix n ℓ x *ᵥ cp = fun i => p (x i) :=
    funext fun i => (mulVec_monomialMatrix n ℓ x cp i).trans (congrFun hcp (x i))
  obtain ⟨y, hexec, hfail, hout, huniq⟩ := solve_tall hNm hinput hw
  have hfail0 : y.regs failed = 0 := hfail.2 ⟨cp, hcp_sol⟩
  refine ⟨y, hexec, hfail0, ?_, ?_⟩
  · rw [← existsUnique_mulVec_monomialMatrix_iff hp x, ← huniq]
    simp [hfail0]
  · intro hfull c hc
    obtain ⟨z, hz_sol, hz_out⟩ := hout hfail0
    obtain ⟨c₀, _, hc₀u⟩ := huniq.1 ⟨hfail0, hfull⟩
    have hc_sol : monomialMatrix n ℓ x *ᵥ c = fun i => p (x i) :=
      funext fun i => (mulVec_monomialMatrix n ℓ x c i).trans (congrFun hc (x i))
    have hzc : z = c := (hc₀u z hz_sol).trans (hc₀u c hc_sol).symm
    exact hzc ▸ hz_out

/-- Sample budget for constant-confidence (`9 / 10`) exact learning in Exercise 6.30(b). -/
@[expose] noncomputable def sampleCountConst (n ℓ : ℕ) : ℕ :=
  Nat.ceil (2 * (2 : ℝ) ^ ℓ * ((n : ℝ) ^ ℓ + Real.log 10))

/-- Sample budget per independent trial (confidence `1 / 2`) for Exercise 6.30(c). -/
@[expose] noncomputable def sampleCountHalf (n ℓ : ℕ) : ℕ :=
  Nat.ceil (2 * (2 : ℝ) ^ ℓ * ((n : ℝ) ^ ℓ + Real.log 2))

/-- Number of independent trials for confidence `1 - δ` in Exercise 6.30(c). -/
@[expose] noncomputable def trialCount (δ : ℝ) : ℕ :=
  max 1 (Nat.ceil (Real.log (1 / δ) / Real.log 2))

/-- For all `n, ℓ : ℕ`, `sampleCountHalf n ℓ` is at least `monomialCount n ℓ` (tall system). -/
theorem monomialCount_le_sampleCountHalf (n ℓ : ℕ) :
    monomialCount n ℓ ≤ sampleCountHalf n ℓ := by
  have h21 : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hN0 : monomialCount 0 ℓ = 1 := by
      rw [monomialCount, card_filter_card_le_eq_sum_choose, Fintype.card_fin, sum_range_succ']
      simp
    rw [hN0]
    have h0 : (0 : ℝ) ≤ (0 : ℝ) ^ ℓ := by positivity
    have hle : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ ℓ * ((0 : ℝ) ^ ℓ + Real.log 2) := by nlinarith
    exact Nat.cast_le (α := ℝ).1 (by simpa [sampleCountHalf] using hle.trans (Nat.le_ceil _))
  · have hN : (monomialCount n ℓ : ℝ) ≤ 2 * (n : ℝ) ^ ℓ := by
      exact_mod_cast monomialCount_le_two_mul_pow hn
    have hn0 : (0 : ℝ) ≤ (n : ℝ) ^ ℓ := by positivity
    have hle : (monomialCount n ℓ : ℝ) ≤ 2 * (2 : ℝ) ^ ℓ * ((n : ℝ) ^ ℓ + Real.log 2) := by
      nlinarith
    exact Nat.cast_le (α := ℝ).1 (hle.trans (Nat.le_ceil _))

/-- For all `n, ℓ : ℕ`, `sampleCountConst n ℓ` is at least `monomialCount n ℓ` (tall system). -/
theorem monomialCount_le_sampleCountConst (n ℓ : ℕ) :
    monomialCount n ℓ ≤ sampleCountConst n ℓ := by
  refine (monomialCount_le_sampleCountHalf n ℓ).trans (Nat.ceil_mono ?_)
  have hlog : Real.log 2 ≤ Real.log 10 := Real.log_le_log (by norm_num) (by norm_num)
  have h2pos : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ ℓ := by positivity
  nlinarith

/-- Shared probability bound that `monomialMatrix n ℓ x *ᵥ c = fun i => p (x i)` fails to have a
unique solution on `m` uniform examples. -/
private theorem uniform_not_existsUnique_mulVec_monomialMatrix_le {n ℓ m : ℕ} {δ : ℝ}
    {p : BitString n → ZMod 2} (hδ0 : 0 < δ) (hp : p ∈ lowDegree (ZMod 2) (Fin n) ℓ)
    (hm : 2 * (2 : ℝ) ^ ℓ * ((n : ℝ) ^ ℓ + Real.log (1 / δ)) ≤ m) :
    (PMF.uniformOfFintype (Fin m → BitString n)).toOuterMeasure
        {x | ¬ ∃! c, monomialMatrix n ℓ x *ᵥ c = fun i => p (x i)} ≤
      ENNReal.ofReal δ := by
  have heq : {x : Fin m → BitString n |
        ¬ ∃! c, monomialMatrix n ℓ x *ᵥ c = fun i => p (x i)} =
      {x | ∃ q ∈ lowDegree (ZMod 2) (Fin n) ℓ, q ≠ p ∧ ∀ j, q (x j) = p (x j)} := by
    ext x
    simp only [Set.mem_ofPred_eq, existsUnique_mulVec_monomialMatrix_iff hp x]
    push Not
    exact ⟨fun ⟨q, hq, hall, hqp⟩ => ⟨q, hq, hqp, hall⟩,
      fun ⟨q, hq, hqp, hall⟩ => ⟨q, hq, hall, hqp⟩⟩
  rw [heq]
  exact uniform_exists_ne_forall_eq_le_of_sample_bound hδ0 hp hm

/-- **Exercise 6.30(b) success probability** [O'Donnell, Exercise 6.30(b), p. 167][ODonnell2014]:
on `sampleCountConst n ℓ` uniform examples, `FieldElimination.program` fails to reach full rank
(equivalently, fails to uniquely determine and recover `p` with error `0`) with probability at most
`1 / 10`. -/
theorem uniform_sampleCountConst_failure_le {n ℓ : ℕ} {p : BitString n → ZMod 2}
    (hp : p ∈ lowDegree (ZMod 2) (Fin n) ℓ) :
    (PMF.uniformOfFintype (Fin (sampleCountConst n ℓ) → BitString n)).toOuterMeasure
        {x | ¬ ∃! c, monomialMatrix n ℓ x *ᵥ c = fun i => p (x i)} ≤
      ENNReal.ofReal (1 / 10) := by
  have hm : 2 * (2 : ℝ) ^ ℓ * ((n : ℝ) ^ ℓ + Real.log (1 / (1 / 10 : ℝ))) ≤
      sampleCountConst n ℓ := by
    simpa [sampleCountConst] using
      Nat.le_ceil (2 * (2 : ℝ) ^ ℓ * ((n : ℝ) ^ ℓ + Real.log 10))
  exact uniform_not_existsUnique_mulVec_monomialMatrix_le (by norm_num) hp hm

/-- Shared cubic upper bound on `FieldElimination.cost m (2 * m) N` when `m ≤ c * 2^ℓ * n^ℓ`. -/
private theorem cost_lowDegree_le_of_sample_le {n ℓ m c : ℕ} (hn : 1 ≤ n)
    (hm : m ≤ c * 2 ^ ℓ * n ^ ℓ) :
    cost m (2 * m) (monomialCount n ℓ) ≤
      (c * c * 138 + c * 45 + 8) * 4 ^ ℓ * n ^ (3 * ℓ) := by
  have hN : monomialCount n ℓ ≤ 2 * n ^ ℓ := monomialCount_le_two_mul_pow hn
  have hn1 : 1 ≤ n ^ ℓ := Nat.one_le_pow ℓ n (by omega)
  have hN1 : monomialCount n ℓ + 1 ≤ 3 * n ^ ℓ := by omega
  have hn2 : n ^ ℓ * n ^ ℓ = n ^ (2 * ℓ) := by rw [← pow_add, two_mul]
  have hprod : 2 * m * (monomialCount n ℓ + 1) * 23 ≤
      c * 138 * 2 ^ ℓ * n ^ (2 * ℓ) := by
    calc 2 * m * (monomialCount n ℓ + 1) * 23
        ≤ 2 * (c * 2 ^ ℓ * n ^ ℓ) * (3 * n ^ ℓ) * 23 :=
          Nat.mul_le_mul_right 23 (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm) hN1)
      _ = c * 138 * 2 ^ ℓ * (n ^ ℓ * n ^ ℓ) := by ring
      _ = c * 138 * 2 ^ ℓ * n ^ (2 * ℓ) := by rw [hn2]
  have hlin : 10 * monomialCount n ℓ + 25 ≤ 45 * 2 ^ ℓ * n ^ (2 * ℓ) := by
    have h1 : 1 ≤ 2 ^ ℓ * n ^ (2 * ℓ) := Nat.mul_pos (by positivity) (Nat.pow_pos (by omega))
    have h2 : n ^ ℓ ≤ 2 ^ ℓ * n ^ (2 * ℓ) := by
      calc n ^ ℓ ≤ n ^ (2 * ℓ) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ 2 ^ ℓ * n ^ (2 * ℓ) := Nat.le_mul_of_pos_left _ (by positivity)
    calc 10 * monomialCount n ℓ + 25
        ≤ 10 * (2 * n ^ ℓ) + 25 := by omega
      _ ≤ 20 * (2 ^ ℓ * n ^ (2 * ℓ)) + 25 * (2 ^ ℓ * n ^ (2 * ℓ)) := by nlinarith
      _ = 45 * 2 ^ ℓ * n ^ (2 * ℓ) := by ring
  have h4 : 2 ^ ℓ * 2 ^ ℓ = 4 ^ ℓ := by
    rw [← mul_pow]
    norm_num
  have h3 : n ^ ℓ * n ^ (2 * ℓ) = n ^ (3 * ℓ) := by
    rw [← pow_add, show ℓ + 2 * ℓ = 3 * ℓ by omega]
  have h8 : 8 ≤ 8 * (2 ^ ℓ * 2 ^ ℓ) * (n ^ ℓ * n ^ (2 * ℓ)) := by
    have h41 : 1 ≤ (2 ^ ℓ * 2 ^ ℓ) * (n ^ ℓ * n ^ (2 * ℓ)) :=
      Nat.mul_pos (by positivity) (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
    nlinarith
  calc cost m (2 * m) (monomialCount n ℓ)
      = m * (2 * m * (monomialCount n ℓ + 1) * 23 + (10 * monomialCount n ℓ + 25)) + 8 := by
          unfold cost
          ring
    _ ≤ (c * 2 ^ ℓ * n ^ ℓ) *
          (c * 138 * 2 ^ ℓ * n ^ (2 * ℓ) + 45 * 2 ^ ℓ * n ^ (2 * ℓ)) +
          8 * (2 ^ ℓ * 2 ^ ℓ) * (n ^ ℓ * n ^ (2 * ℓ)) :=
        Nat.add_le_add (Nat.mul_le_mul hm (Nat.add_le_add hprod hlin)) h8
    _ = (c * c * 138 + c * 45 + 8) * (2 ^ ℓ * 2 ^ ℓ) * (n ^ ℓ * n ^ (2 * ℓ)) := by ring
    _ = (c * c * 138 + c * 45 + 8) * 4 ^ ℓ * n ^ (3 * ℓ) := by rw [h4, h3]

/-- **Exercise 6.30(b) `O(n)^{3ℓ}` Word RAM running-time bound**
[O'Donnell, Exercise 6.30(b), p. 167][ODonnell2014]: for all `1 ≤ n` and `ℓ : ℕ`, solving the
`sampleCountConst n ℓ`-example system on the standard Word RAM via `solve_tall` takes at most
`11600 * 4 ^ ℓ * n ^ (3 * ℓ)` instructions (`O(n)^{3ℓ}` for fixed `ℓ`). -/
theorem cost_lowDegree_const_le {n ℓ : ℕ} (hn : 1 ≤ n) :
    cost (sampleCountConst n ℓ) (2 * sampleCountConst n ℓ) (monomialCount n ℓ) ≤
      11600 * 4 ^ ℓ * n ^ (3 * ℓ) := by
  have hlog10 : Real.log 10 ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he := Real.exp_one_gt_d9
    have hpow : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 3
    rw [← Real.exp_natCast_mul] at hpow
    norm_num at hpow ⊢
    linarith
  have hm : sampleCountConst n ℓ ≤ 9 * 2 ^ ℓ * n ^ ℓ := by
    refine Nat.ceil_le.2 ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ ℓ := one_le_pow₀ (by exact_mod_cast hn)
    have h21 : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
    cast_nlinarith
  exact (cost_lowDegree_le_of_sample_le hn hm).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

/-- **Exercise 6.30(c) multi-trial Word RAM execution**
[O'Donnell, Exercise 6.30(c), p. 167][ODonnell2014]: running `FieldElimination.program` across `T`
independent sample batches of size `m ≥ monomialCount n ℓ` completes every trial within
`cost m (2 * m) (monomialCount n ℓ)` instructions (total `T * cost m (2 * m) (monomialCount n ℓ)`),
sets `failed = 0` on every trial, achieves `rankReg = monomialCount n ℓ` on some trial iff some
batch uniquely determines `p`, and guarantees exact zero-error coefficient recovery (`Outputs`) on
every trial where `rankReg = monomialCount n ℓ`. -/
theorem wordRAM_boosted_exactLearn_lowDegree_exec {n ℓ m w T : ℕ} {p : BitString n → ZMod 2}
    (hp : p ∈ lowDegree (ZMod 2) (Fin n) ℓ) (hNm : monomialCount n ℓ ≤ m)
    (xs : Fin T → Fin m → BitString n) (states : Fin T → Cslib.WordRAM.Data 22)
    (hinputs : ∀ t, Input zmod2EquivFin2
      (system (s := monomialCount n ℓ) (monomialMatrix n ℓ (xs t)) (fun i => p (xs t i)) 1)
      m (m + monomialCount n ℓ) (states t))
    (hw : Cslib.WordRAM.Fits w
      (room (2 ^ 4) m (m + monomialCount n ℓ) (monomialCount n ℓ))) :
    ∃ ys : Fin T → Cslib.WordRAM.Data 22,
      (∀ t, Cslib.WordRAM.ExecWithin w program (states t) (ys t)
        (cost m (2 * m) (monomialCount n ℓ))) ∧
      (∀ t, (ys t).regs failed = 0) ∧
      ((∃ t, (ys t).regs rankReg = monomialCount n ℓ) ↔
        ∃ t, ∃! c, monomialMatrix n ℓ (xs t) *ᵥ c = fun i => p (xs t i)) ∧
      (∀ t, (ys t).regs rankReg = monomialCount n ℓ →
        ∀ c, evalLowDegreePoly n ℓ c = p →
          Outputs zmod2EquivFin2 m (monomialCount n ℓ) (ys t) c) := by
  have hall : ∀ t, ∃ y,
      Cslib.WordRAM.ExecWithin w program (states t) y (cost m (2 * m) (monomialCount n ℓ)) ∧
      y.regs failed = 0 ∧
      (y.regs rankReg = monomialCount n ℓ ↔
        ∃! c, monomialMatrix n ℓ (xs t) *ᵥ c = fun i => p (xs t i)) ∧
      (y.regs rankReg = monomialCount n ℓ →
        ∀ c, evalLowDegreePoly n ℓ c = p →
          Outputs zmod2EquivFin2 m (monomialCount n ℓ) y c) := fun t => by
    obtain ⟨y, hexec, hfail, hrank, hout⟩ :=
      wordRAM_exactLearn_lowDegree_exec hp hNm (xs t) (hinputs t) hw
    exact ⟨y, hexec, hfail, hrank.trans (existsUnique_mulVec_monomialMatrix_iff hp (xs t)).symm,
      hout⟩
  choose ys hexec hfail hrank hout using hall
  exact ⟨ys, hexec, hfail, exists_congr hrank, hout⟩

/-- **Exercise 6.30(c) confidence boosting to `1 - δ`**
[O'Donnell, Exercise 6.30(c), p. 167][ODonnell2014]: running `trialCount δ` independent trials
of `FieldElimination.program` on batches of size `sampleCountHalf n ℓ` and selecting any full-rank
trial (`rankReg = monomialCount n ℓ`) fails to recover `p` exactly with probability at most `δ` for
all `n, ℓ : ℕ`, and `0 < δ`. -/
theorem uniform_boosted_lowDegree_failure_le {n ℓ : ℕ} {δ : ℝ} {p : BitString n → ZMod 2}
    (hδ0 : 0 < δ) (hp : p ∈ lowDegree (ZMod 2) (Fin n) ℓ) :
    (PMF.uniformOfFintype
        (Fin (trialCount δ) → Fin (sampleCountHalf n ℓ) → BitString n)).toOuterMeasure
        {xs | ∀ t, ¬ ∃! c, monomialMatrix n ℓ (xs t) *ᵥ c = fun i => p (xs t i)} ≤
      ENNReal.ofReal δ := by
  rw [← PMF.iid_uniformOfFintype]
  let bad : Set (Fin (sampleCountHalf n ℓ) → BitString n) :=
    {x | ¬ ∃! c, monomialMatrix n ℓ x *ᵥ c = fun i => p (x i)}
  change (PMF.iid _ (trialCount δ)).toOuterMeasure {xs | ∀ t, xs t ∈ bad} ≤ _
  rw [PMF.toOuterMeasure_iid_forall]
  have hm : 2 * (2 : ℝ) ^ ℓ * ((n : ℝ) ^ ℓ + Real.log (1 / (1 / 2 : ℝ))) ≤
      sampleCountHalf n ℓ := by
    simpa [sampleCountHalf] using
      Nat.le_ceil (2 * (2 : ℝ) ^ ℓ * ((n : ℝ) ^ ℓ + Real.log 2))
  have hbad : (PMF.uniformOfFintype (Fin (sampleCountHalf n ℓ) → BitString n)).toOuterMeasure bad ≤
      ENNReal.ofReal (1 / 2) :=
    uniform_not_existsUnique_mulVec_monomialMatrix_le (by norm_num) hp hm
  refine (pow_le_pow_left hbad (trialCount δ)).trans ?_
  rw [← ENNReal.ofReal_pow (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hT : Real.log (1 / δ) / Real.log 2 ≤ trialCount δ :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hTlog : Real.log (1 / δ) ≤ (trialCount δ : ℝ) * Real.log 2 :=
    (div_le_iff₀ hlog2pos).1 hT
  calc ((1 / 2 : ℝ)) ^ trialCount δ
      = Real.exp (-(trialCount δ : ℝ) * Real.log 2) := by
        rw [neg_mul, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log (by norm_num), one_div,
          inv_pow]
    _ ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.2 (by linarith)
    _ = δ := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]

/-- **Exercise 6.30(c) `O(n)^{3ℓ} · log(1 / δ)` Word RAM running-time bound**
[O'Donnell, Exercise 6.30(c), p. 167][ODonnell2014]: for all `1 ≤ n`, `ℓ : ℕ`, and `0 < δ ≤ 1 / 2`,
the total Word RAM instruction count across all `trialCount δ` trials is at most
`11100 * 4 ^ ℓ * n ^ (3 * ℓ) * Real.log (1 / δ)`. -/
theorem boosted_lowDegree_cost_le {n ℓ : ℕ} {δ : ℝ} (hn : 1 ≤ n)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (trialCount δ * cost (sampleCountHalf n ℓ) (2 * sampleCountHalf n ℓ)
        (monomialCount n ℓ) : ℝ) ≤
      11100 * (4 : ℝ) ^ ℓ * (n : ℝ) ^ (3 * ℓ) * Real.log (1 / δ) := by
  have hlog2_lt : Real.log 2 ≤ 1 := le_of_lt (Real.log_two_lt_d9.trans (by norm_num))
  have hlog2_gt : (2 / 3 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hm : sampleCountHalf n ℓ ≤ 5 * 2 ^ ℓ * n ^ ℓ := by
    refine Nat.ceil_le.2 ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ ℓ := one_le_pow₀ (by exact_mod_cast hn)
    have h21 : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
    cast_nlinarith
  have hcost : (cost (sampleCountHalf n ℓ) (2 * sampleCountHalf n ℓ)
      (monomialCount n ℓ) : ℝ) ≤ 3700 * (4 : ℝ) ^ ℓ * (n : ℝ) ^ (3 * ℓ) := by
    have hc := (cost_lowDegree_le_of_sample_le hn hm).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 5 * 5 * 138 + 5 * 45 + 8 ≤ 3700)))
    exact_mod_cast hc
  have hge1 : 1 ≤ Real.log (1 / δ) / Real.log 2 := by
    rw [one_le_div (by linarith)]
    exact Real.log_le_log (by norm_num) ((le_div_iff₀ hδ0).2 (by linarith))
  have hT_le : (trialCount δ : ℝ) ≤ 3 * Real.log (1 / δ) := by
    have hceil : (Nat.ceil (Real.log (1 / δ) / Real.log 2) : ℝ) ≤
        Real.log (1 / δ) / Real.log 2 + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by linarith))
    have hmax : trialCount δ = Nat.ceil (Real.log (1 / δ) / Real.log 2) :=
      max_eq_right (Nat.one_le_iff_ne_zero.2 fun h0 => by
        have := Nat.le_ceil (Real.log (1 / δ) / Real.log 2)
        rw [h0, Nat.cast_zero] at this
        linarith)
    rw [hmax]
    have h2x : Real.log (1 / δ) / Real.log 2 + 1 ≤ 2 * (Real.log (1 / δ) / Real.log 2) := by
      linarith
    have h23 : 2 * (Real.log (1 / δ) / Real.log 2) ≤ 3 * Real.log (1 / δ) := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      have hlogδ : 0 ≤ Real.log (1 / δ) := by
        have := (one_le_div (by linarith : (0 : ℝ) < Real.log 2)).1 hge1
        linarith
      nlinarith
    exact hceil.trans (h2x.trans h23)
  have hcost_nn : 0 ≤ (cost (sampleCountHalf n ℓ) (2 * sampleCountHalf n ℓ)
      (monomialCount n ℓ) : ℝ) := Nat.cast_nonneg _
  have hlogδ : 0 ≤ Real.log (1 / δ) := by
    have := (one_le_div (by linarith : (0 : ℝ) < Real.log 2)).1 hge1
    linarith
  have h4n : 0 ≤ (4 : ℝ) ^ ℓ * (n : ℝ) ^ (3 * ℓ) := by positivity
  calc (trialCount δ * cost (sampleCountHalf n ℓ) (2 * sampleCountHalf n ℓ)
          (monomialCount n ℓ) : ℝ)
      ≤ (3 * Real.log (1 / δ)) * (3700 * (4 : ℝ) ^ ℓ * (n : ℝ) ^ (3 * ℓ)) :=
        mul_le_mul hT_le hcost hcost_nn (by linarith)
    _ = 11100 * (4 : ℝ) ^ ℓ * (n : ℝ) ^ (3 * ℓ) * Real.log (1 / δ) := by ring

end WordRAMLearning

end Cslib.MachineLearning.UniformLearning
