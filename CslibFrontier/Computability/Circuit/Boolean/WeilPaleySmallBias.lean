/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ExtractorLearningLowerBound
public import CslibFrontier.Computability.BranchingProgram.ForbesKelleyPRG
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.KaneWilliamsB
public import CslibFrontier.Computability.Communication.Discrepancy
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
public import CslibFrontier.Foundations.NumberTheory.StepanovCharacterSum
public import CslibFrontier.Probability.PMF
public import CslibFrontier.Probability.SmallBias
public import CslibFrontier.Probability.SmallBias.AlmostIndependent
public import CslibFrontier.Probability.SmallBias.ViolaLowDegree
public import CslibFrontier.Probability.StatisticalDistance
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.FieldTheory.Finite.GaloisField
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Mul
import Mathlib.Data.Fintype.Parity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Character Sums to Paley Pseudorandomness, Asymmetric Discrepancy, and Small-Bias Reductions

This module develops multiplicative quadratic and Artin–Schreier additive character-sum predicates
(in `namespace Cslib.Circuits.Boolean.WeilPaleySmallBias`), wraps pre-existing Stepanov bounds from
`CslibFrontier.Foundations.NumberTheory.StepanovCharacterSum`, and proves unconditional and
conditional reductions to Paley graph pseudorandomness, asymmetric two-party communication
complexity, read-once branching-program learning, small-bias spaces, width-2 ROBP fooling,
low-degree polynomial fooling, and `MAJ ∘ THR ∘ THR` circuit lower bounds.

## Main definitions

* `WeilSquarefreeCharBound`: multiplicative quadratic character-sum bound on split monic squarefree
  products `∏ y ∈ U, (x - y)`.
* `ShortIntervalSquarefreeCharBound`: short-interval multiplicative quadratic character-sum bound
  on split monic squarefree products of degree at most `d` over `ZMod p`.
* `WeilArtinSchreierBound`: Artin–Schreier additive character-sum bound over finite
  `ZMod 2`-fields.
* `paleyGraph`, `paleySignMatrix`, `paleyBool`: the Paley graph, its signed adjacency matrix
  `S u v = χ(v - u)`, and its Boolean indicator `decide (IsSquare (x - a))`.
* `legendreSmallBiasGen`: single-prime Legendre small-bias generator (Construction 2 of
  [AlonGoldreichHastadPeralta1992]).
* `cauchyTraceSmallBiasGen`, `cauchyTraceKaneWilliamsRows`: exact-`2 ^ t`-seed Artin–Schreier
  Cauchy-trace small-bias generator and its Kane–Williams row table.

## Main results

* `weilSquarefreeCharBound_stepanov`, `shortIntervalSquarefreeCharBound_univ_stepanov`,
  `weilArtinSchreierBound_stepanov`: unconditional full-field discharges wrapping pre-existing
  theorems in `CslibFrontier.Foundations.NumberTheory.StepanovCharacterSum`
  (`weilArtinSchreierBound_stepanov` specializes at `p = 2`).
* `paleyGraph_isRegularOfDegree`, `paleyGraphIsoCompl`, `paleySignMatrix_sq_eq`,
  `paleyGraph_clique_card_le_sqrt`, `paleyGraph_indepSet_card_le_sqrt`: Paley graph regularity,
  self-complementarity, exact Gram identity `S * S = |F| • 1 - J`, and tight `≤ √|F|` clique and
  independence bounds.
* `paleyGraph_kExtension_abs_sub_le`, `karatsuba_paley_bipartite_moment_le`: conditional
  Graham–Spencer / Bollobás–Thomason `k`-extension and Karatsuba `2k`-th moment asymmetric
  bipartite character-sum bounds under `WeilSquarefreeCharBound` (unconditionally discharged at
  `C = 16` for `ringChar F ≠ 2` via `weilSquarefreeCharBound_stepanov`).
* `discrepancy_paleyBool_pow_le`, `paleyBool_asymmetric_publicCoin_comm_lower_bound`,
  `paleyBool_asymmetric_publicCoin_comm_lower_bound_of_disjoint`: conditional asymmetric
  weak-source public-coin communication lower bounds for `paleyBool` under
  `WeilSquarefreeCharBound` (unconditionally discharged at `C = 16` for `ringChar F ≠ 2`), breaking
  the Lindsey / [ChorGoldreich1988] `H_∞(A) + H_∞(B) > log₂ |F|` barrier.
* `paleyBool_secondMoment_eq`, `paleyBool_secondMoment_le`, `isSecondMomentExtractor_paleyBool`,
  `paleyLearning_memory_sample_lower_bound`: unconditional Paley second-moment extractor identity
  and `Ω((log |F|)²)`-memory vs. `|F|^Ω(1)`-sample `ReadOnceProgram` hidden-shift learning lower
  bound via `CslibFrontier.Computability.BranchingProgram.ExtractorLearningLowerBound`.
* `isKWiseSmallBias_legendreSmallBiasGen`, `isKWiseSmallBias_legendreShortIntervalGen`,
  `exists_isKWiseIndependent_dist_le_legendreShortIntervalGen`,
  `isKWiseSmallBias_cauchyTraceSmallBiasGen`, `isSmallBias_cauchyTraceSmallBiasGen`: conditional
  character-sum small-bias and almost `k`-wise independence reductions, unconditionally discharged
  on full fields via Stepanov. For proper short intervals `I ⊂ ZMod p` (`|I| ≤ p / 2`, where
  Parseval forces `δ ≤ 1 / 2` asymptotically for fixed `C` and `d ≥ 1`), classical Burgess (1962)
  gives `δ > 0` at `|I| ≥ p ^ (1 / 4 + η)` only for `d = 1` (trivial for `1`-wise bias), whereas
  for `d ≥ 2` Pólya–Vinogradov + Weil applies only above `|I| ≫ d * √p * log p` (`p ^ (1 / 2 + η)`)
  and sub-`√p` uniform `|U| ≤ d` cancellation remains a strictly stronger conjectural premise.
* `cauchyTraceSmallBiasGen_fools_widthTwo_robp`,
  `cauchyTraceSmallBiasGen_xor_fools_lowDegree`,
  `isSmallBias_cauchyTraceKaneWilliamsRows_of_weil`,
  `size_ge_of_threshold_eval_eq_cauchyTraceKaneWilliamsB`,
  `wireCount_ge_of_threshold_eval_eq_cauchyTraceKaneWilliamsB`: unconditional width-2 any-order
  ROBP fooling ([ForbesKelley2018]), degree-`d` `ZMod 2`-polynomial fooling ([Viola2009]), and
  `MAJ ∘ THR ∘ THR` gate/wire lower bounds ([KaneWilliams2016]).

## References

* [A. Weil, *On Some Exponential Sums*][Weil1948]
* [R. Lidl and H. Niederreiter, *Finite Fields*][LidlNiederreiter1997]
* [N. Alon and J. H. Spencer, *The Probabilistic Method*][AlonSpencer2016]
* [N. Alon, O. Goldreich, J. Håstad, and R. Peralta, *Simple Constructions of Almost `k`-wise
  Independent Random Variables*][AlonGoldreichHastadPeralta1992]
* [B. Chor and O. Goldreich, *Unbiased Bits from Sources of Weak Randomness and Probabilistic
  Communication Complexity*][ChorGoldreich1988]
* [M. A. Forbes and Z. Kelley, *Pseudorandom Generators for Read-Once Branching Programs, in Any
  Order*][ForbesKelley2018]
* [E. Viola, *The Sum of D Small-Bias Generators Fools Polynomials of Degree D*][Viola2009]
* [D. M. Kane and R. Williams, *Super-Linear Gate and Super-Quadratic Wire Lower Bounds for
  Depth-Two and Depth-Three Threshold Circuits*][KaneWilliams2016]
* [R. Raz, *Fast Learning Requires Good Memory: A Time-Space Lower Bound for Parity
  Learning*][Raz2018]
* [S. Garg, R. Raz, and A. Tal, *Extractor-Based Time-Space Lower Bounds for
  Learning*][GargRazTal2018]
-/

public section

namespace Cslib.Circuits.Boolean.WeilPaleySmallBias

open Finset Matrix Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open Cslib.BranchingPrograms Cslib.BranchingPrograms.Learning
open Cslib.Communication Cslib.Circuits.Boolean Cslib.Circuits.Boolean.WeightedThreshold
open scoped BigOperators

/-! ### Section 1: Character-sum premises and Stepanov wrapper discharges -/

/-- Multiplicative quadratic character-sum bound on split monic squarefree products
`∏ y ∈ U, (x - y)` over a finite field `F`. -/
@[expose] def WeilSquarefreeCharBound (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (C α : ℝ) : Prop :=
  ∀ U : Finset F, U.Nonempty →
    |∑ x : F, (quadraticChar F (∏ y ∈ U, (x - y)) : ℝ)| ≤
      C * (U.card : ℝ) * (Fintype.card F : ℝ) ^ α

/-- Short-interval multiplicative quadratic character-sum bound on split monic squarefree products
of degree at most `d` over `ZMod p`.

* **(a) `d = 1`:** Classical Burgess (1962) establishes nontrivial cancellation `δ > 0` for
  `|I| ≥ p ^ (1 / 4 + η)` on single linear character sums `∑ x ∈ I, χ(x - y)` (primary-source
  locators not verified; note `1`-wise `0`-bias trivially uses a 1-bit seed `{0^n, 1^n}`).
* **(b) `d ≥ 2`:** Standard Pólya–Vinogradov + Weil applies only above `|I| ≫ d * √p * log p`
  (exponent `1 / 2 + η`); uniform `|U| ≤ d` (`d ≥ 2`) cancellation below `√p` (e.g.
  `|I| ≥ p ^ (1 / 4 + η)`) is a strictly stronger conjectural hypothesis not proved by Burgess
  (1962).
* **(c) Parseval ceiling:** Exact Parseval `∑ y : ZMod p, (∑ x ∈ I, χ(x - y)) ^ 2 = |I| * (p - |I|)`
  makes `δ ≤ 1 / 2` asymptotically necessary for fixed `C`, `d ≥ 1`, and `|I| ≤ p / 2`. -/
@[expose] def ShortIntervalSquarefreeCharBound (p : ℕ) [Fact p.Prime] (I : Finset (ZMod p))
    (d : ℕ) (C δ : ℝ) : Prop :=
  ∀ U : Finset (ZMod p), U.Nonempty → U.card ≤ d →
    |∑ x ∈ I, (quadraticChar (ZMod p) (∏ y ∈ U, (x - y)) : ℝ)| ≤
      C * (U.card : ℝ) * (I.card : ℝ) ^ (1 - δ)

/-- Artin–Schreier additive character-sum bound on trace-pole linear combinations over a finite
`ZMod 2`-field `F`. -/
@[expose] def WeilArtinSchreierBound (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (C : ℝ) : Prop :=
  ∀ U : Finset F, U.Nonempty →
    ‖∑ x : F, (ZMod.stdAddChar (∑ y ∈ U, Algebra.trace (ZMod 2) F ((x - y)⁻¹)) : ℂ)‖ ≤
      C * (U.card : ℝ) * (Real.sqrt (Fintype.card F) + 1)

/-- Unconditional wrapper discharging `WeilSquarefreeCharBound F 16 (1 / 2)` from
`FiniteField.abs_sum_quadraticChar_prod_sub_le`. -/
theorem weilSquarefreeCharBound_stepanov {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) : WeilSquarefreeCharBound F 16 (1 / 2) := by
  intro U hU
  rw [← Real.sqrt_eq_rpow]
  exact FiniteField.abs_sum_quadraticChar_prod_sub_le hF hU

/-- Unconditional full-field wrapper discharging `ShortIntervalSquarefreeCharBound` at
`I = Finset.univ`, `C = 16`, `δ = 1 / 2` via `FiniteField.abs_sum_quadraticChar_prod_sub_le`. -/
theorem shortIntervalSquarefreeCharBound_univ_stepanov {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (d : ℕ) : ShortIntervalSquarefreeCharBound p Finset.univ d 16 (1 / 2) := by
  intro U hU _
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp
  have hexp : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [Finset.card_univ, hexp, ← Real.sqrt_eq_rpow]
  exact FiniteField.abs_sum_quadraticChar_prod_sub_le hchar hU

/-- Unconditional discharge of `WeilArtinSchreierBound F 128` via Stepanov's Artin–Schreier
additive character-sum bound (`FiniteField.norm_sum_stdAddChar_trace_inv_sub_le` at `p = 2`). -/
theorem weilArtinSchreierBound_stepanov {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] : WeilArtinSchreierBound F 128 := by
  classical
  intro U hU
  let u : F → ZMod 2 := fun y => if y ∈ U then 1 else 0
  have hu_supp : Finset.univ.filter (fun y : F => u y ≠ 0) = U := by
    ext y
    simp only [u, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hy : y ∈ U <;> simp [hy]
  have hu_norm : hammingNorm u = U.card := by
    change (Finset.univ.filter fun y : F => u y ≠ 0).card = U.card
    rw [hu_supp]
  have hu1 : 1 ≤ hammingNorm u := by
    rw [hu_norm]
    exact Finset.card_pos.mpr hU
  have hsum_eq : ∀ x : F,
      ∑ y : F, Algebra.trace (ZMod 2) F ((x - y)⁻¹) * u y =
        ∑ y ∈ U, Algebra.trace (ZMod 2) F ((x - y)⁻¹) := by
    intro x
    rw [← Finset.sum_subset (Finset.subset_univ U)]
    · refine Finset.sum_congr rfl fun y hy => ?_
      simp only [u, hy, ↓reduceIte, mul_one]
    · intro y _ hy
      simp only [u, hy, ↓reduceIte, mul_zero]
  have hbd := FiniteField.norm_sum_stdAddChar_trace_inv_sub_le (p := 2) u hu1
  simp_rw [hsum_eq] at hbd
  rw [hu_norm] at hbd
  have h128 : (16 : ℝ) * ((2 : ℕ) : ℝ) ^ 3 = 128 := by norm_num
  simpa only [h128] using hbd

/-! ### Section 2: Paley graph, exact Gram identity `S * S = |F| • 1 - J`, and clique bound -/

private theorem ringChar_ne_two_of_card_mod_four {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 1) : ringChar F ≠ 2 := by
  intro h2
  have heven := FiniteField.even_card_of_char_two h2
  omega

private theorem isSquare_neg_one_of_card_mod_four {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 1) : IsSquare (-1 : F) :=
  FiniteField.isSquare_neg_one_iff.mpr (by omega)

private theorem quadraticChar_neg_one_of_card_mod_four {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hq : Fintype.card F % 4 = 1) : quadraticChar F (-1) = 1 :=
  (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
    (isSquare_neg_one_of_card_mod_four hq)

/-- The Paley graph on a finite field `F` with `|F| ≡ 1 [MOD 4]`: two distinct elements `u ≠ v`
are adjacent iff `v - u` is a square in `F`. -/
@[expose] def paleyGraph (F : Type*) [Field F] [Fintype F] (hq : Fintype.card F % 4 = 1) :
    SimpleGraph F where
  Adj u v := u ≠ v ∧ IsSquare (v - u)
  symm := ⟨fun u v h => by
    refine ⟨h.left.symm, ?_⟩
    have hsub : u - v = (-1 : F) * (v - u) := by ring
    rw [hsub]
    exact (isSquare_neg_one_of_card_mod_four hq).mul h.right⟩
  loopless := ⟨fun _ h => h.left rfl⟩

/-- Adjacency characterization of `paleyGraph`. -/
@[simp] theorem paleyGraph_adj_iff {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 1) (u v : F) :
    (paleyGraph F hq).Adj u v ↔ u ≠ v ∧ IsSquare (v - u) :=
  Iff.rfl

/-- Decidable adjacency instance for `paleyGraph` over finite fields with decidable equality. -/
instance instDecidableRelPaleyGraphAdj {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) : DecidableRel (paleyGraph F hq).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ IsSquare (v - u)))

private theorem card_quadraticChar_eq_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) :
    (Finset.univ.filter fun d : F => quadraticChar F d = 1).card = (Fintype.card F - 1) / 2 := by
  let sPos := Finset.univ.filter fun d : F => quadraticChar F d = 1
  let sNeg := Finset.univ.filter fun d : F => quadraticChar F d = -1
  have hdisj : Disjoint sPos sNeg := by
    rw [Finset.disjoint_filter]
    intro d _ h1 h2
    omega
  have hunion : sPos ∪ sNeg = Finset.univ.erase (0 : F) := by
    ext d
    simp only [sPos, sNeg, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      true_and, and_true]
    constructor
    · rintro (h | h)
      · intro h0; rw [h0, quadraticChar_zero] at h; omega
      · intro h0; rw [h0, quadraticChar_zero] at h; omega
    · intro hd0
      exact quadraticChar_dichotomy hd0
  have hsum_card : sPos.card + sNeg.card = Fintype.card F - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
  have hsum_val : (∑ d : F, quadraticChar F d) = (sPos.card : ℤ) - (sNeg.card : ℤ) := by
    rw [← Finset.add_sum_erase Finset.univ (fun d : F => quadraticChar F d) (Finset.mem_univ 0),
      quadraticChar_zero, zero_add, ← hunion, Finset.sum_union hdisj]
    have h1 : ∑ d ∈ sPos, quadraticChar F d = (sPos.card : ℤ) := by
      have hc : ∀ d ∈ sPos, quadraticChar F d = 1 := fun d hd => (Finset.mem_filter.mp hd).right
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∑ d ∈ sNeg, quadraticChar F d = -(sNeg.card : ℤ) := by
      have hc : ∀ d ∈ sNeg, quadraticChar F d = -1 := fun d hd => (Finset.mem_filter.mp hd).right
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    rw [h1, h2, sub_eq_add_neg]
  have hzero := quadraticChar_sum_zero hF
  rw [hsum_val] at hzero
  have hodd := FiniteField.odd_card_of_char_ne_two hF
  have heq : sPos.card = sNeg.card := by omega
  change sPos.card = (Fintype.card F - 1) / 2
  omega

/-- The Paley graph on `F` (`|F| ≡ 1 [MOD 4]`) is `((|F| - 1) / 2)`-regular. -/
theorem paleyGraph_isRegularOfDegree {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) :
    (paleyGraph F hq).IsRegularOfDegree ((Fintype.card F - 1) / 2) := by
  intro u
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  rw [← card_quadraticChar_eq_one (ringChar_ne_two_of_card_mod_four hq)]
  refine Finset.card_bij (fun v _ => v - u) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, paleyGraph_adj_iff] at hv ⊢
    exact (quadraticChar_one_iff_isSquare (sub_ne_zero.mpr hv.left.symm)).mpr hv.right
  · intro v₁ _ v₂ _ h
    exact sub_left_inj.mp h
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    have hd0 : d ≠ 0 := by
      intro h0
      rw [h0, quadraticChar_zero] at hd
      omega
    refine ⟨d + u, ?_, by ring⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, paleyGraph_adj_iff]
    refine ⟨fun h => hd0 (by linear_combination -h), ?_⟩
    rw [add_sub_cancel_right]
    exact (quadraticChar_one_iff_isSquare hd0).mp hd

/-- Multiplication by any non-square `g : F` is a graph isomorphism from `paleyGraph F hq` to
its complement `(paleyGraph F hq)ᶜ`. -/
@[expose] def paleyGraphIsoCompl {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 1) {g : F} (hg : ¬IsSquare g) :
    paleyGraph F hq ≃g (paleyGraph F hq)ᶜ where
  toEquiv := Equiv.mulLeft₀ g (fun h0 => hg (h0 ▸ IsSquare.zero))
  map_rel_iff' := by
    classical
    intro u v
    have hg0 : g ≠ 0 := fun h0 => hg (h0 ▸ IsSquare.zero)
    have hχg : quadraticChar F g = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hg
    have hmul_ne : g * u ≠ g * v ↔ u ≠ v := not_congr (mul_right_inj' hg0)
    simp only [Equiv.mulLeft₀_apply, SimpleGraph.compl_adj, paleyGraph_adj_iff, hmul_ne, not_and]
    constructor
    · rintro ⟨huv, hnot⟩
      refine ⟨huv, ?_⟩
      have hvu : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
      have hnsq : ¬IsSquare (g * (v - u)) := by
        have h' := hnot huv
        rwa [← mul_sub] at h'
      have hχgv : quadraticChar F (g * (v - u)) = -1 :=
        quadraticChar_neg_one_iff_not_isSquare.mpr hnsq
      rw [map_mul, hχg] at hχgv
      have hχv : quadraticChar F (v - u) = 1 := by omega
      exact (quadraticChar_one_iff_isSquare hvu).mp hχv
    · rintro ⟨huv, hsq⟩
      refine ⟨huv, fun _ hgsq => ?_⟩
      have hvu : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
      have hχv : quadraticChar F (v - u) = 1 := (quadraticChar_one_iff_isSquare hvu).mpr hsq
      have hgsq' : IsSquare (g * (v - u)) := by rwa [mul_sub]
      have hχgv : quadraticChar F (g * (v - u)) = 1 :=
        (quadraticChar_one_iff_isSquare (mul_ne_zero hg0 hvu)).mpr hgsq'
      rw [map_mul, hχg, hχv] at hχgv
      omega

/-- Signed Paley adjacency matrix `S u v = (quadraticChar F (v - u) : ℝ)`. -/
@[expose] noncomputable def paleySignMatrix (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Matrix F F ℝ :=
  Matrix.of fun u v => (quadraticChar F (v - u) : ℝ)

/-- Entry formula for `paleySignMatrix`. -/
@[simp] theorem paleySignMatrix_apply {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (u v : F) : paleySignMatrix F u v = (quadraticChar F (v - u) : ℝ) :=
  rfl

/-- For `|F| ≡ 1 [MOD 4]`, `paleySignMatrix F` is symmetric. -/
theorem paleySignMatrix_transpose {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) : (paleySignMatrix F)ᵀ = paleySignMatrix F := by
  ext u v
  simp only [Matrix.transpose_apply, paleySignMatrix_apply]
  have hsub : u - v = (-1 : F) * (v - u) := by ring
  rw [hsub, map_mul, quadraticChar_neg_one_of_card_mod_four hq, one_mul]

private theorem jacobsthal_sum_field {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {c : F} (hc : c ≠ 0) :
    ∑ z : F, (quadraticChar F z : ℝ) * (quadraticChar F (z + c) : ℝ) = -1 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F)),
    quadraticChar_zero, Int.cast_zero, zero_mul, zero_add]
  have hrew : ∀ z ∈ Finset.univ.erase (0 : F),
      (quadraticChar F z : ℝ) * (quadraticChar F (z + c) : ℝ) =
        (quadraticChar F (1 + c * z⁻¹) : ℝ) := by
    intro z hz
    have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz).left
    have hfac : z * (z + c) = z ^ 2 * (1 + c * z⁻¹) := by field_simp [hz0]
    rw [← Int.cast_mul, ← map_mul, hfac, map_mul, quadraticChar_sq_one' hz0, one_mul]
  rw [Finset.sum_congr rfl hrew]
  have hbij : ∑ z ∈ Finset.univ.erase (0 : F), (quadraticChar F (1 + c * z⁻¹) : ℝ) =
      ∑ t ∈ Finset.univ.erase (1 : F), (quadraticChar F t : ℝ) := by
    refine Finset.sum_bij (fun z _ => 1 + c * z⁻¹) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro z hz
      have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz).left
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h1
      have hcz : c * z⁻¹ = 0 := by linear_combination h1
      exact (mul_ne_zero hc (inv_ne_zero hz0)) hcz
    · intro z₁ _ z₂ _ h
      have hinv : z₁⁻¹ = z₂⁻¹ := mul_left_cancel₀ hc (add_left_cancel h)
      exact inv_injective hinv
    · intro t ht
      have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp ht).left
      refine ⟨c * (t - 1)⁻¹, Finset.mem_erase.mpr ⟨mul_ne_zero hc (inv_ne_zero ht1),
        Finset.mem_univ _⟩, ?_⟩
      field_simp [hc, ht1]
      ring
  rw [hbij]
  have htot : (∑ t : F, (quadraticChar F t : ℝ)) = 0 := by
    rw [← Int.cast_sum, quadraticChar_sum_zero hF, Int.cast_zero]
  have hsplit := Finset.add_sum_erase Finset.univ (fun t : F => (quadraticChar F t : ℝ))
    (Finset.mem_univ (1 : F))
  rw [htot, map_one, Int.cast_one] at hsplit
  linarith

/-- **Exact Paley Gram identity**: for `|F| ≡ 1 [MOD 4]`, `S * S = |F| • 1 - J`. -/
theorem paleySignMatrix_sq_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) :
    paleySignMatrix F * paleySignMatrix F =
      (Fintype.card F : ℝ) • (1 : Matrix F F ℝ) - Matrix.of (fun _ _ => (1 : ℝ)) := by
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_four hq
  ext u v
  simp only [Matrix.mul_apply, paleySignMatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Matrix.of_apply]
  have hsym : ∀ w : F,
      (quadraticChar F (w - u) : ℝ) * (quadraticChar F (v - w) : ℝ) =
        (quadraticChar F (w - u) : ℝ) * (quadraticChar F (w - v) : ℝ) := by
    intro w
    have hsub : v - w = (-1 : F) * (w - v) := by ring
    rw [hsub, map_mul, quadraticChar_neg_one_of_card_mod_four hq, one_mul]
  rw [Finset.sum_congr rfl fun w _ => hsym w]
  have hshift : ∑ w : F, (quadraticChar F (w - u) : ℝ) * (quadraticChar F (w - v) : ℝ) =
      ∑ z : F, (quadraticChar F z : ℝ) * (quadraticChar F (z + (u - v)) : ℝ) := by
    refine Fintype.sum_equiv (Equiv.subRight u) _ _ fun w => ?_
    simp only [Equiv.subRight_apply]
    have harg : w - v = w - u + (u - v) := by ring
    rw [harg]
  rw [hshift]
  by_cases huv : u = v
  · subst huv
    simp only [sub_self, add_zero, ↓reduceIte, mul_one]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F)),
      quadraticChar_zero, Int.cast_zero, zero_mul, zero_add]
    have hone : ∀ z ∈ Finset.univ.erase (0 : F),
        (quadraticChar F z : ℝ) * (quadraticChar F z : ℝ) = 1 := by
      intro z hz
      have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz).left
      rw [← sq, ← Int.cast_pow, quadraticChar_sq_one hz0, Int.cast_one]
    rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
    rw [Nat.cast_sub hpos, Nat.cast_one]
  · simp only [huv, ↓reduceIte, mul_zero, zero_sub]
    exact jacobsthal_sum_field hF (sub_ne_zero.mpr huv)

private theorem paleySignMatrix_mulVec_norm_sq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) (v : F → ℝ) :
    ∑ u : F, (paleySignMatrix F *ᵥ v) u ^ 2 =
      (Fintype.card F : ℝ) * (∑ w : F, v w ^ 2) - (∑ w : F, v w) ^ 2 := by
  have hexp : ∀ u : F, (paleySignMatrix F *ᵥ v) u ^ 2 =
      ∑ w₁ : F, ∑ w₂ : F, v w₁ * v w₂ * (paleySignMatrix F w₁ u * paleySignMatrix F u w₂) := by
    intro u
    rw [Matrix.mulVec, dotProduct, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_
    have htr : paleySignMatrix F u w₁ = paleySignMatrix F w₁ u := by
      simpa only [Matrix.transpose_apply] using
        congrFun (congrFun (paleySignMatrix_transpose hq) w₁) u
    rw [htr]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap : ∀ w₁ : F,
      (∑ u : F, ∑ w₂ : F, v w₁ * v w₂ * (paleySignMatrix F w₁ u * paleySignMatrix F u w₂)) =
        ∑ w₂ : F, v w₁ * v w₂ * ((paleySignMatrix F * paleySignMatrix F) w₁ w₂) := by
    intro w₁
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w₂ _ => ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
  simp_rw [hswap, paleySignMatrix_sq_eq hq, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Matrix.of_apply]
  have hinner : ∀ w₁ : F,
      (∑ w₂ : F, v w₁ * v w₂ * ((Fintype.card F : ℝ) * (if w₁ = w₂ then 1 else 0) - 1)) =
        (Fintype.card F : ℝ) * v w₁ ^ 2 - v w₁ * ∑ w₂ : F, v w₂ := by
    intro w₁
    have hsplit : ∀ w₂ : F,
        v w₁ * v w₂ * ((Fintype.card F : ℝ) * (if w₁ = w₂ then 1 else 0) - 1) =
          (if w₁ = w₂ then (Fintype.card F : ℝ) * v w₁ ^ 2 else 0) - v w₁ * v w₂ := by
      intro w₂
      split_ifs with h
      · subst h; ring
      · ring
    rw [Finset.sum_congr rfl fun w₂ _ => hsplit w₂, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_univ w₁), Finset.mul_sum]
  simp_rw [hinner, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]

private theorem paleySignMatrix_quadForm_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) (v : F → ℝ) :
    ∑ u : F, v u * (paleySignMatrix F *ᵥ v) u ≤
      Real.sqrt (Fintype.card F) * (∑ u : F, v u ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (paleySignMatrix F *ᵥ v)
  have hnorm : ∑ u : F, (paleySignMatrix F *ᵥ v) u ^ 2 ≤
      (Fintype.card F : ℝ) * (∑ u : F, v u ^ 2) := by
    rw [paleySignMatrix_mulVec_norm_sq hq v]
    linarith [sq_nonneg (∑ w : F, v w)]
  have hv2 : 0 ≤ ∑ u : F, v u ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : (∑ u : F, v u * (paleySignMatrix F *ᵥ v) u) ^ 2 ≤
      (Real.sqrt (Fintype.card F) * (∑ u : F, v u ^ 2)) ^ 2 := by
    calc (∑ u : F, v u * (paleySignMatrix F *ᵥ v) u) ^ 2
        ≤ (∑ u : F, v u ^ 2) * (∑ u : F, (paleySignMatrix F *ᵥ v) u ^ 2) := hcs
      _ ≤ (∑ u : F, v u ^ 2) * ((Fintype.card F : ℝ) * (∑ u : F, v u ^ 2)) :=
          mul_le_mul_of_nonneg_left hnorm hv2
      _ = (Real.sqrt (Fintype.card F) * (∑ u : F, v u ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          ring
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) hv2)).right

private theorem paleySignMatrix_row_sum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) (u : F) : ∑ v : F, paleySignMatrix F u v = 0 := by
  have hshift : ∑ v : F, paleySignMatrix F u v = ∑ d : F, (quadraticChar F d : ℝ) :=
    Fintype.sum_equiv (Equiv.subRight u) _ _ fun _ => rfl
  rw [hshift, ← Int.cast_sum, quadraticChar_sum_zero (ringChar_ne_two_of_card_mod_four hq),
    Int.cast_zero]

/-- **Tight Paley clique bound**: every clique `K` of `paleyGraph F hq` satisfies
`|K| ≤ √|F|` (attained with equality by `𝔽₃ ⊆ 𝔽₉`). -/
theorem paleyGraph_clique_card_le_sqrt {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 1) {K : Finset F} (hK : (paleyGraph F hq).IsClique (K : Set F)) :
    (K.card : ℝ) ≤ Real.sqrt (Fintype.card F) := by
  classical
  rcases Nat.eq_zero_or_pos K.card with hk0 | hkpos
  · rw [hk0, Nat.cast_zero]
    exact Real.sqrt_nonneg _
  · set q : ℝ := (Fintype.card F : ℝ)
    set k : ℝ := (K.card : ℝ)
    have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
    have hk_pos : 0 < k := Nat.cast_pos.mpr hkpos
    let ind : F → ℝ := fun x => if x ∈ K then 1 else 0
    let v : F → ℝ := fun x => ind x - k / q
    have hind_sum : ∑ x : F, ind x = k := by
      simp only [ind, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, k]
    have hv_norm : ∑ x : F, v x ^ 2 = k * (1 - k / q) := by
      have hterm : ∀ x : F, v x ^ 2 = ind x - 2 * (k / q) * ind x + (k / q) ^ 2 := by
        intro x
        dsimp only [v, ind]
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hind_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hq_pos.ne']
      ring
    have hSv : ∀ u : F, (paleySignMatrix F *ᵥ v) u = (paleySignMatrix F *ᵥ ind) u := by
      intro u
      simp only [Matrix.mulVec, dotProduct, v, mul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_mul, paleySignMatrix_row_sum hq u, zero_mul, sub_zero]
    have hquad_eq : ∑ u : F, v u * (paleySignMatrix F *ᵥ v) u = k * (k - 1) := by
      have hcol : ∑ u : F, (paleySignMatrix F *ᵥ ind) u = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun w _ => ?_
        have hcol_w : ∑ u : F, paleySignMatrix F u w = 0 := by
          have htr : ∀ u : F, paleySignMatrix F u w = paleySignMatrix F w u := fun u => by
            simpa only [Matrix.transpose_apply] using
              (congrFun (congrFun (paleySignMatrix_transpose hq) u) w).symm
          simp_rw [htr]
          exact paleySignMatrix_row_sum hq w
        rw [← Finset.sum_mul, hcol_w, zero_mul]
      have hdrop : ∑ u : F, v u * (paleySignMatrix F *ᵥ v) u =
          ∑ u : F, ind u * (paleySignMatrix F *ᵥ ind) u := by
        simp_rw [hSv, v, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hcol, mul_zero,
          sub_zero]
      rw [hdrop]
      have hK_sum : ∑ u : F, ind u * (paleySignMatrix F *ᵥ ind) u =
          ∑ u ∈ K, ∑ w ∈ K, paleySignMatrix F u w := by
        simp only [Matrix.mulVec, dotProduct, ind]
        have hf : Finset.univ.filter (fun u : F => u ∈ K) = K := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hinner : ∀ u : F,
            (if u ∈ K then (1 : ℝ) else 0) *
              (∑ w : F, paleySignMatrix F u w * if w ∈ K then 1 else 0) =
              if u ∈ K then ∑ w ∈ K, paleySignMatrix F u w else 0 := by
          intro u
          split_ifs with hu
          · rw [one_mul]
            have hite : ∀ w : F,
                paleySignMatrix F u w * (if w ∈ K then (1 : ℝ) else 0) =
                  if w ∈ K then paleySignMatrix F u w else 0 := by
              intro w; split_ifs <;> ring
            simp_rw [hite, ← Finset.sum_filter, hf]
          · rw [zero_mul]
        simp_rw [hinner, ← Finset.sum_filter, hf]
      rw [hK_sum]
      have hdiag : ∀ u ∈ K, ∑ w ∈ K, paleySignMatrix F u w = k - 1 := by
        intro u hu
        rw [← Finset.add_sum_erase K _ hu, paleySignMatrix_apply, sub_self, quadraticChar_zero,
          Int.cast_zero, zero_add]
        have hone : ∀ w ∈ K.erase u, paleySignMatrix F u w = 1 := by
          intro w hw
          have hwu : w ≠ u := (Finset.mem_erase.mp hw).left
          have hwK : w ∈ K := (Finset.mem_erase.mp hw).right
          have hadj : (paleyGraph F hq).Adj u w := hK hu hwK hwu.symm
          rw [paleySignMatrix_apply]
          have hχ := (quadraticChar_one_iff_isSquare (sub_ne_zero.mpr hwu)).mpr hadj.right
          exact_mod_cast hχ
        rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_erase_of_mem hu, Nat.cast_sub hkpos, Nat.cast_one]
      rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul]
    have hbound := paleySignMatrix_quadForm_le hq v
    rw [hquad_eq, hv_norm] at hbound
    have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
    have hsq_sq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq_pos.le
    have hdiv : k - 1 ≤ Real.sqrt q * (1 - k / q) :=
      le_of_mul_le_mul_left (by linarith) hk_pos
    have hmul : (k - 1) * Real.sqrt q ≤ Real.sqrt q * (1 - k / q) * Real.sqrt q :=
      mul_le_mul_of_nonneg_right hdiv hsq_pos.le
    have hrhs : Real.sqrt q * (1 - k / q) * Real.sqrt q = q - k := by
      field_simp [hq_pos.ne']
      nlinarith [hsq_sq]
    rw [hrhs] at hmul
    nlinarith [hsq_sq]

/-- **Tight Paley independence bound**: every independent set `I` of `paleyGraph F hq`
satisfies `|I| ≤ √|F|`. -/
theorem paleyGraph_indepSet_card_le_sqrt {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 1) {I : Finset F} (hI : (paleyGraph F hq)ᶜ.IsClique (I : Set F)) :
    (I.card : ℝ) ≤ Real.sqrt (Fintype.card F) := by
  obtain ⟨g, hg⟩ := FiniteField.exists_nonsquare (ringChar_ne_two_of_card_mod_four hq)
  let iso : (paleyGraph F hq)ᶜ ≃g paleyGraph F hq :=
    (paleyGraphIsoCompl hq hg).symm
  let K : Finset F := I.map iso.toEquiv.toEmbedding
  have hK : (paleyGraph F hq).IsClique (K : Set F) := by
    intro u hu v hv huv
    simp only [K, Finset.coe_map, Set.mem_image, Finset.mem_coe] at hu hv
    obtain ⟨u', hu', rfl⟩ := hu
    obtain ⟨v', hv', rfl⟩ := hv
    have huv' : u' ≠ v' := fun h => huv (congrArg iso.toEquiv h)
    exact iso.map_rel_iff.mpr (hI hu' hv' huv')
  have hcard : K.card = I.card := Finset.card_map _
  simpa only [hcard] using paleyGraph_clique_card_le_sqrt hq hK

/-! ### Section 3: Paley `k`-extension and Karatsuba `2k`-th moment asymmetric discrepancy -/

private theorem sum_powerset_card {α : Type*} (S : Finset α) (hS : 1 ≤ S.card) :
    ∑ U ∈ S.powerset, (U.card : ℝ) = (S.card : ℝ) * (2 : ℝ) ^ (S.card - 1) := by
  classical
  have hnat : ∑ U ∈ S.powerset, U.card = S.card * 2 ^ (S.card - 1) := by
    induction S using Finset.induction_on with
    | empty => simp at hS
    | insert a s ha ih =>
      rcases Finset.eq_empty_or_nonempty s with rfl | hs
      · have hia : insert a (∅ : Finset α) = {a} := rfl
        have hp : ({a} : Finset α).powerset = {∅, {a}} := by
          ext U
          simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton,
            Finset.subset_singleton_iff]
        rw [hia, hp, Finset.sum_pair (Finset.singleton_nonempty a).ne_empty.symm]
        simp
      · have hs1 : 1 ≤ s.card := Finset.card_pos.mpr hs
        have hpow : (insert a s).powerset = s.powerset ∪ s.powerset.image (insert a) :=
          Finset.powerset_insert s a
        have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
          rw [Finset.disjoint_left]
          intro U hU1 hU2
          obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hU2
          exact ha (Finset.mem_powerset.mp hU1 (Finset.mem_insert_self a V))
        have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset α)) := by
          intro U₁ hU₁ U₂ hU₂ h
          have ha1 : a ∉ U₁ := fun hmem => ha (Finset.mem_powerset.mp hU₁ hmem)
          have ha2 : a ∉ U₂ := fun hmem => ha (Finset.mem_powerset.mp hU₂ hmem)
          have her := congrArg (fun T : Finset α => T.erase a) h
          simpa only [Finset.erase_insert ha1, Finset.erase_insert ha2] using her
        rw [hpow, Finset.sum_union hdisj, Finset.sum_image hinj]
        have hcard_ins : ∀ U ∈ s.powerset, (insert a U).card = U.card + 1 := by
          intro U hU
          exact Finset.card_insert_of_notMem fun hmem => ha (Finset.mem_powerset.mp hU hmem)
        rw [Finset.sum_congr rfl hcard_ins, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_powerset, smul_eq_mul, mul_one, ih hs1,
          Finset.card_insert_of_notMem ha, Nat.add_sub_cancel]
        have hpow_split : 2 ^ s.card = 2 * 2 ^ (s.card - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hs1, pow_succ']
        rw [hpow_split]
        ring
  exact_mod_cast hnat

/-- **Paley `k`-extension property** (conditional on `WeilSquarefreeCharBound F C (1 / 2)`,
unconditionally discharged at `C = 16` via `weilSquarefreeCharBound_stepanov`; after
Graham–Spencer 1971 and Bollobás–Thomason 1981, primary-source locators not verified; see
[AlonSpencer2016]): the number of vertices outside disjoint `A, B` adjacent to all of `A` and none
of `B` deviates from `(|F| - k) / 2 ^ k` by at most `C * (k / 2) * √|F| + k / 2`, where
`k = |A| + |B|`. -/
theorem paleyGraph_kExtension_abs_sub_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) {C : ℝ} (hW : WeilSquarefreeCharBound F C (1 / 2))
    {A B : Finset F} (hdisj : Disjoint A B) (hAB : 1 ≤ A.card + B.card) :
    |((Finset.univ.filter fun x : F => x ∉ A ∧ x ∉ B ∧
        (∀ a ∈ A, (paleyGraph F hq).Adj x a) ∧
          (∀ b ∈ B, ¬(paleyGraph F hq).Adj x b)).card : ℝ) -
      ((Fintype.card F : ℝ) - (A.card + B.card : ℝ)) / (2 : ℝ) ^ (A.card + B.card)| ≤
      (C * ((A.card + B.card : ℝ) / 2)) * Real.sqrt (Fintype.card F) +
        (A.card + B.card : ℝ) / 2 := by
  let S : Finset F := A ∪ B
  let k : ℕ := A.card + B.card
  have hSk : S.card = k := Finset.card_union_of_disjoint hdisj
  let sgn : F → ℝ := fun y => if y ∈ A then 1 else -1
  let P : F → ℝ := fun x => ∏ y ∈ S, (sgn y * (quadraticChar F (x - y) : ℝ) + 1)
  let W : Finset F := Finset.univ.filter fun x : F => x ∉ A ∧ x ∉ B ∧
    (∀ a ∈ A, (paleyGraph F hq).Adj x a) ∧ (∀ b ∈ B, ¬(paleyGraph F hq).Adj x b)
  have hχ_sym : ∀ x y : F, quadraticChar F (y - x) = quadraticChar F (x - y) := by
    intro x y
    have hsub : y - x = (-1 : F) * (x - y) := by ring
    rw [hsub, map_mul, quadraticChar_neg_one_of_card_mod_four hq, one_mul]
  have hP_outside : ∀ x ∈ Finset.univ \ S, P x = if x ∈ W then (2 : ℝ) ^ k else 0 := by
    intro x hx
    have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).right
    have hxA : x ∉ A := fun h => hxS (Finset.mem_union_left B h)
    have hxB : x ∉ B := fun h => hxS (Finset.mem_union_right A h)
    by_cases hxW : x ∈ W
    · rw [ite_eq_left hxW]
      have hprop := (Finset.mem_filter.mp hxW).right
      have hfac : ∀ y ∈ S, sgn y * (quadraticChar F (x - y) : ℝ) + 1 = 2 := by
        intro y hy
        rcases Finset.mem_union.mp hy with hyA | hyB
        · have hadj : x ≠ y ∧ IsSquare (y - x) :=
            (paleyGraph_adj_iff hq x y).mp (hprop.right.right.left y hyA)
          have hyx : y - x ≠ 0 := sub_ne_zero.mpr hadj.left.symm
          have hχ : quadraticChar F (x - y) = 1 := by
            rw [← hχ_sym]; exact (quadraticChar_one_iff_isSquare hyx).mpr hadj.right
          simp only [sgn, hyA, ↓reduceIte, hχ, Int.cast_one]
          norm_num
        · have hyA : y ∉ A := Finset.disjoint_right.mp hdisj hyB
          have hxy : x ≠ y := fun h => hxB (h ▸ hyB)
          have hnadj := hprop.right.right.right y hyB
          have hnsq : ¬IsSquare (y - x) := fun hsq =>
            hnadj ((paleyGraph_adj_iff hq x y).mpr ⟨hxy, hsq⟩)
          have hχ : quadraticChar F (x - y) = -1 := by
            rw [← hχ_sym]; exact quadraticChar_neg_one_iff_not_isSquare.mpr hnsq
          simp only [sgn, hyA, ↓reduceIte, hχ, Int.cast_neg, Int.cast_one]
          norm_num
      rw [show P x = ∏ _y ∈ S, (2 : ℝ) from Finset.prod_congr rfl hfac, Finset.prod_const, hSk]
    · rw [ite_eq_right hxW]
      have hfail : (∃ a ∈ A, ¬(paleyGraph F hq).Adj x a) ∨
          (∃ b ∈ B, (paleyGraph F hq).Adj x b) := by
        by_contra h
        push Not at h
        exact hxW (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxA, hxB, h.left, h.right⟩)
      rcases hfail with ⟨a, haA, hna⟩ | ⟨b, hbB, hb⟩
      · refine Finset.prod_eq_zero (Finset.mem_union_left B haA) ?_
        have hxa : x ≠ a := fun h => hxA (h ▸ haA)
        have hnsq : ¬IsSquare (a - x) := fun hsq => hna ((paleyGraph_adj_iff hq x a).mpr ⟨hxa, hsq⟩)
        have hχ : quadraticChar F (x - a) = -1 := by
          rw [← hχ_sym]; exact quadraticChar_neg_one_iff_not_isSquare.mpr hnsq
        simp only [sgn, haA, ↓reduceIte, hχ, Int.cast_neg, Int.cast_one]
        norm_num
      · refine Finset.prod_eq_zero (Finset.mem_union_right A hbB) ?_
        have hbA : b ∉ A := Finset.disjoint_right.mp hdisj hbB
        have hb' : x ≠ b ∧ IsSquare (b - x) := (paleyGraph_adj_iff hq x b).mp hb
        have hbx : b - x ≠ 0 := sub_ne_zero.mpr hb'.left.symm
        have hχ : quadraticChar F (x - b) = 1 := by
          rw [← hχ_sym]; exact (quadraticChar_one_iff_isSquare hbx).mpr hb'.right
        simp only [sgn, hbA, ↓reduceIte, hχ, Int.cast_one]
        norm_num
  have hsum_outside : ∑ x ∈ Finset.univ \ S, P x = (W.card : ℝ) * (2 : ℝ) ^ k := by
    rw [Finset.sum_congr rfl hP_outside]
    have hW_sub : W ⊆ Finset.univ \ S := by
      intro x hx
      have hprop := (Finset.mem_filter.mp hx).right
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
      intro hxS
      rcases Finset.mem_union.mp hxS with hxA | hxB
      · exact hprop.left hxA
      · exact hprop.right.left hxB
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hW_sub,
      Finset.sum_const, nsmul_eq_mul]
  have hP_inside : ∀ x ∈ S, |P x - 1| ≤ (2 : ℝ) ^ (k - 1) := by
    intro x hx
    have hfac_bd : ∀ y ∈ S.erase x,
        0 ≤ sgn y * (quadraticChar F (x - y) : ℝ) + 1 ∧
          sgn y * (quadraticChar F (x - y) : ℝ) + 1 ≤ 2 := by
      intro y hy
      have hxy : x - y ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hy).symm
      rcases quadraticChar_dichotomy hxy with hχ | hχ <;>
        · dsimp only [sgn]
          split_ifs <;> · simp only [hχ, Int.cast_one, Int.cast_neg]; norm_num
    have hPx_eq : P x = ∏ y ∈ S.erase x, (sgn y * (quadraticChar F (x - y) : ℝ) + 1) := by
      dsimp only [P]
      rw [← Finset.mul_prod_erase S _ hx, sub_self, quadraticChar_zero, Int.cast_zero, mul_zero,
        zero_add, one_mul]
    have hPx_nn : 0 ≤ P x := by
      rw [hPx_eq]
      exact Finset.prod_nonneg fun y hy => (hfac_bd y hy).left
    have hPx_le : P x ≤ (2 : ℝ) ^ (k - 1) := by
      rw [hPx_eq]
      calc ∏ y ∈ S.erase x, (sgn y * (quadraticChar F (x - y) : ℝ) + 1)
          ≤ ∏ _y ∈ S.erase x, (2 : ℝ) :=
            Finset.prod_le_prod₀ (fun y hy => (hfac_bd y hy).left)
              (fun y hy => (hfac_bd y hy).right)
        _ = (2 : ℝ) ^ (k - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem hx, hSk]
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := one_le_pow₀ (by norm_num)
    rw [abs_le]
    constructor <;> linarith
  have hP_expand : ∑ x : F, P x = (Fintype.card F : ℝ) +
      ∑ U ∈ S.powerset.erase ∅, (∏ y ∈ U, sgn y) *
        ∑ x : F, (quadraticChar F (∏ y ∈ U, (x - y)) : ℝ) := by
    have hpt : ∀ x : F, P x = ∑ U ∈ S.powerset,
        (∏ y ∈ U, sgn y) * (quadraticChar F (∏ y ∈ U, (x - y)) : ℝ) := by
      intro x
      dsimp only [P]
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, map_prod, Int.cast_prod]
    simp_rw [hpt]
    rw [Finset.sum_comm, ← Finset.add_sum_erase S.powerset _ (Finset.empty_mem_powerset S)]
    congr 1
    · simp only [Finset.prod_empty, map_one, Int.cast_one, mul_one, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
    · refine Finset.sum_congr rfl fun U _ => (Finset.mul_sum _ _ _).symm
  have hsum_split : ∑ x : F, P x = (W.card : ℝ) * (2 : ℝ) ^ k + ∑ x ∈ S, P x := by
    have huniv : (Finset.univ : Finset F) = (Finset.univ \ S) ∪ S := by
      ext x; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]
      tauto
    conv_lhs => rw [huniv]
    rw [Finset.sum_union disjoint_sdiff_self_left, hsum_outside]
  have hchar_bd : |∑ U ∈ S.powerset.erase ∅, (∏ y ∈ U, sgn y) *
        ∑ x : F, (quadraticChar F (∏ y ∈ U, (x - y)) : ℝ)| ≤
      C * (k : ℝ) * (2 : ℝ) ^ (k - 1) * Real.sqrt (Fintype.card F) := by
    calc |∑ U ∈ S.powerset.erase ∅, (∏ y ∈ U, sgn y) *
            ∑ x : F, (quadraticChar F (∏ y ∈ U, (x - y)) : ℝ)|
        ≤ ∑ U ∈ S.powerset.erase ∅, |(∏ y ∈ U, sgn y) *
            ∑ x : F, (quadraticChar F (∏ y ∈ U, (x - y)) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ U ∈ S.powerset.erase ∅, C * (U.card : ℝ) * Real.sqrt (Fintype.card F) := by
          refine Finset.sum_le_sum fun U hU => ?_
          have hU_ne : U.Nonempty := Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp hU).left
          have hsgn_abs : |∏ y ∈ U, sgn y| = 1 := by
            rw [Finset.abs_prod]
            have h1 : ∀ y ∈ U, |sgn y| = 1 := fun y _ => by
              dsimp only [sgn]; split_ifs <;> norm_num
            rw [Finset.prod_congr rfl h1, Finset.prod_const_one]
          rw [abs_mul, hsgn_abs, one_mul]
          simpa only [← Real.sqrt_eq_rpow] using hW U hU_ne
      _ = C * (∑ U ∈ S.powerset.erase ∅, (U.card : ℝ)) * Real.sqrt (Fintype.card F) := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = C * (k : ℝ) * (2 : ℝ) ^ (k - 1) * Real.sqrt (Fintype.card F) := by
          have her : ∑ U ∈ S.powerset.erase ∅, (U.card : ℝ) = ∑ U ∈ S.powerset, (U.card : ℝ) := by
            have hs := Finset.add_sum_erase S.powerset (fun U => (U.card : ℝ))
              (Finset.empty_mem_powerset S)
            simp only [Finset.card_empty, Nat.cast_zero, zero_add] at hs
            exact hs
          rw [her, sum_powerset_card S (hSk.symm ▸ hAB), hSk]
          ring
  have hbd_inside : |∑ x ∈ S, (P x - 1)| ≤ (k : ℝ) * (2 : ℝ) ^ (k - 1) := by
    calc |∑ x ∈ S, (P x - 1)|
        ≤ ∑ x ∈ S, |P x - 1| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ S, (2 : ℝ) ^ (k - 1) := Finset.sum_le_sum hP_inside
      _ = (k : ℝ) * (2 : ℝ) ^ (k - 1) := by rw [Finset.sum_const, nsmul_eq_mul, hSk]
  have hdiff_eq : (W.card : ℝ) * (2 : ℝ) ^ k - ((Fintype.card F : ℝ) - (k : ℝ)) =
      (∑ U ∈ S.powerset.erase ∅, (∏ y ∈ U, sgn y) *
        ∑ x : F, (quadraticChar F (∏ y ∈ U, (x - y)) : ℝ)) -
      ∑ x ∈ S, (P x - 1) := by
    have hS1 : ∑ x ∈ S, (P x - 1) = (∑ x ∈ S, P x) - (k : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hSk]
    linarith [hP_expand, hsum_split, hS1]
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2k_split : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq, pow_succ']
  have hscaled : |(W.card : ℝ) * (2 : ℝ) ^ k - ((Fintype.card F : ℝ) - (k : ℝ))| ≤
      C * (k : ℝ) * (2 : ℝ) ^ (k - 1) * Real.sqrt (Fintype.card F) +
        (k : ℝ) * (2 : ℝ) ^ (k - 1) := by
    rw [hdiff_eq]
    exact (abs_sub _ _).trans (add_le_add hchar_bd hbd_inside)
  have hLHS : |(W.card : ℝ) - ((Fintype.card F : ℝ) - (k : ℝ)) / (2 : ℝ) ^ k| =
      |(W.card : ℝ) * (2 : ℝ) ^ k - ((Fintype.card F : ℝ) - (k : ℝ))| / (2 : ℝ) ^ k := by
    have heq : (W.card : ℝ) - ((Fintype.card F : ℝ) - (k : ℝ)) / (2 : ℝ) ^ k =
        ((W.card : ℝ) * (2 : ℝ) ^ k - ((Fintype.card F : ℝ) - (k : ℝ))) / (2 : ℝ) ^ k := by
      field_simp [h2k_pos.ne']
    rw [heq, abs_div, abs_of_pos h2k_pos]
  have hcast_k : ((A.card + B.card : ℕ) : ℝ) = (A.card : ℝ) + (B.card : ℝ) := Nat.cast_add _ _
  change |(W.card : ℝ) - ((Fintype.card F : ℝ) - ((A.card : ℝ) + (B.card : ℝ))) / (2 : ℝ) ^ k| ≤ _
  rw [← hcast_k]
  change |(W.card : ℝ) - ((Fintype.card F : ℝ) - (k : ℝ)) / (2 : ℝ) ^ k| ≤
    (C * ((k : ℝ) / 2)) * Real.sqrt (Fintype.card F) + (k : ℝ) / 2
  rw [hLHS, div_le_iff₀ h2k_pos]
  calc |(W.card : ℝ) * (2 : ℝ) ^ k - ((Fintype.card F : ℝ) - (k : ℝ))|
      ≤ C * (k : ℝ) * (2 : ℝ) ^ (k - 1) * Real.sqrt (Fintype.card F) +
          (k : ℝ) * (2 : ℝ) ^ (k - 1) := hscaled
    _ = ((C * ((k : ℝ) / 2)) * Real.sqrt (Fintype.card F) + (k : ℝ) / 2) * (2 : ℝ) ^ k := by
        rw [h2k_split]; ring

private theorem doubleFactorial_odd_succ (k : ℕ) :
    Nat.doubleFactorial (2 * (k + 1) - 1) = (2 * k + 1) * Nat.doubleFactorial (2 * k - 1) := by
  cases k with
  | zero => decide
  | succ k =>
    have h1 : 2 * (k + 1 + 1) - 1 = (2 * k + 1) + 2 := by omega
    have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [h1, h2, Nat.doubleFactorial_add_two]
    ring

private theorem card_evenMult_tuples_le_doubleFactorial {α : Type*} [Fintype α] [DecidableEq α]
    (B : Finset α) :
    ∀ k : ℕ,
      ((Fintype.piFinset fun _ : Fin (2 * k) => B).filter fun y : Fin (2 * k) → α =>
          ∀ b : α, Even (Finset.univ.filter fun j : Fin (2 * k) => y j = b).card).card ≤
        Nat.doubleFactorial (2 * k - 1) * B.card ^ k
  | 0 => by
    calc ((Fintype.piFinset fun _ : Fin 0 => B).filter fun y : Fin 0 → α =>
            ∀ b : α, Even (Finset.univ.filter fun j : Fin 0 => y j = b).card).card
        ≤ (Fintype.piFinset fun _ : Fin 0 => B).card := Finset.card_filter_le _ _
      _ = 1 := by simp
      _ = Nat.doubleFactorial 0 * B.card ^ 0 := by norm_num [Nat.doubleFactorial]
  | k + 1 => by
    let Eprev : Finset (Fin (2 * k) → α) :=
      (Fintype.piFinset fun _ : Fin (2 * k) => B).filter fun z : Fin (2 * k) → α =>
        ∀ b : α, Even (Finset.univ.filter fun j : Fin (2 * k) => z j = b).card
    let Ecur : Finset (Fin (2 * (k + 1)) → α) :=
      (Fintype.piFinset fun _ : Fin (2 * (k + 1)) => B).filter fun y : Fin (2 * (k + 1)) → α =>
        ∀ b : α, Even (Finset.univ.filter fun j : Fin (2 * (k + 1)) => y j = b).card
    let ins : (Fin (2 * k + 1) × α × (Fin (2 * k) → α)) → (Fin (2 * (k + 1)) → α) :=
      fun ⟨i, b, z⟩ => Fin.cons b (i.insertNth b z)
    have hsub : Ecur ⊆ (Finset.univ ×ˢ (B ×ˢ Eprev)).image ins := by
      intro y hy
      obtain ⟨hyB, hyEven⟩ := Finset.mem_filter.mp hy
      have hy0B : y 0 ∈ B := Fintype.mem_piFinset.mp hyB 0
      have hmult0 : Even (Finset.univ.filter fun j : Fin (2 * (k + 1)) => y j = y 0).card :=
        hyEven (y 0)
      have h0mem : (0 : Fin (2 * (k + 1))) ∈
          Finset.univ.filter (fun j : Fin (2 * (k + 1)) => y j = y 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hcard_ge2 : 2 ≤ (Finset.univ.filter fun j : Fin (2 * (k + 1)) => y j = y 0).card := by
        obtain ⟨r, hr⟩ := hmult0
        have hpos : 0 < (Finset.univ.filter fun j : Fin (2 * (k + 1)) => y j = y 0).card :=
          Finset.card_pos.mpr ⟨0, h0mem⟩
        omega
      have hex_other : ∃ j : Fin (2 * (k + 1)), j ≠ 0 ∧ y j = y 0 := by
        have hne :
            ((Finset.univ.filter fun j : Fin (2 * (k + 1)) => y j = y 0).erase 0).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem h0mem]
          omega
        obtain ⟨j, hj⟩ := hne
        exact ⟨j, (Finset.mem_erase.mp hj).left,
          (Finset.mem_filter.mp (Finset.mem_erase.mp hj).right).right⟩
      obtain ⟨j₁, hj₁0, hj₁eq⟩ := hex_other
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hj₁0
      let z : Fin (2 * k) → α := fun j => y (i.succAbove j).succ
      have hz_mem : z ∈ Eprev := by
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j =>
          Fintype.mem_piFinset.mp hyB (i.succAbove j).succ, fun b => ?_⟩
        have hcount : (Finset.univ.filter fun j : Fin (2 * (k + 1)) => y j = b).card =
            (Finset.univ.filter fun j : Fin (2 * k) => z j = b).card +
              (if y 0 = b then 2 else 0) := by
          have hpair_ne : (0 : Fin (2 * (k + 1))) ≠ i.succ := (Fin.succ_ne_zero i).symm
          have hsplit : (Finset.univ : Finset (Fin (2 * (k + 1)))) =
              {0, i.succ} ∪ Finset.univ.image (fun j : Fin (2 * k) => (i.succAbove j).succ) := by
            ext m
            simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_image, true_and, true_iff]
            rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨m', rfl⟩
            · exact Or.inl (Or.inl rfl)
            · by_cases hm' : m' = i
              · exact Or.inl (Or.inr (congrArg Fin.succ hm'))
              · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hm'
                exact Or.inr ⟨j, rfl⟩
          have hdisj : Disjoint ({0, i.succ} : Finset (Fin (2 * (k + 1))))
              (Finset.univ.image (fun j : Fin (2 * k) => (i.succAbove j).succ)) := by
            rw [Finset.disjoint_left]
            intro m hm1 hm2
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm2
            rcases Finset.mem_insert.mp hm1 with h0 | hi
            · exact Fin.succ_ne_zero _ h0
            · exact i.succAbove_ne j (Fin.succ_inj.mp (Finset.mem_singleton.mp hi))
          have hinj : Function.Injective (fun j : Fin (2 * k) => (i.succAbove j).succ) :=
            Fin.succ_injective _ |>.comp (Fin.succAbove_right_injective)
          rw [hsplit, Finset.filter_union,
            Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _)
              (Finset.filter_subset _ _)), add_comm]
          congr 1
          · refine Finset.card_bij (fun m _ => Classical.choose (Finset.mem_image.mp
              (Finset.mem_filter.mp ‹_›).left)) ?_ ?_ ?_
            · intro m hm
              have hm_img := (Finset.mem_filter.mp hm).left
              have hm_eq := (Finset.mem_filter.mp hm).right
              have hspec := Classical.choose_spec (Finset.mem_image.mp hm_img)
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              dsimp only [z]
              rw [hspec.right]
              exact hm_eq
            · intro m₁ hm₁ m₂ hm₂ hch
              have hs1 := (Classical.choose_spec (Finset.mem_image.mp
                (Finset.mem_filter.mp hm₁).left)).right
              have hs2 := (Classical.choose_spec (Finset.mem_image.mp
                (Finset.mem_filter.mp hm₂).left)).right
              rw [← hs1, ← hs2, hch]
            · intro j hj
              refine ⟨(i.succAbove j).succ,
                Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j),
                  (Finset.mem_filter.mp hj).right⟩, ?_⟩
              have hspec := (Classical.choose_spec (Finset.mem_image.mp
                (Finset.mem_image_of_mem (fun j : Fin (2 * k) => (i.succAbove j).succ)
                  (Finset.mem_univ j)))).right
              exact hinj hspec
          · by_cases hb : y 0 = b
            · have hf : ({0, i.succ} : Finset (Fin (2 * (k + 1)))).filter (fun j => y j = b) =
                  {0, i.succ} := by
                ext m
                simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                  and_iff_left_iff_imp]
                rintro (rfl | rfl)
                · exact hb
                · rw [hj₁eq, hb]
              rw [ite_eq_left hb, hf, Finset.card_pair hpair_ne]
            · have hf : ({0, i.succ} : Finset (Fin (2 * (k + 1)))).filter (fun j => y j = b) =
                  ∅ := by
                ext m
                simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                  Finset.notMem_empty, iff_false, not_and]
                rintro (rfl | rfl)
                · exact hb
                · rw [hj₁eq]; exact hb
              rw [ite_eq_right hb, hf, Finset.card_empty]
        obtain ⟨r, hr⟩ := hyEven b
        rw [hcount] at hr
        split_ifs at hr with hb
        · exact ⟨r - 1, by omega⟩
        · exact ⟨r, by omega⟩
      refine Finset.mem_image.mpr ⟨(i, y 0, z),
        Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_product.mpr ⟨hy0B, hz_mem⟩⟩, ?_⟩
      funext m
      rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨m', rfl⟩
      · rfl
      · dsimp only [ins]
        rw [Fin.cons_succ]
        by_cases hm' : m' = i
        · subst hm'
          rw [Fin.insertNth_apply_same, hj₁eq]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hm'
          rw [Fin.insertNth_apply_succAbove]
    calc Ecur.card
        ≤ ((Finset.univ ×ˢ (B ×ˢ Eprev)).image ins).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ ×ˢ (B ×ˢ Eprev)).card := Finset.card_image_le
      _ = (2 * k + 1) * (B.card * Eprev.card) := by
          rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      _ ≤ (2 * k + 1) * (B.card * (Nat.doubleFactorial (2 * k - 1) * B.card ^ k)) := by
          gcongr
          exact card_evenMult_tuples_le_doubleFactorial B k
      _ = Nat.doubleFactorial (2 * (k + 1) - 1) * B.card ^ (k + 1) := by
          rw [doubleFactorial_odd_succ, pow_succ']
          ring

private theorem abs_sum_pow_even_le_card_pow_mul_sum_pow {α : Type*} (s : Finset α)
    (f : α → ℝ) {m : ℕ} (hm : 1 ≤ m) (heven : Even m) :
    |∑ x ∈ s, f x| ^ m ≤ (s.card : ℝ) ^ (m - 1) * ∑ x ∈ s, f x ^ m := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have hm0 : m ≠ 0 := by omega
    simp [zero_pow hm0]
  · have hs_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
    have hconv := (convexOn_pow m).map_sum_le (t := s)
      (w := fun _ => (s.card : ℝ)⁻¹) (p := fun x => |f x|)
      (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hs_pos.ne'])
      (fun _ _ => abs_nonneg _)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hconv
    have habs : |∑ x ∈ s, f x| ≤ ∑ x ∈ s, |f x| := Finset.abs_sum_le_sum_abs f s
    have hpow_le : |∑ x ∈ s, f x| ^ m ≤ (∑ x ∈ s, |f x|) ^ m :=
      pow_le_pow_left₀ (abs_nonneg _) habs m
    have hpow_s : (s.card : ℝ) ^ m = (s.card : ℝ) * (s.card : ℝ) ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
    have hmul := mul_le_mul_of_nonneg_left hconv (pow_nonneg hs_pos.le m)
    have hlhs : (s.card : ℝ) ^ m * ((s.card : ℝ)⁻¹ * ∑ x ∈ s, |f x|) ^ m =
        (∑ x ∈ s, |f x|) ^ m := by
      rw [mul_pow, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero m hs_pos.ne'), one_mul]
    have hrhs : (s.card : ℝ) ^ m * ((s.card : ℝ)⁻¹ * ∑ x ∈ s, |f x| ^ m) =
        (s.card : ℝ) ^ (m - 1) * ∑ x ∈ s, f x ^ m := by
      have hterm : ∀ x ∈ s, |f x| ^ m = f x ^ m := fun x _ => heven.pow_abs (f x)
      rw [Finset.sum_congr rfl hterm, hpow_s]
      field_simp [hs_pos.ne']
    rw [hlhs, hrhs] at hmul
    exact hpow_le.trans hmul

/-- **Karatsuba `2k`-th moment asymmetric bipartite character-sum bound** (conditional on
`WeilSquarefreeCharBound F C (1 / 2)`, unconditionally discharged at `C = 16` for `ringChar F ≠ 2`
via `weilSquarefreeCharBound_stepanov`; after Karatsuba 1970, primary-source locators not verified;
see [LidlNiederreiter1997]): for every `k ≥ 1` and `A, B : Finset F`,
`|∑ x ∈ A, ∑ y ∈ B, χ(x - y)| ^ (2 * k) ≤
|A| ^ (2 * k - 1) * ((2k - 1)!! * |B| ^ k * |F| + |B| ^ (2 * k) * (2k C √|F| + k))`. -/
theorem karatsuba_paley_bipartite_moment_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {C : ℝ} (hC : 0 ≤ C) (hW : WeilSquarefreeCharBound F C (1 / 2))
    (k : ℕ) (hk : 1 ≤ k) (A B : Finset F) :
    |∑ x ∈ A, ∑ y ∈ B, (quadraticChar F (x - y) : ℝ)| ^ (2 * k) ≤
      (A.card : ℝ) ^ (2 * k - 1) *
        (((Nat.doubleFactorial (2 * k - 1) : ℝ) * (B.card : ℝ) ^ k * (Fintype.card F : ℝ)) +
          (B.card : ℝ) ^ (2 * k) *
            (2 * (k : ℝ) * C * Real.sqrt (Fintype.card F) + (k : ℝ))) := by
  have h2k_ge1 : 1 ≤ 2 * k := by omega
  have h2k_even : Even (2 * k) := ⟨k, by ring⟩
  have hjensen := abs_sum_pow_even_le_card_pow_mul_sum_pow A
    (fun x => ∑ y ∈ B, (quadraticChar F (x - y) : ℝ)) h2k_ge1 h2k_even
  refine hjensen.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Nat.cast_nonneg _) _))
  have hextend : ∑ x ∈ A, (∑ y ∈ B, (quadraticChar F (x - y) : ℝ)) ^ (2 * k) ≤
      ∑ x : F, (∑ y ∈ B, (quadraticChar F (x - y) : ℝ)) ^ (2 * k) :=
    Finset.sum_le_univ_sum_of_nonneg fun x => h2k_even.pow_nonneg _
  refine hextend.trans ?_
  let Tuples : Finset (Fin (2 * k) → F) := Fintype.piFinset fun _ : Fin (2 * k) => B
  have hexpand : ∑ x : F, (∑ y ∈ B, (quadraticChar F (x - y) : ℝ)) ^ (2 * k) =
      ∑ y ∈ Tuples, ∑ x : F, ∏ j : Fin (2 * k), (quadraticChar F (x - y j) : ℝ) := by
    have hpt : ∀ x : F, (∑ y ∈ B, (quadraticChar F (x - y) : ℝ)) ^ (2 * k) =
        ∑ y ∈ Tuples, ∏ j : Fin (2 * k), (quadraticChar F (x - y j) : ℝ) := by
      intro x
      have hprod := Fintype.prod_sum (fun (_ : Fin (2 * k)) =>
        fun y : F => if y ∈ B then (quadraticChar F (x - y) : ℝ) else 0)
      have hlhs : ∏ _j : Fin (2 * k), ∑ y : F,
          (if y ∈ B then (quadraticChar F (x - y) : ℝ) else 0) =
          (∑ y ∈ B, (quadraticChar F (x - y) : ℝ)) ^ (2 * k) := by
        simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      rw [← hlhs, hprod]
      rw [← Finset.sum_subset (Finset.subset_univ Tuples)]
      · refine Finset.sum_congr rfl fun y hy => Finset.prod_congr rfl fun j _ => ?_
        rw [ite_eq_left (Fintype.mem_piFinset.mp hy j)]
      · intro y _ hy
        have hnot : ∃ j : Fin (2 * k), y j ∉ B := by
          by_contra hall
          push Not at hall
          exact hy (Fintype.mem_piFinset.mpr hall)
        obtain ⟨j, hj⟩ := hnot
        exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
    simp_rw [hpt]
    rw [Finset.sum_comm]
  rw [hexpand]
  let isDeg : (Fin (2 * k) → F) → Prop :=
    fun y => ∀ b : F, Even (Finset.univ.filter fun j : Fin (2 * k) => y j = b).card
  rw [← Finset.sum_filter_add_sum_filter_not Tuples isDeg]
  refine add_le_add ?_ ?_
  · have hdeg_term : ∀ y ∈ Tuples.filter isDeg,
        (∑ x : F, ∏ j : Fin (2 * k), (quadraticChar F (x - y j) : ℝ)) ≤ (Fintype.card F : ℝ) := by
      intro y _
      calc ∑ x : F, ∏ j : Fin (2 * k), (quadraticChar F (x - y j) : ℝ)
          ≤ ∑ _x : F, (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ => (le_abs_self _).trans ?_
            rw [Finset.abs_prod]
            calc ∏ j : Fin (2 * k), |(quadraticChar F (x - y j) : ℝ)|
                ≤ ∏ _j : Fin (2 * k), (1 : ℝ) := by
                  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
                  by_cases hz : x - y j = 0
                  · simp [hz]
                  · rcases quadraticChar_dichotomy hz with h | h <;> simp [h]
              _ = 1 := Finset.prod_const_one
        _ = (Fintype.card F : ℝ) := by simp
    calc ∑ y ∈ Tuples.filter isDeg,
          ∑ x : F, ∏ j : Fin (2 * k), (quadraticChar F (x - y j) : ℝ)
        ≤ ∑ _y ∈ Tuples.filter isDeg, (Fintype.card F : ℝ) := Finset.sum_le_sum hdeg_term
      _ = ((Tuples.filter isDeg).card : ℝ) * (Fintype.card F : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Nat.doubleFactorial (2 * k - 1) : ℝ) * (B.card : ℝ) ^ k) * (Fintype.card F : ℝ) := by
          gcongr
          exact_mod_cast card_evenMult_tuples_le_doubleFactorial B k
      _ = (Nat.doubleFactorial (2 * k - 1) : ℝ) * (B.card : ℝ) ^ k * (Fintype.card F : ℝ) := by
          ring
  · have hnondeg_term : ∀ y ∈ Tuples.filter (fun y => ¬isDeg y),
        (∑ x : F, ∏ j : Fin (2 * k), (quadraticChar F (x - y j) : ℝ)) ≤
          2 * (k : ℝ) * C * Real.sqrt (Fintype.card F) + (k : ℝ) := by
      intro y hy
      have hnot_deg : ¬isDeg y := (Finset.mem_filter.mp hy).right
      let img : Finset F := Finset.univ.image y
      let mult : F → ℕ := fun b => (Finset.univ.filter fun j : Fin (2 * k) => y j = b).card
      let U : Finset F := img.filter fun b => Odd (mult b)
      let E : Finset F := img.filter fun b => Even (mult b)
      have hU_ne : U.Nonempty := by
        have hex : ∃ b : F, ¬Even (mult b) := by
          by_contra hall
          push Not at hall
          exact hnot_deg hall
        obtain ⟨b, hb⟩ := hex
        have hodd : Odd (mult b) := Nat.not_even_iff_odd.mp hb
        have hpos : 0 < mult b := by obtain ⟨r, hr⟩ := hodd; omega
        obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
        refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ j,
          (Finset.mem_filter.mp hj).right⟩, hodd⟩⟩
      have hsum_mult : ∑ b ∈ img, mult b = 2 * k := by
        have h := Finset.card_eq_sum_card_fiberwise
          (s := (Finset.univ : Finset (Fin (2 * k)))) (t := img) (f := y)
          (fun j _ => Finset.mem_image_of_mem y (Finset.mem_univ j))
        simpa only [Finset.card_univ, Fintype.card_fin] using h.symm
      have hdisjUE : Disjoint U E := by
        rw [Finset.disjoint_filter]
        intro b _ ho he
        exact (Nat.not_even_iff_odd.mpr ho) he
      have hunionUE : U ∪ E = img := by
        ext b
        simp only [U, E, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hb
          rcases Nat.even_or_odd (mult b) with he | ho
          · exact Or.inr ⟨hb, he⟩
          · exact Or.inl ⟨hb, ho⟩
      have hU_card : U.card ≤ 2 * k := by
        have h1 : U.card ≤ ∑ b ∈ U, mult b := by
          calc U.card = ∑ _b ∈ U, 1 := by simp
            _ ≤ ∑ b ∈ U, mult b := Finset.sum_le_sum fun b hb => by
                obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hb).right; omega
        have h2 : ∑ b ∈ U, mult b ≤ ∑ b ∈ img, mult b :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        omega
      have hE_card : E.card ≤ k := by
        have h1 : 2 * E.card ≤ ∑ b ∈ E, mult b := by
          calc 2 * E.card = ∑ _b ∈ E, 2 := by simp [mul_comm]
            _ ≤ ∑ b ∈ E, mult b := Finset.sum_le_sum fun b hb => by
                have hb_img := (Finset.mem_filter.mp hb).left
                have hb_ev := (Finset.mem_filter.mp hb).right
                obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb_img
                have hpos : 0 < mult (y j) :=
                  Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
                obtain ⟨r, hr⟩ := hb_ev
                omega
        have h2 : ∑ b ∈ E, mult b ≤ ∑ b ∈ img, mult b :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        omega
      have hpt_prod : ∀ x : F,
          (∏ j : Fin (2 * k), (quadraticChar F (x - y j) : ℝ)) =
            if x ∈ E then 0 else (quadraticChar F (∏ b ∈ U, (x - b)) : ℝ) := by
        intro x
        have hfib := Finset.prod_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (Fin (2 * k)))) (t := img) (g := y)
          (fun j _ => Finset.mem_image_of_mem y (Finset.mem_univ j))
          (fun j => (quadraticChar F (x - y j) : ℝ))
        rw [← hfib]
        have hpow : ∀ b ∈ img,
            (∏ j ∈ Finset.univ.filter (fun j : Fin (2 * k) => y j = b),
              (quadraticChar F (x - y j) : ℝ)) =
              (quadraticChar F (x - b) : ℝ) ^ mult b := by
          intro b _
          have hc : ∀ j ∈ Finset.univ.filter (fun j : Fin (2 * k) => y j = b),
              (quadraticChar F (x - y j) : ℝ) = (quadraticChar F (x - b) : ℝ) := by
            intro j hj
            rw [(Finset.mem_filter.mp hj).right]
          rw [Finset.prod_congr rfl hc, Finset.prod_const]
        rw [Finset.prod_congr rfl hpow, ← hunionUE, Finset.prod_union hdisjUE]
        have hU_eq : ∏ b ∈ U, (quadraticChar F (x - b) : ℝ) ^ mult b =
            (quadraticChar F (∏ b ∈ U, (x - b)) : ℝ) := by
          rw [map_prod, Int.cast_prod]
          refine Finset.prod_congr rfl fun b hb => ?_
          have hodd := (Finset.mem_filter.mp hb).right
          by_cases hxb : x - b = 0
          · have hpos : mult b ≠ 0 := by obtain ⟨r, hr⟩ := hodd; omega
            rw [hxb, quadraticChar_zero, Int.cast_zero, zero_pow hpos]
          · rcases quadraticChar_dichotomy hxb with h | h
            · rw [h, Int.cast_one, one_pow]
            · rw [h, Int.cast_neg, Int.cast_one, hodd.neg_one_pow]
        rw [hU_eq]
        by_cases hxE : x ∈ E
        · rw [ite_eq_left hxE]
          have hx_img := (Finset.mem_filter.mp hxE).left
          obtain ⟨j, _, hjx⟩ := Finset.mem_image.mp hx_img
          have hpos : mult x ≠ 0 := by
            have hp : 0 < mult x :=
              Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjx⟩⟩
            omega
          have hE0 : ∏ b ∈ E, (quadraticChar F (x - b) : ℝ) ^ mult b = 0 :=
            Finset.prod_eq_zero hxE (by rw [sub_self, quadraticChar_zero, Int.cast_zero,
              zero_pow hpos])
          rw [hE0, mul_zero]
        · rw [ite_eq_right hxE]
          have hE1 : ∏ b ∈ E, (quadraticChar F (x - b) : ℝ) ^ mult b = 1 := by
            refine Finset.prod_eq_one fun b hb => ?_
            have hxb : x - b ≠ 0 := sub_ne_zero.mpr fun h => hxE (h ▸ hb)
            have hev := (Finset.mem_filter.mp hb).right
            rcases quadraticChar_dichotomy hxb with h | h
            · rw [h, Int.cast_one, one_pow]
            · rw [h, Int.cast_neg, Int.cast_one, hev.neg_one_pow]
          rw [hE1, mul_one]
      have hsum_eq : (∑ x : F, ∏ j : Fin (2 * k), (quadraticChar F (x - y j) : ℝ)) =
          (∑ x : F, (quadraticChar F (∏ b ∈ U, (x - b)) : ℝ)) -
            ∑ x ∈ E, (quadraticChar F (∏ b ∈ U, (x - b)) : ℝ) := by
        simp_rw [hpt_prod]
        have huniv : (Finset.univ : Finset F) = E ∪ (Finset.univ \ E) := by
          ext x; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]
          tauto
        conv_lhs => rw [huniv]
        rw [Finset.sum_union disjoint_sdiff_self_right]
        have hE0 : ∑ x ∈ E, (if x ∈ E then (0 : ℝ) else
            (quadraticChar F (∏ b ∈ U, (x - b)) : ℝ)) = 0 :=
          Finset.sum_eq_zero fun x hx => ite_eq_left hx
        have hrest : ∑ x ∈ Finset.univ \ E, (if x ∈ E then (0 : ℝ) else
            (quadraticChar F (∏ b ∈ U, (x - b)) : ℝ)) =
            ∑ x ∈ Finset.univ \ E, (quadraticChar F (∏ b ∈ U, (x - b)) : ℝ) :=
          Finset.sum_congr rfl fun x hx => ite_eq_right (Finset.mem_sdiff.mp hx).right
        rw [hE0, zero_add, hrest]
        conv_rhs => rw [huniv]
        rw [Finset.sum_union disjoint_sdiff_self_right]
        ring
      have hbd1 : |∑ x : F, (quadraticChar F (∏ b ∈ U, (x - b)) : ℝ)| ≤
          2 * (k : ℝ) * C * Real.sqrt (Fintype.card F) := by
        have hw := hW U hU_ne
        rw [← Real.sqrt_eq_rpow] at hw
        have hUcR : (U.card : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hU_card
        calc |∑ x : F, (quadraticChar F (∏ b ∈ U, (x - b)) : ℝ)|
            ≤ C * (U.card : ℝ) * Real.sqrt (Fintype.card F) := hw
          _ ≤ C * (2 * (k : ℝ)) * Real.sqrt (Fintype.card F) := by gcongr
          _ = 2 * (k : ℝ) * C * Real.sqrt (Fintype.card F) := by ring
      have hbd2 : |∑ x ∈ E, (quadraticChar F (∏ b ∈ U, (x - b)) : ℝ)| ≤ (k : ℝ) := by
        calc |∑ x ∈ E, (quadraticChar F (∏ b ∈ U, (x - b)) : ℝ)|
            ≤ ∑ x ∈ E, |(quadraticChar F (∏ b ∈ U, (x - b)) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _x ∈ E, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
                by_cases hz : ∏ b ∈ U, (x - b) = 0
                · simp [hz]
                · rcases quadraticChar_dichotomy hz with h | h <;> simp [h]
          _ = (E.card : ℝ) := by simp
          _ ≤ (k : ℝ) := by exact_mod_cast hE_card
      exact (le_abs_self _).trans <| by
        rw [hsum_eq]
        exact (abs_sub _ _).trans (add_le_add hbd1 hbd2)
    calc ∑ y ∈ Tuples.filter (fun y => ¬isDeg y),
          ∑ x : F, ∏ j : Fin (2 * k), (quadraticChar F (x - y j) : ℝ)
        ≤ ∑ _y ∈ Tuples.filter (fun y => ¬isDeg y),
            (2 * (k : ℝ) * C * Real.sqrt (Fintype.card F) + (k : ℝ)) :=
          Finset.sum_le_sum hnondeg_term
      _ = ((Tuples.filter (fun y => ¬isDeg y)).card : ℝ) *
            (2 * (k : ℝ) * C * Real.sqrt (Fintype.card F) + (k : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (B.card : ℝ) ^ (2 * k) *
            (2 * (k : ℝ) * C * Real.sqrt (Fintype.card F) + (k : ℝ)) := by
          have hcard : (Tuples.filter (fun y => ¬isDeg y)).card ≤ B.card ^ (2 * k) := by
            calc (Tuples.filter (fun y => ¬isDeg y)).card
                ≤ Tuples.card := Finset.card_filter_le _ _
              _ = B.card ^ (2 * k) := by
                  simp [Tuples, Fintype.card_piFinset]
          have hnn : 0 ≤ 2 * (k : ℝ) * C * Real.sqrt (Fintype.card F) + (k : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hnn

/-! ### Section 4: Asymmetric weak-source communication lower bound for `paleyBool` -/

/-- Boolean Paley / Legendre hidden-shift predicate `decide (IsSquare (x - a))` on `F × F`. -/
@[expose] def paleyBool (F : Type*) [Field F] [Fintype F] [DecidableEq F] (a x : F) : Bool :=
  decide (IsSquare (x - a))

private theorem signVal_paleyBool_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a x : F) :
    signVal (paleyBool F a x) = -(quadraticChar F (x - a) : ℝ) - if x = a then 1 else 0 := by
  by_cases h : x = a
  · subst h
    simp only [paleyBool, sub_self, IsSquare.zero, decide_true, signVal_true, quadraticChar_zero,
      Int.cast_zero, neg_zero, ↓reduceIte, zero_sub]
  · have hxa : x - a ≠ 0 := sub_ne_zero.mpr h
    rw [ite_eq_right h, sub_zero]
    by_cases hsq : IsSquare (x - a)
    · have hχ : quadraticChar F (x - a) = 1 := (quadraticChar_one_iff_isSquare hxa).mpr hsq
      simp only [paleyBool, hsq, decide_true, signVal_true, hχ, Int.cast_one]
    · have hχ : quadraticChar F (x - a) = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hsq
      simp only [paleyBool, hsq, decide_false, signVal_false, hχ, Int.cast_neg, Int.cast_one,
        neg_neg]

private theorem abs_sum_quadraticChar_swap {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (A B : Finset F) :
    |∑ a ∈ A, ∑ b ∈ B, (quadraticChar F (b - a) : ℝ)| =
      |∑ a ∈ A, ∑ b ∈ B, (quadraticChar F (a - b) : ℝ)| := by
  have hterm : ∀ a b : F, (quadraticChar F (b - a) : ℝ) =
      (quadraticChar F (-1) : ℝ) * (quadraticChar F (a - b) : ℝ) := by
    intro a b
    have hsub : b - a = (-1 : F) * (a - b) := by ring
    rw [hsub, map_mul, Int.cast_mul]
  have hpull : ∑ a ∈ A, ∑ b ∈ B, (quadraticChar F (b - a) : ℝ) =
      (quadraticChar F (-1) : ℝ) * ∑ a ∈ A, ∑ b ∈ B, (quadraticChar F (a - b) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => hterm a b
  have habs_neg1 : |(quadraticChar F (-1) : ℝ)| = 1 := by
    rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero (α := F))) with h | h <;>
      simp [h]
  rw [hpull, abs_mul, habs_neg1, one_mul]

private theorem rect_paleyBool_abs_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {A B : Finset F} (hA : A.Nonempty) (hB : B.Nonempty) (A' B' : Finset F) :
    |∑ a ∈ A', ∑ b ∈ B',
        (PMF.uniformOfFinset (A ×ˢ B) (hA.product hB) (a, b)).toReal *
          signVal (paleyBool F a b)| ≤
      |∑ a ∈ A' ∩ A, ∑ b ∈ B' ∩ B, (quadraticChar F (a - b) : ℝ)| /
        ((A.card : ℝ) * (B.card : ℝ)) +
      (((A' ∩ A) ∩ (B' ∩ B)).card : ℝ) / ((A.card : ℝ) * (B.card : ℝ)) := by
  have hAB_pos : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) := by
    have hAp : 0 < A.card := Finset.card_pos.mpr hA
    have hBp : 0 < B.card := Finset.card_pos.mpr hB
    positivity
  have htoReal : ∀ a b : F,
      (PMF.uniformOfFinset (A ×ˢ B) (hA.product hB) (a, b)).toReal =
        if a ∈ A ∧ b ∈ B then ((A.card : ℝ) * (B.card : ℝ))⁻¹ else 0 := by
    intro a b
    rw [PMF.uniformOfFinset_apply]
    by_cases h : a ∈ A ∧ b ∈ B
    · rw [ite_eq_left (Finset.mem_product.mpr h), ite_eq_left h, Finset.card_product,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_mul]
    · rw [ite_eq_right (mt Finset.mem_product.mp h), ite_eq_right h, ENNReal.toReal_zero]
  have hrestrict : ∑ a ∈ A', ∑ b ∈ B',
        (PMF.uniformOfFinset (A ×ˢ B) (hA.product hB) (a, b)).toReal *
          signVal (paleyBool F a b) =
      (∑ a ∈ A' ∩ A, ∑ b ∈ B' ∩ B, signVal (paleyBool F a b)) /
        ((A.card : ℝ) * (B.card : ℝ)) := by
    simp_rw [htoReal]
    have hinner : ∀ a : F,
        (∑ b ∈ B', (if a ∈ A ∧ b ∈ B then ((A.card : ℝ) * (B.card : ℝ))⁻¹ else 0) *
          signVal (paleyBool F a b)) =
        if a ∈ A then
          ((A.card : ℝ) * (B.card : ℝ))⁻¹ * ∑ b ∈ B' ∩ B, signVal (paleyBool F a b)
        else 0 := by
      intro a
      by_cases ha : a ∈ A
      · rw [ite_eq_left ha, Finset.mul_sum]
        have hstep : ∀ b ∈ B',
            (if a ∈ A ∧ b ∈ B then ((A.card : ℝ) * (B.card : ℝ))⁻¹ else 0) *
              signVal (paleyBool F a b) =
            if b ∈ B then ((A.card : ℝ) * (B.card : ℝ))⁻¹ * signVal (paleyBool F a b) else 0 := by
          intro b _
          simp only [ha, true_and]
          split_ifs <;> ring
        rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter, Finset.filter_mem_eq_inter]
      · rw [ite_eq_right ha]
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [ha]
    simp_rw [hinner, ← Finset.sum_filter, Finset.filter_mem_eq_inter, ← Finset.mul_sum,
      div_eq_inv_mul]
  rw [hrestrict, abs_div, abs_of_pos hAB_pos, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hAB_pos.le
  have hsplit : ∑ a ∈ A' ∩ A, ∑ b ∈ B' ∩ B, signVal (paleyBool F a b) =
      -(∑ a ∈ A' ∩ A, ∑ b ∈ B' ∩ B, (quadraticChar F (b - a) : ℝ)) -
        (((A' ∩ A) ∩ (B' ∩ B)).card : ℝ) := by
    simp_rw [signVal_paleyBool_eq, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    congr 1
    have hdiag : ∀ a ∈ A' ∩ A,
        (∑ b ∈ B' ∩ B, (if b = a then (1 : ℝ) else 0)) = if a ∈ B' ∩ B then 1 else 0 := by
      intro a _
      simp only [Finset.sum_ite_eq']
    rw [Finset.sum_congr rfl hdiag, Finset.sum_boole, Finset.filter_mem_eq_inter]
  rw [hsplit]
  calc |-(∑ a ∈ A' ∩ A, ∑ b ∈ B' ∩ B, (quadraticChar F (b - a) : ℝ)) -
          (((A' ∩ A) ∩ (B' ∩ B)).card : ℝ)|
      ≤ |-(∑ a ∈ A' ∩ A, ∑ b ∈ B' ∩ B, (quadraticChar F (b - a) : ℝ))| +
          |(((A' ∩ A) ∩ (B' ∩ B)).card : ℝ)| := abs_sub _ _
    _ = |∑ a ∈ A' ∩ A, ∑ b ∈ B' ∩ B, (quadraticChar F (a - b) : ℝ)| +
          (((A' ∩ A) ∩ (B' ∩ B)).card : ℝ) := by
        rw [abs_neg, abs_sum_quadraticChar_swap]
        congr 1
        exact abs_of_nonneg (Nat.cast_nonneg _)

private theorem karatsuba_rect_normalized_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {C : ℝ} (hC : 0 ≤ C) (hW : WeilSquarefreeCharBound F C (1 / 2))
    (k : ℕ) (hk : 1 ≤ k) {A B A₁ B₁ : Finset F} (hA : A.Nonempty) (hB : B.Nonempty)
    (hA₁ : A₁ ⊆ A) (hB₁ : B₁ ⊆ B) :
    (|∑ a ∈ A₁, ∑ b ∈ B₁, (quadraticChar F (a - b) : ℝ)| /
        ((A.card : ℝ) * (B.card : ℝ))) ^ (2 * k) ≤
      (Nat.doubleFactorial (2 * k - 1) : ℝ) * (Fintype.card F : ℝ) /
        ((A.card : ℝ) * (B.card : ℝ) ^ k) +
      (2 * (k : ℝ) * C * Real.sqrt (Fintype.card F) + (k : ℝ)) / (A.card : ℝ) := by
  have hAp : (0 : ℝ) < A.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  have hBp : (0 : ℝ) < B.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hB)
  have hA₁le : (A₁.card : ℝ) ≤ A.card := by exact_mod_cast Finset.card_le_card hA₁
  have hB₁le : (B₁.card : ℝ) ≤ B.card := by exact_mod_cast Finset.card_le_card hB₁
  have hkar := karatsuba_paley_bipartite_moment_le hC hW k hk A₁ B₁
  have hmon : (A₁.card : ℝ) ^ (2 * k - 1) *
        (((Nat.doubleFactorial (2 * k - 1) : ℝ) * (B₁.card : ℝ) ^ k * (Fintype.card F : ℝ)) +
          (B₁.card : ℝ) ^ (2 * k) *
            (2 * (k : ℝ) * C * Real.sqrt (Fintype.card F) + (k : ℝ))) ≤
      (A.card : ℝ) ^ (2 * k - 1) *
        (((Nat.doubleFactorial (2 * k - 1) : ℝ) * (B.card : ℝ) ^ k * (Fintype.card F : ℝ)) +
          (B.card : ℝ) ^ (2 * k) *
            (2 * (k : ℝ) * C * Real.sqrt (Fintype.card F) + (k : ℝ))) := by
    gcongr
  rw [div_pow, div_le_iff₀ (by positivity)]
  refine (hkar.trans hmon).trans_eq ?_
  have hApow : (A.card : ℝ) ^ (2 * k) = (A.card : ℝ) ^ (2 * k - 1) * (A.card : ℝ) := by
    conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ]
  have hBpow : (B.card : ℝ) ^ (2 * k) = (B.card : ℝ) ^ k * (B.card : ℝ) ^ k := by
    rw [← pow_add, two_mul]
  rw [mul_pow, hApow, hBpow]
  field_simp [hAp.ne', hBp.ne']

/-- Conditional `2k`-th moment discrepancy upper bound for `paleyBool F` under the uniform
distribution on a flat weak-source product `A ×ˢ B` assuming `WeilSquarefreeCharBound F C (1 / 2)`
(unconditionally discharged at `C = 16` for `ringChar F ≠ 2` via
`weilSquarefreeCharBound_stepanov`). -/
theorem discrepancy_paleyBool_pow_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {C : ℝ} (hC : 0 ≤ C) (hW : WeilSquarefreeCharBound F C (1 / 2))
    (k : ℕ) (hk : 1 ≤ k) {A B : Finset F} (hA : A.Nonempty) (hB : B.Nonempty) :
    discrepancy (PMF.uniformOfFinset (A ×ˢ B) (hA.product hB)) (paleyBool F) ^ (2 * k) ≤
      (2 : ℝ) ^ (2 * k) *
        (((Nat.doubleFactorial (2 * k - 1) : ℝ) * (Fintype.card F : ℝ) /
            ((A.card : ℝ) * (B.card : ℝ) ^ k)) +
          ((2 * (k : ℝ) * C * Real.sqrt (Fintype.card F) + (k : ℝ)) / (A.card : ℝ)) +
          (1 / (A.card : ℝ)) ^ (2 * k)) := by
  let ν := PMF.uniformOfFinset (A ×ˢ B) (hA.product hB)
  obtain ⟨A', B', hAB'⟩ := exists_abs_sum_eq_discrepancy ν (paleyBool F)
  rw [← hAB']
  let u : ℝ := |∑ a ∈ A' ∩ A, ∑ b ∈ B' ∩ B, (quadraticChar F (a - b) : ℝ)| /
    ((A.card : ℝ) * (B.card : ℝ))
  let v : ℝ := (((A' ∩ A) ∩ (B' ∩ B)).card : ℝ) / ((A.card : ℝ) * (B.card : ℝ))
  have hu0 : 0 ≤ u := by positivity
  have hv0 : 0 ≤ v := by positivity
  have hrect : |∑ a ∈ A', ∑ b ∈ B', (ν (a, b)).toReal * signVal (paleyBool F a b)| ≤ u + v :=
    rect_paleyBool_abs_le hA hB A' B'
  have huv_pow : (u + v) ^ (2 * k) ≤ (2 : ℝ) ^ (2 * k) * (u ^ (2 * k) + v ^ (2 * k)) := by
    have hmax : u + v ≤ 2 * max u v := by
      linarith [le_max_left u v, le_max_right u v]
    have hpow : (u + v) ^ (2 * k) ≤ (2 * max u v) ^ (2 * k) :=
      pow_le_pow_left₀ (add_nonneg hu0 hv0) hmax (2 * k)
    have hmax_pow : (max u v) ^ (2 * k) ≤ u ^ (2 * k) + v ^ (2 * k) := by
      rcases le_total u v with hle | hle
      · rw [max_eq_right hle]; linarith [pow_nonneg hu0 (2 * k)]
      · rw [max_eq_left hle]; linarith [pow_nonneg hv0 (2 * k)]
    rw [mul_pow] at hpow
    exact hpow.trans (mul_le_mul_of_nonneg_left hmax_pow (by positivity))
  have hu_bd := karatsuba_rect_normalized_le hC hW k hk hA hB
    (A₁ := A' ∩ A) (B₁ := B' ∩ B) Finset.inter_subset_right Finset.inter_subset_right
  have hv_le : v ≤ 1 / (A.card : ℝ) := by
    have hBp : (0 : ℝ) < B.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hB)
    have hAp : (0 : ℝ) < A.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
    have hcard : (((A' ∩ A) ∩ (B' ∩ B)).card : ℝ) ≤ B.card := by
      exact_mod_cast Finset.card_le_card
        (Finset.inter_subset_right.trans Finset.inter_subset_right)
    dsimp only [v]
    rw [div_le_div_iff₀ (mul_pos hAp hBp) hAp]
    nlinarith
  have hv_pow : v ^ (2 * k) ≤ (1 / (A.card : ℝ)) ^ (2 * k) :=
    pow_le_pow_left₀ hv0 hv_le (2 * k)
  calc |∑ a ∈ A', ∑ b ∈ B', (ν (a, b)).toReal * signVal (paleyBool F a b)| ^ (2 * k)
      ≤ (u + v) ^ (2 * k) := pow_le_pow_left₀ (abs_nonneg _) hrect (2 * k)
    _ ≤ (2 : ℝ) ^ (2 * k) * (u ^ (2 * k) + v ^ (2 * k)) := huv_pow
    _ ≤ (2 : ℝ) ^ (2 * k) * _ :=
        mul_le_mul_of_nonneg_left (add_le_add hu_bd hv_pow) (by positivity)

private theorem two_mul_le_two_pow_mul_discrepancy_of_ecomplexity_on {F : Type*} [Finite F]
    {A B : Finset F} (hA : A.Nonempty) (hB : B.Nonempty)
    {f : F → F → Bool} {γ : ℝ} {c : ℕ}
    (hP : PublicCoin.ecomplexity (1 / 2 - γ) (fun a b out => f a b = out)
      (A : Set F) (B : Set F) ≤ c) :
    2 * γ ≤ (2 : ℝ) ^ c * discrepancy (PMF.uniformOfFinset (A ×ˢ B) (hA.product hB)) f := by
  obtain ⟨μ, hμ, hc⟩ := PublicCoin.ecomplexity_le_iff.mp hP
  let ν := PMF.uniformOfFinset (A ×ˢ B) (hA.product hB)
  have hsupp : ∀ q ∈ ν.support, q.fst ∈ (A : Set F) ∧ q.snd ∈ (B : Set F) := by
    intro q hq
    have hmem : q ∈ A ×ˢ B := (PMF.mem_support_uniformOfFinset_iff (hA.product hB) q).mp hq
    exact Finset.mem_product.mp hmem
  obtain ⟨p, hp, herr⟩ := hμ.exists_distributionalError_le ν hsupp
  have hd : p.depth ≤ c := mod_cast (PublicCoin.depth_le_depth hp).trans hc
  exact (p.two_mul_le_two_pow_mul_discrepancy herr).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hd) discrepancy_nonneg)

/-- **Asymmetric weak-source public-coin communication lower bound**: conditional on
`WeilSquarefreeCharBound F C (1 / 2)` (unconditionally discharged at `C = 16` for `ringChar F ≠ 2`
via `weilSquarefreeCharBound_stepanov`), any `c`-bit public-coin protocol solving `paleyBool F` on
`A × B` with error at most `1 / 2 - γ` (`0 ≤ γ`) satisfies the Karatsuba `2k`-th moment lower
bound, breaking the Lindsey / [ChorGoldreich1988] `|A| * |B| > |F|` barrier whenever
`|A| ≥ |F| ^ (1 / 2 + δ)` and `|B| ≥ |F| ^ ε` with `δ > 0`, `ε > 0`, `k > (1 / 2 - δ) / ε`, and
sufficiently large `|F|`. -/
theorem paleyBool_asymmetric_publicCoin_comm_lower_bound {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {C : ℝ} (hC : 0 ≤ C)
    (hW : WeilSquarefreeCharBound F C (1 / 2)) (k : ℕ) (hk : 1 ≤ k)
    {A B : Finset F} (hA : A.Nonempty) (hB : B.Nonempty)
    {γ : ℝ} (hγ : 0 ≤ γ) {c : ℕ}
    (hP : PublicCoin.ecomplexity (1 / 2 - γ) (fun a b out => paleyBool F a b = out)
      (A : Set F) (B : Set F) ≤ c) :
    (2 * γ) ^ (2 * k) ≤
      ((2 : ℝ) ^ (c + 1)) ^ (2 * k) *
        (((Nat.doubleFactorial (2 * k - 1) : ℝ) * (Fintype.card F : ℝ) /
            ((A.card : ℝ) * (B.card : ℝ) ^ k)) +
          ((2 * (k : ℝ) * C * Real.sqrt (Fintype.card F) + (k : ℝ)) / (A.card : ℝ)) +
          (1 / (A.card : ℝ)) ^ (2 * k)) := by
  have hdisc := two_mul_le_two_pow_mul_discrepancy_of_ecomplexity_on hA hB hP
  have hpow := pow_le_pow_left₀ (by linarith) hdisc (2 * k)
  rw [mul_pow ((2 : ℝ) ^ c)] at hpow
  have hbd := discrepancy_paleyBool_pow_le hC hW k hk hA hB
  calc (2 * γ) ^ (2 * k)
      ≤ ((2 : ℝ) ^ c) ^ (2 * k) *
          discrepancy (PMF.uniformOfFinset (A ×ˢ B) (hA.product hB)) (paleyBool F) ^ (2 * k) := hpow
    _ ≤ ((2 : ℝ) ^ c) ^ (2 * k) *
          ((2 : ℝ) ^ (2 * k) *
            (((Nat.doubleFactorial (2 * k - 1) : ℝ) * (Fintype.card F : ℝ) /
                ((A.card : ℝ) * (B.card : ℝ) ^ k)) +
              ((2 * (k : ℝ) * C * Real.sqrt (Fintype.card F) + (k : ℝ)) / (A.card : ℝ)) +
              (1 / (A.card : ℝ)) ^ (2 * k))) :=
        mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = ((2 : ℝ) ^ (c + 1)) ^ (2 * k) * _ := by
        rw [← mul_assoc, ← mul_pow, pow_succ]

/-- Sharper diagonal-free version of `paleyBool_asymmetric_publicCoin_comm_lower_bound` when
`A` and `B` are disjoint (zero diagonal error and no `+ 1` bit loss). -/
theorem paleyBool_asymmetric_publicCoin_comm_lower_bound_of_disjoint {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] {C : ℝ} (hC : 0 ≤ C)
    (hW : WeilSquarefreeCharBound F C (1 / 2)) (k : ℕ) (hk : 1 ≤ k)
    {A B : Finset F} (hA : A.Nonempty) (hB : B.Nonempty) (hdisj : Disjoint A B)
    {γ : ℝ} (hγ : 0 ≤ γ) {c : ℕ}
    (hP : PublicCoin.ecomplexity (1 / 2 - γ) (fun a b out => paleyBool F a b = out)
      (A : Set F) (B : Set F) ≤ c) :
    (2 * γ) ^ (2 * k) ≤
      ((2 : ℝ) ^ c) ^ (2 * k) *
        (((Nat.doubleFactorial (2 * k - 1) : ℝ) * (Fintype.card F : ℝ) /
            ((A.card : ℝ) * (B.card : ℝ) ^ k)) +
          ((2 * (k : ℝ) * C * Real.sqrt (Fintype.card F) + (k : ℝ)) / (A.card : ℝ))) := by
  let ν := PMF.uniformOfFinset (A ×ˢ B) (hA.product hB)
  have hdisc := two_mul_le_two_pow_mul_discrepancy_of_ecomplexity_on hA hB hP
  have hpow := pow_le_pow_left₀ (by linarith) hdisc (2 * k)
  rw [mul_pow ((2 : ℝ) ^ c)] at hpow
  obtain ⟨A', B', hAB'⟩ := exists_abs_sum_eq_discrepancy ν (paleyBool F)
  have hdiag0 : (A' ∩ A) ∩ (B' ∩ B) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_inter.mp (Finset.mem_inter.mp hx).left).right
      (Finset.mem_inter.mp (Finset.mem_inter.mp hx).right).right
  have hrect : discrepancy ν (paleyBool F) ≤
      |∑ a ∈ A' ∩ A, ∑ b ∈ B' ∩ B, (quadraticChar F (a - b) : ℝ)| /
        ((A.card : ℝ) * (B.card : ℝ)) := by
    have h := rect_paleyBool_abs_le hA hB A' B'
    rw [hAB', hdiag0, Finset.card_empty, Nat.cast_zero, zero_div, add_zero] at h
    exact h
  have hdisc_pow : discrepancy ν (paleyBool F) ^ (2 * k) ≤
      (Nat.doubleFactorial (2 * k - 1) : ℝ) * (Fintype.card F : ℝ) /
        ((A.card : ℝ) * (B.card : ℝ) ^ k) +
      (2 * (k : ℝ) * C * Real.sqrt (Fintype.card F) + (k : ℝ)) / (A.card : ℝ) :=
    (pow_le_pow_left₀ discrepancy_nonneg hrect (2 * k)).trans
      (karatsuba_rect_normalized_le hC hW k hk hA hB
        Finset.inter_subset_right Finset.inter_subset_right)
  exact hpow.trans (mul_le_mul_of_nonneg_left hdisc_pow (by positivity))

/-! ### Section 5: Unconditional Paley second-moment extractor and learning lower bound -/

/-- Exact quadratic-form identity for the row-bias second moment of `paleyBool F` over any
finite field with `|F| ≡ 1 [MOD 4]` and unit-sum vector `q : F → ℝ`. -/
theorem paleyBool_secondMoment_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) (q : F → ℝ) (hq1 : ∑ x : F, q x = 1) :
    ∑ a : F, (∑ x : F, q x * signVal (paleyBool F a x)) ^ 2 =
      ((Fintype.card F : ℝ) + 1) * (∑ x : F, q x ^ 2) - 1 +
        2 * ∑ a : F, q a * (paleySignMatrix F *ᵥ q) a := by
  have hrow : ∀ a : F, ∑ x : F, q x * signVal (paleyBool F a x) =
      -((paleySignMatrix F *ᵥ q) a + q a) := by
    intro a
    simp_rw [signVal_paleyBool_eq, mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    have hS : ∑ x : F, q x * (quadraticChar F (x - a) : ℝ) = (paleySignMatrix F *ᵥ q) a := by
      simp only [Matrix.mulVec, dotProduct, paleySignMatrix_apply]
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    have hdiag : ∑ x : F, q x * (if x = a then (1 : ℝ) else 0) = q a := by
      have hite : ∀ x : F, q x * (if x = a then (1 : ℝ) else 0) = if x = a then q x else 0 := by
        intro x; split_ifs <;> ring
      simp_rw [hite, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ a)]
    rw [hS, hdiag]
    ring
  have hsq : ∀ a : F, (∑ x : F, q x * signVal (paleyBool F a x)) ^ 2 =
      (paleySignMatrix F *ᵥ q) a ^ 2 + 2 * (q a * (paleySignMatrix F *ᵥ q) a) + q a ^ 2 := by
    intro a
    rw [hrow a]
    ring
  simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [paleySignMatrix_mulVec_norm_sq hq q, hq1, one_pow]
  ring

/-- Second-moment upper bound for `paleyBool F`: for `|F| ≡ 1 [MOD 4]` and `∑ x, q x = 1`,
`∑ a, (∑ x, q x * signVal (paleyBool F a x)) ^ 2 ≤ (√|F| + 1) ^ 2 * ∑ x, q x ^ 2 - 1`. -/
theorem paleyBool_secondMoment_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) (q : F → ℝ) (hq1 : ∑ x : F, q x = 1) :
    ∑ a : F, (∑ x : F, q x * signVal (paleyBool F a x)) ^ 2 ≤
      (Real.sqrt (Fintype.card F) + 1) ^ 2 * (∑ x : F, q x ^ 2) - 1 := by
  rw [paleyBool_secondMoment_eq hq q hq1]
  have hquad := paleySignMatrix_quadForm_le hq q
  have hsq : (Real.sqrt (Fintype.card F) + 1) ^ 2 =
      (Fintype.card F : ℝ) + 2 * Real.sqrt (Fintype.card F) + 1 := by
    have h := Real.sq_sqrt (Nat.cast_nonneg (Fintype.card F) : (0 : ℝ) ≤ Fintype.card F)
    nlinarith
  rw [hsq]
  linarith

/-- **Unconditional Paley second-moment extractor**: for any finite field `F` with
`|F| ≡ 1 [MOD 4]`, `paleyBool F` satisfies `IsSecondMomentExtractor` with exponent
`log₂ |F| - log₂ (√|F| + 1) - ℓ_def / 2`. -/
theorem isSecondMomentExtractor_paleyBool {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) (ℓ_def : ℝ) :
    IsSecondMomentExtractor (paleyBool F) ℓ_def
      (Real.logb 2 (Fintype.card F) - Real.logb 2 (Real.sqrt (Fintype.card F) + 1) -
        ℓ_def / 2) := by
  intro q _ hq1 hq2
  set N : ℝ := (Fintype.card F : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hS_pos : 0 < Real.sqrt N + 1 := by positivity
  have hbd1 : (∑ a : F, (∑ x : F, q x * signVal (paleyBool F a x)) ^ 2) / N ≤
      (Real.sqrt N + 1) ^ 2 * ((2 : ℝ) ^ ℓ_def / N) / N := by
    have hsm := paleyBool_secondMoment_le hq q hq1
    have hle1 : ∑ a : F, (∑ x : F, q x * signVal (paleyBool F a x)) ^ 2 ≤
        (Real.sqrt N + 1) ^ 2 * (∑ x : F, q x ^ 2) := by linarith
    have hle2 : (Real.sqrt N + 1) ^ 2 * (∑ x : F, q x ^ 2) ≤
        (Real.sqrt N + 1) ^ 2 * ((2 : ℝ) ^ ℓ_def / N) :=
      mul_le_mul_of_nonneg_left hq2 (sq_nonneg _)
    exact div_le_div_of_nonneg_right (hle1.trans hle2) hN_pos.le
  refine hbd1.trans_eq ?_
  have h2N : (2 : ℝ) ^ Real.logb 2 N = N :=
    Real.rpow_logb (by norm_num) (by norm_num) hN_pos
  have h2S : (2 : ℝ) ^ Real.logb 2 (Real.sqrt N + 1) = Real.sqrt N + 1 :=
    Real.rpow_logb (by norm_num) (by norm_num) hS_pos
  have hexp : -(2 * (Real.logb 2 N - Real.logb 2 (Real.sqrt N + 1) - ℓ_def / 2)) =
      ℓ_def + 2 * Real.logb 2 (Real.sqrt N + 1) - 2 * Real.logb 2 N := by ring
  rw [hexp, Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
    Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have hpow2 : ∀ t : ℝ, (2 : ℝ) ^ (2 * t) = ((2 : ℝ) ^ t) ^ 2 := fun t => by
    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
  rw [hpow2, hpow2, h2S, h2N]
  field_simp [hN_pos.ne']

/-- **Unconditional `ReadOnceProgram` hidden-shift Legendre/Paley learning lower bound**:
for every finite field `F` with `|F| ≡ 1 [MOD 4]` and `2 ^ 80 ≤ |F|`, let `L = log₂ |F|`. Any
`ReadOnceProgram m S (F × Bool)` learning a uniformly random secret `x : F` from `m` labeled
samples `(a_i, paleyBool F a_i x)` with success probability strictly exceeding `2 ^ (-L / 30)`
requires either width `|S| ≥ 2 ^ (L ^ 2 / 256)` (`Ω((log |F|)²)` memory bits) or
`m ≥ 2 ^ (L / 30)` samples (after [Raz2018]; [GargRazTal2018]). -/
theorem paleyLearning_memory_sample_lower_bound {F S : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype S] (hq : Fintype.card F % 4 = 1)
    (hcard : (2 : ℝ) ^ 80 ≤ (Fintype.card F : ℝ)) {m : ℕ}
    (P : ReadOnceProgram m S (F × Bool)) (guess : S → F)
    (hsucc : (2 : ℝ) ^ (-Real.logb 2 (Fintype.card F) / 30) <
      learningSuccProb P guess (paleyBool F)) :
    (2 : ℝ) ^ (Real.logb 2 (Fintype.card F) ^ 2 / 256) ≤ (Fintype.card S : ℝ) ∨
      (2 : ℝ) ^ (Real.logb 2 (Fintype.card F) / 30) ≤ (m : ℝ) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hS_lt, hm_lt⟩ := hcon
  set N : ℝ := (Fintype.card F : ℝ)
  set L : ℝ := Real.logb 2 N
  have hN_pos : 0 < N := lt_of_lt_of_le (by positivity) hcard
  have hL80 : 80 ≤ L := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hN_pos]
    simpa only [show (80 : ℝ) = ((80 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hcard
  have h2L : (2 : ℝ) ^ L = N := Real.rpow_logb (by norm_num) (by norm_num) hN_pos
  have hsqrtN : Real.sqrt N = (2 : ℝ) ^ (L / 2) := by
    rw [← h2L, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  have hlogS : Real.logb 2 (Real.sqrt N + 1) ≤ L / 2 + 1 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
    have h1N : (1 : ℝ) ≤ N := le_trans (by norm_num) hcard
    have h1sq : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.mpr h1N
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, ← hsqrtN]
    linarith
  set ℓ_def : ℝ := L / 2
  set r_exp : ℝ := L - Real.logb 2 (Real.sqrt N + 1) - ℓ_def / 2
  set ρ : ℝ := min (ℓ_def / 4) (r_exp / 2)
  have hℓ36 : 36 ≤ ℓ_def := by dsimp only [ℓ_def]; linarith
  have hr_ge : L / 4 - 1 ≤ r_exp := by
    dsimp only [r_exp, ℓ_def] at hlogS ⊢
    linarith
  have hr16 : 16 ≤ r_exp := by linarith
  have hρ_ge : L / 8 - 1 / 2 ≤ ρ := by
    refine le_min ?_ ?_
    · dsimp only [ℓ_def]; linarith
    · linarith
  have hL30_le : L / 30 ≤ ρ / 3 := by linarith
  have hL256_le : L ^ 2 / 256 ≤ ρ * ℓ_def / 12 := by
    dsimp only [ℓ_def]
    nlinarith
  have hm' : (m : ℝ) ≤ (2 : ℝ) ^ (ρ / 3) :=
    hm_lt.le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hL30_le)
  have hS' : (Fintype.card S : ℝ) ≤ (2 : ℝ) ^ (ρ * ℓ_def / 12) :=
    hS_lt.le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hL256_le)
  have hExt := isSecondMomentExtractor_paleyBool hq ℓ_def
  have hbd := learningSuccProb_le_of_isSecondMomentExtractor hExt hℓ36 hr16 P guess hm' hS'
  have hpart1 : (3 / 4 : ℝ) * (2 : ℝ) ^ (-(ρ / 3)) ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ (-L / 30) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by norm_num)
  have hpart2 : (2 : ℝ) ^ (ℓ_def / 12) / Real.sqrt N ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-L / 30) := by
    rw [hsqrtN, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    have h14 : (1 / 4 : ℝ) * (2 : ℝ) ^ (-L / 30) = (2 : ℝ) ^ (-L / 30 - 2) := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2), mul_comm]
      have hneg2 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_natCast]
        norm_num
      rw [hneg2]
    rw [h14]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [ℓ_def]; linarith)
  linarith

/-! ### Section 6: Character-sum small-bias generators and circuit/PRG reductions -/

/-- Single-prime Legendre small-bias generator (`x ↦ (decide (IsSquare (x + i)))_{i < n}`,
Construction 2 of [AlonGoldreichHastadPeralta1992]). -/
@[expose] def legendreSmallBiasGen (p n : ℕ) [Fact p.Prime] (x : ZMod p) (i : Fin n) : Bool :=
  decide (IsSquare (x + (i.val : ZMod p)))

private theorem bias_uniformOfFinset_map {α ι : Type*} [Finite α] [Fintype ι]
    [DecidableEq ι] (I : Finset α) (hI : I.Nonempty) (g : α → ι → Bool) (S : Finset ι) :
    bias ((PMF.uniformOfFinset I hI).map g) S = (∑ x ∈ I, chi ℝ S (g x)) / (I.card : ℝ) := by
  have := Fintype.ofFinite α
  classical
  rw [bias_map]
  have hterm : ∀ x : α,
      (PMF.uniformOfFinset I hI x).toReal * chi ℝ S (g x) =
        if x ∈ I then (I.card : ℝ)⁻¹ * chi ℝ S (g x) else 0 := by
    intro x
    rw [PMF.uniformOfFinset_apply]
    split_ifs with hx
    · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
    · rw [ENNReal.toReal_zero, zero_mul]
  simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    ← Finset.mul_sum, div_eq_inv_mul]

private theorem abs_bias_legendre_finset_le {p n : ℕ} [Fact p.Prime] (hnp : n ≤ p)
    (I : Finset (ZMod p)) (hI : I.Nonempty) (S : Finset (Fin n)) :
    let U : Finset (ZMod p) := S.image fun i : Fin n => -((i.val : ℕ) : ZMod p)
    U.card = S.card ∧
      |bias ((PMF.uniformOfFinset I hI).map (legendreSmallBiasGen p n)) S| ≤
        (|∑ x ∈ I, (quadraticChar (ZMod p) (∏ y ∈ U, (x - y)) : ℝ)| + (S.card : ℝ)) /
          (I.card : ℝ) := by
  intro U
  have hinj : Function.Injective (fun i : Fin n => -((i.val : ℕ) : ZMod p)) := by
    intro i j h
    have heq : ((i.val : ℕ) : ZMod p) = ((j.val : ℕ) : ZMod p) := neg_injective h
    have hi : i.val < p := i.isLt.trans_le hnp
    have hj : j.val < p := j.isLt.trans_le hnp
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hval
    exact Fin.ext hval
  have hU_card : U.card = S.card := Finset.card_image_of_injective S hinj
  refine ⟨hU_card, ?_⟩
  rw [bias_uniformOfFinset_map]
  have hI_pos : (0 : ℝ) < I.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hI)
  rw [abs_div, abs_of_pos hI_pos]
  refine div_le_div_of_nonneg_right ?_ hI_pos.le
  have hI_split : I = (I ∩ U) ∪ (I \ U) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hdisj : Disjoint (I ∩ U) (I \ U) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).right (Finset.mem_inter.mp hx1).right
  have hout : ∀ x ∈ I \ U,
      chi ℝ S (legendreSmallBiasGen p n x) =
        (-1 : ℝ) ^ S.card * (quadraticChar (ZMod p) (∏ y ∈ U, (x - y)) : ℝ) := by
    intro x hx
    have hxU : x ∉ U := (Finset.mem_sdiff.mp hx).right
    have hchi_prod : chi ℝ S (legendreSmallBiasGen p n x) =
        ∏ i ∈ S, (-(quadraticChar (ZMod p) (x - -((i.val : ℕ) : ZMod p)) : ℝ)) := by
      simp only [chi]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [← signVal_eq_neg_one_pow]
      have hne : x ≠ -((i.val : ℕ) : ZMod p) := fun h =>
        hxU (Finset.mem_image.mpr ⟨i, hi, h.symm⟩)
      have harg : x + (i.val : ZMod p) = x - -((i.val : ℕ) : ZMod p) := by ring
      have hval := signVal_paleyBool_eq (-((i.val : ℕ) : ZMod p)) x
      rw [ite_eq_right hne, sub_zero] at hval
      simpa only [legendreSmallBiasGen, paleyBool, harg] using hval
    rw [hchi_prod]
    have hneg : ∏ i ∈ S, (-(quadraticChar (ZMod p) (x - -((i.val : ℕ) : ZMod p)) : ℝ)) =
        (-1 : ℝ) ^ S.card *
          ∏ i ∈ S, (quadraticChar (ZMod p) (x - -((i.val : ℕ) : ZMod p)) : ℝ) := by
      rw [Finset.prod_neg]
    rw [hneg, map_prod, Int.cast_prod, Finset.prod_image (fun i _ j _ h => hinj h)]
  have hsum_out : ∑ x ∈ I \ U, (quadraticChar (ZMod p) (∏ y ∈ U, (x - y)) : ℝ) =
      ∑ x ∈ I, (quadraticChar (ZMod p) (∏ y ∈ U, (x - y)) : ℝ) := by
    conv_rhs => rw [hI_split]
    rw [Finset.sum_union hdisj]
    have hzero : ∑ x ∈ I ∩ U, (quadraticChar (ZMod p) (∏ y ∈ U, (x - y)) : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.prod_eq_zero (Finset.mem_inter.mp hx).right (sub_self x),
        quadraticChar_zero, Int.cast_zero]
    rw [hzero, zero_add]
  have hbd_in : |∑ x ∈ I ∩ U, chi ℝ S (legendreSmallBiasGen p n x)| ≤ (S.card : ℝ) := by
    calc |∑ x ∈ I ∩ U, chi ℝ S (legendreSmallBiasGen p n x)|
        ≤ ∑ x ∈ I ∩ U, |chi ℝ S (legendreSmallBiasGen p n x)| := Finset.abs_sum_le_sum_abs _ _
      _ = ((I ∩ U).card : ℝ) := by
          simp only [abs_chi, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (U.card : ℝ) := by exact_mod_cast Finset.card_le_card Finset.inter_subset_right
      _ = (S.card : ℝ) := by rw [hU_card]
  have hbd_out : |∑ x ∈ I \ U, chi ℝ S (legendreSmallBiasGen p n x)| =
      |∑ x ∈ I, (quadraticChar (ZMod p) (∏ y ∈ U, (x - y)) : ℝ)| := by
    rw [Finset.sum_congr rfl hout, ← Finset.mul_sum, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, hsum_out]
  conv_lhs => rw [hI_split]
  rw [Finset.sum_union hdisj]
  calc |∑ x ∈ I ∩ U, chi ℝ S (legendreSmallBiasGen p n x) +
          ∑ x ∈ I \ U, chi ℝ S (legendreSmallBiasGen p n x)|
      ≤ |∑ x ∈ I ∩ U, chi ℝ S (legendreSmallBiasGen p n x)| +
          |∑ x ∈ I \ U, chi ℝ S (legendreSmallBiasGen p n x)| := abs_add_le _ _
    _ ≤ (S.card : ℝ) + |∑ x ∈ I, (quadraticChar (ZMod p) (∏ y ∈ U, (x - y)) : ℝ)| := by
        rw [hbd_out]; exact add_le_add hbd_in le_rfl
    _ = |∑ x ∈ I, (quadraticChar (ZMod p) (∏ y ∈ U, (x - y)) : ℝ)| + (S.card : ℝ) := add_comm _ _

/-- **AGHP Construction 2 `k`-wise small-bias**: under `WeilSquarefreeCharBound`,
`legendreSmallBiasGen p n` is `k`-wise `((C * k * √p + k) / p)`-biased (bias depends only on
`k`, not `n`, up to `n ≤ p`; unconditional at `C = 16` via `weilSquarefreeCharBound_stepanov`). -/
theorem isKWiseSmallBias_legendreSmallBiasGen {p n k : ℕ} [Fact p.Prime]
    (hnp : n ≤ p) {C : ℝ} (hC : 0 ≤ C) (hW : WeilSquarefreeCharBound (ZMod p) C (1 / 2)) :
    IsKWiseSmallBias k ((C * (k : ℝ) * Real.sqrt p + (k : ℝ)) / p)
      ((PMF.uniformOfFintype (ZMod p)).map (legendreSmallBiasGen p n)) := by
  intro S hS hSk
  have hunif : PMF.uniformOfFintype (ZMod p) =
      PMF.uniformOfFinset Finset.univ Finset.univ_nonempty := rfl
  rw [hunif]
  obtain ⟨hU_card, hbd⟩ := abs_bias_legendre_finset_le (p := p) hnp Finset.univ
    Finset.univ_nonempty S
  let U : Finset (ZMod p) := S.image fun i : Fin n => -((i.val : ℕ) : ZMod p)
  have hU_ne : U.Nonempty := hS.image _
  have hw := hW U hU_ne
  rw [← Real.sqrt_eq_rpow, ZMod.card p] at hw
  have hcard_univ : ((Finset.univ : Finset (ZMod p)).card : ℝ) = (p : ℝ) := by
    rw [Finset.card_univ, ZMod.card p]
  have hSkR : (S.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hSk
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  refine hbd.trans ?_
  rw [hcard_univ]
  refine div_le_div_of_nonneg_right ?_ hp_pos.le
  have hUc : (U.card : ℝ) = (S.card : ℝ) := by
    dsimp only [U]
    exact_mod_cast hU_card
  have hterm1 : |∑ x : ZMod p, (quadraticChar (ZMod p) (∏ y ∈ U, (x - y)) : ℝ)| ≤
      C * (k : ℝ) * Real.sqrt p := by
    calc |∑ x : ZMod p, (quadraticChar (ZMod p) (∏ y ∈ U, (x - y)) : ℝ)|
        ≤ C * (U.card : ℝ) * Real.sqrt p := hw
      _ = C * (S.card : ℝ) * Real.sqrt p := by rw [hUc]
      _ ≤ C * (k : ℝ) * Real.sqrt p := by gcongr
  exact add_le_add hterm1 hSkR

/-- **Conditional short-interval `k`-wise small-bias**: under the external premise
`ShortIntervalSquarefreeCharBound p I k C δ`, sampling the seed uniformly from `I ⊆ ZMod p` yields
a `k`-wise `((C * k * |I| ^ (1 - δ) + k) / |I|)`-biased distribution on `n ≤ p` bits (seed length
`log₂ |I|`, unconditionally discharged on `I = Finset.univ` via
`shortIntervalSquarefreeCharBound_univ_stepanov`). By exact Parseval
`∑ y : ZMod p, (∑ x ∈ I, χ(x - y)) ^ 2 = |I| * (p - |I|)`, `δ ≤ 1 / 2` is asymptotically necessary
for fixed `C`, `k ≥ 1`, and `|I| ≤ p / 2`; classical Burgess (1962) establishes `δ > 0` for
`|I| ≥ p ^ (1 / 4 + η)` only at `k = 1` (where `{0^n, 1^n}` trivially uses a 1-bit seed), whereas
for `k ≥ 2` standard Pólya–Vinogradov + Weil applies only above `|I| ≫ k * √p * log p`
(`p ^ (1 / 2 + η)`) and sub-`√p` uniform `|U| ≤ k` cancellation is a strictly stronger conjectural
hypothesis not proved by Burgess (1962). -/
theorem isKWiseSmallBias_legendreShortIntervalGen {p n k : ℕ} [Fact p.Prime]
    (hnp : n ≤ p) {I : Finset (ZMod p)} (hI : I.Nonempty) {C δ : ℝ} (hC : 0 ≤ C)
    (hB : ShortIntervalSquarefreeCharBound p I k C δ) :
    IsKWiseSmallBias k ((C * (k : ℝ) * (I.card : ℝ) ^ (1 - δ) + (k : ℝ)) / I.card)
      ((PMF.uniformOfFinset I hI).map (legendreSmallBiasGen p n)) := by
  intro S hS hSk
  obtain ⟨hU_card, hbd⟩ := abs_bias_legendre_finset_le (p := p) hnp I hI S
  let U : Finset (ZMod p) := S.image fun i : Fin n => -((i.val : ℕ) : ZMod p)
  have hU_ne : U.Nonempty := hS.image _
  have hU_le : U.card ≤ k := hU_card.le.trans hSk
  have hb := hB U hU_ne hU_le
  have hI_pos : (0 : ℝ) < I.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hI)
  have hSkR : (S.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hSk
  have hUc : (U.card : ℝ) = (S.card : ℝ) := by
    dsimp only [U]
    exact_mod_cast hU_card
  refine hbd.trans (div_le_div_of_nonneg_right (add_le_add ?_ hSkR) hI_pos.le)
  calc |∑ x ∈ I, (quadraticChar (ZMod p) (∏ y ∈ U, (x - y)) : ℝ)|
      ≤ C * (U.card : ℝ) * (I.card : ℝ) ^ (1 - δ) := hb
    _ = C * (S.card : ℝ) * (I.card : ℝ) ^ (1 - δ) := by rw [hUc]
    _ ≤ C * (k : ℝ) * (I.card : ℝ) ^ (1 - δ) := by gcongr

/-- Conditional Fourier-smoothed almost `k`-wise independence for the short-interval Legendre
generator under `ShortIntervalSquarefreeCharBound p I k C δ`
(`exists_isKWiseIndependent_dist_le_of_isKWiseSmallBias`). -/
theorem exists_isKWiseIndependent_dist_le_legendreShortIntervalGen {p n k : ℕ} [Fact p.Prime]
    (hnp : n ≤ p) {I : Finset (ZMod p)} (hI : I.Nonempty) {C δ : ℝ} (hC : 0 ≤ C)
    (hB : ShortIntervalSquarefreeCharBound p I k C δ) :
    ∃ D' : PMF (BitString n), IsKWiseIndependent k D' ∧
      dist ((PMF.uniformOfFinset I hI).map (legendreSmallBiasGen p n)) D' ≤
        (n : ℝ) ^ k * ((C * (k : ℝ) * (I.card : ℝ) ^ (1 - δ) + (k : ℝ)) / I.card) := by
  have hsb := isKWiseSmallBias_legendreShortIntervalGen hnp hI hC hB
  have hε0 : 0 ≤ (C * (k : ℝ) * (I.card : ℝ) ^ (1 - δ) + (k : ℝ)) / I.card := by positivity
  simpa only [Fintype.card_fin] using
    exists_isKWiseIndependent_dist_le_of_isKWiseSmallBias hε0 hsb

/-- Exact-`2 ^ t`-seed Artin–Schreier Cauchy-trace small-bias generator on any finite
`ZMod 2`-field `F` with distinct shifts `α : Fin n ↪ F`. -/
@[expose] noncomputable def cauchyTraceSmallBiasGen {F : Type*} [Field F]
    [Algebra (ZMod 2) F] {n : ℕ} (α : Fin n ↪ F) (x : F) (i : Fin n) : Bool :=
  decide (Algebra.trace (ZMod 2) F ((x - α i)⁻¹) = 1)

/-- Conditional `k`-wise small-bias bound for `cauchyTraceSmallBiasGen` under
`WeilArtinSchreierBound F C` (unconditionally discharged at `C = 128` via
`weilArtinSchreierBound_stepanov`). -/
theorem isKWiseSmallBias_cauchyTraceSmallBiasGen {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {n k : ℕ} (α : Fin n ↪ F) {C : ℝ} (hC : 0 ≤ C)
    (hAS : WeilArtinSchreierBound F C) :
    IsKWiseSmallBias k (C * (k : ℝ) * (Real.sqrt (Fintype.card F) + 1) / Fintype.card F)
      ((PMF.uniformOfFintype F).map (cauchyTraceSmallBiasGen α)) := by
  intro S hS hSk
  rw [bias_uniformOfFintype_map, Finset.expect_eq_sum_div_card, Finset.card_univ]
  have hF_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  rw [abs_div, abs_of_pos hF_pos]
  refine div_le_div_of_nonneg_right ?_ hF_pos.le
  have hcast : |∑ x : F, chi ℝ S (cauchyTraceSmallBiasGen α x)| =
      ‖∑ x : F, ((chi ℝ S (cauchyTraceSmallBiasGen α x) : ℝ) : ℂ)‖ := by
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
  rw [hcast]
  have hpt : ∀ x : F,
      ((chi ℝ S (cauchyTraceSmallBiasGen α x) : ℝ) : ℂ) =
        (ZMod.stdAddChar (∑ y ∈ S.map α, Algebra.trace (ZMod 2) F ((x - y)⁻¹)) : ℂ) := by
    intro x
    rw [chi, Complex.ofReal_prod]
    have hfac : ∀ i ∈ S, (((-1 : ℝ) ^ (cauchyTraceSmallBiasGen α x i).toNat : ℝ) : ℂ) =
        (ZMod.stdAddChar (Algebra.trace (ZMod 2) F ((x - α i)⁻¹)) : ℂ) := by
      intro i _
      rw [cauchyTraceSmallBiasGen]
      have hz01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases hz01 (Algebra.trace (ZMod 2) F ((x - α i)⁻¹)) with hz | hz <;> rw [hz]
      · simp
      · have hc := ZMod.stdAddChar_coe (N := 2) (1 : ℤ)
        have hpi : (2 : ℂ) * Real.pi * Complex.I * (1 : ℂ) / (2 : ℂ) =
            Real.pi * Complex.I := by ring
        simp only [Int.cast_one, Nat.cast_ofNat, hpi, Complex.exp_pi_mul_I] at hc
        simp [hc]
    rw [Finset.prod_congr rfl hfac]
    have hprod_sum : (∏ i ∈ S, (ZMod.stdAddChar (Algebra.trace (ZMod 2) F ((x - α i)⁻¹)) : ℂ)) =
        (ZMod.stdAddChar (∑ i ∈ S, Algebra.trace (ZMod 2) F ((x - α i)⁻¹)) : ℂ) := by
      have h := map_prod (ZMod.stdAddChar (N := 2)).toMonoidHom
        (fun i => Multiplicative.ofAdd (Algebra.trace (ZMod 2) F ((x - α i)⁻¹))) S
      rw [← ofAdd_sum] at h
      exact h.symm
    rw [hprod_sum, Finset.sum_map]
  simp_rw [hpt]
  have hU_ne : (S.map α).Nonempty := hS.map
  have hU_card : ((S.map α).card : ℝ) ≤ (k : ℝ) := by
    rw [Finset.card_map]
    exact_mod_cast hSk
  exact (hAS (S.map α) hU_ne).trans (by gcongr)

/-- Full small-bias bound for `cauchyTraceSmallBiasGen` under `WeilArtinSchreierBound F C`
(unconditional at `C = 128` via `weilArtinSchreierBound_stepanov`). -/
theorem isSmallBias_cauchyTraceSmallBiasGen {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {n : ℕ} (α : Fin n ↪ F) {C : ℝ} (hC : 0 ≤ C)
    (hAS : WeilArtinSchreierBound F C) :
    IsSmallBias (C * (n : ℝ) * (Real.sqrt (Fintype.card F) + 1) / Fintype.card F)
      ((PMF.uniformOfFintype F).map (cauchyTraceSmallBiasGen α)) := by
  have hk := isKWiseSmallBias_cauchyTraceSmallBiasGen (k := n) α hC hAS
  exact isKWiseSmallBias_card_iff.mp (by simpa only [Fintype.card_fin] using hk)

/-- **Unconditional width-2 any-order ROBP fooling**: `cauchyTraceSmallBiasGen` over
`GaloisField 2 t` (`t ≥ 1`) unconditionally fools every width-`≤ 2` read-once branching program
in arbitrary coordinate order within `L * (128 * L * (√(2 ^ t) + 1) / 2 ^ t)`
(via [ForbesKelley2018], `isSmallBias_fools_widthTwo_evalPerm`; note `ForbesKelleyPRG` already
supplies full-bias fooling via poly-time AGHP powering rows without the `128×` Stepanov factor,
while `cauchyTraceSmallBiasGen` gives an alternative single-field-element Artin–Schreier sample
space whose `k`-wise bias scales with `k` rather than `L` when `k ≪ L`). -/
theorem cauchyTraceSmallBiasGen_fools_widthTwo_robp {t L : ℕ} (ht : 1 ≤ t)
    [Fintype (GaloisField 2 t)] (α : Fin L ↪ GaloisField 2 t) {S : Type*} [Fintype S]
    (hS : Fintype.card S ≤ 2) (P : ReadOnceProgram L S Bool) (π : Equiv.Perm (Fin L)) :
    let δ : ℝ := 128 * (L : ℝ) * (Real.sqrt (2 ^ t) + 1) / (2 ^ t : ℝ)
    |(∑ x : GaloisField 2 t, bitVal ℝ (P.evalPerm π (cauchyTraceSmallBiasGen α x))) /
        (2 ^ t : ℝ) -
      (∑ y : BitString L, bitVal ℝ (P.evalPerm π y)) / (2 ^ L : ℝ)| ≤ (L : ℝ) * δ := by
  have hcard : Fintype.card (GaloisField 2 t) = 2 ^ t := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 t (by omega)]
  have hsb := isSmallBias_cauchyTraceSmallBiasGen α (by norm_num)
    (weilArtinSchreierBound_stepanov (F := GaloisField 2 t))
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat] at hsb
  have hδ0 : 0 ≤ 128 * (L : ℝ) * (Real.sqrt ((2 : ℝ) ^ t) + 1) / (2 : ℝ) ^ t := by positivity
  have hfools := isSmallBias_fools_widthTwo_evalPerm hδ0 hsb hS P π
  rw [Fools, Cslib.Probability.PMF.sum_uniformOfFintype_map_mul, Finset.expect_eq_sum_div_card,
    Finset.expect_eq_sum_div_card, Finset.card_univ, Finset.card_univ, hcard] at hfools
  have hcard_bits : (Fintype.card (BitString L) : ℝ) = (2 : ℝ) ^ L := by
    simp [BitString, Fintype.card_bool, Fintype.card_fin]
  rw [hcard_bits, Nat.cast_pow, Nat.cast_ofNat] at hfools
  exact hfools

/-- **Unconditional Viola degree-`d` polynomial fooling**: the coordinatewise XOR of `d`
independent `cauchyTraceSmallBiasGen α` outputs over any finite `ZMod 2`-field `F` fools every
degree-`≤ d` `ZMod 2`-polynomial via [Viola2009] (`viola_xor_fools_lowDegree`; note
`ViolaLowDegree` already supplies full-bias fooling via poly-time AGHP powering rows without the
`128×` Stepanov factor, while `cauchyTraceSmallBiasGen` gives an alternative Artin–Schreier
sample-space instantiation). -/
theorem cauchyTraceSmallBiasGen_xor_fools_lowDegree {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {n d : ℕ} (α : Fin n ↪ F) {p : BitString n → ZMod 2}
    (hp : p ∈ lowDegree (ZMod 2) (Fin n) d) :
    Fools
      ((PMF.uniformOfFintype (Fin d → F)).map
        (fun s => ∑ j : Fin d, cauchyTraceSmallBiasGen α (s j)))
      (8 * (128 * (n : ℝ) * (Real.sqrt (Fintype.card F) + 1) / Fintype.card F) ^
        ((1 / 2 : ℝ) ^ (d - 1)))
      (fun x => bitVal ℝ (decide (p x = 1))) := by
  rw [map_sum_uniformOfFintype_eq_xorDist (g := fun _ : Fin d => cauchyTraceSmallBiasGen α)]
  refine viola_xor_fools_lowDegree _ (by positivity) (fun _ => ?_) hp
  exact isSmallBias_cauchyTraceSmallBiasGen α (by norm_num) weilArtinSchreierBound_stepanov

/-- Explicit `BitString (16 * p) → BitString n` row table for the Kane–Williams depth-3 threshold
function, backed by `cauchyTraceSmallBiasGen` over `BinaryField (16 * p)`. -/
@[expose] noncomputable def cauchyTraceKaneWilliamsRows {p n : ℕ} (hp : 1 ≤ p)
    (hn : n ≤ 2 ^ (16 * p)) : BitString (16 * p) → BitString n :=
  fun z =>
    cauchyTraceSmallBiasGen
      (Function.Embedding.trans
        ⟨Fin.castLE hn, Fin.castLE_injective hn⟩
        (BinaryField.equivFin (by omega : 16 * p ≠ 0)).symm.toEmbedding)
      ((BinaryField.equivBits (by omega : 16 * p ≠ 0)).symm z)

/-- Small-bias certification for `cauchyTraceKaneWilliamsRows`: whenever
`WeilArtinSchreierBound (BinaryField (16 * p)) C` holds and
`C * n * (2 ^ (8 * p) + 1) ≤ 2 ^ (9 * p)`, the rows are `(1 / 2) ^ (7 * p)`-biased
(unconditionally satisfied for `8 ≤ p` and `n ≤ 2 ^ (p - 8)` at `C = 128`, and for `1 ≤ p`
and `n < 2 ^ (p - 1)` under sharp Weil `C = 2`). -/
theorem isSmallBias_cauchyTraceKaneWilliamsRows_of_weil {p n : ℕ} (hp : 1 ≤ p)
    (hn : n ≤ 2 ^ (16 * p)) {C : ℝ} (hC : 0 ≤ C)
    (hAS : WeilArtinSchreierBound (BinaryField (16 * p)) C)
    (hparam : C * (n : ℝ) * ((2 : ℝ) ^ (8 * p) + 1) ≤ (2 : ℝ) ^ (9 * p)) :
    IsSmallBias ((1 / 2) ^ (7 * p))
      ((PMF.uniformOfFintype (BitString (16 * p))).map (cauchyTraceKaneWilliamsRows hp hn)) := by
  let α : Fin n ↪ BinaryField (16 * p) :=
    Function.Embedding.trans
      ⟨Fin.castLE hn, Fin.castLE_injective hn⟩
      (BinaryField.equivFin (by omega : 16 * p ≠ 0)).symm.toEmbedding
  let e : BitString (16 * p) ≃ BinaryField (16 * p) :=
    (BinaryField.equivBits (by omega : 16 * p ≠ 0)).toEquiv.symm
  have hcomp : cauchyTraceKaneWilliamsRows hp hn = cauchyTraceSmallBiasGen α ∘ e := rfl
  rw [hcomp, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv]
  have hsb := isSmallBias_cauchyTraceSmallBiasGen α hC hAS
  refine hsb.mono ?_
  have hcard : (Fintype.card (BinaryField (16 * p)) : ℝ) = (2 : ℝ) ^ (16 * p) := by
    rw [BinaryField.card (by omega : 16 * p ≠ 0), Nat.cast_pow, Nat.cast_ofNat]
  have hsqrt : Real.sqrt ((2 : ℝ) ^ (16 * p)) = (2 : ℝ) ^ (8 * p) := by
    have hsq : (2 : ℝ) ^ (16 * p) = ((2 : ℝ) ^ (8 * p)) ^ 2 := by
      rw [← pow_mul]; congr 1; ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  rw [hcard, hsqrt, _root_.one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc C * (n : ℝ) * ((2 : ℝ) ^ (8 * p) + 1) * (2 : ℝ) ^ (7 * p)
      ≤ (2 : ℝ) ^ (9 * p) * (2 : ℝ) ^ (7 * p) := by gcongr
    _ = (2 : ℝ) ^ (16 * p) := by rw [← pow_add]; congr 1; ring

private theorem isSmallBias_cauchyTraceKaneWilliamsRows_stepanov {p n : ℕ} (hp : 8 ≤ p)
    (hn : n ≤ 2 ^ (p - 8)) :
    IsSmallBias ((1 / 2) ^ (7 * p))
      ((PMF.uniformOfFintype (BitString (16 * p))).map
        (cauchyTraceKaneWilliamsRows (by omega : 1 ≤ p)
          (hn.trans (Nat.pow_le_pow_right two_pos (by omega))))) := by
  refine isSmallBias_cauchyTraceKaneWilliamsRows_of_weil (by omega)
    (hn.trans (Nat.pow_le_pow_right two_pos (by omega))) (by norm_num)
    weilArtinSchreierBound_stepanov ?_
  have hnR : (n : ℝ) ≤ (2 : ℝ) ^ (p - 8) := by exact_mod_cast hn
  have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (8 * p) := one_le_pow₀ (by norm_num)
  calc (128 : ℝ) * (n : ℝ) * ((2 : ℝ) ^ (8 * p) + 1)
      ≤ (128 : ℝ) * (2 : ℝ) ^ (p - 8) * ((2 : ℝ) ^ (8 * p) + (2 : ℝ) ^ (8 * p)) := by gcongr
    _ = (2 : ℝ) ^ 8 * (2 : ℝ) ^ (p - 8) * (2 : ℝ) ^ (8 * p) := by norm_num; ring
    _ = (2 : ℝ) ^ (8 + (p - 8) + 8 * p) := by rw [← pow_add, ← pow_add]
    _ = (2 : ℝ) ^ (9 * p) := by congr 1; omega

/-- **Unconditional `MAJ ∘ THR ∘ THR` gate lower bound for Cauchy-trace Kane–Williams
rows**: for `8 ≤ p` and `n = 16 * p * ℓ ≤ 2 ^ (p - 8)`, computing `kaneWilliamsB` with
`cauchyTraceKaneWilliamsRows` via an unweighted threshold gate of fan-in `t ≤ n ^ 3 / 4` over a
depth-2 weighted threshold circuit `c` forces `c.size = Ω(n ^ (3 / 2) / log² n)`
(via [KaneWilliams2016], `size_ge_of_threshold_eval_eq_kaneWilliamsB_balanced`). Note that
`KaneWilliamsB.exists_isSmallBias_kaneWilliamsRows` already supplies unconditional AGHP-powering
rows up to `n ≤ 2 ^ p`; `cauchyTraceKaneWilliamsRows` gives an alternative explicit
single-field-element Artin–Schreier Cauchy-trace row construction up to `n ≤ 2 ^ (p - 8)`. -/
theorem size_ge_of_threshold_eval_eq_cauchyTraceKaneWilliamsB {p n ℓ t : ℕ} (hp : 8 ≤ p)
    (hnℓ : n = 16 * p * ℓ) (hn : n ≤ 2 ^ (p - 8)) (ht : 4 * t ≤ n ^ 3)
    (c : Circuit WeightedThreshold.signature (n + 16 * p * ℓ) t) (hd : c.depth ≤ 2) (θ : ℕ)
    (hc : ∀ y, threshold t θ (c.eval WeightedThreshold.interpretation y) =
      kaneWilliamsB
        (cauchyTraceKaneWilliamsRows (by omega : 1 ≤ p)
          (hn.trans (Nat.pow_le_pow_right two_pos (by omega)))) ℓ y) :
    (n : ℝ) * (n - (272 * p ^ 2 + 54 * p + 3)) ≤
      4864 * p ^ 2 * c.size * Real.sqrt (2 * n) :=
  size_ge_of_threshold_eval_eq_kaneWilliamsB_balanced (by omega) hnℓ
    (hn.trans (Nat.pow_le_pow_right two_pos (by omega))) ht
    (isSmallBias_cauchyTraceKaneWilliamsRows_stepanov hp hn) c hd θ hc

/-- **Unconditional `MAJ ∘ THR ∘ THR` wire lower bound for Cauchy-trace Kane–Williams
rows**: under the hypotheses of `size_ge_of_threshold_eval_eq_cauchyTraceKaneWilliamsB`,
`c.wireCount = Ω(n ^ (5 / 2) / log^(5/2) n)`. -/
theorem wireCount_ge_of_threshold_eval_eq_cauchyTraceKaneWilliamsB {p n ℓ t : ℕ} (hp : 8 ≤ p)
    (hnℓ : n = 16 * p * ℓ) (hn : n ≤ 2 ^ (p - 8)) (ht : 4 * t ≤ n ^ 3)
    (c : Circuit WeightedThreshold.signature (n + 16 * p * ℓ) t) (hd : c.depth ≤ 2) (θ : ℕ)
    (hc : ∀ y, threshold t θ (c.eval WeightedThreshold.interpretation y) =
      kaneWilliamsB
        (cauchyTraceKaneWilliamsRows (by omega : 1 ≤ p)
          (hn.trans (Nat.pow_le_pow_right two_pos (by omega)))) ℓ y) :
    (n : ℝ) * Real.sqrt n * (n - (272 * p ^ 2 + 54 * p + 3)) ≤
      19456 * p ^ 2 * Real.sqrt p * c.wireCount :=
  wireCount_ge_of_threshold_eval_eq_kaneWilliamsB_balanced (by omega) hnℓ
    (hn.trans (Nat.pow_le_pow_right two_pos (by omega))) ht
    (isSmallBias_cauchyTraceKaneWilliamsRows_stepanov hp hn) c hd θ hc

end Cslib.Circuits.Boolean.WeilPaleySmallBias

end
