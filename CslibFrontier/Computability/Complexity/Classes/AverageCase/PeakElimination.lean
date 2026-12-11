/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.AverageCase.Compression
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Basic
public import CslibFrontier.Foundations.Data.BitString.List.RankCode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.UnboundedSearch
import CslibFrontier.Foundations.Data.Nat.Bitwise.CommonPrefix
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.PolyTime

/-!
# Global peak-elimination compression and uniform inversion

This module formalizes [Arora and Barak, Lemma 15.9 and Chapter 15, Exercise 5][AroraBarak07]
for a single distribution `μ : PMF (List Bool)` over all finite binary words `{0, 1}^*`,
ordered by length and then lexicographically (the order of
[Arora and Barak, Chapter 1, Figure 1.7][AroraBarak07], indexed by `Cslib.BitString.rankDecode`).

Unlike the per-length ensemble code `Cslib.Complexity.Compression.compress` (which can collide
across distinct lengths, e.g. sending both `[false]` and `[false, false]` to `[true]` when each
length concentrates on `0^n`), the global cumulative distribution
`globalCdf μ x = μ({y ≤ x})` assigns disjoint half-open intervals `(a(x), b(x)] ⊆ [0, 1]` to all
words `x ∈ {0, 1}^*`. At dyadic endpoints, the lower endpoint `a(x) ∈ [0, 1)` takes the
terminating binary expansion (`lowerBinaryBit`, ending in `0`s) and the upper endpoint
`b(x) ∈ (0, 1]` takes the non-terminating binary expansion (`upperBinaryBit`, ending in `1`s,
including `1 = 0.111...`).

For a heavy word (`μ x > 2^{-|x|}`), the code outputs `true :: z` where `z` is the exact longest
common prefix of these two binary expansions, computed in finite precision by
`Cslib.Complexity.Compression.intervalCompress`; light words (including the empty word `[]`) map
to `false :: x`. The dyadic split point `0.z1000...` (`Compression.dyadicMidpoint z`) lies
strictly inside `(a(x), b(x))`, yielding global injectivity on all of `{0, 1}^*`, length bound
`|g(x)| ≤ |x| + 1`, and mass bound `μ.map g y ≤ 2 / 2^{|y|}` for every word `y`.

To invert a heavy code `true :: z` from the code alone without knowing `|x|`, the uniform
inverter scans candidate length blocks `n = 0, 1, 2, …` by evaluating the global CDF at each
block's last word `1^n` until `dyadicMidpoint z < globalCdf μ (1^n)`, then binary-searches within
block `n` bit by bit (`blockSearch`) and verifies re-encoding. Packaged through
`Turing.MultiTapeTM.exists_unboundedSearch` (backed by `exists_partial_iterateWhile`), a single
fixed binary multi-tape Turing machine recovers `x` from `g x` alone in time and space polynomial
in `|x|`, even when `|g x|` is much shorter than `|x|`, and halts precisely on `Set.range g`.

## Main definitions

* `Cslib.Complexity.PeakElimination.globalCdf`, `Cslib.Complexity.PeakElimination.globalCdfLo`,
  `Cslib.Complexity.PeakElimination.GlobalPComp`: global cumulative distribution on `{0, 1}^*`
  in length-lexicographic order and polynomial-time computability.
* `Cslib.Complexity.PeakElimination.lowerBinaryBit`,
  `Cslib.Complexity.PeakElimination.upperBinaryBit`: infinite binary expansions resolving dyadic
  endpoints (`...000...` on the lower side, `...111...` on the upper side).
* `Cslib.Complexity.PeakElimination.compress`: the globally injective peak-elimination code.
* `Cslib.Complexity.PeakElimination.blockSearch`,
  `Cslib.Complexity.PeakElimination.decodeStage`: block-wise binary search and stage function for
  code-only inversion.

## Main results

* `Cslib.Complexity.PeakElimination.rankDecode_lt_iff_shortlex`: `BitString.rankDecode` orders
  words by length and then lexicographically.
* `Cslib.Complexity.PeakElimination.hasSum_lowerBinaryBit`,
  `Cslib.Complexity.PeakElimination.hasSum_upperBinaryBit`,
  `Cslib.Complexity.PeakElimination.lowerBinaryBit_dyadic_of_ge`,
  `Cslib.Complexity.PeakElimination.upperBinaryBit_dyadic_of_ge`: exact binary-expansion values
  and dyadic-endpoint conventions.
* `Cslib.Complexity.PeakElimination.heavy_longestCommonPrefix`: the heavy payload equals the exact
  longest common prefix of the lower and upper infinite binary expansions of `a(x)` and `b(x)`.
* `Cslib.Complexity.PeakElimination.compress_polyTime`,
  `Cslib.Complexity.PeakElimination.compress_injective`,
  `Cslib.Complexity.PeakElimination.length_compress_le`,
  `Cslib.Complexity.PeakElimination.map_compress_le`: [Arora and Barak, Lemma 15.9][AroraBarak07].
* `Cslib.Complexity.PeakElimination.exists_compress_inverter`,
  `Cslib.Complexity.PeakElimination.exists_peakElimination_code`:
  [Arora and Barak, Lemma 15.9 and Chapter 15, Exercise 5][AroraBarak07] with a single fixed
  multi-tape Turing machine running in time and space polynomial in `|x|` from `g x` alone.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach* (2007 web draft),
  Chapter 1 Figure 1.7, Definition 15.2, Lemma 15.9, Chapter 15 Exercise 5][AroraBarak07]
-/

public section

namespace Cslib.Complexity.PeakElimination

open scoped ENNReal
open Turing.MultiTapeTM

/-! ### Global length-lexicographic order and CDF model -/

/-- `BitString.rankDecode` orders words strictly by length and then by numeric binary value. -/
theorem rankDecode_lt_iff_length_binaryValue (x y : List Bool) :
    BitString.rankDecode x < BitString.rankDecode y ↔
      x.length < y.length ∨
        (x.length = y.length ∧ BitString.binaryValue x < BitString.binaryValue y) := by
  have hx1 : 1 ≤ 2 ^ x.length := Nat.one_le_two_pow
  have hy1 : 1 ≤ 2 ^ y.length := Nat.one_le_two_pow
  have hxv : BitString.binaryValue x < 2 ^ x.length := BitString.binaryValue_lt_two_pow x
  have hyv : BitString.binaryValue y < 2 ^ y.length := BitString.binaryValue_lt_two_pow y
  have hpow {m n : ℕ} (h : m < n) : 2 ^ m + 2 ^ m ≤ 2 ^ n := by
    calc 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ]; omega
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) h
  rcases lt_trichotomy x.length y.length with hlt | heq | hgt
  · have := hpow hlt
    simp only [BitString.rankDecode, hlt, true_or, iff_true]
    omega
  · simp only [BitString.rankDecode, heq, lt_self_iff_false, true_and, false_or]
    omega
  · have := hpow hgt
    simp only [BitString.rankDecode, not_lt.mpr hgt.le, ne_of_gt hgt, false_and, or_false,
      iff_false]
    omega

/-- `BitString.rankDecode` is the strict length-then-lexicographic order on `{0, 1}^*`
([Arora and Barak, Chapter 1, Figure 1.7][AroraBarak07]). -/
theorem rankDecode_lt_iff_shortlex (x y : List Bool) :
    BitString.rankDecode x < BitString.rankDecode y ↔
      x.length < y.length ∨ (x.length = y.length ∧ x < y) := by
  rw [rankDecode_lt_iff_length_binaryValue]
  exact or_congr_right (and_congr_right fun h => BitString.binaryValue_lt_iff_lt h)

/-- `BitString.rankDecode` is the non-strict length-then-lexicographic order on `{0, 1}^*`. -/
theorem rankDecode_le_iff_shortlex (x y : List Bool) :
    BitString.rankDecode x ≤ BitString.rankDecode y ↔
      x.length < y.length ∨ (x.length = y.length ∧ x ≤ y) := by
  rw [← not_lt, rankDecode_lt_iff_shortlex]
  rcases lt_trichotomy x.length y.length with hlt | heq | hgt
  · simp [hlt, not_lt_of_gt hlt, ne_of_gt hlt]
  · simp [heq]
  · simp [not_lt_of_gt hgt, hgt, ne_of_gt hgt]

/-- Every word of length `n` is at most the all-ones word `1^n` in length-lexicographic order. -/
theorem rankDecode_le_replicate_true (x : List Bool) :
    BitString.rankDecode x ≤ BitString.rankDecode (List.replicate x.length true) := by
  have hx := BitString.binaryValue_lt_two_pow x
  have h1 := BitString.binaryValue_replicate_true x.length
  have h2 : 1 ≤ 2 ^ x.length := Nat.one_le_two_pow
  simp only [BitString.rankDecode, List.length_replicate]
  omega

/-- The all-ones word of any shorter length `m < |x|` strictly precedes `x`. -/
theorem rankDecode_replicate_true_lt {m : ℕ} {x : List Bool} (hm : m < x.length) :
    BitString.rankDecode (List.replicate m true) < BitString.rankDecode x :=
  (rankDecode_lt_iff_shortlex _ _).mpr (Or.inl (by simp [hm]))

/-- The predecessor of a non-empty word in length-lexicographic order: the all-ones word of length
`|x| - 1` when `x` is all-zeros, and `BitString.predWord x` otherwise. -/
@[expose] def globalPredWord (x : List Bool) : List Bool :=
  if decide (BitString.binaryValue x = 0) then
    List.replicate (x.length - 1) true
  else BitString.predWord x

/-- For any non-empty word `x`, `globalPredWord x` has rank exactly `rankDecode x - 1`. -/
theorem rankDecode_globalPredWord {x : List Bool} (hx : x ≠ []) :
    BitString.rankDecode (globalPredWord x) + 1 = BitString.rankDecode x := by
  have hlen : 1 ≤ x.length := List.length_pos_of_ne_nil hx
  unfold globalPredWord
  split_ifs with h0
  · have hv0 : BitString.binaryValue x = 0 := of_decide_eq_true h0
    have hpow : 2 ^ x.length = 2 ^ (x.length - 1) + 2 ^ (x.length - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hlen, pow_succ]
      omega
    have h1 := BitString.binaryValue_replicate_true (x.length - 1)
    have h2 : 1 ≤ 2 ^ (x.length - 1) := Nat.one_le_two_pow
    simp only [BitString.rankDecode, List.length_replicate, hv0]
    omega
  · have hv : BitString.binaryValue x ≠ 0 := by simpa using h0
    have h1 : 1 ≤ 2 ^ x.length := Nat.one_le_two_pow
    simp only [BitString.rankDecode, BitString.length_predWord, BitString.binaryValue_predWord]
    omega

/-- The global length-lexicographic predecessor is computable in polynomial time. -/
theorem globalPredWord_polyTime : ComputableInPolyTime globalPredWord encBits encBits := by
  have := Compression.predWord_polyTime
  polytime [globalPredWord]

/-- The global cumulative distribution `μ({y ≤ x})` of a distribution `μ` on `{0, 1}^*` in
length-lexicographic order [Arora and Barak, Definition 15.2 & eq. (4)][AroraBarak07]. -/
@[expose] noncomputable def globalCdf (μ : PMF (List Bool)) (x : List Bool) : ℝ≥0∞ :=
  μ.toOuterMeasure {y | BitString.rankDecode y ≤ BitString.rankDecode x}

/-- The strict lower global cumulative distribution `μ({y < x})` in length-lexicographic order. -/
noncomputable def globalCdfLo (μ : PMF (List Bool)) (x : List Bool) : ℝ≥0∞ :=
  μ.toOuterMeasure {y | BitString.rankDecode y < BitString.rankDecode x}

/-- The global cumulative distribution at `x` equals the mass strictly below `x` plus `μ x`. -/
theorem globalCdf_eq_globalCdfLo_add (μ : PMF (List Bool)) (x : List Bool) :
    globalCdf μ x = globalCdfLo μ x + μ x := by
  have hset : {y : List Bool | BitString.rankDecode y ≤ BitString.rankDecode x} =
      {y | BitString.rankDecode y < BitString.rankDecode x} ∪
        {y | BitString.rankDecode y = BitString.rankDecode x} := by
    ext
    simp only [Set.mem_ofPred_eq, Set.mem_union]; omega
  have hdisj : Disjoint {y : List Bool | BitString.rankDecode y < BitString.rankDecode x}
      {y | BitString.rankDecode y = BitString.rankDecode x} :=
    Set.disjoint_left.mpr fun _ h1 h2 => by simp only [Set.mem_ofPred_eq] at h1 h2; omega
  rw [globalCdf, globalCdfLo, hset, Probability.PMF.toOuterMeasure_union_of_disjoint _ hdisj]
  congr 1
  rw [PMF.toOuterMeasure_apply, tsum_eq_single x]
  · simp
  · exact fun y hy => Set.indicator_apply_eq_zero.mpr fun hyx =>
      (hy (BitString.rankEquiv.symm.injective hyx)).elim

/-- Nothing precedes the empty word `[]` in length-lexicographic order. -/
@[simp] theorem globalCdfLo_nil (μ : PMF (List Bool)) : globalCdfLo μ [] = 0 := by
  simp [globalCdfLo, BitString.rankDecode, BitString.binaryValue]

/-- For every non-empty word `x`, the mass strictly below `x` equals the global CDF at
`globalPredWord x`. -/
theorem globalCdfLo_eq_globalCdf_globalPredWord (μ : PMF (List Bool)) {x : List Bool}
    (hx : x ≠ []) : globalCdfLo μ x = globalCdf μ (globalPredWord x) := by
  rw [globalCdfLo, globalCdf]
  congr 1
  ext y
  have hpred := rankDecode_globalPredWord hx
  simp only [Set.mem_ofPred_eq]
  omega

/-- If `x < x'` in length-lexicographic order, `globalCdf μ x ≤ globalCdfLo μ x'`. -/
theorem globalCdf_le_globalCdfLo (μ : PMF (List Bool)) {x x' : List Bool}
    (h : BitString.rankDecode x < BitString.rankDecode x') :
    globalCdf μ x ≤ globalCdfLo μ x' := by
  refine PMF.toOuterMeasure_mono _ fun y hy => ?_
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hy ⊢
  omega

/-- `globalCdf μ` is monotone in length-lexicographic order. -/
theorem globalCdf_mono (μ : PMF (List Bool)) {x x' : List Bool}
    (h : BitString.rankDecode x ≤ BitString.rankDecode x') :
    globalCdf μ x ≤ globalCdf μ x' := by
  refine PMF.toOuterMeasure_mono _ fun y hy => ?_
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hy ⊢
  omega

/-- Every global cumulative distribution value is at most `1`. -/
theorem globalCdf_le_one (μ : PMF (List Bool)) (x : List Bool) : globalCdf μ x ≤ 1 :=
  Probability.PMF.toOuterMeasure_le_one _ _

/-- **Polynomial-time computable distribution on `{0, 1}^*`**
[Arora and Barak, §15.1.1 & Definition 15.2][AroraBarak07]: the global cumulative distribution
`globalCdf μ` is an exact rational ratio `num x / den x` of two polynomial-time computable
natural-valued functions written in binary, with `den x ≠ 0`. -/
@[expose] def GlobalPComp (μ : PMF (List Bool)) : Prop :=
  ∃ num den : List Bool → ℕ, ComputableInPolyTime num encBits encNat ∧
    ComputableInPolyTime den encBits encNat ∧ (∀ x, den x ≠ 0) ∧
    ∀ x, globalCdf μ x = (num x : ℝ≥0∞) / den x

/-! ### Binary expansions at dyadic endpoints -/

/-- The `i`-th bit (weight `2^{-(i+1)}`) of the lower binary expansion of `a ∈ [0, 1)`, which
takes the terminating `...000...` expansion at every dyadic rational. -/
noncomputable def lowerBinaryBit (a : ℝ) (i : ℕ) : Bool :=
  Nat.testBit (⌊a * (2 : ℝ) ^ (i + 1)⌋₊) 0

/-- The `i`-th bit (weight `2^{-(i+1)}`) of the upper binary expansion of `b ∈ (0, 1]`, which
takes the non-terminating `...111...` expansion at every dyadic rational and at `1`. -/
noncomputable def upperBinaryBit (b : ℝ) (i : ℕ) : Bool :=
  Nat.testBit (⌈b * (2 : ℝ) ^ (i + 1)⌉₊ - 1) 0

private theorem floor_two_pow_succ_div_two {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    ⌊a * (2 : ℝ) ^ (k + 1)⌋₊ / 2 = ⌊a * (2 : ℝ) ^ k⌋₊ := by
  symm
  rw [Nat.floor_eq_iff (by positivity)]
  set m := ⌊a * (2 : ℝ) ^ (k + 1)⌋₊
  have hm1 : (m : ℝ) ≤ a * (2 : ℝ) ^ (k + 1) := Nat.floor_le (by positivity)
  have hm2 : a * (2 : ℝ) ^ (k + 1) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hdiv : 2 * (m / 2) ≤ m ∧ m < 2 * (m / 2) + 2 := ⟨Nat.mul_div_le m 2, by omega⟩
  rw [pow_succ, ← mul_assoc] at hm1 hm2
  have h1 : ((2 * (m / 2) : ℕ) : ℝ) ≤ m := by exact_mod_cast hdiv.1
  have h2 : (m : ℝ) + 1 ≤ ((2 * (m / 2) + 2 : ℕ) : ℝ) := by exact_mod_cast hdiv.2
  push_cast at h1 h2
  constructor <;> linarith

private theorem ceil_sub_one_two_pow_succ_div_two {b : ℝ} (hb : 0 < b) (k : ℕ) :
    (⌈b * (2 : ℝ) ^ (k + 1)⌉₊ - 1) / 2 = ⌈b * (2 : ℝ) ^ k⌉₊ - 1 := by
  have hpos : 0 < ⌈b * (2 : ℝ) ^ (k + 1)⌉₊ := Nat.ceil_pos.mpr (by positivity)
  set m := ⌈b * (2 : ℝ) ^ (k + 1)⌉₊ - 1
  have hm_succ : m + 1 = ⌈b * (2 : ℝ) ^ (k + 1)⌉₊ := Nat.sub_add_cancel hpos
  have hm1 : (m : ℝ) < b * (2 : ℝ) ^ (k + 1) := by
    have hlt := Nat.ceil_lt_add_one (a := b * (2 : ℝ) ^ (k + 1)) (by positivity)
    have : ((m + 1 : ℕ) : ℝ) = (⌈b * (2 : ℝ) ^ (k + 1)⌉₊ : ℝ) := by exact_mod_cast hm_succ
    push_cast at this
    linarith
  have hm2 : b * (2 : ℝ) ^ (k + 1) ≤ (m : ℝ) + 1 := by
    have hle := Nat.le_ceil (b * (2 : ℝ) ^ (k + 1))
    have : ((m + 1 : ℕ) : ℝ) = (⌈b * (2 : ℝ) ^ (k + 1)⌉₊ : ℝ) := by exact_mod_cast hm_succ
    push_cast at this
    linarith
  have hdiv : 2 * (m / 2) ≤ m ∧ m + 1 ≤ 2 * (m / 2) + 2 := ⟨Nat.mul_div_le m 2, by omega⟩
  rw [pow_succ, ← mul_assoc] at hm1 hm2
  have hceil : ⌈b * (2 : ℝ) ^ k⌉₊ = m / 2 + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _), Nat.succ_sub_one]
    have h1 : ((2 * (m / 2) : ℕ) : ℝ) ≤ m := by exact_mod_cast hdiv.1
    have h2 : ((m + 1 : ℕ) : ℝ) ≤ ((2 * (m / 2) + 2 : ℕ) : ℝ) := by exact_mod_cast hdiv.2
    push_cast at h1 h2 ⊢
    constructor <;> linarith
  rw [hceil, Nat.add_sub_cancel]

private theorem testBit_zero_toNat (n : ℕ) : (n.testBit 0).toNat = n % 2 := by
  rw [Nat.testBit_zero]
  cases h : n % 2 with
  | zero => simp
  | succ k =>
    have : k = 0 := by omega
    subst this
    simp

/-- The first `k` bits of `lowerBinaryBit a` encode `⌊a · 2^k⌋₊` for `a ∈ [0, 1)`. -/
theorem binaryValue_lowerBinaryPrefix {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (k : ℕ) :
    BitString.binaryValue (List.ofFn fun i : Fin k => lowerBinaryBit a i.val) =
      ⌊a * (2 : ℝ) ^ k⌋₊ := by
  induction k with
  | zero =>
    simp only [List.ofFn_zero, BitString.binaryValue, List.foldl_nil, pow_zero, mul_one]
    exact (Nat.floor_eq_zero.mpr ha1).symm
  | succ k ih =>
    rw [List.ofFn_succ', List.concat_eq_append, BitString.binaryValue_snoc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, lowerBinaryBit, testBit_zero_toNat, ← floor_two_pow_succ_div_two ha0 k, Nat.div_add_mod]

/-- The first `k` bits of `upperBinaryBit b` encode `⌈b · 2^k⌉₊ - 1` for `b ∈ (0, 1]`. -/
theorem binaryValue_upperBinaryPrefix {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (k : ℕ) :
    BitString.binaryValue (List.ofFn fun i : Fin k => upperBinaryBit b i.val) =
      ⌈b * (2 : ℝ) ^ k⌉₊ - 1 := by
  induction k with
  | zero =>
    have hceil : ⌈b⌉₊ = 1 := (Nat.ceil_eq_iff one_ne_zero).mpr (by simpa using ⟨hb0, hb1⟩)
    simp [BitString.binaryValue, hceil]
  | succ k ih =>
    rw [List.ofFn_succ', List.concat_eq_append, BitString.binaryValue_snoc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, upperBinaryBit, testBit_zero_toNat, ← ceil_sub_one_two_pow_succ_div_two hb0 k,
      Nat.div_add_mod]

private theorem sum_binaryExpansion_range (f : ℕ → Bool) (k : ℕ) :
    ∑ i ∈ Finset.range k, (if f i then (2 : ℝ)⁻¹ ^ (i + 1) else 0) =
      (BitString.binaryValue (List.ofFn fun i : Fin k => f i.val) : ℝ) / (2 : ℝ) ^ k := by
  induction k with
  | zero => simp [BitString.binaryValue]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, List.ofFn_succ', List.concat_eq_append,
      BitString.binaryValue_snoc]
    simp only [Fin.val_castSucc, Fin.val_last]
    cases f k
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, add_zero, pow_succ]
      push_cast
      field_simp
    · simp only [↓reduceIte, Bool.toNat_true, inv_pow, pow_succ]
      push_cast
      field_simp

/-- `lowerBinaryBit a` is an exact binary expansion of `a ∈ [0, 1)`. -/
theorem hasSum_lowerBinaryBit {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    HasSum (fun i => if lowerBinaryBit a i then (2 : ℝ)⁻¹ ^ (i + 1) else 0) a := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun i => by split_ifs <;> positivity]
  have hsub : Filter.Tendsto (fun k : ℕ => a - (2 : ℝ)⁻¹ ^ k) Filter.atTop (nhds a) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hsub tendsto_const_nhds
    (fun k => ?_) (fun k => ?_)
  · rw [sum_binaryExpansion_range, binaryValue_lowerBinaryPrefix ha0 ha1, inv_pow,
      le_div_iff₀ (by positivity), sub_mul, inv_mul_cancel₀ (by positivity)]
    linarith [Nat.lt_floor_add_one (a * (2 : ℝ) ^ k)]
  · rw [sum_binaryExpansion_range, binaryValue_lowerBinaryPrefix ha0 ha1,
      div_le_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity)

/-- `upperBinaryBit b` is an exact binary expansion of `b ∈ (0, 1]`. -/
theorem hasSum_upperBinaryBit {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) :
    HasSum (fun i => if upperBinaryBit b i then (2 : ℝ)⁻¹ ^ (i + 1) else 0) b := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun i => by split_ifs <;> positivity]
  have hsub : Filter.Tendsto (fun k : ℕ => b - (2 : ℝ)⁻¹ ^ k) Filter.atTop (nhds b) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hsub tendsto_const_nhds
    (fun k => ?_) (fun k => ?_)
  · have hpos : 1 ≤ ⌈b * (2 : ℝ) ^ k⌉₊ := Nat.ceil_pos.mpr (by positivity)
    rw [sum_binaryExpansion_range, binaryValue_upperBinaryPrefix hb0 hb1, inv_pow,
      le_div_iff₀ (by positivity), sub_mul, inv_mul_cancel₀ (by positivity),
      Nat.cast_sub hpos, Nat.cast_one]
    linarith [Nat.le_ceil (b * (2 : ℝ) ^ k)]
  · have hpos : 1 ≤ ⌈b * (2 : ℝ) ^ k⌉₊ := Nat.ceil_pos.mpr (by positivity)
    rw [sum_binaryExpansion_range, binaryValue_upperBinaryPrefix hb0 hb1,
      div_le_iff₀ (by positivity), Nat.cast_sub hpos, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (a := b * (2 : ℝ) ^ k) (by positivity)]

private theorem dyadic_mul_two_pow_succ {p k i : ℕ} (hi : k ≤ i) :
    ((p : ℝ) / (2 : ℝ) ^ k) * (2 : ℝ) ^ (i + 1) = ((2 * (p * 2 ^ (i - k)) : ℕ) : ℝ) := by
  have hpow : (2 : ℝ) ^ (i + 1) = (2 : ℝ) ^ k * ((2 : ℝ) * (2 : ℝ) ^ (i - k)) := by
    rw [← pow_succ', ← pow_add, show k + (i - k + 1) = i + 1 by omega]
  rw [hpow, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  push_cast
  ring

/-- At any dyadic endpoint `p / 2^k` (`p < 2^k`), the lower binary expansion terminates in `false`
from bit `k` onward. -/
theorem lowerBinaryBit_dyadic_of_ge {p k i : ℕ} (hi : k ≤ i) :
    lowerBinaryBit ((p : ℝ) / (2 : ℝ) ^ k) i = false := by
  rw [lowerBinaryBit, dyadic_mul_two_pow_succ hi, Nat.floor_natCast, Nat.testBit_zero]
  simp

/-- At any positive dyadic endpoint `p / 2^k` (`0 < p`), the upper binary expansion ends in `true`
from bit `k` onward. -/
theorem upperBinaryBit_dyadic_of_ge {p k i : ℕ} (hp : 0 < p) (hi : k ≤ i) :
    upperBinaryBit ((p : ℝ) / (2 : ℝ) ^ k) i = true := by
  rw [upperBinaryBit, dyadic_mul_two_pow_succ hi, Nat.ceil_natCast, Nat.testBit_zero]
  have hpos : 0 < p * 2 ^ (i - k) := Nat.mul_pos hp (Nat.two_pow_pos _)
  simp [show (2 * (p * 2 ^ (i - k)) - 1) % 2 = 1 by omega]

/-- The upper binary expansion of `1` is constantly `true` (`1 = 0.111...`). -/
@[simp] theorem upperBinaryBit_one (i : ℕ) : upperBinaryBit 1 i = true := by
  simpa using upperBinaryBit_dyadic_of_ge (p := 1) (k := 0) (i := i) Nat.one_pos (Nat.zero_le i)

/-! ### Global peak-elimination code (Arora–Barak Lemma 15.9) -/

section Code

variable (num den : List Bool → ℕ)

/-- The numerator of `μ({y < x})` in global length-lexicographic order: `0` at `[]`, and
`num (globalPredWord x)` otherwise. -/
@[expose] def loNum (x : List Bool) : ℕ :=
  if decide (x.length = 0) then 0 else num (globalPredWord x)

/-- The denominator of `μ({y < x})` in global length-lexicographic order, matching `loNum`. -/
@[expose] def loDen (x : List Bool) : ℕ :=
  if decide (x.length = 0) then 1 else den (globalPredWord x)

/-- `x` is *heavy* under the global distribution when `μ x > 2^{-|x|}`. -/
@[expose] def heavy (x : List Bool) : Bool :=
  Compression.intervalHeavy (loNum num) (loDen den) num den x

/-- The payload `z` of a heavy word: the longest common prefix of the lower binary expansion of
`μ({y < x})` and the upper binary expansion of `μ({y ≤ x})`. -/
@[expose] def payload (x : List Bool) : List Bool :=
  Compression.intervalPayload (loNum num) (loDen den) num den x

/-- **The global peak-elimination code** [Arora and Barak, Lemma 15.9][AroraBarak07]:
`true :: payload num den x` when `x` is heavy, and `false :: x` otherwise. -/
@[expose] def compress (x : List Bool) : List Bool :=
  Compression.intervalCompress (loNum num) (loDen den) num den x

/-- The real lower global cumulative value `μ({y < x})`. -/
noncomputable def aR (x : List Bool) : ℝ := (loNum num x : ℝ) / loDen den x

/-- The real global cumulative value `μ({y ≤ x})`. -/
noncomputable def bR (x : List Bool) : ℝ := (num x : ℝ) / den x

end Code

/-- The lower denominator is nonzero whenever `den` is everywhere nonzero. -/
theorem loDen_ne_zero {den : List Bool → ℕ} (hden : ∀ x, den x ≠ 0) (x : List Bool) :
    loDen den x ≠ 0 := by
  by_cases h : x.length = 0 <;> simp [loDen, h, hden]

/-- The global heavy-word predicate is computable in polynomial time when the global cumulative
distribution is. -/
theorem heavy_polyTime {num den : List Bool → ℕ}
    (hnum : ComputableInPolyTime num encBits encNat)
    (hden : ComputableInPolyTime den encBits encNat) :
    ComputableInPolyTime (heavy num den) encBits encBool := by
  have _ := hnum.comp globalPredWord_polyTime
  have _ := hden.comp globalPredWord_polyTime
  exact Compression.intervalHeavy_polyTime (by polytime [loNum]) (by polytime [loDen]) hnum hden

/-- **Lemma 15.9, running time.** The global peak-elimination code is computable in polynomial
time when the global cumulative distribution is. -/
theorem compress_polyTime {num den : List Bool → ℕ}
    (hnum : ComputableInPolyTime num encBits encNat)
    (hden : ComputableInPolyTime den encBits encNat) :
    ComputableInPolyTime (compress num den) encBits encBits := by
  have _ := hnum.comp globalPredWord_polyTime
  have _ := hden.comp globalPredWord_polyTime
  exact Compression.intervalCompress_polyTime (by polytime [loNum]) (by polytime [loDen]) hnum hden

private theorem natCast_div_eq_ofReal {p q : ℕ} (hq : q ≠ 0) :
    (p : ℝ≥0∞) / q = ENNReal.ofReal ((p : ℝ) / q) := by
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

section Spec

variable {μ : PMF (List Bool)} {num den : List Bool → ℕ}
  (hcdf : ∀ x, globalCdf μ x = (num x : ℝ≥0∞) / den x) (hden : ∀ x, den x ≠ 0)
include hcdf hden

/-- `globalCdfLo μ x = aR num den x`. -/
theorem globalCdfLo_eq (x : List Bool) : globalCdfLo μ x = ENNReal.ofReal (aR num den x) := by
  cases x with
  | nil => simp [aR, loNum, loDen]
  | cons b t =>
    simp [aR, loNum, loDen, globalCdfLo_eq_globalCdf_globalPredWord μ (List.cons_ne_nil b t),
      hcdf, natCast_div_eq_ofReal (hden _)]

/-- `globalCdf μ x = bR num den x`. -/
theorem globalCdf_eq (x : List Bool) : globalCdf μ x = ENNReal.ofReal (bR num den x) :=
  (hcdf x).trans (natCast_div_eq_ofReal (hden x))

omit hcdf hden in
theorem aR_nonneg (x : List Bool) : 0 ≤ aR num den x := by
  unfold aR; positivity

omit hcdf hden in
theorem bR_nonneg (x : List Bool) : 0 ≤ bR num den x := by
  unfold bR; positivity

theorem bR_le_one (x : List Bool) : bR num den x ≤ 1 :=
  ENNReal.ofReal_le_one.mp (globalCdf_eq hcdf hden x ▸ globalCdf_le_one μ x)

/-- `μ x = bR x - aR x`. -/
theorem dist_eq (x : List Bool) : μ x = ENNReal.ofReal (bR num den x - aR num den x) := by
  have h := globalCdf_eq_globalCdfLo_add μ x
  rw [globalCdf_eq hcdf hden, globalCdfLo_eq hcdf hden] at h
  rw [ENNReal.ofReal_sub _ (aR_nonneg x), h, add_comm,
    ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]

theorem bR_le_aR_of_rankDecode_lt {x x' : List Bool}
    (h : BitString.rankDecode x < BitString.rankDecode x') : bR num den x ≤ aR num den x' :=
  (ENNReal.ofReal_le_ofReal_iff (aR_nonneg x')).mp
    (by simpa only [globalCdf_eq hcdf hden, globalCdfLo_eq hcdf hden] using
      globalCdf_le_globalCdfLo μ h)

theorem bR_mono_of_rankDecode_le {x x' : List Bool}
    (h : BitString.rankDecode x ≤ BitString.rankDecode x') : bR num den x ≤ bR num den x' :=
  (ENNReal.ofReal_le_ofReal_iff (bR_nonneg x')).mp
    (by simpa only [globalCdf_eq hcdf hden] using globalCdf_mono μ h)

/-- The empty word is never heavy (`μ [] ≤ 1 = 2^0`), so `compress num den [] = [false]`. -/
theorem compress_nil : compress num den [] = [false] := by
  have hb1 : bR num den [] ≤ 1 := bR_le_one hcdf hden []
  have hnot : heavy num den [] = false := by
    rw [Bool.eq_false_iff, ne_eq, heavy,
      Compression.intervalHeavy_iff (loDen_ne_zero hden []) (hden [])]
    change ¬ (aR num den [] * 2 ^ 0 + 1 < bR num den [] * 2 ^ 0)
    have ha0 : 0 ≤ aR num den [] := aR_nonneg []
    linarith
  rw [heavy] at hnot
  simp [compress, Compression.intervalCompress, hnot]

/-- For a heavy word, the payload's dyadic split point lies strictly inside `(a(x), b(x))`. -/
theorem dyadicMidpoint_payload {x : List Bool} (hh : heavy num den x = true) :
    aR num den x < Compression.dyadicMidpoint (payload num den x) ∧
    Compression.dyadicMidpoint (payload num den x) < bR num den x :=
  Compression.dyadicMidpoint_intervalPayload (loDen_ne_zero hden x) (hden x)
    (bR_le_one hcdf hden x) hh

omit hcdf hden in
private theorem binaryValue_ofFn_prefix (f : ℕ → Bool) {n k : ℕ} (hk : k ≤ n) :
    BitString.binaryValue (List.ofFn fun i : Fin k => f i.val) =
      BitString.binaryValue (List.ofFn fun i : Fin n => f i.val) / 2 ^ (n - k) := by
  set u := List.ofFn fun i : Fin n => f i.val
  have htake : u.take k = List.ofFn fun i : Fin k => f i.val :=
    List.ext_getElem (by simp [u, hk]) fun _ _ _ => by simp [u]
  have hP : 0 < 2 ^ (n - k) := Nat.two_pow_pos _
  have hv : BitString.binaryValue (u.drop k) < 2 ^ (n - k) := by
    simpa [u] using BitString.binaryValue_lt_two_pow (u.drop k)
  have hsplit : BitString.binaryValue u = BitString.binaryValue (u.take k ++ u.drop k) :=
    congrArg BitString.binaryValue (List.take_append_drop k u).symm
  rw [← htake, hsplit, BitString.binaryValue_append, List.length_drop,
    show u.length = n by simp [u], mul_comm, Nat.mul_add_div hP, Nat.div_eq_of_lt hv, add_zero]

/-- **Exact longest common prefix of the infinite binary expansions.** For every heavy word `x`,
`z = payload num den x` agrees with both `lowerBinaryBit (aR x)` and `upperBinaryBit (bR x)` at
every index `i < z.length`, while at index `z.length` the lower expansion has `false` and the
upper expansion has `true`. -/
theorem heavy_longestCommonPrefix {x : List Bool} (hh : heavy num den x = true) :
    (∀ i (hi : i < (payload num den x).length),
      lowerBinaryBit (aR num den x) i = (payload num den x)[i] ∧
      upperBinaryBit (bR num den x) i = (payload num den x)[i]) ∧
    lowerBinaryBit (aR num den x) (payload num den x).length = false ∧
    upperBinaryBit (bR num den x) (payload num den x).length = true := by
  have hlo := loDen_ne_zero hden x
  have hhi := hden x
  have hb1 := bR_le_one hcdf hden x
  obtain ⟨hA, hA'⟩ := Compression.intervalA_bounds (loN := loNum num) hlo hhi
  obtain ⟨hB, hB'⟩ := Compression.intervalB_bounds hlo hhi hh
  obtain ⟨hs1, hsn, hZ, -, -, -⟩ := Compression.intervalHeavy_spec hlo hhi hb1 hh
  set A := Compression.intervalA (loNum num) (loDen den) den x
  set B := Compression.intervalB (loDen den) num den x
  set s := Compression.intervalS (loNum num) (loDen den) num den x
  have ha0 : 0 ≤ aR num den x := aR_nonneg x
  have hgap : aR num den x * 2 ^ x.length + 1 < bR num den x * 2 ^ x.length :=
    (Compression.intervalHeavy_iff hlo hhi).mp hh
  have ha1 : aR num den x < 1 := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ x.length := by exact_mod_cast Nat.one_le_two_pow
    nlinarith
  have hb0 : 0 < bR num den x := by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ x.length := by positivity
    nlinarith
  have hAfl : ⌊aR num den x * (2 : ℝ) ^ x.length⌋₊ = A :=
    (Nat.floor_eq_iff (by positivity)).mpr ⟨hA, hA'⟩
  have hBcl : ⌈bR num den x * (2 : ℝ) ^ x.length⌉₊ - 1 = B := by
    have hceil : ⌈bR num den x * (2 : ℝ) ^ x.length⌉₊ = B + 1 := by
      rw [Nat.ceil_eq_iff (Nat.succ_ne_zero B), Nat.succ_sub_one, Nat.cast_succ]
      exact ⟨hB, hB'⟩
    rw [hceil, Nat.add_sub_cancel]
  have hAB : A < B := by
    unfold aR bR at hgap
    exact_mod_cast (show (A : ℝ) < B by linarith)
  obtain ⟨-, hdivEq, hM1, hM2⟩ := Nat.lt_commonPrefix_mid_le hAB
  change A / 2 ^ s = B / 2 ^ s at hdivEq
  change A < (2 * (A / 2 ^ s) + 1) * 2 ^ (s - 1) at hM1
  change (2 * (A / 2 ^ s) + 1) * 2 ^ (s - 1) ≤ B at hM2
  have hlenZ : (payload num den x).length = x.length - s := BitString.length_binaryWord hZ
  have hloPref (k : ℕ) (hk : k ≤ x.length) :
      BitString.binaryValue (List.ofFn fun i : Fin k => lowerBinaryBit (aR num den x) i.val) =
        A / 2 ^ (x.length - k) := by
    rw [binaryValue_ofFn_prefix _ hk, binaryValue_lowerBinaryPrefix ha0 ha1, hAfl]
  have hhiPref (k : ℕ) (hk : k ≤ x.length) :
      BitString.binaryValue (List.ofFn fun i : Fin k => upperBinaryBit (bR num den x) i.val) =
        B / 2 ^ (x.length - k) := by
    rw [binaryValue_ofFn_prefix _ hk, binaryValue_upperBinaryPrefix hb0 hb1, hBcl]
  have hloEq : (List.ofFn fun i : Fin (x.length - s) => lowerBinaryBit (aR num den x) i.val) =
      payload num den x :=
    BitString.binaryValue_injective_of_length_eq (by simp [hlenZ]) (by
      rw [hloPref _ (Nat.sub_le _ _), Nat.sub_sub_self hsn, payload,
        Compression.intervalPayload, BitString.binaryValue_binaryWord])
  have hhiEq : (List.ofFn fun i : Fin (x.length - s) => upperBinaryBit (bR num den x) i.val) =
      payload num den x :=
    BitString.binaryValue_injective_of_length_eq (by simp [hlenZ]) (by
      rw [hhiPref _ (Nat.sub_le _ _), Nat.sub_sub_self hsn, ← hdivEq, payload,
        Compression.intervalPayload, BitString.binaryValue_binaryWord])
  set Z := A / 2 ^ s
  have hpow : 2 ^ s = 2 * 2 ^ (s - 1) := by rw [← pow_succ', Nat.sub_add_cancel hs1]
  have hpos : 0 < 2 ^ (s - 1) := Nat.two_pow_pos _
  have hAdiv : A / 2 ^ (s - 1) = 2 * Z :=
    le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hpos).mpr hM1))
      ((Nat.le_div_iff_mul_le hpos).mpr (by
        calc 2 * Z * 2 ^ (s - 1) = Z * (2 * 2 ^ (s - 1)) := by ring
          _ = Z * 2 ^ s := by rw [← hpow]
          _ ≤ A := Nat.div_mul_le_self A (2 ^ s)))
  have hBdiv : B / 2 ^ (s - 1) = 2 * Z + 1 :=
    le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hpos).mpr (by
      calc B < (B / 2 ^ s + 1) * 2 ^ s := by
            simpa only [mul_comm] using Nat.lt_mul_div_succ B (Nat.two_pow_pos s)
        _ = (Z + 1) * (2 * 2 ^ (s - 1)) := by rw [← hdivEq, hpow]
        _ = (2 * Z + 2) * 2 ^ (s - 1) := by ring)))
      ((Nat.le_div_iff_mul_le hpos).mpr hM2)
  refine ⟨fun i hi => ⟨?_, ?_⟩, ?_, ?_⟩
  · have hi' : i < x.length - s := hlenZ ▸ hi
    simpa [hi, hi'] using congrArg (fun l : List Bool => l[i]?) hloEq
  · have hi' : i < x.length - s := hlenZ ▸ hi
    simpa [hi, hi'] using congrArg (fun l : List Bool => l[i]?) hhiEq
  · have hstep := hloPref (x.length - s + 1) (by omega)
    rw [List.ofFn_succ', List.concat_eq_append, BitString.binaryValue_snoc] at hstep
    simp only [Fin.val_castSucc, Fin.val_last] at hstep
    rw [hloEq, payload, Compression.intervalPayload, BitString.binaryValue_binaryWord,
      show x.length - (x.length - s + 1) = s - 1 by omega, hAdiv] at hstep
    rw [hlenZ]
    cases hb : lowerBinaryBit (aR num den x) (x.length - s)
    · rfl
    · simp only [hb, Bool.toNat_true] at hstep; omega
  · have hstep := hhiPref (x.length - s + 1) (by omega)
    rw [List.ofFn_succ', List.concat_eq_append, BitString.binaryValue_snoc] at hstep
    simp only [Fin.val_castSucc, Fin.val_last] at hstep
    rw [hhiEq, payload, Compression.intervalPayload, BitString.binaryValue_binaryWord,
      show x.length - (x.length - s + 1) = s - 1 by omega, hBdiv] at hstep
    rw [hlenZ]
    cases hb : upperBinaryBit (bR num den x) (x.length - s)
    · simp only [hb, Bool.toNat_false, add_zero] at hstep; omega
    · rfl

/-- **Lemma 15.9, global injectivity** [Arora and Barak, Lemma 15.9][AroraBarak07]:
`compress num den` is injective on all of `{0, 1}^*` (across all lengths and outside the support
of `μ`). -/
theorem compress_injective : Function.Injective (compress num den) := by
  intro x x' h
  cases hh : heavy num den x <;> cases hh' : heavy num den x'
  · rw [heavy] at hh hh'
    simpa [compress, Compression.intervalCompress, hh, hh'] using h
  · rw [heavy] at hh hh'
    simp [compress, Compression.intervalCompress, hh, hh'] at h
  · rw [heavy] at hh hh'
    simp [compress, Compression.intervalCompress, hh, hh'] at h
  · have hnot {u v : List Bool} (hu : heavy num den u = true) (hv : heavy num den v = true)
        (hlt : BitString.rankDecode u < BitString.rankDecode v)
        (heq : compress num den u = compress num den v) : False := by
      obtain ⟨-, hM2⟩ := dyadicMidpoint_payload hcdf hden hu
      obtain ⟨hM1', -⟩ := dyadicMidpoint_payload hcdf hden hv
      rw [heavy] at hu hv
      simp only [compress, Compression.intervalCompress, hu, hv, ite_true,
        List.cons.injEq, true_and] at heq
      have hba := bR_le_aR_of_rankDecode_lt hcdf hden hlt
      change Compression.dyadicMidpoint (payload num den u) < bR num den u at hM2
      change aR num den v < Compression.dyadicMidpoint (payload num den v) at hM1'
      rw [show payload num den u = payload num den v from heq] at hM2
      linarith
    rcases lt_trichotomy (BitString.rankDecode x) (BitString.rankDecode x') with hlt | heq | hgt
    · exact (hnot hh hh' hlt h).elim
    · exact BitString.rankEquiv.symm.injective heq
    · exact (hnot hh' hh hgt h.symm).elim

/-- **Lemma 15.9, length bound**: `|g(x)| ≤ |x| + 1`. -/
theorem length_compress_le (x : List Bool) : (compress num den x).length ≤ x.length + 1 :=
  Compression.length_intervalCompress_le (loDen_ne_zero hden x) (hden x) (bR_le_one hcdf hden x)

/-- **Lemma 15.9, pointwise mass bound**: `2^{|g(x)|} μ(x) ≤ 2`. -/
theorem two_pow_length_compress_mul_le (x : List Bool) :
    (2 : ℝ≥0∞) ^ (compress num den x).length * μ x ≤ 2 := by
  rw [dist_eq hcdf hden, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal
    (Compression.two_pow_length_intervalCompress_mul_le (loDen_ne_zero hden x) (hden x)
      (bR_le_one hcdf hden x))

/-- **Lemma 15.9, peak elimination on the image distribution**
[Arora and Barak, Lemma 15.9(3)][AroraBarak07]: every string `y` has pushed-forward mass at most
`2 / 2^{|y|} = 2^{-|y| + 1}`. -/
theorem map_compress_le (y : List Bool) :
    μ.map (compress num den) y ≤ 2 / (2 : ℝ≥0∞) ^ y.length := by
  by_cases hy : ∃ x, compress num den x = y
  · obtain ⟨x, rfl⟩ := hy
    rw [Probability.PMF.map_apply_of_injective _ (compress_injective hcdf hden),
      ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero _ two_ne_zero)) (Or.inl (by finiteness)),
      mul_comm]
    exact two_pow_length_compress_mul_le hcdf hden x
  · have hzero : μ.map (compress num den) y = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]
      intro x
      exact ite_eq_right fun h => hy ⟨x, h.symm⟩
    rw [hzero]
    exact zero_le

end Spec

/-! ### Uniform polynomial-time inversion from the code alone (Arora–Barak Exercise 15 §5) -/

section Inverse

variable (num den : List Bool → ℕ)

/-- Exact natural-number test for `dyadicMidpoint z < num w / den w`. -/
@[expose] def midpointLtCdf (z w : List Bool) : Bool :=
  decide ((2 * BitString.binaryValue z + 1) * den w < num w * 2 ^ (z.length + 1))

/-- One binary-search step inside the block of words of length `n`: probe the largest `n`-bit word
extending `p ++ [false]`, and append `false` if the dyadic split point lies below its CDF, or
`true` otherwise. -/
@[expose] def blockSearchStep (z : List Bool) (n : ℕ) (p : List Bool) : List Bool :=
  p ++ [!midpointLtCdf num den z (p ++ false :: List.replicate (n - 1 - p.length) true)]

/-- Binary search within the block of words of length `n` for the unique word whose CDF interval
contains `dyadicMidpoint z`. -/
@[expose] def blockSearch (z : List Bool) (n : ℕ) : List Bool :=
  (blockSearchStep num den z n)^[n] []

/-- Stage `n` of the uniform peak-elimination inverter on code `y` alone:
* light code `false :: x`: returns `some x` when `x` is light;
* heavy code `true :: z`: when `dyadicMidpoint z < globalCdf (1^n)`, binary-searches block `n`
  and returns `some x` if `compress num den x = y`;
* otherwise returns `none`. -/
@[expose] def decodeStage (y : List Bool) (n : ℕ) : Option (List Bool) :=
  match y with
  | [] => none
  | false :: x => if !heavy num den x then some x else none
  | true :: z =>
      if midpointLtCdf num den z (List.replicate n true) then
        let x := blockSearch num den z n
        if decide (compress num den x = true :: z) then some x else none
      else none

end Inverse

/-- `midpointLtCdf num den z w = true` iff `dyadicMidpoint z < bR num den w`. -/
theorem midpointLtCdf_iff {num den : List Bool → ℕ} {z w : List Bool} (hden : den w ≠ 0) :
    midpointLtCdf num den z w = true ↔ Compression.dyadicMidpoint z < bR num den w := by
  have hd : (0 : ℝ) < den w := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hden)
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (z.length + 1) := by positivity
  rw [midpointLtCdf, decide_eq_true_iff, Compression.dyadicMidpoint, bR, div_lt_div_iff₀ h2 hd,
    ← Nat.cast_lt (α := ℝ)]
  push_cast
  rfl

private theorem blockSearch_iterate_eq {num den : List Bool → ℕ} {z x : List Bool}
    (hspec : ∀ w : List Bool, w.length = x.length →
      (midpointLtCdf num den z w = true ↔ BitString.binaryValue x ≤ BitString.binaryValue w)) :
    ∀ i ≤ x.length, (blockSearchStep num den z x.length)^[i] [] = x.take i
  | 0, _ => rfl
  | i + 1, hi => by
    rw [Function.iterate_succ_apply', blockSearch_iterate_eq hspec i (Nat.le_of_succ_le hi),
      blockSearchStep, List.length_take_of_le (Nat.le_of_succ_le hi)]
    set probe := x.take i ++ false :: List.replicate (x.length - 1 - i) true
    have hplen : probe.length = x.length := by
      simp only [probe, List.length_append, List.length_cons, List.length_replicate,
        List.length_take_of_le (Nat.le_of_succ_le hi)]
      omega
    have hxi : i < x.length := hi
    have hsplit : x = x.take i ++ x[i] :: x.drop (i + 1) := by
      conv_lhs => rw [← List.take_append_drop i x, List.drop_eq_getElem_cons hxi]
    have hbit : (!midpointLtCdf num den z probe) = x[i] := by
      have hiff := hspec probe hplen
      have hrem : (x.drop (i + 1)).length = x.length - 1 - i := by simp; omega
      have hdropLt : BitString.binaryValue (x.drop (i + 1)) < 2 ^ (x.length - 1 - i) :=
        hrem ▸ BitString.binaryValue_lt_two_pow (x.drop (i + 1))
      have hones : BitString.binaryValue (List.replicate (x.length - 1 - i) true) + 1 =
          2 ^ (x.length - 1 - i) := BitString.binaryValue_replicate_true _
      have hxVal : BitString.binaryValue x =
          BitString.binaryValue (x.take i) * 2 ^ (x.length - 1 - i + 1) +
            (x[i].toNat * 2 ^ (x.length - 1 - i) + BitString.binaryValue (x.drop (i + 1))) := by
        conv_lhs => rw [hsplit]
        rw [BitString.binaryValue_append, BitString.binaryValue_cons, List.length_cons, hrem]
      have hpVal : BitString.binaryValue probe =
          BitString.binaryValue (x.take i) * 2 ^ (x.length - 1 - i + 1) +
            BitString.binaryValue (List.replicate (x.length - 1 - i) true) := by
        simp only [probe, BitString.binaryValue_append, BitString.binaryValue_cons,
          List.length_cons, List.length_replicate, Bool.toNat_false, zero_mul, zero_add]
      have hcmp : BitString.binaryValue x ≤ BitString.binaryValue probe ↔ x[i] = false := by
        cases hxb : x[i] <;> simp only [hxVal, hpVal, hxb, Bool.toNat_false, Bool.toNat_true,
          zero_mul, zero_add, one_mul, Bool.true_eq_false, iff_true, iff_false] <;> omega
      cases hm : midpointLtCdf num den z probe
      · have hnot : ¬ x[i] = false := fun hf => by
          have := hiff.mpr (hcmp.mpr hf)
          simp [hm] at this
        cases hxb : x[i]
        · exact (hnot hxb).elim
        · rfl
      · exact (hcmp.mp (hiff.mp hm)).symm
    rw [hbit, List.take_succ_eq_append_getElem hxi]

/-- Binary search within block `|x|` recovers `x` whenever `dyadicMidpoint z ∈ (a(x), b(x))`. -/
theorem blockSearch_eq {μ : PMF (List Bool)} {num den : List Bool → ℕ}
    (hcdf : ∀ w, globalCdf μ w = (num w : ℝ≥0∞) / den w) (hden : ∀ w, den w ≠ 0)
    {z x : List Bool} (hlo : aR num den x < Compression.dyadicMidpoint z)
    (hhi : Compression.dyadicMidpoint z < bR num den x) :
    blockSearch num den z x.length = x := by
  have hspec : ∀ w : List Bool, w.length = x.length →
      (midpointLtCdf num den z w = true ↔ BitString.binaryValue x ≤ BitString.binaryValue w) := by
    intro w hw
    rw [midpointLtCdf_iff (hden w)]
    constructor
    · intro hlt
      by_contra hnot
      have hwx : BitString.rankDecode w < BitString.rankDecode x :=
        (rankDecode_lt_iff_length_binaryValue w x).mpr (Or.inr ⟨hw, Nat.lt_of_not_ge hnot⟩)
      have hba := bR_le_aR_of_rankDecode_lt hcdf hden hwx
      linarith
    · intro hle
      have hxw : BitString.rankDecode x ≤ BitString.rankDecode w := by
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [BitString.binaryValue_injective_of_length_eq hw.symm heq]
        · exact ((rankDecode_lt_iff_length_binaryValue x w).mpr (Or.inr ⟨hw.symm, hlt⟩)).le
      exact hhi.trans_le (bR_mono_of_rankDecode_le hcdf hden hxw)
  simpa only [blockSearch, List.take_length] using
    blockSearch_iterate_eq hspec x.length le_rfl

private theorem midpointLtCdf_polyTime {num den : List Bool → ℕ}
    (hnum : ComputableInPolyTime num encBits encNat)
    (hden : ComputableInPolyTime den encBits encNat) :
    ComputableInPolyTime (fun p : List Bool × List Bool => midpointLtCdf num den p.1 p.2)
      (encProd encBits encBits) encBool := by
  have _ : ComputableInPolyTime (fun p : List Bool × List Bool => num p.2)
      (encProd encBits encBits) encNat := hnum.comp (by polytime)
  have _ : ComputableInPolyTime (fun p : List Bool × List Bool => den p.2)
      (encProd encBits encBits) encNat := hden.comp (by polytime)
  have h2 : ComputableInPolyTime (fun p : List Bool × List Bool => 2 ^ (p.1.length + 1))
      (encProd encBits encBits) encNat :=
    ComputableInPolyTime.binary_two_pow.comp (by polytime)
  have hlhs : ComputableInPolyTime
      (fun p : List Bool × List Bool => (2 * BitString.binaryValue p.1 + 1) * den p.2)
      (encProd encBits encBits) encNat := by
    have _ : ComputableInPolyTime (fun p : List Bool × List Bool => BitString.binaryValue p.1)
        (encProd encBits encBits) encNat :=
      ComputableInPolyTime.bitsBinaryValue.comp (by polytime)
    polytime
  have hrhs : ComputableInPolyTime
      (fun p : List Bool × List Bool => num p.2 * 2 ^ (p.1.length + 1))
      (encProd encBits encBits) encNat :=
    ComputableInPolyTime.binary_mul' (by polytime) h2
  simpa only [midpointLtCdf] using ComputableInPolyTime.binary_lt' hlhs hrhs

/-- `blockSearch` is computable in polynomial time in `(z, n)` with `n` in unary. -/
theorem blockSearch_polyTime {num den : List Bool → ℕ}
    (hnum : ComputableInPolyTime num encBits encNat)
    (hden : ComputableInPolyTime den encBits encNat) :
    ComputableInPolyTime (fun q : List Bool × ℕ => blockSearch num den q.1 q.2)
      (encProd encBits encUnary) encBits := by
  have hmid := midpointLtCdf_polyTime hnum hden
  have hstep : ComputableInPolyTime
      (fun r : (List Bool × ℕ) × List Bool => blockSearchStep num den r.1.1 r.1.2 r.2)
      (encProd (encProd encBits encUnary) encBits) encBits := by
    have hprobe : ComputableInPolyTime
        (fun r : (List Bool × ℕ) × List Bool =>
          r.2 ++ false :: List.replicate (r.1.2 - 1 - r.2.length) true)
        (encProd (encProd encBits encUnary) encBits) encBits := by
      polytime
    have hbit : ComputableInPolyTime
        (fun r : (List Bool × ℕ) × List Bool =>
          !midpointLtCdf num den r.1.1
            (r.2 ++ false :: List.replicate (r.1.2 - 1 - r.2.length) true))
        (encProd (encProd encBits encUnary) encBits) encBool :=
      ComputableInPolyTime.bool_not.comp
        (hmid.comp ((ComputableInPolyTime.fst encBits encUnary |>.comp (by polytime)).prod hprobe))
    have hsing : ComputableInPolyTime
        (fun r : (List Bool × ℕ) × List Bool =>
          [!midpointLtCdf num den r.1.1
            (r.2 ++ false :: List.replicate (r.1.2 - 1 - r.2.length) true)])
        (encProd (encProd encBits encUnary) encBits) encBits :=
      ComputableInPolyTime.bitsCons hbit (ComputableInPolyTime.const [])
    exact ComputableInPolyTime.bitsAppend (by polytime) hsing
  exact ComputableInPolyTime.iterateWithInput_of_bounded_growth
    (count := Prod.snd) (init := fun _ => [])
    (step := fun q p => blockSearchStep num den q.1 q.2 p)
    (by polytime) (ComputableInPolyTime.const []) hstep
    (growth := fun _ => 1) ⟨PolyBounded.const 1, fun q p => by simp [blockSearchStep]⟩

/-- `decodeStage` is computable in polynomial time in `(y, n)` with `n` in unary. -/
theorem decodeStage_polyTime {num den : List Bool → ℕ}
    (hnum : ComputableInPolyTime num encBits encNat)
    (hden : ComputableInPolyTime den encBits encNat) :
    ComputableInPolyTime (fun q : List Bool × ℕ => decodeStage num den q.1 q.2)
      (encProd encBits encUnary) (encSilentOption encBits) := by
  have hcomp := compress_polyTime hnum hden
  have hheavy := heavy_polyTime hnum hden
  have hsearch : ComputableInPolyTime
      (fun q : List Bool × ℕ => blockSearch num den (q.1.drop 1) q.2)
      (encProd encBits encUnary) encBits :=
    (blockSearch_polyTime hnum hden).comp
      (show ComputableInPolyTime (fun q : List Bool × ℕ => (q.1.drop 1, q.2))
        (encProd encBits encUnary) (encProd encBits encUnary) by polytime)
  have hmid : ComputableInPolyTime
      (fun q : List Bool × ℕ => midpointLtCdf num den (q.1.drop 1) (List.replicate q.2 true))
      (encProd encBits encUnary) encBool :=
    (midpointLtCdf_polyTime hnum hden).comp
      (show ComputableInPolyTime (fun q : List Bool × ℕ => (q.1.drop 1, List.replicate q.2 true))
        (encProd encBits encUnary) (encProd encBits encBits) by polytime)
  have hreenc : ComputableInPolyTime
      (fun q : List Bool × ℕ =>
        decide (compress num den (blockSearch num den (q.1.drop 1) q.2) = q.1))
      (encProd encBits encUnary) encBool :=
    ComputableInPolyTime.decide_eq' (hcomp.comp hsearch) (by polytime)
  have hlight : ComputableInPolyTime (fun q : List Bool × ℕ => !heavy num den (q.1.drop 1))
      (encProd encBits encUnary) encBool :=
    ComputableInPolyTime.bool_not.comp (hheavy.comp (by polytime))
  have hbranchHeavy : ComputableInPolyTime
      (fun q : List Bool × ℕ =>
        if midpointLtCdf num den (q.1.drop 1) (List.replicate q.2 true) then
          if decide (compress num den (blockSearch num den (q.1.drop 1) q.2) = q.1) then
            some (blockSearch num den (q.1.drop 1) q.2)
          else none
        else none)
      (encProd encBits encUnary) (encSilentOption encBits) :=
    ComputableInPolyTime.ite' hmid
      (ComputableInPolyTime.ite' hreenc
        ((ComputableInPolyTime.optionSome encBits).comp hsearch)
        (ComputableInPolyTime.const none))
      (ComputableInPolyTime.const none)
  have hbranchLight : ComputableInPolyTime
      (fun q : List Bool × ℕ =>
        if !heavy num den (q.1.drop 1) then some (q.1.drop 1) else none)
      (encProd encBits encUnary) (encSilentOption encBits) :=
    ComputableInPolyTime.ite' hlight
      ((ComputableInPolyTime.optionSome encBits).comp (by polytime))
      (ComputableInPolyTime.const none)
  have htag : ComputableInPolyTime (fun q : List Bool × ℕ => decide (q.1.take 1 = [true]))
      (encProd encBits encUnary) encBool :=
    ComputableInPolyTime.decide_eq' (encB := encBits) (by polytime)
      (ComputableInPolyTime.const [true])
  have heq : (fun q : List Bool × ℕ => decodeStage num den q.1 q.2) =
      fun q =>
        if decide (q.1.length = 0) then none
        else if decide (q.1.take 1 = [true]) then
          if midpointLtCdf num den (q.1.drop 1) (List.replicate q.2 true) then
            if decide (compress num den (blockSearch num den (q.1.drop 1) q.2) = q.1) then
              some (blockSearch num den (q.1.drop 1) q.2)
            else none
          else none
        else
          if !heavy num den (q.1.drop 1) then some (q.1.drop 1) else none := by
    funext ⟨y, n⟩
    cases y with
    | nil => simp [decodeStage]
    | cons b t => cases b <;> simp [decodeStage]
  rw [heq]
  exact ComputableInPolyTime.ite' (by polytime) (ComputableInPolyTime.const none)
    (ComputableInPolyTime.ite' htag hbranchHeavy hbranchLight)

section InverseSpec

variable {μ : PMF (List Bool)} {num den : List Bool → ℕ}
  (hcdf : ∀ w, globalCdf μ w = (num w : ℝ≥0∞) / den w) (hden : ∀ w, den w ≠ 0)

/-- Any output `some x` returned by `decodeStage` re-encodes to the input code `y`. -/
theorem eq_compress_of_decodeStage_eq_some {y x : List Bool} {n : ℕ}
    (h : decodeStage num den y n = some x) : compress num den x = y := by
  cases y with
  | nil => simp [decodeStage] at h
  | cons b t =>
    cases b
    · simp only [decodeStage] at h
      split_ifs at h with hnot
      · obtain rfl := Option.some.inj h
        have hf : heavy num den t = false := by simpa using hnot
        rw [heavy] at hf
        simp [compress, Compression.intervalCompress, hf]
    · simp only [decodeStage] at h
      split_ifs at h with _ hrec
      · obtain rfl := Option.some.inj h
        exact of_decide_eq_true hrec

/-- On a light code `compress num den x`, stage `0` immediately returns `some x`. -/
theorem decodeStage_compress_light {x : List Bool} (hl : heavy num den x = false) :
    decodeStage num den (compress num den x) 0 = some x := by
  have hli : Compression.intervalHeavy (loNum num) (loDen den) num den x = false := hl
  simp [compress, Compression.intervalCompress, hli, decodeStage, hl]

include hcdf hden

/-- On a heavy code `compress num den x`, every stage `s < x.length` returns `none`. -/
theorem decodeStage_compress_heavy_lt {x : List Bool} (hh : heavy num den x = true)
    {s : ℕ} (hs : s < x.length) :
    decodeStage num den (compress num den x) s = none := by
  obtain ⟨hlo, -⟩ := dyadicMidpoint_payload hcdf hden hh
  have hrep : bR num den (List.replicate s true) ≤ aR num den x :=
    bR_le_aR_of_rankDecode_lt hcdf hden (rankDecode_replicate_true_lt hs)
  have hfalse : midpointLtCdf num den (payload num den x) (List.replicate s true) = false := by
    rw [Bool.eq_false_iff, ne_eq, midpointLtCdf_iff (hden _)]
    linarith
  have hcomp : compress num den x = true :: payload num den x := by
    rw [heavy] at hh
    simp [compress, Compression.intervalCompress, hh, payload]
  simp [hcomp, decodeStage, hfalse]

/-- On a heavy code `compress num den x`, stage `x.length` returns `some x`. -/
theorem decodeStage_compress_heavy_eq {x : List Bool} (hh : heavy num den x = true) :
    decodeStage num den (compress num den x) x.length = some x := by
  obtain ⟨hlo, hhi⟩ := dyadicMidpoint_payload hcdf hden hh
  have hrep : bR num den x ≤ bR num den (List.replicate x.length true) :=
    bR_mono_of_rankDecode_le hcdf hden (rankDecode_le_replicate_true x)
  have htrue : midpointLtCdf num den (payload num den x) (List.replicate x.length true) = true :=
    (midpointLtCdf_iff (hden _)).mpr (hhi.trans_le hrep)
  have hsearch : blockSearch num den (payload num den x) x.length = x :=
    blockSearch_eq hcdf hden hlo hhi
  have hcomp : compress num den x = true :: payload num den x := by
    rw [heavy] at hh
    simp [compress, Compression.intervalCompress, hh, payload]
  simp [hcomp, decodeStage, htrue, hsearch]

/-- **Arora–Barak Chapter 15, Exercise 5 (explicit CDF version).**
For a polynomial-time computable global CDF `num / den` of `μ : PMF (List Bool)`, there is one
fixed finite-state binary multi-tape Turing machine `tm` and fixed constants `C, D` that takes
ONLY the code `y = compress num den x` as input, recovers `x` within time and space
`C * (x.length + 1) ^ D` for every `x : List Bool`, and halts on `y` iff
`y ∈ Set.range (compress num den)`. -/
theorem exists_compress_inverter
    (hnum : ComputableInPolyTime num encBits encNat)
    (hdenP : ComputableInPolyTime den encBits encNat) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : Turing.MultiTapeTM k Bool State) (C D : ℕ),
      (∀ x : List Bool,
        tm.ComputesInTimeAndSpace (compress num den x) x
          (C * (x.length + 1) ^ D) (C * (x.length + 1) ^ D)) ∧
      (∀ y : List Bool, tm.Halts y ↔ y ∈ Set.range (compress num den)) := by
  obtain ⟨k, State, hfin, tm, c, d, hterm, hhalts⟩ :=
    exists_unboundedSearch (decodeStage_polyTime hnum hdenP)
  refine ⟨k, State, hfin, tm, c * 3 ^ d, d, fun x => ?_, fun y => ?_⟩
  · have hlen := length_compress_le hcdf hden x
    cases hh : heavy num den x
    · have hrun := hterm (compress num den x) 0 x (fun _ hs => (Nat.not_lt_zero _ hs).elim)
        (decodeStage_compress_light hh)
      simp only [encBits_apply] at hrun
      have hbound : c * (0 + (compress num den x).length + 1) ^ d ≤
          c * 3 ^ d * (x.length + 1) ^ d := by
        rw [mul_assoc, ← Nat.mul_pow]
        exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
      exact ⟨hrun.1, hrun.2.1.mono hbound, hrun.2.2.mono hbound⟩
    · have hrun := hterm (compress num den x) x.length x
        (fun s hs => decodeStage_compress_heavy_lt hcdf hden hh hs)
        (decodeStage_compress_heavy_eq hcdf hden hh)
      simp only [encBits_apply] at hrun
      have hbound : c * (x.length + (compress num den x).length + 1) ^ d ≤
          c * 3 ^ d * (x.length + 1) ^ d := by
        rw [mul_assoc, ← Nat.mul_pow]
        exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
      exact ⟨hrun.1, hrun.2.1.mono hbound, hrun.2.2.mono hbound⟩
  · have hhy := hhalts y
    simp only [encBits_apply] at hhy
    rw [hhy]
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ht
      exact ⟨x, eq_compress_of_decodeStage_eq_some hx⟩
    · rintro ⟨x, rfl⟩
      cases hh : heavy num den x
      · exact ⟨0, by simp [decodeStage_compress_light hh]⟩
      · exact ⟨x.length, by simp [decodeStage_compress_heavy_eq hcdf hden hh]⟩

end InverseSpec

/-- **Arora–Barak Lemma 15.9 and Chapter 15, Exercise 5** [AroraBarak07]:
for every polynomial-time computable global distribution `μ : PMF (List Bool)` on `{0, 1}^*`,
there exists a polynomial-time computable, globally injective peak-elimination code
`g : List Bool → List Bool` satisfying `|g x| ≤ |x| + 1` and `μ.map g y ≤ 2 / 2^{|y|}` for every
`y : List Bool`, together with one fixed finite-state binary multi-tape Turing machine `tm` that
recovers `x` from `g x` alone in time and space polynomial in `|x|` and halts precisely on
`Set.range g`. -/
theorem exists_peakElimination_code {μ : PMF (List Bool)} (hμ : GlobalPComp μ) :
    ∃ g : List Bool → List Bool,
      ComputableInPolyTime g encBits encBits ∧
      Function.Injective g ∧
      (∀ x, (g x).length ≤ x.length + 1) ∧
      (∀ y, μ.map g y ≤ 2 / (2 : ℝ≥0∞) ^ y.length) ∧
      ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : Turing.MultiTapeTM k Bool State) (C D : ℕ),
        (∀ x : List Bool,
          tm.ComputesInTimeAndSpace (g x) x
            (C * (x.length + 1) ^ D) (C * (x.length + 1) ^ D)) ∧
        (∀ y : List Bool, tm.Halts y ↔ y ∈ Set.range g) := by
  obtain ⟨num, den, hnum, hdenP, hden0, hcdf⟩ := hμ
  exact ⟨compress num den, compress_polyTime hnum hdenP, compress_injective hcdf hden0,
    length_compress_le hcdf hden0, map_compress_le hcdf hden0,
    exists_compress_inverter hcdf hden0 hnum hdenP⟩

/-! ### Checked boundary clients -/

-- Collision witness for the per-length ensemble code `Compression.compress`: the ensemble
-- concentrated on `0^n` at each length sends both `[false]` and `[false, false]` to `[true]`.
private example :
    Compression.compress (fun _ => 1) (fun _ => 1) [false] = [true] ∧
    Compression.compress (fun _ => 1) (fun _ => 1) [false, false] = [true] := by
  decide

-- Dyadic endpoint convention: `lowerBinaryBit` terminates in `false` at `1/2`, while
-- `upperBinaryBit` ends in `true` at `1/2` and at `1`.
private example :
    lowerBinaryBit (1 / 2 : ℝ) 0 = true ∧
    lowerBinaryBit (1 / 2 : ℝ) 1 = false ∧
    upperBinaryBit (1 / 2 : ℝ) 0 = false ∧
    upperBinaryBit (1 / 2 : ℝ) 1 = true ∧
    upperBinaryBit 1 0 = true ∧
    upperBinaryBit 1 1 = true := by
  refine ⟨?_, ?_, ?_, ?_, upperBinaryBit_one 0, upperBinaryBit_one 1⟩
  · unfold lowerBinaryBit
    norm_num
  · simpa using lowerBinaryBit_dyadic_of_ge (p := 1) (k := 1) (i := 1) le_rfl
  · unfold upperBinaryBit
    norm_num
  · simpa using upperBinaryBit_dyadic_of_ge (p := 1) (k := 1) (i := 1) Nat.one_pos le_rfl

-- Empty word point mass `PMF.pure []`: `GlobalPComp` holds, `[]` is light
-- (`compress [] = [false]`), and `decodeStage` recovers `[]` at stage `0`.
private example :
    GlobalPComp (PMF.pure ([] : List Bool)) ∧
    compress (fun _ => 1) (fun _ => 1) [] = [false] ∧
    decodeStage (fun _ => 1) (fun _ => 1) [false] 0 = some [] := by
  refine ⟨⟨fun _ => 1, fun _ => 1, .const 1, .const 1, fun _ => one_ne_zero, fun x => ?_⟩,
    by decide, by decide⟩
  simp [globalCdf, BitString.rankDecode, BitString.binaryValue]

-- Two adjacent heavy words sharing the dyadic boundary `1/2`: mass `1/2` on `[false, false]`
-- (interval `(0, 1/2]`) and `1/2` on `[false, true]` (interval `(1/2, 1]`).
-- `compress` sends `[false, false] ↦ [true, false]` (midpoint `1/4`) and
-- `[false, true] ↦ [true, true]` (midpoint `3/4`); `decodeStage` returns `none` at stages `0, 1`
-- and recovers each word at stage `2`.
private example :
    let num : List Bool → ℕ := fun x =>
      if BitString.rankDecode x < 3 then 0 else if BitString.rankDecode x = 3 then 1 else 2
    let den : List Bool → ℕ := fun _ => 2
    compress num den [] = [false] ∧
    compress num den [false, false] = [true, false] ∧
    compress num den [false, true] = [true, true] ∧
    decodeStage num den [true, false] 0 = none ∧
    decodeStage num den [true, false] 1 = none ∧
    decodeStage num den [true, false] 2 = some [false, false] ∧
    decodeStage num den [true, true] 0 = none ∧
    decodeStage num den [true, true] 1 = none ∧
    decodeStage num den [true, true] 2 = some [false, true] := by
  decide

/-- Comparing `BitString.rankDecode x` against a fixed threshold word `w` is polynomial-time
computable. -/
theorem computableInPolyTime_rankDecode_lt (w : List Bool) :
    ComputableInPolyTime
      (fun x : List Bool => decide (BitString.rankDecode x < BitString.rankDecode w))
      encBits encBool := by
  have h1 : ComputableInPolyTime (fun x : List Bool => decide (x.length < w.length))
      encBits encBool := by
    polytime
  have h2 : ComputableInPolyTime (fun x : List Bool => decide (x.length = w.length))
      encBits encBool := by
    polytime
  have h3 : ComputableInPolyTime
      (fun x : List Bool => decide (BitString.binaryValue x < BitString.binaryValue w))
      encBits encBool :=
    ComputableInPolyTime.binary_lt' ComputableInPolyTime.bitsBinaryValue (.const _)
  have heq : (fun x : List Bool => decide (BitString.rankDecode x < BitString.rankDecode w)) =
      fun x => decide (x.length < w.length) ||
        (decide (x.length = w.length) &&
          decide (BitString.binaryValue x < BitString.binaryValue w)) := by
    funext x
    simp [rankDecode_lt_iff_length_binaryValue]
  rw [heq]
  exact ComputableInPolyTime.bool_or' h1 (ComputableInPolyTime.bool_and' h2 h3)

-- Short code decoding to a longer word with dyadic boundaries and empty word:
-- mass `1/4` on `[]` (light, `b([]) = 1/4`) and mass `3/4` on `w = [true, false, true, false]`
-- (length `4`, rank `25`, interval `(1/4, 1]`). The 4-bit word compresses to the 1-bit code
-- `[true]`; `decodeStage` returns `none` at stages `0..3` and recovers `w` at stage `4`, and the
-- distribution satisfies `GlobalPComp`, instantiating `exists_peakElimination_code`.
private example :
    let w : List Bool := [true, false, true, false]
    let μ : PMF (List Bool) :=
      (Probability.PMF.uniformOfFintype (Fin 4)).map fun i => if i = 0 then [] else w
    let num : List Bool → ℕ :=
      fun x => if BitString.rankDecode x < BitString.rankDecode w then 1 else 4
    let den : List Bool → ℕ := fun _ => 4
    GlobalPComp μ ∧
    compress num den [] = [false] ∧
    compress num den w = [true] ∧
    decodeStage num den [false] 0 = some [] ∧
    decodeStage num den [true] 0 = none ∧
    decodeStage num den [true] 1 = none ∧
    decodeStage num den [true] 2 = none ∧
    decodeStage num den [true] 3 = none ∧
    decodeStage num den [true] 4 = some w := by
  set w : List Bool := [true, false, true, false]
  set μ : PMF (List Bool) :=
    (Probability.PMF.uniformOfFintype (Fin 4)).map fun i => if i = 0 then [] else w
  set num : List Bool → ℕ := fun x =>
    if BitString.rankDecode x < BitString.rankDecode w then 1 else 4
  set den : List Bool → ℕ := fun _ => 4
  have hnumP : ComputableInPolyTime num encBits encNat := by
    simpa only [num, decide_eq_true_eq] using
      ComputableInPolyTime.ite' (encMid := encNat)
        (computableInPolyTime_rankDecode_lt w) (.const 1) (.const 4)
  have hcdf : ∀ x, globalCdf μ x = (num x : ℝ≥0∞) / den x := by
    classical
    intro x
    have h0 : BitString.rankDecode [] ≤ BitString.rankDecode x := Nat.zero_le _
    rw [globalCdf, PMF.toOuterMeasure_map_apply, Probability.PMF.toOuterMeasure_uniformOfFintype]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    by_cases hx : BitString.rankDecode x < BitString.rankDecode w
    · have hnot : ¬ BitString.rankDecode w ≤ BitString.rankDecode x := by omega
      have hset : (Finset.univ.filter fun i : Fin 4 =>
          BitString.rankDecode (if i = 0 then [] else w) ≤ BitString.rankDecode x) = {0} := by
        ext i
        fin_cases i <;> simp [h0, hnot]
      rw [hset]
      simp [num, den, hx, div_eq_mul_inv]
    · have hle : BitString.rankDecode w ≤ BitString.rankDecode x := by omega
      have hset : (Finset.univ.filter fun i : Fin 4 =>
          BitString.rankDecode (if i = 0 then [] else w) ≤ BitString.rankDecode x) =
          Finset.univ := by
        ext i
        fin_cases i <;> simp [h0, hle]
      rw [hset]
      simp [num, den, hx, div_eq_mul_inv]
  exact ⟨⟨num, den, hnumP, .const 4, fun _ => by decide, hcdf⟩,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end Cslib.Complexity.PeakElimination
