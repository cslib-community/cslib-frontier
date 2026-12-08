/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Streaming.Basic
public import CslibFrontier.Computability.Streaming.Frequency
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import CslibFrontier.Computability.Communication.Functions
import CslibFrontier.Computability.Communication.InformationDisjointness
import CslibFrontier.Computability.Streaming.Communication
import CslibFrontier.Computability.Streaming.GapHammingLowerBound
import CslibFrontier.Computability.Streaming.GraphStream
import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Space lower bounds for join-size estimation, heavy hitters, and distinct elements

This module proves three complementary one-pass streaming space lower bounds directly on canonical
`Cslib.Streaming.Randomized` algorithms (`CslibFrontier.Computability.Streaming.Basic`):

1. **Alon–Gibbons–Matias–Szegedy join-size space lower bounds**
   [AlonGibbonsMatiasSzegedy1999, Theorem 4.3]:
   For tagged equijoin streams `s : List (α ⊕ α)` (matching
   `CslibFrontier.Computability.Streaming.JoinSize`, where `Sum.inl` populates the left relation
   `s.filterMap Sum.getLeft?` and `Sum.inr` populates the right relation
   `s.filterMap Sum.getRight?`):
   * **Sanity-bound lower bound (`joinSize_sanity_space_lower_bound`):** distinguishing
     `joinSize = 0` from `joinSize ≥ B` (`1 ≤ B`) with error at most `1 / 3` on relations of size
     at most `M` requires `min |α| (M / (Nat.sqrt (B - 1) + 1)) ≤ 80 * (b + 1)` bits of memory
     (via the `Ω(r)` randomized disjointness bound
     `Cslib.Communication.disjointness_ecomplexityFun_ge` with key multiplicity
     `Nat.sqrt (B - 1) + 1`).
   * **Multiplicative approximation lower bound (`joinSize_multiplicative_space_lower_bound`):**
     approximating `joinSize` within any finite multiplicative factor `C ≥ 1` on streams of length
     at most `2 |α|` requires `|α| ≤ 80 * (b + 1)` bits.
   * **Precision lower bound on balanced joins (`joinSize_approx_space_lower_bound`,
     `joinSize_inv_sq_space_lower_bound`):** estimating `joinSize` within additive error
     `ε * √(F₂(L) * F₂(R))` (matching `Cslib.Streaming.solves_joinSketchRandom`) with error at most
     `1 / 3` satisfies `N ≤ 7056 * b + 21312` on `Fin M ⊕ Fin M` whenever `2 * N ≤ M` and
     `9 * ε ^ 2 * N < 1` (`joinSize_approx_space_lower_bound`), and over any finite key type `α`
     with `0 < ε` and `1 / (5 * ε ^ 2) ≤ |α|` satisfies `1 / (10 * ε ^ 2) ≤ 7056 * b + 21313`
     (`joinSize_inv_sq_space_lower_bound`, via
     `Cslib.Streaming.oneWay_gapHamming_lower_bound_one_third`, matching the `O(ε⁻²)` tug-of-war
     sketch in `CslibFrontier.Computability.Streaming.JoinSize`).
2. **Yao / information-theoretic heavy-hitter space lower bounds**
   (matching the deterministic upper bound of [MisraGries1982] in
   `CslibFrontier.Computability.Streaming.MisraGries`):
   * **Candidate-set recovery (`heavyHitters_randomized_space_lower_bound`):** any randomized
     public-coin streaming algorithm over `Fin n` (`1 ≤ k`, `1 ≤ n`) outputting a set `T` of size
     at most `2 k` containing every `(1 / (2 k))`-heavy hitter with error at most `1 / 3` on
     streams of length at most `k` requires `k * log₂ (n / (4 * k)) - 1 ≤ b` bits.
   * **Point-query frequency estimation (`heavyHitters_pointQuery_randomized_space_lower_bound`):**
     any randomized public-coin streaming algorithm over `Fin n` (`1 ≤ k`, `1 ≤ n`) estimating
     every item count within additive error `≤ s.length / (2 * k + 1)` with error at most `1 / 3`
     on streams of length at most `k` requires `k * log₂ (n / (4 * k)) - 1 ≤ b` bits.
3. **Seed-charged `Ω(log n)` lower bound for approximate `F₀` and `F_k` (`k ≠ 1`)**
   (adapting the code construction of [AlonMatiasSzegedy1999, Proposition 3.7] to the seed-charged
   `|S| ≤ 2 ^ s` public-coin `Cslib.Streaming.Randomized` model, complementing the private-coin
   `Ω(log n)` barrier discussed in [Woodruff2004]):
   * `freqMoment_seedCharged_log_lower_bound` and `distinctElements_seedCharged_log_lower_bound`:
     any randomized streaming algorithm over `Fin n` using `b` working-memory bits and at most
     `2 ^ s` random seeds (`s` seed bits) that `(1 ± η)`-approximates `F_k` (`k ≠ 1`, including
     `F₀ = st.toFinset.card`, `7 * η < 1`) with error at most `1 / 3` on streams of length at most
     `2 * (n / 16)` satisfies `log₂ (n / 16) ≤ b + s`, complementing the free-public-coin
     `Ω(ε⁻²)` bound in `CslibFrontier.Computability.Streaming.GapHammingLowerBound`.

## Scope

* **Insert-only streams:** All lower bounds are proved on canonical insert-only
  `Cslib.Streaming.Randomized` algorithms over `List α` (without deletions or turnstile updates);
  turnstile join sketches and turnstile heavy-hitter algorithms are outside this module.
* **Tagged equijoin streams (`α ⊕ α`):** Join-size lower bounds follow
  `CslibFrontier.Computability.Streaming.JoinSize`, representing the two relations as
  `s.filterMap Sum.getLeft?` and `s.filterMap Sum.getRight?` on a single tagged stream
  `s : List (α ⊕ α)`.
* **Seed-charged vs. free public-coin randomness:** Under the free public-coin convention of
  `Cslib.Streaming.Randomized`, an additive `Ω(log n)` lower bound for constant-error `F₀` does not
  hold (public-coin subsampling achieves `O(ε⁻² + log log n)` working memory without charging hash
  seeds). Accordingly, `freqMoment_seedCharged_log_lower_bound` and
  `distinctElements_seedCharged_log_lower_bound` charge both working memory (`b` bits) and
  random-seed entropy (`|S| ≤ 2 ^ s` supported deterministic algorithms), yielding
  `log₂ (n / 16) ≤ b + s`, whereas Sections 1–2 hold even with free public coins.
* **Natural-number moment orders (`k : ℕ`, `k ≠ 1`):** `freqMoment_seedCharged_log_lower_bound`
  covers every natural-number frequency moment `k ≠ 1` (`k = 0` and `k ≥ 2`), rather than arbitrary
  real `k ∈ [0, ∞) \ {1}` as in [Woodruff2004].

## Main results

* `Cslib.Streaming.joinSize_sanity_space_lower_bound`: AGMS sanity-bound lower bound
  `Ω(min(|α|, M / (√(B - 1) + 1)))` (`1 ≤ B`) for join-size estimation
  [AlonGibbonsMatiasSzegedy1999, Theorem 4.3].
* `Cslib.Streaming.joinSize_multiplicative_space_lower_bound`: `Ω(|α|)` lower bound for any
  multiplicative join-size approximation [AlonGibbonsMatiasSzegedy1999, Theorem 4.3].
* `Cslib.Streaming.joinSize_approx_space_lower_bound`,
  `Cslib.Streaming.joinSize_inv_sq_space_lower_bound`: `Ω(min(|α|, ε⁻²))` precision lower bounds
  for estimating join size within `ε * √(F₂(L) * F₂(R))` via Gap-Hamming Distance
  [AlonGibbonsMatiasSzegedy1999, Section 4] [Woodruff2004] [JayramKumarSivakumar2008, Theorem 1].
* `Cslib.Streaming.heavyHitters_randomized_space_lower_bound`,
  `Cslib.Streaming.heavyHitters_pointQuery_randomized_space_lower_bound`: `Ω(k log (n / k))`
  Yao / information-theoretic counting lower bounds for heavy hitters and additive point queries
  (matching the upper bound of [MisraGries1982]).
* `Cslib.Streaming.freqMoment_seedCharged_log_lower_bound`,
  `Cslib.Streaming.distinctElements_seedCharged_log_lower_bound`: `Ω(log n)` total-space
  (state + seed) lower bound for approximate `F_k` (`k ≠ 1`) and distinct elements
  `F₀ = st.toFinset.card`, adapting [AlonMatiasSzegedy1999, Proposition 3.7] to seed-charged
  public-coin `Cslib.Streaming.Randomized` and complementing [Woodruff2004].

## References

* [N. Alon, P. B. Gibbons, Y. Matias, and M. Szegedy, *Tracking join and self-join sizes in
  limited storage*][AlonGibbonsMatiasSzegedy1999]
* [N. Alon, Y. Matias, and M. Szegedy, *The space complexity of approximating the frequency
  moments*][AlonMatiasSzegedy1999]
* [T. S. Jayram, R. Kumar, and D. Sivakumar, *The one-way communication complexity of Hamming
  distance*][JayramKumarSivakumar2008]
* [J. Misra and D. Gries, *Finding repeated elements*][MisraGries1982]
* [D. P. Woodruff, *Optimal space lower bounds for all frequency moments*][Woodruff2004]
-/

public section

namespace Cslib.Streaming

open Finset Communication
open scoped BigOperators ENNReal

/-! ### Section 1: AGMS join-size space lower bounds via Disjointness and Gap-Hamming Distance -/

/-- Exact arithmetic lower bound for `disjointness_ecomplexityFun_ge` at error `1 / 3`:
`r ≤ 80 * c` whenever `PublicCoin.ecomplexityFun (1 / 3) (disjointness (ι := Fin r)) ≤ c`. -/
private theorem card_le_eighty_mul_of_disjointness_ecomplexity_le {r c : ℕ}
    (hc : PublicCoin.ecomplexityFun (1 / 3) (disjointness (ι := Fin r)) ≤ (c : ℕ∞)) :
    r ≤ 80 * c := by
  have hlb := disjointness_ecomplexityFun_ge r (ε := 1 / 3) (by norm_num)
  have hle : ENNReal.ofReal ((r : ℝ) * ((Real.sqrt (1 - 1 / 3) - Real.sqrt (1 / 3)) ^ 2 / 4)) ≤
      ENNReal.ofReal (c : ℝ) := by
    have h1 : (PublicCoin.ecomplexityFun (1 / 3) (disjointness (ι := Fin r)) : ℝ≥0∞) ≤
        ((c : ℕ∞) : ℝ≥0∞) := by exact_mod_cast hc
    have h2 : ((c : ℕ∞) : ℝ≥0∞) = ENNReal.ofReal (c : ℝ) := by
      simp [ENNReal.ofReal_natCast]
    exact hlb.trans (h2 ▸ h1)
  have hreal : (r : ℝ) * ((Real.sqrt (1 - 1 / 3) - Real.sqrt (1 / 3)) ^ 2 / 4) ≤ (c : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg c)).mp hle
  have hconst : (1 / 80 : ℝ) ≤ (Real.sqrt (1 - 1 / 3) - Real.sqrt (1 / 3)) ^ 2 / 4 := by
    have hsq2 : Real.sqrt 2 ≤ 57 / 40 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hprod : Real.sqrt (2 / 3 : ℝ) * Real.sqrt (1 / 3 : ℝ) = Real.sqrt 2 / 3 := by
      rw [← Real.sqrt_mul (by norm_num), show (2 / 3 : ℝ) * (1 / 3) = 2 / 3 ^ 2 by norm_num,
        Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    have hsq : (Real.sqrt (1 - 1 / 3 : ℝ) - Real.sqrt (1 / 3 : ℝ)) ^ 2 =
        1 - 2 * (Real.sqrt 2 / 3) := by
      rw [show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num, sub_sq, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by norm_num), mul_assoc, hprod]
      ring
    rw [hsq]
    linarith
  have hr : (r : ℝ) ≤ 80 * (c : ℝ) := by
    have := mul_le_mul_of_nonneg_left hconst (Nat.cast_nonneg (α := ℝ) r)
    linarith
  exact_mod_cast hr

/-- Encode a bit string `x : BitString r` into a tagged stream over `α ⊕ α` by embedding `Fin r`
along `e : Fin r ↪ α`, tagging with `tag : α → α ⊕ α`, and repeating each active key `q` times. -/
private def taggedRepeatStream {α : Type*} {r : ℕ} (e : Fin r ↪ α) (tag : α → α ⊕ α)
    (q : ℕ) (x : BitString r) : List (α ⊕ α) :=
  ((List.finRange r).filter fun i => x i).flatMap fun i => List.replicate q (tag (e i))

private theorem length_taggedRepeatStream_le {α : Type*} {r : ℕ} (e : Fin r ↪ α)
    (tag : α → α ⊕ α) (q : ℕ) (x : BitString r) :
    (taggedRepeatStream e tag q x).length ≤ r * q := by
  simp only [taggedRepeatStream, List.length_flatMap, List.map_const', List.sum_replicate,
    smul_eq_mul, List.length_replicate]
  have hlen : ((List.finRange r).filter fun i => x i).length ≤ r := by
    simpa [List.length_finRange] using List.length_filter_le (fun i => x i) (List.finRange r)
  exact Nat.mul_le_mul_right q hlen

private theorem filterMap_left_taggedRepeatStream {α : Type*} {r : ℕ} (e : Fin r ↪ α)
    (q : ℕ) (x y : BitString r) :
    (taggedRepeatStream e Sum.inl q x ++ taggedRepeatStream e Sum.inr q y).filterMap
        Sum.getLeft? =
      ((List.finRange r).filter fun i => x i).flatMap fun i => List.replicate q (e i) := by
  have hL : (taggedRepeatStream e Sum.inl q x).filterMap Sum.getLeft? =
      ((List.finRange r).filter fun i => x i).flatMap fun i => List.replicate q (e i) := by
    simp [taggedRepeatStream, List.filterMap_flatMap, List.filterMap_replicate]
  have hR : (taggedRepeatStream e Sum.inr q y).filterMap Sum.getLeft? = [] := by
    simp [taggedRepeatStream, List.filterMap_flatMap, List.filterMap_replicate]
  rw [List.filterMap_append, hL, hR, List.append_nil]

private theorem filterMap_right_taggedRepeatStream {α : Type*} {r : ℕ} (e : Fin r ↪ α)
    (q : ℕ) (x y : BitString r) :
    (taggedRepeatStream e Sum.inl q x ++ taggedRepeatStream e Sum.inr q y).filterMap
        Sum.getRight? =
      ((List.finRange r).filter fun i => y i).flatMap fun i => List.replicate q (e i) := by
  have hL : (taggedRepeatStream e Sum.inl q x).filterMap Sum.getRight? = [] := by
    simp [taggedRepeatStream, List.filterMap_flatMap, List.filterMap_replicate]
  have hR : (taggedRepeatStream e Sum.inr q y).filterMap Sum.getRight? =
      ((List.finRange r).filter fun i => y i).flatMap fun i => List.replicate q (e i) := by
    simp [taggedRepeatStream, List.filterMap_flatMap, List.filterMap_replicate]
  rw [List.filterMap_append, hL, hR, List.nil_append]

private theorem count_flatMap_replicate_finRange {α : Type*} [DecidableEq α] {r : ℕ}
    (e : Fin r ↪ α) (q : ℕ) (x : BitString r) (a : α) :
    (((List.finRange r).filter fun i => x i).flatMap fun i => List.replicate q (e i)).count a =
      ∑ i : Fin r, if x i = true ∧ e i = a then q else 0 := by
  have h1 : (((List.finRange r).filter fun i => x i).flatMap
      fun i => List.replicate q (e i)).count a =
      (((List.finRange r).filter fun i => x i).map
        fun i => (List.replicate q (e i)).count a).sum := List.count_flatMap
  rw [h1]
  have hsum : ∀ l : List (Fin r),
      ((l.filter fun i => x i).map fun i => (List.replicate q (e i)).count a).sum =
      (l.map fun i => if x i = true ∧ e i = a then q else 0).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      by_cases hx : x i = true
      · simp only [hx, List.filter_cons_of_pos, List.map_cons, List.sum_cons, true_and]
        rw [ih, List.count_replicate]
        congr 1
        by_cases h : e i = a
        · subst h
          simp
        · simp [h]
      · simp [hx, ih]
  rw [hsum, ← Fin.sum_univ_def]

private theorem joinSize_taggedRepeatStream {α : Type*} [DecidableEq α] {r : ℕ}
    (e : Fin r ↪ α) (q : ℕ) (x y : BitString r) :
    joinSize
      ((taggedRepeatStream e Sum.inl q x ++ taggedRepeatStream e Sum.inr q y).filterMap
        Sum.getLeft?)
      ((taggedRepeatStream e Sum.inl q x ++ taggedRepeatStream e Sum.inr q y).filterMap
        Sum.getRight?) =
      #{i : Fin r | x i = true ∧ y i = true} * q ^ 2 := by
  rw [filterMap_left_taggedRepeatStream, filterMap_right_taggedRepeatStream]
  set u := ((List.finRange r).filter fun i => x i).flatMap fun i => List.replicate q (e i)
  set v := ((List.finRange r).filter fun i => y i).flatMap fun i => List.replicate q (e i)
  have hsub : u.toFinset ⊆ (Finset.univ : Finset (Fin r)).image e := by
    intro a ha
    rw [List.mem_toFinset] at ha
    rcases List.mem_flatMap.mp ha with ⟨i, _, hi⟩
    rw [List.mem_replicate] at hi
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.2.symm⟩
  rw [joinSize_eq_sum_of_subset hsub, Finset.sum_image fun _ _ _ _ h => e.injective h]
  have hcount (z : BitString r) (i : Fin r) :
      (((List.finRange r).filter fun j => z j).flatMap fun j => List.replicate q (e j)).count
        (e i) = if z i = true then q else 0 := by
    rw [count_flatMap_replicate_finRange, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : e j ≠ e i := fun h => hji (e.injective h)
      simp [hne]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  have hterm (i : Fin r) :
      u.count (e i) * v.count (e i) = if x i = true ∧ y i = true then q ^ 2 else 0 := by
    rw [hcount x i, hcount y i]
    by_cases hx : x i = true <;> by_cases hy : y i = true <;> simp [hx, hy, sq]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]

private theorem disjointness_ecomplexity_le_of_joinSize_sanity {σ α : Type*} [DecidableEq α]
    {r M q B b : ℕ} {T : ℝ} (hq_sq : B ≤ q ^ 2) (hrq_le : r * q ≤ M) (e : Fin r ↪ α)
    (μ : Randomized σ (α ⊕ α) ℝ)
    (hsolves : μ.Solves (1 / 3) (fun s ans =>
      (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) = 0 → ans < T) ∧
      (B ≤ joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) → T ≤ ans)) (2 * M))
    (hspace : μ.SpaceLE M b) :
    PublicCoin.ecomplexityFun (1 / 3) (disjointness (ι := Fin r)) ≤ (b + 1 : ℕ∞) := by
  let u : BitString r → List (α ⊕ α) := taggedRepeatStream e Sum.inl q
  let v : BitString r → List (α ⊕ α) := taggedRepeatStream e Sum.inr q
  let dec : ℝ → Bool := fun ans => decide (ans < T)
  refine μ.ecomplexityFun_le_of_spaceLE hspace u v
    (fun x => (length_taggedRepeatStream_le e Sum.inl q x).trans hrq_le) dec
    (disjointness (ι := Fin r)) fun x y => ?_
  have hlen : (u x ++ v y).length ≤ 2 * M := by
    rw [List.length_append]
    have h1 : (u x).length ≤ M := (length_taggedRepeatStream_le e Sum.inl q x).trans hrq_le
    have h2 : (v y).length ≤ M := (length_taggedRepeatStream_le e Sum.inr q y).trans hrq_le
    omega
  have hjs := joinSize_taggedRepeatStream e q x y
  refine (Probability.PMF.toOuterMeasure_toReal_mono μ (s := {A | dec (A.run (u x ++ v y)) ≠
      disjointness x y}) (t := {A | ¬ ((joinSize ((u x ++ v y).filterMap Sum.getLeft?)
      ((u x ++ v y).filterMap Sum.getRight?) = 0 → A.run (u x ++ v y) < T) ∧
      (B ≤ joinSize ((u x ++ v y).filterMap Sum.getLeft?)
        ((u x ++ v y).filterMap Sum.getRight?) → T ≤ A.run (u x ++ v y)))}) fun A hA => ?_).trans
    (hsolves (u x ++ v y) hlen)
  intro hgood
  apply hA
  change decide (A.run (u x ++ v y) < T) = disjointness x y
  by_cases hdisj : disjointness x y = true
  · rw [hdisj]
    have hempty : #{i : Fin r | x i = true ∧ y i = true} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ ⟨hx, hy⟩
      simp only [disjointness, decide_eq_true_eq] at hdisj
      have := hdisj i
      simp [hx, hy] at this
    exact decide_eq_true (hgood.1 (by rw [hjs, hempty, zero_mul]))
  · have hfalse : disjointness x y = false := Bool.eq_false_iff.mpr hdisj
    rw [hfalse]
    have hpos : 1 ≤ #{i : Fin r | x i = true ∧ y i = true} := by
      rw [Finset.one_le_card]
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hdisj
      simp only [disjointness, decide_eq_true_eq]
      intro i
      by_contra hnot
      have hboth : x i = true ∧ y i = true := by
        cases hx : x i <;> cases hy : y i <;> simp_all
      have hmem : i ∈ Finset.univ.filter (fun i => x i = true ∧ y i = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hboth.1, hboth.2⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty i hmem
    exact decide_eq_false (not_lt.mpr (hgood.2 (by
      rw [hjs]
      exact hq_sq.trans (Nat.le_mul_of_pos_left _ hpos))))

/-- **AGMS sanity-bound space lower bound for join-size estimation**
[AlonGibbonsMatiasSzegedy1999, Theorem 4.3]: any randomized one-pass streaming algorithm over tagged
equijoin streams `α ⊕ α` using at most `b` bits of memory on streams of length at most `M` that
distinguishes `joinSize = 0` from `joinSize ≥ B` (`1 ≤ B`, accepting `ans = 0` vs `ans > 0`, or
more generally separating `ans < T` on `joinSize = 0` from `T ≤ ans` on `joinSize ≥ B`) with error
at most `1 / 3` on streams of length at most `2 * M` satisfies
`min |α| (M / (Nat.sqrt (B - 1) + 1)) ≤ 80 * (b + 1)`. -/
theorem joinSize_sanity_space_lower_bound {σ α : Type*} [Fintype α] [DecidableEq α]
    {M B b : ℕ} {T : ℝ} (hB : 1 ≤ B) (μ : Randomized σ (α ⊕ α) ℝ)
    (hsolves : μ.Solves (1 / 3) (fun s ans =>
      (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) = 0 → ans < T) ∧
      (B ≤ joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) → T ≤ ans)) (2 * M))
    (hspace : μ.SpaceLE M b) :
    min (Fintype.card α) (M / (Nat.sqrt (B - 1) + 1)) ≤ 80 * (b + 1) := by
  set q : ℕ := Nat.sqrt (B - 1) + 1 with hq_def
  set r : ℕ := min (Fintype.card α) (M / q) with hr_def
  have hq_sq : B ≤ q ^ 2 := by
    have hlt := Nat.lt_succ_sqrt (B - 1)
    rw [hq_def, sq]
    have hle : B - 1 < (Nat.sqrt (B - 1) + 1) * (Nat.sqrt (B - 1) + 1) := hlt
    omega
  have hrq_le : r * q ≤ M :=
    (Nat.mul_le_mul_right q (Nat.min_le_right _ _)).trans (Nat.div_mul_le_self M q)
  let e : Fin r ↪ α :=
    (Fin.castLEEmb (Nat.min_le_left _ _)).trans (Fintype.equivFin α).symm.toEmbedding
  exact card_le_eighty_mul_of_disjointness_ecomplexity_le
    (disjointness_ecomplexity_le_of_joinSize_sanity hq_sq hrq_le e μ hsolves hspace)

/-- **AGMS multiplicative-approximation space lower bound for join-size estimation**
[AlonGibbonsMatiasSzegedy1999, Theorem 4.3]: any randomized one-pass streaming algorithm over
`α ⊕ α` that approximates `joinSize` within any finite multiplicative factor `C ≥ 1`
(`joinSize / C ≤ ans ≤ C * joinSize`) with error at most `1 / 3` on streams of length at most
`2 * |α|` and uses at most `b` bits of memory on streams of length at most `|α|` satisfies
`|α| ≤ 80 * (b + 1)`. -/
theorem joinSize_multiplicative_space_lower_bound {σ α : Type*} [Fintype α] [DecidableEq α]
    {b : ℕ} {C : ℝ} (hC : 1 ≤ C) (μ : Randomized σ (α ⊕ α) ℝ)
    (hsolves : μ.Solves (1 / 3) (fun s ans =>
      (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) : ℝ) / C ≤ ans ∧
      ans ≤ C * (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) : ℝ))
      (2 * Fintype.card α))
    (hspace : μ.SpaceLE (Fintype.card α) b) :
    Fintype.card α ≤ 80 * (b + 1) := by
  have hsan : μ.Solves (1 / 3) (fun s ans =>
      (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) = 0 → ans < 1 / (2 * C)) ∧
      (1 ≤ joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) →
        1 / (2 * C) ≤ ans)) (2 * Fintype.card α) := by
    intro s hs
    refine (Probability.PMF.toOuterMeasure_toReal_mono μ fun A hA => ?_).trans (hsolves s hs)
    intro ⟨hlo, hhi⟩
    apply hA
    refine ⟨fun hj0 => ?_, fun hj1 => ?_⟩
    · rw [hj0, Nat.cast_zero, mul_zero] at hhi
      have hpos : (0 : ℝ) < 1 / (2 * C) := by positivity
      linarith
    · have hj1R : (1 : ℝ) ≤ (joinSize (s.filterMap Sum.getLeft?)
          (s.filterMap Sum.getRight?) : ℝ) := by exact_mod_cast hj1
      have hhalf : 1 / (2 * C) ≤ 1 / C := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have hdiv : 1 / C ≤ (joinSize (s.filterMap Sum.getLeft?)
          (s.filterMap Sum.getRight?) : ℝ) / C :=
        div_le_div_of_nonneg_right hj1R (by positivity)
      linarith
  have h := joinSize_sanity_space_lower_bound (M := Fintype.card α) (B := 1)
    (T := 1 / (2 * C)) (by decide) μ hsan hspace
  have hmin : min (Fintype.card α) (Fintype.card α / (Nat.sqrt (1 - 1) + 1)) =
      Fintype.card α := by simp
  rwa [hmin] at h

open scoped Classical in
/-- Package a `b`-bit one-pass streaming algorithm `A` (on streams of length `≤ N`) with encodings
`encL`, `encR` and a Boolean post-processor `accept` into a `b`-bit one-way protocol. -/
private noncomputable def streamingToOneWay {σ α β : Type*} {N : ℕ} (b : ℕ)
    (encL encR : BitString N → List α) (accept : β → Bool) (A : Algorithm σ α β) :
    (BitString N → BitString b) × (BitString b → BitString N → Bool) :=
  if hA : A.SpaceLE N b then
    haveI : Nonempty σ := ⟨A.init⟩
    (fun u => Classical.choose hA (A.state (encL u)),
     fun m v => accept (A.output
       (A.stateFrom (Function.invFunOn (Classical.choose hA) (A.reachable N) m) (encR v))))
  else
    (fun _ _ => false, fun _ _ => false)

private theorem streamingToOneWay_run {σ α β : Type*} {N b : ℕ}
    (encL encR : BitString N → List α) (accept : β → Bool) {A : Algorithm σ α β}
    (hsp : A.SpaceLE N b) {u v : BitString N} (hlen : (encL u).length ≤ N) :
    (streamingToOneWay b encL encR accept A).2 ((streamingToOneWay b encL encR accept A).1 u) v =
      accept (A.run (encL u ++ encR v)) := by
  classical
  simp only [streamingToOneWay, dite_eq_left hsp]
  have : Nonempty σ := ⟨A.init⟩
  rw [(Classical.choose_spec hsp).leftInvOn_invFunOn (A.state_mem_reachable hlen),
    Algorithm.run, Algorithm.state_append]

private theorem freqMoment_two_graphStream_map {N M : ℕ} (e : Fin N × Bool ↪ Fin M)
    (u : BitString N) :
    freqMoment 2 ((graphStream u).map e) = N := by
  rw [freqMoment_map e.injective, freqMoment]
  have hT : (graphStream u).toFinset =
      (Finset.univ : Finset (Fin N)).image fun i => (i, u i) := by
    ext ⟨i, b⟩
    simp [mem_graphStream, eq_comm]
  have hinj : Function.Injective fun i : Fin N => (i, u i) :=
    fun _ _ h => (Prod.ext_iff.mp h).1
  have hterm (i : Fin N) : (graphStream u).count (i, u i) ^ 2 = 1 := by
    simp [count_graphStream]
  rw [hT, Finset.sum_image fun _ _ _ _ h => hinj h]
  simp [hterm]

private theorem joinSize_graphStream_map {N M : ℕ} (e : Fin N × Bool ↪ Fin M)
    (u v : BitString N) :
    joinSize ((graphStream u).map e) ((graphStream v).map e) = N - hammingDist u v := by
  have hsub : ((graphStream u).map e).toFinset ⊆
      (Finset.univ : Finset (Fin N × Bool)).image e := by
    intro a ha
    rw [List.mem_toFinset, List.mem_map] at ha
    rcases ha with ⟨p, _, rfl⟩
    exact Finset.mem_image_of_mem e (Finset.mem_univ p)
  rw [joinSize_eq_sum_of_subset hsub, Finset.sum_image fun _ _ _ _ h => e.injective h]
  have hterm (p : Fin N × Bool) :
      ((graphStream u).map e).count (e p) * ((graphStream v).map e).count (e p) =
        if u p.1 = p.2 ∧ v p.1 = p.2 then 1 else 0 := by
    rw [List.count_map_of_injective _ _ e.injective, List.count_map_of_injective _ _ e.injective,
      count_graphStream, count_graphStream]
    by_cases hu : u p.1 = p.2 <;> by_cases hv : v p.1 = p.2 <;> simp [hu, hv]
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  have hcoord (i : Fin N) :
      (∑ c : Bool, if u i = c ∧ v i = c then (1 : ℕ) else 0) = if u i = v i then 1 else 0 := by
    cases hu : u i <;> cases hv : v i <;> simp
  simp_rw [hcoord, Finset.sum_boole, Nat.cast_id]
  have hcard := card_filter_eq_add_hammingDist u v
  rw [Fintype.card_fin] at hcard
  omega

private theorem solvesOneWayGapHamming_of_joinSize_approx {σ : Type*} {M N b : ℕ} {ε : ℝ}
    (hNpos : 0 < N) (hMN : 2 * N ≤ M) (hN : 9 * ε ^ 2 * (N : ℝ) < 1)
    (μ : Randomized σ (Fin M ⊕ Fin M) ℝ)
    (hsolves : μ.Solves (1 / 3) (fun s ans =>
      |ans - (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) : ℝ)| ≤
        ε * Real.sqrt ((freqMoment 2 (s.filterMap Sum.getLeft?) : ℝ) *
          (freqMoment 2 (s.filterMap Sum.getRight?) : ℝ))) (2 * N))
    (hspace : μ.SpaceLE N b) :
    ∃ ν : PMF ((BitString N → BitString b) × (BitString b → BitString N → Bool)),
      SolvesOneWayGapHamming ν (Real.sqrt N) (1 / 3) := by
  classical
  let e : Fin N × Bool ↪ Fin M := pairBoolEmbedding hMN
  let encL : BitString N → List (Fin M ⊕ Fin M) :=
    fun u => (graphStream u).map fun p => Sum.inl (e p)
  let encR : BitString N → List (Fin M ⊕ Fin M) :=
    fun v => (graphStream v).map fun p => Sum.inr (e p)
  have hlenL (u : BitString N) : (encL u).length = N := by simp [encL, length_graphStream]
  have hL (u v : BitString N) :
      (encL u ++ encR v).filterMap Sum.getLeft? = (graphStream u).map e := by
    simp [encL, encR, List.filterMap_append, List.filterMap_map, Function.comp_def]
  have hR (u v : BitString N) :
      (encL u ++ encR v).filterMap Sum.getRight? = (graphStream v).map e := by
    simp [encL, encR, List.filterMap_append, List.filterMap_map, Function.comp_def]
  let accept : ℝ → Bool := fun ans => decide ((N : ℝ) / 2 ≤ ans)
  let toOneWay := streamingToOneWay (σ := σ) b encL encR accept
  have hεN_lt : ε * (N : ℝ) < Real.sqrt N := by
    have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    have hsq : (ε * (N : ℝ)) ^ 2 < (Real.sqrt N) ^ 2 := by
      rw [Real.sq_sqrt hNR.le, mul_pow]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg N) hsq
  have hprob_le (u v : BitString N) (target : Bool)
      (htarget : ∀ ans : ℝ, |ans - ((N : ℝ) - (hammingDist u v : ℝ))| ≤ ε * (N : ℝ) →
        accept ans = target) :
      ((μ.map toOneWay).toOuterMeasure {p | p.2 (p.1 u) v ≠ target}).toReal ≤ 1 / 3 := by
    refine le_trans ?_ (hsolves (encL u ++ encR v) (by
      simp [encL, encR, length_graphStream, two_mul]))
    rw [PMF.toOuterMeasure_map_apply, Randomized.errorProb]
    refine ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top μ _) ?_
    simp only [PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun A => ?_
    by_cases hA : A ∈ μ.support
    · unfold Set.indicator
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        have hd_le : hammingDist u v ≤ N := by
          simpa [Fintype.card_fin] using hammingDist_le_card_fintype (x := u) (y := v)
        have hgood := by simpa only [Set.mem_ofPred_eq, not_not] using h2
        rw [hL u v, hR u v, joinSize_graphStream_map, freqMoment_two_graphStream_map,
          freqMoment_two_graphStream_map, Nat.cast_sub hd_le,
          Real.sqrt_mul_self (Nat.cast_nonneg N)] at hgood
        exact h1 ((streamingToOneWay_run encL encR accept (hspace A hA) (hlenL u).le).trans
          (htarget _ hgood))
      · exact zero_le
      · exact le_rfl
    · simp only [Set.indicator, (μ.apply_eq_zero_iff A).mpr hA, ite_self, le_rfl]
  refine ⟨μ.map toOneWay, fun u v hle => hprob_le u v true fun ans hans => ?_,
    fun u v hge => hprob_le u v false fun ans hans => ?_⟩
  · have h := (abs_le.mp hans).1
    simp only [accept, decide_eq_true_eq]
    linarith
  · have h := (abs_le.mp hans).2
    simp only [accept, decide_eq_false_iff_not, not_le]
    linarith

/-- **AGMS precision lower bound for join-size estimation**
[AlonGibbonsMatiasSzegedy1999, Section 4] [Woodruff2004] [JayramKumarSivakumar2008, Theorem 1]:
any randomized one-pass streaming algorithm over `Fin M ⊕ Fin M` that estimates `joinSize` within
additive error `ε * √(F₂(L) * F₂(R))` (matching `Cslib.Streaming.solves_joinSketchRandom`) with
error at most `1 / 3` on streams of length at most `2 * N` (`2 * N ≤ M`, `9 * ε ^ 2 * N < 1`) and
uses at most `b` bits of memory on streams of length at most `N` satisfies
`N ≤ 7056 * b + 21312`. See `joinSize_inv_sq_space_lower_bound` for the general finite-key
`1 / (10 * ε ^ 2) ≤ 7056 * b + 21313` corollary whenever `0 < ε` and `1 / (5 * ε ^ 2) ≤ |α|`
(matching the `O(ε⁻²)` tug-of-war join sketch of
`CslibFrontier.Computability.Streaming.JoinSize`). -/
theorem joinSize_approx_space_lower_bound {σ : Type*} {M N b : ℕ} {ε : ℝ}
    (hMN : 2 * N ≤ M) (hN : 9 * ε ^ 2 * (N : ℝ) < 1)
    (μ : Randomized σ (Fin M ⊕ Fin M) ℝ)
    (hsolves : μ.Solves (1 / 3) (fun s ans =>
      |ans - (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) : ℝ)| ≤
        ε * Real.sqrt ((freqMoment 2 (s.filterMap Sum.getLeft?) : ℝ) *
          (freqMoment 2 (s.filterMap Sum.getRight?) : ℝ))) (2 * N))
    (hspace : μ.SpaceLE N b) :
    N ≤ 7056 * b + 21312 := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · exact Nat.zero_le _
  obtain ⟨ν, hν⟩ := solvesOneWayGapHamming_of_joinSize_approx hNpos hMN hN μ hsolves hspace
  exact oneWay_gapHamming_lower_bound_one_third ν hν

private theorem joinSize_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (u v : List α) :
    joinSize (u.map f) (v.map f) = joinSize u v := by
  have hT : (u.map f).toFinset = u.toFinset.image f := Finset.ext fun _ => by simp
  rw [joinSize, hT, Finset.sum_image fun _ _ _ _ h => hf h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [List.count_map_of_injective _ _ hf, List.count_map_of_injective _ _ hf]

/-- **Precision `Ω(ε⁻²)` space lower bound for join-size estimation**
[AlonGibbonsMatiasSzegedy1999, Section 4] [Woodruff2004] [JayramKumarSivakumar2008, Theorem 1]:
over any finite key type `α` with `1 / (5 * ε ^ 2) ≤ |α|` (`0 < ε`), any one-pass randomized
streaming algorithm over `α ⊕ α` that estimates `joinSize` within additive error
`ε * √(F₂(L) * F₂(R))` (matching `Cslib.Streaming.solves_joinSketchRandom`) with error at most
`1 / 3` on streams of length at most `|α|` and uses at most `b` bits of memory on streams of length
at most `|α| / 2` satisfies `1 / (10 * ε ^ 2) ≤ 7056 * b + 21313`. -/
theorem joinSize_inv_sq_space_lower_bound {σ α : Type*} [Fintype α] [DecidableEq α]
    {b : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hα : 1 / (5 * ε ^ 2) ≤ (Fintype.card α : ℝ))
    (μ : Randomized σ (α ⊕ α) ℝ)
    (hsolves : μ.Solves (1 / 3) (fun s ans =>
      |ans - (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) : ℝ)| ≤
        ε * Real.sqrt ((freqMoment 2 (s.filterMap Sum.getLeft?) : ℝ) *
          (freqMoment 2 (s.filterMap Sum.getRight?) : ℝ)))
      (Fintype.card α))
    (hspace : μ.SpaceLE (Fintype.card α / 2) b) :
    1 / (10 * ε ^ 2) ≤ 7056 * (b : ℝ) + 21313 := by
  classical
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  let eSum : Fin (Fintype.card α) ⊕ Fin (Fintype.card α) → α ⊕ α := Sum.map e e
  have hL (s : List (Fin (Fintype.card α) ⊕ Fin (Fintype.card α))) :
      (s.map eSum).filterMap Sum.getLeft? = (s.filterMap Sum.getLeft?).map e := by
    induction s with
    | nil => rfl
    | cons x xs ih => rcases x with a | a <;> [exact congrArg (e a :: ·) ih; exact ih]
  have hR (s : List (Fin (Fintype.card α) ⊕ Fin (Fintype.card α))) :
      (s.map eSum).filterMap Sum.getRight? = (s.filterMap Sum.getRight?).map e := by
    induction s with
    | nil => rfl
    | cons x xs ih => rcases x with a | a <;> [exact ih; exact congrArg (e a :: ·) ih]
  let μ' : Randomized σ (Fin (Fintype.card α) ⊕ Fin (Fintype.card α)) ℝ :=
    μ.map fun A => A.reduce [] eSum id
  have hμ' : μ'.Solves (1 / 3) (fun s ans =>
      |ans - (joinSize (s.filterMap Sum.getLeft?) (s.filterMap Sum.getRight?) : ℝ)| ≤
        ε * Real.sqrt ((freqMoment 2 (s.filterMap Sum.getLeft?) : ℝ) *
          (freqMoment 2 (s.filterMap Sum.getRight?) : ℝ)))
      (Fintype.card α) := by
    intro s hs
    have hmap := Randomized.errorProb_map_reduce_le μ [] eSum id s
      (R := fun t ans =>
        |ans - (joinSize (t.filterMap Sum.getLeft?) (t.filterMap Sum.getRight?) : ℝ)| ≤
          ε * Real.sqrt ((freqMoment 2 (t.filterMap Sum.getLeft?) : ℝ) *
            (freqMoment 2 (t.filterMap Sum.getRight?) : ℝ)))
      (R' := fun t ans =>
        |ans - (joinSize (t.filterMap Sum.getLeft?) (t.filterMap Sum.getRight?) : ℝ)| ≤
          ε * Real.sqrt ((freqMoment 2 (t.filterMap Sum.getLeft?) : ℝ) *
            (freqMoment 2 (t.filterMap Sum.getRight?) : ℝ)))
      (fun ans ht => by
        simpa only [List.nil_append, id, hL s, hR s, joinSize_map e.injective,
          freqMoment_map e.injective] using ht)
    exact hmap.trans (hsolves (s.map eSum) (by simpa [List.length_map] using hs))
  have hspace' : μ'.SpaceLE (Fintype.card α / 2) b :=
    Randomized.SpaceLE.map_reduce [] (by simpa only [List.length_nil, Nat.zero_add] using hspace)
      eSum id
  have h := inv_sq_le_of_floor_bound hε0 hα fun N h2NM hNε =>
    joinSize_approx_space_lower_bound h2NM hNε μ'
      (hμ'.mono le_rfl h2NM) (hspace'.mono (by omega))
  cast_linarith [h]

/-! ### Section 2: Yao / information-theoretic `Ω(k log (n / k))` heavy-hitter lower bounds -/

/-- Yao averaging over a finite set `P`: if every `x ∈ P` fails `good A x` with probability at most
`1 / 3` under `μ`, then some `A ∈ μ.support` satisfies `good A x` on at least `(2 / 3) * |P|`
elements of `P`. -/
private theorem exists_alg_good_card_ge {α β : Type*}
    (μ : PMF α) (P : Finset β) (good : α → β → Prop) [∀ a b, Decidable (good a b)]
    (herr : ∀ x ∈ P, (μ.toOuterMeasure {a | ¬ good a x}).toReal ≤ 1 / 3) :
    ∃ a ∈ μ.support, (2 / 3 : ℝ) * (P.card : ℝ) ≤ ((P.filter fun x => good a x).card : ℝ) := by
  have hbad_sum : ∑ x ∈ P, (μ.toOuterMeasure {a | ¬ good a x}).toReal ≤
      (1 / 3 : ℝ) * (P.card : ℝ) := by
    calc ∑ x ∈ P, (μ.toOuterMeasure {a | ¬ good a x}).toReal
        ≤ ∑ _x ∈ P, (1 / 3 : ℝ) := Finset.sum_le_sum herr
      _ = (1 / 3 : ℝ) * (P.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsum_seed : Summable fun a => (μ a).toReal := Probability.PMF.summable_toReal μ
  have htsum_one : ∑' a, (μ a).toReal = 1 := Probability.PMF.tsum_toReal μ
  have hmeas_eq (x : β) :
      (μ.toOuterMeasure {a | ¬ good a x}).toReal =
        ∑' a, (μ a).toReal * (if ¬ good a x then (1 : ℝ) else 0) := by
    rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq fun a => by
      by_cases h : ¬ good a x <;> simp [Set.indicator, h, PMF.apply_ne_top]]
    exact tsum_congr fun a => by by_cases h : ¬ good a x <;> simp [Set.indicator, h]
  have hsum_ind (x : β) :
      Summable fun a => (μ a).toReal * (if ¬ good a x then (1 : ℝ) else 0) :=
    hsum_seed.of_nonneg_of_le
      (fun a => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
      (fun a => mul_le_of_le_one_right ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
  have hswap : ∑' a, (μ a).toReal * ((P.filter fun x => ¬ good a x).card : ℝ) ≤
      (1 / 3 : ℝ) * (P.card : ℝ) := by
    have heq : (∑' a, (μ a).toReal * ((P.filter fun x => ¬ good a x).card : ℝ)) =
        ∑ x ∈ P, (μ.toOuterMeasure {a | ¬ good a x}).toReal := by
      simp_rw [hmeas_eq]
      rw [← Summable.tsum_finsetSum fun x _ => hsum_ind x]
      refine tsum_congr fun a => ?_
      rw [← Finset.mul_sum, Finset.card_filter, Nat.cast_sum]
      congr 1
      exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    exact heq.le.trans hbad_sum
  by_contra hno
  push Not at hno
  have hbad_gt (a : α) (ha : a ∈ μ.support) :
      (1 / 3 : ℝ) * (P.card : ℝ) < ((P.filter fun x => ¬ good a x).card : ℝ) := by
    cast_linarith [hno a ha, Finset.card_filter_add_card_filter_not (s := P) (fun x => good a x)]
  have hgt : ∀ a, (μ a).toReal * ((1 / 3 : ℝ) * (P.card : ℝ)) ≤
      (μ a).toReal * ((P.filter fun x => ¬ good a x).card : ℝ) := fun a => by
    by_cases ha : a ∈ μ.support
    · exact mul_le_mul_of_nonneg_left (hbad_gt a ha).le ENNReal.toReal_nonneg
    · rw [(μ.apply_eq_zero_iff a).mpr ha, ENNReal.toReal_zero, zero_mul, zero_mul]
  obtain ⟨a₀, ha₀⟩ := μ.support_nonempty
  have hstrict : (μ a₀).toReal * ((1 / 3 : ℝ) * (P.card : ℝ)) <
      (μ a₀).toReal * ((P.filter fun x => ¬ good a₀ x).card : ℝ) :=
    mul_lt_mul_of_pos_left (hbad_gt a₀ ha₀)
      (ENNReal.toReal_pos ((μ.mem_support_iff a₀).mp ha₀) (PMF.apply_ne_top μ a₀))
  have hsum_bad : Summable fun a => (μ a).toReal * ((P.filter fun x => ¬ good a x).card : ℝ) :=
    (hsum_seed.mul_right (P.card : ℝ)).of_nonneg_of_le
      (fun a => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
      (fun a => mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Finset.card_filter_le _ _)) ENNReal.toReal_nonneg)
  have hlt_tsum := Summable.tsum_lt_tsum hgt hstrict (hsum_seed.mul_right _) hsum_bad
  rw [tsum_mul_right, htsum_one, one_mul] at hlt_tsum
  linarith

/-- A deterministic `b`-bit algorithm recovering `k`-element subsets inside candidate sets of size
at most `2 * k` can succeed on at most `2 ^ b * 2 ^ (2 * k)` subsets of `Fin n`. -/
private theorem card_good_heavyHitters_le {σ : Type*} {n k b : ℕ}
    (A : Algorithm σ (Fin n) (Finset (Fin n))) (hsp : A.SpaceLE k b) :
    let P := Finset.powersetCard k (Finset.univ : Finset (Fin n))
    (P.filter fun S => (A.run S.toList).card ≤ 2 * k ∧ S ⊆ A.run S.toList).card ≤
      2 ^ b * 2 ^ (2 * k) := by
  classical
  intro P
  obtain ⟨enc, henc⟩ := hsp
  set G := P.filter fun S => (A.run S.toList).card ≤ 2 * k ∧ S ⊆ A.run S.toList
  have hfiber_le (msg : BitString b) :
      (G.filter fun S => enc (A.state S.toList) = msg).card ≤ 2 ^ (2 * k) := by
    by_cases hne : (G.filter fun S => enc (A.state S.toList) = msg).Nonempty
    · obtain ⟨S₀, hS₀⟩ := hne
      have hS₀_mem := Finset.mem_filter.mp hS₀
      have hS₀_good := (Finset.mem_filter.mp hS₀_mem.1).2
      have hsub : (G.filter fun S => enc (A.state S.toList) = msg) ⊆
          (A.run S₀.toList).powerset := by
        intro S hS
        have hSm := Finset.mem_filter.mp hS
        have hreachS : A.state S.toList ∈ A.reachable k :=
          A.state_mem_reachable (by
            rw [Finset.length_toList,
              (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSm.1).1).2])
        have hreachS₀ : A.state S₀.toList ∈ A.reachable k :=
          A.state_mem_reachable (by
            rw [Finset.length_toList,
              (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₀_mem.1).1).2])
        have hrun_eq : A.run S.toList = A.run S₀.toList :=
          congrArg A.output (henc hreachS hreachS₀ (hSm.2.trans hS₀_mem.2.symm))
        rw [Finset.mem_powerset, ← hrun_eq]
        exact (Finset.mem_filter.mp hSm.1).2.2
      calc (G.filter fun S => enc (A.state S.toList) = msg).card
          ≤ (A.run S₀.toList).powerset.card := Finset.card_le_card hsub
        _ = 2 ^ (A.run S₀.toList).card := Finset.card_powerset _
        _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) hS₀_good.1
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have hpart := (Finset.sum_card_fiberwise_eq_card_filter G (Finset.univ : Finset (BitString b))
    fun S => enc (A.state S.toList)).symm
  have hfilt : G.filter (fun S => enc (A.state S.toList) ∈ (Finset.univ : Finset (BitString b))) =
      G := by simp
  rw [hfilt] at hpart
  calc G.card = ∑ msg : BitString b, (G.filter fun S => enc (A.state S.toList) = msg).card := hpart
    _ ≤ ∑ _msg : BitString b, 2 ^ (2 * k) := Finset.sum_le_sum fun msg _ => hfiber_le msg
    _ = 2 ^ b * 2 ^ (2 * k) := by simp [Fintype.card_bool, Fintype.card_fin]

private theorem log_lower_bound_of_choose_le {n k b : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hle : (2 / 3 : ℝ) * (n.choose k : ℝ) ≤ ((2 ^ b * 2 ^ (2 * k) : ℕ) : ℝ)) :
    (k : ℝ) * Real.logb 2 ((n : ℝ) / (4 * (k : ℝ))) - 1 ≤ (b : ℝ) := by
  have hchoose_lb : ((n : ℝ) / (k : ℝ)) ^ k ≤ (n.choose k : ℝ) := Cslib.div_pow_le_choose hkn
  have hpow : ((2 ^ b * 2 ^ (2 * k) : ℕ) : ℝ) = (2 : ℝ) ^ b * (4 : ℝ) ^ k := by
    push_cast
    rw [pow_mul]
    norm_num
  have hcomb : (1 / 2 : ℝ) * ((n : ℝ) / (4 * (k : ℝ))) ^ k ≤ (2 : ℝ) ^ b := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have h4k_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
    have hrew : ((n : ℝ) / (4 * (k : ℝ))) ^ k * (4 : ℝ) ^ k = ((n : ℝ) / (k : ℝ)) ^ k := by
      rw [← mul_pow]
      congr 1
      field_simp
    have h1 : (2 / 3 : ℝ) * ((n : ℝ) / (k : ℝ)) ^ k ≤ (2 : ℝ) ^ b * (4 : ℝ) ^ k := by
      nlinarith [hchoose_lb, hle, hpow]
    have h2 : (1 / 2 : ℝ) * ((n : ℝ) / (4 * (k : ℝ))) ^ k * (4 : ℝ) ^ k ≤
        (2 : ℝ) ^ b * (4 : ℝ) ^ k := by
      have hnn : 0 ≤ ((n : ℝ) / (k : ℝ)) ^ k := by positivity
      nlinarith [hrew]
    exact le_of_mul_le_mul_right h2 h4k_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) hkn)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hcomb
  rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one one_lt_two, mul_one, one_div, Real.logb_inv,
    Real.logb_self_eq_one one_lt_two] at hlog
  linarith

/-- **Randomized `Ω(k log (n / k))` space lower bound for heavy hitters** (Yao /
information-theoretic counting bound, matching the deterministic upper bound of [MisraGries1982] in
`CslibFrontier.Computability.Streaming.MisraGries`): any randomized public-coin streaming algorithm
over `Fin n` (`1 ≤ k`, `1 ≤ n`) using at most `b` bits of memory on streams of length at most `k`
that outputs a candidate set `T` of size at most `2 * k` containing every `(1 / (2 * k))`-heavy
hitter (`s.length < 2 * k * s.count a → a ∈ T`) with error at most `1 / 3` satisfies
`k * log₂ (n / (4 * k)) - 1 ≤ b`. -/
theorem heavyHitters_randomized_space_lower_bound {σ : Type*} {n k b : ℕ}
    (hk1 : 1 ≤ k) (hn1 : 1 ≤ n)
    (μ : Randomized σ (Fin n) (Finset (Fin n)))
    (hsolves : μ.Solves (1 / 3) (fun s T =>
      T.card ≤ 2 * k ∧ ∀ a : Fin n, s.length < 2 * k * s.count a → a ∈ T) k)
    (hspace : μ.SpaceLE k b) :
    (k : ℝ) * Real.logb 2 ((n : ℝ) / (4 * (k : ℝ))) - 1 ≤ (b : ℝ) := by
  classical
  by_cases hkn : k ≤ n
  · set P : Finset (Finset (Fin n)) := Finset.powersetCard k (Finset.univ : Finset (Fin n))
    have hP_card : P.card = n.choose k := by
      simp [P, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    let good (A : Algorithm σ (Fin n) (Finset (Fin n))) (S : Finset (Fin n)) : Prop :=
      (A.run S.toList).card ≤ 2 * k ∧ S ⊆ A.run S.toList
    have herr : ∀ S ∈ P, (μ.toOuterMeasure {A | ¬ good A S}).toReal ≤ 1 / 3 := fun S hS => by
      have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      have hlen : S.toList.length ≤ k := by rw [Finset.length_toList, hScard]
      refine (Probability.PMF.toOuterMeasure_toReal_mono μ fun A hA => ?_).trans
        (hsolves S.toList hlen)
      intro hspec
      apply hA
      refine ⟨hspec.1, fun a ha => hspec.2 a ?_⟩
      have hmem : a ∈ S.toList := Finset.mem_toList.mpr ha
      rw [Finset.length_toList, hScard, List.Nodup.count (Finset.nodup_toList S)]
      simp only [hmem, ↓reduceIte, mul_one]
      omega
    obtain ⟨A, hA_supp, hA_good⟩ := exists_alg_good_card_ge μ P good herr
    have hG_le : ((P.filter fun S => good A S).card : ℝ) ≤ ((2 ^ b * 2 ^ (2 * k) : ℕ) : ℝ) := by
      exact_mod_cast card_good_heavyHitters_le A (hspace A hA_supp)
    rw [hP_card] at hA_good
    exact log_lower_bound_of_choose_le hk1 hkn (hA_good.trans hG_le)
  · have hdiv_le : (n : ℝ) / (4 * (k : ℝ)) ≤ 1 := by
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      rw [div_le_one (by positivity)]
      cast_linarith [Nat.lt_of_not_le hkn]
    have hlog_le : Real.logb 2 ((n : ℝ) / (4 * (k : ℝ))) ≤ 0 :=
      Real.logb_nonpos one_lt_two (by positivity) hdiv_le
    have hmul_le : (k : ℝ) * Real.logb 2 ((n : ℝ) / (4 * (k : ℝ))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hlog_le
    have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    linarith

/-- **Randomized `Ω(k log (n / k))` space lower bound for additive point-query frequency
estimation** (Yao / information-theoretic counting bound, matching the deterministic upper bound of
[MisraGries1982] via `Cslib.Streaming.MisraGries.count_sub_div_le_run` at `2 * k` counters): any
randomized public-coin streaming algorithm over `Fin n` (`1 ≤ k`, `1 ≤ n`) with memory at most `b`
bits on streams of length at most `k` that estimates every frequency within additive error
`≤ s.length / (2 * k + 1)` with error at most `1 / 3` satisfies `k * log₂ (n / (4 * k)) - 1 ≤ b`. -/
theorem heavyHitters_pointQuery_randomized_space_lower_bound {σ : Type*} {n k b : ℕ}
    (hk1 : 1 ≤ k) (hn1 : 1 ≤ n)
    (μ : Randomized σ (Fin n) (Fin n → ℝ))
    (hsolves : μ.Solves (1 / 3) (fun s est =>
      ∀ a : Fin n, |est a - (s.count a : ℝ)| ≤ (s.length : ℝ) / (2 * (k : ℝ) + 1)) k)
    (hspace : μ.SpaceLE k b) :
    (k : ℝ) * Real.logb 2 ((n : ℝ) / (4 * (k : ℝ))) - 1 ≤ (b : ℝ) := by
  classical
  let post : (Fin n → ℝ) → Finset (Fin n) :=
    fun est => Finset.univ.filter fun a => (1 / 2 : ℝ) ≤ est a
  let μ' : Randomized σ (Fin n) (Finset (Fin n)) := μ.map fun A => A.reduce [] id post
  have hsp : μ'.SpaceLE k b :=
    Randomized.SpaceLE.map_reduce [] (by simpa using hspace) id post
  have hsol : μ'.Solves (1 / 3) (fun s T =>
      T.card ≤ 2 * k ∧ ∀ a : Fin n, s.length < 2 * k * s.count a → a ∈ T) k := by
    intro s hs
    have hhalf : (s.length : ℝ) / (2 * (k : ℝ) + 1) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 1)]
      cast_linarith [hs]
    refine (Randomized.errorProb_map_reduce_le μ [] id post s fun est hest => ?_).trans
      (by simpa using hsolves s hs)
    simp only [List.nil_append, List.map_id] at hest
    refine ⟨?_, ?_⟩
    · have hsub : post est ⊆ s.toFinset := by
        intro a ha
        have hge : (1 / 2 : ℝ) ≤ est a := (Finset.mem_filter.mp ha).2
        rw [List.mem_toFinset]
        by_contra hnot
        have hc0 : s.count a = 0 := List.count_eq_zero.mpr hnot
        have hle := hest a
        rw [hc0, Nat.cast_zero, sub_zero] at hle
        linarith [(abs_le.mp hle).2]
      calc (post est).card
          ≤ s.toFinset.card := Finset.card_le_card hsub
        _ ≤ s.length := List.toFinset_card_le s
        _ ≤ k := hs
        _ ≤ 2 * k := by omega
    · intro a ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩
      have hc1 : 1 ≤ s.count a := by
        by_contra h0
        push Not at h0
        have : s.count a = 0 := by omega
        rw [this, mul_zero] at ha
        omega
      cast_linarith [hc1, (abs_le.mp (hest a)).1]
  exact heavyHitters_randomized_space_lower_bound hk1 hn1 μ' hsol hsp

/-! ### Section 3: Seed-charged `Ω(log n)` lower bound for approximate `F₀` and `F_k` (`k ≠ 1`) -/

/-- If two events each have probability at most `1 / 3` under `μ`, some point of `μ.support` avoids
both events. -/
private theorem exists_mem_support_not_mem_two {α : Type*} (μ : PMF α) {E₁ E₂ : Set α}
    (hE₁ : (μ.toOuterMeasure E₁).toReal ≤ 1 / 3) (hE₂ : (μ.toOuterMeasure E₂).toReal ≤ 1 / 3) :
    ∃ a ∈ μ.support, a ∉ E₁ ∧ a ∉ E₂ := by
  have hunion : (μ.toOuterMeasure (E₁ ∪ E₂)).toReal < 1 := by
    have hle := Probability.PMF.toOuterMeasure_toReal_le_add μ
      (E := E₁ ∪ E₂) (s := E₁) (t := E₂) fun _ h => h
    linarith
  by_contra hnone
  push Not at hnone
  have hsub : μ.support ⊆ E₁ ∪ E₂ := fun a ha => by
    by_cases h1 : a ∈ E₁
    · exact Or.inl h1
    · exact Or.inr (hnone a ha h1)
  have h1 : μ.toOuterMeasure (E₁ ∪ E₂) = 1 :=
    (PMF.toOuterMeasure_apply_eq_one_iff μ (E₁ ∪ E₂)).mpr hsub
  rw [h1, ENNReal.toReal_one] at hunion
  exact lt_irrefl 1 hunion

/-- No single real value `ans` can simultaneously `(1 ± η)`-approximate `F_k(graphStream x ++
graphStream x)` and `F_k(graphStream y ++ graphStream x)` when `k ≠ 1`, `7 * η < 1`, `0 < L`, and
`L ≤ 2 * hammingDist y x`. -/
private theorem not_approx_both_graphStream_append {L k : ℕ} {η ans : ℝ}
    (hk : k ≠ 1) (hL_pos : 0 < L) (hη : 7 * η < 1) {x y : Fin L → Fin 16}
    (hd_ge : L ≤ 2 * hammingDist y x)
    (h1 : |ans - (freqMoment k (graphStream x ++ graphStream x) : ℝ)| ≤
      η * (freqMoment k (graphStream x ++ graphStream x) : ℝ))
    (h2 : |ans - (freqMoment k (graphStream y ++ graphStream x) : ℝ)| ≤
      η * (freqMoment k (graphStream y ++ graphStream x) : ℝ)) : False := by
  have hfm_xx : freqMoment k (graphStream x ++ graphStream x) = 2 ^ k * L := by
    simp [freqMoment_graphStream_append_eq]
  have hfm_yx := freqMoment_graphStream_append_eq k y x
  have hL_posR : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
  have hη0 : 0 ≤ η := by
    have hpos : (0 : ℝ) < (freqMoment k (graphStream x ++ graphStream x) : ℝ) := by
      rw [hfm_xx]
      positivity
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h1) hpos
  have hd_geR : (L : ℝ) ≤ 2 * (hammingDist y x : ℝ) := by exact_mod_cast hd_ge
  have hagree_add : #{i : Fin L | y i = x i} + hammingDist y x = L := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun i : Fin L => y i = x i)
    simpa [hammingDist, Fintype.card_fin] using h
  have hd_le : hammingDist y x ≤ L := by omega
  have hd_leR : (hammingDist y x : ℝ) ≤ (L : ℝ) := by exact_mod_cast hd_le
  have hagree_eq : #{i : Fin L | y i = x i} = L - hammingDist y x := by omega
  rw [abs_le] at h1 h2
  rcases k with _ | _ | k'
  · rw [hfm_xx, pow_zero, one_mul] at h1
    have hfyx : (freqMoment 0 (graphStream y ++ graphStream x) : ℝ) =
        (L : ℝ) + (hammingDist y x : ℝ) := by
      rw [hfm_yx, hagree_eq, pow_zero, one_mul]
      have : L - hammingDist y x + 2 * hammingDist y x = L + hammingDist y x := by omega
      rw [this]
      push_cast
      rfl
    rw [hfyx] at h2
    nlinarith
  · exact hk rfl
  · have hpow4 : (4 : ℝ) ≤ (2 : ℝ) ^ (k' + 2) := by
      have : (4 : ℕ) ≤ 2 ^ (k' + 2) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (k' + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    have hfyx : (freqMoment (k' + 2) (graphStream y ++ graphStream x) : ℝ) =
        (2 : ℝ) ^ (k' + 2) * ((L : ℝ) - (hammingDist y x : ℝ)) + 2 * (hammingDist y x : ℝ) := by
      rw [hfm_yx, hagree_eq]
      push_cast [Nat.cast_sub hd_le]
      ring
    rw [hfm_xx, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h1
    rw [hfyx] at h2
    set P : ℝ := (2 : ℝ) ^ (k' + 2)
    have hP_pos : 0 < P := by positivity
    have hstep : P * ((L : ℝ) - (hammingDist y x : ℝ)) + 2 * (hammingDist y x : ℝ) ≤
        (3 / 4 : ℝ) * (P * (L : ℝ)) := by
      have h1' : (P / 2) * ((L : ℝ) / 2) ≤ (P - 2) * (hammingDist y x : ℝ) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
      linarith
    have hcmp : (1 - η) * (P * (L : ℝ)) ≤ (1 + η) * ((3 / 4 : ℝ) * (P * (L : ℝ))) := by
      have hmul := mul_le_mul_of_nonneg_left hstep (by linarith : 0 ≤ 1 + η)
      linarith
    have hPL_pos : 0 < P * (L : ℝ) := mul_pos hP_pos hL_posR
    nlinarith

private theorem log_le_add_of_le_mul_two_pow {L b s : ℕ} (hL_pos : 0 < L) (hL_le : L ≤ b * 2 ^ s) :
    Real.logb 2 (L : ℝ) ≤ (b : ℝ) + (s : ℝ) := by
  have hb_pos : 0 < b := by
    by_contra hb0
    have : b = 0 := by omega
    rw [this, zero_mul] at hL_le
    omega
  have hb_rpos : (0 : ℝ) < b := Nat.cast_pos.mpr hb_pos
  have hL_leR : (L : ℝ) ≤ (b : ℝ) * (2 : ℝ) ^ s := by exact_mod_cast hL_le
  have hlog_b : Real.logb 2 (b : ℝ) ≤ (b : ℝ) := by
    have hlt : (b : ℝ) ≤ (2 : ℝ) ^ b := by exact_mod_cast Nat.lt_two_pow_self.le
    have h := Real.logb_le_logb_of_le one_lt_two hb_rpos hlt
    rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h
  have hlog := Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr hL_pos) hL_leR
  rw [Real.logb_mul hb_rpos.ne' (by positivity), Real.logb_pow,
    Real.logb_self_eq_one one_lt_two, mul_one] at hlog
  linarith

/-- **Seed-charged `Ω(log n)` space lower bound for approximate `F_k` (`k ≠ 1`, including `F₀`)**
(adapting the code construction of [AlonMatiasSzegedy1999, Proposition 3.7] to the seed-charged
`|S| ≤ 2 ^ s` public-coin `Cslib.Streaming.Randomized` model, complementing the private-coin
`Ω(log n)` barrier in [Woodruff2004]): any randomized streaming algorithm `μ` over `Fin n` using
at most `b` working-memory bits on streams of length at most `n / 16` and supported on at most
`2 ^ s` deterministic algorithms (`s` random seed bits) that `(1 ± η)`-approximates `F_k`
(`k ≠ 1`, `7 * η < 1`) with error at most `1 / 3` on streams of length at most `2 * (n / 16)`
satisfies `log₂ (n / 16) ≤ b + s`. -/
theorem freqMoment_seedCharged_log_lower_bound {σ : Type*} {n k b s : ℕ} {η : ℝ}
    (hk : k ≠ 1) (hn : 16 ≤ n) (hη : 7 * η < 1)
    (μ : Randomized σ (Fin n) ℝ)
    (hsolves : μ.Solves (1 / 3) (fun st ans =>
      |ans - (freqMoment k st : ℝ)| ≤ η * (freqMoment k st : ℝ)) (2 * (n / 16)))
    (hspace : μ.SpaceLE (n / 16) b)
    (hseed : ∃ S : Finset (Algorithm σ (Fin n) ℝ), μ.support ⊆ (S : Set _) ∧ S.card ≤ 2 ^ s) :
    Real.logb 2 ((n / 16 : ℕ) : ℝ) ≤ (b : ℝ) + (s : ℝ) := by
  classical
  set L : ℕ := n / 16 with hL_def
  have hL_pos : 0 < L := by omega
  have h16L : 16 * L ≤ n := by omega
  obtain ⟨C, hC_card, hC_dist⟩ :=
    Cslib.Code.exists_two_pow_le_card_and_le_two_mul_hammingDist L
  let e : Fin L × Fin 16 ↪ Fin n :=
    (Fintype.equivFin (Fin L × Fin 16)).toEmbedding.trans
      (Fin.castLEEmb (by simpa [Fintype.card_prod, Fintype.card_fin, mul_comm] using h16L))
  let streamOf : (Fin L → Fin 16) → List (Fin n) := fun w => (graphStream w).map e
  have hlen (w : Fin L → Fin 16) : (streamOf w).length = L := by simp [streamOf, length_graphStream]
  have hfm (x y : Fin L → Fin 16) :
      freqMoment k (streamOf x ++ streamOf y) = freqMoment k (graphStream x ++ graphStream y) := by
    rw [← List.map_append]
    exact freqMoment_map e.injective k (graphStream x ++ graphStream y)
  obtain ⟨S, hS_sub, hS_card⟩ := hseed
  let encTuple (w : Fin L → Fin 16) : {A // A ∈ S} → BitString b := fun ⟨A, _⟩ =>
    if hA : A.SpaceLE L b then Classical.choose hA (A.state (streamOf w)) else fun _ => false
  have hinj : Set.InjOn encTuple (C : Set (Fin L → Fin 16)) := by
    intro x hx y hy hxy
    by_contra hne
    have hrun_eq : ∀ A ∈ μ.support,
        A.run (streamOf x ++ streamOf x) = A.run (streamOf y ++ streamOf x) := fun A hA => by
      have hsp : A.SpaceLE L b := hspace A hA
      have hmsg := congrFun hxy ⟨A, hS_sub hA⟩
      simp only [encTuple, dite_eq_left hsp] at hmsg
      have hstate_eq := (Classical.choose_spec hsp)
        (A.state_mem_reachable (hlen x).le) (A.state_mem_reachable (hlen y).le) hmsg
      simp only [Algorithm.run, Algorithm.state_append, hstate_eq]
    have hlen_app (w₁ w₂ : Fin L → Fin 16) : (streamOf w₁ ++ streamOf w₂).length ≤ 2 * L := by
      simp [hlen, two_mul]
    obtain ⟨A, hA_supp, hA1, hA2⟩ := exists_mem_support_not_mem_two μ
      (hsolves (streamOf x ++ streamOf x) (hlen_app x x))
      (hsolves (streamOf y ++ streamOf x) (hlen_app y x))
    have h1 : |A.run (streamOf x ++ streamOf x) -
        (freqMoment k (graphStream x ++ graphStream x) : ℝ)| ≤
        η * (freqMoment k (graphStream x ++ graphStream x) : ℝ) := by
      rw [← hfm x x]
      simpa using hA1
    have h2 : |A.run (streamOf x ++ streamOf x) -
        (freqMoment k (graphStream y ++ graphStream x) : ℝ)| ≤
        η * (freqMoment k (graphStream y ++ graphStream x) : ℝ) := by
      rw [hrun_eq A hA_supp, ← hfm y x]
      simpa using hA2
    exact not_approx_both_graphStream_append hk hL_pos hη
      (hammingDist_comm y x ▸ hC_dist x hx y hy hne) h1 h2
  have hcard_le : 2 ^ L ≤ 2 ^ (b * 2 ^ s) := by
    have hinj_card : C.card ≤ Fintype.card ({A // A ∈ S} → BitString b) :=
      Finset.card_le_card_of_injOn encTuple (fun _ _ => Finset.mem_univ _) hinj
    have hcod : Fintype.card ({A // A ∈ S} → BitString b) = 2 ^ (b * S.card) := by
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Fintype.card_coe, ← pow_mul]
    rw [hcod] at hinj_card
    exact (hC_card.trans hinj_card).trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left b hS_card))
  exact log_le_add_of_le_mul_two_pow hL_pos ((Nat.pow_le_pow_iff_right one_lt_two).mp hcard_le)

/-- **Seed-charged `Ω(log n)` space lower bound for distinct elements (`F₀`)** (adapting the code
construction of [AlonMatiasSzegedy1999, Proposition 3.7] to seed-charged public-coin
`Cslib.Streaming.Randomized`, complementing [Woodruff2004]): stated directly in terms of
`st.toFinset.card`, specializing `freqMoment_seedCharged_log_lower_bound` at `k = 0`. -/
theorem distinctElements_seedCharged_log_lower_bound {σ : Type*} {n b s : ℕ} {η : ℝ}
    (hn : 16 ≤ n) (hη : 7 * η < 1)
    (μ : Randomized σ (Fin n) ℝ)
    (hsolves : μ.Solves (1 / 3) (fun st ans =>
      |ans - (st.toFinset.card : ℝ)| ≤ η * (st.toFinset.card : ℝ)) (2 * (n / 16)))
    (hspace : μ.SpaceLE (n / 16) b)
    (hseed : ∃ S : Finset (Algorithm σ (Fin n) ℝ), μ.support ⊆ (S : Set _) ∧ S.card ≤ 2 ^ s) :
    Real.logb 2 ((n / 16 : ℕ) : ℝ) ≤ (b : ℝ) + (s : ℝ) :=
  freqMoment_seedCharged_log_lower_bound (k := 0) (by norm_num) hn hη μ
    (by simpa only [freqMoment_zero] using hsolves) hspace hseed

end Cslib.Streaming
