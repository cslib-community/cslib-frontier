/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ExactTriangle.Defs
public import CslibFrontier.Algorithms.ThreeSum.RealToInt.ConvToInt
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Real-to-Integer 3SUM Reduction and Real Exact Triangle Corollary

This module composes Sections 4 (`RealToConv.lean`) and 5 (`ConvToInt.lean`) of
[FischerPolakSchmidt2026] to establish the headline Real-to-Integer 3SUM reduction
(Theorem 1.1, p. 1) and the Real 3SUM → Real Exact Triangle reduction (Corollary 1.2, p. 2),
bridging directly to canonical `Cslib` / `CslibFrontier` predicates:

1. **Canonical 3SUM bridges:**
   * `hasDistinctThreeSum_iff_hasSolution_frankTardos` bridges
     `Cslib.Query.ThreeSum.HasDistinctThreeSum` to `Cslib.Algorithms.ThreeSum.HasSolution` via
     `frankTardos` (`FrankTardos.lean`).
   * `hasDistinctThreeSum_to_cases` decomposes canonical `Cslib.Query.ThreeSum.HasDistinctThreeSum`
     into degenerate zero/duplicate cases and distinct-value `HasFinsetThreeSum`.
   * `threeSetsToArray` and `hasThreeSetSolution_iff_hasSolution` reduce canonical three-set
     Integer 3SUM (`Cslib.Algorithms.ThreeSum.HasThreeSetSolution`) to canonical distinct-position
     Integer 3SUM (`Cslib.Algorithms.ThreeSum.HasSolution`) with size `#A + #B + #C` via modular
     tagging (`10 * a + 1`, `10 * b + 2`, `10 * c - 3`).
2. **End-to-End Real-to-Integer 3SUM Reduction ([FischerPolakSchmidt2026], Theorem 1.1, p. 1):**
   * `realToInt_3sum_exponent_transfer` composes `convToInt_exponent_transfer`
     (`2 - ε ↦ 2 - ε ^ 2 / (80 * D)`) with `realToConv_exponent_transfer`
     (`2 - ε' ↦ 2 - (ε') ^ 2 / 5000`) to yield the explicit quartic transfer
     `2 - ε ↦ 2 - ε ^ 4 / (32000000 * D ^ 2)` (`2 - Ω(ε ^ 4)`).
   * `listing_to_decision_via_hasSolution` instantiates `listing_to_decision_spec` directly from a
     canonical `Cslib.Algorithms.ThreeSum.HasSolution` oracle.
3. **Real Convolution 3SUM → Real Exact Triangle ([FischerPolakSchmidt2026], Corollary 1.2, p. 2;
   [VassilevskaWilliamsWilliams2013], Theorem 4.3):**
   * `HasRealZeroTriangle` and `hasZeroTriangle_iff_hasRealZeroTriangle` bridge real-valued
     tripartite zero-weight triangles to canonical `Cslib.Algorithms.ExactTriangle.HasZeroTriangle`.
   * `hasRealConvolution_iff_exists_hasRealZeroTriangle` and `hasRealConvolution_iff_sqrt` give
     the exact reduction from length-`N` `Cslib.Query.ThreeSum.HasRealConvolution` to
     `2 * (Nat.sqrt N + 1)` instances of `HasRealZeroTriangle` with `Nat.sqrt N + 1` vertices per
     part.
   * `realExactTriangle_to_conv_exponent` and `realExactTriangle_to_real3Sum_exponent_transfer`
     establish the `3 - ε ↦ 2 - ε / 2 ↦ 2 - ε ^ 2 / 20000` (`2 - Ω(ε ^ 2)`) exponent transfer.
     (Note: Corollary 1.2 in the arXiv:2610.10153 preprint prints `$O(n^{2-\epsilon})$` for Real
     Exact Triangle; on `n`-vertex graphs Exact Triangle is cubic, and the truly subcubic
     hypothesis `O(n ^ (3 - ε))` is what produces `O(N ^ (2 - ε / 2))` for length-`N` Real
     Convolution 3SUM and hence `O(N ^ (2 - Ω(ε ^ 2)))` for Real 3SUM via Theorem 4.1.)

No native Word-RAM or real-RAM machine step count is asserted here.

## Main definitions

* `Cslib.Algorithms.ThreeSum.RealToInt.threeSetsToArray`: modular-tagged packing of three integer
  sets into a single distinct-position Integer 3SUM array.
* `Cslib.Algorithms.ThreeSum.RealToInt.HasRealZeroTriangle`: tripartite real zero-weight triangle
  predicate.
* `Cslib.Algorithms.ThreeSum.RealToInt.realWeightAB`,
  `Cslib.Algorithms.ThreeSum.RealToInt.realWeightBC`,
  `Cslib.Algorithms.ThreeSum.RealToInt.realWeightAC`: tripartite real edge-weight matrices for the
  Real Convolution 3SUM → Real Exact Triangle reduction.

## Main results

* `Cslib.Algorithms.ThreeSum.RealToInt.hasDistinctThreeSum_to_cases`: decomposition of
  `HasDistinctThreeSum` into degenerate cases and `HasFinsetThreeSum`.
* `Cslib.Algorithms.ThreeSum.RealToInt.hasThreeSetSolution_iff_hasSolution`: exact equivalence
  between `HasThreeSetSolution` and `HasSolution (threeSetsToArray A B C)`.
* `Cslib.Algorithms.ThreeSum.RealToInt.listing_to_decision_via_hasSolution`: Lemma 5.2 listing
  driven directly by a canonical `HasSolution` decision oracle.
* `Cslib.Algorithms.ThreeSum.RealToInt.realToInt_3sum_exponent_transfer`: Theorem 1.1 explicit
  `2 - ε ↦ 2 - ε ^ 4 / (32000000 * D ^ 2)` exponent transfer.
* `Cslib.Algorithms.ThreeSum.RealToInt.hasZeroTriangle_iff_hasRealZeroTriangle`: exact bridge to
  `Cslib.Algorithms.ExactTriangle.HasZeroTriangle`.
* `Cslib.Algorithms.ThreeSum.RealToInt.hasRealConvolution_iff_exists_hasRealZeroTriangle`,
  `Cslib.Algorithms.ThreeSum.RealToInt.hasRealConvolution_iff_sqrt`: exact Real Convolution 3SUM →
  Real Exact Triangle reduction.
* `Cslib.Algorithms.ThreeSum.RealToInt.realExactTriangle_to_conv_exponent`,
  `Cslib.Algorithms.ThreeSum.RealToInt.realExactTriangle_to_real3Sum_exponent_transfer`:
  Corollary 1.2 explicit `3 - ε ↦ 2 - ε ^ 2 / 20000` exponent transfer.

## References

* [N. Fischer, A. Polak, and J. Schmidt, *3SUM Is Really Hard: A Real-to-Integer
  Reduction*][FischerPolakSchmidt2026], Theorem 1.1 (p. 1) & Corollary 1.2 (p. 2).
* [V. Vassilevska Williams and R. Williams, *Finding, minimizing, and counting weighted
  subgraphs*][VassilevskaWilliamsWilliams2013], Theorem 4.3.
-/

public section

namespace Cslib.Algorithms.ThreeSum.RealToInt

open Finset Cslib.Algorithms.ThreeSum Cslib.Algorithms.ExactTriangle Cslib.Query.ThreeSum

/-! ### Section 1: Canonical 3SUM Frontend & Backend Bridges -/

/-- Direct bridge from `Cslib.Query.ThreeSum.HasDistinctThreeSum` to canonical integer
`Cslib.Algorithms.ThreeSum.HasSolution` via `frankTardos` ([FischerPolakSchmidt2026],
§1.2, Idea 1, Eq. (1), p. 4). -/
theorem hasDistinctThreeSum_iff_hasSolution_frankTardos {n : ℕ} (α : Fin n → ℝ) :
    HasDistinctThreeSum α ↔ HasSolution (frankTardos α) :=
  distinctThreeSum_iff_hasSolution_frankTardos α

/-- Any canonical distinct-position Real 3SUM solution on `x : Fin n → ℝ` falls into one of three
cases: (1) three distinct zero entries, (2) a repeated entry `v` together with `-2 * v`, or
(3) three pairwise-distinct values summing to zero in `Finset.univ.image x` (in particular,
`HasFinsetThreeSum (Finset.univ.image x)`). -/
theorem hasDistinctThreeSum_to_cases {n : ℕ} (x : Fin n → ℝ) :
    HasDistinctThreeSum x ↔
      (∃ i j k : Fin n, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ x i = 0 ∧ x j = 0 ∧ x k = 0) ∨
      (∃ i j k : Fin n, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ x i = x j ∧ x k = -(2 * x i)) ∨
      (∃ a ∈ Finset.univ.image x, ∃ b ∈ Finset.univ.image x, ∃ c ∈ Finset.univ.image x,
        a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ a + b + c = 0) := by
  classical
  constructor
  · rintro ⟨i, j, k, hij, hjk, hik, hsum⟩
    by_cases h1 : x i = x j
    · exact Or.inr (Or.inl ⟨i, j, k, hij, hjk, hik, h1, by linarith⟩)
    · by_cases h2 : x j = x k
      · exact Or.inr (Or.inl ⟨j, k, i, hjk, hik.symm, hij.symm, h2, by linarith⟩)
      · by_cases h3 : x i = x k
        · exact Or.inr (Or.inl ⟨i, k, j, hik, hjk.symm, hij, h3, by linarith⟩)
        · exact Or.inr (Or.inr ⟨x i, mem_image_of_mem _ (mem_univ _),
            x j, mem_image_of_mem _ (mem_univ _), x k, mem_image_of_mem _ (mem_univ _),
            h1, h2, h3, hsum⟩)
  · rintro (⟨i, j, k, hij, hjk, hik, h0, h1, h2⟩ | ⟨i, j, k, hij, hjk, hik, h1, h2⟩ |
      ⟨a, ha, b, hb, c, hc, hab, hbc, hac, hsum⟩)
    · exact ⟨i, j, k, hij, hjk, hik, by linarith⟩
    · exact ⟨i, j, k, hij, hjk, hik, by linarith⟩
    · obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      obtain ⟨j, _, rfl⟩ := mem_image.mp hb
      obtain ⟨k, _, rfl⟩ := mem_image.mp hc
      exact ⟨i, j, k, fun h => hab (congrArg x h), fun h => hbc (congrArg x h),
        fun h => hac (congrArg x h), hsum⟩

/-- Pack three integer sets `A, B, C : Finset ℤ` into a single array of length `#A + #B + #C`
by modular tagging `a ↦ 10 * a + 1`, `b ↦ 10 * b + 2`, `c ↦ 10 * c - 3`. -/
@[expose] def threeSetsToArray (A B C : Finset ℤ) (idx : Fin (#A + #B + #C)) : ℤ :=
  let LA := A.sort (· ≤ ·)
  let LB := B.sort (· ≤ ·)
  let LC := C.sort (· ≤ ·)
  if h1 : idx.val < #A then
    10 * LA[idx.val]'(by rw [Finset.length_sort]; exact h1) + 1
  else if h2 : idx.val < #A + #B then
    10 * LB[idx.val - #A]'(by rw [Finset.length_sort]; omega) + 2
  else
    10 * LC[idx.val - (#A + #B)]'(by rw [Finset.length_sort]; omega) - 3

/-- Helper: every entry of `threeSetsToArray A B C` has residue `1`, `2`, or `7` modulo `10`,
identifying its originating set (`A`, `B`, or `C`). -/
private theorem threeSetsToArray_classify (A B C : Finset ℤ) (idx : Fin (#A + #B + #C)) :
    (idx.val < #A ∧ ∃ a ∈ A, threeSetsToArray A B C idx = 10 * a + 1) ∨
    (#A ≤ idx.val ∧ idx.val < #A + #B ∧ ∃ b ∈ B, threeSetsToArray A B C idx = 10 * b + 2) ∨
    (#A + #B ≤ idx.val ∧ ∃ c ∈ C, threeSetsToArray A B C idx = 10 * c - 3) := by
  unfold threeSetsToArray
  by_cases h1 : idx.val < #A
  · rw [dite_eq_left h1]
    exact Or.inl ⟨h1, _, (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _), rfl⟩
  · rw [dite_eq_right h1]
    by_cases h2 : idx.val < #A + #B
    · rw [dite_eq_left h2]
      exact Or.inr (Or.inl
        ⟨by omega, h2, _, (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _), rfl⟩)
    · rw [dite_eq_right h2]
      exact Or.inr (Or.inr ⟨by omega, _, (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _), rfl⟩)

/-- Exact equivalence between canonical three-set Integer 3SUM (`HasThreeSetSolution`) and canonical
distinct-position Integer 3SUM (`HasSolution`) on the modular-tagged array `threeSetsToArray`. -/
theorem hasThreeSetSolution_iff_hasSolution (A B C : Finset ℤ) :
    HasThreeSetSolution A B C ↔ HasSolution (threeSetsToArray A B C) := by
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, hsum⟩
    set LA := A.sort (· ≤ ·)
    set LB := B.sort (· ≤ ·)
    set LC := C.sort (· ≤ ·)
    have hia : LA.idxOf a < #A := by
      rw [← Finset.length_sort (s := A) (· ≤ ·)]
      exact List.idxOf_lt_length_iff.mpr ((Finset.mem_sort (· ≤ ·)).mpr ha)
    have hib : LB.idxOf b < #B := by
      rw [← Finset.length_sort (s := B) (· ≤ ·)]
      exact List.idxOf_lt_length_iff.mpr ((Finset.mem_sort (· ≤ ·)).mpr hb)
    have hic : LC.idxOf c < #C := by
      rw [← Finset.length_sort (s := C) (· ≤ ·)]
      exact List.idxOf_lt_length_iff.mpr ((Finset.mem_sort (· ≤ ·)).mpr hc)
    let i : Fin (#A + #B + #C) := ⟨LA.idxOf a, by omega⟩
    let j : Fin (#A + #B + #C) := ⟨#A + LB.idxOf b, by omega⟩
    let k : Fin (#A + #B + #C) := ⟨#A + #B + LC.idxOf c, by omega⟩
    have hij : i ≠ j := fun h => by
      have := congrArg Fin.val h
      dsimp [i, j] at this
      omega
    have hjk : j ≠ k := fun h => by
      have := congrArg Fin.val h
      dsimp [j, k] at this
      omega
    have hik : i ≠ k := fun h => by
      have := congrArg Fin.val h
      dsimp [i, k] at this
      omega
    refine ⟨i, j, k, hij, hjk, hik, ?_⟩
    have hi_eq : threeSetsToArray A B C i = 10 * a + 1 := by
      unfold threeSetsToArray
      dsimp only [i]
      rw [dite_eq_left hia]
      dsimp only [LA]
      rw [List.getElem_idxOf]
    have hj_eq : threeSetsToArray A B C j = 10 * b + 2 := by
      unfold threeSetsToArray
      dsimp only [j]
      rw [dite_eq_right (by omega : ¬(#A + LB.idxOf b < #A)),
        dite_eq_left (by omega : #A + LB.idxOf b < #A + #B)]
      simp only [Nat.add_sub_cancel_left]
      dsimp only [LB]
      rw [List.getElem_idxOf]
    have hk_eq : threeSetsToArray A B C k = 10 * c - 3 := by
      unfold threeSetsToArray
      dsimp only [k]
      rw [dite_eq_right (by omega : ¬(#A + #B + LC.idxOf c < #A)),
        dite_eq_right (by omega : ¬(#A + #B + LC.idxOf c < #A + #B))]
      simp only [Nat.add_sub_cancel_left]
      dsimp only [LC]
      rw [List.getElem_idxOf]
    omega
  · rintro ⟨i, j, k, -, -, -, hsum⟩
    rcases threeSetsToArray_classify A B C i with
      ⟨_, a, ha, hi⟩ | ⟨_, _, b, hb, hi⟩ | ⟨_, c, hc, hi⟩ <;>
    rcases threeSetsToArray_classify A B C j with
      ⟨_, a', ha', hj⟩ | ⟨_, _, b', hb', hj⟩ | ⟨_, c', hc', hj⟩ <;>
    rcases threeSetsToArray_classify A B C k with
      ⟨_, a'', ha'', hk⟩ | ⟨_, _, b'', hb'', hk⟩ | ⟨_, c'', hc'', hk⟩ <;>
    rw [hi, hj, hk] at hsum
    any_goals omega
    · exact ⟨a, ha, b', hb', c'', hc'', by omega⟩
    · exact ⟨a, ha, b'', hb'', c', hc', by omega⟩
    · exact ⟨a', ha', b, hb, c'', hc'', by omega⟩
    · exact ⟨a'', ha'', b, hb, c', hc', by omega⟩
    · exact ⟨a', ha', b'', hb'', c, hc, by omega⟩
    · exact ⟨a'', ha'', b', hb', c, hc, by omega⟩

/-- Instantiation of Lemma 5.2 (`listing_to_decision_spec`) directly from a canonical
`Cslib.Algorithms.ThreeSum.HasSolution` decision oracle via `threeSetsToArray`. -/
theorem listing_to_decision_via_hasSolution
    (intOracle : ∀ {m : ℕ}, (Fin m → ℤ) → Bool)
    (hintOracle : ∀ {m : ℕ} (x : Fin m → ℤ), intOracle x = true ↔ HasSolution x)
    {n T : ℕ} {A B C : Finset ℤ} (hA : #A ≤ n) (hB : #B ≤ n) (hC : #C ≤ n) :
    let k := Nat.sqrt T + 1
    let blkSize := (n + k - 1) / k + 1
    let totalSols := (A ×ˢ B ×ˢ C).filter fun (a, b, c) => a + b + c = 0
    ∃ (out : Finset (ℤ × ℤ × ℤ)) (calls : ℕ),
      out ⊆ totalSols ∧
      min T #totalSols ≤ #out ∧
      calls ≤ 3 * k ^ 2 + 2 * T * Nat.clog 2 blkSize :=
  listing_to_decision_spec
    (fun X Y Z => intOracle (threeSetsToArray X Y Z))
    (fun X Y Z => (hintOracle _).trans (hasThreeSetSolution_iff_hasSolution X Y Z).symm)
    hA hB hC

/-! ### Section 2: End-to-End Real-to-Integer 3SUM Reduction (Theorem 1.1) -/

/-- **End-to-End Real-to-Integer 3SUM Exponent Transfer** ([FischerPolakSchmidt2026],
Theorem 1.1, p. 1):
composing Theorem 5.1 (`convToInt_exponent_transfer`: `2 - ε ↦ 2 - ε ^ 2 / (80 * D)`) with
Theorem 4.1 (`realToConv_exponent_transfer`: `2 - ε' ↦ 2 - (ε') ^ 2 / 5000`), any `ε ∈ (0, 1]`
and polynomial preprocessing degree `D ≥ 1` yield `ε' = ε ^ 2 / (80 * D)` and
`η = ε ^ 4 / (32000000 * D ^ 2) > 0` (`Ω(ε ^ 4)`) such that for all `n ≥ 1`, every Stage-2
(Real Convolution → Integer 3SUM) work term is `≤ n ^ (2 - ε')` and every Stage-1
(Real 3SUM → Real Convolution 3SUM) work term is `≤ n ^ (2 - η)`. -/
theorem realToInt_3sum_exponent_transfer {ε D : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hD : 1 ≤ D)
    {n : ℝ} (hn : 1 ≤ n) :
    let ε' : ℝ := ε ^ 2 / (80 * D)
    let η : ℝ := ε ^ 4 / (32000000 * D ^ 2)
    let K : ℝ := n ^ (ε / (40 * D))
    let L : ℝ := K ^ (4 / ε)
    let M : ℝ := L ^ (2 : ℝ) * K ^ (4 : ℝ)
    let γ : ℝ := ε' / 100
    let δ : ℝ := 4 * γ
    let β : ℝ := ε' / 8
    let g : ℝ := n ^ (1 - δ / 2)
    let s : ℝ := n ^ δ
    0 < η ∧
    -- Stage 2 (Theorem 5.1): Real Convolution 3SUM → Integer 3SUM in `n ^ (2 - ε')`
    n * (K * L * M) ^ D ≤ n ^ (2 - ε') ∧
    n ^ (2 : ℝ) / K ^ (ε / 2) ≤ n ^ (2 - ε') ∧
    n ^ (2 : ℝ) * K ^ ((1 : ℝ) / 2) / L ^ (ε / 4) ≤ n ^ (2 - ε') ∧
    n ^ (2 : ℝ) * K ^ ((3 : ℝ) / 2) * L / M ^ ((1 : ℝ) / 2) ≤ n ^ (2 - ε') ∧
    -- Stage 1 (Theorem 4.1): Real 3SUM → Real Convolution 3SUM in `n ^ (2 - η)`
    n ^ (2 - δ * γ / 2) ≤ n ^ (2 - η) ∧
    n ^ (2 - γ) ≤ n ^ (2 - η) ∧
    n ^ (3 * γ) * g ^ (2 : ℝ) ≤ n ^ (2 - η) ∧
    n ^ (3 * γ) * (s ^ (2 : ℝ) * g ^ (2 - β)) ≤ n ^ (2 - η) ∧
    n ^ (3 * γ) * (s ^ (3 : ℝ) * g ^ (2 - ε' + 4 * β)) ≤ n ^ (2 - η) ∧
    n ^ (3 * γ) * (s ^ (3 : ℝ) * g ^ (1 + 4 * β)) ≤ n ^ (2 - η) := by
  dsimp only
  obtain ⟨hε'0, hc1, hc2, hc3, hc4⟩ := convToInt_exponent_transfer hε0 hε1 hD hn
  have hε'1 : ε ^ 2 / (80 * D) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  obtain ⟨hη0, hr1, hr2, hr3, hr4, hr5, hr6⟩ := realToConv_exponent_transfer hε'0 hε'1 hn
  have hη_eq : (ε ^ 2 / (80 * D)) ^ 2 / 5000 = ε ^ 4 / (32000000 * D ^ 2) := by ring
  rw [hη_eq] at hη0 hr1 hr2 hr3 hr4 hr5 hr6
  exact ⟨hη0, hc1, hc2, hc3, hc4, hr1, hr2, hr3, hr4, hr5, hr6⟩

/-! ### Section 3: Real Convolution 3SUM → Real Exact Triangle (Corollary 1.2) -/

/-- A complete tripartite graph with `t` vertices per part and real edge weights has a zero-weight
triangle (`wAB a b + wBC b c + wAC a c = 0`). Real-valued counterpart of
`Cslib.Algorithms.ExactTriangle.HasZeroTriangle`. -/
@[expose] def HasRealZeroTriangle {t : ℕ} (wAB wBC wAC : Fin t → Fin t → ℝ) : Prop :=
  ∃ a b c, wAB a b + wBC b c + wAC a c = 0

/-- Exact equivalence between canonical integer `HasZeroTriangle` and `HasRealZeroTriangle` on
integer-valued weight matrices cast to `ℝ`. -/
theorem hasZeroTriangle_iff_hasRealZeroTriangle {t : ℕ} (wAB wBC wAC : Fin t → Fin t → ℤ) :
    HasZeroTriangle wAB wBC wAC ↔
      HasRealZeroTriangle (fun a b => (wAB a b : ℝ)) (fun b c => (wBC b c : ℝ))
        (fun a c => (wAC a c : ℝ)) := by
  constructor
  · rintro ⟨a, b, c, h⟩
    exact ⟨a, b, c, by dsimp only; exact_mod_cast h⟩
  · rintro ⟨a, b, c, h⟩
    dsimp only at h
    exact ⟨a, b, c, by exact_mod_cast h⟩

/-- Edge weight `(a, b)` for the Real Convolution 3SUM → Real Exact Triangle reduction, encoding
index `a * t + b`. -/
@[expose] def realWeightAB {t N : ℕ} (x : Fin N → ℝ) (fill : ℝ) (a b : Fin t) : ℝ :=
  if h : a.val * t + b.val < N then x ⟨a.val * t + b.val, h⟩ else fill

/-- Edge weight `(b, c)` for instance `s`, encoding the signed index `c * t + s - b`. -/
@[expose] def realWeightBC {t N : ℕ} (s : ℕ) (x : Fin N → ℝ) (fill : ℝ) (b c : Fin t) : ℝ :=
  if h : b.val ≤ c.val * t + s ∧ c.val * t + s - b.val < N then
    x ⟨c.val * t + s - b.val, h.2⟩
  else fill

/-- Edge weight `(a, c)` for instance `s`, negating entry `(a + c) * t + s` (with positive filler
when out of range). -/
@[expose] def realWeightAC {t N : ℕ} (s : ℕ) (x : Fin N → ℝ) (fill : ℝ) (a c : Fin t) : ℝ :=
  if h : (a.val + c.val) * t + s < N then -x ⟨(a.val + c.val) * t + s, h⟩ else fill

private theorem realWeight_lower_bounds {t N s : ℕ} {x : Fin N → ℝ} {U : ℝ}
    (hU : 0 ≤ U) (hx : ∀ i : Fin N, |x i| ≤ U) (a b c : Fin t) :
    -U ≤ realWeightAB x (2 * U + 1) a b ∧
    -U ≤ realWeightBC s x (2 * U + 1) b c ∧
    -U ≤ realWeightAC s x (2 * U + 1) a c := by
  refine ⟨?_, ?_, ?_⟩
  · unfold realWeightAB; split_ifs with h
    · exact (abs_le.mp (hx _)).1
    · linarith
  · unfold realWeightBC; split_ifs with h
    · exact (abs_le.mp (hx _)).1
    · linarith
  · unfold realWeightAC; split_ifs with h
    · linarith [(abs_le.mp (hx ⟨(a.val + c.val) * t + s, h⟩)).2]
    · linarith

/-- **Real Convolution 3SUM → Real Exact Triangle Reduction** ([VassilevskaWilliamsWilliams2013],
Theorem 4.3; [FischerPolakSchmidt2026], Corollary 1.2, p. 2):
for any `N < t * t` and `U ≥ 0` bounding `|x i| ≤ U` for all `i : Fin N`, `x` has a real
convolution 3SUM solution (`HasRealConvolution x`) if and only if at least one of the `2 * t`
tripartite `t`-vertex instances `s < 2 * t` has a zero-weight triangle. -/
theorem hasRealConvolution_iff_exists_hasRealZeroTriangle {t N : ℕ} {x : Fin N → ℝ} {U : ℝ}
    (hU : 0 ≤ U) (hNt : N < t * t) (hx : ∀ i : Fin N, |x i| ≤ U) :
    HasRealConvolution x ↔
      ∃ s < 2 * t, HasRealZeroTriangle
        (realWeightAB (t := t) x (2 * U + 1))
        (realWeightBC (t := t) s x (2 * U + 1))
        (realWeightAC (t := t) s x (2 * U + 1)) := by
  constructor
  · rintro ⟨i, j, hij, hsum⟩
    have ht : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have hit := Nat.mod_lt i.val ht
    have hjt := Nat.mod_lt j.val ht
    have hAB : i.val / t * t + i.val % t = i.val := Nat.div_add_mod' i.val t
    have hBC : j.val / t * t + (j.val % t + i.val % t) - i.val % t = j.val := by
      have := Nat.div_add_mod' j.val t; omega
    have hAC : (i.val / t + j.val / t) * t + (j.val % t + i.val % t) = i.val + j.val := by
      rw [Nat.add_mul]; omega
    refine ⟨j.val % t + i.val % t, by omega,
      ⟨i.val / t, Nat.div_lt_of_lt_mul (by omega : i.val < t * t)⟩,
      ⟨i.val % t, hit⟩,
      ⟨j.val / t, Nat.div_lt_of_lt_mul (by omega : j.val < t * t)⟩, ?_⟩
    unfold realWeightAB realWeightBC realWeightAC
    rw [dite_eq_left (show i.val / t * t + i.val % t < N by omega),
      dite_eq_left (show i.val % t ≤ j.val / t * t + (j.val % t + i.val % t) ∧
        j.val / t * t + (j.val % t + i.val % t) - i.val % t < N by omega),
      dite_eq_left (show (i.val / t + j.val / t) * t + (j.val % t + i.val % t) < N by omega)]
    have hi_eq : (⟨i.val / t * t + i.val % t, by omega⟩ : Fin N) = i := Fin.ext hAB
    have hj_eq : (⟨j.val / t * t + (j.val % t + i.val % t) - i.val % t, by omega⟩ : Fin N) = j :=
      Fin.ext hBC
    have hij_eq : (⟨(i.val / t + j.val / t) * t + (j.val % t + i.val % t), by omega⟩ : Fin N) =
        ⟨i.val + j.val, hij⟩ := Fin.ext hAC
    rw [hi_eq, hj_eq, hij_eq]
    linarith
  · rintro ⟨s, _, a, b, c, htri⟩
    obtain ⟨hAB_lo, hBC_lo, hAC_lo⟩ := realWeight_lower_bounds hU hx a b c
    have hAB_ok : a.val * t + b.val < N := by
      by_contra h
      have hfill : realWeightAB x (2 * U + 1) a b = 2 * U + 1 := by
        unfold realWeightAB; exact dite_eq_right h
      linarith
    have hBC_ok : b.val ≤ c.val * t + s ∧ c.val * t + s - b.val < N := by
      by_contra h
      have hfill : realWeightBC s x (2 * U + 1) b c = 2 * U + 1 := by
        unfold realWeightBC; exact dite_eq_right h
      linarith
    have hAC_ok : (a.val + c.val) * t + s < N := by
      by_contra h
      have hfill : realWeightAC s x (2 * U + 1) a c = 2 * U + 1 := by
        unfold realWeightAC; exact dite_eq_right h
      linarith
    unfold realWeightAB realWeightBC realWeightAC at htri
    rw [dite_eq_left hAB_ok, dite_eq_left hBC_ok, dite_eq_left hAC_ok] at htri
    have hidx : (a.val * t + b.val) + (c.val * t + s - b.val) = (a.val + c.val) * t + s := by
      rw [Nat.add_mul]; omega
    refine ⟨⟨a.val * t + b.val, hAB_ok⟩, ⟨c.val * t + s - b.val, hBC_ok.2⟩,
      show (a.val * t + b.val) + (c.val * t + s - b.val) < N by omega, ?_⟩
    have hfin : (⟨(a.val * t + b.val) + (c.val * t + s - b.val), by omega⟩ : Fin N) =
        ⟨(a.val + c.val) * t + s, hAC_ok⟩ := Fin.ext hidx
    rw [hfin]
    linarith

/-- Square-root instantiation `t = Nat.sqrt N + 1` of the Real Convolution 3SUM → Real Exact
Triangle reduction, using the automatic bound `U = ∑ i : Fin N, |x i|`. -/
theorem hasRealConvolution_iff_sqrt {N : ℕ} (x : Fin N → ℝ) :
    let t := Nat.sqrt N + 1
    let U := ∑ i : Fin N, |x i|
    HasRealConvolution x ↔
      ∃ s < 2 * t, HasRealZeroTriangle
        (realWeightAB (t := t) x (2 * U + 1))
        (realWeightBC (t := t) s x (2 * U + 1))
        (realWeightAC (t := t) s x (2 * U + 1)) := by
  dsimp only
  refine hasRealConvolution_iff_exists_hasRealZeroTriangle
    (Finset.sum_nonneg fun i _ => abs_nonneg (x i))
    (by simpa only [sq] using Nat.lt_succ_sqrt' N)
    (fun i => Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (mem_univ i))

/-- Exact real-exponent identity for the `O(√N)`-instance square-root Exact Triangle reduction:
`√N * (√N) ^ (3 - ε) = N ^ (2 - ε / 2)`. -/
theorem realExactTriangle_to_conv_exponent {N ε : ℝ} (hN : 0 < N) :
    Real.sqrt N * (Real.sqrt N) ^ (3 - ε) = N ^ (2 - ε / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN.le, ← Real.rpow_add hN]
  congr 1; ring

/-- **Real Exact Triangle → Real 3SUM Exponent Transfer** ([FischerPolakSchmidt2026],
Corollary 1.2, p. 2):
composing the square-root Real Convolution 3SUM → Real Exact Triangle reduction
(`3 - ε ↦ 2 - ε / 2`) with Theorem 4.1 (`realToConv_exponent_transfer`:
`2 - ε / 2 ↦ 2 - ε ^ 2 / 20000`), for any `ε ∈ (0, 2]` and `n ≥ 1`, every Stage-1 work term is
bounded by `n ^ (2 - ε ^ 2 / 20000)` (`2 - Ω(ε ^ 2)`). -/
theorem realExactTriangle_to_real3Sum_exponent_transfer {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 2)
    {n : ℝ} (hn : 1 ≤ n) :
    let ε' : ℝ := ε / 2
    let α : ℝ := ε ^ 2 / 20000
    let γ : ℝ := ε' / 100
    let δ : ℝ := 4 * γ
    let β : ℝ := ε' / 8
    let g : ℝ := n ^ (1 - δ / 2)
    let s : ℝ := n ^ δ
    0 < α ∧
    Real.sqrt n * (Real.sqrt n) ^ (3 - ε) = n ^ (2 - ε') ∧
    n ^ (2 - δ * γ / 2) ≤ n ^ (2 - α) ∧
    n ^ (2 - γ) ≤ n ^ (2 - α) ∧
    n ^ (3 * γ) * g ^ (2 : ℝ) ≤ n ^ (2 - α) ∧
    n ^ (3 * γ) * (s ^ (2 : ℝ) * g ^ (2 - β)) ≤ n ^ (2 - α) ∧
    n ^ (3 * γ) * (s ^ (3 : ℝ) * g ^ (2 - ε' + 4 * β)) ≤ n ^ (2 - α) ∧
    n ^ (3 * γ) * (s ^ (3 : ℝ) * g ^ (1 + 4 * β)) ≤ n ^ (2 - α) := by
  dsimp only
  have hconv := realExactTriangle_to_conv_exponent (ε := ε) (by linarith : 0 < n)
  obtain ⟨hα0, h1, h2, h3, h4, h5, h6⟩ :=
    realToConv_exponent_transfer (ε := ε / 2) (by linarith) (by linarith) hn
  have hα_eq : (ε / 2) ^ 2 / 5000 = ε ^ 2 / 20000 := by ring
  rw [hα_eq] at hα0 h1 h2 h3 h4 h5 h6
  exact ⟨hα0, hconv, h1, h2, h3, h4, h5, h6⟩

/-! ### Inline Non-Vacuity & Boundary Examples -/

private example :
    HasSolution (threeSetsToArray ({1} : Finset ℤ) ({2} : Finset ℤ) ({-3} : Finset ℤ)) :=
  (hasThreeSetSolution_iff_hasSolution {1} {2} {-3}).mp
    ⟨1, by decide, 2, by decide, -3, by decide, by decide⟩

private example :
    ¬HasSolution (threeSetsToArray ({1} : Finset ℤ) ({2} : Finset ℤ) ({4} : Finset ℤ)) := by
  rw [← hasThreeSetSolution_iff_hasSolution]
  rintro ⟨a, ha, b, hb, c, hc, hsum⟩
  simp only [Finset.mem_singleton] at ha hb hc
  omega

private example :
    let x : Fin 3 → ℝ := ![1, 2, 4]
    let t := Nat.sqrt 3 + 1
    let U := ∑ i : Fin 3, |x i|
    ∃ s < 2 * t, HasRealZeroTriangle
      (realWeightAB (t := t) x (2 * U + 1))
      (realWeightBC (t := t) s x (2 * U + 1))
      (realWeightAC (t := t) s x (2 * U + 1)) :=
  (hasRealConvolution_iff_sqrt (![1, 2, 4] : Fin 3 → ℝ)).mp
    ⟨⟨1, by decide⟩, ⟨1, by decide⟩, by decide, by norm_num⟩

private example :
    let x : Fin 0 → ℝ := Fin.elim0
    let t := Nat.sqrt 0 + 1
    let U := ∑ i : Fin 0, |x i|
    ¬∃ s < 2 * t, HasRealZeroTriangle
      (realWeightAB (t := t) x (2 * U + 1))
      (realWeightBC (t := t) s x (2 * U + 1))
      (realWeightAC (t := t) s x (2 * U + 1)) := by
  intro x t U h
  obtain ⟨i, -⟩ := (hasRealConvolution_iff_sqrt x).mpr h
  exact i.elim0

private example :
    (0 : ℝ) < (1 : ℝ) ^ 4 / (32000000 * (1 : ℝ) ^ 2) ∧
    (0 : ℝ) < (1 : ℝ) ^ 2 / 20000 :=
  ⟨(realToInt_3sum_exponent_transfer (ε := 1) (D := 1) (n := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1,
    (realExactTriangle_to_real3Sum_exponent_transfer (ε := 1) (n := 2)
      (by norm_num) (by norm_num) (by norm_num)).1⟩

end Cslib.Algorithms.ThreeSum.RealToInt
