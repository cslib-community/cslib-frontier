/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Wilson's rank formula for inclusion matrices)

public import CslibFrontier.Foundations.Combinatorics.SetFamily.FranklWilsonInclusion
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LeadingPart
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Wilson's rank formula for inclusion matrices

For a finite set `U` with `n` elements, the inclusion matrix `W_{t,k}`
(`Cslib.ForMathlib.Finset.inclusionMatrix`) has a row for each `t`-subset, a column for each
`k`-subset and the entry `1` where the first lies in the second. **Wilson's theorem**
[Wilson1990] says that for `t ≤ k` and `t + k ≤ n` its rank over a field `K` is the sum of the
ballot numbers `C(n, i) - C(n, i - 1)` (with `C(n, -1) = 0`) over the `i ≤ t` for which
`C(k - i, t - i)` is nonzero in `K` (`Cslib.ForMathlib.Finset.rank_inclusionMatrix_eq_sum`).
Over `ℚ` every condition holds, the sum telescopes to `C(n, t)`, and this is Gottlieb's theorem
(`Cslib.ForMathlib.Finset.rank_inclusionMatrix_eq_choose`); modulo `2` it is the rank formula of
Linial and Rothschild.

The proof is that of Frankl and of Bier, in the form of the mod-three correlation note of
crypto-notes, where Wilson's theorem is Theorem 2.2 [AnthropicCryptoNotes2026ModThreeCorrelation].
On the `k`-subsets, a set `A` gives the function "contains `A`". The transpose of `W_{t,k}` sends
this function on the `t`-subsets to `C(k - #A, t - #A)` times the same function on the `k`-subsets.
A single family of *ballot sets*, built one element of `U` at a time, gives bases of all these
function spaces at once, so it makes every inclusion matrix diagonal.

Taking complements turns `W_{t,k}` into the transpose of `W_{n-k,n-t}`, so the two have the same
rank (`Cslib.ForMathlib.Finset.rank_inclusionMatrix_compl`).

## Main results

* `Cslib.ForMathlib.Finset.rank_inclusionMatrix_eq_sum`: Wilson's rank formula over any field.
* `Cslib.ForMathlib.Finset.rank_inclusionMatrix_compl`: complements preserve the rank.

## References

* [R. M. Wilson, *A Diagonal Form for the Incidence Matrices of `t`-Subsets vs. `k`-Subsets*]
  [Wilson1990]
* [Claude, *How well can a polynomial modulo 2 count modulo 3?*, crypto-notes 000207, Theorem 2.2
  and its Lean proof][AnthropicCryptoNotes2026ModThreeCorrelation]
-/

public section

namespace Cslib.ForMathlib.Finset

open _root_.Finset _root_.Matrix Module

variable {α K : Type*} [DecidableEq α] [Field K]

/-! ### Full column rank -/

/-- Sylvester's rank inequality `rank A + rank B ≤ rank (A B) + |n|`. -/
private theorem rank_add_rank_le_rank_mul_add_card {m n o : Type*} [Fintype n]
    [Finite o] (A : Matrix m n K) (B : Matrix n o K) :
    A.rank + B.rank ≤ (A * B).rank + Fintype.card n := by
  classical
  simpa only [Matrix.mul_one, Matrix.one_mul, rank_one] using
    Matrix.rank_mul_add_rank_mul_le A 1 B

private theorem rank_eq_card_of_mulVec_eq_zero {m n : Type*} [Fintype n] {A : Matrix m n K}
    (h : ∀ v, A *ᵥ v = 0 → v = 0) : A.rank = Fintype.card n := by
  rw [← finrank_range_mulVecLin, ← finrank_fintype_fun_eq_card (R := K),
    ← A.mulVecLin.finrank_range_add_finrank_ker, Matrix.ker_mulVecLin_eq_bot_iff.2 h,
    finrank_bot, add_zero]

/-! ### Ballot families -/

/-- `A` has at most `min k (n - k)` elements. -/
private abbrev Fits (n k : ℕ) (A : Finset α) : Prop := #A ≤ k ∧ #A + k ≤ n

variable (K) in
/-- For each `k`, the members of `𝓑` that fit give a basis of the functions on the `k`-subsets of
`U`: there are `C(#U, k)` of them, and their "contains" functions are independent. -/
private structure IsBallotFamily (U : Finset α) (𝓑 : Finset (Finset α)) : Prop where
  subset : ∀ A ∈ 𝓑, A ⊆ U
  small : ∀ A ∈ 𝓑, 2 * #A ≤ #U
  card : ∀ k, #{A ∈ 𝓑 | Fits #U k A} = (#U).choose k
  independent : ∀ (k : ℕ) (c : Finset α → K), (∀ A, c A ≠ 0 → A ∈ 𝓑 ∧ Fits #U k A) →
    (∀ T ⊆ U, #T = k → ∑ A ∈ T.powerset, c A = 0) → ∀ A, c A = 0

/-- When a new element arrives, it may join any ballot set that holds less than half of the old
ones. -/
private theorem IsBallotFamily.step {U : Finset α} {𝓑 : Finset (Finset α)}
    (old : IsBallotFamily K U 𝓑) {a : α} (ha : a ∉ U) :
    IsBallotFamily K (insert a U) (𝓑 ∪ {A ∈ 𝓑 | 2 * #A < #U}.image (insert a)) := by
  have fresh (A) (hA : A ∈ 𝓑) : a ∉ A := fun h => ha (old.subset A hA h)
  have small := old.small
  have size := card_insert_of_notMem ha
  refine ⟨by have := old.subset; grind, by grind, fun k => ?_, fun k c support vanish => ?_⟩
  · -- The count is Pascal's rule.
    have count : #{A ∈ 𝓑 ∪ {A ∈ 𝓑 | 2 * #A < #U}.image (insert a) | Fits (#U + 1) k A} =
        #{A ∈ 𝓑 | Fits #U k A} + #{A ∈ 𝓑 | k ≠ 0 ∧ Fits #U (k - 1) A} := by
      simp only [card_filter]
      rw [sum_union (disjoint_left.2 (by grind)), sum_image fun A hA B hB eq => by
        rw [← erase_insert (fresh A (mem_filter.1 hA).1), eq,
          erase_insert (fresh B (mem_filter.1 hB).1)],
        sum_filter, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun A hA => ?_
      have := small A hA
      simp only [Fits, card_insert_of_notMem (fresh A hA)]
      split_ifs <;> omega
    rw [size, count]
    cases k with
    | zero => rw [old.card]; simp
    | succ k =>
      simp only [k.succ_ne_zero, ne_eq, not_false_eq_true, true_and, old.card]
      exact add_comm _ _
  · -- Write the combination as `g + xₐ h`. Then `g` vanishes on the `k`-subsets of `U`, and
    -- `g + h` on the `(k - 1)`-subsets.
    let g (A : Finset α) := if a ∈ A then 0 else c A
    let h (A : Finset α) := if a ∈ A then 0 else c (insert a A)
    have support_g (A) (ne : g A ≠ 0) : A ∈ 𝓑 ∧ Fits (#U + 1) k A := by
      have := support A; grind
    have support_h (A) (ne : h A ≠ 0) : A ∈ 𝓑 ∧ #A < k ∧ #A + k ≤ #U := by
      obtain ⟨out, ne⟩ := ite_ne_left_iff.1 ne
      obtain ⟨mem, fits⟩ := support _ ne.symm
      obtain ⟨B, hB, eq⟩ := mem_image.1 ((mem_union.1 mem).resolve_left fun mem =>
        fresh _ mem (mem_insert_self a A))
      obtain rfl : B = A := by
        rw [← erase_insert out, ← eq, erase_insert (fresh B (mem_filter.1 hB).1)]
      rw [Fits, card_insert_of_notMem out] at fits
      exact ⟨(mem_filter.1 hB).1, by omega⟩
    have out {T A : Finset α} (sub : T ⊆ U) (hA : A ∈ T.powerset) : a ∉ A := fun h =>
      ha (sub (mem_powerset.1 hA h))
    have vanish_g (T) (sub : T ⊆ U) (card : #T = k) : ∑ A ∈ T.powerset, g A = 0 :=
      (sum_congr rfl fun A hA => ite_eq_right (out sub hA)).trans
        (vanish T (sub.trans (subset_insert a U)) card)
    have vanish_sum (pos : 0 < k) (T) (sub : T ⊆ U) (card : #T = k - 1) :
        ∑ A ∈ T.powerset, (g A + h A) = 0 := by
      have new : a ∉ T := fun h => ha (sub h)
      rw [← vanish (insert a T) (insert_subset_insert a sub)
          (by rw [card_insert_of_notMem new]; omega),
        sum_powerset_insert new, ← sum_add_distrib]
      exact sum_congr rfl fun A hA => by simp [g, h, out sub hA]
    suffices ∀ A, g A = 0 ∧ h A = 0 from fun A => by
      by_cases mem : a ∈ A
      · simpa [h, insert_erase mem] using (this (A.erase a)).2
      · simpa [g, mem] using (this A).1
    clear_value g h
    clear support vanish out fresh size
    have support_sum (A) (ne : g A + h A ≠ 0) : A ∈ 𝓑 ∧ #A + k ≤ #U + 1 := by
      by_cases zero : g A = 0
      · exact (support_h A (by simpa [zero] using ne)).imp_right (by omega)
      · exact (support_g A zero).imp_right And.right
    -- Begin with the larger of the two layers.
    by_cases low : 2 * k ≤ #U + 1
    · have zero_g := old.independent k g (by grind) vanish_g
      have zero_sum (pos : 0 < k) :=
        old.independent (k - 1) (fun A => g A + h A) (by grind) (vanish_sum pos)
      grind
    · have zero_sum := old.independent (k - 1) (fun A => g A + h A)
        (fun A ne => by
          obtain ⟨mem, _⟩ := support_sum A ne
          have := small A mem
          exact ⟨mem, by omega⟩)
        (vanish_sum (by omega))
      have zero_g := old.independent k g (by grind) vanish_g
      grind

omit [DecidableEq α] in
variable (K) in
private theorem exists_ballotFamily (U : Finset α) : ∃ 𝓑, IsBallotFamily K U 𝓑 := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨{∅}, by simp, by simp, fun k => by cases k <;> simp [filter_singleton, Fits],
      fun k c support vanish A => ?_⟩
    by_contra ne
    obtain ⟨mem, -, fits⟩ := support A ne
    obtain rfl := mem_singleton.1 mem
    exact ne (by simpa using vanish ∅ le_rfl (by simp at fits; simp [fits]))
  | insert a U ha ih => exact ih.elim fun _ old => ⟨_, old.step ha⟩

omit [DecidableEq α] in
private theorem IsBallotFamily.card_of_size {U : Finset α} {𝓑 : Finset (Finset α)}
    (ballot : IsBallotFamily K U 𝓑) {i : ℕ} (le : 2 * i ≤ #U) :
    (#{A ∈ 𝓑 | #A = i} : ℤ) =
      (#U).choose i - if i = 0 then 0 else ((#U).choose (i - 1) : ℤ) := by
  cases i with
  | zero =>
    rw [filter_congr (q := Fits #U 0) fun A _ => by omega, ballot.card]
    simp
  | succ i =>
    have : #{A ∈ 𝓑 | #A = i + 1} + #{A ∈ 𝓑 | Fits #U i A} =
        #{A ∈ 𝓑 | Fits #U (i + 1) A} := by
      simp only [card_filter, ← sum_add_distrib]
      exact sum_congr rfl fun A _ => by split_ifs <;> omega
    rw [ballot.card, ballot.card] at this
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    omega

/-! ### The functions "contains `A`" -/

variable (K) in
/-- The columns are the functions "contains `A`" on the `k`-subsets of `U`, for `A` in `𝓐`. -/
private def containing (U : Finset α) (𝓐 : Finset (Finset α)) (k : ℕ) :
    Matrix (U.powersetCard k) 𝓐 K :=
  of fun T A => if A.val ⊆ T.val then 1 else 0

/-- The transpose of `W_{j,k}` sends "contains `A`" to `C(k - #A, j - #A)` times "contains `A`". -/
private theorem transpose_inclusionMatrix_mul_containing {U : Finset α} {𝓐 : Finset (Finset α)}
    {j k : ℕ} (sub : ∀ A ∈ 𝓐, A ⊆ U) (small : ∀ A ∈ 𝓐, #A ≤ j) :
    (inclusionMatrix K U j k)ᵀ * containing K U 𝓐 j =
      containing K U 𝓐 k * diagonal fun A : 𝓐 => ((k - #A.val).choose (j - #A.val) : K) := by
  ext T A
  have compose := congrFun (congrFun (inclusionMatrix_mul_inclusionMatrix K U (k := k)
    (small A.val A.property)) ⟨A.val, mem_powersetCard.2 ⟨sub A.val A.property, rfl⟩⟩) T
  simp only [Matrix.mul_apply, inclusionMatrix, Matrix.smul_apply, smul_eq_mul] at compose
  rw [mul_diagonal, Matrix.mul_apply, mul_comm]
  simp only [containing, transpose_apply, of_apply, ← compose]
  exact sum_congr rfl fun S _ => mul_comm _ _

private theorem IsBallotFamily.rank_containing {U : Finset α} {𝓐 𝓑 : Finset (Finset α)} {k : ℕ}
    (ballot : IsBallotFamily K U 𝓑) (fits : ∀ A ∈ 𝓐, A ∈ 𝓑 ∧ Fits #U k A) :
    (containing K U 𝓐 k).rank = Fintype.card 𝓐 := by
  refine rank_eq_card_of_mulVec_eq_zero fun c zero => funext fun A => ?_
  have := ballot.independent k (fun B => ∑ A : 𝓐, if A.val = B then c A else 0)
    (fun B ne => ?_) (fun T sub card => ?_) A
  · simpa [← Subtype.ext_iff] using this
  · obtain ⟨A, -, ne⟩ := exists_ne_zero_of_sum_ne_zero ne
    exact (ite_ne_right_iff.1 ne).1 ▸ fits A A.property
  · rw [sum_comm]
    simpa [mulVec, dotProduct, containing] using
      congrFun zero ⟨T, mem_powersetCard.2 ⟨sub, card⟩⟩

/-! ### Wilson's theorem -/

/-- **Wilson's theorem** [Wilson1990] [Theorem 2.2][AnthropicCryptoNotes2026ModThreeCorrelation]:
for `t ≤ k` and `t + k ≤ #U`, the rank of the inclusion matrix `W_{t,k}` of `U` over a field `K`
is the sum of the ballot numbers `C(#U, i) - C(#U, i - 1)` (with `C(#U, -1) = 0`) over the `i ≤ t`
for which `C(k - i, t - i)` is nonzero in `K`. -/
theorem rank_inclusionMatrix_eq_sum [DecidableEq K] (U : Finset α) {t k : ℕ} (htk : t ≤ k)
    (hU : t + k ≤ #U) :
    ((inclusionMatrix K U t k).rank : ℤ) =
      ∑ i ∈ range (t + 1), if ((k - i).choose (t - i) : K) ≠ 0 then
        ((#U).choose i - if i = 0 then 0 else ((#U).choose (i - 1) : ℤ)) else 0 := by
  obtain ⟨𝓑, ballot⟩ := exists_ballotFamily K U
  let 𝓐 := {A ∈ 𝓑 | Fits #U t A}
  have basis : (containing K U 𝓐 t).rank = Fintype.card (U.powersetCard t) := by
    rw [ballot.rank_containing fun A => mem_filter.1, Fintype.card_coe, Fintype.card_coe,
      card_powersetCard]
    exact ballot.card t
  have independent : (containing K U 𝓐 k).rank = Fintype.card 𝓐 :=
    ballot.rank_containing (by grind)
  have left := rank_add_rank_le_rank_mul_add_card (inclusionMatrix K U t k)ᵀ
    (containing K U 𝓐 t)
  have right := rank_add_rank_le_rank_mul_add_card (containing K U 𝓐 k)
    (diagonal fun A : 𝓐 => ((k - #A.val).choose (t - #A.val) : K))
  have eq_left : ((inclusionMatrix K U t k)ᵀ * containing K U 𝓐 t).rank =
      (inclusionMatrix K U t k).rank :=
    le_antisymm ((rank_mul_le_left _ _).trans_eq (rank_transpose _)) (by
      rw [← rank_transpose (inclusionMatrix K U t k)]; omega)
  have eq_right : (containing K U 𝓐 k *
      diagonal fun A : 𝓐 => ((k - #A.val).choose (t - #A.val) : K)).rank =
        (diagonal fun A : 𝓐 => ((k - #A.val).choose (t - #A.val) : K)).rank :=
    le_antisymm (rank_mul_le_right _ _) (by omega)
  rw [← eq_left, transpose_inclusionMatrix_mul_containing
      (fun A hA => ballot.subset A (mem_filter.1 hA).1) (fun A hA => (mem_filter.1 hA).2.1),
    eq_right,
    rank_diagonal, Fintype.card_subtype, card_filter,
    sum_coe_sort 𝓐 fun A => if ((k - #A).choose (t - #A) : K) ≠ 0 then 1 else 0,
    ← sum_fiberwise_of_maps_to' (t := range (t + 1)) (g := card)
      (fun A hA => mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hA).2.1))
      fun i => if ((k - i).choose (t - i) : K) ≠ 0 then 1 else 0, Nat.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [sum_const, show {A ∈ 𝓐 | #A = i} = {A ∈ 𝓑 | #A = i} by
      ext A
      simp only [𝓐, Fits, mem_filter]
      constructor
      · rintro ⟨⟨h₁, -⟩, h₂⟩
        exact ⟨h₁, h₂⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨⟨h₁, by omega, by omega⟩, h₂⟩, smul_eq_mul,
    Nat.cast_mul, ballot.card_of_size (by omega)]
  split_ifs <;> simp

/-- Taking complements transposes an inclusion matrix, so `W_{j,k}` and `W_{j',k'}` have the same
rank when `j + k' = #U` and `k + j' = #U`. -/
theorem rank_inclusionMatrix_compl (U : Finset α) {j k j' k' : ℕ} (hj : j + k' = #U)
    (hk : k + j' = #U) : (inclusionMatrix K U j k).rank = (inclusionMatrix K U j' k').rank := by
  let compl {a b : ℕ} (hab : a + b = #U) : U.powersetCard a ≃ U.powersetCard b :=
    { toFun S := ⟨U \ S.val, mem_powersetCard.2 ⟨sdiff_subset, by
        rw [card_sdiff_of_subset (mem_powersetCard.1 S.property).1,
          (mem_powersetCard.1 S.property).2]; omega⟩⟩
      invFun S := ⟨U \ S.val, mem_powersetCard.2 ⟨sdiff_subset, by
        rw [card_sdiff_of_subset (mem_powersetCard.1 S.property).1,
          (mem_powersetCard.1 S.property).2]; omega⟩⟩
      left_inv S := Subtype.ext (Finset.sdiff_sdiff_eq_self (mem_powersetCard.1 S.property).1)
      right_inv S := Subtype.ext (Finset.sdiff_sdiff_eq_self (mem_powersetCard.1 S.property).1) }
  rw [← rank_transpose, ← rank_submatrix (inclusionMatrix K U j k)ᵀ (compl hk).symm (compl hj).symm]
  congr 1
  ext S T
  simp only [transpose_apply, submatrix_apply, inclusionMatrix, compl, Equiv.coe_fn_symm_mk]
  congr 1
  exact propext (sdiff_subset_sdiff_iff_subset (mem_powersetCard.1 T.property).1
    (mem_powersetCard.1 S.property).1)

end Cslib.ForMathlib.Finset
