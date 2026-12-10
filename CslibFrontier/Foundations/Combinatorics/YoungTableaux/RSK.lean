/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.List.Range
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Defs.LinearOrder

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat

/-!
# Computable Robinson–Schensted–Knuth bijection, Viennot symmetry, and Cauchy identities

Pure-Mathlib, strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`,
`assert_not_exists Complex`) development of the computable Robinson–Schensted–Knuth (RSK) and
dual RSK correspondences, Viennot shadow-line transpose symmetry, Frobenius–Young and involution
identities, and all-`CommRing` Schur Cauchy and dual Cauchy identities:

1. **Partition shapes, conjugation, Young cells, SSYTs, and SYTs:**
   Computable enumeration `partitionShapes`, involutive conjugation `conjShape`
   (`conjShape_mem_and_involutive`), finite `Fin n`-valued semistandard Young tableaux `SSYT`, and
   standard Young tableaux `SYT`.
2. **Computable Schensted row bumping, unbumping, full RSK, and dual RSK:**
   Explicit computable `bumpRow`, `unbumpRow`, `insertP`, `insertPos`, `unbumpFromRow` (with
   horizontal/vertical bumping comparisons `insertPos_path_comparison`,
   `insertPos_colRel_comparison`, and exact inverse `unbumpFromRow_insertP`, `unbumpFromRow_spec`),
   `rskInsertStep`, `rskMatrixEquiv` (with cell-for-cell
   agreement `rskMatrixEquiv_eq_foldl_insert` and weight preservation `rskMatrixEquiv_weights`),
   `rskContingencyEquiv` (`rskContingencyEquiv_eq_rskMatrixEquiv`), `dualRskMatrixEquiv`
   (`dualRskMatrixEquiv_weights`), and `rskPermEquiv`.
3. **Knuth–Viennot transpose symmetry, Frobenius–Young, involutions, and Cauchy identities:**
   Proves `rskMatrixEquiv_transpose`, `rskPermEquiv_eq_foldl_and_inv`,
   `frobenius_young_and_involution_card`, and all-`CommRing` `cauchy_schur_identity` and
   `dual_cauchy_schur_identity`.

Design note: unlike Mathlib's `SemistandardYoungTableau` (`Mathlib/Combinatorics/Young/`), which
models fillings as unbounded functions `ℕ → ℕ → ℕ` without a `Fintype` instance, `PartitionShape`,
`SSYT`, and `SYT` here use finite `List ℕ` shapes and `Fin`-valued cell fillings so that
`partitionShapes`, `rskSsytFinset`, `sytFinset`, and the RSK equivalences are directly computable
and support finite summation in the Frobenius–Young, involution, and Cauchy identities.

## References

* [D. E. Knuth, *The Art of Computer Programming*, Vol. 3][Knuth1998]
* [R. P. Stanley, *Enumerative Combinatorics*, Vol. 2][Stanley1999]
* G. de B. Robinson (1938); C. Schensted (1961); D. E. Knuth (1970); G. Viennot (1977)
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.RSK

open scoped BigOperators

universe u

/-! ### 1. Partition shapes, conjugate partitions, Young cells, SSYTs, & SYTs -/

/-- Auxiliary enumerator of weakly decreasing positive integer lists summing to `budget`
with all parts at most `bound`. -/
@[expose] def partitionShapesAux : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k + 1, bound =>
    (List.range (min (k + 1) bound)).flatMap fun d =>
      (partitionShapesAux (k - d) (d + 1)).map ((d + 1) :: ·)
termination_by budget _ => budget

/-- Finite set of all integer partitions of `N` represented as weakly decreasing positive lists. -/
@[expose] def partitionShapes (N : ℕ) : Finset (List ℕ) :=
  (partitionShapesAux N N).toFinset

private theorem mem_partitionShapesAux_iff (budget bound : ℕ) (lam : List ℕ) :
    lam ∈ partitionShapesAux budget bound ↔
      lam.Pairwise (fun a b => b ≤ a) ∧ (∀ x ∈ lam, 1 ≤ x ∧ x ≤ bound) ∧ lam.sum = budget := by
  induction budget using Nat.strong_induction_on generalizing bound lam with
  | ind budget ih =>
    cases budget with
    | zero =>
      simp only [partitionShapesAux, List.mem_singleton]
      refine ⟨fun h => by simp [h], ?_⟩
      rintro ⟨_, hpos, hsum⟩
      cases lam with
      | nil => rfl
      | cons a rest =>
        have ha := (hpos a List.mem_cons_self).left
        simp only [List.sum_cons] at hsum
        omega
    | succ k =>
      simp only [partitionShapesAux, List.mem_flatMap, List.mem_range, List.mem_map]
      constructor
      · rintro ⟨d, hd, rest, hrest, rfl⟩
        obtain ⟨hpw, hbd, hsum⟩ := (ih (k - d) (by omega) (d + 1) rest).mp hrest
        refine ⟨List.pairwise_cons.mpr ⟨fun x hx => (hbd x hx).right, hpw⟩, fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · have := hbd x hx'
            omega
        · simp only [List.sum_cons, hsum]
          omega
      · rintro ⟨hpw, hbd, hsum⟩
        cases lam with
        | nil => simp at hsum
        | cons a rest =>
          rw [List.pairwise_cons] at hpw
          have ha := hbd a List.mem_cons_self
          simp only [List.sum_cons] at hsum
          refine ⟨a - 1, by omega, rest, ?_, congrArg (· :: rest) (by omega)⟩
          refine (ih (k - (a - 1)) (by omega) (a - 1 + 1) rest).mpr ⟨hpw.right, fun x hx => ?_,
            by omega⟩
          have hxa := hpw.left x hx
          have hx1 := (hbd x (List.mem_cons_of_mem a hx)).left
          omega

/-- Characterization of `partitionShapes N`. -/
theorem mem_partitionShapes_iff {N : ℕ} {lam : List ℕ} :
    lam ∈ partitionShapes N ↔
      lam.Pairwise (fun a b => b ≤ a) ∧ (∀ x ∈ lam, 1 ≤ x) ∧ lam.sum = N := by
  rw [partitionShapes, List.mem_toFinset, mem_partitionShapesAux_iff]
  refine ⟨fun ⟨hpw, hbd, hsum⟩ => ⟨hpw, fun x hx => (hbd x hx).left, hsum⟩,
    fun ⟨hpw, hpos, hsum⟩ => ⟨hpw, fun x hx => ⟨hpos x hx, hsum ▸ List.le_sum_of_mem hx⟩, hsum⟩⟩

/-- Subtype of integer partitions of `N`. -/
abbrev PartitionShape (N : ℕ) : Type := { lam : List ℕ // lam ∈ partitionShapes N }

/-- Conjugate (transpose) partition shape `λ'`. -/
@[expose] def conjShape (lam : List ℕ) : List ℕ :=
  (List.range (lam.headD 0)).map fun j => lam.countP (fun r => decide (j < r))

theorem list_getElem_antitone_of_pairwise {lam : List ℕ}
    (hpw : lam.Pairwise (fun a b => b ≤ a)) {i₁ i₂ : ℕ} (h1 : i₁ ≤ i₂) (h2 : i₂ < lam.length) :
    lam[i₂] ≤ lam[i₁] := by
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hpw i₁ i₂ (by omega) h2 hlt

theorem list_getElem_le_headD {lam : List ℕ}
    (hpw : lam.Pairwise (fun a b => b ≤ a)) {i : ℕ} (hi : i < lam.length) :
    lam[i] ≤ lam.headD 0 := by
  cases lam with
  | nil => simp at hi
  | cons a rest =>
    simpa using list_getElem_antitone_of_pairwise hpw (Nat.zero_le i) hi

private theorem list_countP_eq_card_fin {α : Type*} (l : List α) (p : α → Bool) :
    l.countP p = (Finset.univ.filter fun i : Fin l.length => p (l.get i) = true).card := by
  rw [Finset.card_filter]
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.countP_cons, ih]
    change _ = ∑ i : Fin (rest.length + 1), if p ((a :: rest).get i) = true then 1 else 0
    rw [Fin.sum_univ_succ]
    cases hpa : p a <;> simp [hpa, Nat.add_comm]

private theorem card_fin_filter_lt {m b : ℕ} (hb : b ≤ m) :
    (Finset.univ.filter fun k : Fin m => k.val < b).card = b := by
  have hbij : (Finset.univ.filter fun k : Fin m => k.val < b).card = (Finset.range b).card :=
    Finset.card_bij (fun k _ => k.val)
      (fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).right)
      (fun _ _ _ _ h => Fin.ext h)
      (fun t ht => ⟨⟨t, lt_of_lt_of_le (Finset.mem_range.mp ht) hb⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩, rfl⟩)
  rw [hbij, Finset.card_range]

theorem conjShape_length (lam : List ℕ) : (conjShape lam).length = lam.headD 0 := by
  simp [conjShape]

private theorem conjShape_getElem {lam : List ℕ} {j : ℕ} (hj : j < (conjShape lam).length) :
    (conjShape lam)[j] = lam.countP (fun r => decide (j < r)) := by
  simp [conjShape]

theorem lt_conjShape_getD_iff {lam : List ℕ} (hpw : lam.Pairwise (fun a b => b ≤ a))
    {i j : ℕ} :
    i < (conjShape lam).getD j 0 ↔ ∃ hi : i < lam.length, j < lam[i] := by
  by_cases hj : j < lam.headD 0
  · have hj' : j < (conjShape lam).length := by
      rw [conjShape_length]
      exact hj
    have hget : (conjShape lam).getD j 0 =
        (Finset.univ.filter fun k : Fin lam.length => j < lam[k.val]).card := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some,
        conjShape_getElem hj', list_countP_eq_card_fin]
      exact congrArg Finset.card (Finset.ext fun k => by simp)
    rw [hget]
    constructor
    · intro hi
      have hle : (Finset.univ.filter fun k : Fin lam.length => j < lam[k.val]).card ≤ lam.length :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
      have hi_lt : i < lam.length := by omega
      refine ⟨hi_lt, ?_⟩
      by_contra hnot
      have hsub : (Finset.univ.filter fun k : Fin lam.length => j < lam[k.val]) ⊆
          Finset.univ.filter fun k : Fin lam.length => k.val < i := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        by_contra hge
        have hle_k := list_getElem_antitone_of_pairwise hpw (not_lt.mp hge) k.isLt
        omega
      have hcard_le := Finset.card_le_card hsub
      rw [card_fin_filter_lt (le_of_lt hi_lt)] at hcard_le
      omega
    · rintro ⟨hi, hji⟩
      have hsub : (Finset.univ.filter fun k : Fin lam.length => k.val < i + 1) ⊆
          Finset.univ.filter fun k : Fin lam.length => j < lam[k.val] := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        have hle := list_getElem_antitone_of_pairwise hpw (Nat.lt_succ_iff.mp hk) hi
        omega
      have hcard_le := Finset.card_le_card hsub
      rw [card_fin_filter_lt hi] at hcard_le
      omega
  · have hget : (conjShape lam).getD j 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (conjShape_length lam ▸ by omega)]
      rfl
    rw [hget]
    refine ⟨fun h => by omega, ?_⟩
    rintro ⟨hi, hji⟩
    have := list_getElem_le_headD hpw hi
    omega

private theorem lt_conjShape_of_lt_getElem {lam : List ℕ}
    (hpw : lam.Pairwise (fun a b => b ≤ a)) {i j : ℕ}
    (hi : i < lam.length) (hj : j < lam[i]) :
    ∃ hj' : j < (conjShape lam).length, i < (conjShape lam)[j]'hj' := by
  have hj' : j < (conjShape lam).length := by
    rw [conjShape_length]
    exact lt_of_lt_of_le hj (list_getElem_le_headD hpw hi)
  have hlt := (lt_conjShape_getD_iff hpw).mpr ⟨hi, hj⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some] at hlt
  exact ⟨hj', hlt⟩

private theorem lt_getElem_of_lt_conjShape {lam : List ℕ}
    (hpw : lam.Pairwise (fun a b => b ≤ a)) {i j : ℕ}
    (hj : j < (conjShape lam).length) (hi : i < (conjShape lam)[j]'hj) :
    ∃ hi' : i < lam.length, j < lam[i]'hi' := by
  refine (lt_conjShape_getD_iff hpw).mp ?_
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using hi

theorem list_sum_eq_sum_fin (l : List ℕ) :
    l.sum = ∑ i : Fin l.length, l[i.val] := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.sum_cons, ih]
    change a + ∑ i : Fin rest.length, rest[i.val] = ∑ i : Fin (rest.length + 1), (a :: rest)[i.val]
    rw [Fin.sum_univ_succ]
    rfl

private theorem list_sum_map_range (m : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).sum = ∑ j : Fin m, f j.val := by
  rw [Fin.sum_univ_eq_sum_range]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

/-- Conjugation maps `PartitionShape N` to `PartitionShape N` and is an involution. -/
theorem conjShape_mem_and_involutive {N : ℕ} (lam : PartitionShape N) :
    conjShape lam.val ∈ partitionShapes N ∧ conjShape (conjShape lam.val) = lam.val := by
  obtain ⟨hpw, hpos, hsum⟩ := mem_partitionShapes_iff.mp lam.property
  have hmem : conjShape lam.val ∈ partitionShapes N := by
    rw [mem_partitionShapes_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_iff_getElem]
      intro j₁ j₂ hj₁ hj₂ hlt
      rw [conjShape_getElem hj₁, conjShape_getElem hj₂, list_countP_eq_card_fin,
        list_countP_eq_card_fin]
      refine Finset.card_le_card fun k hk => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hk ⊢
      omega
    · intro x hx
      simp only [conjShape, List.mem_map, List.mem_range] at hx
      rcases hx with ⟨j, hj, rfl⟩
      cases hlam : lam.val with
      | nil => simp [hlam] at hj
      | cons a rest =>
        simp only [hlam, List.headD_cons] at hj
        rw [List.countP_cons]
        simp [hj]
    · calc
        (conjShape lam.val).sum =
            ∑ j : Fin (lam.val.headD 0),
              (Finset.univ.filter fun i : Fin lam.val.length => j.val < lam.val[i.val]).card := by
          rw [conjShape, list_sum_map_range]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [list_countP_eq_card_fin]
          exact congrArg Finset.card (Finset.ext fun i => by simp)
        _ = ∑ i : Fin lam.val.length,
              (Finset.univ.filter fun j : Fin (lam.val.headD 0) =>
                j.val < lam.val[i.val]).card := by
          simp only [Finset.card_filter]
          exact Finset.sum_comm
        _ = ∑ i : Fin lam.val.length, lam.val[i.val] :=
          Finset.sum_congr rfl fun i _ => card_fin_filter_lt (list_getElem_le_headD hpw i.isLt)
        _ = N := by rw [← list_sum_eq_sum_fin, hsum]
  refine ⟨hmem, ?_⟩
  have hhead_conj : (conjShape lam.val).headD 0 = lam.val.length := by
    cases hlam : lam.val with
    | nil => simp [conjShape]
    | cons a rest =>
      have ha : 1 ≤ a := hpos a (by simp [hlam])
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      simp only [conjShape, List.headD_cons, List.range_succ_eq_map, List.map_cons]
      refine List.countP_eq_length.mpr fun r hr => ?_
      have := hpos r (by simpa [hlam] using hr)
      simp only [decide_eq_true_eq]
      omega
  refine List.ext_getElem (by rw [conjShape_length, hhead_conj]) fun i hi1 hi2 => ?_
  rw [conjShape_getElem hi1, list_countP_eq_card_fin]
  have hbij : (Finset.univ.filter fun j : Fin (conjShape lam.val).length =>
        decide (i < (conjShape lam.val).get j) = true).card =
      (Finset.range lam.val[i]).card :=
    Finset.card_bij (fun j _ => j.val)
      (fun j hj => Finset.mem_range.mpr
        (lt_getElem_of_lt_conjShape hpw j.isLt
          (decide_eq_true_eq.mp (Finset.mem_filter.mp hj).right)).snd)
      (fun _ _ _ _ h => Fin.ext h)
      (fun t ht => by
        obtain ⟨ht_len, hi_lt⟩ := lt_conjShape_of_lt_getElem hpw hi2 (Finset.mem_range.mp ht)
        exact ⟨⟨t, ht_len⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hi_lt⟩, rfl⟩)
  rw [hbij, Finset.card_range]

/-- Young diagram cell `(i, j)` of a shape `lam`. -/
abbrev ShapeCell (lam : List ℕ) : Type :=
  Σ i : Fin lam.length, Fin (lam.get i)

/-- Semistandard Young tableau predicate: weakly increasing rows and strictly increasing columns. -/
@[expose] def isSSYT {lam : List ℕ} {n : ℕ} (T : ShapeCell lam → Fin n) : Prop :=
  (∀ (i : Fin lam.length) (c₁ c₂ : Fin (lam.get i)), c₁ ≤ c₂ → T ⟨i, c₁⟩ ≤ T ⟨i, c₂⟩) ∧
  (∀ (i₁ i₂ : Fin lam.length) (c₁ : Fin (lam.get i₁)) (c₂ : Fin (lam.get i₂)),
    i₁ < i₂ → c₁.val = c₂.val → T ⟨i₁, c₁⟩ < T ⟨i₂, c₂⟩)

instance instDecidablePredIsSSYT {lam : List ℕ} {n : ℕ} :
    DecidablePred (@isSSYT lam n) := fun T =>
  inferInstanceAs (Decidable
    ((∀ (i : Fin lam.length) (c₁ c₂ : Fin (lam.get i)), c₁ ≤ c₂ → T ⟨i, c₁⟩ ≤ T ⟨i, c₂⟩) ∧
     (∀ (i₁ i₂ : Fin lam.length) (c₁ : Fin (lam.get i₁)) (c₂ : Fin (lam.get i₂)),
      i₁ < i₂ → c₁.val = c₂.val → T ⟨i₁, c₁⟩ < T ⟨i₂, c₂⟩)))

/-- Finset of all semistandard Young tableaux of shape `lam` with entries in `Fin n`. -/
@[expose] def rskSsytFinset (lam : List ℕ) (n : ℕ) : Finset (ShapeCell lam → Fin n) :=
  Finset.univ.filter isSSYT

/-- Subtype of semistandard Young tableaux of shape `lam` with entries in `Fin n`. -/
abbrev SSYT (lam : List ℕ) (n : ℕ) : Type :=
  { T : ShapeCell lam → Fin n // T ∈ rskSsytFinset lam n }

/-- Content weight of an SSYT `T` at letter `a : Fin n`. -/
@[expose] def ssytCountWeight {lam : List ℕ} {n : ℕ}
    (T : ShapeCell lam → Fin n) (a : Fin n) : ℕ :=
  (Finset.univ.filter fun c : ShapeCell lam => T c = a).card

/-- Standard Young tableau predicate: bijective filling with strictly increasing rows & columns. -/
@[expose] def isSYT {lam : List ℕ} (T : ShapeCell lam → Fin lam.sum) : Prop :=
  Function.Bijective T ∧
  (∀ (i : Fin lam.length) (c₁ c₂ : Fin (lam.get i)), c₁ < c₂ → T ⟨i, c₁⟩ < T ⟨i, c₂⟩) ∧
  (∀ (i₁ i₂ : Fin lam.length) (c₁ : Fin (lam.get i₁)) (c₂ : Fin (lam.get i₂)),
    i₁ < i₂ → c₁.val = c₂.val → T ⟨i₁, c₁⟩ < T ⟨i₂, c₂⟩)

instance instDecidablePredIsSYT {lam : List ℕ} : DecidablePred (@isSYT lam) := fun T =>
  decidable_of_iff
    ((∀ c₁ c₂ : ShapeCell lam, T c₁ = T c₂ → c₁ = c₂) ∧
      (∀ k : Fin lam.sum, ∃ c : ShapeCell lam, T c = k) ∧
      (∀ (i : Fin lam.length) (c₁ c₂ : Fin (lam.get i)), c₁ < c₂ → T ⟨i, c₁⟩ < T ⟨i, c₂⟩) ∧
      (∀ (i₁ i₂ : Fin lam.length) (c₁ : Fin (lam.get i₁)) (c₂ : Fin (lam.get i₂)),
        i₁ < i₂ → c₁.val = c₂.val → T ⟨i₁, c₁⟩ < T ⟨i₂, c₂⟩))
    (by
      unfold isSYT Function.Bijective Function.Injective Function.Surjective
      tauto)

/-- Finset of all standard Young tableaux of shape `lam`. -/
@[expose] def sytFinset (lam : List ℕ) : Finset (ShapeCell lam → Fin lam.sum) :=
  Finset.univ.filter isSYT

/-- Subtype of standard Young tableaux of shape `lam`. -/
abbrev SYT (lam : List ℕ) : Type :=
  { T : ShapeCell lam → Fin lam.sum // T ∈ sytFinset lam }

/-! ### 2. Computable Schensted row bumping, unbumping, full RSK, & dual RSK -/

/-- Single-row Schensted bumping (`strict = true` bumps leftmost `y > x`; `strict = false` bumps
leftmost `y ≥ x`). -/
@[expose] def bumpRow {α : Type*} [LinearOrder α] (strict : Bool) (x : α) :
    List α → List α × Option α
  | [] => ([x], none)
  | y :: ys =>
    if (if strict then decide (x < y) else decide (x ≤ y)) then
      (x :: ys, some y)
    else
      let res := bumpRow strict x ys
      (y :: res.fst, res.snd)

/-- Single-row inverse Schensted unbumping (replaces rightmost `z < y` resp. `z ≤ y`). -/
@[expose] def unbumpRow {α : Type*} [LinearOrder α] (strict : Bool) (y : α) :
    List α → Option (List α × α)
  | [] => none
  | z :: zs =>
    match unbumpRow strict y zs with
    | some res => some (z :: res.fst, res.snd)
    | none =>
      if (if strict then decide (z < y) else decide (z ≤ y)) then
        some (y :: zs, z)
      else
        none

/-- Single RSK insertion step updating the `(P, Q)` list-tableau pair with `(q, p)`. -/
@[expose] def rskInsertStep {α β : Type*} [LinearOrder α] (strict : Bool) :
    List (List α) → List (List β) → β → α → List (List α) × List (List β)
  | [], _, q, p => ([[p]], [[q]])
  | rP :: restP, [], q, p =>
    let b := bumpRow strict p rP
    match b.snd with
    | none => (b.fst :: restP, [[q]])
    | some p' =>
      let recRes := rskInsertStep strict restP [] q p'
      (b.fst :: recRes.fst, [] :: recRes.snd)
  | rP :: restP, rQ :: restQ, q, p =>
    let b := bumpRow strict p rP
    match b.snd with
    | none => (b.fst :: restP, (rQ ++ [q]) :: restQ)
    | some p' =>
      let recRes := rskInsertStep strict restP restQ q p'
      (b.fst :: recRes.fst, rQ :: recRes.snd)

/-- Schensted insertion tableau `P(w)` of a word `w`. -/
@[expose] def schenstedP {α : Type*} [LinearOrder α] (w : List α) : List (List α) :=
  (w.foldl (fun (acc : List (List α) × List (List ℕ)) x =>
    rskInsertStep true acc.fst acc.snd 0 x) ([], [])).fst

/-- Row-major lexicographically sorted biword of a nonnegative integer matrix `A`. -/
@[expose] def matrixBiword {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) : List (Fin m × Fin n) :=
  (List.finRange m).flatMap fun i =>
    (List.finRange n).flatMap fun j => List.replicate (A i j) (i, j)

section RskEngine

/-- Row comparison relation (`≤` for standard RSK, `<` for dual RSK). -/
@[expose] def rowRel {α : Type*} [LinearOrder α] (strict : Bool) (a b : α) : Prop :=
  if strict then a ≤ b else a < b

/-- Column comparison relation (`<` for standard RSK, `≤` for dual RSK). -/
@[expose] def colRel {α : Type*} [LinearOrder α] (strict : Bool) (a b : α) : Prop :=
  if strict then a < b else a ≤ b

instance instDecidableRowRel {α : Type*} [LinearOrder α] (strict : Bool) (a b : α) :
    Decidable (rowRel strict a b) := by
  unfold rowRel; cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

instance instDecidableColRel {α : Type*} [LinearOrder α] (strict : Bool) (a b : α) :
    Decidable (colRel strict a b) := by
  unfold colRel; cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

private theorem decide_colRel_eq {α : Type*} [LinearOrder α] (strict : Bool) (a b : α) :
    (if strict then decide (a < b) else decide (a ≤ b)) = decide (colRel strict a b) := by
  cases strict <;> simp [colRel]

private theorem not_colRel_iff {α : Type*} [LinearOrder α] (strict : Bool) (a b : α) :
    ¬ colRel strict a b ↔ rowRel strict b a := by
  cases strict <;> simp [colRel, rowRel]

private theorem rowRel_trans {α : Type*} [LinearOrder α] {strict : Bool} {a b c : α}
    (h1 : rowRel strict a b) (h2 : rowRel strict b c) : rowRel strict a c := by
  cases strict <;> simp only [rowRel, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
  · exact lt_trans h1 h2
  · exact le_trans h1 h2

private theorem colRel_trans {α : Type*} [LinearOrder α] {strict : Bool} {a b c : α}
    (h1 : colRel strict a b) (h2 : colRel strict b c) : colRel strict a c := by
  cases strict <;> simp only [colRel, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
  · exact le_trans h1 h2
  · exact lt_trans h1 h2

private theorem colRel_of_rowRel_colRel {α : Type*} [LinearOrder α] {strict : Bool} {a b c : α}
    (h1 : rowRel strict a b) (h2 : colRel strict b c) : colRel strict a c := by
  cases strict <;> simp only [rowRel, colRel, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
  · exact le_of_lt (lt_of_lt_of_le h1 h2)
  · exact lt_of_le_of_lt h1 h2

private theorem colRel_of_colRel_rowRel {α : Type*} [LinearOrder α] {strict : Bool} {a b c : α}
    (h1 : colRel strict a b) (h2 : rowRel strict b c) : colRel strict a c := by
  cases strict <;> simp only [rowRel, colRel, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
  · exact le_of_lt (lt_of_le_of_lt h1 h2)
  · exact lt_of_lt_of_le h1 h2

private theorem le_of_colRel {α : Type*} [LinearOrder α] {strict : Bool} {a b : α}
    (h : colRel strict a b) : a ≤ b := by
  cases strict <;> simp only [colRel, Bool.false_eq_true, ↓reduceIte] at h
  · exact h
  · exact le_of_lt h

private theorem colRel_of_le {α : Type*} [LinearOrder α] {strict : Bool} {a' a b b' : α}
    (ha : a' ≤ a) (h : colRel strict a b) (hb : b ≤ b') : colRel strict a' b' := by
  cases strict <;> simp only [colRel, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · exact ha.trans (h.trans hb)
  · exact lt_of_le_of_lt ha (lt_of_lt_of_le h hb)

/-- Index at which `bumpRow strict x row` inserts or bumps `x`. -/
@[expose] def bumpIdx {α : Type*} [LinearOrder α] (strict : Bool) (x : α) : List α → ℕ
  | [] => 0
  | y :: ys => if colRel strict x y then 0 else 1 + bumpIdx strict x ys

private theorem bumpIdx_le_length {α : Type*} [LinearOrder α] (strict : Bool) (x : α)
    (row : List α) : bumpIdx strict x row ≤ row.length := by
  induction row with
  | nil => simp [bumpIdx]
  | cons y ys ih =>
    simp only [bumpIdx, List.length_cons]
    split_ifs <;> omega

private theorem bumpRow_fst_length {α : Type*} [LinearOrder α] (strict : Bool) (x : α)
    (row : List α) :
    (bumpRow strict x row).fst.length =
      if (bumpRow strict x row).snd.isNone then row.length + 1 else row.length := by
  induction row with
  | nil => rfl
  | cons y ys ih =>
    simp only [bumpRow, decide_colRel_eq]
    by_cases hxy : colRel strict x y
    · simp [hxy]
    · cases h : (bumpRow strict x ys).snd <;> simp [hxy, ih, h]

private theorem bumpRow_fst_getElem_bumpIdx {α : Type*} [LinearOrder α] (strict : Bool) (x : α)
    (row : List α) :
    ∃ h : bumpIdx strict x row < (bumpRow strict x row).fst.length,
      (bumpRow strict x row).fst[bumpIdx strict x row]'h = x := by
  induction row with
  | nil => exact ⟨by simp [bumpRow, bumpIdx], rfl⟩
  | cons y ys ih =>
    simp only [bumpRow, bumpIdx, decide_colRel_eq]
    by_cases hxy : colRel strict x y
    · exact ⟨by simp [hxy], by simp [hxy]⟩
    · obtain ⟨h, hget⟩ := ih
      refine ⟨?_, ?_⟩
      · simp only [hxy, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      · simp only [hxy, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_comm 1,
          List.getElem_cons_succ]
        exact hget

private theorem bumpRow_fst_getElem_ne {α : Type*} [LinearOrder α] (strict : Bool) (x : α)
    (row : List α) {c : ℕ} (hc : c < row.length) (hc' : c < (bumpRow strict x row).fst.length)
    (hne : c ≠ bumpIdx strict x row) :
    (bumpRow strict x row).fst[c]'hc' = row[c]'hc := by
  induction row generalizing c with
  | nil => simp at hc
  | cons y ys ih =>
    simp only [bumpRow, bumpIdx, decide_colRel_eq] at hc' hne ⊢
    by_cases hxy : colRel strict x y
    · simp only [hxy, decide_true, ↓reduceIte] at hc' hne ⊢
      cases c with
      | zero => exact absurd rfl hne
      | succ c' => rfl
    · simp only [hxy, decide_false, Bool.false_eq_true, ↓reduceIte] at hc' hne ⊢
      cases c with
      | zero => rfl
      | succ c' =>
        exact ih (Nat.lt_of_succ_lt_succ hc) (Nat.lt_of_succ_lt_succ hc') (by omega)

private theorem bumpRow_fst_getElem_le {α : Type*} [LinearOrder α] (strict : Bool) (x : α)
    (row : List α) {c : ℕ} (hc : c < row.length) (hc' : c < (bumpRow strict x row).fst.length) :
    (bumpRow strict x row).fst[c]'hc' ≤ row[c]'hc := by
  induction row generalizing c with
  | nil => simp at hc
  | cons y ys ih =>
    simp only [bumpRow, decide_colRel_eq] at hc' ⊢
    by_cases hxy : colRel strict x y
    · simp only [hxy, decide_true, ↓reduceIte] at hc' ⊢
      cases c with
      | zero => exact le_of_colRel hxy
      | succ c' => exact le_rfl
    · simp only [hxy, decide_false, Bool.false_eq_true, ↓reduceIte] at hc' ⊢
      cases c with
      | zero => exact le_rfl
      | succ c' => exact ih (Nat.lt_of_succ_lt_succ hc) (Nat.lt_of_succ_lt_succ hc')

theorem bumpRow_spec {α : Type*} [LinearOrder α] (strict : Bool) (x : α) (row : List α)
    (hrow : row.Pairwise (rowRel strict)) :
    let res := bumpRow strict x row
    res.fst.Pairwise (rowRel strict) ∧
    (∀ a : α, res.fst.count a +
      (match res.snd with | none => 0 | some y => if y = a then 1 else 0) =
      row.count a + (if x = a then 1 else 0)) ∧
    (match res.snd with
    | none =>
      res.fst = row ++ [x] ∧ bumpIdx strict x row = row.length ∧ ∀ z ∈ row, rowRel strict z x
    | some y =>
      ∃ pre suf : List α,
        row = pre ++ y :: suf ∧ res.fst = pre ++ x :: suf ∧
        pre.length = bumpIdx strict x row ∧
        colRel strict x y ∧
        (∀ z ∈ pre, rowRel strict z x) ∧
        (∀ w ∈ suf, rowRel strict y w)) := by
  induction row with
  | nil =>
    refine ⟨by simp [bumpRow], fun a => by by_cases h : x = a <;> simp [bumpRow, h], by
      simp [bumpRow, bumpIdx]⟩
  | cons y ys ih =>
    rw [List.pairwise_cons] at hrow
    obtain ⟨ih_pw, ih_cnt, ih_match⟩ := ih hrow.right
    simp only [bumpRow, decide_colRel_eq, bumpIdx]
    by_cases hxy : colRel strict x y
    · simp only [hxy, decide_true, ↓reduceIte]
      refine ⟨List.pairwise_cons.mpr ⟨fun z hz => ?_, hrow.right⟩, fun a => ?_,
        ⟨[], ys, rfl, rfl, rfl, trivial, fun _ h => by simp at h, hrow.left⟩⟩
      · have hyz := hrow.left z hz
        cases strict <;> simp only [rowRel, colRel, Bool.false_eq_true, ↓reduceIte] at hxy hyz ⊢
        · exact lt_of_le_of_lt hxy hyz
        · exact le_of_lt (lt_of_lt_of_le hxy hyz)
      · simp only [List.count_cons, beq_iff_eq]
        omega
    · simp only [hxy, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hyx : rowRel strict y x := (not_colRel_iff strict x y).mp hxy
      cases hrec : bumpRow strict x ys with
      | mk row' out =>
        rw [hrec] at ih_pw ih_cnt ih_match
        cases out with
        | none =>
          obtain ⟨rfl, hidx, hall⟩ := ih_match
          refine ⟨List.pairwise_cons.mpr ⟨fun z hz => ?_, ih_pw⟩, fun a => ?_,
            ⟨rfl, by simp [List.length_cons, hidx, Nat.add_comm], fun z hz => ?_⟩⟩
          · rcases List.mem_append.mp hz with hz1 | hz2
            · exact hrow.left z hz1
            · rw [List.mem_singleton.mp hz2]
              exact hyx
          · have hc := ih_cnt a
            simp only [List.count_cons] at hc ⊢
            omega
          · rcases List.mem_cons.mp hz with rfl | hz'
            · exact hyx
            · exact hall z hz'
        | some b =>
          obtain ⟨pre, suf, hys_eq, hrow'_eq, hpre_len, hxb, hpre_rel, hsuf_rel⟩ := ih_match
          refine ⟨List.pairwise_cons.mpr ⟨fun z hz => ?_, ih_pw⟩, fun a => ?_,
            ⟨y :: pre, suf, by simp [hys_eq], congrArg (y :: ·) hrow'_eq,
              by simp [hpre_len, Nat.add_comm], hxb, fun z hz => ?_, hsuf_rel⟩⟩
          · rw [hrow'_eq] at hz
            rcases List.mem_append.mp hz with hz1 | hz2
            · exact hrow.left z (hys_eq ▸ List.mem_append_left _ hz1)
            · rcases List.mem_cons.mp hz2 with rfl | hz3
              · exact hyx
              · exact hrow.left z (hys_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem b hz3))
          · have hc := ih_cnt a
            simp only [List.count_cons] at hc ⊢
            omega
          · rcases List.mem_cons.mp hz with rfl | hz'
            · exact hyx
            · exact hpre_rel z hz'

private theorem unbumpRow_eq_none_of_forall {α : Type*} [LinearOrder α] (strict : Bool) (y : α)
    (l : List α) (hl : ∀ w ∈ l, ¬ colRel strict w y) :
    unbumpRow strict y l = none := by
  induction l with
  | nil => rfl
  | cons z zs ih =>
    simp only [unbumpRow, decide_colRel_eq]
    rw [ih (fun w hw => hl w (List.mem_cons_of_mem z hw))]
    have hz : ¬ colRel strict z y := hl z List.mem_cons_self
    simp [hz]

private theorem unbumpRow_of_split {α : Type*} [LinearOrder α] (strict : Bool) (y x : α)
    (pre suf : List α) (hxy : colRel strict x y) (hsuf : ∀ w ∈ suf, rowRel strict y w) :
    unbumpRow strict y (pre ++ x :: suf) = some (pre ++ y :: suf, x) := by
  induction pre with
  | nil =>
    simp only [List.nil_append, unbumpRow, decide_colRel_eq]
    rw [unbumpRow_eq_none_of_forall strict y suf
      (fun w hw => (not_colRel_iff strict w y).mpr (hsuf w hw))]
    simp [hxy]
  | cons a rest ih =>
    simp only [List.cons_append, unbumpRow]
    rw [ih]

private theorem unbumpRow_bumpRow {α : Type*} [LinearOrder α] (strict : Bool) (x y : α)
    (row row' : List α) (hrow : row.Pairwise (rowRel strict))
    (hb : bumpRow strict x row = (row', some y)) :
    unbumpRow strict y row' = some (row, x) := by
  have hspec := (bumpRow_spec strict x row hrow).right.right
  rw [hb] at hspec
  obtain ⟨pre, suf, rfl, rfl, _, hxy, _, hsuf⟩ := hspec
  exact unbumpRow_of_split strict y x pre suf hxy hsuf

private theorem unbumpRow_spec {α : Type*} [LinearOrder α] (strict : Bool) (y : α) (row' : List α)
    (hrow' : row'.Pairwise (rowRel strict)) (hex : ∃ z ∈ row', colRel strict z y) :
    ∃ pre suf x,
      row' = pre ++ x :: suf ∧
      unbumpRow strict y row' = some (pre ++ y :: suf, x) ∧
      colRel strict x y ∧
      (∀ z ∈ pre, rowRel strict z x) ∧
      (∀ w ∈ suf, rowRel strict y w) ∧
      (pre ++ y :: suf).Pairwise (rowRel strict) ∧
      bumpRow strict x (pre ++ y :: suf) = (row', some y) := by
  induction row' with
  | nil =>
    rcases hex with ⟨_, h, _⟩
    simp at h
  | cons z zs ih =>
    rw [List.pairwise_cons] at hrow'
    by_cases hzs : ∃ w ∈ zs, colRel strict w y
    · obtain ⟨pre, suf, x, hzs_eq, hunb, hxy, hpre, hsuf, hpw_new, hbm⟩ := ih hrow'.right hzs
      have hzx : rowRel strict z x :=
        hrow'.left x (hzs_eq ▸ List.mem_append_right _ List.mem_cons_self)
      refine ⟨z :: pre, suf, x, by simp [hzs_eq], by simp [unbumpRow, hunb], hxy, fun a ha => ?_,
        hsuf, List.pairwise_cons.mpr ⟨fun a ha => ?_, hpw_new⟩, ?_⟩
      · rcases List.mem_cons.mp ha with rfl | ha'
        · exact hzx
        · exact hpre a ha'
      · rcases List.mem_append.mp ha with ha1 | ha2
        · exact hrow'.left a (hzs_eq ▸ List.mem_append_left _ ha1)
        · rcases List.mem_cons.mp ha2 with rfl | ha3
          · cases strict <;> simp only [rowRel, colRel, Bool.false_eq_true, ↓reduceIte] at hzx hxy ⊢
            · exact lt_of_lt_of_le hzx hxy
            · exact le_of_lt (lt_of_le_of_lt hzx hxy)
          · exact hrow'.left a (hzs_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem x ha3))
      · have hnot : ¬ colRel strict x z := (not_colRel_iff strict x z).mpr hzx
        simp only [List.cons_append, bumpRow, decide_colRel_eq, hnot, decide_false,
          Bool.false_eq_true, ↓reduceIte, hbm, hzs_eq]
    · have hz_col : colRel strict z y := by
        rcases hex with ⟨w, hw, hwy⟩
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hwy
        · exact absurd ⟨w, hw', hwy⟩ hzs
      have hsuf_not : ∀ w ∈ zs, ¬ colRel strict w y := fun w hw h => hzs ⟨w, hw, h⟩
      have hsuf_rel : ∀ w ∈ zs, rowRel strict y w :=
        fun w hw => (not_colRel_iff strict w y).mp (hsuf_not w hw)
      refine ⟨[], zs, z, rfl, ?_, hz_col, fun _ h => by simp at h, hsuf_rel,
        List.pairwise_cons.mpr ⟨hsuf_rel, hrow'.right⟩,
        by simp only [List.nil_append, bumpRow, decide_colRel_eq, hz_col, decide_true, ↓reduceIte]⟩
      unfold unbumpRow
      rw [unbumpRow_eq_none_of_forall strict y zs hsuf_not, decide_colRel_eq]
      simp [hz_col]

private theorem exists_colRel_of_unbumpRow_eq_some {α : Type*} [LinearOrder α] {strict : Bool}
    {y x : α} {row row' : List α} (hu : unbumpRow strict y row = some (row', x)) :
    ∃ z ∈ row, colRel strict z y := by
  by_contra hnot
  push Not at hnot
  rw [unbumpRow_eq_none_of_forall strict y row hnot] at hu
  cases hu

private theorem bumpRow_col_lt_of_rowRel {α : Type*} [LinearOrder α] (strict : Bool)
    (x₁ x₂ : α) (row : List α) (hrow : row.Pairwise (rowRel strict)) (h12 : rowRel strict x₁ x₂) :
    let r₁ := bumpRow strict x₁ row
    let r₂ := bumpRow strict x₂ r₁.fst
    bumpIdx strict x₁ row < bumpIdx strict x₂ r₁.fst ∧
    (r₁.snd = none → r₂.snd = none) ∧
    (∀ y₁ y₂, r₁.snd = some y₁ → r₂.snd = some y₂ → rowRel strict y₁ y₂) := by
  induction row with
  | nil =>
    have hnot : ¬ colRel strict x₂ x₁ := (not_colRel_iff strict x₂ x₁).mpr h12
    simp [bumpRow, bumpIdx, decide_colRel_eq, hnot]
  | cons y ys ih =>
    rw [List.pairwise_cons] at hrow
    simp only [bumpRow, bumpIdx, decide_colRel_eq]
    by_cases hx1y : colRel strict x₁ y
    · have hnot : ¬ colRel strict x₂ x₁ := (not_colRel_iff strict x₂ x₁).mpr h12
      simp only [hx1y, decide_true, ↓reduceIte, bumpRow, bumpIdx, decide_colRel_eq, hnot,
        decide_false, Bool.false_eq_true]
      refine ⟨by omega, (fun h => by cases h), fun y₁ y₂ h1 h2 => ?_⟩
      cases h1
      have hspec := (bumpRow_spec strict x₂ ys hrow.right).right.right
      rw [h2] at hspec
      obtain ⟨pre, suf, hys_eq, _, _, _, _, _⟩ := hspec
      exact hrow.left y₂ (hys_eq ▸ List.mem_append_right _ List.mem_cons_self)
    · have hyx2 : rowRel strict y x₂ := rowRel_trans ((not_colRel_iff strict x₁ y).mp hx1y) h12
      have hnot2 : ¬ colRel strict x₂ y := (not_colRel_iff strict x₂ y).mpr hyx2
      simp only [hx1y, decide_false, Bool.false_eq_true, ↓reduceIte, bumpRow, bumpIdx,
        decide_colRel_eq, hnot2]
      obtain ⟨hlt, hnone, hsome⟩ := ih hrow.right
      exact ⟨by omega, hnone, hsome⟩

private theorem unbumpRow_rowRel_of_rowRel {α : Type*} [LinearOrder α] (strict : Bool)
    (y₁ y₂ x₁ x₂ : α) (row' row₁ row₀ : List α)
    (hrow' : row'.Pairwise (rowRel strict))
    (h12 : rowRel strict y₁ y₂)
    (hu2 : unbumpRow strict y₂ row' = some (row₁, x₂))
    (hu1 : unbumpRow strict y₁ row₁ = some (row₀, x₁)) :
    rowRel strict x₁ x₂ := by
  obtain ⟨pre2, suf2, x2', _, hu2', _, hpre2, hsuf2, hpw1, _⟩ :=
    unbumpRow_spec strict y₂ row' hrow' (exists_colRel_of_unbumpRow_eq_some hu2)
  rw [hu2'] at hu2
  cases hu2
  obtain ⟨pre1, suf1, x1', hrow1_eq, hu1', hxy1, _, _, _, _⟩ :=
    unbumpRow_spec strict y₁ (pre2 ++ y₂ :: suf2) hpw1 (exists_colRel_of_unbumpRow_eq_some hu1)
  rw [hu1'] at hu1
  cases hu1
  have hlt_len : pre1.length < (pre2 ++ y₂ :: suf2).length := by
    rw [hrow1_eq]
    simp
  have hx1_eq : (pre2 ++ y₂ :: suf2)[pre1.length]'hlt_len = x₁ := by
    simp [hrow1_eq]
  have hlen_lt : pre1.length < pre2.length := by
    by_contra hge
    rw [List.getElem_append_right (not_lt.mp hge)] at hx1_eq
    have hx1_in : x₁ ∈ y₂ :: suf2 := hx1_eq ▸ List.getElem_mem _
    rcases List.mem_cons.mp hx1_in with rfl | hx1_suf
    · exact (not_colRel_iff strict x₁ y₁).mpr h12 hxy1
    · exact (not_colRel_iff strict x₁ y₁).mpr (rowRel_trans h12 (hsuf2 x₁ hx1_suf)) hxy1
  rw [List.getElem_append_left hlen_lt] at hx1_eq
  exact hpre2 x₁ (hx1_eq ▸ List.getElem_mem _)

/-- Weakly decreasing positive-part list predicate for Young shapes. -/
@[expose] def IsPartitionList (sh : List ℕ) : Prop :=
  sh.Pairwise (fun a b => b ≤ a) ∧ ∀ x ∈ sh, 1 ≤ x

/-- Row- and column-monotone list-of-lists Young tableau invariant. -/
@[expose] def ValidTab {α : Type*} [LinearOrder α] (strict : Bool) (P : List (List α)) : Prop :=
  IsPartitionList (P.map List.length) ∧
  (∀ r ∈ P, r.Pairwise (rowRel strict)) ∧
  ∀ (i : ℕ) (hi1 : i < P.length) (hi2 : i + 1 < P.length) (c : ℕ)
    (hc1 : c < P[i].length) (hc2 : c < P[i + 1].length),
    colRel strict P[i][c] P[i + 1][c]

private theorem validTab_nil {α : Type*} [LinearOrder α] (strict : Bool) :
    ValidTab strict ([] : List (List α)) :=
  ⟨⟨by simp, fun _ h => by simp at h⟩, fun _ h => by simp at h, fun _ h => by simp at h⟩

private theorem validTab_tail {α : Type*} [LinearOrder α] {strict : Bool} {rP : List α}
    {restP : List (List α)} (h : ValidTab strict (rP :: restP)) : ValidTab strict restP := by
  obtain ⟨⟨hpw, hpos⟩, hrows, hcols⟩ := h
  refine ⟨⟨(List.pairwise_cons.mp hpw).right, fun x hx => hpos x (List.mem_cons_of_mem _ hx)⟩,
    fun r hr => hrows r (List.mem_cons_of_mem _ hr), fun i hi1 hi2 c hc1 hc2 => ?_⟩
  exact hcols (i + 1) (Nat.succ_lt_succ hi1) (Nat.succ_lt_succ hi2) c hc1 hc2

private theorem validTab_cons {α : Type*} [LinearOrder α] {strict : Bool}
    {r0 : List α} {rest : List (List α)}
    (hrest : ValidTab strict rest) (hpos : 1 ≤ r0.length) (hr0 : r0.Pairwise (rowRel strict))
    (hlen : ∀ h : 0 < rest.length, (rest[0]'h).length ≤ r0.length)
    (hcol : ∀ (h : 0 < rest.length) (c : ℕ) (hc1 : c < r0.length) (hc2 : c < (rest[0]'h).length),
      colRel strict (r0[c]'hc1) ((rest[0]'h)[c]'hc2)) :
    ValidTab strict (r0 :: rest) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [List.map_cons, List.pairwise_cons]
    refine ⟨fun l hl => ?_, hrest.left.left⟩
    cases rest with
    | nil => simp at hl
    | cons r1 rest1 =>
      have h0 := hlen (by simp)
      simp only [List.getElem_cons_zero] at h0
      rcases List.mem_cons.mp hl with rfl | hl'
      · exact h0
      · exact ((List.pairwise_cons.mp hrest.left.left).left l hl').trans h0
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hpos
    · exact hrest.left.right x hx'
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hr0
    · exact hrest.right.left r hr'
  · intro i hi1 hi2 c hc1 hc2
    cases i with
    | zero => exact hcol (Nat.lt_of_succ_lt_succ hi2) c hc1 hc2
    | succ i' =>
      exact hrest.right.right i' (Nat.lt_of_succ_lt_succ hi1)
        (Nat.lt_of_succ_lt_succ hi2) c hc1 hc2

private theorem validTab_row_len_ge {α : Type*} [LinearOrder α] {strict : Bool}
    {P : List (List α)} (h : ValidTab strict P) {i j : ℕ} (hij : i ≤ j) (hj : j < P.length) :
    P[j].length ≤ P[i].length := by
  have := list_getElem_antitone_of_pairwise h.left.left hij (by simp [hj])
  simpa using this

private theorem validTab_tail_eq_nil_of_corner {α : Type*} [LinearOrder α] {strict : Bool}
    {r0 : List α} {rest : List (List α)} (hP : ValidTab strict (r0 :: rest))
    (hlen : r0.length ≤ 1)
    (hcorn : 0 + 1 = (r0 :: rest).length ∨
      ∀ h : 0 + 1 < (r0 :: rest).length, (r0 :: rest)[1].length < r0.length) :
    rest = [] := by
  cases rest with
  | nil => rfl
  | cons r1 rest1 =>
    rcases hcorn with h1 | h2
    · simp at h1
    · have hlt := h2 (by simp)
      have hr1_pos : 1 ≤ r1.length := hP.left.right r1.length (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
      omega

/-- Row-insertion of an element into the `P`-tableau (list-of-lists form). -/
@[expose] def insertP {α : Type*} [LinearOrder α] (strict : Bool) :
    List (List α) → α → List (List α)
  | [], p => [[p]]
  | rP :: restP, p =>
    let b := bumpRow strict p rP
    match b.snd with
    | none => b.fst :: restP
    | some p' => b.fst :: insertP strict restP p'

/-- New cell coordinates `(row, col)` created by `insertP strict P p`. -/
@[expose] def insertPos {α : Type*} [LinearOrder α] (strict : Bool) :
    List (List α) → α → ℕ × ℕ
  | [], _ => (0, 0)
  | rP :: restP, p =>
    match (bumpRow strict p rP).snd with
    | none => (0, rP.length)
    | some p' =>
      let pos := insertPos strict restP p'
      (pos.fst + 1, pos.snd)

private def appendAtRow {β : Type*} : ℕ → β → List (List β) → List (List β)
  | 0, q, [] => [[q]]
  | 0, q, r :: rest => (r ++ [q]) :: rest
  | k + 1, q, [] => [] :: appendAtRow k q []
  | k + 1, q, r :: rest => r :: appendAtRow k q rest

theorem rskInsertStep_fst {α β : Type*} [LinearOrder α] (strict : Bool)
    (P : List (List α)) (Q : List (List β)) (q : β) (p : α) :
    (rskInsertStep strict P Q q p).fst = insertP strict P p := by
  induction P generalizing Q p with
  | nil => rfl
  | cons rP restP ih =>
    cases Q with
    | nil =>
      simp only [rskInsertStep, insertP]
      cases hb : (bumpRow strict p rP).snd with
      | none => rfl
      | some p' => simp [ih [] p']
    | cons rQ restQ =>
      simp only [rskInsertStep, insertP]
      cases hb : (bumpRow strict p rP).snd with
      | none => rfl
      | some p' => simp [ih restQ p']

private theorem rskInsertStep_eq {α β : Type*} [LinearOrder α] (strict : Bool)
    (P : List (List α)) (Q : List (List β)) (hlen : Q.length = P.length) (q : β) (p : α) :
    rskInsertStep strict P Q q p =
      (insertP strict P p, appendAtRow (insertPos strict P p).fst q Q) := by
  induction P generalizing Q p with
  | nil =>
    cases Q with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons rP restP ih =>
    cases Q with
    | nil => simp at hlen
    | cons rQ restQ =>
      have hlen' : restQ.length = restP.length := Nat.succ.inj hlen
      simp only [rskInsertStep, insertP, insertPos]
      cases hb : (bumpRow strict p rP).snd with
      | none => rfl
      | some p' =>
        simp only [ih restQ hlen' p', appendAtRow]

private theorem bumpIdx_le_of_colRel {α : Type*} [LinearOrder α] {strict : Bool}
    {x : α} {row : List α} {c : ℕ} (hc : c < row.length) (hrel : colRel strict x row[c]) :
    bumpIdx strict x row ≤ c := by
  induction row generalizing c with
  | nil => simp at hc
  | cons y ys ih =>
    simp only [bumpIdx]
    by_cases hxy : colRel strict x y
    · simp [hxy]
    · simp only [hxy, ↓reduceIte]
      cases c with
      | zero => exact absurd hrel hxy
      | succ c' =>
        have hlt := ih (Nat.lt_of_succ_lt_succ hc) hrel
        omega

private theorem list_getElem_split_eq {α : Type*} {row pre suf : List α} {x : α}
    (h : row = pre ++ x :: suf) {c : ℕ} (hc : c < row.length) (hcp : c = pre.length) :
    row[c]'hc = x := by
  subst h hcp
  simp

private theorem list_getElem_split_ne {α : Type*} {row row' pre suf : List α} {x y : α}
    (h1 : row = pre ++ y :: suf) (h2 : row' = pre ++ x :: suf)
    {c : ℕ} (hc : c < row.length) (hc' : c < row'.length) (hne : c ≠ pre.length) :
    row'[c]'hc' = row[c]'hc := by
  subst h1 h2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp [List.getElem_append_left hlt]
  · have hge : pre.length ≤ c := le_of_lt hgt
    rw [List.getElem_append_right hge, List.getElem_append_right hge]
    obtain ⟨d, hd⟩ : ∃ d, c - pre.length = d + 1 := ⟨c - pre.length - 1, by omega⟩
    simp [hd]

private theorem insertP_head_spec {α : Type*} [LinearOrder α] (strict : Bool)
    (P : List (List α)) (p : α) (hP : ValidTab strict P) :
    match P with
    | [] => insertP strict [] p = [[p]] ∧ insertPos strict [] p = (0, 0)
    | rP :: restP =>
      (insertPos strict (rP :: restP) p).snd ≤ bumpIdx strict p rP ∧
      (insertP strict (rP :: restP) p).headD [] = (bumpRow strict p rP).fst ∧
      ValidTab strict (insertP strict (rP :: restP) p) ∧
      (∀ hlt : (insertPos strict (rP :: restP) p).fst < (rP :: restP).length,
        (insertPos strict (rP :: restP) p).snd =
          ((rP :: restP)[(insertPos strict (rP :: restP) p).fst]'hlt).length ∧
        (insertP strict (rP :: restP) p).map List.length =
          ((rP :: restP).map List.length).set (insertPos strict (rP :: restP) p).fst
            ((insertPos strict (rP :: restP) p).snd + 1)) ∧
      ((insertPos strict (rP :: restP) p).fst = (rP :: restP).length →
        (insertPos strict (rP :: restP) p).snd = 0 ∧
        (insertP strict (rP :: restP) p).map List.length =
          (rP :: restP).map List.length ++ [1]) ∧
      (insertPos strict (rP :: restP) p).fst ≤ (rP :: restP).length ∧
      (∀ a : α, ((insertP strict (rP :: restP) p).map (·.count a)).sum =
        ((rP :: restP).map (·.count a)).sum + (if p = a then 1 else 0)) := by
  induction P generalizing p with
  | nil => exact ⟨rfl, rfl⟩
  | cons rP restP ih =>
    have hrP_pw : rP.Pairwise (rowRel strict) := hP.right.left rP List.mem_cons_self
    have hrP_pos : 1 ≤ rP.length := hP.left.right rP.length (by simp)
    have hrestP : ValidTab strict restP := validTab_tail hP
    obtain ⟨hb_pw, hb_cnt, hb_match⟩ := bumpRow_spec strict p rP hrP_pw
    cases hbm : bumpRow strict p rP with
    | mk rP' out =>
      rw [hbm] at hb_pw hb_cnt hb_match
      dsimp only at hb_pw hb_cnt hb_match
      cases out with
      | none =>
        obtain ⟨hrP'_eq, hidx, _⟩ := hb_match
        simp only [insertP, insertPos, hbm]
        refine ⟨by omega, rfl, ?_, fun _ => ⟨rfl, by simp [hrP'_eq]⟩, fun h => by simp at h,
          by simp, fun a => ?_⟩
        · refine validTab_cons hrestP (by simp [hrP'_eq]) hb_pw (fun h0 => ?_)
            (fun h0 c hc1 hc2 => ?_)
          · have hle := validTab_row_len_ge hP (Nat.zero_le 1) (Nat.succ_lt_succ h0)
            rw [hrP'_eq, List.length_append, List.length_singleton]
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hle
            omega
          · have hclt : c < rP.length := lt_of_lt_of_le hc2
              (by simpa using validTab_row_len_ge hP (Nat.zero_le 1) (Nat.succ_lt_succ h0))
            have h01 := hP.right.right 0 (by simp) (Nat.succ_lt_succ h0) c hclt hc2
            simpa only [hrP'_eq, List.getElem_append_left hclt, List.getElem_cons_zero,
              List.getElem_cons_succ] using h01
        · have hc := hb_cnt a
          simp only [List.map_cons, List.sum_cons] at hc ⊢
          omega
      | some p' =>
        obtain ⟨pre, suf, hrP_eq, hrP'_eq, hpre_len, hpp', hpre_rel, _⟩ := hb_match
        have hrP'_len : rP'.length = rP.length := by simp [hrP_eq, hrP'_eq]
        have hidx_lt : bumpIdx strict p rP < rP.length := by
          rw [← hpre_len, hrP_eq]
          simp
        have hrP_at : rP[bumpIdx strict p rP]'hidx_lt = p' :=
          list_getElem_split_eq hrP_eq hidx_lt hpre_len.symm
        have hcol_at_p' : ∀ (c : ℕ) (hc1 : c < rP'.length),
            c ≤ bumpIdx strict p rP → colRel strict (rP'[c]'hc1) p' := by
          intro c hc1 hle
          rcases eq_or_lt_of_le hle with rfl | hlt
          · have hget : rP'[bumpIdx strict p rP]'hc1 = p :=
              list_getElem_split_eq hrP'_eq hc1 hpre_len.symm
            simpa [hget] using hpp'
          · have hget : rP'[c]'hc1 = pre[c]'(by omega) := by
              simp [hrP'_eq, List.getElem_append_left (by omega : c < pre.length)]
            rw [hget]
            exact colRel_of_rowRel_colRel (hpre_rel _ (List.getElem_mem _)) hpp'
        simp only [insertP, insertPos, hbm]
        cases restP with
        | nil =>
          refine ⟨by simp [insertPos], rfl, ?_, fun h => by simp [insertPos] at h,
            fun _ => by simp [insertP, insertPos, hrP'_len], by simp [insertPos], fun a => ?_⟩
          · refine validTab_cons (validTab_cons (validTab_nil strict) (by simp) (by simp)
                (fun h => by simp at h) (fun h => by simp at h))
              (by omega) hb_pw (fun _ => hrP'_len ▸ hrP_pos) (fun _ c hc1 hc2 => ?_)
            have hc0 : c = 0 := by
              simp only [insertP, List.getElem_cons_zero, List.length_singleton] at hc2
              omega
            subst hc0
            exact hcol_at_p' 0 hc1 (Nat.zero_le _)
          · have hc := hb_cnt a
            simp only [insertP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              List.count_singleton, beq_iff_eq] at hc ⊢
            split_ifs at hc ⊢ <;> omega
        | cons r1 rest1 =>
          obtain ⟨hih_col, hih_head, hih_val, hih_lt, hih_eq, hih_le, hih_cnt⟩ := ih p' hrestP
          have hb1_le : bumpIdx strict p' r1 ≤ bumpIdx strict p rP := by
            by_cases hlen1 : bumpIdx strict p rP < r1.length
            · have hcol01 := hP.right.right 0 (by simp) (by simp) (bumpIdx strict p rP) hidx_lt
                hlen1
              exact bumpIdx_le_of_colRel hlen1 (by simpa [hrP_at] using hcol01)
            · exact (bumpIdx_le_length strict p' r1).trans (not_lt.mp hlen1)
          have h0_eq : ∀ h0 : 0 < (insertP strict (r1 :: rest1) p').length,
              (insertP strict (r1 :: rest1) p')[0]'h0 = (bumpRow strict p' r1).fst := fun h0 => by
            have hget_hd : ∀ (L : List (List α)) (h : 0 < L.length), L[0]'h = L.headD [] :=
              fun L h => by cases L with | nil => simp at h | cons _ _ => rfl
            exact (hget_hd _ h0).trans hih_head
          have hbm1_len := bumpRow_fst_length strict p' r1
          refine ⟨hih_col.trans hb1_le, rfl, ?_, fun hlt => ?_, fun heq => ?_,
            Nat.succ_le_succ hih_le, fun a => ?_⟩
          · refine validTab_cons hih_val (by omega) hb_pw (fun h0 => ?_) (fun h0 c hc1 hc2 => ?_)
            · rw [h0_eq h0, hbm1_len, hrP'_len]
              cases hbm1 : (bumpRow strict p' r1).snd with
              | none =>
                have hspec1 := (bumpRow_spec strict p' r1 (hP.right.left r1 (by simp))).right.right
                rw [hbm1] at hspec1
                have hidx1 : bumpIdx strict p' r1 = r1.length := hspec1.right.left
                simp only [Option.isNone_none, ↓reduceIte]
                omega
              | some _ =>
                have hle01 := validTab_row_len_ge hP (Nat.zero_le 1) (by simp)
                simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hle01
                simpa using hle01
            · have hc2' : c < (bumpRow strict p' r1).fst.length := h0_eq h0 ▸ hc2
              have hget2 : ((insertP strict (r1 :: rest1) p')[0]'h0)[c]'hc2 =
                  (bumpRow strict p' r1).fst[c]'hc2' := by
                simp only [h0_eq h0]
              rw [hget2]
              by_cases hceq : c = bumpIdx strict p' r1
              · obtain ⟨hb1_lt, hb1_get⟩ := bumpRow_fst_getElem_bumpIdx strict p' r1
                have hval : (bumpRow strict p' r1).fst[c]'hc2' = p' := by
                  subst hceq
                  exact hb1_get
                rw [hval]
                exact hcol_at_p' c hc1 (hceq ▸ hb1_le)
              · have hc_r1 : c < r1.length := by
                  cases hbm1 : (bumpRow strict p' r1).snd with
                  | none =>
                    have hspec1 :=
                      (bumpRow_spec strict p' r1 (hP.right.left r1 (by simp))).right.right
                    rw [hbm1] at hspec1
                    have hidx1 : bumpIdx strict p' r1 = r1.length := hspec1.right.left
                    rw [hbm1_len, hbm1] at hc2'
                    simp only [Option.isNone_none, ↓reduceIte] at hc2'
                    omega
                  | some _ =>
                    rw [hbm1_len, hbm1] at hc2'
                    simpa using hc2'
                rw [bumpRow_fst_getElem_ne strict p' r1 hc_r1 hc2' hceq]
                have hc1' : c < rP.length := hrP'_len ▸ hc1
                have hle_rP : rP'[c]'hc1 ≤ rP[c]'hc1' := by
                  have hbm_le := bumpRow_fst_getElem_le strict p rP hc1' (by simpa [hbm] using hc1)
                  simpa [hbm] using hbm_le
                exact colRel_of_le hle_rP (hP.right.right 0 (by simp) (by simp) c hc1' hc_r1) le_rfl
          · obtain ⟨h1, h2⟩ := hih_lt (Nat.lt_of_succ_lt_succ hlt)
            exact ⟨h1, by simp only [List.map_cons, List.set_cons_succ, hrP'_len, h2]⟩
          · obtain ⟨h1, h2⟩ := hih_eq (Nat.succ.inj heq)
            exact ⟨h1, by simp only [List.map_cons, List.cons_append, hrP'_len, h2]⟩
          · have hc := hb_cnt a
            have hihc := hih_cnt a
            simp only [List.map_cons, List.sum_cons] at hc hihc ⊢
            omega

theorem insertP_spec {α : Type*} [LinearOrder α] (strict : Bool)
    (P : List (List α)) (p : α) (hP : ValidTab strict P) :
    ValidTab strict (insertP strict P p) ∧
    (insertPos strict P p).fst ≤ P.length ∧
    (∀ hlt : (insertPos strict P p).fst < P.length,
      (insertPos strict P p).snd = (P[(insertPos strict P p).fst]'hlt).length ∧
      (insertP strict P p).map List.length =
        (P.map List.length).set (insertPos strict P p).fst ((insertPos strict P p).snd + 1)) ∧
    ((insertPos strict P p).fst = P.length →
      (insertPos strict P p).snd = 0 ∧
      (insertP strict P p).map List.length = P.map List.length ++ [1]) ∧
    (∀ a : α, ((insertP strict P p).map (·.count a)).sum =
      (P.map (·.count a)).sum + (if p = a then 1 else 0)) := by
  have h := insertP_head_spec strict P p hP
  cases P with
  | nil =>
    refine ⟨validTab_cons (validTab_nil strict) (by simp) (by simp)
        (fun h => by simp at h) (fun h => by simp at h),
      by simp [insertPos], fun h => by simp [insertPos] at h,
      fun _ => by simp [insertP, insertPos],
      fun a => by by_cases ha : p = a <;> simp [insertP, ha]⟩
  | cons rP restP =>
    obtain ⟨_, _, hval, hlt, heq, hle, hcnt⟩ := h
    exact ⟨hval, hle, hlt, heq, hcnt⟩

/-- Horizontal row-bumping comparison: inserting `p₁` then `p₂` with `rowRel strict p₁ p₂`
creates the second new box weakly above and strictly to the right of the first. -/
theorem insertPos_path_comparison {α : Type*} [LinearOrder α] (strict : Bool)
    (P : List (List α)) (p₁ p₂ : α) (hP : ValidTab strict P) (h12 : rowRel strict p₁ p₂) :
    let pos₁ := insertPos strict P p₁
    let pos₂ := insertPos strict (insertP strict P p₁) p₂
    pos₂.fst ≤ pos₁.fst ∧ pos₁.snd < pos₂.snd := by
  induction P generalizing p₁ p₂ with
  | nil =>
    have hnot : ¬ colRel strict p₂ p₁ := (not_colRel_iff strict p₂ p₁).mpr h12
    simp [insertP, insertPos, bumpRow, decide_colRel_eq, hnot]
  | cons rP restP ih =>
    have hrP_pw : rP.Pairwise (rowRel strict) := hP.right.left rP List.mem_cons_self
    have hrestP : ValidTab strict restP := validTab_tail hP
    obtain ⟨hcol_lt, hnone, hsome⟩ := bumpRow_col_lt_of_rowRel strict p₁ p₂ rP hrP_pw h12
    have hspec1 := bumpRow_spec strict p₁ rP hrP_pw
    cases hbm1 : bumpRow strict p₁ rP with
    | mk rP₁ out₁ =>
      rw [hbm1] at hnone hsome hspec1
      dsimp only at hnone hsome hspec1
      cases out₁ with
      | none =>
        have hnone2 : (bumpRow strict p₂ rP₁).snd = none := hnone rfl
        have hrP1_eq : rP₁ = rP ++ [p₁] := hspec1.right.right.left
        rw [hrP1_eq] at hnone2
        simp only [insertP, insertPos, hbm1, hrP1_eq, hnone2, List.length_append,
          List.length_singleton]
        exact ⟨le_rfl, by omega⟩
      | some y₁ =>
        obtain ⟨pre, suf, hrP_eq, hrP1_eq, hpre_len, _, _, _⟩ := hspec1.right.right
        have hrP1_len : rP₁.length = rP.length := by simp [hrP_eq, hrP1_eq]
        have hidx1_lt : bumpIdx strict p₁ rP < rP.length := by
          rw [← hpre_len, hrP_eq]
          simp
        simp only [insertP, insertPos, hbm1]
        cases hbm2 : bumpRow strict p₂ rP₁ with
        | mk rP₂ out₂ =>
          cases out₂ with
          | none =>
            have hcol1_le : (insertPos strict restP y₁).snd ≤ bumpIdx strict p₁ rP := by
              have hh := (insertP_head_spec strict (rP :: restP) p₁ hP).left
              simpa [insertPos, hbm1] using hh
            dsimp only
            exact ⟨Nat.zero_le _, by omega⟩
          | some y₂ =>
            have hy12 : rowRel strict y₁ y₂ := hsome y₁ y₂ rfl (congrArg Prod.snd hbm2)
            obtain ⟨hr_le, hc_lt⟩ := ih y₁ y₂ hrestP hy12
            exact ⟨Nat.succ_le_succ hr_le, hc_lt⟩

private theorem colRel_of_bumpRow_eq_some {α : Type*} [LinearOrder α] {strict : Bool}
    {x y : α} {row : List α} (h : (bumpRow strict x row).snd = some y) :
    colRel strict x y := by
  induction row with
  | nil => simp [bumpRow] at h
  | cons z zs ih =>
    simp only [bumpRow, decide_colRel_eq] at h
    split_ifs at h with hxz
    · exact Option.some.inj h ▸ of_decide_eq_true hxz
    · exact ih h

private theorem bumpRow_some_of_colRel {α : Type*} [LinearOrder α] (strict : Bool)
    (x₁ x₂ : α) (row : List α) (h21 : colRel strict x₂ x₁) :
    let r₁ := bumpRow strict x₁ row
    ∃ y₂, (bumpRow strict x₂ r₁.fst).snd = some y₂ ∧
      (∀ y₁, r₁.snd = some y₁ → colRel strict y₂ y₁) := by
  induction row with
  | nil =>
    exact ⟨x₁, by simp [bumpRow, decide_colRel_eq, h21], fun _ h => by simp [bumpRow] at h⟩
  | cons y ys ih =>
    simp only [bumpRow, decide_colRel_eq]
    by_cases hx1y : colRel strict x₁ y
    · refine ⟨x₁, by simp [bumpRow, decide_colRel_eq, hx1y, h21], fun y₁ h => ?_⟩
      simp only [hx1y, decide_true, ↓reduceIte, Option.some.injEq] at h
      exact h ▸ hx1y
    · simp only [hx1y, decide_false, Bool.false_eq_true, ↓reduceIte, bumpRow, decide_colRel_eq]
      by_cases hx2y : colRel strict x₂ y
      · exact ⟨y, by simp [hx2y], fun y₁ h =>
          colRel_of_rowRel_colRel ((not_colRel_iff strict x₁ y).mp hx1y)
            (colRel_of_bumpRow_eq_some h)⟩
      · simpa [hx2y] using ih

/-- Vertical row-bumping comparison: inserting `p₁` then `p₂` with `colRel strict p₂ p₁`
creates the second new box strictly below and weakly to the left of the first. -/
theorem insertPos_colRel_comparison {α : Type*} [LinearOrder α] (strict : Bool)
    (P : List (List α)) (p₁ p₂ : α) (hP : ValidTab strict P) (h21 : colRel strict p₂ p₁) :
    let pos₁ := insertPos strict P p₁
    let pos₂ := insertPos strict (insertP strict P p₁) p₂
    pos₁.fst < pos₂.fst ∧ pos₂.snd ≤ pos₁.snd := by
  induction P generalizing p₁ p₂ with
  | nil =>
    simp [insertP, insertPos, bumpRow, decide_colRel_eq, h21]
  | cons rP restP ih =>
    have hrestP : ValidTab strict restP := validTab_tail hP
    obtain ⟨y₂, hy₂, hsome⟩ := bumpRow_some_of_colRel strict p₁ p₂ rP h21
    cases hbm1 : bumpRow strict p₁ rP with
    | mk rP₁ out₁ =>
      rw [hbm1] at hy₂ hsome
      dsimp only at hy₂ hsome
      cases out₁ with
      | none =>
        simp only [insertP, insertPos, hbm1, hy₂]
        refine ⟨Nat.zero_lt_succ _, ?_⟩
        cases restP with
        | nil => exact Nat.zero_le _
        | cons r1 rest1 =>
          have hcol_le := (insertP_head_spec strict (r1 :: rest1) y₂ hrestP).left
          have hlen_le := validTab_row_len_ge hP (Nat.zero_le 1) (by simp)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlen_le
          exact hcol_le.trans ((bumpIdx_le_length strict y₂ r1).trans hlen_le)
      | some y₁ =>
        simp only [insertP, insertPos, hbm1, hy₂]
        obtain ⟨hr_lt, hc_le⟩ := ih y₁ y₂ hrestP (hsome y₁ rfl)
        exact ⟨Nat.succ_lt_succ hr_lt, hc_le⟩

/-! #### Q-tableau insertion, unbumping, and biword ↔ list-tableau bijection -/

private def QMaxColLt {β : Type*} [LinearOrder β] (Q : List (List β)) (q : β) (cNew : ℕ) : Prop :=
  (∀ r ∈ Q, ∀ x ∈ r, x ≤ q) ∧
  ∀ (i : ℕ) (hi : i < Q.length) (c : ℕ) (hc : c < Q[i].length), Q[i][c] = q → c < cNew

private theorem appendAtRow_map_length {β : Type*} (r : ℕ) (q : β) (Q : List (List β))
    (hr : r ≤ Q.length) :
    (appendAtRow r q Q).map List.length =
      if h : r < Q.length then (Q.map List.length).set r (Q[r].length + 1)
      else Q.map List.length ++ [1] := by
  induction Q generalizing r with
  | nil =>
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
    subst hr0
    simp [appendAtRow]
  | cons rQ restQ ih =>
    cases r with
    | zero => simp [appendAtRow]
    | succ r' =>
      simp only [appendAtRow, List.map_cons, ih r' (Nat.le_of_succ_le_succ hr)]
      by_cases hlt : r' < restQ.length <;> simp [hlt]

private theorem appendAtRow_length {β : Type*} (r : ℕ) (q : β) (Q : List (List β))
    (hr : r ≤ Q.length) :
    (appendAtRow r q Q).length = if r < Q.length then Q.length else Q.length + 1 := by
  have h := congrArg List.length (appendAtRow_map_length r q Q hr)
  simp only [List.length_map] at h
  split_ifs at h ⊢ <;> simp at h <;> omega

private theorem appendAtRow_count {β : Type*} [DecidableEq β] (r : ℕ) (q : β) (Q : List (List β))
    (hr : r ≤ Q.length) (a : β) :
    ((appendAtRow r q Q).map (·.count a)).sum =
      (Q.map (·.count a)).sum + (if q = a then 1 else 0) := by
  induction Q generalizing r with
  | nil =>
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
    subst hr0
    by_cases h : q = a <;> simp [appendAtRow, h]
  | cons rQ restQ ih =>
    cases r with
    | zero =>
      simp only [appendAtRow, List.map_cons, List.sum_cons, List.count_append,
        List.count_singleton, beq_iff_eq]
      split_ifs <;> omega
    | succ r' =>
      simp only [appendAtRow, List.map_cons, List.sum_cons, ih r' (Nat.le_of_succ_le_succ hr)]
      omega

private theorem appendAtRow_getElem_of_ne {β : Type*} (r : ℕ) (q : β) (Q : List (List β))
    (hr : r ≤ Q.length) {i : ℕ} (hi : i < Q.length) (hne : i ≠ r) :
    (appendAtRow r q Q)[i]'(by rw [appendAtRow_length r q Q hr]; split_ifs <;> omega) = Q[i] := by
  induction Q generalizing r i with
  | nil => simp at hi
  | cons rQ restQ ih =>
    cases r with
    | zero =>
      cases i with
      | zero => exact absurd rfl hne
      | succ i' => rfl
    | succ r' =>
      cases i with
      | zero => rfl
      | succ i' =>
        exact ih r' (Nat.le_of_succ_le_succ hr) (Nat.lt_of_succ_lt_succ hi)
          (fun h => hne (congrArg Nat.succ h))

private theorem appendAtRow_getElem_eq_lt {β : Type*} (r : ℕ) (q : β) (Q : List (List β))
    (hr : r < Q.length) :
    (appendAtRow r q Q)[r]'(by
      rw [appendAtRow_length r q Q (le_of_lt hr), ite_eq_left hr]
      exact hr) = Q[r] ++ [q] := by
  induction Q generalizing r with
  | nil => simp at hr
  | cons rQ restQ ih =>
    cases r with
    | zero => rfl
    | succ r' => exact ih r' (Nat.lt_of_succ_lt_succ hr)

private theorem appendAtRow_getElem_eq_len {β : Type*} (q : β) (Q : List (List β)) :
    (appendAtRow Q.length q Q)[Q.length]'(by
      rw [appendAtRow_length Q.length q Q le_rfl, ite_eq_right (lt_irrefl _)]
      exact Nat.lt_succ_self _) = [q] := by
  induction Q with
  | nil => rfl
  | cons rQ restQ ih => exact ih

private theorem mem_appendAtRow {β : Type*} {r : ℕ} {q x : β} {Q : List (List β)}
    (hr : r ≤ Q.length) {row : List β} (hrow : row ∈ appendAtRow r q Q) (hx : x ∈ row) :
    x = q ∨ ∃ row' ∈ Q, x ∈ row' := by
  induction Q generalizing r row with
  | nil =>
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
    subst hr0
    simp only [appendAtRow, List.mem_singleton] at hrow
    subst hrow
    exact Or.inl (List.mem_singleton.mp hx)
  | cons rQ restQ ih =>
    cases r with
    | zero =>
      simp only [appendAtRow, List.mem_cons] at hrow
      rcases hrow with rfl | hrow'
      · rcases List.mem_append.mp hx with hx1 | hx2
        · exact Or.inr ⟨rQ, List.mem_cons_self, hx1⟩
        · exact Or.inl (List.mem_singleton.mp hx2)
      · exact Or.inr ⟨row, List.mem_cons_of_mem _ hrow', hx⟩
    | succ r' =>
      simp only [appendAtRow, List.mem_cons] at hrow
      rcases hrow with rfl | hrow'
      · exact Or.inr ⟨row, List.mem_cons_self, hx⟩
      · rcases ih (Nat.le_of_succ_le_succ hr) hrow' hx with rfl | ⟨row', hmem', hx'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨row', List.mem_cons_of_mem _ hmem', hx'⟩

private theorem appendAtRow_validTab {β : Type*} [LinearOrder β] {r cNew : ℕ} {q : β}
    {Q : List (List β)} (hQ : ValidTab true Q) (hr : r ≤ Q.length)
    (hsh : IsPartitionList ((appendAtRow r q Q).map List.length))
    (hcNew : cNew = if h : r < Q.length then Q[r].length else 0)
    (hmax : QMaxColLt Q q cNew) :
    ValidTab true (appendAtRow r q Q) := by
  have hQ'_len := appendAtRow_length r q Q hr
  refine ⟨hsh, ?_, ?_⟩
  · intro row hrow
    rw [List.mem_iff_getElem] at hrow
    obtain ⟨i, hi, rfl⟩ := hrow
    by_cases hir : i = r
    · subst hir
      by_cases hlt : i < Q.length
      · rw [appendAtRow_getElem_eq_lt i q Q hlt, List.pairwise_append]
        refine ⟨hQ.right.left Q[i] (List.getElem_mem _), by simp, fun x hx y hy => ?_⟩
        rw [List.mem_singleton.mp hy]
        exact hmax.left Q[i] (List.getElem_mem _) x hx
      · have heq : i = Q.length := by omega
        subst heq
        rw [appendAtRow_getElem_eq_len]
        simp
    · have hiQ : i < Q.length := by split_ifs at hQ'_len <;> omega
      rw [appendAtRow_getElem_of_ne r q Q hr hiQ hir]
      exact hQ.right.left Q[i] (List.getElem_mem _)
  · intro i hi1 hi2 c hc1 hc2
    by_cases hi1r : i + 1 = r
    · have hiQ : i < Q.length := by omega
      have htop : (appendAtRow r q Q)[i]'hi1 = Q[i] :=
        appendAtRow_getElem_of_ne r q Q hr hiQ (by omega)
      have hcol_new_q : (appendAtRow r q Q)[i + 1][c]'hc2 = q → c = cNew →
          colRel true ((appendAtRow r q Q)[i][c]'hc1) ((appendAtRow r q Q)[i + 1][c]'hc2) := by
        intro hbot_c hceq
        have htop_le : (Q[i][c]'(htop ▸ hc1)) ≤ q :=
          hmax.left Q[i] (List.getElem_mem _) _ (List.getElem_mem _)
        have htop_ne : (Q[i][c]'(htop ▸ hc1)) ≠ q := fun heq => by
          have := hmax.right i hiQ c (htop ▸ hc1) heq
          omega
        simpa only [colRel, ↓reduceIte, hbot_c, htop] using lt_of_le_of_ne htop_le htop_ne
      by_cases hlt : r < Q.length
      · have hbot : (appendAtRow r q Q)[i + 1]'hi2 = Q[r] ++ [q] := by
          subst hi1r
          exact appendAtRow_getElem_eq_lt (i + 1) q Q hlt
        have hc_le : c ≤ Q[r].length := by
          rw [hbot, List.length_append, List.length_singleton] at hc2
          omega
        have hcNew_eq : cNew = Q[r].length := by simpa [hlt] using hcNew
        rcases eq_or_lt_of_le hc_le with hceq | hclt
        · exact hcol_new_q (by simp [hbot, hceq]) (by omega)
        · have hbot_c : (appendAtRow r q Q)[i + 1][c]'hc2 = Q[r][c]'hclt := by
            simp [hbot, List.getElem_append_left hclt]
          have hcol : colRel true (Q[i][c]'(htop ▸ hc1)) (Q[r][c]'hclt) := by
            subst hi1r
            exact hQ.right.right i hiQ hlt c (htop ▸ hc1) hclt
          simpa only [hbot_c, htop] using hcol
      · have hreq : r = Q.length := by omega
        have hbot : (appendAtRow r q Q)[i + 1]'hi2 = [q] := by
          subst hi1r
          simpa only [hreq] using appendAtRow_getElem_eq_len q Q
        have hc0 : c = 0 := by
          rw [hbot, List.length_singleton] at hc2
          omega
        have hcNew_eq : cNew = 0 := by simpa [hlt] using hcNew
        exact hcol_new_q (by simp [hbot, hc0]) (by omega)
    · have hi2Q : i + 1 < Q.length := by split_ifs at hQ'_len <;> omega
      have hbot : (appendAtRow r q Q)[i + 1]'hi2 = Q[i + 1] :=
        appendAtRow_getElem_of_ne r q Q hr hi2Q hi1r
      have hc_bot : c < Q[i + 1].length := hbot ▸ hc2
      have hc_topQ : c < Q[i].length :=
        lt_of_lt_of_le hc_bot (validTab_row_len_ge hQ (Nat.le_succ i) hi2Q)
      have hcol := hQ.right.right i (by omega) hi2Q c hc_topQ hc_bot
      by_cases hir : i = r
      · have htop : (appendAtRow r q Q)[i]'hi1 = Q[i] ++ [q] := by
          subst hir
          exact appendAtRow_getElem_eq_lt i q Q (by omega)
        have htop_c : (appendAtRow r q Q)[i][c]'hc1 = Q[i][c]'hc_topQ := by
          simp [htop, List.getElem_append_left hc_topQ]
        simpa only [htop_c, hbot] using hcol
      · have htop : (appendAtRow r q Q)[i]'hi1 = Q[i] :=
          appendAtRow_getElem_of_ne r q Q hr (by omega) hir
        simpa only [htop, hbot] using hcol

private def maxRowIdx {β : Type*} [LinearOrder β] : List (List β) → Option (ℕ × β)
  | [] => none
  | r :: rest =>
    match r.getLast?, maxRowIdx rest with
    | none, m => m.map fun p => (p.fst + 1, p.snd)
    | some x, none => some (0, x)
    | some x, some (idx, y) =>
      if y ≤ x then some (0, x) else some (idx + 1, y)

private theorem maxRowIdx_spec {β : Type*} [LinearOrder β] (Q : List (List β))
    (hQ : ValidTab true Q) (hne : Q ≠ []) :
    ∃ r q, maxRowIdx Q = some (r, q) ∧
      ∃ hr : r < Q.length,
        (Q[r]'hr).getLast? = some q ∧
        (∀ row ∈ Q, ∀ x ∈ row, x ≤ q) ∧
        (∀ (i : ℕ) (hi : i < r), ∀ x ∈ Q[i]'(lt_trans hi hr), x < q) ∧
        (r + 1 = Q.length ∨ ∀ h : r + 1 < Q.length, Q[r + 1].length < (Q[r]'hr).length) := by
  have hcore : ∀ (L : List (List β)),
      (∀ row ∈ L, row ≠ [] ∧ row.Pairwise (· ≤ ·)) → L ≠ [] →
      ∃ r q, maxRowIdx L = some (r, q) ∧
        ∃ hr : r < L.length,
          (L[r]'hr).getLast? = some q ∧
          (∀ row ∈ L, ∀ x ∈ row, x ≤ q) ∧
          (∀ (i : ℕ) (hi : i < r), ∀ x ∈ L[i]'(lt_trans hi hr), x < q) := by
    intro L
    induction L with
    | nil => exact fun _ h => absurd rfl h
    | cons r0 rest ih =>
      intro hall _
      obtain ⟨hr0_ne, hr0_pw⟩ := hall r0 List.mem_cons_self
      let x0 := r0.getLast hr0_ne
      have hx0_last : r0.getLast? = some x0 := List.getLast?_eq_some_getLast hr0_ne
      have hr0_le : ∀ x ∈ r0, x ≤ x0 := by
        intro x hx
        rw [← List.dropLast_append_getLast hr0_ne] at hr0_pw hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact (List.pairwise_append.mp hr0_pw).right.right x hx1 x0 List.mem_cons_self
        · exact le_of_eq (List.mem_singleton.mp hx2)
      cases rest with
      | nil =>
        refine ⟨0, x0, by simp [maxRowIdx, hx0_last], by simp, hx0_last, fun row hrow x hx => ?_,
          fun _ hi => by omega⟩
        rw [List.mem_singleton.mp hrow] at hx
        exact hr0_le x hx
      | cons r1 rest1 =>
        obtain ⟨r', q', hmax', hr', hlast', hle', hlt'⟩ :=
          ih (fun row hrow => hall row (List.mem_cons_of_mem _ hrow)) (List.cons_ne_nil _ _)
        have hmax_step : maxRowIdx (r0 :: r1 :: rest1) =
            if q' ≤ x0 then some (0, x0) else some (r' + 1, q') := by
          unfold maxRowIdx
          rw [hx0_last, hmax']
        by_cases hqx : q' ≤ x0
        · refine ⟨0, x0, by simp [hmax_step, hqx], by simp, hx0_last,
            fun row hrow x hx => ?_, fun _ hi => by omega⟩
          rcases List.mem_cons.mp hrow with rfl | hrow'
          · exact hr0_le x hx
          · exact (hle' row hrow' x hx).trans hqx
        · have hxq : x0 < q' := lt_of_not_ge hqx
          refine ⟨r' + 1, q', by simp [hmax_step, hqx],
            Nat.succ_lt_succ hr', hlast', fun row hrow x hx => ?_, fun i hi x hx => ?_⟩
          · rcases List.mem_cons.mp hrow with rfl | hrow'
            · exact (hr0_le x hx).trans (le_of_lt hxq)
            · exact hle' row hrow' x hx
          · cases i with
            | zero => exact lt_of_le_of_lt (hr0_le x hx) hxq
            | succ i' => exact hlt' i' (Nat.lt_of_succ_lt_succ hi) x hx
  have hall : ∀ row ∈ Q, row ≠ [] ∧ row.Pairwise (· ≤ ·) := fun row hrow =>
    ⟨List.ne_nil_of_length_pos (hQ.left.right row.length (List.mem_map_of_mem hrow)),
     hQ.right.left row hrow⟩
  obtain ⟨r, q, hmax, hr, hlast, hle, hlt⟩ := hcore Q hall hne
  refine ⟨r, q, hmax, hr, hlast, hle, hlt, ?_⟩
  by_cases hlast_row : r + 1 = Q.length
  · exact Or.inl hlast_row
  · refine Or.inr fun hr1 => ?_
    rcases eq_or_lt_of_le (validTab_row_len_ge hQ (Nat.le_succ r) hr1) with heq | hlt_len
    · exfalso
      have hr_pos : 1 ≤ (Q[r]'hr).length :=
        hQ.left.right _ (List.mem_map_of_mem (List.getElem_mem hr))
      have hc : (Q[r]'hr).length - 1 < (Q[r]'hr).length := by omega
      have hc1 : (Q[r]'hr).length - 1 < (Q[r + 1]'hr1).length := by
        rw [heq]
        omega
      have hqr : (Q[r]'hr)[(Q[r]'hr).length - 1]'hc = q := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hc] at hlast
        exact Option.some.inj hlast
      have hcol := hQ.right.right r hr hr1 ((Q[r]'hr).length - 1) hc hc1
      have hle_q := hle (Q[r + 1]'hr1) (List.getElem_mem hr1) _ (List.getElem_mem hc1)
      exact not_lt_of_ge hle_q (hqr ▸ hcol)
    · exact hlt_len

private theorem maxRowIdx_appendAtRow {β : Type*} [LinearOrder β] (r cNew : ℕ) (q : β)
    (Q : List (List β)) (hQ : ValidTab true Q) (hr : r ≤ Q.length)
    (hsh : IsPartitionList ((appendAtRow r q Q).map List.length))
    (hcNew : cNew = if h : r < Q.length then Q[r].length else 0)
    (hmax : QMaxColLt Q q cNew) :
    maxRowIdx (appendAtRow r q Q) = some (r, q) := by
  have hQ' := appendAtRow_validTab hQ hr hsh hcNew hmax
  have hlen' := appendAtRow_length r q Q hr
  have hne' : appendAtRow r q Q ≠ [] := List.ne_nil_of_length_pos (by split_ifs at hlen' <;> omega)
  obtain ⟨r', q', hmax', hr', hlast', hle', hlt', _⟩ := maxRowIdx_spec (appendAtRow r q Q) hQ' hne'
  have hr_lt' : r < (appendAtRow r q Q).length := by split_ifs at hlen' <;> omega
  have hr_last : ((appendAtRow r q Q)[r]'hr_lt').getLast? = some q := by
    by_cases hltQ : r < Q.length
    · rw [appendAtRow_getElem_eq_lt r q Q hltQ]
      simp
    · have hreq : r = Q.length := by omega
      subst hreq
      rw [appendAtRow_getElem_eq_len]
      simp
  have hq_mem : q ∈ (appendAtRow r q Q)[r]'hr_lt' := List.mem_of_getLast? hr_last
  have hq'_mem : q' ∈ (appendAtRow r q Q)[r']'hr' := List.mem_of_getLast? hlast'
  have hq'_le : q' ≤ q := by
    rcases mem_appendAtRow hr (List.getElem_mem hr') hq'_mem with rfl | ⟨row', hrow', hq'_in⟩
    · exact le_rfl
    · exact hmax.left row' hrow' q' hq'_in
  have hq_eq : q' = q := le_antisymm hq'_le (hle' _ (List.getElem_mem hr_lt') q hq_mem)
  subst q'
  have hr_eq : r' = r := by
    rcases lt_trichotomy r' r with hlt1 | heq1 | hgt1
    · exfalso
      have hr'Q : r' < Q.length := by omega
      have hr'_eq : (appendAtRow r q Q)[r']'hr' = Q[r'] :=
        appendAtRow_getElem_of_ne r q Q hr hr'Q (ne_of_lt hlt1)
      have hr'_pos : 1 ≤ Q[r'].length := hQ.left.right _ (List.mem_map_of_mem (List.getElem_mem _))
      have hc : Q[r'].length - 1 < Q[r'].length := by omega
      have hlast_val : Q[r'][Q[r'].length - 1]'hc = q := by
        rw [hr'_eq, List.getLast?_eq_getElem?, List.getElem?_eq_getElem hc] at hlast'
        exact Option.some.inj hlast'
      have hlt_c := hmax.right r' hr'Q (Q[r'].length - 1) hc hlast_val
      have hle_sh := validTab_row_len_ge hQ' (le_of_lt hlt1) hr_lt'
      have hlen_r : ((appendAtRow r q Q)[r]'hr_lt').length = cNew + 1 := by
        by_cases hltQ : r < Q.length
        · rw [appendAtRow_getElem_eq_lt r q Q hltQ, List.length_append, List.length_singleton]
          simp [hcNew, hltQ]
        · have hreq : r = Q.length := by omega
          subst hreq
          rw [appendAtRow_getElem_eq_len, List.length_singleton]
          simp [hcNew]
      rw [hr'_eq, hlen_r] at hle_sh
      omega
    · exact heq1
    · exact absurd (hlt' r hgt1 q hq_mem) (lt_irrefl q)
  subst r'
  exact hmax'

private def popCornerRow {α : Type*} : ℕ → List (List α) → List (List α)
  | _, [] => []
  | 0, r :: rest => if r.length ≤ 1 then rest else r.dropLast :: rest
  | k + 1, r :: rest => r :: popCornerRow k rest

/-- Reverse-bumps the corner entry at row `r` upwards through `P`, returning the predecessor
tableau and the ejected entry when successful. -/
@[expose] def unbumpFromRow {α : Type*} [LinearOrder α] (strict : Bool) :
    ℕ → List (List α) → Option (List (List α) × α)
  | _, [] => none
  | 0, r :: rest =>
    match r.getLast? with
    | none => none
    | some x => some (if r.length ≤ 1 then rest else r.dropLast :: rest, x)
  | k + 1, r :: rest =>
    match unbumpFromRow strict k rest with
    | none => none
    | some (rest', y) =>
      match unbumpRow strict y r with
      | none => none
      | some (r', x) => some (r' :: rest', x)

private theorem popCornerRow_appendAtRow {β : Type*} (r : ℕ) (q : β) (Q : List (List β))
    (hpos : ∀ row ∈ Q, 1 ≤ row.length) (hr : r ≤ Q.length) :
    popCornerRow r (appendAtRow r q Q) = Q := by
  induction Q generalizing r with
  | nil =>
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
    subst hr0
    simp [appendAtRow, popCornerRow]
  | cons rQ restQ ih =>
    cases r with
    | zero =>
      have hrQ : 1 ≤ rQ.length := hpos rQ List.mem_cons_self
      have hnot : ¬ (rQ ++ [q]).length ≤ 1 := by
        simp only [List.length_append, List.length_singleton]
        omega
      simp only [appendAtRow, popCornerRow, hnot, ↓reduceIte,
        List.dropLast_append_of_ne_nil (List.cons_ne_nil q []), List.dropLast_singleton,
        List.append_nil]
    | succ r' =>
      simp only [appendAtRow, popCornerRow]
      rw [ih r' (fun row h => hpos row (List.mem_cons_of_mem _ h)) (Nat.le_of_succ_le_succ hr)]

/-- Reverse-bumping at the new row created by `insertP` recovers `(P, p)`. -/
theorem unbumpFromRow_insertP {α : Type*} [LinearOrder α] (strict : Bool)
    (P : List (List α)) (p : α) (hP : ValidTab strict P) :
    unbumpFromRow strict (insertPos strict P p).fst (insertP strict P p) = some (P, p) := by
  induction P generalizing p with
  | nil => simp [insertP, insertPos, unbumpFromRow]
  | cons rP restP ih =>
    have hrP_pw : rP.Pairwise (rowRel strict) := hP.right.left rP List.mem_cons_self
    have hrP_pos : 1 ≤ rP.length := hP.left.right rP.length (by simp)
    have hspec := bumpRow_spec strict p rP hrP_pw
    cases hbm : bumpRow strict p rP with
    | mk rP' out =>
      rw [hbm] at hspec
      dsimp only at hspec
      cases out with
      | none =>
        have hrP'_eq : rP' = rP ++ [p] := hspec.right.right.left
        have hnot : ¬ (rP ++ [p]).length ≤ 1 := by
          simp only [List.length_append, List.length_singleton]
          omega
        simp only [insertP, insertPos, hbm, unbumpFromRow, hrP'_eq, hnot, ↓reduceIte,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil p []), List.getLast?_singleton,
          List.dropLast_append_of_ne_nil (List.cons_ne_nil p []), List.dropLast_singleton,
          List.append_nil]
      | some p' =>
        simp only [insertP, insertPos, hbm, unbumpFromRow]
        rw [ih p' (validTab_tail hP)]
        simp only [unbumpRow_bumpRow strict p p' rP rP' hrP_pw hbm]

private theorem unbumpFromRow_succ_eq_some {α : Type*} [LinearOrder α] {strict : Bool}
    {r' : ℕ} {r0 : List α} {rest P₁ : List (List α)} {p₁ : α}
    (hu : unbumpFromRow strict (r' + 1) (r0 :: rest) = some (P₁, p₁)) :
    ∃ (rest1' : List (List α)) (y1 : α) (r1' : List α),
      unbumpFromRow strict r' rest = some (rest1', y1) ∧
      unbumpRow strict y1 r0 = some (r1', p₁) ∧
      P₁ = r1' :: rest1' := by
  simp only [unbumpFromRow] at hu
  cases hu_rest : unbumpFromRow strict r' rest with
  | none =>
    rw [hu_rest] at hu
    cases hu
  | some q =>
    rcases q with ⟨rest1', y1⟩
    rw [hu_rest] at hu
    dsimp only at hu
    cases hub : unbumpRow strict y1 r0 with
    | none =>
      rw [hub] at hu
      cases hu
    | some res =>
      rcases res with ⟨r1', x1⟩
      rw [hub] at hu
      dsimp only at hu
      cases hu
      exact ⟨rest1', y1, r1', rfl, hub, rfl⟩

/-- Reverse-bumping from a valid removable corner row `r` of `P` succeeds, yields a valid
predecessor tableau `P₀` with `insertP strict P₀ p₀ = P` and
`insertPos strict P₀ p₀ = (r, P[r].length - 1)`, and any further reverse-bump from a row `r₁ ≥ r`
ejects an entry `p₁` satisfying `rowRel strict p₁ p₀`. -/
theorem unbumpFromRow_spec {α : Type*} [LinearOrder α] (strict : Bool)
    (r : ℕ) (P : List (List α)) (hP : ValidTab strict P) (hr : r < P.length)
    (hcorn : r + 1 = P.length ∨ ∀ h : r + 1 < P.length, P[r + 1].length < P[r].length) :
    ∃ P₀ p₀,
      unbumpFromRow strict r P = some (P₀, p₀) ∧
      ValidTab strict P₀ ∧
      insertP strict P₀ p₀ = P ∧
      insertPos strict P₀ p₀ = (r, P[r].length - 1) ∧
      (∀ (r₁ : ℕ) (P₁ : List (List α)) (p₁ : α),
        r ≤ r₁ → unbumpFromRow strict r₁ P₀ = some (P₁, p₁) → rowRel strict p₁ p₀) := by
  induction r generalizing P with
  | zero =>
    cases P with
    | nil => simp at hr
    | cons rP restP =>
      have hrP_pw : rP.Pairwise (rowRel strict) := hP.right.left rP List.mem_cons_self
      have hrP_pos : 1 ≤ rP.length := hP.left.right rP.length (by simp)
      have hrP_ne : rP ≠ [] := List.ne_nil_of_length_pos hrP_pos
      let p₀ := rP.getLast hrP_ne
      have hlast : rP.getLast? = some p₀ := List.getLast?_eq_some_getLast hrP_ne
      have hsplit : rP.dropLast ++ [p₀] = rP := List.dropLast_append_getLast hrP_ne
      by_cases hlen1 : rP.length ≤ 1
      · have hrP_eq : rP = [p₀] := by
          have : rP.dropLast = [] :=
            List.eq_nil_of_length_eq_zero (List.length_dropLast.trans (Nat.sub_eq_zero_of_le hlen1))
          simpa [this] using hsplit.symm
        have hrest_nil : restP = [] := validTab_tail_eq_nil_of_corner hP hlen1 hcorn
        subst hrest_nil
        exact ⟨[], p₀, by simp [unbumpFromRow, hlast, hlen1], validTab_nil strict,
          by simp [insertP, hrP_eq], by simp [insertPos, hrP_eq],
          fun _ _ _ _ hu => by simp [unbumpFromRow] at hu⟩
      · have hrestP : ValidTab strict restP := validTab_tail hP
        have hdl_pw : rP.dropLast.Pairwise (rowRel strict) :=
          (List.pairwise_append.mp (hsplit.symm ▸ hrP_pw)).left
        have hdl_rel : ∀ z ∈ rP.dropLast, rowRel strict z p₀ := fun z hz =>
          (List.pairwise_append.mp (hsplit.symm ▸ hrP_pw)).right.right z hz p₀ List.mem_cons_self
        have hbm : bumpRow strict p₀ rP.dropLast = (rP, none) := by
          have hspec := bumpRow_spec strict p₀ rP.dropLast hdl_pw
          cases h : bumpRow strict p₀ rP.dropLast with
          | mk row' out =>
            rw [h] at hspec
            dsimp only at hspec
            cases out with
            | none => rw [hspec.right.right.left, hsplit]
            | some y =>
              obtain ⟨pre, suf, hdl_eq, _, _, hpy, _, _⟩ := hspec.right.right
              have hy_in : y ∈ rP.dropLast := hdl_eq ▸ List.mem_append_right _ List.mem_cons_self
              exact absurd hpy ((not_colRel_iff strict p₀ y).mpr (hdl_rel y hy_in))
        refine ⟨rP.dropLast :: restP, p₀, by simp [unbumpFromRow, hlast, hlen1], ?_,
          by simp [insertP, hbm], by simp [insertPos, hbm], fun r₁ P₁ p₁ _ hu1 => ?_⟩
        · refine validTab_cons hrestP (List.length_dropLast.symm ▸ by omega) hdl_pw (fun h0 => ?_)
            (fun h0 c hc1 hc2 => ?_)
          · rcases hcorn with h1 | h2
            · simp only [List.length_cons] at h1
              omega
            · have hlt := h2 (Nat.succ_lt_succ h0)
              simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.length_dropLast]
                at hlt ⊢
              omega
          · have hclt' : c < rP.length := by
              simp only [List.length_dropLast] at hc1
              omega
            have h01 := hP.right.right 0 (by simp) (Nat.succ_lt_succ h0) c hclt' hc2
            simpa only [List.getElem_dropLast, List.getElem_cons_zero,
              List.getElem_cons_succ] using h01
        · cases r₁ with
          | zero =>
            simp only [unbumpFromRow] at hu1
            cases hgl : rP.dropLast.getLast? with
            | none =>
              rw [hgl] at hu1
              cases hu1
            | some x =>
              rw [hgl] at hu1
              cases hu1
              exact hdl_rel p₁ (List.mem_of_getLast? hgl)
          | succ r₁' =>
            obtain ⟨_, y1, _, _, hub, _⟩ := unbumpFromRow_succ_eq_some hu1
            obtain ⟨pre, suf, x, hdl_eq, hub', _, _, _, _, _⟩ :=
              unbumpRow_spec strict y1 rP.dropLast hdl_pw (exists_colRel_of_unbumpRow_eq_some hub)
            rw [hub'] at hub
            cases hub
            exact hdl_rel p₁ (hdl_eq ▸ List.mem_append_right _ List.mem_cons_self)
  | succ r' ih =>
    cases P with
    | nil => simp at hr
    | cons rP restP =>
      have hr' : r' < restP.length := Nat.lt_of_succ_lt_succ hr
      have hrestP : ValidTab strict restP := validTab_tail hP
      have hcorn' : r' + 1 = restP.length ∨
          ∀ h : r' + 1 < restP.length, restP[r' + 1].length < restP[r'].length := by
        rcases hcorn with h1 | h2
        · exact Or.inl (Nat.succ.inj h1)
        · exact Or.inr fun h => h2 (Nat.succ_lt_succ h)
      obtain ⟨restP₀, y₀, hu_rest, hrestP₀_val, hins_rest, hpos_rest, hrel_rest⟩ :=
        ih restP hrestP hr' hcorn'
      have hrP_pw : rP.Pairwise (rowRel strict) := hP.right.left rP List.mem_cons_self
      have h0_lt : 0 < restP.length := Nat.zero_lt_of_lt hr'
      have hrest0_eq : ∀ h0 : 0 < restP₀.length,
          restP[0]'h0_lt = (bumpRow strict y₀ (restP₀[0]'h0)).fst := fun h0 => by
        cases restP₀ with
        | nil => simp at h0
        | cons r1 rest1 =>
          have hhd := (insertP_head_spec strict (r1 :: rest1) y₀ hrestP₀_val).right.left
          rw [hins_rest] at hhd
          cases restP with
          | nil => simp at h0_lt
          | cons _ _ => exact hhd
      have hex_y₀ : ∃ z ∈ rP, colRel strict z y₀ := by
        have hy₀_in : y₀ ∈ restP[0]'h0_lt := by
          cases hrest0 : restP₀ with
          | nil =>
            rw [hrest0] at hins_rest
            simp [← hins_rest, insertP]
          | cons r1 rest1 =>
            have h0 : 0 < restP₀.length := by simp [hrest0]
            rw [hrest0_eq h0]
            obtain ⟨hb_lt, hb_get⟩ := bumpRow_fst_getElem_bumpIdx strict y₀ (restP₀[0]'h0)
            exact (congrArg (· ∈ (bumpRow strict y₀ (restP₀[0]'h0)).fst) hb_get).mp
              (List.getElem_mem hb_lt)
        obtain ⟨c, hc, hcy⟩ := List.mem_iff_getElem.mp hy₀_in
        have hc_rP : c < rP.length := lt_of_lt_of_le hc
          (by simpa using validTab_row_len_ge hP (Nat.zero_le 1) (Nat.succ_lt_succ h0_lt))
        exact ⟨rP[c]'hc_rP, List.getElem_mem _,
          hcy ▸ hP.right.right 0 (by simp) (Nat.succ_lt_succ h0_lt) c hc_rP hc⟩
      obtain ⟨pre, suf, x₀, hrP_eq, hub, _, _, hsuf_rel, hrP₀_pw, hbm_x₀⟩ :=
        unbumpRow_spec strict y₀ rP hrP_pw hex_y₀
      let rP₀ := pre ++ y₀ :: suf
      have hrP₀_len : rP₀.length = rP.length := by simp [rP₀, hrP_eq]
      refine ⟨rP₀ :: restP₀, x₀, by simp [unbumpFromRow, hu_rest, hub, rP₀], ?_,
        by simp [insertP, hbm_x₀, hins_rest, rP₀], by simp [insertPos, hbm_x₀, hpos_rest, rP₀],
        fun r₁ P₁ p₁ hle_r hu1 => ?_⟩
      · refine validTab_cons hrestP₀_val
            (hrP₀_len.symm ▸ hP.left.right rP.length (by simp)) hrP₀_pw
            (fun h0 => ?_) (fun h0 c hc1 hc2 => ?_)
        · have hle_rest : (restP₀[0]'h0).length ≤ (restP[0]'h0_lt).length := by
            rw [hrest0_eq h0, bumpRow_fst_length]
            split_ifs <;> omega
          have hle_rP := validTab_row_len_ge hP (Nat.zero_le 1) (Nat.succ_lt_succ h0_lt)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hle_rP
          omega
        · have hpw_r1 := hrestP₀_val.right.left (restP₀[0]'h0) (List.getElem_mem _)
          have hc_rest0 : c < (restP[0]'h0_lt).length := by
            rw [hrest0_eq h0, bumpRow_fst_length]
            split_ifs <;> omega
          have hle_rest0 : (restP[0]'h0_lt)[c]'hc_rest0 ≤ (restP₀[0]'h0)[c]'hc2 := by
            have hle := bumpRow_fst_getElem_le strict y₀ (restP₀[0]'h0) hc2
              (hrest0_eq h0 ▸ hc_rest0)
            simpa only [hrest0_eq h0] using hle
          have hc_rP : c < rP.length := hrP₀_len ▸ hc1
          by_cases hcp : c = pre.length
          · have hrP₀_c : rP₀[c]'hc1 = y₀ := by
              subst hcp
              simp [rP₀]
            rw [hrP₀_c]
            by_contra hnot
            let c₁ := bumpIdx strict y₀ (restP₀[0]'h0)
            have hc_lt_c₁ : c < c₁ := by
              by_contra hge
              have hble : c₁ ≤ c := not_lt.mp hge
              have hspec1 := (bumpRow_spec strict y₀ (restP₀[0]'h0) hpw_r1).right.right
              cases hbm1 : (bumpRow strict y₀ (restP₀[0]'h0)).snd with
              | none =>
                rw [hbm1] at hspec1
                have := hspec1.right.left
                omega
              | some b =>
                rw [hbm1] at hspec1
                obtain ⟨p1, s1, heq1, _, hp1_len, hyb, _, _⟩ := hspec1
                have hb_lt : c₁ < (restP₀[0]'h0).length := lt_of_le_of_lt hble hc2
                have hb_val : (restP₀[0]'h0)[c₁]'hb_lt = b :=
                  list_getElem_split_eq heq1 hb_lt hp1_len.symm
                rcases eq_or_lt_of_le hble with rfl | hlt
                · exact hnot (hb_val.symm ▸ hyb)
                · have hbc := List.pairwise_iff_getElem.mp hpw_r1 c₁ c hb_lt hc2 hlt
                  exact hnot (colRel_of_colRel_rowRel hyb (hb_val ▸ hbc))
            obtain ⟨hc₁_lt_bm, hbm_at_c₁⟩ := bumpRow_fst_getElem_bumpIdx strict y₀ (restP₀[0]'h0)
            have hc₁_lt_rest0 : c₁ < (restP[0]'h0_lt).length := (hrest0_eq h0).symm ▸ hc₁_lt_bm
            have hrest0_at_c₁ : (restP[0]'h0_lt)[c₁]'hc₁_lt_rest0 = y₀ := by
              simpa only [hrest0_eq h0] using hbm_at_c₁
            have hc₁_lt_rP : c₁ < rP.length := lt_of_lt_of_le hc₁_lt_rest0
              (by simpa using validTab_row_len_ge hP (Nat.zero_le 1) (Nat.succ_lt_succ h0_lt))
            have hcol_c₁ : colRel strict (rP[c₁]'hc₁_lt_rP) y₀ :=
              hrest0_at_c₁ ▸ hP.right.right 0 (by simp) (Nat.succ_lt_succ h0_lt) c₁ hc₁_lt_rP
                hc₁_lt_rest0
            have hrP_c₁_in_suf : rP[c₁]'hc₁_lt_rP ∈ suf := by
              have hlen_eq : pre.length + (suf.length + 1) = rP.length := by
                have := congrArg List.length hrP_eq
                simp only [List.length_append, List.length_cons] at this
                omega
              obtain ⟨d, hd⟩ : ∃ d, c₁ - pre.length = d + 1 := ⟨c₁ - pre.length - 1, by omega⟩
              have hget : rP[c₁]'hc₁_lt_rP = suf[d]'(by omega) := by
                simp only [hrP_eq]
                rw [List.getElem_append_right (by omega)]
                simp [hd]
              exact hget ▸ List.getElem_mem _
            exact (not_colRel_iff strict _ y₀).mpr (hsuf_rel _ hrP_c₁_in_suf) hcol_c₁
          · rw [list_getElem_split_ne hrP_eq rfl hc_rP hc1 hcp]
            exact colRel_of_le le_rfl
              (hP.right.right 0 (by simp) (Nat.succ_lt_succ h0_lt) c hc_rP hc_rest0) hle_rest0
      · cases r₁ with
        | zero => omega
        | succ r₁' =>
          obtain ⟨rest1', y1, r1', hu_r1, hub1, _⟩ := unbumpFromRow_succ_eq_some hu1
          have hy_rel := hrel_rest r₁' rest1' y1
            (Nat.le_of_succ_le_succ hle_r) hu_r1
          exact unbumpRow_rowRel_of_rowRel strict y1 y₀ p₁ x₀ rP rP₀ r1' hrP_pw hy_rel hub hub1

/-! #### Biword ↔ valid list-tableau pair bijection -/

private def biwordRel {α β : Type*} [LinearOrder α] [LinearOrder β] (strict : Bool)
    (x y : β × α) : Prop :=
  x.fst < y.fst ∨ (x.fst = y.fst ∧ rowRel strict x.snd y.snd)

private theorem biwordRel_fst_le {α β : Type*} [LinearOrder α] [LinearOrder β] {strict : Bool}
    {x y : β × α} (h : biwordRel strict x y) : x.fst ≤ y.fst :=
  h.elim le_of_lt fun h => le_of_eq h.left

private theorem biwordRel_trans {α β : Type*} [LinearOrder α] [LinearOrder β] {strict : Bool}
    {x y z : β × α} (h1 : biwordRel strict x y) (h2 : biwordRel strict y z) :
    biwordRel strict x z := by
  rcases h1 with hlt1 | ⟨heq1, hr1⟩ <;> rcases h2 with hlt2 | ⟨heq2, hr2⟩
  · exact Or.inl (lt_trans hlt1 hlt2)
  · exact Or.inl (heq2 ▸ hlt1)
  · exact Or.inl (heq1.symm ▸ hlt2)
  · exact Or.inr ⟨heq1.trans heq2, rowRel_trans hr1 hr2⟩

private def foldRsk {α β : Type*} [LinearOrder α] (strict : Bool) (bw : List (β × α)) :
    List (List α) × List (List β) :=
  bw.foldl (fun (acc : List (List α) × List (List β)) qp =>
    rskInsertStep strict acc.fst acc.snd qp.fst qp.snd) ([], [])

private def rskUninsertStep {α β : Type*} [LinearOrder α] [LinearOrder β] (strict : Bool)
    (P : List (List α)) (Q : List (List β)) :
    Option ((List (List α) × List (List β)) × (β × α)) :=
  match maxRowIdx Q with
  | none => none
  | some (r, q) =>
    match unbumpFromRow strict r P with
    | none => none
    | some (P₀, p) => some ((P₀, popCornerRow r Q), (q, p))

private def unfoldRskAux {α β : Type*} [LinearOrder α] [LinearOrder β] (strict : Bool) :
    ℕ → List (List α) → List (List β) → List (β × α)
  | 0, _, _ => []
  | k + 1, P, Q =>
    match rskUninsertStep strict P Q with
    | none => []
    | some ((P₀, Q₀), qp) => unfoldRskAux strict k P₀ Q₀ ++ [qp]

private theorem foldRsk_append_singleton {α β : Type*} [LinearOrder α] (strict : Bool)
    (bw : List (β × α)) (qp : β × α) :
    foldRsk strict (bw ++ [qp]) =
      rskInsertStep strict (foldRsk strict bw).fst (foldRsk strict bw).snd qp.fst qp.snd := by
  simp [foldRsk, List.foldl_append]

private theorem popCornerRow_spec {β : Type*} [LinearOrder β] (r : ℕ) (Q : List (List β))
    (hQ : ValidTab true Q) (hr : r < Q.length)
    (hcorn : r + 1 = Q.length ∨ ∀ h : r + 1 < Q.length, Q[r + 1].length < (Q[r]'hr).length)
    {q : β} (hlast : (Q[r]'hr).getLast? = some q) :
    ValidTab true (popCornerRow r Q) ∧
    appendAtRow r q (popCornerRow r Q) = Q ∧
    ((popCornerRow r Q).map List.length =
      if (Q[r]'hr).length ≤ 1 then Q.dropLast.map List.length
      else (Q.map List.length).set r ((Q[r]'hr).length - 1)) ∧
    (∀ row ∈ popCornerRow r Q, ∀ x ∈ row, ∃ row' ∈ Q, x ∈ row') ∧
    (∀ (i : ℕ) (hi : i < r) (hi' : i < (popCornerRow r Q).length),
      (popCornerRow r Q)[i]'hi' = Q[i]'(lt_trans hi hr)) := by
  induction r generalizing Q with
  | zero =>
    cases Q with
    | nil => simp at hr
    | cons rQ restQ =>
      have hrQ_pos : 1 ≤ rQ.length := hQ.left.right rQ.length (by simp)
      have hrQ_ne : rQ ≠ [] := List.ne_nil_of_length_pos hrQ_pos
      have hlast_eq : rQ.getLast hrQ_ne = q := by
        simp only [List.getElem_cons_zero] at hlast
        rw [List.getLast?_eq_some_getLast hrQ_ne] at hlast
        exact Option.some.inj hlast
      have hsplit : rQ.dropLast ++ [q] = rQ := hlast_eq ▸ List.dropLast_append_getLast hrQ_ne
      by_cases hlen1 : rQ.length ≤ 1
      · have hrest_nil : restQ = [] := validTab_tail_eq_nil_of_corner hQ hlen1 hcorn
        have hrQ_eq : rQ = [q] := by
          have : rQ.dropLast = [] :=
            List.eq_nil_of_length_eq_zero (List.length_dropLast.trans (Nat.sub_eq_zero_of_le hlen1))
          simpa [this] using hsplit.symm
        subst hrest_nil
        exact ⟨by simpa [popCornerRow, hlen1] using validTab_nil (α := β) true,
          by simp [popCornerRow, appendAtRow, hrQ_eq], by simp [popCornerRow, hlen1],
          fun _ h => by simp [popCornerRow, hlen1] at h, fun _ hi => by omega⟩
      · have hrestQ : ValidTab true restQ := validTab_tail hQ
        have hdl_pw : rQ.dropLast.Pairwise (rowRel true) :=
          (List.pairwise_append.mp (hsplit.symm ▸ hQ.right.left rQ List.mem_cons_self)).left
        refine ⟨?_, by simp [popCornerRow, hlen1, appendAtRow, hsplit],
          by simp [popCornerRow, hlen1], fun row hrow x hx => ?_, fun _ hi => by omega⟩
        · simp only [popCornerRow, hlen1, ↓reduceIte]
          refine validTab_cons hrestQ (List.length_dropLast.symm ▸ by omega) hdl_pw (fun h0 => ?_)
            (fun h0 c hc1 hc2 => ?_)
          · rcases hcorn with h1 | h2
            · simp only [List.length_cons] at h1
              omega
            · have hlt := h2 (Nat.succ_lt_succ h0)
              simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.length_dropLast]
                at hlt ⊢
              omega
          · have hclt' : c < rQ.length := by
              simp only [List.length_dropLast] at hc1
              omega
            have h01 := hQ.right.right 0 (by simp) (Nat.succ_lt_succ h0) c hclt' hc2
            simpa only [List.getElem_dropLast, List.getElem_cons_zero,
              List.getElem_cons_succ] using h01
        · simp only [popCornerRow, hlen1, ↓reduceIte, List.mem_cons] at hrow
          rcases hrow with rfl | hrow'
          · exact ⟨rQ, List.mem_cons_self, hsplit ▸ List.mem_append_left _ hx⟩
          · exact ⟨row, List.mem_cons_of_mem _ hrow', hx⟩
  | succ r' ih =>
    cases Q with
    | nil => simp at hr
    | cons rQ restQ =>
      have hr' : r' < restQ.length := Nat.lt_of_succ_lt_succ hr
      have hrestQ : ValidTab true restQ := validTab_tail hQ
      have hcorn' : r' + 1 = restQ.length ∨
          ∀ h : r' + 1 < restQ.length, restQ[r' + 1].length < (restQ[r']'hr').length := by
        rcases hcorn with h1 | h2
        · exact Or.inl (Nat.succ.inj h1)
        · exact Or.inr fun h => h2 (Nat.succ_lt_succ h)
      obtain ⟨hval', happ', hsh', hmem', hlt'⟩ := ih restQ hrestQ hr' hcorn' hlast
      have h0_lt : 0 < restQ.length := Nat.zero_lt_of_lt hr'
      have hhead_sub : ∀ h0' : 0 < (popCornerRow r' restQ).length,
          (popCornerRow r' restQ)[0]'h0' =
            if r' = 0 then (restQ[0]'h0_lt).dropLast else restQ[0]'h0_lt := fun h0' => by
        cases r' with
        | zero =>
          cases restQ with
          | nil => simp at h0_lt
          | cons r1 rest1 =>
            simp only [popCornerRow] at h0' ⊢
            split_ifs with h1
            · exfalso
              have hnil : rest1 = [] := validTab_tail_eq_nil_of_corner hrestQ h1 hcorn'
              subst hnil
              simp [h1] at h0'
            · rfl
        | succ r'' =>
          simpa using hlt' 0 (Nat.zero_lt_succ r'') h0'
      refine ⟨?_, by simp [popCornerRow, appendAtRow, happ'], ?_, fun row hrow x hx => ?_,
        fun i hi hi' => ?_⟩
      · simp only [popCornerRow]
        refine validTab_cons hval' (hQ.left.right rQ.length (by simp))
          (hQ.right.left rQ List.mem_cons_self) (fun h0' => ?_) (fun h0' c hc1 hc2 => ?_)
        · rw [hhead_sub h0']
          have hle01 := validTab_row_len_ge hQ (Nat.zero_le 1) (Nat.succ_lt_succ h0_lt)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hle01
          split_ifs
          · simp only [List.length_dropLast]
            omega
          · exact hle01
        · have hc_r0 : c < (restQ[0]'h0_lt).length := by
            rw [hhead_sub h0'] at hc2
            split_ifs at hc2
            · simp only [List.length_dropLast] at hc2
              omega
            · exact hc2
          have hrow0 : ((popCornerRow r' restQ)[0]'h0')[c]'hc2 = (restQ[0]'h0_lt)[c]'hc_r0 := by
            simp only [hhead_sub h0']
            split_ifs
            · exact List.getElem_dropLast _
            · rfl
          have h01 := hQ.right.right 0 (by simp) (Nat.succ_lt_succ h0_lt) c hc1 hc_r0
          simpa only [List.getElem_cons_zero, List.getElem_cons_succ, hrow0] using h01
      · simp only [popCornerRow, List.map_cons, hsh', List.getElem_cons_succ]
        by_cases h1 : (restQ[r']'hr').length ≤ 1
        · simp [h1, List.dropLast_cons_of_ne_nil (List.ne_nil_of_length_pos h0_lt)]
        · simp [h1]
      · simp only [popCornerRow, List.mem_cons] at hrow
        rcases hrow with rfl | hrow'
        · exact ⟨row, List.mem_cons_self, hx⟩
        · obtain ⟨row', hrow'_in, hx'⟩ := hmem' row hrow' x hx
          exact ⟨row', List.mem_cons_of_mem _ hrow'_in, hx'⟩
      · cases i with
        | zero => rfl
        | succ i' => exact hlt' i' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')

private theorem list_sum_set_succ (L : List ℕ) (k : ℕ) (hk : k < L.length) :
    (L.set k (L[k]'hk + 1)).sum = L.sum + 1 := by
  induction L generalizing k with
  | nil => simp at hk
  | cons a as ihL =>
    cases k with
    | zero =>
      simp only [List.set_cons_zero, List.getElem_cons_zero, List.sum_cons]
      omega
    | succ k' =>
      have h1 := ihL k' (Nat.lt_of_succ_lt_succ hk)
      simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ] at h1 ⊢
      omega

private theorem getElem_length_of_map_length_eq {α β : Type*} {Q : List (List β)}
    {P : List (List α)} (hsh : Q.map List.length = P.map List.length)
    {k : ℕ} (hkQ : k < Q.length) (hkP : k < P.length) :
    (Q[k]'hkQ).length = (P[k]'hkP).length := by
  have h := congrArg (fun L => L[k]?) hsh
  simp only [List.getElem?_map, List.getElem?_eq_getElem hkQ, List.getElem?_eq_getElem hkP,
    Option.map_some, Option.some.injEq] at h
  exact h

/-- Inserting an entry into a valid tableau increases its total box count by `1`. -/
theorem insertP_sum_length {α : Type*} [LinearOrder α] (strict : Bool)
    (P : List (List α)) (p : α) (hP : ValidTab strict P) :
    ((insertP strict P p).map List.length).sum = (P.map List.length).sum + 1 := by
  obtain ⟨_, hr_le, hr_lt, hr_eq, _⟩ := insertP_spec strict P p hP
  by_cases hlt : (insertPos strict P p).fst < P.length
  · obtain ⟨hc_eq, hmap_eq⟩ := hr_lt hlt
    rw [hmap_eq]
    have h1 := list_sum_set_succ (P.map List.length) (insertPos strict P p).fst (by simpa using hlt)
    simpa [hc_eq] using h1
  · rw [(hr_eq (le_antisymm hr_le (not_lt.mp hlt))).right, List.sum_append, List.sum_singleton]

private theorem foldRsk_spec {α β : Type*} [LinearOrder α] [LinearOrder β] (strict : Bool)
    (bw : List (β × α)) (hbw : bw.Pairwise (biwordRel strict)) :
    let pq := foldRsk strict bw
    ValidTab strict pq.fst ∧ ValidTab true pq.snd ∧
    pq.snd.map List.length = pq.fst.map List.length ∧
    (pq.fst.map List.length).sum = bw.length ∧
    (∀ a : α, (pq.fst.map (·.count a)).sum = (bw.map Prod.snd).count a) ∧
    (∀ b : β, (pq.snd.map (·.count b)).sum = (bw.map Prod.fst).count b) ∧
    (∀ (q : β) (p : α), (∀ qp ∈ bw, biwordRel strict qp (q, p)) →
      QMaxColLt pq.snd q (insertPos strict pq.fst p).snd) ∧
    unfoldRskAux strict bw.length pq.fst pq.snd = bw := by
  induction bw using List.reverseRecOn with
  | nil =>
    exact ⟨validTab_nil strict, validTab_nil true, rfl, rfl, fun _ => rfl, fun _ => rfl,
      fun _ _ _ => ⟨fun _ h => by simp [foldRsk] at h, fun _ hi => by simp [foldRsk] at hi⟩, rfl⟩
  | append_singleton bw₀ qp ih =>
    rcases qp with ⟨q, p⟩
    have hbw_split := List.pairwise_append.mp hbw
    have hall_qp : ∀ x ∈ bw₀, biwordRel strict x (q, p) :=
      fun x hx => hbw_split.right.right x hx (q, p) List.mem_cons_self
    obtain ⟨hP, hQ, hsh, hlen_sum, hcntP, hcntQ, hmax_fn, hunfold⟩ := ih hbw_split.left
    let P := (foldRsk strict bw₀).fst
    let Q := (foldRsk strict bw₀).snd
    have hsh_PQ : Q.map List.length = P.map List.length := hsh
    have hlen_PQ : Q.length = P.length := by
      have := congrArg List.length hsh_PQ
      simpa using this
    have hstep : foldRsk strict (bw₀ ++ [(q, p)]) =
        (insertP strict P p, appendAtRow (insertPos strict P p).fst q Q) := by
      rw [foldRsk_append_singleton, rskInsertStep_eq strict P Q hlen_PQ q p]
    obtain ⟨hP', hr_le, hr_lt, hr_eq, hcntP'⟩ := insertP_spec strict P p hP
    let rIns := (insertPos strict P p).fst
    have hsh' : (appendAtRow rIns q Q).map List.length = (insertP strict P p).map List.length := by
      rw [appendAtRow_map_length rIns q Q (by omega)]
      by_cases hlt : rIns < P.length
      · have hltQ : rIns < Q.length := by omega
        obtain ⟨hc_eq, hmap_eq⟩ := hr_lt hlt
        have hlen_row : (Q[rIns]'hltQ).length = (P[rIns]'hlt).length :=
          getElem_length_of_map_length_eq hsh_PQ hltQ hlt
        rw [dite_eq_left hltQ, hsh_PQ, hlen_row, hmap_eq, hc_eq]
      · have hltQ : ¬ rIns < Q.length := by omega
        rw [dite_eq_right hltQ, hsh_PQ, (hr_eq (by omega)).right]
    have hcNew : (insertPos strict P p).snd =
        if h : rIns < Q.length then Q[rIns].length else 0 := by
      by_cases hlt : rIns < P.length
      · have hltQ : rIns < Q.length := by omega
        rw [dite_eq_left hltQ, getElem_length_of_map_length_eq hsh_PQ hltQ hlt]
        exact (hr_lt hlt).left
      · have hltQ : ¬ rIns < Q.length := by omega
        rw [dite_eq_right hltQ]
        exact (hr_eq (by omega)).left
    have hmaxQ : QMaxColLt Q q (insertPos strict P p).snd := hmax_fn q p hall_qp
    have hQ' : ValidTab true (appendAtRow rIns q Q) :=
      appendAtRow_validTab hQ (by omega) (hsh'.symm ▸ hP'.left) hcNew hmaxQ
    have hsum' : ((insertP strict P p).map List.length).sum = (bw₀ ++ [(q, p)]).length := by
      rw [insertP_sum_length strict P p hP, hlen_sum, List.length_append, List.length_singleton]
    have hmax_next : ∀ (q' : β) (p' : α),
        (∀ x ∈ bw₀ ++ [(q, p)], biwordRel strict x (q', p')) →
        QMaxColLt (appendAtRow rIns q Q) q' (insertPos strict (insertP strict P p) p').snd := by
      intro q' p' hall'
      have hrel_last : biwordRel strict (q, p) (q', p') :=
        hall' (q, p) (List.mem_append_right _ List.mem_cons_self)
      have hQ'_len := appendAtRow_length rIns q Q (by omega)
      have hle_q : ∀ row ∈ appendAtRow rIns q Q, ∀ x ∈ row, x ≤ q := by
        intro row hrow x hx
        rcases mem_appendAtRow (by omega) hrow hx with rfl | ⟨row', hrow', hx'⟩
        · exact le_rfl
        · exact hmaxQ.left row' hrow' x hx'
      have hq_le_q' : q ≤ q' := biwordRel_fst_le hrel_last
      refine ⟨fun row hrow x hx => (hle_q row hrow x hx).trans hq_le_q', fun i hi c hc hval => ?_⟩
      rcases hrel_last with hq_lt | ⟨rfl, hp_rel⟩
      · exact absurd hq_lt
          (not_lt_of_ge (hval ▸ hle_q _ (List.getElem_mem hi) _ (List.getElem_mem hc)))
      · have hc_lt_c' := (insertPos_path_comparison strict P p p' hP hp_rel).right
        by_cases hir : i = rIns
        · subst i
          by_cases hltQ : rIns < Q.length
          · rw [appendAtRow_getElem_eq_lt rIns q Q hltQ, List.length_append,
              List.length_singleton] at hc
            simp only [hltQ, ↓reduceDIte] at hcNew
            omega
          · have heqQ : rIns = Q.length := by omega
            have hrow_s : (appendAtRow rIns q Q)[rIns]'hi = [q] := by
              simpa only [heqQ] using appendAtRow_getElem_eq_len q Q
            rw [hrow_s, List.length_singleton] at hc
            simp only [hltQ, ↓reduceDIte] at hcNew
            omega
        · have hiQ : i < Q.length := by split_ifs at hQ'_len <;> omega
          have hrow_eq : (appendAtRow rIns q Q)[i]'hi = Q[i] :=
            appendAtRow_getElem_of_ne rIns q Q (by omega) hiQ hir
          have hvalQ : (Q[i]'hiQ)[c]'(hrow_eq ▸ hc) = q := by
            simpa [hrow_eq] using hval
          exact lt_trans (hmaxQ.right i hiQ c (hrow_eq ▸ hc) hvalQ) hc_lt_c'
    have hunstep : rskUninsertStep strict (insertP strict P p) (appendAtRow rIns q Q) =
        some ((P, Q), (q, p)) := by
      unfold rskUninsertStep
      rw [maxRowIdx_appendAtRow _ _ q Q hQ (by omega) (hsh'.symm ▸ hP'.left) hcNew hmaxQ]
      dsimp only
      rw [unbumpFromRow_insertP strict P p hP]
      dsimp only
      rw [popCornerRow_appendAtRow _ q Q (fun r hr => hQ.left.right _ (List.mem_map_of_mem hr))
        (by omega)]
    rw [hstep]
    refine ⟨hP', hQ', hsh', hsum', fun a => ?_, fun b => ?_, hmax_next, ?_⟩
    · rw [hcntP' a, hcntP a, List.map_append, List.map_singleton, List.count_append,
        List.count_singleton]
      simp [beq_iff_eq]
    · rw [appendAtRow_count _ q Q (by omega) b, hcntQ b, List.map_append, List.map_singleton,
        List.count_append, List.count_singleton]
      simp [beq_iff_eq]
    · rw [List.length_append, List.length_singleton]
      unfold unfoldRskAux
      rw [hunstep]
      exact congrArg (· ++ [(q, p)]) hunfold

private theorem unfoldRsk_spec {α β : Type*} [LinearOrder α] [LinearOrder β] (strict : Bool)
    (N : ℕ) (P : List (List α)) (Q : List (List β))
    (hP : ValidTab strict P) (hQ : ValidTab true Q)
    (hsh : Q.map List.length = P.map List.length) (hN : (P.map List.length).sum = N) :
    let bw := unfoldRskAux strict N P Q
    bw.length = N ∧ bw.Pairwise (biwordRel strict) ∧ foldRsk strict bw = (P, Q) := by
  have hcorn_trans : ∀ {P1 : List (List α)} {Q1 : List (List β)} {r1 : ℕ}
      (hsh1 : Q1.map List.length = P1.map List.length) (hrQ1 : r1 < Q1.length)
      (hrP1 : r1 < P1.length),
      (r1 + 1 = Q1.length ∨
        ∀ h : r1 + 1 < Q1.length, Q1[r1 + 1].length < (Q1[r1]'hrQ1).length) →
      (r1 + 1 = P1.length ∨
        ∀ h : r1 + 1 < P1.length, P1[r1 + 1].length < (P1[r1]'hrP1).length) := by
    intro P1 Q1 r1 hsh1 hrQ1 hrP1 hcorn1
    have hlen1 : Q1.length = P1.length := by
      have := congrArg List.length hsh1
      simpa using this
    rcases hcorn1 with h1 | h2
    · exact Or.inl (by omega)
    · refine Or.inr fun h => ?_
      have hlt := h2 (by omega)
      rw [getElem_length_of_map_length_eq hsh1 (by omega) h,
        getElem_length_of_map_length_eq hsh1 hrQ1 hrP1] at hlt
      exact hlt
  induction N generalizing P Q with
  | zero =>
    have hP_nil : P = [] := by
      cases P with
      | nil => rfl
      | cons rP restP =>
        have hrP := hP.left.right rP.length (by simp)
        simp only [List.map_cons, List.sum_cons] at hN
        omega
    have hQ_nil : Q = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg List.length hsh
      simpa [hP_nil] using this)
    subst hP_nil hQ_nil
    exact ⟨rfl, List.Pairwise.nil, rfl⟩
  | succ N ih =>
    have hP_ne : P ≠ [] := fun h0 => by
      subst h0
      simp at hN
    have hlen_QP : Q.length = P.length := by
      have := congrArg List.length hsh
      simpa using this
    have hQ_ne : Q ≠ [] := fun h0 =>
      hP_ne (List.eq_nil_of_length_eq_zero (by simpa [h0] using hlen_QP.symm))
    obtain ⟨r, q, hmax, hrQ, hlast, hleQ, hltQ, hcornQ⟩ := maxRowIdx_spec Q hQ hQ_ne
    have hrP : r < P.length := by omega
    have hcornP := hcorn_trans hsh hrQ hrP hcornQ
    obtain ⟨P₀, p, hubP, hP₀_val, hinsP, hposP, hrelP⟩ :=
      unbumpFromRow_spec strict r P hP hrP hcornP
    obtain ⟨hQ₀_val, happQ, hshQ₀, hmemQ₀, hltQ₀⟩ :=
      popCornerRow_spec r Q hQ hrQ hcornQ hlast
    let Q₀ := popCornerRow r Q
    have hsh₀ : Q₀.map List.length = P₀.map List.length := by
      have hshP := insertP_spec strict P₀ p hP₀_val
      rw [hinsP, hposP] at hshP
      have hrP_len := getElem_length_of_map_length_eq hsh hrQ hrP
      rw [hshQ₀]
      by_cases hlen1 : (Q[r]'hrQ).length ≤ 1
      · simp only [hlen1, ↓reduceIte]
        have hlen1P : (P[r]'hrP).length = 1 := by
          have := hP.left.right _ (List.mem_map_of_mem (List.getElem_mem hrP))
          omega
        have hr_eq_P₀ : r = P₀.length := by
          by_contra hne
          have hlt_P₀ : r < P₀.length := lt_of_le_of_ne hshP.right.left hne
          have hlen_set : (P[r]'hrP).length - 1 = (P₀[r]'hlt_P₀).length :=
            (hshP.right.right.left hlt_P₀).left
          have hpos_P₀ : 1 ≤ (P₀[r]'hlt_P₀).length :=
            hP₀_val.left.right _ (List.mem_map_of_mem (List.getElem_mem hlt_P₀))
          omega
        have hmap_P := (hshP.right.right.right.left hr_eq_P₀).right
        have hdrop : (P.map List.length).dropLast = P₀.map List.length := by
          rw [hmap_P, List.dropLast_append_of_ne_nil (List.cons_ne_nil 1 []),
            List.dropLast_singleton, List.append_nil]
        rw [← hdrop, ← hsh, List.map_dropLast]
      · simp only [hlen1, ↓reduceIte]
        have hr_lt_P₀ : r < P₀.length := by
          by_contra hge
          have h0 :=
            (hshP.right.right.right.left (le_antisymm hshP.right.left (not_lt.mp hge))).left
          omega
        obtain ⟨hc_eq, hmap_P⟩ := hshP.right.right.left hr_lt_P₀
        rw [hsh, hmap_P, List.set_set, hrP_len]
        have hP₀_r : (P₀.map List.length)[r]'(by simpa using hr_lt_P₀) = (P[r]'hrP).length - 1 := by
          simp [← hc_eq]
        rw [← hP₀_r, List.set_getElem_self]
    have hN₀ : (P₀.map List.length).sum = N := by
      have h1 := insertP_sum_length strict P₀ p hP₀_val
      rw [hinsP, hN] at h1
      omega
    obtain ⟨hbw₀_len, hbw₀_pw, hbw₀_fold⟩ := ih P₀ Q₀ hP₀_val hQ₀_val hsh₀ hN₀
    have hunfold_eq : unfoldRskAux strict (N + 1) P Q =
        unfoldRskAux strict N P₀ Q₀ ++ [(q, p)] := by
      simp [unfoldRskAux, rskUninsertStep, hmax, hubP, Q₀]
    have hlen_Q₀P₀ : Q₀.length = P₀.length := by
      have := congrArg List.length hsh₀
      simpa using this
    refine ⟨by rw [hunfold_eq, List.length_append, List.length_singleton, hbw₀_len], ?_, by
      rw [hunfold_eq, foldRsk_append_singleton, hbw₀_fold,
        rskInsertStep_eq strict P₀ Q₀ hlen_Q₀P₀ q p, hinsP, hposP, happQ]⟩
    rw [hunfold_eq, List.pairwise_append]
    refine ⟨hbw₀_pw, by simp, fun qp₁ hqp₁ qp₂ hqp₂ => ?_⟩
    rw [List.mem_singleton.mp hqp₂]
    cases hN_cases : N with
    | zero =>
      subst hN_cases
      simp [unfoldRskAux] at hqp₁
    | succ N' =>
      have hP₀_ne : P₀ ≠ [] := fun h0 => by
        subst h0
        simp [hN_cases] at hN₀
      have hQ₀_ne : Q₀ ≠ [] := fun h0 =>
        hP₀_ne (List.eq_nil_of_length_eq_zero (by simpa [h0] using hlen_Q₀P₀.symm))
      obtain ⟨r₁, q₁, hmax₁, hrQ₁, hlast₁, _, _, hcornQ₁⟩ := maxRowIdx_spec Q₀ hQ₀_val hQ₀_ne
      have hrP₁ : r₁ < P₀.length := by omega
      obtain ⟨P₁, p₁, hubP₁, _, _, _, _⟩ :=
        unbumpFromRow_spec strict r₁ P₀ hP₀_val hrP₁ (hcorn_trans hsh₀ hrQ₁ hrP₁ hcornQ₁)
      have hbw₀_split : unfoldRskAux strict N P₀ Q₀ =
          unfoldRskAux strict N' P₁ (popCornerRow r₁ Q₀) ++ [(q₁, p₁)] := by
        simp [hN_cases, unfoldRskAux, rskUninsertStep, hmax₁, hubP₁]
      have hrel_last : biwordRel strict (q₁, p₁) (q, p) := by
        have hq₁_mem : q₁ ∈ Q₀[r₁]'hrQ₁ := List.mem_of_getLast? hlast₁
        obtain ⟨row', hrow', hq₁_in⟩ := hmemQ₀ (Q₀[r₁]'hrQ₁) (List.getElem_mem hrQ₁) q₁ hq₁_mem
        rcases lt_or_eq_of_le (hleQ row' hrow' q₁ hq₁_in) with hlt | rfl
        · exact Or.inl hlt
        · refine Or.inr ⟨rfl, hrelP r₁ P₁ p₁ ?_ hubP₁⟩
          by_contra hlt_r
          have hr₁_lt : r₁ < r := not_le.mp hlt_r
          rw [hltQ₀ r₁ hr₁_lt hrQ₁] at hq₁_mem
          exact lt_irrefl q₁ (hltQ r₁ hr₁_lt q₁ hq₁_mem)
      rw [hbw₀_split] at hqp₁ hbw₀_pw
      rcases List.mem_append.mp hqp₁ with h1 | h2
      · exact biwordRel_trans
          ((List.pairwise_append.mp hbw₀_pw).right.right qp₁ h1 (q₁, p₁) List.mem_cons_self)
          hrel_last
      · rw [List.mem_singleton.mp h2]
        exact hrel_last

private def ValidTabPair (strict : Bool) (m n N : ℕ) : Type :=
  { pq : List (List (Fin n)) × List (List (Fin m)) //
      ValidTab strict pq.fst ∧ ValidTab true pq.snd ∧
      pq.snd.map List.length = pq.fst.map List.length ∧
      (pq.fst.map List.length).sum = N }

private def biwordToTabEquiv (strict : Bool) (m n N : ℕ) :
    { bw : List (Fin m × Fin n) // bw.length = N ∧ bw.Pairwise (biwordRel strict) } ≃
      ValidTabPair strict m n N where
  toFun bw :=
    let h := foldRsk_spec strict bw.val bw.property.right
    ⟨foldRsk strict bw.val, h.left, h.right.left, h.right.right.left,
      h.right.right.right.left.trans bw.property.left⟩
  invFun pq :=
    let h := unfoldRsk_spec strict N pq.val.fst pq.val.snd
      pq.property.left pq.property.right.left pq.property.right.right.left
      pq.property.right.right.right
    ⟨unfoldRskAux strict N pq.val.fst pq.val.snd, h.left, h.right.left⟩
  left_inv bw := by
    apply Subtype.ext
    have h :=
      (foldRsk_spec strict bw.val bw.property.right).right.right.right.right.right.right.right
    simpa [bw.property.left] using h
  right_inv pq := by
    apply Subtype.ext
    exact (unfoldRsk_spec strict N pq.val.fst pq.val.snd
      pq.property.left pq.property.right.left pq.property.right.right.left
      pq.property.right.right.right).right.right

/-! #### Matrix ↔ biword and list-tableau ↔ SSYT equivalences -/

private theorem list_eq_of_pairwise_biwordRel_true_of_count_eq {m n : ℕ}
    {l₁ l₂ : List (Fin m × Fin n)}
    (h₁ : l₁.Pairwise (biwordRel true)) (h₂ : l₂.Pairwise (biwordRel true))
    (hcnt : ∀ p : Fin m × Fin n, l₁.count p = l₂.count p) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs =>
      have hc := hcnt b
      simp at hc
  | cons a as ih =>
    cases l₂ with
    | nil =>
      have hc := hcnt a
      simp at hc
    | cons b bs =>
      have ha_in : a ∈ b :: bs := List.count_pos_iff.mp (by rw [← hcnt a]; simp)
      have hb_in : b ∈ a :: as := List.count_pos_iff.mp (by rw [hcnt b]; simp)
      have hab : a = b := by
        have hle1 : biwordRel true a b := by
          rcases List.mem_cons.mp hb_in with rfl | hb'
          · exact Or.inr ⟨rfl, le_rfl⟩
          · exact (List.pairwise_cons.mp h₁).left b hb'
        have hle2 : biwordRel true b a := by
          rcases List.mem_cons.mp ha_in with rfl | ha'
          · exact Or.inr ⟨rfl, le_rfl⟩
          · exact (List.pairwise_cons.mp h₂).left a ha'
        rcases hle1 with h1 | ⟨hf1, hs1⟩ <;> rcases hle2 with h2 | ⟨hf2, hs2⟩
        · exact absurd (lt_trans h1 h2) (lt_irrefl _)
        · exact absurd (hf2 ▸ h1) (lt_irrefl _)
        · exact absurd (hf1 ▸ h2) (lt_irrefl _)
        · exact Prod.ext hf1 (le_antisymm hs1 hs2)
      subst hab
      congr 1
      refine ih (List.pairwise_cons.mp h₁).right (List.pairwise_cons.mp h₂).right fun p => ?_
      have hc := hcnt p
      simp only [List.count_cons] at hc
      omega

private theorem list_eq_of_pairwise_biwordRel_false_of_mem_iff {m n : ℕ}
    {l₁ l₂ : List (Fin m × Fin n)}
    (h₁ : l₁.Pairwise (biwordRel false)) (h₂ : l₂.Pairwise (biwordRel false))
    (hmem : ∀ p : Fin m × Fin n, p ∈ l₁ ↔ p ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs => exact absurd ((hmem b).mpr List.mem_cons_self) (by simp)
  | cons a as ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp List.mem_cons_self) (by simp)
    | cons b bs =>
      have ha_in : a ∈ b :: bs := (hmem a).mp List.mem_cons_self
      have hb_in : b ∈ a :: as := (hmem b).mpr List.mem_cons_self
      have hab : a = b := by
        by_contra hne
        have h1 : biwordRel false a b :=
          (List.pairwise_cons.mp h₁).left b ((List.mem_cons.mp hb_in).resolve_left (Ne.symm hne))
        have h2 : biwordRel false b a :=
          (List.pairwise_cons.mp h₂).left a ((List.mem_cons.mp ha_in).resolve_left hne)
        rcases h1 with hlt1 | ⟨hf1, hs1⟩ <;> rcases h2 with hlt2 | ⟨hf2, hs2⟩
        · exact lt_irrefl _ (lt_trans hlt1 hlt2)
        · exact lt_irrefl _ (hf2 ▸ hlt1)
        · exact lt_irrefl _ (hf1 ▸ hlt2)
        · exact lt_irrefl _ (lt_trans hs1 hs2)
      subst hab
      congr 1
      have ha_not_as : a ∉ as := fun h => by
        rcases (List.pairwise_cons.mp h₁).left a h with hlt | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt
      have ha_not_bs : a ∉ bs := fun h => by
        rcases (List.pairwise_cons.mp h₂).left a h with hlt | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt
      refine ih (List.pairwise_cons.mp h₁).right (List.pairwise_cons.mp h₂).right fun p => ?_
      by_cases hpa : p = a
      · subst hpa
        exact ⟨fun h => absurd h ha_not_as, fun h => absurd h ha_not_bs⟩
      · simpa only [List.mem_cons, hpa, false_or] using hmem p

private theorem list_sum_map_finRange {m : ℕ} (f : Fin m → ℕ) :
    ((List.finRange m).map f).sum = ∑ i : Fin m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    exact congrArg (f 0 + ·) (ih (fun i : Fin m => f i.succ))

private theorem matrixBiword_count {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ)
    (i : Fin m) (j : Fin n) :
    (matrixBiword A).count (i, j) = A i j := by
  unfold matrixBiword
  rw [List.count_flatMap, list_sum_map_finRange, Finset.sum_eq_single i]
  · dsimp only [Function.comp_def]
    rw [List.count_flatMap, list_sum_map_finRange, Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      have hne : (i, j') ≠ (i, j) := fun h => hj' (Prod.ext_iff.mp h).right
      simp [List.count_replicate, hne]
    · exact fun h => absurd (Finset.mem_univ _) h
  · intro i' _ hi'
    dsimp only [Function.comp_def]
    rw [List.count_flatMap, list_sum_map_finRange]
    refine Finset.sum_eq_zero fun j' _ => ?_
    have hne : (i', j') ≠ (i, j) := fun h => hi' (Prod.ext_iff.mp h).left
    simp [List.count_replicate, hne]
  · exact fun h => absurd (Finset.mem_univ _) h

private theorem matrixBiword_length {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    (matrixBiword A).length = ∑ i : Fin m, ∑ j : Fin n, A i j := by
  unfold matrixBiword
  rw [List.length_flatMap, list_sum_map_finRange]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.length_flatMap, list_sum_map_finRange]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

private theorem matrixBiword_pairwise {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    (matrixBiword A).Pairwise (biwordRel true) := by
  unfold matrixBiword
  rw [List.pairwise_flatMap]
  refine ⟨fun i _ => ?_, (List.pairwise_lt_finRange m).imp fun {i₁ i₂} hi x hx y hy => ?_⟩
  · rw [List.pairwise_flatMap]
    refine ⟨fun j _ => List.pairwise_replicate.mpr (Or.inr (Or.inr ⟨rfl, le_rfl⟩)),
      (List.pairwise_lt_finRange n).imp fun {j₁ j₂} hj x hx y hy => ?_⟩
    rw [(List.mem_replicate.mp hx).right, (List.mem_replicate.mp hy).right]
    exact Or.inr ⟨rfl, le_of_lt hj⟩
  · rcases List.mem_flatMap.mp hx with ⟨j₁, _, hx⟩
    rcases List.mem_flatMap.mp hy with ⟨j₂, _, hy⟩
    rw [(List.mem_replicate.mp hx).right, (List.mem_replicate.mp hy).right]
    exact Or.inl hi

private theorem list_count_eq_sum_fin {m n : ℕ} (bw : List (Fin m × Fin n)) :
    ∑ i : Fin m, ∑ j : Fin n, bw.count (i, j) = bw.length := by
  induction bw with
  | nil => simp
  | cons p rest ih =>
    simp only [List.count_cons, List.length_cons, Finset.sum_add_distrib, ih]
    have h1 : ∑ i : Fin m, ∑ j : Fin n, (if (p == (i, j)) = true then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single p.fst]
      · rw [Finset.sum_eq_single p.snd]
        · simp
        · intro j _ hj
          simp [beq_iff_eq, Prod.ext_iff, Ne.symm hj]
        · exact fun h => absurd (Finset.mem_univ _) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [beq_iff_eq, Prod.ext_iff, Ne.symm hi]
      · exact fun h => absurd (Finset.mem_univ _) h
    omega

private theorem list_map_count_eq_sum {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    [Fintype γ] (e : α ≃ γ × β) (bw : List α) (b : β) :
    (bw.map (fun x => (e x).snd)).count b = ∑ c : γ, bw.count (e.symm (c, b)) := by
  induction bw with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.count_cons, Finset.sum_add_distrib, ih]
    congr 1
    by_cases hpb : (e p).snd = b
    · rw [Finset.sum_eq_single (e p).fst]
      · have hp : e.symm ((e p).fst, b) = p := hpb ▸ e.symm_apply_apply p
        simp [hp, hpb]
      · intro c _ hc
        have hne : p ≠ e.symm (c, b) := fun h => hc (by
          have := congrArg (fun x => (e x).fst) h
          simpa using this.symm)
        simp [beq_iff_eq, hne]
      · exact fun h => absurd (Finset.mem_univ _) h
    · have h0 : ∑ c : γ, (if (p == e.symm (c, b)) = true then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun c _ => by
          have hne : p ≠ e.symm (c, b) := fun h => hpb (by
            have := congrArg (fun x => (e x).snd) h
            simpa using this)
          simp [beq_iff_eq, hne]
      rw [h0]
      simp [beq_iff_eq, hpb]

private theorem matrixBiword_map_snd_count {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (j : Fin n) :
    ((matrixBiword A).map Prod.snd).count j = ∑ i : Fin m, A i j := by
  have h := list_map_count_eq_sum (Equiv.refl (Fin m × Fin n)) (matrixBiword A) j
  simpa only [Equiv.refl_apply, Equiv.refl_symm] using
    h.trans (Finset.sum_congr rfl fun i _ => matrixBiword_count A i j)

private theorem matrixBiword_map_fst_count {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (i : Fin m) :
    ((matrixBiword A).map Prod.fst).count i = ∑ j : Fin n, A i j := by
  have h := list_map_count_eq_sum (Equiv.prodComm (Fin m) (Fin n)) (matrixBiword A) i
  simpa only [Equiv.prodComm_apply, Prod.snd_swap, Equiv.prodComm_symm, Prod.swap_prod_mk] using
    h.trans (Finset.sum_congr rfl fun j _ => matrixBiword_count A i j)

private def matrixBiwordEquiv (m n N : ℕ) :
    { A : Matrix (Fin m) (Fin n) ℕ // ∑ i : Fin m, ∑ j : Fin n, A i j = N } ≃
      { bw : List (Fin m × Fin n) // bw.length = N ∧ bw.Pairwise (biwordRel true) } where
  toFun A := ⟨matrixBiword A.val, (matrixBiword_length A.val).trans A.property,
    matrixBiword_pairwise A.val⟩
  invFun bw := ⟨fun i j => bw.val.count (i, j),
    (list_count_eq_sum_fin bw.val).trans bw.property.left⟩
  left_inv A := Subtype.ext (funext fun i => funext fun j => matrixBiword_count A.val i j)
  right_inv bw := Subtype.ext (list_eq_of_pairwise_biwordRel_true_of_count_eq
    (matrixBiword_pairwise _) bw.property.right fun ⟨i, j⟩ => matrixBiword_count _ i j)

private def boolMatrixBiword {m n : ℕ} (B : Matrix (Fin m) (Fin n) Bool) : List (Fin m × Fin n) :=
  (List.finRange m).flatMap fun i =>
    (List.finRange n).filterMap fun j => if B i j then some (i, j) else none

private theorem mem_boolMatrixBiword_iff {m n : ℕ} (B : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) (j : Fin n) :
    (i, j) ∈ boolMatrixBiword B ↔ B i j = true := by
  unfold boolMatrixBiword
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
  refine ⟨?_, fun hb => ⟨i, j, by simp [hb]⟩⟩
  rintro ⟨i', j', h⟩
  split_ifs at h with hb
  rcases Prod.ext_iff.mp (Option.some.inj h) with ⟨rfl, rfl⟩
  exact hb

private theorem boolMatrixBiword_pairwise {m n : ℕ} (B : Matrix (Fin m) (Fin n) Bool) :
    (boolMatrixBiword B).Pairwise (biwordRel false) := by
  unfold boolMatrixBiword
  rw [List.pairwise_flatMap]
  refine ⟨fun i _ => ?_, (List.pairwise_lt_finRange m).imp fun {i₁ i₂} hi x hx y hy => ?_⟩
  · rw [List.pairwise_filterMap]
    exact (List.pairwise_lt_finRange n).imp fun {j₁ j₂} hj x hx y hy => by
      split_ifs at hx hy
      rw [← Option.some.inj hx, ← Option.some.inj hy]
      exact Or.inr ⟨rfl, hj⟩
  · rcases List.mem_filterMap.mp hx with ⟨j₁, _, hx⟩
    rcases List.mem_filterMap.mp hy with ⟨j₂, _, hy⟩
    split_ifs at hx hy
    rw [← Option.some.inj hx, ← Option.some.inj hy]
    exact Or.inl hi

private theorem boolMatrixBiword_nodup {m n : ℕ} (B : Matrix (Fin m) (Fin n) Bool) :
    (boolMatrixBiword B).Nodup :=
  (boolMatrixBiword_pairwise B).imp fun {x y} h hxy => by
    subst hxy
    rcases h with hlt | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt

private theorem boolMatrixBiword_length {m n : ℕ} (B : Matrix (Fin m) (Fin n) Bool) :
    (boolMatrixBiword B).length =
      (Finset.univ.filter fun p : Fin m × Fin n => B p.fst p.snd = true).card := by
  have h1 : (boolMatrixBiword B).toFinset =
      Finset.univ.filter fun p : Fin m × Fin n => B p.fst p.snd = true := by
    ext ⟨i, j⟩
    simp [mem_boolMatrixBiword_iff]
  rw [← h1, List.toFinset_card_of_nodup (boolMatrixBiword_nodup B)]

private theorem boolMatrixBiword_map_snd_count {m n : ℕ} (B : Matrix (Fin m) (Fin n) Bool)
    (j : Fin n) :
    ((boolMatrixBiword B).map Prod.snd).count j =
      (Finset.univ.filter fun i : Fin m => B i j = true).card := by
  have h := list_map_count_eq_sum (Equiv.refl (Fin m × Fin n)) (boolMatrixBiword B) j
  simp only [Equiv.refl_apply, Equiv.refl_symm] at h
  rw [h, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(boolMatrixBiword_nodup B).count]
  simp [mem_boolMatrixBiword_iff]

private theorem boolMatrixBiword_map_fst_count {m n : ℕ} (B : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) :
    ((boolMatrixBiword B).map Prod.fst).count i =
      (Finset.univ.filter fun j : Fin n => B i j = true).card := by
  have h := list_map_count_eq_sum (Equiv.prodComm (Fin m) (Fin n)) (boolMatrixBiword B) i
  simp only [Equiv.prodComm_apply, Prod.snd_swap, Equiv.prodComm_symm, Prod.swap_prod_mk] at h
  rw [h, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(boolMatrixBiword_nodup B).count]
  simp [mem_boolMatrixBiword_iff]

private def boolMatrixBiwordEquiv (m n N : ℕ) :
    { B : Matrix (Fin m) (Fin n) Bool //
        (Finset.univ.filter fun p : Fin m × Fin n => B p.fst p.snd = true).card = N } ≃
      { bw : List (Fin m × Fin n) // bw.length = N ∧ bw.Pairwise (biwordRel false) } where
  toFun B := ⟨boolMatrixBiword B.val, (boolMatrixBiword_length B.val).trans B.property,
    boolMatrixBiword_pairwise B.val⟩
  invFun bw := ⟨fun i j => decide ((i, j) ∈ bw.val), by
    have hnd : bw.val.Nodup := bw.property.right.imp fun {x y} h hxy => by
      subst hxy
      rcases h with hlt | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt
    have h1 : bw.val.toFinset =
        Finset.univ.filter fun p : Fin m × Fin n => decide ((p.fst, p.snd) ∈ bw.val) = true := by
      ext ⟨i, j⟩
      simp
    rw [← h1, List.toFinset_card_of_nodup hnd, bw.property.left]⟩
  left_inv B := Subtype.ext (funext fun i => funext fun j => by simp [mem_boolMatrixBiword_iff])
  right_inv bw := Subtype.ext (list_eq_of_pairwise_biwordRel_false_of_mem_iff
    (boolMatrixBiword_pairwise _) bw.property.right fun ⟨i, j⟩ => by
      rw [mem_boolMatrixBiword_iff]
      simp)

theorem validTab_col_lt_of_lt {α : Type*} [LinearOrder α] {strict : Bool}
    {P : List (List α)} (hP : ValidTab strict P) {i₁ i₂ : ℕ} (hi1 : i₁ < P.length)
    (hi2 : i₂ < P.length) (hlt : i₁ < i₂) {c : ℕ} (hc1 : c < P[i₁].length)
    (hc2 : c < P[i₂].length) :
    colRel strict (P[i₁]'hi1)[c] (P[i₂]'hi2)[c] := by
  obtain ⟨d, hd⟩ : ∃ d, i₂ = i₁ + 1 + d := ⟨i₂ - i₁ - 1, by omega⟩
  induction d generalizing i₂ with
  | zero =>
    subst hd
    exact hP.right.right i₁ hi1 hi2 c hc1 hc2
  | succ d ih =>
    have hmid : i₁ + 1 + d < P.length := by omega
    have hcmid : c < P[i₁ + 1 + d].length :=
      lt_of_lt_of_le hc2 (validTab_row_len_ge hP (by omega) hi2)
    have h1 := ih hmid (by omega) hcmid rfl
    have h2 : colRel strict (P[i₁ + 1 + d]'hmid)[c] (P[i₂]'hi2)[c] := by
      subst hd
      exact hP.right.right (i₁ + 1 + d) hmid hi2 c hcmid hc2
    exact colRel_trans h1 h2

private def listTabToSSYT {n : ℕ} (P : List (List (Fin n))) (hP : ValidTab true P) :
    SSYT (P.map List.length) n :=
  ⟨fun c => (P[c.fst.val]'(by simpa using c.fst.isLt))[c.snd.val]'(by
      have h := c.snd.isLt; simpa using h), by
    rw [rskSsytFinset, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i c₁ c₂ hle => ?_, fun i₁ i₂ c₁ c₂ hlt heq => ?_⟩
    · have hpw := hP.right.left (P[i.val]'(by simpa using i.isLt)) (List.getElem_mem _)
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hpw c₁.val c₂.val (by simpa using c₁.isLt)
          (by simpa using c₂.isLt) hlt
    · rcases c₁ with ⟨c₁v, hc₁⟩
      rcases c₂ with ⟨c₂v, hc₂⟩
      dsimp only at heq
      subst heq
      exact validTab_col_lt_of_lt hP (by simpa using i₁.isLt) (by simpa using i₂.isLt)
        hlt (by simpa using hc₁) (by simpa using hc₂)⟩

/-- Transport a `ShapeCell` along an equality of shapes. -/
@[expose] def castShapeCell {sh₁ sh₂ : List ℕ} (h : sh₁ = sh₂) (c : ShapeCell sh₁) :
    ShapeCell sh₂ := h ▸ c

theorem castShapeCell_fst {sh₁ sh₂ : List ℕ} (h : sh₁ = sh₂) (c : ShapeCell sh₁) :
    (castShapeCell h c).fst.val = c.fst.val := by subst h; rfl

theorem castShapeCell_snd {sh₁ sh₂ : List ℕ} (h : sh₁ = sh₂) (c : ShapeCell sh₁) :
    (castShapeCell h c).snd.val = c.snd.val := by subst h; rfl

theorem list_getElem_getElem_congr {α : Type*} (L : List (List α))
    {i₁ i₂ j₁ j₂ : ℕ} (hi1 : i₁ < L.length) (hi2 : i₂ < L.length)
    (hj1 : j₁ < L[i₁].length) (hj2 : j₂ < L[i₂].length) (hi : i₁ = i₂) (hj : j₁ = j₂) :
    (L[i₁]'hi1)[j₁]'hj1 = (L[i₂]'hi2)[j₂]'hj2 := by
  subst hi; subst hj; rfl

theorem shapeCell_ext {lam : List ℕ} {c₁ c₂ : ShapeCell lam}
    (h1 : c₁.fst.val = c₂.fst.val) (h2 : c₁.snd.val = c₂.snd.val) : c₁ = c₂ := by
  rcases c₁ with ⟨i₁, j₁⟩
  rcases c₂ with ⟨i₂, j₂⟩
  have hi : i₁ = i₂ := Fin.ext h1
  subst hi
  exact Sigma.ext rfl (heq_of_eq (Fin.ext h2))

private def castSSYT {sh₁ sh₂ : List ℕ} {m : ℕ} (h : sh₁ = sh₂) (T : SSYT sh₁ m) : SSYT sh₂ m :=
  h ▸ T

private theorem castSSYT_apply {sh₁ sh₂ : List ℕ} {m : ℕ} (h : sh₁ = sh₂) (T : SSYT sh₁ m)
    (c : ShapeCell sh₂) : (castSSYT h T).val c = T.val (castShapeCell h.symm c) := by
  subst h
  rfl

private theorem castSSYT_weight {sh₁ sh₂ : List ℕ} {m : ℕ} (h : sh₁ = sh₂) (T : SSYT sh₁ m)
    (a : Fin m) : ssytCountWeight (castSSYT h T).val a = ssytCountWeight T.val a := by
  subst h
  rfl

private def ssytToListTab {n : ℕ} (lam : List ℕ) (T : ShapeCell lam → Fin n) :
    List (List (Fin n)) :=
  (List.finRange lam.length).map fun i => (List.finRange (lam.get i)).map fun c => T ⟨i, c⟩

private theorem ssytToListTab_castSSYT {sh₁ sh₂ : List ℕ} {m : ℕ} (h : sh₁ = sh₂)
    (T : SSYT sh₁ m) : ssytToListTab sh₂ (castSSYT h T).val = ssytToListTab sh₁ T.val := by
  subst h
  rfl

private theorem ssytToListTab_map_length {n : ℕ} (lam : List ℕ) (T : ShapeCell lam → Fin n) :
    (ssytToListTab lam T).map List.length = lam := by
  refine List.ext_getElem (by simp [ssytToListTab]) fun i hi1 hi2 => by
    simp [ssytToListTab]

private theorem ssytToListTab_validTab {N n : ℕ} (lam : PartitionShape N) (T : SSYT lam.val n) :
    ValidTab true (ssytToListTab lam.val T.val) := by
  obtain ⟨hpw, hpos, _⟩ := mem_partitionShapes_iff.mp lam.property
  have hT := (Finset.mem_filter.mp T.property).right
  refine ⟨(ssytToListTab_map_length lam.val T.val).symm ▸ (⟨hpw, hpos⟩ : IsPartitionList lam.val),
    fun row hrow => ?_, fun i hi1 hi2 c hc1 hc2 => ?_⟩
  · simp only [ssytToListTab, List.mem_map, List.mem_finRange, true_and] at hrow
    rcases hrow with ⟨i, rfl⟩
    rw [List.pairwise_iff_getElem]
    intro c₁ c₂ hc1 hc2 hlt
    simp only [List.length_map, List.length_finRange] at hc1 hc2
    simp only [List.getElem_map, List.getElem_finRange]
    exact hT.left i ⟨c₁, hc1⟩ ⟨c₂, hc2⟩ (le_of_lt hlt)
  · simp only [ssytToListTab, List.length_map, List.length_finRange] at hi1 hi2
    simp only [ssytToListTab, List.getElem_map, List.length_map, List.length_finRange] at hc1 hc2 ⊢
    have hc1' : c < lam.val.get ⟨i, hi1⟩ := by simpa [List.getElem_finRange] using hc1
    have hc2' : c < lam.val.get ⟨i + 1, hi2⟩ := by simpa [List.getElem_finRange] using hc2
    have h1 : T.val ⟨(List.finRange lam.val.length)[i]'(by simpa using hi1),
        (List.finRange _)[c]'(by simpa using hc1)⟩ = T.val ⟨⟨i, hi1⟩, ⟨c, hc1'⟩⟩ :=
      congrArg T.val (shapeCell_ext (by simp) (by simp))
    have h2 : T.val ⟨(List.finRange lam.val.length)[i + 1]'(by simpa using hi2),
        (List.finRange _)[c]'(by simpa using hc2)⟩ = T.val ⟨⟨i + 1, hi2⟩, ⟨c, hc2'⟩⟩ :=
      congrArg T.val (shapeCell_ext (by simp) (by simp))
    rw [h1, h2]
    exact hT.right ⟨i, hi1⟩ ⟨i + 1, hi2⟩ ⟨c, hc1'⟩ ⟨c, hc2'⟩
      (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)) rfl

private theorem ssytToListTab_listTabToSSYT {n : ℕ} (P : List (List (Fin n)))
    (hP : ValidTab true P) :
    ssytToListTab (P.map List.length) (listTabToSSYT P hP).val = P := by
  refine List.ext_getElem (by simp [ssytToListTab]) fun i hi1 hi2 => ?_
  refine List.ext_getElem (by simp [ssytToListTab]) fun j hj1 hj2 => ?_
  simp [ssytToListTab, listTabToSSYT]

private theorem card_shapeCell_eq_sum_count {n : ℕ} (P : List (List (Fin n))) (a : Fin n) :
    (Finset.univ.filter fun c : ShapeCell (P.map List.length) =>
      (P[c.fst.val]'(by simpa using c.fst.isLt))[c.snd.val]'(by simpa using c.snd.isLt) = a).card =
    (P.map (·.count a)).sum := by
  have hcard : (Finset.univ.filter fun c : ShapeCell (P.map List.length) =>
        (P[c.fst.val]'(by simpa using c.fst.isLt))[c.snd.val]'(by simpa using c.snd.isLt) =
          a).card =
      ∑ i : Fin (P.map List.length).length,
        (Finset.univ.filter fun c : Fin ((P.map List.length).get i) =>
          (P[i.val]'(by simpa using i.isLt))[c.val]'(by simpa using c.isLt) = a).card := by
    simp only [Finset.card_filter, Fintype.sum_sigma]
  rw [hcard, list_sum_eq_sum_fin]
  have hlen : (P.map List.length).length = (P.map (·.count a)).length := by simp
  refine Finset.sum_bij (fun i _ => Fin.cast hlen i) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun j _ => ⟨Fin.cast hlen.symm j, Finset.mem_univ _, Fin.ext rfl⟩) fun i _ => ?_
  simp only [List.getElem_map, Fin.val_cast]
  rw [List.count_eq_countP, list_countP_eq_card_fin]
  refine Finset.card_bij (fun c _ => ⟨c.val, by simpa using c.isLt⟩)
    (fun c hc => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at hc ⊢
      exact hc)
    (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun c hc => ⟨⟨c.val, by simp⟩, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at hc ⊢
      exact hc, Fin.ext rfl⟩)

private theorem listTabToSSYT_count {n : ℕ} (P : List (List (Fin n))) (hP : ValidTab true P)
    (a : Fin n) :
    ssytCountWeight (listTabToSSYT P hP).val a = (P.map (·.count a)).sum :=
  card_shapeCell_eq_sum_count P a

private def listTabToConjSSYT {N n : ℕ} (P : List (List (Fin n))) (hP : ValidTab false P)
    (_hN : (P.map List.length).sum = N) :
    SSYT (conjShape (P.map List.length)) n :=
  ⟨fun c =>
    have hex := lt_getElem_of_lt_conjShape hP.left.left c.fst.isLt c.snd.isLt
    (P[c.snd.val]'(by simpa using hex.fst))[c.fst.val]'(by simpa using hex.snd), by
    rw [rskSsytFinset, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun j i₁ i₂ hle => ?_, fun j₁ j₂ i₁ i₂ hlt heq => ?_⟩
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · have h1 := lt_getElem_of_lt_conjShape hP.left.left j.isLt i₁.isLt
        have h2 := lt_getElem_of_lt_conjShape hP.left.left j.isLt i₂.isLt
        exact validTab_col_lt_of_lt hP (by simpa using h1.fst) (by simpa using h2.fst) hlt
          (by simpa using h1.snd) (by simpa using h2.snd)
    · have h1 := lt_getElem_of_lt_conjShape hP.left.left j₁.isLt i₁.isLt
      have h2 := lt_getElem_of_lt_conjShape hP.left.left j₂.isLt i₂.isLt
      have hpw := hP.right.left (P[i₁.val]'(by simpa using h1.fst)) (List.getElem_mem _)
      have hlt_row := List.pairwise_iff_getElem.mp hpw j₁.val j₂.val
        (by simpa using h1.snd) (by simpa [← heq] using h2.snd) hlt
      rcases i₁ with ⟨i₁v, hi₁⟩
      rcases i₂ with ⟨i₂v, hi₂⟩
      dsimp only at heq
      subst heq
      exact hlt_row⟩

private def conjSSYTToListTab {N n : ℕ} (lam : PartitionShape N)
    (T : SSYT (conjShape lam.val) n) : List (List (Fin n)) :=
  have hpw := (mem_partitionShapes_iff.mp lam.property).left
  (List.finRange lam.val.length).map fun i =>
    (List.finRange (lam.val.get i)).map fun (j : Fin (lam.val.get i)) =>
      have hcell := lt_conjShape_of_lt_getElem hpw i.isLt j.isLt
      T.val ⟨⟨j.val, hcell.fst⟩, ⟨i.val, hcell.snd⟩⟩

private theorem conjSSYTToListTab_map_length {N n : ℕ} (lam : PartitionShape N)
    (T : SSYT (conjShape lam.val) n) :
    (conjSSYTToListTab lam T).map List.length = lam.val := by
  refine List.ext_getElem (by simp [conjSSYTToListTab]) fun i hi1 hi2 => by
    simp [conjSSYTToListTab, List.get_eq_getElem]

private theorem conjSSYTToListTab_validTab {N n : ℕ} (lam : PartitionShape N)
    (T : SSYT (conjShape lam.val) n) :
    ValidTab false (conjSSYTToListTab lam T) := by
  obtain ⟨hpw, hpos, _⟩ := mem_partitionShapes_iff.mp lam.property
  have hT := (Finset.mem_filter.mp T.property).right
  have hcell_eq : ∀ {j i : ℕ} (hj : j < (conjShape lam.val).length)
      (hi : i < (conjShape lam.val).get ⟨j, hj⟩)
      (a : Fin (conjShape lam.val).length) (b : Fin ((conjShape lam.val).get a)),
      a.val = j → b.val = i → T.val ⟨a, b⟩ = T.val ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ :=
    fun _ _ _ _ ha hb => congrArg T.val (shapeCell_ext ha hb)
  refine ⟨(conjSSYTToListTab_map_length lam T).symm ▸ (⟨hpw, hpos⟩ : IsPartitionList lam.val),
    fun row hrow => ?_, fun i hi1 hi2 j hj1 hj2 => ?_⟩
  · simp only [conjSSYTToListTab, List.mem_map, List.mem_finRange, true_and] at hrow
    rcases hrow with ⟨i, rfl⟩
    rw [List.pairwise_iff_getElem]
    intro j₁ j₂ hj1 hj2 hlt
    simp only [List.length_map, List.length_finRange] at hj1 hj2
    simp only [List.getElem_map]
    obtain ⟨hj1', hi1'⟩ := lt_conjShape_of_lt_getElem hpw i.isLt hj1
    obtain ⟨hj2', hi2'⟩ := lt_conjShape_of_lt_getElem hpw i.isLt hj2
    dsimp only [rowRel, Bool.false_eq_true, ↓reduceIte]
    exact lt_of_eq_of_lt (hcell_eq hj1' hi1' _ _ (by simp) rfl)
      (lt_of_lt_of_eq (hT.right ⟨j₁, hj1'⟩ ⟨j₂, hj2'⟩ ⟨i.val, hi1'⟩ ⟨i.val, hi2'⟩
        (Fin.mk_lt_mk.mpr hlt) rfl) (hcell_eq hj2' hi2' _ _ (by simp) rfl).symm)
  · simp only [conjSSYTToListTab, List.length_map, List.length_finRange] at hi1 hi2
    simp only [conjSSYTToListTab, List.getElem_map, List.length_map, List.length_finRange]
      at hj1 hj2 ⊢
    obtain ⟨hj_c, hi1_c⟩ :=
      lt_conjShape_of_lt_getElem hpw hi1 (by simpa [List.getElem_finRange] using hj1)
    obtain ⟨_, hi2_c⟩ :=
      lt_conjShape_of_lt_getElem hpw hi2 (by simpa [List.getElem_finRange] using hj2)
    dsimp only [colRel, Bool.false_eq_true, ↓reduceIte]
    exact le_trans (le_of_eq (hcell_eq hj_c hi1_c _ _ (by simp) (by simp)))
      (le_trans (hT.left ⟨j, hj_c⟩ ⟨i, hi1_c⟩ ⟨i + 1, hi2_c⟩ (Fin.mk_le_mk.mpr (Nat.le_succ i)))
        (le_of_eq (hcell_eq hj_c hi2_c _ _ (by simp) (by simp)).symm))

private theorem listTabToConjSSYT_count {N n : ℕ} (P : List (List (Fin n)))
    (hP : ValidTab false P) (hN : (P.map List.length).sum = N) (a : Fin n) :
    ssytCountWeight (listTabToConjSSYT P hP hN).val a = (P.map (·.count a)).sum := by
  unfold ssytCountWeight
  have hbij : (Finset.univ.filter fun c : ShapeCell (conjShape (P.map List.length)) =>
        (listTabToConjSSYT P hP hN).val c = a).card =
      (Finset.univ.filter fun c : ShapeCell (P.map List.length) =>
        (P[c.fst.val]'(by simpa using c.fst.isLt))[c.snd.val]'(by simpa using c.snd.isLt) =
          a).card :=
    Finset.card_bij
      (fun c _ =>
        have hex := lt_getElem_of_lt_conjShape hP.left.left c.fst.isLt c.snd.isLt
        ⟨⟨c.snd.val, hex.fst⟩, ⟨c.fst.val, hex.snd⟩⟩)
      (fun c hc => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        exact hc)
      (fun c₁ _ c₂ _ h => shapeCell_ext
        (congrArg (fun x : ShapeCell (P.map List.length) => x.snd.val) h)
        (congrArg (fun x : ShapeCell (P.map List.length) => x.fst.val) h))
      (fun c hc => by
        obtain ⟨hj_lt, hi_lt⟩ := lt_conjShape_of_lt_getElem hP.left.left c.fst.isLt c.snd.isLt
        refine ⟨⟨⟨c.snd.val, hj_lt⟩, ⟨c.fst.val, hi_lt⟩⟩, ?_, shapeCell_ext rfl rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        exact hc)
  rw [hbij]
  exact card_shapeCell_eq_sum_count P a

private theorem sigma_ssytPair_ext {N m n : ℕ} {f : List ℕ → List ℕ}
    {lam₁ lam₂ : PartitionShape N} (hlam : lam₁ = lam₂)
    {P₁ : SSYT (f lam₁.val) n} {Q₁ : SSYT lam₁.val m}
    {P₂ : SSYT (f lam₂.val) n} {Q₂ : SSYT lam₂.val m}
    (hP : ∀ c : ShapeCell (f lam₁.val),
      P₁.val c = P₂.val (castShapeCell (congrArg (fun l : PartitionShape N => f l.val) hlam) c))
    (hQ : ∀ c : ShapeCell lam₁.val,
      Q₁.val c = Q₂.val (castShapeCell (congrArg Subtype.val hlam) c)) :
    (⟨lam₁, (P₁, Q₁)⟩ : Σ lam : PartitionShape N, SSYT (f lam.val) n × SSYT lam.val m) =
      ⟨lam₂, (P₂, Q₂)⟩ := by
  subst hlam
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext (funext hP)) (Subtype.ext (funext hQ))))

private def listTabPairToSSYTEquiv (m n N : ℕ) :
    ValidTabPair true m n N ≃
      Σ lam : PartitionShape N, SSYT lam.val n × SSYT lam.val m where
  toFun pq :=
    let lam : PartitionShape N := ⟨pq.val.fst.map List.length,
      mem_partitionShapes_iff.mpr ⟨pq.property.left.left.left, pq.property.left.left.right,
        pq.property.right.right.right⟩⟩
    ⟨lam, (listTabToSSYT pq.val.fst pq.property.left,
      castSSYT pq.property.right.right.left (listTabToSSYT pq.val.snd pq.property.right.left))⟩
  invFun s :=
    ⟨(ssytToListTab s.fst.val s.snd.fst.val, ssytToListTab s.fst.val s.snd.snd.val),
      ssytToListTab_validTab s.fst s.snd.fst, ssytToListTab_validTab s.fst s.snd.snd,
      by rw [ssytToListTab_map_length, ssytToListTab_map_length],
      by
        rw [ssytToListTab_map_length]
        exact (mem_partitionShapes_iff.mp s.fst.property).right.right⟩
  left_inv pq := Subtype.ext (Prod.ext
    (ssytToListTab_listTabToSSYT pq.val.fst pq.property.left)
    ((ssytToListTab_castSSYT pq.property.right.right.left _).trans
      (ssytToListTab_listTabToSSYT pq.val.snd pq.property.right.left)))
  right_inv := fun ⟨lam, (P, Q)⟩ => by
    refine sigma_ssytPair_ext (f := id)
      (Subtype.ext (ssytToListTab_map_length lam.val P.val)) (fun c => ?_) (fun c => ?_)
    · simp only [listTabToSSYT, ssytToListTab, List.getElem_map]
      refine congrArg P.val (shapeCell_ext ?_ ?_)
      · simp only [List.getElem_finRange]
        exact (castShapeCell_fst _ _).symm
      · simp only [List.getElem_finRange]
        exact (castShapeCell_snd _ _).symm
    · rw [castSSYT_apply]
      simp only [listTabToSSYT, ssytToListTab, List.getElem_map]
      refine congrArg Q.val (shapeCell_ext ?_ ?_)
      · simp only [List.getElem_finRange, Fin.val_cast]
        exact (castShapeCell_fst _ _).trans (castShapeCell_fst _ _).symm
      · simp only [List.getElem_finRange]
        exact (castShapeCell_snd _ _).trans (castShapeCell_snd _ _).symm

private def dualListTabPairToSSYTEquiv (m n N : ℕ) :
    ValidTabPair false m n N ≃
      Σ lam : PartitionShape N, SSYT (conjShape lam.val) n × SSYT lam.val m where
  toFun pq :=
    let lam : PartitionShape N := ⟨pq.val.fst.map List.length,
      mem_partitionShapes_iff.mpr ⟨pq.property.left.left.left, pq.property.left.left.right,
        pq.property.right.right.right⟩⟩
    ⟨lam, (listTabToConjSSYT pq.val.fst pq.property.left pq.property.right.right.right,
      castSSYT pq.property.right.right.left (listTabToSSYT pq.val.snd pq.property.right.left))⟩
  invFun s :=
    ⟨(conjSSYTToListTab s.fst s.snd.fst, ssytToListTab s.fst.val s.snd.snd.val),
      conjSSYTToListTab_validTab s.fst s.snd.fst, ssytToListTab_validTab s.fst s.snd.snd,
      by rw [ssytToListTab_map_length, conjSSYTToListTab_map_length],
      by
        rw [conjSSYTToListTab_map_length]
        exact (mem_partitionShapes_iff.mp s.fst.property).right.right⟩
  left_inv pq := Subtype.ext (Prod.ext
    (List.ext_getElem (by simp [conjSSYTToListTab]) fun i hi1 hi2 =>
      List.ext_getElem (by simp [conjSSYTToListTab, List.get_eq_getElem]) fun j hj1 hj2 => by
        simp [conjSSYTToListTab, listTabToConjSSYT])
    ((ssytToListTab_castSSYT pq.property.right.right.left _).trans
      (ssytToListTab_listTabToSSYT pq.val.snd pq.property.right.left)))
  right_inv := fun ⟨lam, (P, Q)⟩ => by
    refine sigma_ssytPair_ext (f := conjShape)
      (Subtype.ext (conjSSYTToListTab_map_length lam P)) (fun c => ?_) (fun c => ?_)
    · simp only [listTabToConjSSYT, conjSSYTToListTab, List.getElem_map]
      refine congrArg P.val (shapeCell_ext ?_ ?_)
      · simp only [List.getElem_finRange]
        exact (castShapeCell_fst _ _).symm
      · simp only [List.getElem_finRange]
        exact (castShapeCell_snd _ _).symm
    · rw [castSSYT_apply]
      simp only [listTabToSSYT, ssytToListTab, List.getElem_map]
      refine congrArg Q.val (shapeCell_ext ?_ ?_)
      · simp only [List.getElem_finRange, Fin.val_cast]
        exact (castShapeCell_fst _ _).trans (castShapeCell_fst _ _).symm
      · simp only [List.getElem_finRange]
        exact (castShapeCell_snd _ _).trans (castShapeCell_snd _ _).symm

end RskEngine

/-- **Robinson–Schensted–Knuth (RSK) bijection** between `m × n` nonnegative integer matrices of
total sum `N` and same-shape pairs `(P, Q) ∈ SSYT λ n × SSYT λ m` (`λ ⊢ N`). -/
def rskMatrixEquiv (m n N : ℕ) :
    { A : Matrix (Fin m) (Fin n) ℕ // ∑ i : Fin m, ∑ j : Fin n, A i j = N } ≃
      Σ lam : PartitionShape N, SSYT lam.val n × SSYT lam.val m :=
  (matrixBiwordEquiv m n N).trans ((biwordToTabEquiv true m n N).trans (listTabPairToSSYTEquiv m n
    N))

instance instFintypeBoundedSumMatrix (m n N : ℕ) :
    Fintype { A : Matrix (Fin m) (Fin n) ℕ // ∑ i : Fin m, ∑ j : Fin n, A i j = N } :=
  Fintype.ofEquiv _ (rskMatrixEquiv m n N).symm

/-- Cell-for-cell agreement between `rskMatrixEquiv` and folding `rskInsertStep true` along
`matrixBiword A`. -/
theorem rskMatrixEquiv_eq_foldl_insert {m n N : ℕ}
    (A : { A : Matrix (Fin m) (Fin n) ℕ // ∑ i : Fin m, ∑ j : Fin n, A i j = N }) :
    let pq := (matrixBiword A.val).foldl
      (fun (acc : List (List (Fin n)) × List (List (Fin m))) p =>
        rskInsertStep true acc.fst acc.snd p.fst p.snd) ([], [])
    let ⟨lam, (P, Q)⟩ := rskMatrixEquiv m n N A
    lam.val = pq.fst.map List.length ∧
    (∀ c : ShapeCell lam.val,
      some (P.val c) =
        (pq.fst[c.fst.val]?).bind (fun row => row[c.snd.val]?) ∧
      some (Q.val c) =
        (pq.snd[c.fst.val]?).bind (fun row => row[c.snd.val]?)) := by
  intro pq
  dsimp only
  have hspec := foldRsk_spec true (matrixBiword A.val) (matrixBiword_pairwise A.val)
  have hsh : pq.snd.map List.length = pq.fst.map List.length := hspec.right.right.left
  have hl : pq.snd.length = pq.fst.length := by
    have := congrArg List.length hsh
    simpa using this
  refine ⟨rfl, fun c => ?_⟩
  have hi0 : c.fst.val < (pq.fst.map List.length).length := c.fst.isLt
  have hi1 : c.fst.val < pq.fst.length := by simpa using hi0
  have hi2 : c.fst.val < pq.snd.length := hl ▸ hi1
  have hj1 : c.snd.val < pq.fst[c.fst.val].length :=
    lt_of_lt_of_eq c.snd.isLt (List.getElem_map List.length)
  have hj2 : c.snd.val < pq.snd[c.fst.val].length :=
    (getElem_length_of_map_length_eq hsh hi2 hi1).symm ▸ hj1
  refine ⟨?_, ?_⟩
  · rw [List.getElem?_eq_getElem hi1, Option.bind_some, List.getElem?_eq_getElem hj1]
    rfl
  rw [List.getElem?_eq_getElem hi2, Option.bind_some, List.getElem?_eq_getElem hj2]
  change some ((castSSYT hsh (listTabToSSYT pq.snd hspec.right.left)).val c) = some _
  congr 1
  exact (castSSYT_apply hsh (listTabToSSYT pq.snd hspec.right.left) c).trans
    (list_getElem_getElem_congr pq.snd _ _ _ _ (castShapeCell_fst _ c) (castShapeCell_snd _ c))

/-- Content weights of the RSK tableaux equal the column sums and row sums of `A`. -/
theorem rskMatrixEquiv_weights {m n N : ℕ}
    (A : { A : Matrix (Fin m) (Fin n) ℕ // ∑ i : Fin m, ∑ j : Fin n, A i j = N }) :
    let ⟨_, (P, Q)⟩ := rskMatrixEquiv m n N A
    (∀ j : Fin n, ssytCountWeight P.val j =
      ∑ i : Fin m, A.val i j) ∧
    (∀ i : Fin m, ssytCountWeight Q.val i =
      ∑ j : Fin n, A.val i j) := by
  have hspec := foldRsk_spec true (matrixBiword A.val) (matrixBiword_pairwise A.val)
  exact ⟨fun j => by
      change ssytCountWeight (listTabToSSYT _ hspec.left).val j = _
      rw [listTabToSSYT_count, hspec.right.right.right.right.left j, matrixBiword_map_snd_count],
    fun i => by
      change ssytCountWeight (castSSYT hspec.right.right.left
        (listTabToSSYT _ hspec.right.left)).val i = _
      rw [castSSYT_weight, listTabToSSYT_count, hspec.right.right.right.right.right.left i,
        matrixBiword_map_fst_count]⟩

/-- RSK restriction to contingency tables with prescribed row and column marginals. -/
def rskContingencyEquiv {m n : ℕ} (rowWt : Fin m → ℕ) (colWt : Fin n → ℕ) :
    { A : Matrix (Fin m) (Fin n) ℕ //
        (∀ i : Fin m, ∑ j : Fin n, A i j = rowWt i) ∧
        (∀ j : Fin n, ∑ i : Fin m, A i j = colWt j) } ≃
      Σ lam : PartitionShape (∑ i : Fin m, rowWt i),
        { P : SSYT lam.val n // ssytCountWeight P.val = colWt } ×
        { Q : SSYT lam.val m // ssytCountWeight Q.val = rowWt } where
  toFun A :=
    let hsum : ∑ i : Fin m, ∑ j : Fin n, A.val i j = ∑ i : Fin m, rowWt i :=
      Finset.sum_congr rfl fun i _ => A.property.left i
    match hres : rskMatrixEquiv m n (∑ i : Fin m, rowWt i) ⟨A.val, hsum⟩ with
    | ⟨lam, (P, Q)⟩ =>
      ⟨lam,
        (⟨P, funext fun j => by
          have hwt := rskMatrixEquiv_weights ⟨A.val, hsum⟩
          rw [hres] at hwt
          exact (hwt.left j).trans (A.property.right j)⟩,
         ⟨Q, funext fun i => by
          have hwt := rskMatrixEquiv_weights ⟨A.val, hsum⟩
          rw [hres] at hwt
          exact (hwt.right i).trans (A.property.left i)⟩)⟩
  invFun := fun ⟨lam, (P, Q)⟩ =>
    let A := (rskMatrixEquiv m n (∑ i : Fin m, rowWt i)).symm ⟨lam, (P.val, Q.val)⟩
    have hback := (rskMatrixEquiv m n (∑ i : Fin m, rowWt i)).apply_symm_apply
      ⟨lam, (P.val, Q.val)⟩
    ⟨A.val,
      ⟨fun i => by
        have hwt := rskMatrixEquiv_weights A
        rw [hback] at hwt
        exact (hwt.right i).symm.trans (congrFun Q.property i),
       fun j => by
        have hwt := rskMatrixEquiv_weights A
        rw [hback] at hwt
        exact (hwt.left j).symm.trans (congrFun P.property j)⟩⟩
  left_inv A := by
    apply Subtype.ext
    have hsum : ∑ i : Fin m, ∑ j : Fin n, A.val i j = ∑ i : Fin m, rowWt i :=
      Finset.sum_congr rfl fun i _ => A.property.left i
    have hinv := congrArg Subtype.val ((rskMatrixEquiv m n (∑ i : Fin m, rowWt i)).symm_apply_apply
      ⟨A.val, hsum⟩)
    rcases hres : rskMatrixEquiv m n (∑ i : Fin m, rowWt i) ⟨A.val, hsum⟩ with ⟨lam, P, Q⟩
    simpa [hres] using hinv
  right_inv := fun ⟨lam, ⟨P, hP⟩, ⟨Q, hQ⟩⟩ => by
    have hback := (rskMatrixEquiv m n (∑ i : Fin m, rowWt i)).apply_symm_apply ⟨lam, (P, Q)⟩
    have hpack : ∀ (x y : Σ lam : PartitionShape (∑ i : Fin m, rowWt i),
        SSYT lam.val n × SSYT lam.val m) (hxy : x = y)
        (hxP : ssytCountWeight x.snd.fst.val = colWt)
        (hxQ : ssytCountWeight x.snd.snd.val = rowWt)
        (hyP : ssytCountWeight y.snd.fst.val = colWt)
        (hyQ : ssytCountWeight y.snd.snd.val = rowWt),
        (⟨x.fst, (⟨x.snd.fst, hxP⟩, ⟨x.snd.snd, hxQ⟩)⟩ :
          Σ lam : PartitionShape (∑ i : Fin m, rowWt i),
            { P : SSYT lam.val n // ssytCountWeight P.val = colWt } ×
            { Q : SSYT lam.val m // ssytCountWeight Q.val = rowWt }) =
        ⟨y.fst, (⟨y.snd.fst, hyP⟩, ⟨y.snd.snd, hyQ⟩)⟩ := by
      rintro _ _ rfl _ _ _ _
      rfl
    exact hpack _ _ hback _ _ hP hQ

/-- `rskContingencyEquiv` agrees with `rskMatrixEquiv` on the underlying shape and tableaux. -/
theorem rskContingencyEquiv_eq_rskMatrixEquiv {m n : ℕ} (rowWt : Fin m → ℕ) (colWt : Fin n → ℕ)
    (A : { A : Matrix (Fin m) (Fin n) ℕ //
        (∀ i : Fin m, ∑ j : Fin n, A i j = rowWt i) ∧
        (∀ j : Fin n, ∑ i : Fin m, A i j = colWt j) }) :
    let hsum : ∑ i : Fin m, ∑ j : Fin n, A.val i j = ∑ i : Fin m, rowWt i :=
      Finset.sum_congr rfl fun i _ => A.property.left i
    let ⟨lam, (P, Q)⟩ := rskContingencyEquiv rowWt colWt A
    (⟨lam, (P.val, Q.val)⟩ :
      Σ lam : PartitionShape (∑ i : Fin m, rowWt i), SSYT lam.val n × SSYT lam.val m) =
      rskMatrixEquiv m n (∑ i : Fin m, rowWt i) ⟨A.val, hsum⟩ := by
  dsimp only [rskContingencyEquiv, Equiv.coe_fn_mk]

/-- **Dual RSK bijection** between `m × n` Boolean matrices of Hamming weight `N` and conjugate
pairs `(P, Q) ∈ SSYT λ' n × SSYT λ m` (`λ ⊢ N`). -/
def dualRskMatrixEquiv (m n N : ℕ) :
    { B : Matrix (Fin m) (Fin n) Bool //
        (Finset.univ.filter fun p : Fin m × Fin n => B p.fst p.snd = true).card = N } ≃
      Σ lam : PartitionShape N, SSYT (conjShape lam.val) n × SSYT lam.val m :=
  (boolMatrixBiwordEquiv m n N).trans
    ((biwordToTabEquiv false m n N).trans (dualListTabPairToSSYTEquiv m n N))

/-- Content weights of the dual RSK tableaux equal the Boolean column and row Hamming weights. -/
theorem dualRskMatrixEquiv_weights {m n N : ℕ}
    (B : { B : Matrix (Fin m) (Fin n) Bool //
        (Finset.univ.filter fun p : Fin m × Fin n => B p.fst p.snd = true).card = N }) :
    let ⟨_, (P, Q)⟩ := dualRskMatrixEquiv m n N B
    (∀ j : Fin n, ssytCountWeight P.val j =
      (Finset.univ.filter fun i : Fin m => B.val i j = true).card) ∧
    (∀ i : Fin m, ssytCountWeight Q.val i =
      (Finset.univ.filter fun j : Fin n => B.val i j = true).card) := by
  have hspec := foldRsk_spec false (boolMatrixBiword B.val) (boolMatrixBiword_pairwise B.val)
  have hsum := hspec.right.right.right.left.trans ((boolMatrixBiword_length B.val).trans B.property)
  refine ⟨fun j => ?_, fun i => ?_⟩
  · change ssytCountWeight (listTabToConjSSYT _ hspec.left hsum).val j = _
    rw [listTabToConjSSYT_count, hspec.right.right.right.right.left j,
      boolMatrixBiword_map_snd_count]
  · change ssytCountWeight (castSSYT hspec.right.right.left
      (listTabToSSYT _ hspec.right.left)).val i = _
    rw [castSSYT_weight, listTabToSSYT_count, hspec.right.right.right.right.right.left i,
      boolMatrixBiword_map_fst_count]

section PermRskHelpers

private def permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℕ :=
  fun i j => if σ i = j then 1 else 0

private theorem permMatrix_rowSum {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ∑ j : Fin n, permMatrix σ i j = 1 := by
  rw [Finset.sum_eq_single (σ i)]
  · simp [permMatrix]
  · intro j _ hj
    simp [permMatrix, Ne.symm hj]
  · exact fun h => absurd (Finset.mem_univ _) h

private theorem permMatrix_colSum {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    ∑ i : Fin n, permMatrix σ i j = 1 := by
  rw [Finset.sum_eq_single (σ⁻¹ j)]
  · simp [permMatrix]
  · intro i _ hi
    have hne : σ i ≠ j := fun h => hi (h ▸ (Equiv.symm_apply_apply σ i).symm)
    simp [permMatrix, hne]
  · exact fun h => absurd (Finset.mem_univ _) h

private def permToContingencyEquiv (n : ℕ) :
    Equiv.Perm (Fin n) ≃
      { A : Matrix (Fin n) (Fin n) ℕ //
          (∀ i : Fin n, ∑ j : Fin n, A i j = 1) ∧
          (∀ j : Fin n, ∑ i : Fin n, A i j = 1) } :=
  have hspec : ∀ (v : Fin n → ℕ), ∑ k : Fin n, v k = 1 →
      ∃ k₀, (∀ k, v k = if k = k₀ then 1 else 0) ∧
        (List.finRange n).find? (fun k => decide (v k = 1)) = some k₀ := fun v hv => by
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ k : Fin n, v k ≠ 0)
    have hle := Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k₀)
    have he := Finset.add_sum_erase Finset.univ v (Finset.mem_univ k₀)
    have hval : ∀ k, v k = if k = k₀ then 1 else 0 := fun k => by
      split_ifs with hk
      · exact hk ▸ by omega
      · exact (Finset.sum_eq_zero_iff.mp (by omega : ∑ j ∈ Finset.univ.erase k₀, v j = 0)) k
          (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
    refine ⟨k₀, hval, ?_⟩
    cases h : (List.finRange n).find? (fun k => decide (v k = 1)) with
    | none => simpa [hval k₀] using List.find?_eq_none.mp h k₀ (List.mem_finRange _)
    | some k' =>
      have hs : v k' = 1 := by simpa using List.find?_some h
      exact congrArg some (by_contra fun hne => by simp [hval k', hne] at hs)
  { toFun := fun σ => ⟨permMatrix σ, permMatrix_rowSum σ, permMatrix_colSum σ⟩
    invFun := fun A =>
      ⟨fun i => ((List.finRange n).find? (fun j => decide (A.val i j = 1))).getD i,
       fun j => ((List.finRange n).find? (fun i => decide (A.val i j = 1))).getD j,
       fun i => by
         obtain ⟨j₀, hj₀, hfj⟩ := hspec (A.val i) (A.property.left i)
         obtain ⟨i₀, hi₀, hfi⟩ := hspec (fun r => A.val r j₀) (A.property.right j₀)
         have heq : i = i₀ := by_contra fun hne => by simpa [hj₀ j₀, hne] using hi₀ i
         simpa only [hfj, Option.getD_some, hfi] using heq.symm,
       fun j => by
         obtain ⟨i₀, hi₀, hfi⟩ := hspec (fun i => A.val i j) (A.property.right j)
         obtain ⟨j₀, hj₀, hfj⟩ := hspec (A.val i₀) (A.property.left i₀)
         have heq : j = j₀ := by_contra fun hne => by simpa [hi₀ i₀, hne] using hj₀ j
         simpa only [hfi, Option.getD_some, hfj] using heq.symm⟩
    left_inv := fun σ => Equiv.ext fun i => by
      obtain ⟨j₀, hj₀, hfj⟩ := hspec (permMatrix σ i) (permMatrix_rowSum σ i)
      have heq : σ i = j₀ := by_contra fun hne => by simpa [permMatrix, hne] using hj₀ (σ i)
      simpa only [Equiv.coe_fn_mk, hfj, Option.getD_some] using heq.symm
    right_inv := fun A => Subtype.ext (funext fun i => funext fun j => by
      obtain ⟨j₀, hj₀, hfj⟩ := hspec (A.val i) (A.property.left i)
      simp only [permMatrix, Equiv.coe_fn_mk, hfj, Option.getD_some, hj₀ j]
      simp [eq_comm]) }

private def ssytOneWeightEquivSYT {n : ℕ} (lam : PartitionShape n) :
    { T : SSYT lam.val n // ssytCountWeight T.val = fun _ => 1 } ≃ SYT lam.val :=
  let hsum : lam.val.sum = n := (mem_partitionShapes_iff.mp lam.property).right.right
  { toFun := fun ⟨T, hwt⟩ =>
      ⟨fun c => Fin.cast hsum.symm (T.val c), by
        rw [sytFinset, Finset.mem_filter]
        have hT := (Finset.mem_filter.mp T.property).right
        have hbij : Function.Bijective T.val :=
          ⟨fun c₁ c₂ heq => by
            obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp (congrFun hwt (T.val c₁))
            have hm : ∀ c, T.val c = T.val c₁ → c = c₀ := fun c hc =>
              Finset.mem_singleton.mp (hc₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩)
            exact (hm c₁ rfl).trans (hm c₂ heq.symm).symm,
          fun k => by
            have hc1 : (Finset.univ.filter fun c : ShapeCell lam.val => T.val c = k).card = 1 :=
              congrFun hwt k
            obtain ⟨c, hc⟩ := Finset.card_pos.mp (hc1.symm ▸ Nat.zero_lt_one)
            exact ⟨c, (Finset.mem_filter.mp hc).right⟩⟩
        refine ⟨Finset.mem_univ _, (finCongr hsum.symm).bijective.comp hbij,
          fun i c₁ c₂ hlt => Fin.lt_def.mpr (lt_of_le_of_ne (hT.left i c₁ c₂ (le_of_lt hlt))
            fun h => ne_of_lt hlt
              (Fin.ext (congrArg (fun c => c.snd.val) (hbij.injective (Fin.ext h))))),
          hT.right⟩⟩
    invFun := fun T =>
      have hT := (Finset.mem_filter.mp T.property).right
      ⟨⟨fun c => Fin.cast hsum (T.val c),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun i c₁ c₂ hle => (eq_or_lt_of_le hle).elim (fun h => h ▸ le_rfl)
            (fun h => le_of_lt (hT.right.left i c₁ c₂ h)),
          hT.right.right⟩⟩,
        funext fun a => by
          obtain ⟨c₀, hc₀⟩ := hT.left.surjective (Fin.cast hsum.symm a)
          refine Finset.card_eq_one.mpr ⟨c₀, Finset.ext fun c => ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => hT.left.injective (hc₀ ▸ Fin.ext (by simpa using congrArg Fin.val h)),
            fun h => h ▸ Fin.ext (by simpa using congrArg Fin.val hc₀)⟩⟩
    left_inv := fun ⟨⟨_, _⟩, _⟩ => Subtype.ext (Subtype.ext (funext fun _ => Fin.ext rfl))
    right_inv := fun ⟨_, _⟩ => Subtype.ext (funext fun _ => Fin.ext rfl) }

private def sigmaSSYTOneWeightToSYT {m n : ℕ} :
    m = n →
    (Σ lam : PartitionShape m,
        { P : SSYT lam.val n // ssytCountWeight P.val = fun _ => 1 } ×
        { Q : SSYT lam.val n // ssytCountWeight Q.val = fun _ => 1 }) ≃
      Σ lam : PartitionShape n, SYT lam.val × SYT lam.val
  | rfl => Equiv.sigmaCongrRight fun lam =>
      Equiv.prodCongr (ssytOneWeightEquivSYT lam) (ssytOneWeightEquivSYT lam)

end PermRskHelpers

/-- **Robinson–Schensted permutation bijection** between `Equiv.Perm (Fin n)` and same-shape pairs
of standard Young tableaux. -/
def rskPermEquiv (n : ℕ) :
    Equiv.Perm (Fin n) ≃ Σ lam : PartitionShape n, SYT lam.val × SYT lam.val :=
  (permToContingencyEquiv n).trans
    ((rskContingencyEquiv (fun _ : Fin n => 1) (fun _ : Fin n => 1)).trans
      (sigmaSSYTOneWeightToSYT (by simp)))

/-! ### 3. Knuth transpose symmetry, involutions, Frobenius–Young, & Cauchy / dual Cauchy -/

section ViennotShadowLines

private def rowPass {α β : Type*} [LinearOrder α] (bw : List (β × α)) :
    List α × List β × List (β × α) :=
  bw.foldl (fun (acc : List α × List β × List (β × α)) qp =>
    let b := bumpRow true qp.snd acc.fst
    match b.snd with
    | none => (b.fst, acc.snd.fst ++ [qp.fst], acc.snd.snd)
    | some p' => (b.fst, acc.snd.fst, acc.snd.snd ++ [(qp.fst, p')])) ([], [], [])

private theorem rowPass_append_singleton {α β : Type*} [LinearOrder α] (bw : List (β × α))
    (qp : β × α) :
    rowPass (bw ++ [qp]) =
      let st := rowPass bw
      let b := bumpRow true qp.snd st.fst
      match b.snd with
      | none => (b.fst, st.snd.fst ++ [qp.fst], st.snd.snd)
      | some p' => (b.fst, st.snd.fst, st.snd.snd ++ [(qp.fst, p')]) := by
  simp [rowPass, List.foldl_append]

private theorem foldRsk_eq_rowPass {α β : Type*} [LinearOrder α] (bw : List (β × α))
    (hne : bw ≠ []) :
    let rp := rowPass bw
    foldRsk true bw =
      (rp.fst :: (foldRsk true rp.snd.snd).fst,
       rp.snd.fst :: (foldRsk true rp.snd.snd).snd) := by
  induction bw using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton bw₀ qp ih =>
    cases bw₀ with
    | nil =>
      simp [foldRsk, rowPass, rskInsertStep, bumpRow]
    | cons x xs =>
      have hne₀ : x :: xs ≠ [] := List.cons_ne_nil x xs
      have hih := ih hne₀
      rw [foldRsk_append_singleton, hih, rowPass_append_singleton]
      dsimp only
      simp only [rskInsertStep]
      cases hb : bumpRow true qp.snd (rowPass (x :: xs)).fst with
      | mk r0' out =>
        cases out with
        | none => rfl
        | some p' =>
          simp only [foldRsk_append_singleton]

private def shadowClass {m n : ℕ} (bw : List (Fin m × Fin n)) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    if hk : k < bw.length then
      1 + (Finset.range k).attach.sup (fun l =>
        have : l.val < k := Finset.mem_range.mp l.property
        if hl : l.val < bw.length then
          if bw[l.val].snd ≤ bw[k].snd then shadowClass bw (l.val + 1) else 0
        else 0)
    else 0

private theorem shadowClass_unfold {m n : ℕ} (bw : List (Fin m × Fin n)) (k : ℕ) :
    shadowClass bw (k + 1) =
      if hk : k < bw.length then
        1 + (Finset.range k).sup (fun l =>
          if hl : l < bw.length then
            if bw[l].snd ≤ bw[k].snd then shadowClass bw (l + 1) else 0
          else 0)
      else 0 := by
  rw [shadowClass]
  split_ifs with hk
  · congr 1
    refine le_antisymm (Finset.sup_le fun l _ => Finset.le_sup (f := fun l =>
        if hl : l < bw.length then
          if bw[l].snd ≤ bw[k].snd then shadowClass bw (l + 1) else 0
        else 0) l.property)
      (Finset.sup_le fun l hl => Finset.le_sup (f := fun l : { x // x ∈ Finset.range k } =>
        if hl : l.val < bw.length then
          if bw[l.val].snd ≤ bw[k].snd then shadowClass bw (l.val + 1) else 0
        else 0) (Finset.mem_attach _ ⟨l, hl⟩))
  · rfl

private theorem shadowClass_pos {m n : ℕ} (bw : List (Fin m × Fin n)) {k : ℕ}
    (hk : k < bw.length) : 1 ≤ shadowClass bw (k + 1) := by
  rw [shadowClass_unfold]
  simp only [hk, ↓reduceDIte]
  omega

private theorem shadowClass_gt_of_lt_le {m n : ℕ} (bw : List (Fin m × Fin n)) {l k : ℕ}
    (hlk : l < k) (hk : k < bw.length) (hle : (bw[l]'(lt_trans hlk hk)).snd ≤ bw[k].snd) :
    shadowClass bw (l + 1) < shadowClass bw (k + 1) := by
  rw [shadowClass_unfold bw k]
  simp only [hk, ↓reduceDIte]
  have hle_sup := Finset.le_sup (f := fun l =>
    if hl : l < bw.length then
      if bw[l].snd ≤ bw[k].snd then shadowClass bw (l + 1) else 0
    else 0) (Finset.mem_range.mpr hlk)
  simp only [lt_trans hlk hk, ↓reduceDIte, hle, ↓reduceIte] at hle_sup
  omega

private theorem shadowClass_eq_succ_iff {m n : ℕ} (bw : List (Fin m × Fin n)) {k c : ℕ}
    (hk : k < bw.length) :
    shadowClass bw (k + 1) = c + 1 ↔
      (∀ l (hlk : l < k), (bw[l]'(lt_trans hlk hk)).snd ≤ bw[k].snd →
        shadowClass bw (l + 1) ≤ c) ∧
      (c = 0 ∨ ∃ l, ∃ hlk : l < k,
        (bw[l]'(lt_trans hlk hk)).snd ≤ bw[k].snd ∧ shadowClass bw (l + 1) = c) := by
  rw [shadowClass_unfold bw k]
  simp only [hk, ↓reduceDIte]
  set f : ℕ → ℕ := fun l =>
    if hl : l < bw.length then
      if bw[l].snd ≤ bw[k].snd then shadowClass bw (l + 1) else 0
    else 0
  have hadd : (1 + (Finset.range k).sup f = c + 1) ↔ (Finset.range k).sup f = c := by omega
  rw [hadd]
  constructor
  · intro hsup
    refine ⟨fun l hlk hle => ?_, ?_⟩
    · have hle_sup := Finset.le_sup (f := f) (Finset.mem_range.mpr hlk)
      rw [hsup] at hle_sup
      simpa only [f, lt_trans hlk hk, ↓reduceDIte, hle, ↓reduceIte] using hle_sup
    · by_cases hc0 : c = 0
      · exact Or.inl hc0
      · right
        have hne : (Finset.range k).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, Finset.sup_empty] at hsup
          exact hc0 hsup.symm
        obtain ⟨l, hl_mem, hl_max⟩ := Finset.exists_mem_eq_sup (Finset.range k) hne f
        have hlk : l < k := Finset.mem_range.mp hl_mem
        rw [hsup] at hl_max
        simp only [f, lt_trans hlk hk, ↓reduceDIte] at hl_max
        split_ifs at hl_max with hle
        · exact ⟨l, hlk, hle, hl_max.symm⟩
        · exact absurd hl_max hc0
  · have hsup_le : ∀ b, (∀ l (hlk : l < k), (bw[l]'(lt_trans hlk hk)).snd ≤ bw[k].snd →
        shadowClass bw (l + 1) ≤ b) → (Finset.range k).sup f ≤ b := fun b hall =>
      Finset.sup_le fun l hl_mem => by
        have hlk : l < k := Finset.mem_range.mp hl_mem
        simp only [f, lt_trans hlk hk, ↓reduceDIte]
        split_ifs with hle
        · exact hall l hlk hle
        · exact Nat.zero_le _
    rintro ⟨hall, rfl | ⟨l, hlk, hle, hcl⟩⟩
    · exact le_antisymm (hsup_le 0 hall) (Nat.zero_le _)
    · refine le_antisymm (hsup_le c hall) ?_
      have hle_sup := Finset.le_sup (f := f) (Finset.mem_range.mpr hlk)
      simpa only [f, lt_trans hlk hk, ↓reduceDIte, hle, ↓reduceIte, hcl] using hle_sup

private def shadowSet {m n : ℕ} (bw : List (Fin m × Fin n)) (k c : ℕ) : Finset ℕ :=
  (Finset.range k).filter fun l => shadowClass bw (l + 1) = c + 1

private theorem shadowSet_strict_order {m n : ℕ} {bw : List (Fin m × Fin n)}
    (hbw : bw.Pairwise (biwordRel true)) {k c l₁ l₂ : ℕ} (hk : k ≤ bw.length)
    (h1 : l₁ ∈ shadowSet bw k c) (h2 : l₂ ∈ shadowSet bw k c) (hlt : l₁ < l₂) :
    (bw[l₁]'(lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp h1).left) hk)).fst <
      (bw[l₂]'(lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp h2).left) hk)).fst ∧
    (bw[l₂]'(lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp h2).left) hk)).snd <
      (bw[l₁]'(lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp h1).left) hk)).snd := by
  have hl1 : l₁ < bw.length :=
    lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp h1).left) hk
  have hl2 : l₂ < bw.length :=
    lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp h2).left) hk
  have hc1 := (Finset.mem_filter.mp h1).right
  have hc2 := (Finset.mem_filter.mp h2).right
  have hsnd : bw[l₂].snd < bw[l₁].snd := by
    by_contra hle
    have hgt := shadowClass_gt_of_lt_le bw hlt hl2 (not_lt.mp hle)
    omega
  have hrel := List.pairwise_iff_getElem.mp hbw l₁ l₂ hl1 hl2 hlt
  rcases hrel with hfst | ⟨_, hle_snd⟩
  · exact ⟨hfst, hsnd⟩
  · exact absurd hsnd (not_lt_of_ge hle_snd)

private def shadowPred {m n : ℕ} (bw : List (Fin m × Fin n)) (l : ℕ) : Option ℕ :=
  let s := (Finset.range l).filter fun l' => shadowClass bw (l' + 1) = shadowClass bw (l + 1)
  if h : s.Nonempty then some (s.max' h) else none

private theorem shadowPred_eq_some_iff {m n : ℕ} (bw : List (Fin m × Fin n)) (a b : ℕ) :
    shadowPred bw b = some a ↔
      a < b ∧ shadowClass bw (a + 1) = shadowClass bw (b + 1) ∧
      ∀ t, a < t → t < b → shadowClass bw (t + 1) ≠ shadowClass bw (b + 1) := by
  unfold shadowPred
  dsimp only
  set S := (Finset.range b).filter fun l' => shadowClass bw (l' + 1) = shadowClass bw (b + 1)
  constructor
  · intro h
    by_cases hne : S.Nonempty
    · simp only [hne, ↓reduceDIte, Option.some.injEq] at h
      have hmem := Finset.mem_filter.mp (h ▸ Finset.max'_mem S hne)
      refine ⟨Finset.mem_range.mp hmem.left, hmem.right, fun t hat htb hcl => ?_⟩
      have hle := Finset.le_max' S t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htb, hcl⟩)
      omega
    · simp only [hne, ↓reduceDIte] at h
      cases h
  · rintro ⟨hab, hcl, hnone⟩
    have hmem : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hab, hcl⟩
    have hne : S.Nonempty := ⟨a, hmem⟩
    simp only [hne, ↓reduceDIte, Option.some.injEq]
    refine le_antisymm (Finset.max'_le S _ _ fun t ht => by_contra fun hgt => ?_)
      (Finset.le_max' S a hmem)
    exact hnone t (not_le.mp hgt) (Finset.mem_range.mp (Finset.mem_filter.mp ht).left)
      (Finset.mem_filter.mp ht).right

private theorem rowPass_shadow_inv {m n : ℕ} (bw : List (Fin m × Fin n))
    (hbw : bw.Pairwise (biwordRel true)) (k : ℕ) (hk : k ≤ bw.length) :
    let rp := rowPass (bw.take k)
    rp.fst.Pairwise (· ≤ ·) ∧
    rp.fst.length = rp.snd.fst.length ∧
    rp.fst.length = (Finset.range k).sup (fun l => shadowClass bw (l + 1)) ∧
    (∀ (c : ℕ) (hc1 : c < rp.fst.length) (hc2 : c < rp.snd.fst.length),
      ∃ hne : (shadowSet bw k c).Nonempty,
        rp.fst[c]'hc1 = (bw[(shadowSet bw k c).max' hne]'(by
          exact lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp
            (Finset.max'_mem _ hne)).left) hk)).snd ∧
        rp.snd.fst[c]'hc2 = (bw[(shadowSet bw k c).min' hne]'(by
          exact lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp
            (Finset.min'_mem _ hne)).left) hk)).fst) ∧
    rp.snd.snd.Pairwise (biwordRel true) ∧
    (∀ p : Fin m × Fin n,
      rp.snd.snd.count p =
        ((Finset.range k).filter fun l =>
          ∃ hl : l < bw.length, ∃ l' : ℕ, ∃ hl' : l' < bw.length,
            shadowPred bw l = some l' ∧ bw[l].fst = p.fst ∧ bw[l'].snd = p.snd).card) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      refine ⟨by simp [rowPass], rfl, by simp [rowPass], fun c hc1 _ => by simp [rowPass] at hc1,
        by simp [rowPass], fun p => by simp [rowPass]⟩
    | succ k =>
      have hk' : k < bw.length := hk
      obtain ⟨hpw, hlen_eq, hlen_sup, hcells, hbw'_pw, hbw'_cnt⟩ :=
        ih k (Nat.lt_succ_self k) (le_of_lt hk')
      rw [List.take_succ_eq_append_getElem hk', rowPass_append_singleton]
      dsimp only
      set st := rowPass (bw.take k)
      set p := bw[k]'hk'
      have hck_pos : 1 ≤ shadowClass bw (k + 1) := shadowClass_pos bw hk'
      obtain ⟨c₀, hc₀⟩ : ∃ c₀, shadowClass bw (k + 1) = c₀ + 1 :=
        ⟨shadowClass bw (k + 1) - 1, by omega⟩
      have hck_iff := (shadowClass_eq_succ_iff bw hk').mp hc₀
      have hcol_ge : ∀ c (hc : c < st.fst.length), c < c₀ → st.fst[c]'hc ≤ p.snd := by
        intro c hc hlt
        obtain ⟨l, hlk, hle_lp, hcl⟩ := hck_iff.right.resolve_left (by omega)
        have hc0_lt : c₀ - 1 < st.fst.length := by
          rw [hlen_sup]
          have := Finset.le_sup (f := fun t => shadowClass bw (t + 1)) (Finset.mem_range.mpr hlk)
          omega
        obtain ⟨hne0, hmax0, _⟩ := hcells (c₀ - 1) hc0_lt (by omega)
        have hl_mem : l ∈ shadowSet bw k (c₀ - 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlk, by omega⟩
        have hmax_le_l : (bw[(shadowSet bw k (c₀ - 1)).max' hne0]'(lt_of_lt_of_le
            (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ hne0)).left)
            (le_of_lt hk'))).snd ≤ (bw[l]'(lt_trans hlk hk')).snd := by
          rcases eq_or_lt_of_le (Finset.le_max' _ l hl_mem) with heq | hlt_m
          · simp [heq]
          · exact le_of_lt (shadowSet_strict_order hbw (le_of_lt hk') hl_mem
              (Finset.max'_mem _ hne0) hlt_m).right
        have hc_le_c0 : st.fst[c]'hc ≤ st.fst[c₀ - 1]'hc0_lt := by
          rcases eq_or_lt_of_le (by omega : c ≤ c₀ - 1) with rfl | hlt_c
          · exact le_rfl
          · exact List.pairwise_iff_getElem.mp hpw c (c₀ - 1) hc hc0_lt hlt_c
        exact hc_le_c0.trans (hmax0 ▸ hmax_le_l.trans hle_lp)
      have hcol_gt : ∀ hc : c₀ < st.fst.length, p.snd < st.fst[c₀]'hc := fun hc => by
        obtain ⟨hne, hmax, _⟩ := hcells c₀ hc (by omega)
        by_contra hle
        have hm := Finset.mem_filter.mp (Finset.max'_mem _ hne)
        have hbound := hck_iff.left _ (Finset.mem_range.mp hm.left) (hmax ▸ not_lt.mp hle)
        omega
      have hspec_bm := bumpRow_spec true p.snd st.fst hpw
      have hbm_idx : bumpIdx true p.snd st.fst = c₀ := by
        have hnot_lt : bumpIdx true p.snd st.fst < c₀ →
            bumpIdx true p.snd st.fst < st.fst.length → False := fun hlt1 hlt_len => by
          cases hbm : bumpRow true p.snd st.fst with
          | mk r' out =>
            rw [hbm] at hspec_bm
            dsimp only at hspec_bm
            cases out with
            | none =>
              have := hspec_bm.right.right.right.left
              omega
            | some y =>
              obtain ⟨pre, suf, heq, _, hplen, hpy, _, _⟩ := hspec_bm.right.right
              have hy : st.fst[bumpIdx true p.snd st.fst]'hlt_len = y :=
                list_getElem_split_eq heq hlt_len hplen.symm
              exact not_lt_of_ge (hcol_ge _ hlt_len hlt1) (hy ▸ hpy)
        by_cases hlt : c₀ < st.fst.length
        · have hle1 : bumpIdx true p.snd st.fst ≤ c₀ := bumpIdx_le_of_colRel hlt (hcol_gt hlt)
          by_contra hne
          exact hnot_lt (lt_of_le_of_ne hle1 hne) (lt_trans (lt_of_le_of_ne hle1 hne) hlt)
        · have hle_c0 : c₀ ≤ st.fst.length := by
            by_cases hc0 : c₀ = 0
            · omega
            · obtain ⟨l, hlk, _, hcl⟩ := hck_iff.right.resolve_left hc0
              rw [hlen_sup]
              have := Finset.le_sup (f := fun t => shadowClass bw (t + 1))
                (Finset.mem_range.mpr hlk)
              omega
          have hle1 := bumpIdx_le_length true p.snd st.fst
          by_contra hne
          exact hnot_lt (by omega) (by omega)
      have hsup_succ : (Finset.range (k + 1)).sup (fun l => shadowClass bw (l + 1)) =
          max st.fst.length (c₀ + 1) := by
        rw [Finset.range_add_one, Finset.sup_insert, ← hlen_sup, hc₀, max_comm]
      have hset_succ : ∀ c, shadowSet bw (k + 1) c =
          if c = c₀ then insert k (shadowSet bw k c) else shadowSet bw k c := fun c => by
        unfold shadowSet
        rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs <;> first | rfl | omega
      have hpred_k : shadowPred bw k =
          if h : (shadowSet bw k c₀).Nonempty then some ((shadowSet bw k c₀).max' h) else none := by
        unfold shadowPred shadowSet
        simp only [hc₀]
      cases hbm : bumpRow true p.snd st.fst with
      | mk r0' out =>
        rw [hbm] at hspec_bm
        dsimp only at hspec_bm
        cases out with
        | none =>
          obtain ⟨hr0'_eq, hidx_eq, _⟩ := hspec_bm.right.right
          have hc0_eq : c₀ = st.fst.length := hbm_idx.symm.trans hidx_eq
          have hsh_emp : shadowSet bw k c₀ = ∅ :=
            Finset.eq_empty_iff_forall_notMem.mpr fun l hl => by
              have hm := Finset.mem_filter.mp hl
              have hle := Finset.le_sup (f := fun t => shadowClass bw (t + 1)) hm.left
              omega
          have hpred_none : shadowPred bw k = none := by
            rw [hpred_k, hsh_emp]
            simp
          refine ⟨hspec_bm.left, by simp [hr0'_eq, hlen_eq], ?_, ?_, hbw'_pw, ?_⟩
          · rw [hsup_succ, hr0'_eq, List.length_append, List.length_singleton, hc0_eq]
            omega
          · intro c hc1 hc2
            have hc_le : c ≤ c₀ := by
              rw [hr0'_eq, List.length_append, List.length_singleton] at hc1
              omega
            rcases eq_or_lt_of_le hc_le with rfl | hclt
            · have hs_sing : shadowSet bw (k + 1) c = {k} := by
                simp [hset_succ, hsh_emp]
              have hne_s : (shadowSet bw (k + 1) c).Nonempty :=
                hs_sing ▸ Finset.singleton_nonempty k
              have hmax_s : (shadowSet bw (k + 1) c).max' hne_s = k := by
                simp only [hs_sing, Finset.max'_singleton]
              have hmin_s : (shadowSet bw (k + 1) c).min' hne_s = k := by
                simp only [hs_sing, Finset.min'_singleton]
              refine ⟨hne_s, ?_, ?_⟩
              · simp only [hmax_s]
                simp only [hr0'_eq, hc0_eq, List.getElem_append_right le_rfl, Nat.sub_self,
                  List.getElem_cons_zero, p]
              · simp only [hmin_s]
                simp only [hlen_eq.symm ▸ hc0_eq, List.getElem_append_right le_rfl, Nat.sub_self,
                  List.getElem_cons_zero, p]
            · have hc_old : c < st.fst.length := by omega
              obtain ⟨hne, hmax, hmin⟩ := hcells c hc_old (by omega)
              have hs_eq : shadowSet bw (k + 1) c = shadowSet bw k c := by
                rw [hset_succ, ite_eq_right (ne_of_lt hclt)]
              refine ⟨hs_eq ▸ hne, ?_, ?_⟩
              · simp only [hs_eq, hr0'_eq, List.getElem_append_left hc_old]
                exact hmax
              · simp only [hs_eq, List.getElem_append_left (by omega : c < st.snd.fst.length)]
                exact hmin
          · intro q
            rw [hbw'_cnt q, Finset.range_add_one, Finset.filter_insert]
            have hnot : ¬ ∃ hl : k < bw.length, ∃ l' : ℕ, ∃ _ : l' < bw.length,
                shadowPred bw k = some l' ∧ (bw[k]'hl).fst = q.fst ∧ bw[l'].snd = q.snd := by
              rintro ⟨_, _, _, hp, _, _⟩
              rw [hpred_none] at hp
              cases hp
            simp only [hnot, ↓reduceIte]
        | some p' =>
          dsimp only
          obtain ⟨pre, suf, hst_eq, hr0'_eq, hplen, hpp', _, _⟩ := hspec_bm.right.right
          have hr0'_len : r0'.length = st.fst.length := by
            have := bumpRow_fst_length true p.snd st.fst
            rw [hbm] at this
            simpa using this
          have hc0_lt : c₀ < st.fst.length := by
            rw [← hbm_idx, ← hplen, hst_eq]
            simp
          obtain ⟨hne0, hmax0, hmin0⟩ := hcells c₀ hc0_lt (by omega)
          let l₀ := (shadowSet bw k c₀).max' hne0
          have hl₀_mem := Finset.max'_mem _ hne0
          have hl₀_lt : l₀ < k := Finset.mem_range.mp (Finset.mem_filter.mp hl₀_mem).left
          have hp'_eq : p' = (bw[l₀]'(lt_trans hl₀_lt hk')).snd :=
            (list_getElem_split_eq hst_eq hc0_lt (hplen.trans hbm_idx).symm).symm.trans hmax0
          have hpred_some : shadowPred bw k = some l₀ := by
            rw [hpred_k]
            simp [hne0, l₀]
          refine ⟨hspec_bm.left, by omega, ?_, ?_, ?_, ?_⟩
          · rw [hsup_succ, hr0'_len]
            omega
          · intro c hc1 hc2
            have hc_old : c < st.fst.length := by omega
            by_cases hcc : c = c₀
            · subst hcc
              have hs_eq : shadowSet bw (k + 1) c = insert k (shadowSet bw k c) := by
                rw [hset_succ, ite_eq_left rfl]
              have hne' : (shadowSet bw (k + 1) c).Nonempty :=
                ⟨k, hs_eq.symm ▸ Finset.mem_insert_self _ _⟩
              have hmax' : (shadowSet bw (k + 1) c).max' hne' = k :=
                le_antisymm (Finset.max'_le _ _ _ fun l hl =>
                  Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hl).left))
                  (Finset.le_max' _ k (hs_eq.symm ▸ Finset.mem_insert_self _ _))
              have hmin' : (shadowSet bw (k + 1) c).min' hne' = (shadowSet bw k c).min' hne0 := by
                have hmin_lt : (shadowSet bw k c).min' hne0 < k :=
                  Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem _ hne0)).left
                refine le_antisymm
                  (Finset.min'_le _ _ (hs_eq ▸ Finset.mem_insert_of_mem (Finset.min'_mem _ hne0)))
                  (Finset.le_min' _ _ _ fun l hl => ?_)
                rcases Finset.mem_insert.mp (hs_eq ▸ hl) with rfl | hl'
                · exact le_of_lt hmin_lt
                · exact Finset.min'_le _ l hl'
              refine ⟨hne', ?_, ?_⟩
              · have h1 : r0'[c]'hc1 = p.snd :=
                  list_getElem_split_eq hr0'_eq hc1 (hplen.trans hbm_idx).symm
                simp only [h1, hmax', p]
              · simp only [hmin']
                exact hmin0
            · obtain ⟨hne, hmax, hmin⟩ := hcells c hc_old (by omega)
              have hs_eq : shadowSet bw (k + 1) c = shadowSet bw k c := by
                rw [hset_succ, ite_eq_right hcc]
              refine ⟨hs_eq ▸ hne, ?_, ?_⟩
              · have h1 : r0'[c]'hc1 = st.fst[c]'hc_old := by
                  have := bumpRow_fst_getElem_ne true p.snd st.fst hc_old (by simpa [hbm] using hc1)
                    (hbm_idx.symm ▸ hcc)
                  simpa [hbm] using this
                simp only [hs_eq, h1]
                exact hmax
              · simp only [hs_eq]
                exact hmin
          · rw [List.pairwise_append]
            refine ⟨hbw'_pw, by simp, fun q₁ hq₁ q₂ hq₂ => ?_⟩
            rw [List.mem_singleton] at hq₂
            subst hq₂
            have hcnt_pos : 0 < st.snd.snd.count q₁ := List.count_pos_iff.mpr hq₁
            rw [hbw'_cnt q₁, Finset.card_pos] at hcnt_pos
            obtain ⟨l₁, hl₁_mem⟩ := hcnt_pos
            obtain ⟨hl₁_k, hl₁_len, l₁', hl₁'_len, hpred₁, hq1_f, hq1_s⟩ :=
              Finset.mem_filter.mp hl₁_mem
            have hl₁_lt : l₁ < k := Finset.mem_range.mp hl₁_k
            rcases List.pairwise_iff_getElem.mp hbw l₁ k hl₁_len hk' hl₁_lt
              with hfst_lt | ⟨hfst_eq, hsnd_le⟩
            · exact Or.inl (hq1_f ▸ hfst_lt)
            · refine Or.inr ⟨hq1_f.symm.trans hfst_eq, ?_⟩
              have hc1_lt_ck := shadowClass_gt_of_lt_le bw hl₁_lt hk' hsnd_le
              have hc1_pos := shadowClass_pos bw hl₁_len
              let c₁ := shadowClass bw (l₁ + 1) - 1
              have hc1_lt_c0 : c₁ < c₀ := by omega
              have hcl_l0 : shadowClass bw (l₀ + 1) = c₀ + 1 := (Finset.mem_filter.mp hl₀_mem).right
              have hl₀_lt_l₁ : l₀ < l₁ := by
                by_contra hge
                have hrel_0k :=
                  List.pairwise_iff_getElem.mp hbw l₀ k (lt_trans hl₀_lt hk') hk' hl₀_lt
                have h1 : (bw[l₁]'hl₁_len).fst ≤ (bw[l₀]'(lt_trans hl₀_lt hk')).fst :=
                  (eq_or_lt_of_le (not_lt.mp hge)).elim (fun h => h ▸ le_rfl) fun hlt =>
                    biwordRel_fst_le (List.pairwise_iff_getElem.mp hbw l₁ l₀ hl₁_len
                      (lt_trans hl₀_lt hk') hlt)
                have hf_l0 : (bw[l₀]'(lt_trans hl₀_lt hk')).fst = p.fst :=
                  le_antisymm (biwordRel_fst_le hrel_0k) (hfst_eq ▸ h1)
                have hs_l0 : (bw[l₀]'(lt_trans hl₀_lt hk')).snd ≤ p.snd :=
                  hrel_0k.elim (fun h => absurd hf_l0 (ne_of_lt h)) And.right
                have hgt := shadowClass_gt_of_lt_le bw hl₀_lt hk' hs_l0
                omega
              obtain ⟨hpw₁, hlen_eq₁, hlen_sup₁, hcells₁, _, _⟩ :=
                ih l₁ (Nat.lt_succ_of_lt hl₁_lt) (le_of_lt hl₁_len)
              have hc0_lt₁ : c₀ < (rowPass (bw.take l₁)).fst.length := by
                rw [hlen_sup₁]
                have := Finset.le_sup (f := fun t => shadowClass bw (t + 1))
                  (Finset.mem_range.mpr hl₀_lt_l₁)
                omega
              have hc1_lt₁ : c₁ < (rowPass (bw.take l₁)).fst.length := lt_trans hc1_lt_c0 hc0_lt₁
              obtain ⟨hne_c1, hmax_c1, _⟩ := hcells₁ c₁ hc1_lt₁ (by omega)
              obtain ⟨hne_c0, hmax_c0, _⟩ := hcells₁ c₀ hc0_lt₁ (by omega)
              have hmax_c1_eq : (shadowSet bw l₁ c₁).max' hne_c1 = l₁' := by
                obtain ⟨hl1'_lt, hcl1', hnone⟩ := (shadowPred_eq_some_iff bw l₁' l₁).mp hpred₁
                exact le_antisymm (Finset.max'_le _ _ _ fun t ht => by_contra fun hgt =>
                    hnone t (not_le.mp hgt) (Finset.mem_range.mp (Finset.mem_filter.mp ht).left)
                      ((Finset.mem_filter.mp ht).right.trans (by omega)))
                  (Finset.le_max' _ l₁' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl1'_lt,
                    by omega⟩))
              have hmax_c0_eq : (shadowSet bw l₁ c₀).max' hne_c0 = l₀ :=
                le_antisymm (Finset.max'_le _ _ _ fun l hl => Finset.le_max' _ l
                    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
                      (lt_trans (Finset.mem_range.mp (Finset.mem_filter.mp hl).left) hl₁_lt),
                      (Finset.mem_filter.mp hl).right⟩))
                  (Finset.le_max' _ l₀ (Finset.mem_filter.mpr
                    ⟨Finset.mem_range.mpr hl₀_lt_l₁, hcl_l0⟩))
              have hle_row := List.pairwise_iff_getElem.mp hpw₁ c₁ c₀ hc1_lt₁ hc0_lt₁ hc1_lt_c0
              rw [hmax_c1, hmax_c0] at hle_row
              simp only [hmax_c1_eq, hmax_c0_eq] at hle_row
              rw [← hq1_s, hp'_eq]
              exact hle_row
          · intro q
            rw [List.count_append, List.count_singleton, hbw'_cnt q, Finset.range_add_one,
              Finset.filter_insert]
            have hiff : (∃ hl : k < bw.length, ∃ l' : ℕ, ∃ _ : l' < bw.length,
                  shadowPred bw k = some l' ∧ (bw[k]'hl).fst = q.fst ∧ bw[l'].snd = q.snd) ↔
                (p.fst, p') = q :=
              ⟨fun ⟨_, l', _, hp, hf, hs⟩ => by
                cases Option.some.inj (hpred_some.symm.trans hp)
                exact Prod.ext hf (hp'_eq.trans hs),
               fun hq => ⟨hk', l₀, lt_trans hl₀_lt hk', hpred_some, (Prod.ext_iff.mp hq).left,
                hp'_eq ▸ (Prod.ext_iff.mp hq).right⟩⟩
            have hnotMem : k ∉ (Finset.range k).filter fun l =>
                ∃ hl : l < bw.length, ∃ l' : ℕ, ∃ _ : l' < bw.length,
                  shadowPred bw l = some l' ∧ (bw[l]'hl).fst = q.fst ∧ bw[l'].snd = q.snd := by
              simp
            by_cases hq : (p.fst, p') = q
            · simp only [hq, beq_self_eq_true, ↓reduceIte, hiff.mpr hq,
                Finset.card_insert_of_notMem hnotMem]
            · simp only [beq_eq_false_iff_ne.mpr hq, Bool.false_eq_true, ↓reduceIte, add_zero,
                mt hiff.mp hq]

private theorem list_count_take_lt {α : Type*} [DecidableEq α] (l : List α) {k : ℕ}
    (hk : k < l.length) :
    (l.take k).count (l[k]'hk) < l.count (l[k]'hk) := by
  have h1 : l.take k ++ l[k]'hk :: l.drop (k + 1) = l := by
    rw [List.cons_getElem_drop_succ (h := hk), List.take_append_drop]
  have hc := congrArg (List.count (l[k]'hk)) h1
  rw [List.count_append, List.count_cons_self] at hc
  omega

private theorem list_count_take_strictMono {α : Type*} [DecidableEq α] (l : List α) {k₁ k₂ : ℕ}
    (hk1 : k₁ < l.length) (hk2 : k₂ < l.length) (hlt : k₁ < k₂) (heq : l[k₁]'hk1 = l[k₂]'hk2) :
    (l.take k₁).count (l[k₁]'hk1) < (l.take k₂).count (l[k₂]'hk2) := by
  have htake : (l.take k₂).take k₁ = l.take k₁ :=
    by rw [List.take_take, Nat.min_eq_left (le_of_lt hlt)]
  have hk1' : k₁ < (l.take k₂).length := by simp; omega
  have hget : (l.take k₂)[k₁]'hk1' = l[k₁]'hk1 := List.getElem_take
  have hlt' := list_count_take_lt (l.take k₂) hk1'
  simpa [htake, hget, heq] using hlt'

private theorem list_exists_index_of_lt_count {α : Type*} [DecidableEq α] (l : List α) (a : α)
    {t : ℕ} (ht : t < l.count a) :
    ∃ k : Fin l.length, l[k.val] = a ∧ (l.take k.val).count a = t := by
  induction l generalizing t with
  | nil => simp at ht
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      cases t with
      | zero => exact ⟨⟨0, by simp⟩, rfl, rfl⟩
      | succ t' =>
        simp only [List.count_cons_self] at ht
        obtain ⟨k, hk_eq, hk_cnt⟩ := ih (by omega : t' < xs.count x)
        refine ⟨⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, hk_eq, ?_⟩
        simp [List.take_succ_cons, List.count_cons_self, hk_cnt]
    · simp only [List.count_cons, beq_eq_false_iff_ne.mpr hxa] at ht
      obtain ⟨k, hk_eq, hk_cnt⟩ := ih ht
      refine ⟨⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, hk_eq, ?_⟩
      simp [List.take_succ_cons, List.count_cons, beq_eq_false_iff_ne.mpr hxa, hk_cnt]

private noncomputable def matrixBiwordIdxEquiv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    Fin (matrixBiword A).length ≃ { x : (Fin m × Fin n) × ℕ // x.snd < A x.fst.fst x.fst.snd } :=
  let bw := matrixBiword A
  Equiv.ofBijective
    (fun k => ⟨(bw[k.val], (bw.take k.val).count bw[k.val]), by
      have hlt := list_count_take_lt bw k.isLt
      have hcnt := matrixBiword_count A bw[k.val].fst bw[k.val].snd
      simpa [bw] using hlt.trans_eq hcnt⟩)
    ⟨fun k₁ k₂ h => by
      have h1 : bw[k₁.val] = bw[k₂.val] := (Prod.ext_iff.mp (congrArg Subtype.val h)).left
      have h2 : (bw.take k₁.val).count bw[k₁.val] = (bw.take k₂.val).count bw[k₂.val] :=
        (Prod.ext_iff.mp (congrArg Subtype.val h)).right
      rcases lt_trichotomy k₁.val k₂.val with hlt | heq | hgt
      · exact absurd h2 (ne_of_lt (list_count_take_strictMono bw k₁.isLt k₂.isLt hlt h1))
      · exact Fin.ext heq
      · exact absurd h2.symm (ne_of_lt (list_count_take_strictMono bw k₂.isLt k₁.isLt hgt h1.symm)),
     fun ⟨⟨⟨i, j⟩, t⟩, ht⟩ => by
      have ht' : t < bw.count (i, j) := by simpa [bw, matrixBiword_count] using ht
      obtain ⟨k, hk1, hk2⟩ := list_exists_index_of_lt_count bw (i, j) ht'
      exact ⟨k, Subtype.ext (Prod.ext hk1 (by simpa [hk1] using hk2))⟩⟩

private theorem exists_transpose_biword_equiv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    let bw := matrixBiword A
    let bwT := matrixBiword A.transpose
    ∃ π : Fin bw.length ≃ Fin bwT.length,
      (∀ k : Fin bw.length, bwT[(π k).val] = (bw[k.val].snd, bw[k.val].fst)) ∧
      (∀ l k : Fin bw.length,
        (l.val < k.val ∧ bw[l.val].snd ≤ bw[k.val].snd) ↔
          ((π l).val < (π k).val ∧ bwT[(π l).val].snd ≤ bwT[(π k).val].snd)) := by
  intro bw bwT
  have hbw : bw.Pairwise (biwordRel true) := matrixBiword_pairwise A
  have hbwT : bwT.Pairwise (biwordRel true) := matrixBiword_pairwise A.transpose
  let S := { x : (Fin m × Fin n) × ℕ // x.snd < A x.fst.fst x.fst.snd }
  let ST := { x : (Fin n × Fin m) × ℕ // x.snd < A.transpose x.fst.fst x.fst.snd }
  let e1 : Fin bw.length ≃ S := matrixBiwordIdxEquiv A
  let e2 : Fin bwT.length ≃ ST := matrixBiwordIdxEquiv A.transpose
  let eswap : S ≃ ST :=
    { toFun := fun ⟨⟨⟨i, j⟩, t⟩, ht⟩ => ⟨((j, i), t), ht⟩
      invFun := fun ⟨⟨⟨j, i⟩, t⟩, ht⟩ => ⟨((i, j), t), ht⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl }
  let π : Fin bw.length ≃ Fin bwT.length := e1.trans (eswap.trans e2.symm)
  have hπ_val : ∀ k : Fin bw.length,
      bwT[(π k).val] = (bw[k.val].snd, bw[k.val].fst) ∧
      (bwT.take (π k).val).count bwT[(π k).val] = (bw.take k.val).count bw[k.val] := fun k => by
    have h := e2.apply_symm_apply (eswap (e1 k))
    have hval := congrArg Subtype.val h
    exact ⟨(Prod.ext_iff.mp hval).left, (Prod.ext_iff.mp hval).right⟩
  refine ⟨π, fun k => (hπ_val k).left, fun l k => ?_⟩
  have hno_cross : ∀ (a b : Fin bw.length), a.val < b.val → (π b).val < (π a).val →
      bw[a.val] = bw[b.val] → False := by
    intro a b hab hba hsame
    have hsameT : bwT[(π b).val] = bwT[(π a).val] := by
      rw [(hπ_val b).left, (hπ_val a).left, hsame]
    have hc1 := list_count_take_strictMono bw a.isLt b.isLt hab hsame
    have hc2 := list_count_take_strictMono bwT (π b).isLt (π a).isLt hba hsameT
    rw [(hπ_val b).right, (hπ_val a).right] at hc2
    omega
  have hrel_iff : ∀ (l k : Fin bw.length),
      (l.val < k.val ∧ bw[l.val].snd ≤ bw[k.val].snd) →
        (π l).val < (π k).val ∧ bwT[(π l).val].snd ≤ bwT[(π k).val].snd := by
    intro l k ⟨hlk, hsnd⟩
    have hfst : bw[l.val].fst ≤ bw[k.val].fst :=
      biwordRel_fst_le (List.pairwise_iff_getElem.mp hbw l.val k.val l.isLt k.isLt hlk)
    have hsnd' : bwT[(π l).val].snd ≤ bwT[(π k).val].snd := by
      rw [(hπ_val l).left, (hπ_val k).left]
      exact hfst
    refine ⟨?_, hsnd'⟩
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
    · have := π.injective (Fin.ext heq.symm)
      omega
    · rcases List.pairwise_iff_getElem.mp hbwT (π k).val (π l).val (π k).isLt (π l).isLt hgt
        with h1 | ⟨h1, h2⟩
      · rw [(hπ_val k).left, (hπ_val l).left] at h1
        exact not_lt_of_ge hsnd h1
      · rw [(hπ_val k).left, (hπ_val l).left] at h1 h2
        dsimp only at h1 h2
        exact hno_cross l k hlk hgt
          (Prod.ext (le_antisymm hfst h2) (le_antisymm hsnd (le_of_eq h1)))
  refine ⟨hrel_iff l k, fun ⟨hlkT, hsndT⟩ => ?_⟩
  have hfstT : bwT[(π l).val].fst ≤ bwT[(π k).val].fst :=
    biwordRel_fst_le (List.pairwise_iff_getElem.mp hbwT (π l).val (π k).val (π l).isLt (π k).isLt
      hlkT)
  have hsnd : bw[l.val].snd ≤ bw[k.val].snd := by
    rw [(hπ_val l).left, (hπ_val k).left] at hfstT
    exact hfstT
  have hfst : bw[l.val].fst ≤ bw[k.val].fst := by
    rw [(hπ_val l).left, (hπ_val k).left] at hsndT
    exact hsndT
  refine ⟨?_, hsnd⟩
  by_contra hge
  rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
  · have := congrArg (fun x => (π x).val) (Fin.ext heq)
    omega
  · rcases List.pairwise_iff_getElem.mp hbw k.val l.val k.isLt l.isLt hgt with h1 | ⟨h1, h2⟩
    · exact not_lt_of_ge hfst h1
    · exact hno_cross k l hgt hlkT (Prod.ext h1 (le_antisymm h2 hsnd))

private theorem foldRsk_matrixBiword_transpose {m n N : ℕ} (A : Matrix (Fin m) (Fin n) ℕ)
    (hA : ∑ i : Fin m, ∑ j : Fin n, A i j = N) :
    foldRsk true (matrixBiword A.transpose) = (foldRsk true (matrixBiword A)).swap := by
  induction N using Nat.strong_induction_on generalizing A with
  | ind N ih =>
    cases N with
    | zero =>
      have h1 : (matrixBiword A).length = 0 := (matrixBiword_length A).trans hA
      have h2 : (matrixBiword A.transpose).length = 0 := by
        rw [matrixBiword_length]
        simp only [Matrix.transpose_apply]
        rw [Finset.sum_comm]
        exact hA
      rw [List.eq_nil_of_length_eq_zero h1, List.eq_nil_of_length_eq_zero h2]
      rfl
    | succ N' =>
      set bw := matrixBiword A
      set bwT := matrixBiword A.transpose
      have hlen_bw : bw.length = N' + 1 := (matrixBiword_length A).trans hA
      have hlen_bwT : bwT.length = N' + 1 := by
        rw [matrixBiword_length]
        simp only [Matrix.transpose_apply]
        rw [Finset.sum_comm]
        exact hA
      have hne_bw : bw ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hne_bwT : bwT ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hbw_pw : bw.Pairwise (biwordRel true) := matrixBiword_pairwise A
      have hbwT_pw : bwT.Pairwise (biwordRel true) := matrixBiword_pairwise A.transpose
      obtain ⟨π, hπ_swap, hπ_ord⟩ := exists_transpose_biword_equiv A
      have hcls_eq : ∀ k : Fin bw.length,
          shadowClass bwT ((π k).val + 1) = shadowClass bw (k.val + 1) := by
        suffices ∀ r : ℕ, ∀ k : Fin bw.length, k.val = r →
            shadowClass bwT ((π k).val + 1) = shadowClass bw (k.val + 1) from
          fun k => this k.val k rfl
        intro r
        induction r using Nat.strong_induction_on with
        | ind r ihr =>
          rintro k rfl
          obtain ⟨c, hc⟩ : ∃ c, shadowClass bw (k.val + 1) = c + 1 :=
            ⟨shadowClass bw (k.val + 1) - 1, (Nat.sub_add_cancel (shadowClass_pos bw k.isLt)).symm⟩
          rw [hc, shadowClass_eq_succ_iff bwT (π k).isLt]
          obtain ⟨hall, hbot⟩ := (shadowClass_eq_succ_iff bw k.isLt).mp hc
          refine ⟨fun l' hl' hle' => ?_, ?_⟩
          · let l := π.symm ⟨l', lt_trans hl' (π k).isLt⟩
            have hπl : π l = ⟨l', lt_trans hl' (π k).isLt⟩ := π.apply_symm_apply _
            have hord := (hπ_ord l k).mpr ⟨by simpa [hπl] using hl', by simpa [hπl] using hle'⟩
            have hih := ihr l.val hord.left l rfl
            rw [hπl] at hih
            rw [hih]
            exact hall l.val hord.left hord.right
          · rcases hbot with rfl | ⟨l, hlk, hle, hcl⟩
            · exact Or.inl rfl
            · let lFin : Fin bw.length := ⟨l, lt_trans hlk k.isLt⟩
              have hord := (hπ_ord lFin k).mp ⟨hlk, hle⟩
              exact Or.inr ⟨(π lFin).val, hord.left, hord.right, (ihr l hlk lFin rfl).trans hcl⟩
      have hinv_A := rowPass_shadow_inv bw hbw_pw bw.length le_rfl
      have hinv_AT := rowPass_shadow_inv bwT hbwT_pw bwT.length le_rfl
      simp only [List.take_length] at hinv_A hinv_AT
      obtain ⟨_, hlen_eq_A, hlen_sup_A, hcells_A, hbw'_pw_A, hbw'_cnt_A⟩ := hinv_A
      obtain ⟨_, hlen_eq_AT, hlen_sup_AT, hcells_AT, hbw'_pw_AT, hbw'_cnt_AT⟩ := hinv_AT
      have hlen_r0 : (rowPass bwT).fst.length = (rowPass bw).fst.length := by
        rw [hlen_sup_AT, hlen_sup_A]
        refine le_antisymm (Finset.sup_le fun l' hl' => ?_) (Finset.sup_le fun l hl => ?_)
        · let k := π.symm ⟨l', Finset.mem_range.mp hl'⟩
          have hπk : π k = ⟨l', Finset.mem_range.mp hl'⟩ := π.apply_symm_apply _
          have h := hcls_eq k
          rw [hπk] at h
          rw [h]
          exact Finset.le_sup (f := fun l => shadowClass bw (l + 1)) (Finset.mem_range.mpr k.isLt)
        · let k : Fin bw.length := ⟨l, Finset.mem_range.mp hl⟩
          rw [← hcls_eq k]
          exact Finset.le_sup (f := fun l' => shadowClass bwT (l' + 1))
            (Finset.mem_range.mpr (π k).isLt)
      have hπ_mem_class : ∀ c (k : Fin bw.length),
          k.val ∈ shadowSet bw bw.length c ↔ (π k).val ∈ shadowSet bwT bwT.length c := fun c k => by
        simp only [shadowSet, Finset.mem_filter, Finset.mem_range, hcls_eq k]
        exact ⟨fun ⟨_, h⟩ => ⟨(π k).isLt, h⟩, fun ⟨_, h⟩ => ⟨k.isLt, h⟩⟩
      have hπ_rev_class : ∀ c (k₁ k₂ : Fin bw.length),
          k₁.val ∈ shadowSet bw bw.length c → k₂.val ∈ shadowSet bw bw.length c →
          (k₁.val < k₂.val ↔ (π k₂).val < (π k₁).val) := fun c k₁ k₂ h1 h2 => by
        have h1T := (hπ_mem_class c k₁).mp h1
        have h2T := (hπ_mem_class c k₂).mp h2
        constructor
        · intro hlt
          have hst := shadowSet_strict_order hbw_pw le_rfl h1 h2 hlt
          by_contra hge
          rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hltT
          · have := π.injective (Fin.ext heq)
            omega
          · have hstT := shadowSet_strict_order hbwT_pw le_rfl h1T h2T hltT
            rw [hπ_swap k₁, hπ_swap k₂] at hstT
            exact not_lt_of_gt hst.right hstT.left
        · intro hltT
          have hstT := shadowSet_strict_order hbwT_pw le_rfl h2T h1T hltT
          by_contra hge
          rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt
          · have := congrArg (fun x => (π x).val) (Fin.ext heq)
            omega
          · have hst := shadowSet_strict_order hbw_pw le_rfl h2 h1 hlt
            rw [hπ_swap k₁, hπ_swap k₂] at hstT
            exact not_lt_of_gt hst.left hstT.right
      have hπ_rev_le : ∀ c (k₁ k₂ : Fin bw.length),
          k₁.val ∈ shadowSet bw bw.length c → k₂.val ∈ shadowSet bw bw.length c →
          k₁.val ≤ k₂.val → (π k₂).val ≤ (π k₁).val := fun c k₁ k₂ h1 h2 hle =>
        (eq_or_lt_of_le hle).elim (fun heq => by rw [Fin.ext heq])
          fun hlt => le_of_lt ((hπ_rev_class c k₁ k₂ h1 h2).mp hlt)
      have hπ_pull : ∀ c l' (hl' : l' ∈ shadowSet bwT bwT.length c),
          ∃ k : Fin bw.length, k.val ∈ shadowSet bw bw.length c ∧ (π k).val = l' := by
        intro c l' hl'
        let k := π.symm ⟨l', Finset.mem_range.mp (Finset.mem_filter.mp hl').left⟩
        have hπk : π k = ⟨l', Finset.mem_range.mp (Finset.mem_filter.mp hl').left⟩ :=
          π.apply_symm_apply _
        exact ⟨k, (hπ_mem_class c k).mpr (by simpa [hπk] using hl'), congrArg Fin.val hπk⟩
      have hr0P_eq : (rowPass bwT).fst = (rowPass bw).snd.fst := by
        refine List.ext_getElem (by omega) fun c hc1 hc2 => ?_
        obtain ⟨hneT, hmaxT, _⟩ := hcells_AT c hc1 (by omega)
        obtain ⟨hneA, _, hminA⟩ := hcells_A c (by omega) hc2
        rw [hmaxT, hminA]
        let kMin : Fin bw.length := ⟨(shadowSet bw bw.length c).min' hneA,
          Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem _ hneA)).left⟩
        have hmaxT_eq : (shadowSet bwT bwT.length c).max' hneT = (π kMin).val :=
          le_antisymm (Finset.max'_le _ _ _ fun l' hl' => by
              obtain ⟨k, hk_in, rfl⟩ := hπ_pull c l' hl'
              exact hπ_rev_le c kMin k (Finset.min'_mem _ hneA) hk_in (Finset.min'_le _ _ hk_in))
            (Finset.le_max' _ _ ((hπ_mem_class c kMin).mp (Finset.min'_mem _ hneA)))
        have hsw := hπ_swap kMin
        change bwT[(π kMin).val] = (bw[kMin.val].snd, bw[kMin.val].fst) at hsw
        simp only [hmaxT_eq, hsw]
        rfl
      have hr0Q_eq : (rowPass bwT).snd.fst = (rowPass bw).fst := by
        refine List.ext_getElem (by omega) fun c hc1 hc2 => ?_
        obtain ⟨hneT, _, hminT⟩ := hcells_AT c (by omega) hc1
        obtain ⟨hneA, hmaxA, _⟩ := hcells_A c hc2 (by omega)
        rw [hminT, hmaxA]
        let kMax : Fin bw.length := ⟨(shadowSet bw bw.length c).max' hneA,
          Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ hneA)).left⟩
        have hminT_eq : (shadowSet bwT bwT.length c).min' hneT = (π kMax).val :=
          le_antisymm (Finset.min'_le _ _ ((hπ_mem_class c kMax).mp (Finset.max'_mem _ hneA)))
            (Finset.le_min' _ _ _ fun l' hl' => by
              obtain ⟨k, hk_in, rfl⟩ := hπ_pull c l' hl'
              exact hπ_rev_le c k kMax hk_in (Finset.max'_mem _ hneA) (Finset.le_max' _ _ hk_in))
        have hsw := hπ_swap kMax
        change bwT[(π kMax).val] = (bw[kMax.val].snd, bw[kMax.val].fst) at hsw
        simp only [hminT_eq, hsw]
        rfl
      have hbw'_cnt_swap : ∀ (i : Fin m) (j : Fin n),
          (rowPass bwT).snd.snd.count (j, i) = (rowPass bw).snd.snd.count (i, j) := by
        intro i j
        rw [hbw'_cnt_AT (j, i), hbw'_cnt_A (i, j)]
        have hpred_swap : ∀ (k₁ k₂ : Fin bw.length),
            shadowPred bw k₂.val = some k₁.val ↔
              shadowPred bwT (π k₁).val = some (π k₂).val := fun k₁ k₂ => by
          rw [shadowPred_eq_some_iff, shadowPred_eq_some_iff, hcls_eq k₁, hcls_eq k₂]
          let c := shadowClass bw (k₂.val + 1) - 1
          have hpos2 := shadowClass_pos bw k₂.isLt
          have hmem_c : ∀ k : Fin bw.length,
              shadowClass bw (k.val + 1) = shadowClass bw (k₂.val + 1) →
              k.val ∈ shadowSet bw bw.length c := fun k hk =>
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.isLt, by omega⟩
          have hc2 := hmem_c k₂ rfl
          constructor
          · rintro ⟨hlt, hcl, hnone⟩
            have hc1 := hmem_c k₁ hcl
            refine ⟨(hπ_rev_class c k₁ k₂ hc1 hc2).mp hlt, hcl.symm, fun t' ht1 ht2 hct => ?_⟩
            let kt := π.symm ⟨t', lt_trans ht2 (π k₁).isLt⟩
            have hπkt : π kt = ⟨t', lt_trans ht2 (π k₁).isLt⟩ := π.apply_symm_apply _
            have hckt : shadowClass bw (kt.val + 1) = shadowClass bw (k₂.val + 1) := by
              have hclt := hcls_eq kt
              rw [hπkt] at hclt
              dsimp only at hclt
              omega
            have hct_mem := hmem_c kt hckt
            exact hnone kt.val
              ((hπ_rev_class c k₁ kt hc1 hct_mem).mpr (by simpa [hπkt] using ht2))
              ((hπ_rev_class c kt k₂ hct_mem hc2).mpr (by simpa [hπkt] using ht1)) hckt
          · rintro ⟨hltT, hcl, hnoneT⟩
            have hc1 := hmem_c k₁ hcl.symm
            refine ⟨(hπ_rev_class c k₁ k₂ hc1 hc2).mpr hltT, hcl.symm, fun t ht1 ht2 hct => ?_⟩
            let kt : Fin bw.length := ⟨t, lt_trans ht2 k₂.isLt⟩
            have hct_mem := hmem_c kt hct
            exact hnoneT (π kt).val ((hπ_rev_class c kt k₂ hct_mem hc2).mp ht2)
              ((hπ_rev_class c k₁ kt hc1 hct_mem).mp ht1) ((hcls_eq kt).trans (hct.trans hcl))
        symm
        refine Finset.card_bij
          (fun l _ => match shadowPred bw l with
            | none => 0
            | some l₁ => if hl₁ : l₁ < bw.length then (π ⟨l₁, hl₁⟩).val else 0)
          (fun l hl => by
            obtain ⟨_, hl_len, l₁, hl₁_len, hpred, hf, hs⟩ := Finset.mem_filter.mp hl
            simp only [hpred, hl₁_len, ↓reduceDIte]
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (π ⟨l₁, hl₁_len⟩).isLt,
              (π ⟨l₁, hl₁_len⟩).isLt, (π ⟨l, hl_len⟩).val, (π ⟨l, hl_len⟩).isLt,
              (hpred_swap ⟨l₁, hl₁_len⟩ ⟨l, hl_len⟩).mp hpred,
              (congrArg Prod.fst (hπ_swap ⟨l₁, hl₁_len⟩)).trans hs,
              (congrArg Prod.snd (hπ_swap ⟨l, hl_len⟩)).trans hf⟩)
          (fun l₁ hl₁ l₂ hl₂ heq => by
            obtain ⟨_, hl1_len, p₁, hp1_len, hpred1, _, _⟩ := Finset.mem_filter.mp hl₁
            obtain ⟨_, hl2_len, p₂, hp2_len, hpred2, _, _⟩ := Finset.mem_filter.mp hl₂
            simp only [hpred1, hpred2, hp1_len, hp2_len, ↓reduceDIte] at heq
            have hp_eq : (⟨p₁, hp1_len⟩ : Fin bw.length) = ⟨p₂, hp2_len⟩ :=
              π.injective (Fin.ext heq)
            have h1T := (hpred_swap ⟨p₁, hp1_len⟩ ⟨l₁, hl1_len⟩).mp hpred1
            have h2T := (hpred_swap ⟨p₂, hp2_len⟩ ⟨l₂, hl2_len⟩).mp hpred2
            rw [hp_eq] at h1T
            rw [h1T] at h2T
            exact congrArg Fin.val (π.injective (Fin.ext (Option.some.inj h2T))))
          (fun lT hlT => by
            obtain ⟨_, hlT_len, pT, hpT_len, hpredT, hfT, hsT⟩ := Finset.mem_filter.mp hlT
            let k₁ := π.symm ⟨lT, hlT_len⟩
            let k₂ := π.symm ⟨pT, hpT_len⟩
            have hπ1 : π k₁ = ⟨lT, hlT_len⟩ := π.apply_symm_apply _
            have hπ2 : π k₂ = ⟨pT, hpT_len⟩ := π.apply_symm_apply _
            have hpred : shadowPred bw k₂.val = some k₁.val :=
              (hpred_swap k₁ k₂).mpr (by simpa [hπ1, hπ2] using hpredT)
            refine ⟨k₂.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k₂.isLt, k₂.isLt,
              k₁.val, k₁.isLt, hpred, ?_, ?_⟩, ?_⟩
            · have h2 : bwT[pT]'hpT_len = (bw[k₂.val].snd, bw[k₂.val].fst) := by
                simpa only [hπ2] using hπ_swap k₂
              exact (Prod.ext_iff.mp h2).right.symm.trans hsT
            · have h1 : bwT[lT]'hlT_len = (bw[k₁.val].snd, bw[k₁.val].fst) := by
                simpa only [hπ1] using hπ_swap k₁
              exact (Prod.ext_iff.mp h1).left.symm.trans hfT
            · have hk1_lt : k₁.val < bw.length := k₁.isLt
              simp only [hpred, hk1_lt, ↓reduceDIte, Fin.eta]
              exact congrArg Fin.val hπ1)
      let A' : Matrix (Fin m) (Fin n) ℕ := fun i j => (rowPass bw).snd.snd.count (i, j)
      have hbw'_eq : (rowPass bw).snd.snd = matrixBiword A' :=
        list_eq_of_pairwise_biwordRel_true_of_count_eq hbw'_pw_A (matrixBiword_pairwise A')
          fun ⟨i, j⟩ => (matrixBiword_count A' i j).symm
      have hbwT'_eq : (rowPass bwT).snd.snd = matrixBiword A'.transpose :=
        list_eq_of_pairwise_biwordRel_true_of_count_eq hbw'_pw_AT
          (matrixBiword_pairwise A'.transpose) fun ⟨j, i⟩ => by
            rw [matrixBiword_count, Matrix.transpose_apply]
            exact hbw'_cnt_swap i j
      have hsum_A' : ∑ i : Fin m, ∑ j : Fin n, A' i j = (rowPass bw).snd.snd.length :=
        list_count_eq_sum_fin (rowPass bw).snd.snd
      have hlen_lt : (rowPass bw).snd.snd.length < N' + 1 := by
        have hsum_fold := (foldRsk_spec true bw hbw_pw).right.right.right.left
        rw [foldRsk_eq_rowPass bw hne_bw, List.map_cons, List.sum_cons] at hsum_fold
        have hsum_tail := (foldRsk_spec true (rowPass bw).snd.snd hbw'_pw_A).right.right.right.left
        have hr0_pos : 1 ≤ (rowPass bw).fst.length := by
          rw [hlen_sup_A]
          have h0 : 0 < bw.length := by omega
          have := Finset.le_sup (f := fun l => shadowClass bw (l + 1)) (Finset.mem_range.mpr h0)
          have := shadowClass_pos bw h0
          omega
        omega
      have hih_tail := ih (rowPass bw).snd.snd.length hlen_lt A' hsum_A'
      rw [foldRsk_eq_rowPass bw hne_bw, foldRsk_eq_rowPass bwT hne_bwT,
        hr0P_eq, hr0Q_eq, hbw'_eq, hbwT'_eq, hih_tail]
      rfl

end ViennotShadowLines

/-- **Knuth–Viennot transpose symmetry:** transposing `A` swaps `P` and `Q`. -/
theorem rskMatrixEquiv_transpose {m n N : ℕ} (A : Matrix (Fin m) (Fin n) ℕ)
    (hA : ∑ i : Fin m, ∑ j : Fin n, A i j = N) :
    rskMatrixEquiv n m N ⟨A.transpose, by
        simp only [Matrix.transpose_apply]; rw [Finset.sum_comm]; exact hA⟩ =
      ⟨(rskMatrixEquiv m n N ⟨A, hA⟩).fst, (rskMatrixEquiv m n N ⟨A, hA⟩).snd.swap⟩ := by
  have hfold := foldRsk_matrixBiword_transpose A hA
  have hspecA := foldRsk_spec true (matrixBiword A) (matrixBiword_pairwise A)
  have hspecAT := foldRsk_spec true (matrixBiword A.transpose) (matrixBiword_pairwise A.transpose)
  let pqA := foldRsk true (matrixBiword A)
  let pqAT := foldRsk true (matrixBiword A.transpose)
  have hP_eq : pqAT.fst = pqA.snd := congrArg Prod.fst hfold
  have hQ_eq : pqAT.snd = pqA.fst := congrArg Prod.snd hfold
  have hshA : pqA.snd.map List.length = pqA.fst.map List.length := hspecA.right.right.left
  have hshAT : pqAT.snd.map List.length = pqAT.fst.map List.length := hspecAT.right.right.left
  have hAT : ∑ j : Fin n, ∑ i : Fin m, A.transpose j i = N := by
    simp only [Matrix.transpose_apply]
    rw [Finset.sum_comm]
    exact hA
  have hlam : (rskMatrixEquiv n m N ⟨A.transpose, hAT⟩).fst =
      (rskMatrixEquiv m n N ⟨A, hA⟩).fst := by
    apply Subtype.ext
    change pqAT.fst.map List.length = pqA.fst.map List.length
    rw [hP_eq, hshA]
  refine sigma_ssytPair_ext (f := id) hlam (fun c => ?_) (fun c => ?_)
  · change (listTabToSSYT pqAT.fst hspecAT.left).val c =
      (castSSYT hshA (listTabToSSYT pqA.snd hspecA.right.left)).val
        (castShapeCell (congrArg Subtype.val hlam) c)
    rw [castSSYT_apply]
    simp only [listTabToSSYT, hP_eq]
    exact list_getElem_getElem_congr pqA.snd _ _ _ _
      ((castShapeCell_fst _ _).trans (castShapeCell_fst _ _)).symm
      ((castShapeCell_snd _ _).trans (castShapeCell_snd _ _)).symm
  · have hce := castSSYT_apply hshAT (listTabToSSYT pqAT.snd hspecAT.right.left) c
    change (castSSYT hshAT (listTabToSSYT pqAT.snd hspecAT.right.left)).val c =
      (listTabToSSYT pqA.fst hspecA.left).val (castShapeCell (congrArg Subtype.val hlam) c)
    rw [hce]
    simp only [listTabToSSYT, hQ_eq]
    exact list_getElem_getElem_congr pqA.fst _ _ _ _
      ((castShapeCell_fst _ _).trans (castShapeCell_fst _ _).symm)
      ((castShapeCell_snd _ _).trans (castShapeCell_snd _ _).symm)

private theorem matrixBiword_permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    matrixBiword (permMatrix σ) = (List.finRange n).map fun i => (i, σ i) := by
  have hrow : ∀ (L : List (Fin n)) (i a : Fin n), L.Nodup → a ∈ L →
      (L.flatMap fun j => List.replicate (if a = j then 1 else 0) (i, j)) = [(i, a)] := by
    intro L i a hnd hmem
    induction L with
    | nil => simp at hmem
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · have hnil : (xs.flatMap fun j => List.replicate (if a = j then 1 else 0) (i, j)) = [] :=
          List.flatMap_eq_nil_iff.mpr fun j hj => by
            have hne : a ≠ j := fun h => hnd.left (h ▸ hj)
            simp [hne]
        simp [hnil]
      · have hne : a ≠ x := fun h => hnd.left (h ▸ hmem')
        simp [hne, ih hnd.right hmem']
  unfold matrixBiword permMatrix
  trans (List.finRange n).flatMap fun i => [(i, σ i)]
  · exact List.flatMap_congr fun i _ =>
      hrow _ i (σ i) (List.nodup_finRange n) (List.mem_finRange _)
  · induction List.finRange n with
    | nil => rfl
    | cons a as ih => simp [ih]

private theorem permMatrix_transpose {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permMatrix σ).transpose = permMatrix σ⁻¹ := by
  ext i j
  simp only [Matrix.transpose_apply, permMatrix]
  by_cases h : σ j = i
  · have h' : σ⁻¹ i = j := h ▸ Equiv.symm_apply_apply σ j
    simp only [h, h', ↓reduceIte]
  · have h' : σ⁻¹ i ≠ j := fun h2 => h (h2 ▸ Equiv.apply_symm_apply σ i)
    simp only [h, h', ↓reduceIte]

/-- Cell-for-cell foldl pin, inversion symmetry, and involution characterization for `rskPermEquiv`.
-/
theorem rskPermEquiv_eq_foldl_and_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    let pq := ((List.finRange n).map fun i => (i, σ i)).foldl
      (fun (acc : List (List (Fin n)) × List (List (Fin n))) p =>
        rskInsertStep true acc.fst acc.snd p.fst p.snd) ([], [])
    let ⟨lam, (P, Q)⟩ := rskPermEquiv n σ
    lam.val = pq.fst.map List.length ∧
    (∀ c : ShapeCell lam.val,
      some ((Fin.cast ((mem_partitionShapes_iff.mp lam.property).right.right)
          (P.val c))) =
        (pq.fst[c.fst.val]?).bind (fun row => row[c.snd.val]?) ∧
      some ((Fin.cast ((mem_partitionShapes_iff.mp lam.property).right.right)
          (Q.val c))) =
        (pq.snd[c.fst.val]?).bind (fun row => row[c.snd.val]?)) ∧
    rskPermEquiv n σ⁻¹ = ⟨lam, (Q, P)⟩ ∧
    (σ * σ = 1 ↔ P = Q) := by
  dsimp only
  have hsum_ones : (∑ _i : Fin n, (1 : ℕ)) = n := by simp
  have hsum_perm : ∑ i : Fin n, ∑ j : Fin n, permMatrix σ i j = n := by
    simp [permMatrix_rowSum]
  have hperm_eq_mat : ∀ (τ : Equiv.Perm (Fin n)),
      let hτ : ∑ i : Fin n, ∑ j : Fin n, permMatrix τ i j = n := by simp [permMatrix_rowSum]
      (rskPermEquiv n τ).fst = (rskMatrixEquiv n n n ⟨permMatrix τ, hτ⟩).fst ∧
      ∀ (heq : (rskPermEquiv n τ).fst.val = (rskMatrixEquiv n n n ⟨permMatrix τ, hτ⟩).fst.val)
        (c : ShapeCell (rskPermEquiv n τ).fst.val),
        Fin.cast ((mem_partitionShapes_iff.mp (rskPermEquiv n τ).fst.property).right.right)
          ((rskPermEquiv n τ).snd.fst.val c) =
        (rskMatrixEquiv n n n ⟨permMatrix τ, hτ⟩).snd.fst.val (castShapeCell heq c) ∧
        Fin.cast ((mem_partitionShapes_iff.mp (rskPermEquiv n τ).fst.property).right.right)
          ((rskPermEquiv n τ).snd.snd.val c) =
        (rskMatrixEquiv n n n ⟨permMatrix τ, hτ⟩).snd.snd.val (castShapeCell heq c) := by
    intro τ hτ
    have haux : ∀ (m : ℕ) (hm : m = n)
        (x : Σ lam : PartitionShape m,
          { P : SSYT lam.val n // ssytCountWeight P.val = fun _ => 1 } ×
          { Q : SSYT lam.val n // ssytCountWeight Q.val = fun _ => 1 }),
        (sigmaSSYTOneWeightToSYT hm x).fst.val = x.fst.val ∧
        ∀ (heq : (sigmaSSYTOneWeightToSYT hm x).fst.val = x.fst.val)
          (c : ShapeCell (sigmaSSYTOneWeightToSYT hm x).fst.val),
          Fin.cast ((mem_partitionShapes_iff.mp (sigmaSSYTOneWeightToSYT hm
            x).fst.property).right.right)
            ((sigmaSSYTOneWeightToSYT hm x).snd.fst.val c) =
          x.snd.fst.val.val (castShapeCell heq c) ∧
          Fin.cast ((mem_partitionShapes_iff.mp (sigmaSSYTOneWeightToSYT hm
            x).fst.property).right.right)
            ((sigmaSSYTOneWeightToSYT hm x).snd.snd.val c) =
          x.snd.snd.val.val (castShapeCell heq c) := by
      rintro m rfl ⟨lam, ⟨⟨P, hP⟩, ⟨Q, hQ⟩⟩⟩
      exact ⟨rfl, fun _ _ => ⟨Fin.ext rfl, Fin.ext rfl⟩⟩
    have hgen : ∀ (m : ℕ) (hm : m = n) (hsum : ∑ i : Fin n, ∑ j : Fin n, permMatrix τ i j = m),
        (rskMatrixEquiv n n m ⟨permMatrix τ, hsum⟩).fst.val =
          (rskMatrixEquiv n n n ⟨permMatrix τ, hτ⟩).fst.val ∧
        ∀ (hyz : (rskMatrixEquiv n n m ⟨permMatrix τ, hsum⟩).fst.val =
            (rskMatrixEquiv n n n ⟨permMatrix τ, hτ⟩).fst.val)
          (c : ShapeCell (rskMatrixEquiv n n m ⟨permMatrix τ, hsum⟩).fst.val),
          (rskMatrixEquiv n n m ⟨permMatrix τ, hsum⟩).snd.fst.val c =
            (rskMatrixEquiv n n n ⟨permMatrix τ, hτ⟩).snd.fst.val (castShapeCell hyz c) ∧
          (rskMatrixEquiv n n m ⟨permMatrix τ, hsum⟩).snd.snd.val c =
            (rskMatrixEquiv n n n ⟨permMatrix τ, hτ⟩).snd.snd.val (castShapeCell hyz c) := by
      rintro m rfl _
      exact ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩
    have h1 := haux (∑ _ : Fin n, 1) hsum_ones
      (rskContingencyEquiv (fun _ => 1) (fun _ => 1) (permToContingencyEquiv n τ))
    have h2 := hgen (∑ _ : Fin n, 1) hsum_ones
      (Finset.sum_congr rfl fun i _ => permMatrix_rowSum τ i)
    refine ⟨Subtype.ext (h1.left.trans h2.left), fun heq c => ?_⟩
    have hc1 := h1.right h1.left c
    have hc2 := h2.right h2.left (castShapeCell h1.left c)
    have hcell : castShapeCell h2.left (castShapeCell h1.left c) = castShapeCell heq c :=
      shapeCell_ext
        (((castShapeCell_fst _ _).trans (castShapeCell_fst _ _)).trans (castShapeCell_fst _ _).symm)
        (((castShapeCell_snd _ _).trans (castShapeCell_snd _ _)).trans (castShapeCell_snd _ _).symm)
    exact ⟨(hc1.left.trans hc2.left).trans (congrArg _ hcell),
      (hc1.right.trans hc2.right).trans (congrArg _ hcell)⟩
  have hσ := hperm_eq_mat σ
  have hfold := rskMatrixEquiv_eq_foldl_insert ⟨permMatrix σ, hsum_perm⟩
  rw [matrixBiword_permMatrix σ] at hfold
  have hinv_eq : rskPermEquiv n σ⁻¹ =
      ⟨(rskPermEquiv n σ).fst, (rskPermEquiv n σ).snd.swap⟩ := by
    have hσi := hperm_eq_mat σ⁻¹
    have htr := rskMatrixEquiv_transpose (permMatrix σ) hsum_perm
    have htr' : rskMatrixEquiv n n n ⟨permMatrix σ⁻¹, by simp [permMatrix_rowSum]⟩ =
        ⟨(rskMatrixEquiv n n n ⟨permMatrix σ, hsum_perm⟩).fst,
          (rskMatrixEquiv n n n ⟨permMatrix σ, hsum_perm⟩).snd.swap⟩ := by
      convert htr using 2
      exact Subtype.ext (permMatrix_transpose σ).symm
    have hfst_inv : (rskPermEquiv n σ⁻¹).fst = (rskPermEquiv n σ).fst := by
      rw [hσi.left, congrArg Sigma.fst htr', ← hσ.left]
    refine Sigma.ext hfst_inv ?_
    have hSYT_heq : ∀ (lam₁ lam₂ : PartitionShape n) (hl : lam₁ = lam₂)
        (p₁ : SYT lam₁.val × SYT lam₁.val) (p₂ : SYT lam₂.val × SYT lam₂.val),
        (∀ c : ShapeCell lam₁.val,
          (p₁.fst.val c).val = (p₂.fst.val (castShapeCell (congrArg Subtype.val hl) c)).val) →
        (∀ c : ShapeCell lam₁.val,
          (p₁.snd.val c).val = (p₂.snd.val (castShapeCell (congrArg Subtype.val hl) c)).val) →
        HEq p₁ p₂ := by
      rintro _ _ rfl p₁ p₂ h1 h2
      exact heq_of_eq (Prod.ext (Subtype.ext (funext fun c => Fin.ext (h1 c)))
        (Subtype.ext (funext fun c => Fin.ext (h2 c))))
    have hsw : ∀ (x y : Σ lam : PartitionShape n, SSYT lam.val n × SSYT lam.val n)
        (hxy : x = y) (c₁ : ShapeCell x.fst.val) (c₂ : ShapeCell y.fst.val),
        c₁.fst.val = c₂.fst.val → c₁.snd.val = c₂.snd.val →
        (x.snd.fst.val c₁).val = (y.snd.fst.val c₂).val ∧
        (x.snd.snd.val c₁).val = (y.snd.snd.val c₂).val := by
      rintro _ _ rfl c₁ c₂ ha hb
      rw [shapeCell_ext ha hb]
      exact ⟨rfl, rfl⟩
    refine hSYT_heq _ _ hfst_inv _ _ (fun c => ?_) (fun c => ?_)
    · dsimp only [Prod.swap]
      have h1 := congrArg Fin.val (hσi.right (congrArg Subtype.val hσi.left) c).left
      have h2 := congrArg Fin.val (hσ.right (congrArg Subtype.val hσ.left)
        (castShapeCell (congrArg Subtype.val hfst_inv) c)).right
      simp only [Fin.val_cast] at h1 h2
      rw [h1, h2]
      exact (hsw _ _ htr' _ _ (by simp [castShapeCell_fst]) (by simp [castShapeCell_snd])).left
    · dsimp only [Prod.swap]
      have h1 := congrArg Fin.val (hσi.right (congrArg Subtype.val hσi.left) c).right
      have h2 := congrArg Fin.val (hσ.right (congrArg Subtype.val hσ.left)
        (castShapeCell (congrArg Subtype.val hfst_inv) c)).left
      simp only [Fin.val_cast] at h1 h2
      rw [h1, h2]
      exact (hsw _ _ htr' _ _ (by simp [castShapeCell_fst]) (by simp [castShapeCell_snd])).right
  refine ⟨(congrArg Subtype.val hσ.left).trans hfold.left, fun c => ?_, hinv_eq, ?_⟩
  · have hc := hσ.right (congrArg Subtype.val hσ.left) c
    rw [hc.left, hc.right]
    simpa only [Equiv.toFun_as_coe, castShapeCell_fst, castShapeCell_snd] using
      hfold.right (castShapeCell (congrArg Subtype.val hσ.left) c)
  · have hmul_iff : σ * σ = 1 ↔ σ⁻¹ = σ :=
      ⟨inv_eq_of_mul_eq_one_right, fun h => (congrArg (· * σ) h.symm).trans (inv_mul_cancel σ)⟩
    rw [hmul_iff, ← (rskPermEquiv n).injective.eq_iff, hinv_eq]
    exact ⟨fun h => (Prod.ext_iff.mp (eq_of_heq (Sigma.ext_iff.mp h).right)).left.symm,
      fun h => Sigma.ext rfl (heq_of_eq (Prod.ext h.symm h))⟩

/-- **Frobenius–Young degree-square identity** and **involution enumeration identity**. -/
theorem frobenius_young_and_involution_card (n : ℕ) :
    (∑ lam : PartitionShape n, (sytFinset lam.val).card ^ 2 = n.factorial) ∧
    (∑ lam : PartitionShape n, (sytFinset lam.val).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ * σ = 1).card) := by
  constructor
  · have hcard := Fintype.card_congr (rskPermEquiv n)
    rw [Fintype.card_perm, Fintype.card_fin, Fintype.card_sigma] at hcard
    rw [hcard]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [Fintype.card_prod, Fintype.card_coe, sq]
  · have hbij : (∑ lam : PartitionShape n, (sytFinset lam.val).card) =
        Fintype.card (Σ lam : PartitionShape n, SYT lam.val) := by
      rw [Fintype.card_sigma]
      exact Finset.sum_congr rfl fun lam _ => (Fintype.card_coe _).symm
    rw [hbij, ← Finset.card_univ]
    refine Finset.card_bij
      (fun x _ => (rskPermEquiv n).symm ⟨x.fst, (x.snd, x.snd)⟩)
      (fun x _ => by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hp := rskPermEquiv_eq_foldl_and_inv ((rskPermEquiv n).symm ⟨x.fst, (x.snd, x.snd)⟩)
        rw [(rskPermEquiv n).apply_symm_apply] at hp
        exact hp.right.right.right.mpr rfl)
      (fun ⟨l₁, t₁⟩ _ ⟨l₂, t₂⟩ _ h => by
        have h1 := congrArg (rskPermEquiv n) h
        rw [(rskPermEquiv n).apply_symm_apply, (rskPermEquiv n).apply_symm_apply] at h1
        have hf : l₁ = l₂ := congrArg Sigma.fst h1
        subst hf
        exact Sigma.ext rfl
          (heq_of_eq (Prod.ext_iff.mp (eq_of_heq (Sigma.ext_iff.mp h1).right)).left))
      (fun σ hσ => by
        have heq := (rskPermEquiv_eq_foldl_and_inv σ).right.right.right.mp
          (Finset.mem_filter.mp hσ).right
        refine ⟨⟨(rskPermEquiv n σ).fst, (rskPermEquiv n σ).snd.fst⟩, Finset.mem_univ _, ?_⟩
        apply (rskPermEquiv n).injective
        rw [(rskPermEquiv n).apply_symm_apply]
        exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl heq)))

/-- Combinatorial Schur polynomial `s_λ(X_0, …, X_{n-1})` over an arbitrary commutative ring `R`. -/
@[expose] noncomputable def rskSchurPoly (R : Type u) [CommRing R] (n : ℕ) (lam : List ℕ) :
    MvPolynomial (Fin n) R :=
  ∑ T ∈ rskSsytFinset lam n,
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (ssytCountWeight T)) 1

private theorem monomial_equivFunOnFinite_eq_prod {R : Type u} [CommRing R] {ι : Type*}
    [Fintype ι] (w : ι → ℕ) :
    (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm w) (1 : R)) =
      ∏ i : ι, (MvPolynomial.X i : MvPolynomial ι R) ^ w i := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _)]
  · refine Finset.prod_congr rfl fun i _ => rfl
  · intro i _; simp

private theorem rename_schurPoly_mul {R : Type u} [CommRing R] (m n : ℕ) (lam₁ lam₂ : List ℕ) :
    MvPolynomial.rename Sum.inl (rskSchurPoly R n lam₁) *
      MvPolynomial.rename Sum.inr (rskSchurPoly R m lam₂) =
    ∑ p : SSYT lam₁ n × SSYT lam₂ m,
      (∏ j : Fin n, (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin m) R) ^
          ssytCountWeight p.fst.val j) *
        ∏ i : Fin m, (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin m) R) ^
          ssytCountWeight p.snd.val i := by
  unfold rskSchurPoly
  rw [map_sum, map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
  have hterm : ∀ (T₁ : ShapeCell lam₁ → Fin n) (T₂ : ShapeCell lam₂ → Fin m),
      (MvPolynomial.rename Sum.inl
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (ssytCountWeight T₁)) (1 : R))) *
        (MvPolynomial.rename Sum.inr
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (ssytCountWeight T₂)) (1 : R))) =
      (∏ j : Fin n, (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin m) R) ^
          ssytCountWeight T₁ j) *
        ∏ i : Fin m, (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin m) R) ^
          ssytCountWeight T₂ i := by
    intro T₁ T₂
    rw [monomial_equivFunOnFinite_eq_prod, monomial_equivFunOnFinite_eq_prod,
      map_prod, map_prod]
    congr 1 <;> refine Finset.prod_congr rfl fun _ _ => by rw [map_pow, MvPolynomial.rename_X]
  rw [Finset.sum_congr rfl fun x _ => hterm x.fst x.snd]
  refine Finset.sum_bij (fun x hx => (⟨x.fst, (Finset.mem_product.mp hx).left⟩,
      ⟨x.snd, (Finset.mem_product.mp hx).right⟩))
    (fun _ _ => Finset.mem_univ _)
    (fun x₁ _ x₂ _ h => Prod.ext (congrArg Subtype.val (Prod.ext_iff.mp h).left)
      (congrArg Subtype.val (Prod.ext_iff.mp h).right))
    (fun p _ => ⟨(p.fst.val, p.snd.val), Finset.mem_product.mpr ⟨p.fst.property, p.snd.property⟩,
      rfl⟩)
    (fun _ _ => rfl)

private theorem sum_schur_eq_sum_equiv {R : Type u} [CommRing R] {α : Type*} [Fintype α]
    (m n d : ℕ) (fShape : List ℕ → List ℕ)
    (e : α ≃ Σ lam : PartitionShape d, SSYT (fShape lam.val) n × SSYT lam.val m)
    (wCol : α → Fin n → ℕ) (wRow : α → Fin m → ℕ)
    (hwt : ∀ a : α,
      (∀ j : Fin n, ssytCountWeight (e a).snd.fst.val j = wCol a j) ∧
      (∀ i : Fin m, ssytCountWeight (e a).snd.snd.val i = wRow a i)) :
    ∑ lam : PartitionShape d,
        MvPolynomial.rename Sum.inl (rskSchurPoly R n (fShape lam.val)) *
          MvPolynomial.rename Sum.inr (rskSchurPoly R m lam.val) =
      ∑ a : α,
        ((∏ j : Fin n,
            (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin m) R) ^ wCol a j) *
          ∏ i : Fin m,
            (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin m) R) ^ wRow a i) := by
  have h1 : (∑ lam : PartitionShape d,
        MvPolynomial.rename Sum.inl (rskSchurPoly R n (fShape lam.val)) *
          MvPolynomial.rename Sum.inr (rskSchurPoly R m lam.val)) =
      ∑ x : Σ lam : PartitionShape d, SSYT (fShape lam.val) n × SSYT lam.val m,
        (∏ j : Fin n, (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin m) R) ^
            ssytCountWeight x.snd.fst.val j) *
          ∏ i : Fin m, (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin m) R) ^
            ssytCountWeight x.snd.snd.val i := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun lam _ => rename_schurPoly_mul m n (fShape lam.val) lam.val
  rw [h1]
  refine (Fintype.sum_equiv e _ _ fun a => ?_).symm
  obtain ⟨hwc, hwr⟩ := hwt a
  congr 1
  · refine Finset.prod_congr rfl fun j _ => by rw [hwc j]
  · refine Finset.prod_congr rfl fun i _ => by rw [hwr i]

/-- **Cauchy Schur identity** in degree `N` over every commutative ring `R`. -/
theorem cauchy_schur_identity (R : Type u) [CommRing R] (m n N : ℕ) :
    ∑ lam : PartitionShape N,
        MvPolynomial.rename Sum.inl (rskSchurPoly R n lam.val) *
          MvPolynomial.rename Sum.inr (rskSchurPoly R m lam.val) =
      ∑ A : { A : Matrix (Fin m) (Fin n) ℕ // ∑ i : Fin m, ∑ j : Fin n, A i j = N },
        ((∏ j : Fin n,
            (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin m) R) ^
              (∑ i : Fin m, A.val i j)) *
          ∏ i : Fin m,
            (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin m) R) ^
              (∑ j : Fin n, A.val i j)) :=
  sum_schur_eq_sum_equiv m n N id (rskMatrixEquiv m n N)
    (fun A j => ∑ i : Fin m, A.val i j) (fun A i => ∑ j : Fin n, A.val i j)
    fun A => by
      have hw := rskMatrixEquiv_weights A
      rcases hres : rskMatrixEquiv m n N A with ⟨lam, P, Q⟩
      rw [hres] at hw
      exact hw

private theorem prod_bool_matrix_fiber {M : Type*} [CommMonoid M] {ι κ σ : Type*}
    [Fintype ι] [Fintype κ] [Fintype σ]
    (e : ι × κ ≃ σ) (P : σ → Prop) [DecidablePred P] (v : ι → M) :
    ∏ i : ι, v i ^ (Finset.univ.filter fun k : κ => P (e (i, k))).card =
      ∏ p ∈ Finset.univ.filter (fun s : σ => P s), v (e.symm p).fst := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ.filter fun s : σ => P s)
    (t := Finset.univ) (g := fun s => (e.symm s).fst) (f := fun s => v (e.symm s).fst)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_congr rfl fun s hs => congrArg v (Finset.mem_filter.mp hs).right,
    Finset.prod_const]
  congr 1
  refine Finset.card_bij (fun k _ => e (i, k))
    (fun k hk => Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).right⟩, by simp⟩)
    (fun _ _ _ _ h => (Prod.ext_iff.mp (e.injective h)).right)
    (fun s hs => by
      obtain ⟨h1, hi⟩ := Finset.mem_filter.mp hs
      have heq : e (i, (e.symm s).snd) = s := by
        rw [← hi, Prod.mk.eta, e.apply_symm_apply]
      exact ⟨(e.symm s).snd, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        heq.symm ▸ (Finset.mem_filter.mp h1).right⟩, heq⟩)

/-- **Dual Cauchy Schur identity** (both degree-`N` and full product `∏ (1 + X_j Y_i)`) over every
commutative ring `R`. -/
theorem dual_cauchy_schur_identity (R : Type u) [CommRing R] (m n N : ℕ) :
    (∑ lam : PartitionShape N,
        MvPolynomial.rename Sum.inl (rskSchurPoly R n (conjShape lam.val)) *
          MvPolynomial.rename Sum.inr (rskSchurPoly R m lam.val) =
      ∑ B : { B : Matrix (Fin m) (Fin n) Bool //
          (Finset.univ.filter fun p : Fin m × Fin n => B p.fst p.snd = true).card = N },
        ((∏ j : Fin n,
            (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin m) R) ^
              (Finset.univ.filter fun i : Fin m => B.val i j = true).card) *
          ∏ i : Fin m,
            (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin m) R) ^
              (Finset.univ.filter fun j : Fin n => B.val i j = true).card)) ∧
    (∑ d ∈ Finset.range (m * n + 1), ∑ lam : PartitionShape d,
        MvPolynomial.rename Sum.inl (rskSchurPoly R n (conjShape lam.val)) *
          MvPolynomial.rename Sum.inr (rskSchurPoly R m lam.val) =
      ∏ i : Fin m, ∏ j : Fin n,
        (1 + (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin m) R) *
          MvPolynomial.X (Sum.inr i))) := by
  have hdeg : ∀ d : ℕ,
      (∑ lam : PartitionShape d,
          MvPolynomial.rename Sum.inl (rskSchurPoly R n (conjShape lam.val)) *
            MvPolynomial.rename Sum.inr (rskSchurPoly R m lam.val)) =
      ∑ B : { B : Matrix (Fin m) (Fin n) Bool //
          (Finset.univ.filter fun p : Fin m × Fin n => B p.fst p.snd = true).card = d },
        ((∏ j : Fin n,
            (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin m) R) ^
              (Finset.univ.filter fun i : Fin m => B.val i j = true).card) *
          ∏ i : Fin m,
            (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin m) R) ^
              (Finset.univ.filter fun j : Fin n => B.val i j = true).card) := fun d =>
    sum_schur_eq_sum_equiv m n d conjShape (dualRskMatrixEquiv m n d)
      (fun B j => (Finset.univ.filter fun i : Fin m => B.val i j = true).card)
      (fun B i => (Finset.univ.filter fun j : Fin n => B.val i j = true).card)
      fun B => by
        have hw := dualRskMatrixEquiv_weights B
        rcases hres : dualRskMatrixEquiv m n d B with ⟨lam, P, Q⟩
        rw [hres] at hw
        exact hw
  refine ⟨hdeg N, ?_⟩
  rw [Finset.sum_congr rfl fun d _ => hdeg d]
  let wt : Matrix (Fin m) (Fin n) Bool → ℕ :=
    fun B => (Finset.univ.filter fun p : Fin m × Fin n => B p.fst p.snd = true).card
  let term : Matrix (Fin m) (Fin n) Bool → MvPolynomial (Fin n ⊕ Fin m) R := fun B =>
    (∏ j : Fin n, (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin m) R) ^
        (Finset.univ.filter fun i : Fin m => B i j = true).card) *
      ∏ i : Fin m, (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin m) R) ^
        (Finset.univ.filter fun j : Fin n => B i j = true).card
  have hsum_all :
      (∑ d ∈ Finset.range (m * n + 1),
        ∑ B : { B : Matrix (Fin m) (Fin n) Bool // wt B = d }, term B.val) =
      ∑ B : Matrix (Fin m) (Fin n) Bool, term B := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := wt) (t := Finset.range (m * n + 1)) fun B _ => by
      have hle : wt B ≤ Fintype.card (Fin m × Fin n) := Finset.card_le_univ _
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hle
      exact Finset.mem_range.mpr (by omega)]
    exact Finset.sum_congr rfl fun d _ =>
      Finset.sum_bij (fun B _ => B.val)
        (fun B _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.property⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun B hB => ⟨⟨B, (Finset.mem_filter.mp hB).right⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
  change (∑ d ∈ Finset.range (m * n + 1),
      ∑ B : { B : Matrix (Fin m) (Fin n) Bool // wt B = d }, term B.val) = _
  rw [hsum_all]
  have hrhs : (∏ i : Fin m, ∏ j : Fin n,
        (1 + (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin m) R) *
          MvPolynomial.X (Sum.inr i))) =
      ∑ S : Finset (Fin m × Fin n),
        ∏ p ∈ S, ((MvPolynomial.X (Sum.inl p.snd) : MvPolynomial (Fin n ⊕ Fin m) R) *
          MvPolynomial.X (Sum.inr p.fst)) := by
    rw [← Fintype.prod_prod_type', Finset.prod_congr rfl fun _ _ => add_comm _ _, Finset.prod_add]
    have hpow : (Finset.univ : Finset (Fin m × Fin n)).powerset = Finset.univ := by
      ext S
      simp
    rw [hpow]
    exact Finset.sum_congr rfl fun S _ => by simp
  rw [hrhs]
  refine Finset.sum_bij
    (fun B _ => Finset.univ.filter fun p : Fin m × Fin n => B p.fst p.snd = true)
    (fun _ _ => Finset.mem_univ _)
    (fun B₁ _ B₂ _ h => by
      ext i j
      have hm := Finset.ext_iff.mp h (i, j)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact Bool.eq_iff_iff.mpr hm)
    (fun S _ => ⟨fun i j => decide ((i, j) ∈ S), Finset.mem_univ _, by
      ext ⟨i, j⟩
      simp⟩)
    (fun B _ => ?_)
  dsimp only [term]
  rw [Finset.prod_mul_distrib]
  congr 1
  · exact prod_bool_matrix_fiber (Equiv.prodComm (Fin n) (Fin m))
      (fun p : Fin m × Fin n => B p.fst p.snd = true)
      (fun j => (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin m) R))
  · exact prod_bool_matrix_fiber (Equiv.refl (Fin m × Fin n))
      (fun p : Fin m × Fin n => B p.fst p.snd = true)
      (fun i => (MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin m) R))


end Cslib.Combinatorics.RSK
