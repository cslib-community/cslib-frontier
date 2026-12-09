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
   Explicit computable `bumpRow`, `unbumpRow`, `rskInsertStep`, `rskMatrixEquiv` (with cell-for-cell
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
      constructor
      · rintro rfl; simp
      · rintro ⟨_, hpos, hsum⟩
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
        have hlt : k - d < k + 1 := by omega
        obtain ⟨hpw, hbd, hsum⟩ := (ih (k - d) hlt (d + 1) rest).mp hrest
        refine ⟨List.pairwise_cons.mpr ⟨fun x hx => (hbd x hx).right, hpw⟩, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · have := hbd x hx'; omega
        · simp only [List.sum_cons, hsum]; omega
      · rintro ⟨hpw, hbd, hsum⟩
        cases lam with
        | nil => simp at hsum
        | cons a rest =>
          rw [List.pairwise_cons] at hpw
          have ha := hbd a List.mem_cons_self
          simp only [List.sum_cons] at hsum
          refine ⟨a - 1, by omega, rest, ?_, by congr 1; omega⟩
          have hlt : k - (a - 1) < k + 1 := by omega
          refine (ih (k - (a - 1)) hlt (a - 1 + 1) rest).mpr ⟨hpw.right, ?_, by omega⟩
          intro x hx
          have hxa := hpw.left x hx
          have hx1 := (hbd x (List.mem_cons_of_mem a hx)).left
          omega

/-- Characterization of `partitionShapes N`. -/
theorem mem_partitionShapes_iff {N : ℕ} {lam : List ℕ} :
    lam ∈ partitionShapes N ↔
      lam.Pairwise (fun a b => b ≤ a) ∧ (∀ x ∈ lam, 1 ≤ x) ∧ lam.sum = N := by
  rw [partitionShapes, List.mem_toFinset, mem_partitionShapesAux_iff]
  constructor
  · rintro ⟨hpw, hbd, hsum⟩
    exact ⟨hpw, fun x hx => (hbd x hx).left, hsum⟩
  · rintro ⟨hpw, hpos, hsum⟩
    refine ⟨hpw, fun x hx => ⟨hpos x hx, ?_⟩, hsum⟩
    rw [← hsum]
    exact List.le_sum_of_mem hx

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

private theorem list_countP_eq_card_fin {α : Type*} (l : List α) (p : α → Bool) :
    l.countP p = (Finset.univ.filter fun i : Fin l.length => p (l.get i) = true).card := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.countP_cons, ih]
    let f : Fin rest.length ↪ Fin (a :: rest).length :=
      ⟨Fin.succ, Fin.succ_injective _⟩
    have hsplit : (Finset.univ.filter fun i : Fin (a :: rest).length =>
          p ((a :: rest).get i) = true) =
        (if p a = true then {(0 : Fin (a :: rest).length)} else ∅) ∪
        (Finset.univ.filter fun i : Fin rest.length => p (rest.get i) = true).map f := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · split_ifs with h <;> simp [f, h]
      · split_ifs with h <;> simp [f]
    have hdisj : Disjoint (if p a = true then ({(0 : Fin (a :: rest).length)} : Finset _) else ∅)
        ((Finset.univ.filter fun i : Fin rest.length => p (rest.get i) = true).map f) := by
      split_ifs
      · rw [Finset.disjoint_singleton_left, Finset.mem_map]
        rintro ⟨j, _, hj⟩; exact Fin.succ_ne_zero j hj
      · simp
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map]
    split_ifs with h <;> simp [Nat.add_comm]

private theorem card_fin_filter_lt {m b : ℕ} (hb : b ≤ m) :
    (Finset.univ.filter fun k : Fin m => k.val < b).card = b := by
  have hbij : (Finset.univ.filter fun k : Fin m => k.val < b).card = (Finset.range b).card :=
    Finset.card_bij (fun k _ => k.val)
      (fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).right)
      (fun _ _ _ _ h => Fin.ext h)
      (fun t ht => ⟨⟨t, lt_of_lt_of_le (Finset.mem_range.mp ht) hb⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩, rfl⟩)
  rw [hbij, Finset.card_range]

theorem lt_conjShape_getD_iff {lam : List ℕ} (hpw : lam.Pairwise (fun a b => b ≤ a))
    {i j : ℕ} :
    i < (conjShape lam).getD j 0 ↔ ∃ hi : i < lam.length, j < lam[i] := by
  have hhead : ∀ k (hk : k < lam.length), lam[k] ≤ lam.headD 0 := by
    intro k hk
    cases lam with
    | nil => simp at hk
    | cons a rest =>
      simpa using list_getElem_antitone_of_pairwise hpw (Nat.zero_le k) hk
  by_cases hj : j < lam.headD 0
  · have hget : (conjShape lam).getD j 0 = lam.countP (fun r => decide (j < r)) := by
      have hj' : j < (conjShape lam).length := by
        simp only [conjShape, List.length_map, List.length_range]
        exact hj
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
      simp [conjShape]
    rw [hget, list_countP_eq_card_fin]
    have hset : (Finset.univ.filter fun k : Fin lam.length => decide (j < lam.get k) = true) =
        Finset.univ.filter fun k : Fin lam.length => j < lam[k.val] := by
      ext k; simp
    rw [hset]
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
        rw [Finset.mem_filter] at hk ⊢
        refine ⟨Finset.mem_univ k, ?_⟩
        by_contra hge
        have hle_k := list_getElem_antitone_of_pairwise hpw (not_lt.mp hge) k.isLt
        omega
      have hcard_lt : (Finset.univ.filter fun k : Fin lam.length => k.val < i).card = i :=
        card_fin_filter_lt (le_of_lt (by
          have h := Finset.card_le_univ
            (Finset.univ.filter fun k : Fin lam.length => j < lam[k.val])
          rw [Fintype.card_fin] at h; omega))
      have := Finset.card_le_card hsub
      omega
    · rintro ⟨hi, hji⟩
      have hsub : (Finset.univ.filter fun k : Fin lam.length => k.val < i + 1) ⊆
          Finset.univ.filter fun k : Fin lam.length => j < lam[k.val] := by
        intro k hk
        rw [Finset.mem_filter] at hk ⊢
        refine ⟨Finset.mem_univ k, ?_⟩
        have hle := list_getElem_antitone_of_pairwise hpw (Nat.lt_succ_iff.mp hk.right) hi
        omega
      have hcard_le : (Finset.univ.filter fun k : Fin lam.length => k.val < i + 1).card = i + 1 :=
        card_fin_filter_lt hi
      have := Finset.card_le_card hsub
      omega
  · have hlen : (conjShape lam).length = lam.headD 0 := by simp [conjShape]
    have hget : (conjShape lam).getD j 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hlen]; omega)]; rfl
    rw [hget]
    constructor
    · intro h; omega
    · rintro ⟨hi, hji⟩
      have := hhead i hi
      omega

theorem conjShape_length (lam : List ℕ) : (conjShape lam).length = lam.headD 0 := by
  simp [conjShape]

private theorem conjShape_getElem {lam : List ℕ} {j : ℕ} (hj : j < (conjShape lam).length) :
    (conjShape lam)[j] = lam.countP (fun r => decide (j < r)) := by
  simp [conjShape]

theorem list_sum_eq_sum_fin (l : List ℕ) :
    l.sum = ∑ i : Fin l.length, l[i.val] := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.sum_cons, ih]
    change a + ∑ i : Fin rest.length, rest[i.val] = ∑ i : Fin (rest.length + 1), (a :: rest)[i.val]
    rw [Fin.sum_univ_succ]
    rfl

theorem list_getElem_le_headD {lam : List ℕ}
    (hpw : lam.Pairwise (fun a b => b ≤ a)) {i : ℕ} (hi : i < lam.length) :
    lam[i] ≤ lam.headD 0 := by
  cases lam with
  | nil => simp at hi
  | cons a rest =>
    simpa using list_getElem_antitone_of_pairwise hpw (Nat.zero_le i) hi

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
    · -- Double counting cells `(i, j)` with `j < lam[i]`.
      have h1 : (conjShape lam.val).sum =
          ∑ j : Fin (lam.val.headD 0), lam.val.countP (fun r => decide (j.val < r)) :=
        list_sum_map_range (lam.val.headD 0) (fun j => lam.val.countP (fun r => decide (j < r)))
      have h2 : ∀ j : Fin (lam.val.headD 0),
          lam.val.countP (fun r => decide (j.val < r)) =
            (Finset.univ.filter fun i : Fin lam.val.length => j.val < lam.val[i.val]).card := by
        intro j
        rw [list_countP_eq_card_fin]
        exact congrArg Finset.card (Finset.ext fun i => by simp)
      have h3 : ∑ j : Fin (lam.val.headD 0),
            (Finset.univ.filter fun i : Fin lam.val.length => j.val < lam.val[i.val]).card =
          ∑ i : Fin lam.val.length,
            (Finset.univ.filter fun j : Fin (lam.val.headD 0) => j.val < lam.val[i.val]).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      have h4 : ∀ i : Fin lam.val.length,
          (Finset.univ.filter fun j : Fin (lam.val.headD 0) => j.val < lam.val[i.val]).card =
            lam.val[i.val] :=
        fun i => card_fin_filter_lt (list_getElem_le_headD hpw i.isLt)
      have h5 : ∑ i : Fin lam.val.length, lam.val[i.val] = lam.val.sum :=
        (list_sum_eq_sum_fin lam.val).symm
      rw [h1, Finset.sum_congr rfl fun j _ => h2 j, h3,
        Finset.sum_congr rfl fun i _ => h4 i, h5, hsum]
  refine ⟨hmem, ?_⟩
  have hhead_conj : (conjShape lam.val).headD 0 = lam.val.length := by
    cases hlam : lam.val with
    | nil => simp [conjShape]
    | cons a rest =>
      have ha : 1 ≤ a := hpos a (by simp [hlam])
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      simp only [conjShape, List.headD_cons, List.range_succ_eq_map, List.map_cons,
        List.headD_cons]
      have hall : ∀ r ∈ (a' + 1) :: rest, decide (0 < r) = true := fun r hr => by
        have := hpos r (by simpa [hlam] using hr)
        simp; omega
      exact List.countP_eq_length.mpr hall
  refine List.ext_getElem (by rw [conjShape_length, hhead_conj]) fun i hi1 hi2 => ?_
  rw [conjShape_getElem hi1, list_countP_eq_card_fin]
  have hbij : (Finset.univ.filter fun j : Fin (conjShape lam.val).length =>
        decide (i < (conjShape lam.val).get j) = true).card =
      (Finset.range lam.val[i]).card := by
    have hle : lam.val[i] ≤ (conjShape lam.val).length := by
      rw [conjShape_length]
      exact list_getElem_le_headD hpw hi2
    refine Finset.card_bij (fun j _ => j.val)
      (fun j hj => by
        rw [Finset.mem_filter] at hj
        have hlt : i < (conjShape lam.val).getD j.val 0 := by
          have hj' := decide_eq_true_eq.mp hj.right
          simpa [List.getD_eq_getElem?_getD, j.isLt] using hj'
        obtain ⟨_, hji⟩ := (lt_conjShape_getD_iff hpw).mp hlt
        exact Finset.mem_range.mpr hji)
      (fun j₁ _ j₂ _ h => Fin.ext h)
      (fun t ht => by
        have ht_lt : t < lam.val[i] := Finset.mem_range.mp ht
        refine ⟨⟨t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        have hlt : i < (conjShape lam.val).getD t 0 :=
          (lt_conjShape_getD_iff hpw).mpr ⟨hi2, ht_lt⟩
        have ht_len : t < (conjShape lam.val).length := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_len,
          Option.getD_some] at hlt
        simpa [decide_eq_true_eq] using hlt)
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
    refine ⟨by simp [bumpRow], fun a => by by_cases h : x = a <;> simp [bumpRow, h], ?_⟩
    simp [bumpRow, bumpIdx]
  | cons y ys ih =>
    rw [List.pairwise_cons] at hrow
    obtain ⟨ih_pw, ih_cnt, ih_match⟩ := ih hrow.right
    simp only [bumpRow, decide_colRel_eq, bumpIdx]
    by_cases hxy : colRel strict x y
    · simp only [hxy, decide_true, ↓reduceIte]
      refine ⟨List.pairwise_cons.mpr ⟨fun z hz => by
          have hyz := hrow.left z hz
          cases strict <;> simp only [rowRel, colRel, Bool.false_eq_true, ↓reduceIte] at hxy hyz ⊢
          · exact lt_of_le_of_lt hxy hyz
          · exact le_of_lt (lt_of_lt_of_le hxy hyz), hrow.right⟩,
        fun a => by simp [List.count_cons, beq_iff_eq]; omega,
        ⟨[], ys, rfl, rfl, rfl, trivial, fun _ h => by simp at h, hrow.left⟩⟩
    · simp only [hxy, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hyx : rowRel strict y x := (not_colRel_iff strict x y).mp hxy
      cases hrec : bumpRow strict x ys with
      | mk row' out =>
        rw [hrec] at ih_pw ih_cnt ih_match
        cases out with
        | none =>
          obtain ⟨rfl, hidx, hall⟩ := ih_match
          refine ⟨List.pairwise_cons.mpr ⟨fun z hz => by
              rcases List.mem_append.mp hz with hz1 | hz2
              · exact hrow.left z hz1
              · rw [List.mem_singleton] at hz2; subst hz2; exact hyx, ih_pw⟩,
            fun a => by
              have hc := ih_cnt a
              simp only [List.count_cons] at hc ⊢; omega,
            ⟨rfl, by simp [List.length_cons, hidx, Nat.add_comm], fun z hz => by
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact hyx
              · exact hall z hz'⟩⟩
        | some b =>
          obtain ⟨pre, suf, hys_eq, hrow'_eq, hpre_len, hxb, hpre_rel, hsuf_rel⟩ := ih_match
          refine ⟨List.pairwise_cons.mpr ⟨fun z hz => by
              rw [hrow'_eq] at hz
              rcases List.mem_append.mp hz with hz1 | hz2
              · exact hrow.left z (by rw [hys_eq]; exact List.mem_append_left _ hz1)
              · rcases List.mem_cons.mp hz2 with rfl | hz3
                · exact hyx
                · exact hrow.left z (by
                    rw [hys_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem b hz3)),
              ih_pw⟩,
            fun a => by
              have hc := ih_cnt a
              simp only [List.count_cons] at hc ⊢; omega,
            ⟨y :: pre, suf, by simp [hys_eq], by rw [hrow'_eq]; rfl, by simp [hpre_len]; omega, hxb,
              fun z hz => by
                rcases List.mem_cons.mp hz with rfl | hz'
                · exact hyx
                · exact hpre_rel z hz',
              hsuf_rel⟩⟩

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
  | nil => rcases hex with ⟨_, h, _⟩; simp at h
  | cons z zs ih =>
    rw [List.pairwise_cons] at hrow'
    by_cases hzs : ∃ w ∈ zs, colRel strict w y
    · obtain ⟨pre, suf, x, hzs_eq, hunb, hxy, hpre, hsuf, hpw_new, hbm⟩ := ih hrow'.right hzs
      refine ⟨z :: pre, suf, x, by simp [hzs_eq], ?_, hxy, ?_, hsuf, ?_, ?_⟩
      · unfold unbumpRow; rw [hunb]; rfl
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact hrow'.left x (by rw [hzs_eq]; exact List.mem_append_right _ List.mem_cons_self)
        · exact hpre a ha'
      · refine List.pairwise_cons.mpr ⟨fun a ha => ?_, hpw_new⟩
        rcases List.mem_append.mp ha with ha1 | ha2
        · exact hrow'.left a (by rw [hzs_eq]; exact List.mem_append_left _ ha1)
        · rcases List.mem_cons.mp ha2 with rfl | ha3
          · have hzx : rowRel strict z x :=
              hrow'.left x (by rw [hzs_eq]; exact List.mem_append_right _ List.mem_cons_self)
            cases strict <;> simp only [rowRel, colRel, Bool.false_eq_true, ↓reduceIte] at hzx hxy ⊢
            · exact lt_of_lt_of_le hzx hxy
            · exact le_of_lt (lt_of_le_of_lt hzx hxy)
          · exact hrow'.left a (by
              rw [hzs_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem x ha3))
      · have hzx : rowRel strict z x :=
          hrow'.left x (by rw [hzs_eq]; exact List.mem_append_right _ List.mem_cons_self)
        have hnot : ¬ colRel strict x z := (not_colRel_iff strict x z).mpr hzx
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
        List.pairwise_cons.mpr ⟨hsuf_rel, hrow'.right⟩, ?_⟩
      · unfold unbumpRow
        rw [unbumpRow_eq_none_of_forall strict y zs hsuf_not, decide_colRel_eq]
        simp [hz_col]
      · simp only [List.nil_append, bumpRow, decide_colRel_eq, hz_col, decide_true, ↓reduceIte]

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
      exact hrow.left y₂ (by rw [hys_eq]; exact List.mem_append_right _ List.mem_cons_self)
    · have hyx1 : rowRel strict y x₁ := (not_colRel_iff strict x₁ y).mp hx1y
      have hyx2 : rowRel strict y x₂ := rowRel_trans hyx1 h12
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
  have hex2 : ∃ z ∈ row', colRel strict z y₂ := by
    by_contra hnot; push Not at hnot
    rw [unbumpRow_eq_none_of_forall strict y₂ row' hnot] at hu2; cases hu2
  obtain ⟨pre2, suf2, x2', hrow'_eq, hu2', hxy2, hpre2, hsuf2, hpw1, _⟩ :=
    unbumpRow_spec strict y₂ row' hrow' hex2
  rw [hu2'] at hu2; cases hu2
  have hex1 : ∃ z ∈ pre2 ++ y₂ :: suf2, colRel strict z y₁ := by
    by_contra hnot; push Not at hnot
    rw [unbumpRow_eq_none_of_forall strict y₁ (pre2 ++ y₂ :: suf2) hnot] at hu1; cases hu1
  obtain ⟨pre1, suf1, x1', hrow1_eq, hu1', hxy1, _, hsuf1, _, _⟩ :=
    unbumpRow_spec strict y₁ (pre2 ++ y₂ :: suf2) hpw1 hex1
  rw [hu1'] at hu1; cases hu1
  have hlen_lt : pre1.length < pre2.length := by
    by_contra hge
    have hidx : pre2.length ≤ pre1.length := not_lt.mp hge
    have hlt_len : pre1.length < (pre2 ++ y₂ :: suf2).length := by rw [hrow1_eq]; simp
    have hx1_in : x₁ ∈ y₂ :: suf2 := by
      have h1 : (pre1 ++ x₁ :: suf1)[pre1.length]'(by simp) = x₁ := by simp
      have h2 : (pre2 ++ y₂ :: suf2)[pre1.length]'hlt_len = x₁ := by
        simp [hrow1_eq]
      rw [List.getElem_append_right hidx] at h2
      rw [← h2]; exact List.getElem_mem _
    rcases List.mem_cons.mp hx1_in with h_eq | hx1_suf
    · exact (not_colRel_iff strict y₂ y₁).mpr h12 (h_eq ▸ hxy1)
    · exact (not_colRel_iff strict x₁ y₁).mpr (rowRel_trans h12 (hsuf2 x₁ hx1_suf)) hxy1
  have hlt_len : pre1.length < (pre2 ++ y₂ :: suf2).length := by rw [hrow1_eq]; simp
  have hx1_pre2 : x₁ ∈ pre2 := by
    have h1 : (pre1 ++ x₁ :: suf1)[pre1.length]'(by simp) = x₁ := by simp
    have h2 : (pre2 ++ y₂ :: suf2)[pre1.length]'hlt_len = x₁ := by
      simp [hrow1_eq]
    rw [List.getElem_append_left hlen_lt] at h2
    rw [← h2]; exact List.getElem_mem _
  exact hpre2 x₁ hx1_pre2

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

private theorem validTab_tail {α : Type*} [LinearOrder α] {strict : Bool} {rP : List α}
    {restP : List (List α)} (h : ValidTab strict (rP :: restP)) : ValidTab strict restP := by
  obtain ⟨⟨hpw, hpos⟩, hrows, hcols⟩ := h
  refine ⟨⟨(List.pairwise_cons.mp hpw).right, fun x hx => hpos x (List.mem_cons_of_mem _ hx)⟩,
    fun r hr => hrows r (List.mem_cons_of_mem _ hr), fun i hi1 hi2 c hc1 hc2 => ?_⟩
  exact hcols (i + 1) (Nat.succ_lt_succ hi1) (Nat.succ_lt_succ hi2) c hc1 hc2

private theorem validTab_row_len_ge {α : Type*} [LinearOrder α] {strict : Bool}
    {P : List (List α)} (h : ValidTab strict P) {i j : ℕ} (hij : i ≤ j) (hj : j < P.length) :
    P[j].length ≤ P[i].length := by
  have := list_getElem_antitone_of_pairwise h.left.left hij (by simp [hj])
  simpa using this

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
  subst h hcp; simp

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
        refine ⟨by omega, rfl, ?_, ?_, ?_, by simp, ?_⟩
        · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
          · rw [List.map_cons, List.pairwise_cons]
            refine ⟨fun l hl => ?_, hrestP.left.left⟩
            have hle := (List.pairwise_cons.mp hP.left.left).left l hl
            rw [hrP'_eq, List.length_append, List.length_singleton]; omega
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · rw [hrP'_eq, List.length_append, List.length_singleton]; omega
            · exact hP.left.right x (List.mem_cons_of_mem _ hx')
          · intro r hr
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact hb_pw
            · exact hrestP.right.left r hr'
          · intro i hi1 hi2 c hc1 hc2
            cases i with
            | zero =>
              have hlen_lt : c < rP.length := by
                have hle := validTab_row_len_ge hP (Nat.zero_le 1) hi2
                simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hle hc2
                omega
              have hget : (rP' :: restP)[0][c]'hc1 = rP[c]'hlen_lt := by
                simp only [List.getElem_cons_zero, hrP'_eq, List.getElem_append_left hlen_lt]
              have h01 := hP.right.right 0 (by simp) hi2 c hlen_lt hc2
              rw [hget]
              exact h01
            | succ i' =>
              exact hrestP.right.right i' (Nat.lt_of_succ_lt_succ hi1)
                (Nat.lt_of_succ_lt_succ hi2) c hc1 hc2
        · intro _; refine ⟨rfl, ?_⟩
          simp [hrP'_eq]
        · intro h; simp at h
        · intro a
          have hc := hb_cnt a
          simp only [List.map_cons, List.sum_cons] at hc ⊢
          omega
      | some p' =>
        obtain ⟨pre, suf, hrP_eq, hrP'_eq, hpre_len, hpp', hpre_rel, _⟩ := hb_match
        have hrP'_len : rP'.length = rP.length := by simp [hrP_eq, hrP'_eq]
        have hidx_lt : bumpIdx strict p rP < rP.length := by
          rw [← hpre_len, hrP_eq]; simp
        have hrP_at : rP[bumpIdx strict p rP]'hidx_lt = p' :=
          list_getElem_split_eq hrP_eq hidx_lt hpre_len.symm
        have hrP'_at : rP'[bumpIdx strict p rP]'(by omega) = p :=
          list_getElem_split_eq hrP'_eq (by omega) hpre_len.symm
        have hrP'_ne : ∀ c (hc : c < rP.length), c ≠ bumpIdx strict p rP →
            rP'[c]'(by omega) = rP[c] := fun c hc hne =>
          list_getElem_split_ne hrP_eq hrP'_eq hc (by omega) (by omega)
        simp only [insertP, insertPos, hbm]
        cases restP with
        | nil =>
          refine ⟨by simp [insertPos], rfl, ?_, ?_, ?_, by simp [insertPos], ?_⟩
          · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
            · simp only [insertP, List.map_cons, List.map_nil, List.pairwise_cons,
                List.mem_singleton, forall_eq, List.length_singleton]
              have hrP_pos : 1 ≤ rP.length := hP.left.right rP.length (by simp)
              exact ⟨by omega, by simp⟩
            · intro x hx
              simp only [insertP, List.map_cons, List.map_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · have := hP.left.right rP.length (by simp); omega
              · simp
            · intro r hr
              rcases List.mem_cons.mp hr with rfl | hr'
              · exact hb_pw
              · simp only [insertP, List.mem_singleton] at hr'; subst hr'; simp
            · intro i hi1 hi2 c hc1 hc2
              cases i with
              | zero =>
                have hc0 : c = 0 := by
                  simp only [insertP, List.getElem_cons_succ, List.getElem_cons_zero,
                    List.length_singleton] at hc2; omega
                subst hc0
                change colRel strict rP'[0] p'
                by_cases h0 : 0 = bumpIdx strict p rP
                · have : rP'[0]'(by omega) = p := by simpa [← h0] using hrP'_at
                  rw [this]; exact hpp'
                · have h0_lt : 0 < pre.length := by omega
                  have hr0 : rP'[0]'(by omega) = pre[0] := by
                    simp [hrP'_eq, List.getElem_append_left h0_lt]
                  rw [hr0]
                  exact colRel_of_rowRel_colRel (hpre_rel _ (List.getElem_mem _)) hpp'
              | succ i' => simp [insertP] at hi2
          · intro h; simp [insertPos] at h
          · intro _; simp [insertP, insertPos, hrP'_len]
          · intro a
            have hc := hb_cnt a
            have hsing : ([p'] : List α).count a = if p' = a then 1 else 0 := by
              by_cases h : p' = a <;> simp [h]
            simp only [insertP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              add_zero, hsing] at hc ⊢
            omega
        | cons r1 rest1 =>
          have hih := ih p' hrestP
          obtain ⟨hih_col, hih_head, hih_val, hih_lt, hih_eq, hih_le, hih_cnt⟩ := hih
          have hb1_le : bumpIdx strict p' r1 ≤ bumpIdx strict p rP := by
            by_cases hlen1 : bumpIdx strict p rP < r1.length
            · have hcol01 : colRel strict p' (r1[bumpIdx strict p rP]'hlen1) := by
                have := hP.right.right 0 (by simp) (by simp) (bumpIdx strict p rP) hidx_lt hlen1
                simpa [hrP_at] using this
              exact bumpIdx_le_of_colRel hlen1 hcol01
            · exact (bumpIdx_le_length strict p' r1).trans (not_lt.mp hlen1)
          have hcol_le : (insertPos strict (r1 :: rest1) p').snd ≤ bumpIdx strict p rP :=
            hih_col.trans hb1_le
          have hr1_pw : r1.Pairwise (rowRel strict) := hP.right.left r1 (by simp)
          obtain ⟨hb1_pw, _, hb1_match⟩ := bumpRow_spec strict p' r1 hr1_pw
          refine ⟨hcol_le, rfl, ?_, ?_, ?_, by simp only [List.length_cons] at hih_le ⊢; omega, ?_⟩
          · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
            · rw [List.map_cons, List.pairwise_cons]
              refine ⟨fun l hl => ?_, hih_val.left.left⟩
              have hlen_head : (insertP strict (r1 :: rest1) p').headD [] =
                  (bumpRow strict p' r1).fst := hih_head
              have hle_head : l ≤ ((insertP strict (r1 :: rest1) p').headD []).length := by
                cases hP1 : insertP strict (r1 :: rest1) p' with
                | nil => rw [hP1] at hl; simp at hl
                | cons a as =>
                  rw [hP1] at hl hih_val
                  simp only [List.headD_cons]
                  rcases List.mem_cons.mp hl with rfl | hl'
                  · exact le_rfl
                  · exact (List.pairwise_cons.mp hih_val.left.left).left l hl'
              have hhead_le_rP : (bumpRow strict p' r1).fst.length ≤ rP'.length := by
                rw [hrP'_len]
                cases hbm1 : bumpRow strict p' r1 with
                | mk r1' out1 =>
                  rw [hbm1] at hb1_match; dsimp only at hb1_match
                  cases out1 with
                  | none =>
                    obtain ⟨hr1'_eq, hidx1, _⟩ := hb1_match
                    rw [hr1'_eq, List.length_append, List.length_singleton]
                    omega
                  | some y1 =>
                    obtain ⟨pre1, suf1, hr1_eq, hr1'_eq, _, _, _, _⟩ := hb1_match
                    have hr1'_len : r1'.length = r1.length := by simp [hr1_eq, hr1'_eq]
                    have hle01 : r1.length ≤ rP.length :=
                      (List.pairwise_cons.mp hP.left.left).left r1.length (by simp)
                    dsimp only; omega
              rw [hlen_head] at hle_head
              exact hle_head.trans hhead_le_rP
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · have := hP.left.right rP.length (by simp); omega
              · exact hih_val.left.right x hx'
            · intro r hr
              rcases List.mem_cons.mp hr with rfl | hr'
              · exact hb_pw
              · exact hih_val.right.left r hr'
            · intro i hi1 hi2 c hc1 hc2
              cases i with
              | zero =>
                have hc1' : c < rP.length := by
                  simp only [List.getElem_cons_zero] at hc1; omega
                have hr1'_eq_get : (insertP strict (r1 :: rest1) p')[0]'(Nat.lt_of_succ_lt_succ
                  hi2) =
                    (bumpRow strict p' r1).fst := by
                  have h0_eq : ∀ (L : List (List α)) (h : 0 < L.length),
                      L[0]'h = L.headD [] :=
                    fun L h => by cases L with | nil => simp at h | cons _ _ => simp
                  rw [h0_eq _ (Nat.lt_of_succ_lt_succ hi2)]
                  exact hih_head
                have hgoal : ∀ (r1' : List α) (out1 : Option α)
                    (hbm1 : bumpRow strict p' r1 = (r1', out1)) (hc2' : c < r1'.length),
                    colRel strict (rP'[c]'hc1) (r1'[c]'hc2') := by
                  intro r1' out1 hbm1 hc2'
                  rw [hbm1] at hb1_match; dsimp only at hb1_match
                  have hcol_at_p' : ∀ (c' : ℕ) (hc1'' : c' < rP'.length),
                      c' ≤ bumpIdx strict p rP → colRel strict (rP'[c']'hc1'') p' := by
                    intro c' hc1'' hle_idx
                    rcases eq_or_lt_of_le hle_idx with h_eq | h_lt
                    · have hrP'_c : rP'[c']'hc1'' = p := by simpa [← h_eq] using hrP'_at
                      simpa [hrP'_c] using hpp'
                    · have hrP'_c : rP'[c']'hc1'' = pre[c']'(by omega) := by
                        simp [hrP'_eq, List.getElem_append_left (by omega : c' < pre.length)]
                      simpa [hrP'_c] using
                        colRel_of_rowRel_colRel (hpre_rel _ (List.getElem_mem _)) hpp'
                  have hcol_at_old : ∀ (hc_lt : c < r1.length),
                      r1'[c]'hc2' = r1[c] → colRel strict (rP'[c]'hc1) (r1'[c]'hc2') := by
                    intro hc_lt hr1'_c
                    have h01 : colRel strict (rP[c]'hc1') r1[c] :=
                      hP.right.right 0 (by simp) (by simp) c hc1' hc_lt
                    by_cases hceq : c = bumpIdx strict p rP
                    · have hrP'_c : rP'[c]'hc1 = p := by simpa [← hceq] using hrP'_at
                      have hrP_c : rP[c]'hc1' = p' := by simpa [← hceq] using hrP_at
                      rw [hrP_c] at h01
                      simpa [hr1'_c, hrP'_c] using colRel_trans hpp' h01
                    · have hrP'_c : rP'[c]'hc1 = rP[c]'hc1' := hrP'_ne c hc1' hceq
                      simpa [hr1'_c, hrP'_c] using h01
                  cases out1 with
                  | none =>
                    obtain ⟨hr1'_eq, hidx1, _⟩ := hb1_match
                    have hc_le : c ≤ r1.length := by
                      rw [hr1'_eq, List.length_append, List.length_singleton] at hc2'; omega
                    rcases eq_or_lt_of_le hc_le with rfl | hc_lt
                    · have hr1'_c : r1'[r1.length]'hc2' = p' := by simp [hr1'_eq]
                      simpa [hr1'_c] using hcol_at_p' r1.length hc1 (by omega)
                    · exact hcol_at_old hc_lt (by simp [hr1'_eq, List.getElem_append_left hc_lt])
                  | some y1 =>
                    obtain ⟨pre1, suf1, hr1_eq, hr1'_eq, hpre1_len, _, _, _⟩ := hb1_match
                    have hr1'_len : r1'.length = r1.length := by simp [hr1_eq, hr1'_eq]
                    have hc_lt : c < r1.length := by omega
                    by_cases hc1eq : c = bumpIdx strict p' r1
                    · have hr1'_c : r1'[c]'hc2' = p' := by
                        have hcp : c = pre1.length := by omega
                        subst hcp; simp [hr1'_eq]
                      simpa [hr1'_c] using hcol_at_p' c hc1 (by omega)
                    · exact hcol_at_old hc_lt
                        (list_getElem_split_ne hr1_eq hr1'_eq hc_lt hc2' (by omega))
                have hres := hgoal (bumpRow strict p' r1).fst (bumpRow strict p' r1).snd rfl
                  (by rw [← hr1'_eq_get]; exact hc2)
                simpa [hr1'_eq_get] using hres
              | succ i' =>
                exact hih_val.right.right i' (Nat.lt_of_succ_lt_succ hi1)
                  (Nat.lt_of_succ_lt_succ hi2) c hc1 hc2
          · intro hlt
            obtain ⟨h1, h2⟩ := hih_lt (Nat.lt_of_succ_lt_succ hlt)
            refine ⟨h1, ?_⟩
            simp only [List.map_cons, List.set_cons_succ, hrP'_len, h2]
          · intro heq
            obtain ⟨h1, h2⟩ := hih_eq (Nat.succ.inj heq)
            refine ⟨h1, ?_⟩
            simp only [List.map_cons, List.cons_append, hrP'_len, h2]
          · intro a
            have hc := hb_cnt a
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
    refine ⟨?_, by simp [insertPos], fun h => by simp [insertPos] at h,
      fun _ => by simp [insertP, insertPos],
      fun a => by by_cases ha : p = a <;> simp [insertP, ha]⟩
    refine ⟨⟨by simp [insertP], fun x hx => ?_⟩, fun r hr => ?_,
      fun i _ hi2 _ _ _ => by simp [insertP] at hi2⟩
    · simp only [insertP, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false, List.length_singleton] at hx
      omega
    · simp only [insertP, List.mem_singleton] at hr; subst hr; simp
  | cons rP restP =>
    obtain ⟨_, _, hval, hlt, heq, hle, hcnt⟩ := h
    exact ⟨hval, hle, hlt, heq, hcnt⟩

private theorem insertPos_path_comparison {α : Type*} [LinearOrder α] (strict : Bool)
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
        have hidx1_lt : bumpIdx strict p₁ rP < rP.length := by rw [← hpre_len, hrP_eq]; simp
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
            have hsome2 : (bumpRow strict p₂ rP₁).snd = some y₂ := congrArg Prod.snd hbm2
            have hy12 : rowRel strict y₁ y₂ := hsome y₁ y₂ rfl hsome2
            obtain ⟨hr_le, hc_lt⟩ := ih y₁ y₂ hrestP hy12
            dsimp only
            exact ⟨Nat.succ_le_succ hr_le, hc_lt⟩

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
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0; simp [appendAtRow]
  | cons rQ restQ ih =>
    cases r with
    | zero => simp [appendAtRow]
    | succ r' =>
      have hr' : r' ≤ restQ.length := Nat.le_of_succ_le_succ hr
      simp only [appendAtRow, List.map_cons, ih r' hr']
      by_cases hlt : r' < restQ.length
      · simp [hlt]
      · simp [hlt]

private theorem appendAtRow_count {β : Type*} [DecidableEq β] (r : ℕ) (q : β) (Q : List (List β))
    (hr : r ≤ Q.length) (a : β) :
    ((appendAtRow r q Q).map (·.count a)).sum =
      (Q.map (·.count a)).sum + (if q = a then 1 else 0) := by
  induction Q generalizing r with
  | nil =>
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0
    by_cases h : q = a <;> simp [appendAtRow, h]
  | cons rQ restQ ih =>
    cases r with
    | zero =>
      simp only [appendAtRow, List.map_cons, List.sum_cons, List.count_append]
      have hs : ([q] : List β).count a = if q = a then 1 else 0 := by
        by_cases h : q = a <;> simp [h]
      rw [hs]; omega
    | succ r' =>
      have hr' : r' ≤ restQ.length := Nat.le_of_succ_le_succ hr
      simp only [appendAtRow, List.map_cons, List.sum_cons, ih r' hr']
      omega

private theorem appendAtRow_getElem_of_ne {β : Type*} (r : ℕ) (q : β) (Q : List (List β))
    (hr : r ≤ Q.length) {i : ℕ} (hi : i < Q.length) (hne : i ≠ r) :
    (appendAtRow r q Q)[i]'(by
      have hlen := congrArg List.length (appendAtRow_map_length r q Q hr)
      simp only [List.length_map] at hlen
      split_ifs at hlen <;> simp at hlen <;> omega) = Q[i] := by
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
      have hlen := congrArg List.length (appendAtRow_map_length r q Q (le_of_lt hr))
      simp only [List.length_map, hr, ↓reduceDIte, List.length_set] at hlen; omega) =
    Q[r] ++ [q] := by
  induction Q generalizing r with
  | nil => simp at hr
  | cons rQ restQ ih =>
    cases r with
    | zero => rfl
    | succ r' => exact ih r' (Nat.lt_of_succ_lt_succ hr)

private theorem appendAtRow_getElem_eq_len {β : Type*} (q : β) (Q : List (List β)) :
    (appendAtRow Q.length q Q)[Q.length]'(by
      have hlen := congrArg List.length (appendAtRow_map_length Q.length q Q le_rfl)
      simp only [List.length_map, lt_irrefl, ↓reduceDIte, List.length_append,
        List.length_singleton] at hlen; omega) = [q] := by
  induction Q with
  | nil => rfl
  | cons rQ restQ ih => exact ih

private theorem appendAtRow_validTab {β : Type*} [LinearOrder β] {r cNew : ℕ} {q : β}
    {Q : List (List β)} (hQ : ValidTab true Q) (hr : r ≤ Q.length)
    (hsh : IsPartitionList ((appendAtRow r q Q).map List.length))
    (hcNew : cNew = if h : r < Q.length then Q[r].length else 0)
    (hmax : QMaxColLt Q q cNew) :
    ValidTab true (appendAtRow r q Q) := by
  have hQ'_len : (appendAtRow r q Q).length = if r < Q.length then Q.length else Q.length + 1 := by
    have h := congrArg List.length (appendAtRow_map_length r q Q hr)
    simp only [List.length_map] at h
    split_ifs at h ⊢ <;> simp at h <;> omega
  refine ⟨hsh, ?_, ?_⟩
  · intro row hrow
    rw [List.mem_iff_getElem] at hrow
    obtain ⟨i, hi, rfl⟩ := hrow
    by_cases hir : i = r
    · subst hir
      by_cases hlt : i < Q.length
      · rw [appendAtRow_getElem_eq_lt i q Q hlt]
        have hpw : Q[i].Pairwise (rowRel true) := hQ.right.left Q[i] (List.getElem_mem _)
        rw [List.pairwise_append]
        refine ⟨hpw, by simp, fun x hx y hy => ?_⟩
        rw [List.mem_singleton] at hy; subst hy
        exact hmax.left Q[i] (List.getElem_mem _) x hx
      · have heq : i = Q.length := by omega
        subst heq
        rw [appendAtRow_getElem_eq_len]
        simp
    · have hiQ : i < Q.length := by split_ifs at hQ'_len <;> omega
      rw [appendAtRow_getElem_of_ne r q Q hr hiQ hir]
      exact hQ.right.left Q[i] (List.getElem_mem _)
  · intro i hi1 hi2 c hc1 hc2
    -- Note: `i < r` or `i + 1 < r` or `i + 1 = r` or `i = r` or `i > r`.
    by_cases hi1r : i + 1 = r
    · -- Top cell is `(i, c)` in `Q[i]` (unchanged), bottom cell is `(r, c)` in `Q'[r]`.
      have hiQ : i < Q.length := by omega
      have htop : (appendAtRow r q Q)[i]'hi1 = Q[i] :=
        appendAtRow_getElem_of_ne r q Q hr hiQ (by omega)
      have hcol_new_q : (appendAtRow r q Q)[i + 1][c]'hc2 = q → c = cNew →
          colRel true ((appendAtRow r q Q)[i][c]'hc1) ((appendAtRow r q Q)[i + 1][c]'hc2) := by
        intro hbot_c hceq
        have htop_le : (Q[i][c]'(by rw [← htop]; exact hc1)) ≤ q :=
          hmax.left Q[i] (List.getElem_mem _) _ (List.getElem_mem _)
        have htop_ne : (Q[i][c]'(by rw [← htop]; exact hc1)) ≠ q := fun heq => by
          have := hmax.right i hiQ c (by rw [← htop]; exact hc1) heq
          omega
        have hlt_q : (Q[i][c]'(by rw [← htop]; exact hc1)) < q := lt_of_le_of_ne htop_le htop_ne
        simpa only [colRel, ↓reduceIte, hbot_c, htop] using hlt_q
      by_cases hlt : r < Q.length
      · have hbot : (appendAtRow r q Q)[i + 1]'hi2 = Q[r] ++ [q] := by
          subst hi1r; exact appendAtRow_getElem_eq_lt (i + 1) q Q hlt
        have hc_le : c ≤ Q[r].length := by
          rw [hbot, List.length_append, List.length_singleton] at hc2; omega
        rcases eq_or_lt_of_le hc_le with hceq | hclt
        · exact hcol_new_q (by simp [hbot, hceq]) (by simp only [hlt, ↓reduceDIte] at hcNew; omega)
        · have hbot_c : (appendAtRow r q Q)[i + 1][c]'hc2 = Q[r][c]'hclt := by
            simp [hbot, List.getElem_append_left hclt]
          have hcol : colRel true (Q[i][c]'(by rw [← htop]; exact hc1)) (Q[r][c]'hclt) := by
            subst hi1r; exact hQ.right.right i hiQ hlt c (by rw [← htop]; exact hc1) hclt
          simpa only [hbot_c, htop] using hcol
      · have hreq : r = Q.length := by omega
        have hbot : (appendAtRow r q Q)[i + 1]'hi2 = [q] := by
          have h1 : (appendAtRow Q.length q Q)[Q.length]'(by
              have hl := congrArg List.length (appendAtRow_map_length Q.length q Q le_rfl)
              simp only [List.length_map, lt_irrefl, ↓reduceDIte, List.length_append,
                List.length_singleton] at hl; omega) = [q] :=
            appendAtRow_getElem_eq_len q Q
          subst hi1r
          simpa only [hreq] using h1
        have hc0 : c = 0 := by rw [hbot, List.length_singleton] at hc2; omega
        exact hcol_new_q (by simp [hbot, hc0]) (by simp only [hlt, ↓reduceDIte] at hcNew; omega)
    · -- Bottom row `i + 1 ≠ r` is unchanged from `Q[i + 1]`.
      have hi2Q : i + 1 < Q.length := by split_ifs at hQ'_len <;> omega
      have hbot : (appendAtRow r q Q)[i + 1]'hi2 = Q[i + 1] :=
        appendAtRow_getElem_of_ne r q Q hr hi2Q hi1r
      have hc_bot : c < Q[i + 1].length := by rw [← hbot]; exact hc2
      have hc_topQ : c < Q[i].length :=
        lt_of_lt_of_le hc_bot (validTab_row_len_ge hQ (Nat.le_succ i) hi2Q)
      by_cases hir : i = r
      · have hlt : r < Q.length := by omega
        have htop : (appendAtRow r q Q)[i]'hi1 = Q[i] ++ [q] := by
          subst hir; exact appendAtRow_getElem_eq_lt i q Q hlt
        have htop_c : (appendAtRow r q Q)[i][c]'hc1 = Q[i][c]'hc_topQ := by
          simp [htop, List.getElem_append_left hc_topQ]
        have hcol := hQ.right.right i (by omega) hi2Q c hc_topQ hc_bot
        simpa only [htop_c, hbot] using hcol
      · have htop : (appendAtRow r q Q)[i]'hi1 = Q[i] :=
          appendAtRow_getElem_of_ne r q Q hr (by omega) hir
        have hcol := hQ.right.right i (by omega) hi2Q c hc_topQ hc_bot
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
    | nil => intro _ h; exact absurd rfl h
    | cons r0 rest ih =>
      intro hall _
      obtain ⟨hr0_ne, hr0_pw⟩ := hall r0 List.mem_cons_self
      obtain ⟨x0, hx0_last⟩ : ∃ x0, r0.getLast? = some x0 := by
        cases h : r0.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp h) hr0_ne
        | some a => exact ⟨a, rfl⟩
      have hr0_le : ∀ x ∈ r0, x ≤ x0 := by
        have hsplit := List.dropLast_append_getLast hr0_ne
        have hlast_eq : r0.getLast hr0_ne = x0 := by
          rw [List.getLast?_eq_some_getLast hr0_ne] at hx0_last
          exact Option.some.inj hx0_last
        intro x hx
        rw [← hsplit, hlast_eq] at hr0_pw hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact (List.pairwise_append.mp hr0_pw).right.right x hx1 x0 List.mem_cons_self
        · rw [List.mem_singleton] at hx2; subst hx2; exact le_rfl
      cases rest with
      | nil =>
        refine ⟨0, x0, by simp [maxRowIdx, hx0_last], by simp, hx0_last, ?_, fun i hi => by omega⟩
        intro row hrow x hx
        rw [List.mem_singleton] at hrow; subst hrow; exact hr0_le x hx
      | cons r1 rest1 =>
        obtain ⟨r', q', hmax', hr', hlast', hle', hlt'⟩ :=
          ih (fun row hrow => hall row (List.mem_cons_of_mem _ hrow)) (List.cons_ne_nil _ _)
        by_cases hqx : q' ≤ x0
        · refine ⟨0, x0, by unfold maxRowIdx; rw [hx0_last, hmax']; simp [hqx], by simp, hx0_last,
          ?_,
            fun i hi => by omega⟩
          intro row hrow x hx
          rcases List.mem_cons.mp hrow with rfl | hrow'
          · exact hr0_le x hx
          · exact (hle' row hrow' x hx).trans hqx
        · have hxq : x0 < q' := lt_of_not_ge hqx
          refine ⟨r' + 1, q', by unfold maxRowIdx; rw [hx0_last, hmax']; simp [hqx],
            Nat.succ_lt_succ hr', hlast', ?_, ?_⟩
          · intro row hrow x hx
            rcases List.mem_cons.mp hrow with rfl | hrow'
            · exact (hr0_le x hx).trans (le_of_lt hxq)
            · exact hle' row hrow' x hx
          · intro i hi x hx
            cases i with
            | zero => exact lt_of_le_of_lt (hr0_le x hx) hxq
            | succ i' => exact hlt' i' (Nat.lt_of_succ_lt_succ hi) x hx
  have hall : ∀ row ∈ Q, row ≠ [] ∧ row.Pairwise (· ≤ ·) := fun row hrow =>
    ⟨List.ne_nil_of_length_pos (by
        have := hQ.left.right row.length (List.mem_map_of_mem hrow); omega),
     hQ.right.left row hrow⟩
  obtain ⟨r, q, hmax, hr, hlast, hle, hlt⟩ := hcore Q hall hne
  refine ⟨r, q, hmax, hr, hlast, hle, hlt, ?_⟩
  by_cases hlast_row : r + 1 = Q.length
  · exact Or.inl hlast_row
  · refine Or.inr fun hr1 => ?_
    have hle_len := validTab_row_len_ge hQ (Nat.le_succ r) hr1
    rcases eq_or_lt_of_le hle_len with heq | hlt_len
    · exfalso
      have hr_pos : 1 ≤ (Q[r]'hr).length :=
        hQ.left.right _ (List.mem_map_of_mem (List.getElem_mem hr))
      have hlen_eq : (Q[r + 1]'hr1).length = (Q[r]'hr).length := heq
      have hc : (Q[r]'hr).length - 1 < (Q[r]'hr).length := by omega
      have hc1 : (Q[r]'hr).length - 1 < (Q[r + 1]'hr1).length := by omega
      have hqr : (Q[r]'hr)[(Q[r]'hr).length - 1]'hc = q := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hc] at hlast
        exact Option.some.inj hlast
      have hcol : (Q[r]'hr)[(Q[r]'hr).length - 1]'hc < (Q[r + 1]'hr1)[(Q[r]'hr).length - 1]'hc1 :=
        hQ.right.right r hr hr1 ((Q[r]'hr).length - 1) hc hc1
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
  have hne' : appendAtRow r q Q ≠ [] := by
    have hlen := congrArg List.length (appendAtRow_map_length r q Q hr)
    simp only [List.length_map] at hlen
    intro h0; rw [h0] at hlen
    split_ifs at hlen
    · simp at hlen; omega
    · simp at hlen
  obtain ⟨r', q', hmax', hr', hlast', hle', hlt', _⟩ := maxRowIdx_spec (appendAtRow r q Q) hQ' hne'
  have hr_lt' : r < (appendAtRow r q Q).length := by
    have hlen := congrArg List.length (appendAtRow_map_length r q Q hr)
    simp only [List.length_map] at hlen
    split_ifs at hlen <;> simp at hlen <;> omega
  have hr_last : ((appendAtRow r q Q)[r]'hr_lt').getLast? = some q := by
    by_cases hltQ : r < Q.length
    · rw [appendAtRow_getElem_eq_lt r q Q hltQ]; simp
    · have hreq : r = Q.length := by omega
      subst hreq; rw [appendAtRow_getElem_eq_len]; simp
  have hq_mem : q ∈ (appendAtRow r q Q)[r]'hr_lt' := by
    have hne_r : (appendAtRow r q Q)[r]'hr_lt' ≠ [] :=
      List.ne_nil_of_length_pos (hQ'.left.right _ (List.mem_map_of_mem (List.getElem_mem _)))
    have hlv : ((appendAtRow r q Q)[r]'hr_lt').getLast hne_r = q := by
      rw [List.getLast?_eq_some_getLast hne_r] at hr_last
      exact Option.some.inj hr_last
    have hmem := List.getLast_mem hne_r
    rw [hlv] at hmem; exact hmem
  have hq'_le : q' ≤ q := by
    have hne_r' : (appendAtRow r q Q)[r']'hr' ≠ [] :=
      List.ne_nil_of_length_pos (hQ'.left.right _ (List.mem_map_of_mem (List.getElem_mem _)))
    have hq'_mem : q' ∈ (appendAtRow r q Q)[r']'hr' := by
      have hlv : ((appendAtRow r q Q)[r']'hr').getLast hne_r' = q' := by
        rw [List.getLast?_eq_some_getLast hne_r'] at hlast'
        exact Option.some.inj hlast'
      rw [← hlv]; exact List.getLast_mem hne_r'
    by_cases hrr : r' = r
    · subst hrr
      rw [hr_last] at hlast'; exact le_of_eq (Option.some.inj hlast').symm
    · have hr'Q : r' < Q.length := by
        have hlen := congrArg List.length (appendAtRow_map_length r q Q hr)
        simp only [List.length_map] at hlen
        split_ifs at hlen <;> simp at hlen <;> omega
      rw [appendAtRow_getElem_of_ne r q Q hr hr'Q hrr] at hq'_mem
      exact hmax.left Q[r'] (List.getElem_mem _) q' hq'_mem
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
          subst hreq; rw [appendAtRow_getElem_eq_len, List.length_singleton]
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

private def unbumpFromRow {α : Type*} [LinearOrder α] (strict : Bool) :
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
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0; simp [appendAtRow, popCornerRow]
  | cons rQ restQ ih =>
    cases r with
    | zero =>
      have hrQ : 1 ≤ rQ.length := hpos rQ List.mem_cons_self
      have hnot : ¬ (rQ ++ [q]).length ≤ 1 := by
        simp only [List.length_append, List.length_singleton]; omega
      simp only [appendAtRow, popCornerRow, hnot, ↓reduceIte,
        List.dropLast_append_of_ne_nil (List.cons_ne_nil q []), List.dropLast_singleton,
        List.append_nil]
    | succ r' =>
      simp only [appendAtRow, popCornerRow]
      rw [ih r' (fun row h => hpos row (List.mem_cons_of_mem _ h)) (Nat.le_of_succ_le_succ hr)]

private theorem unbumpFromRow_insertP {α : Type*} [LinearOrder α] (strict : Bool)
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
      rw [hbm] at hspec; dsimp only at hspec
      cases out with
      | none =>
        have hrP'_eq : rP' = rP ++ [p] := hspec.right.right.left
        have hnot : ¬ (rP ++ [p]).length ≤ 1 := by
          simp only [List.length_append, List.length_singleton]; omega
        simp only [insertP, insertPos, hbm, unbumpFromRow, hrP'_eq, hnot, ↓reduceIte,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil p []), List.getLast?_singleton,
          List.dropLast_append_of_ne_nil (List.cons_ne_nil p []), List.dropLast_singleton,
          List.append_nil]
      | some p' =>
        simp only [insertP, insertPos, hbm, unbumpFromRow]
        rw [ih p' (validTab_tail hP)]
        simp only [unbumpRow_bumpRow strict p p' rP rP' hrP_pw hbm]

private theorem dropLast_head_pairwise_len {α : Type*} {r0 : List α} {rest : List (List α)}
    (hrest_pw : (rest.map List.length).Pairwise (fun a b => b ≤ a))
    (hcorn : 0 + 1 = (r0 :: rest).length ∨
      ∀ h : 0 + 1 < (r0 :: rest).length, (r0 :: rest)[0 + 1].length < r0.length) :
    ∀ l ∈ rest.map List.length, l ≤ r0.dropLast.length := by
  intro l hl
  rcases hcorn with h1 | h2
  · simp only [List.length_cons, Nat.add_right_cancel_iff] at h1
    have : rest = [] := List.eq_nil_of_length_eq_zero h1.symm
    subst this; simp at hl
  · cases rest with
    | nil => simp at hl
    | cons r1 rest1 =>
      have hlt := h2 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
      have hle_r1 : l ≤ r1.length := by
        rcases List.mem_cons.mp hl with rfl | hl'
        · exact le_rfl
        · exact (List.pairwise_cons.mp hrest_pw).left l hl'
      simp only [List.length_dropLast]; omega

private theorem unbumpFromRow_succ_eq_some {α : Type*} [LinearOrder α] {strict : Bool}
    {r' : ℕ} {r0 : List α} {rest P₁ : List (List α)} {p₁ : α}
    (hu : unbumpFromRow strict (r' + 1) (r0 :: rest) = some (P₁, p₁)) :
    ∃ (rest1' : List (List α)) (y1 : α) (r1' : List α),
      unbumpFromRow strict r' rest = some (rest1', y1) ∧
      unbumpRow strict y1 r0 = some (r1', p₁) ∧
      P₁ = r1' :: rest1' := by
  simp only [unbumpFromRow] at hu
  cases hu_rest : unbumpFromRow strict r' rest with
  | none => rw [hu_rest] at hu; cases hu
  | some q =>
    rcases q with ⟨rest1', y1⟩
    rw [hu_rest] at hu; dsimp only at hu
    cases hub : unbumpRow strict y1 r0 with
    | none => rw [hub] at hu; cases hu
    | some res =>
      rcases res with ⟨r1', x1⟩
      rw [hub] at hu; dsimp only at hu; cases hu
      exact ⟨rest1', y1, r1', rfl, hub, rfl⟩

private theorem unbumpFromRow_spec {α : Type*} [LinearOrder α] (strict : Bool)
    (r : ℕ) (P : List (List α)) (hP : ValidTab strict P) (hr : r < P.length)
    (hcorn : r + 1 = P.length ∨ ∀ h : r + 1 < P.length, P[r + 1].length < P[r].length) :
    ∃ P₀ p₀,
      unbumpFromRow strict r P = some (P₀, p₀) ∧
      ValidTab strict P₀ ∧
      insertP strict P₀ p₀ = P ∧
      insertPos strict P₀ p₀ = (r, P[r].length - 1) ∧
      (∀ (r₁ : ℕ) (_hr₁ : r₁ < P₀.length) (P₁ : List (List α)) (p₁ : α),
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
          have hdl_len : rP.dropLast.length = rP.length - 1 := List.length_dropLast
          have : rP.dropLast = [] := List.eq_nil_of_length_eq_zero (by omega)
          simpa [this] using hsplit.symm
        have hrest_nil : restP = [] := by
          rcases hcorn with h1 | h2
          · simp only [List.length_cons, Nat.add_right_cancel_iff] at h1
            exact List.eq_nil_of_length_eq_zero h1.symm
          · cases restP with
            | nil => rfl
            | cons r1 rest1 =>
              have hlt := h2 (by simp)
              have hr1_pos : 1 ≤ r1.length := hP.left.right r1.length (by simp)
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
              omega
        subst hrest_nil
        refine ⟨[], p₀, by simp [unbumpFromRow, hlast, hlen1],
          ⟨⟨by simp, fun _ h => by simp at h⟩, fun _ h => by simp at h,
            fun _ h => by simp at h⟩,
          by simp [insertP, hrP_eq], by simp [insertPos, hrP_eq],
          fun _ hr₁ => by simp at hr₁⟩
      · have hrestP : ValidTab strict restP := validTab_tail hP
        have hdl_pw : rP.dropLast.Pairwise (rowRel strict) :=
          (List.pairwise_append.mp (hsplit.symm ▸ hrP_pw)).left
        have hdl_rel : ∀ z ∈ rP.dropLast, rowRel strict z p₀ := fun z hz =>
          (List.pairwise_append.mp (hsplit.symm ▸ hrP_pw)).right.right z hz p₀ List.mem_cons_self
        have hbm : bumpRow strict p₀ rP.dropLast = (rP, none) := by
          have hspec := bumpRow_spec strict p₀ rP.dropLast hdl_pw
          cases h : bumpRow strict p₀ rP.dropLast with
          | mk row' out =>
            rw [h] at hspec; dsimp only at hspec
            cases out with
            | none =>
              rw [hspec.right.right.left, hsplit]
            | some y =>
              obtain ⟨pre, suf, hdl_eq, _, _, hpy, _, _⟩ := hspec.right.right
              have hy_in : y ∈ rP.dropLast := by
                rw [hdl_eq]; exact List.mem_append_right _ List.mem_cons_self
              exact absurd hpy ((not_colRel_iff strict p₀ y).mpr (hdl_rel y hy_in))
        refine ⟨rP.dropLast :: restP, p₀, by simp [unbumpFromRow, hlast, hlen1], ?_,
          by simp [insertP, hbm], by simp [insertPos, hbm], ?_⟩
        · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
          · rw [List.map_cons, List.pairwise_cons]
            exact ⟨dropLast_head_pairwise_len hrestP.left.left hcorn, hrestP.left.left⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · simp only [List.length_dropLast]; omega
            · exact hrestP.left.right x hx'
          · intro row hrow
            rcases List.mem_cons.mp hrow with rfl | hrow'
            · exact hdl_pw
            · exact hrestP.right.left row hrow'
          · intro i hi1 hi2 c hc1 hc2
            cases i with
            | zero =>
              have hclt : c < rP.dropLast.length := hc1
              have hdl_len : rP.dropLast.length = rP.length - 1 := List.length_dropLast
              have hclt' : c < rP.length := by omega
              have hget : rP.dropLast[c]'hclt = rP[c]'hclt' := by
                simp [List.getElem_dropLast]
              have h01 := hP.right.right 0 (by simp) hi2 c hclt' hc2
              simpa [hget] using h01
            | succ i' =>
              exact hrestP.right.right i' (Nat.lt_of_succ_lt_succ hi1)
                (Nat.lt_of_succ_lt_succ hi2) c hc1 hc2
        · intro r₁ hr₁ P₁ p₁ _ hu1
          cases r₁ with
          | zero =>
            simp only [unbumpFromRow] at hu1
            cases hgl : rP.dropLast.getLast? with
            | none => rw [hgl] at hu1; cases hu1
            | some x =>
              rw [hgl] at hu1; cases hu1
              have hdl_len : rP.dropLast.length = rP.length - 1 := List.length_dropLast
              have hne_dl : rP.dropLast ≠ [] := List.ne_nil_of_length_pos (by omega)
              rw [List.getLast?_eq_some_getLast hne_dl] at hgl
              rw [← Option.some.inj hgl]
              exact hdl_rel _ (List.getLast_mem hne_dl)
          | succ r₁' =>
            obtain ⟨_, y1, _, _, hub, _⟩ := unbumpFromRow_succ_eq_some hu1
            have hex : ∃ z ∈ rP.dropLast, colRel strict z y1 := by
              by_contra hnot; push Not at hnot
              rw [unbumpRow_eq_none_of_forall strict y1 rP.dropLast hnot] at hub
              cases hub
            obtain ⟨pre, suf, x, hdl_eq, hub', _, _, _, _, _⟩ :=
              unbumpRow_spec strict y1 rP.dropLast hdl_pw hex
            rw [hub'] at hub; cases hub
            exact hdl_rel p₁ (by rw [hdl_eq]; exact List.mem_append_right _ List.mem_cons_self)
  | succ r' ih =>
    cases P with
    | nil => simp at hr
    | cons rP restP =>
      have hr' : r' < restP.length := Nat.lt_of_succ_lt_succ hr
      have hrestP : ValidTab strict restP := validTab_tail hP
      have hcorn' : r' + 1 = restP.length ∨
          ∀ h : r' + 1 < restP.length, restP[r' + 1].length < restP[r'].length := by
        rcases hcorn with h1 | h2
        · exact Or.inl (by simp at h1; omega)
        · exact Or.inr fun h => h2 (Nat.succ_lt_succ h)
      obtain ⟨restP₀, y₀, hu_rest, hrestP₀_val, hins_rest, hpos_rest, hrel_rest⟩ :=
        ih restP hrestP hr' hcorn'
      have hrP_pw : rP.Pairwise (rowRel strict) := hP.right.left rP List.mem_cons_self
      have hex_y₀ : ∃ z ∈ rP, colRel strict z y₀ := by
        have h0_lt : 0 < restP.length := Nat.zero_lt_of_lt hr'
        have hy₀_in : y₀ ∈ restP[0]'h0_lt := by
          have hmem : ∀ (L : List (List α)) (hL : L = restP),
              y₀ ∈ L[0]'(hL ▸ h0_lt) → y₀ ∈ restP[0]'h0_lt := fun _ hL h => by subst hL; exact h
          refine hmem (insertP strict restP₀ y₀) hins_rest ?_
          cases restP₀ with
          | nil => simp [insertP]
          | cons r1 rest1 =>
            have hspec1 :=
              (bumpRow_spec strict y₀ r1 (hrestP₀_val.right.left r1 List.mem_cons_self))
            cases hbm1 : bumpRow strict y₀ r1 with
            | mk r1' out1 =>
              rw [hbm1] at hspec1; dsimp only at hspec1
              have hy_in_r1' : y₀ ∈ r1' := by
                cases out1 with
                | none => rw [hspec1.right.right.left]; simp
                | some b =>
                  obtain ⟨pre, suf, _, hr1'_eq, _, _, _, _⟩ := hspec1.right.right
                  rw [hr1'_eq]; simp
              cases out1 <;> simpa [insertP, hbm1] using hy_in_r1'
        rw [List.mem_iff_getElem] at hy₀_in
        obtain ⟨c, hc, hcy⟩ := hy₀_in
        have hc_rP : c < rP.length :=
          lt_of_lt_of_le hc (by
            simpa using validTab_row_len_ge hP (Nat.zero_le 1) (Nat.succ_lt_succ h0_lt))
        refine ⟨rP[c]'hc_rP, List.getElem_mem _, ?_⟩
        rw [← hcy]
        exact hP.right.right 0 (by simp) (Nat.succ_lt_succ h0_lt) c hc_rP hc
      obtain ⟨pre, suf, x₀, hrP_eq, hub, hxy, hpre_rel, hsuf_rel, hrP₀_pw, hbm_x₀⟩ :=
        unbumpRow_spec strict y₀ rP hrP_pw hex_y₀
      let rP₀ := pre ++ y₀ :: suf
      have hrP₀_len : rP₀.length = rP.length := by simp [rP₀, hrP_eq]
      refine ⟨rP₀ :: restP₀, x₀, by simp [unbumpFromRow, hu_rest, hub, rP₀], ?_,
        by simp [insertP, hbm_x₀, hins_rest, rP₀], by simp [insertPos, hbm_x₀, hpos_rest, rP₀], ?_⟩
      · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · rw [List.map_cons, List.pairwise_cons]
          refine ⟨fun l hl => ?_, hrestP₀_val.left.left⟩
          have hlen_le : l ≤ rP.length := by
            have hsh_ins := insertP_spec strict restP₀ y₀ hrestP₀_val
            rw [hins_rest] at hsh_ins
            rw [List.mem_map] at hl
            obtain ⟨row, hrow, rfl⟩ := hl
            rw [List.mem_iff_getElem] at hrow
            obtain ⟨k, hk, rfl⟩ := hrow
            have hk_rest : k < restP.length := by
              have hle_pos := hsh_ins.right.left
              rcases eq_or_lt_of_le hle_pos with heq | hlt
              · have hm := (hsh_ins.right.right.right.left heq).right
                have hl' := congrArg List.length hm
                simp at hl'; omega
              · have hm := (hsh_ins.right.right.left hlt).right
                have hl' := congrArg List.length hm
                simp at hl'; omega
            have hle_row : restP₀[k].length ≤ restP[k].length := by
              have hle_pos := hsh_ins.right.left
              rcases eq_or_lt_of_le hle_pos with heq | hlt
              · have hm := (hsh_ins.right.right.right.left heq).right
                have hg := congrArg (fun L => L[k]?) hm
                simp only [List.getElem?_map, List.getElem?_eq_getElem hk_rest,
                  List.getElem?_append_left (by simpa using hk : k <
                    (restP₀.map List.length).length),
                  List.getElem?_eq_getElem hk, Option.map_some, Option.some.injEq] at hg
                omega
              · have hm := (hsh_ins.right.right.left hlt).right
                have hg := congrArg (fun L => L[k]?) hm
                by_cases hkeq : k = (insertPos strict restP₀ y₀).fst
                · have hk_len : restP₀[k].length = (insertPos strict restP₀ y₀).snd := by
                    have h1 := (hsh_ins.right.right.left hlt).left
                    subst hkeq; exact h1.symm
                  have hlt_m : (insertPos strict restP₀ y₀).fst <
                    (restP₀.map List.length).length := by
                    simpa using hlt
                  rw [hkeq, List.getElem?_map, List.getElem?_eq_getElem (hkeq ▸ hk_rest),
                    Option.map_some, List.getElem?_set_self hlt_m] at hg
                  have := Option.some.inj hg
                  have hrest_eq : restP[(insertPos strict restP₀ y₀).fst]'(hkeq ▸ hk_rest) =
                      restP[k]'hk_rest := by congr 1; exact hkeq.symm
                  rw [hrest_eq] at this
                  omega
                · simp only [List.getElem?_map, List.getElem?_eq_getElem hk_rest,
                    List.getElem?_set_ne (Ne.symm hkeq), List.getElem?_eq_getElem hk,
                    Option.map_some, Option.some.injEq] at hg
                  omega
            have hle_rP : restP[k].length ≤ rP.length :=
              (List.pairwise_cons.mp hP.left.left).left _ (List.mem_map_of_mem (List.getElem_mem _))
            exact hle_row.trans hle_rP
          omega
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · have := hP.left.right rP.length (by simp); omega
          · exact hrestP₀_val.left.right x hx'
        · intro row hrow
          rcases List.mem_cons.mp hrow with rfl | hrow'
          · exact hrP₀_pw
          · exact hrestP₀_val.right.left row hrow'
        · intro i hi1 hi2 c hc1 hc2
          cases i with
          | zero =>
            have h0_lt₀ : 0 < restP₀.length := Nat.lt_of_succ_lt_succ hi2
            have h0_lt : 0 < restP.length := Nat.zero_lt_of_lt hr'
            have hrest0_eq : restP[0]'h0_lt = (bumpRow strict y₀ (restP₀[0]'h0_lt₀)).fst := by
              have hhd : ∀ (L : List (List α)) (hL : 0 < L.length), ValidTab strict L →
                  (insertP strict L y₀).headD [] = (bumpRow strict y₀ (L[0]'hL)).fst := by
                intro L hL hVL
                cases L with
                | nil => simp at hL
                | cons r1 rest1 => exact (insertP_head_spec strict (r1 :: rest1) y₀ hVL).right.left
              have h1 : restP.headD [] = (bumpRow strict y₀ (restP₀[0]'h0_lt₀)).fst := by
                rw [← hins_rest]; exact hhd restP₀ h0_lt₀ hrestP₀_val
              have h0_hd : ∀ (L : List (List α)) (h : 0 < L.length), L[0]'h = L.headD [] :=
                fun L h => by cases L with | nil => simp at h | cons _ _ => simp
              rw [h0_hd restP h0_lt]; exact h1
            have hpw_r1 := hrestP₀_val.right.left (restP₀[0]'h0_lt₀) (List.getElem_mem _)
            have hspec_r1 := bumpRow_spec strict y₀ (restP₀[0]'h0_lt₀) hpw_r1
            have hc_rest0 : c < (restP[0]'h0_lt).length := by
              rw [hrest0_eq]
              cases hbm1 : bumpRow strict y₀ (restP₀[0]'h0_lt₀) with
              | mk r1' out1 =>
                rw [hbm1] at hspec_r1; dsimp only at hspec_r1
                cases out1 with
                | none =>
                  rw [hspec_r1.right.right.left, List.length_append, List.length_singleton]
                  exact Nat.lt_succ_of_lt hc2
                | some b =>
                  obtain ⟨p1, s1, heq1, heq1', _, _, _, _⟩ := hspec_r1.right.right
                  have : r1'.length = (restP₀[0]'h0_lt₀).length := by simp [heq1, heq1']
                  simpa [this] using hc2
            have hle_rest0 : (restP[0]'h0_lt)[c]'hc_rest0 ≤ (restP₀[0]'h0_lt₀)[c]'hc2 := by
              have hbm_le : ∀ (r1' : List α) (out1 : Option α)
                  (hbm1 : bumpRow strict y₀ (restP₀[0]'h0_lt₀) =
                    (r1', out1)) (hc' : c < r1'.length),
                  r1'[c]'hc' ≤ (restP₀[0]'h0_lt₀)[c]'hc2 := by
                intro r1' out1 hbm1 hc'
                rw [hbm1] at hspec_r1; dsimp only at hspec_r1
                cases out1 with
                | none =>
                  have heq := hspec_r1.right.right.left
                  have hc2' : c < (restP₀[0]'h0_lt₀).length := hc2
                  subst heq
                  rw [List.getElem_append_left hc2']
                | some b =>
                  obtain ⟨p1, s1, heq1, heq1', _, hyb, _, _⟩ := hspec_r1.right.right
                  by_cases hcp : c = p1.length
                  · subst hcp
                    have h1 : r1'[p1.length]'hc' = y₀ := by simp [heq1']
                    have h2 : (restP₀[0]'h0_lt₀)[p1.length]'hc2 = b := by simp [heq1]
                    rw [h1, h2]; exact le_of_colRel hyb
                  · rw [list_getElem_split_ne heq1 heq1' hc2 hc' hcp]
              have hres := hbm_le (bumpRow strict y₀ (restP₀[0]'h0_lt₀)).fst
                (bumpRow strict y₀ (restP₀[0]'h0_lt₀)).snd rfl (by rw [← hrest0_eq]; exact hc_rest0)
              simpa [hrest0_eq] using hres
            have hc_rP : c < rP.length := by
              simp only [List.getElem_cons_zero] at hc1; omega
            by_cases hcp : c = pre.length
            · have hcol_y₀ : colRel strict y₀ ((restP₀[0]'h0_lt₀)[c]'hc2) := by
                by_contra hnot
                have hc_lt_b : c < bumpIdx strict y₀ (restP₀[0]'h0_lt₀) := by
                  by_contra hge
                  have hble : bumpIdx strict y₀ (restP₀[0]'h0_lt₀) ≤ c := not_lt.mp hge
                  have hb_lt : bumpIdx strict y₀ (restP₀[0]'h0_lt₀) < (restP₀[0]'h0_lt₀).length :=
                    lt_of_le_of_lt hble hc2
                  cases hbm1 : bumpRow strict y₀ (restP₀[0]'h0_lt₀) with
                  | mk r1' out1 =>
                    rw [hbm1] at hspec_r1; dsimp only at hspec_r1
                    cases out1 with
                    | none => have := hspec_r1.right.right.right.left; omega
                    | some b =>
                      obtain ⟨p1, s1, heq1, _, hp1_len, hyb, _, _⟩ := hspec_r1.right.right
                      have hb_val :
                          (restP₀[0]'h0_lt₀)[bumpIdx strict y₀ (restP₀[0]'h0_lt₀)]'hb_lt = b :=
                        list_getElem_split_eq heq1 hb_lt hp1_len.symm
                      have hbc_rel : rowRel strict b ((restP₀[0]'h0_lt₀)[c]'hc2) ∨
                          b = (restP₀[0]'h0_lt₀)[c]'hc2 := by
                        rcases eq_or_lt_of_le hble with heq | hlt
                        · exact Or.inr (by simpa [heq] using hb_val.symm)
                        · exact Or.inl (by
                            have := List.pairwise_iff_getElem.mp hpw_r1 _ c hb_lt hc2 hlt
                            simpa [hb_val] using this)
                      rcases hbc_rel with h1 | h2
                      · exact hnot (colRel_of_colRel_rowRel hyb h1)
                      · exact hnot (h2 ▸ hyb)
                let c₁ := bumpIdx strict y₀ (restP₀[0]'h0_lt₀)
                have hc₁_lt_rest0 : c₁ < (restP[0]'h0_lt).length := by
                  rw [hrest0_eq]
                  cases hbm1 : bumpRow strict y₀ (restP₀[0]'h0_lt₀) with
                  | mk r1' out1 =>
                    rw [hbm1] at hspec_r1; dsimp only at hspec_r1
                    cases out1 with
                    | none =>
                      obtain ⟨heq, hidx, _⟩ := hspec_r1.right.right
                      rw [heq]; dsimp only [c₁]; simp [hidx]
                    | some b =>
                      obtain ⟨p1, s1, heq1, heq1', hp1_len, _, _, _⟩ := hspec_r1.right.right
                      rw [heq1']; dsimp only [c₁]; rw [← hp1_len]; simp
                have hrest0_at_c₁ : (restP[0]'h0_lt)[c₁]'hc₁_lt_rest0 = y₀ := by
                  have hbm_at : ∀ (r1' : List α) (out1 : Option α)
                      (hbm1 : bumpRow strict y₀ (restP₀[0]'h0_lt₀) = (r1', out1))
                      (hc' : c₁ < r1'.length), r1'[c₁]'hc' = y₀ := by
                    intro r1' out1 hbm1 hc'
                    rw [hbm1] at hspec_r1; dsimp only at hspec_r1
                    cases out1 with
                    | none =>
                      obtain ⟨heq, hidx, _⟩ := hspec_r1.right.right
                      have hcl : c₁ = (restP₀[0]'h0_lt₀).length := hidx
                      exact list_getElem_split_eq heq hc' hcl
                    | some b =>
                      obtain ⟨p1, s1, _, heq1', hp1_len, _, _, _⟩ := hspec_r1.right.right
                      exact list_getElem_split_eq heq1' hc' hp1_len.symm
                  have hres := hbm_at (bumpRow strict y₀ (restP₀[0]'h0_lt₀)).fst
                    (bumpRow strict y₀ (restP₀[0]'h0_lt₀)).snd rfl
                    (by rw [← hrest0_eq]; exact hc₁_lt_rest0)
                  simpa [hrest0_eq] using hres
                have hc₁_lt_rP : c₁ < rP.length :=
                  lt_of_lt_of_le hc₁_lt_rest0
                    (by simpa using validTab_row_len_ge hP (Nat.zero_le 1) (Nat.succ_lt_succ h0_lt))
                have hcol_c₁ : colRel strict (rP[c₁]'hc₁_lt_rP) y₀ := by
                  rw [← hrest0_at_c₁]
                  exact hP.right.right 0 (by simp) (Nat.succ_lt_succ h0_lt) c₁ hc₁_lt_rP
                    hc₁_lt_rest0
                have hrP_c₁_in_suf : rP[c₁]'hc₁_lt_rP ∈ suf := by
                  have hgt : pre.length < c₁ := by omega
                  have hge : pre.length ≤ c₁ := le_of_lt hgt
                  have hlen_eq : pre.length + (suf.length + 1) = rP.length := by
                    have := congrArg List.length hrP_eq
                    simp only [List.length_append, List.length_cons] at this; omega
                  have h1 : (pre ++ x₀ :: suf)[c₁]'(by rw [← hrP_eq]; exact hc₁_lt_rP) =
                      (x₀ :: suf)[c₁ - pre.length]'(by simp only [List.length_cons]; omega) :=
                    List.getElem_append_right hge
                  obtain ⟨d, hd⟩ : ∃ d, c₁ - pre.length = d + 1 := ⟨c₁ - pre.length - 1, by omega⟩
                  have h2 : rP[c₁]'hc₁_lt_rP = suf[d]'(by omega) := by
                    simp only [hrP_eq]
                    rw [h1]
                    simp [hd]
                  rw [h2]; exact List.getElem_mem _
                exact (not_colRel_iff strict _ y₀).mpr (hsuf_rel _ hrP_c₁_in_suf) hcol_c₁
              have hrP₀_c : rP₀[c]'hc1 = y₀ := by
                subst hcp; simp [rP₀]
              simpa [hrP₀_c] using hcol_y₀
            · have hrP₀_c : rP₀[c]'hc1 = rP[c]'hc_rP :=
                list_getElem_split_ne hrP_eq rfl hc_rP hc1 hcp
              have hcol0 := hP.right.right 0 (by simp) (Nat.succ_lt_succ h0_lt) c hc_rP hc_rest0
              simp only [List.getElem_cons_zero, List.getElem_cons_succ]
              rw [hrP₀_c]
              cases strict <;> simp only [colRel, Bool.false_eq_true, ↓reduceIte] at hcol0 ⊢
              · exact le_trans hcol0 hle_rest0
              · exact lt_of_lt_of_le hcol0 hle_rest0
          | succ i' =>
            exact hrestP₀_val.right.right i' (Nat.lt_of_succ_lt_succ hi1)
              (Nat.lt_of_succ_lt_succ hi2) c hc1 hc2
      · intro r₁ hr₁ P₁ p₁ hle_r hu1
        cases r₁ with
        | zero => omega
        | succ r₁' =>
          obtain ⟨rest1', y1, r1', hu_r1, hub1, _⟩ := unbumpFromRow_succ_eq_some hu1
          have hy_rel : rowRel strict y1 y₀ :=
            hrel_rest r₁' (Nat.lt_of_succ_lt_succ hr₁) rest1' y1
              (Nat.le_of_succ_le_succ hle_r) hu_r1
          exact unbumpRow_rowRel_of_rowRel strict y1 y₀ p₁ x₀ rP rP₀ r1'
            hrP_pw hy_rel hub hub1

/-! #### Biword ↔ valid list-tableau pair bijection -/

private def biwordRel {α β : Type*} [LinearOrder α] [LinearOrder β] (strict : Bool)
    (x y : β × α) : Prop :=
  x.fst < y.fst ∨ (x.fst = y.fst ∧ rowRel strict x.snd y.snd)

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
      have hsplit : rQ.dropLast ++ [q] = rQ := by
        rw [← hlast_eq]; exact List.dropLast_append_getLast hrQ_ne
      by_cases hlen1 : rQ.length ≤ 1
      · have hrest_nil : restQ = [] := by
          rcases hcorn with h1 | h2
          · simp only [List.length_cons, Nat.add_right_cancel_iff] at h1
            exact List.eq_nil_of_length_eq_zero h1.symm
          · cases restQ with
            | nil => rfl
            | cons r1 rest1 =>
              have hlt := h2 (by simp)
              have hr1_pos : 1 ≤ r1.length := hQ.left.right r1.length (by simp)
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
              omega
        have hrQ_eq : rQ = [q] := by
          have hdl_len : rQ.dropLast.length = rQ.length - 1 := List.length_dropLast
          have : rQ.dropLast = [] := List.eq_nil_of_length_eq_zero (by omega)
          simpa [this] using hsplit.symm
        subst hrest_nil
        refine ⟨⟨⟨by simp [popCornerRow, hlen1], fun _ h => by simp [popCornerRow, hlen1] at h⟩,
            fun _ h => by simp [popCornerRow, hlen1] at h,
            fun _ h => by simp [popCornerRow, hlen1] at h⟩,
          by simp [popCornerRow, appendAtRow, hrQ_eq],
          by simp [popCornerRow, hlen1],
          fun _ h => by simp [popCornerRow, hlen1] at h, fun _ hi => by omega⟩
      · have hrestQ : ValidTab true restQ := validTab_tail hQ
        have hdl_pw : rQ.dropLast.Pairwise (rowRel true) :=
          (List.pairwise_append.mp (hsplit.symm ▸ hQ.right.left rQ List.mem_cons_self)).left
        refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, by simp [popCornerRow, hlen1, appendAtRow, hsplit],
          by simp [popCornerRow, hlen1], ?_, fun _ hi => by omega⟩
        · simp only [popCornerRow, hlen1, ↓reduceIte, List.map_cons, List.pairwise_cons]
          exact ⟨dropLast_head_pairwise_len hrestQ.left.left hcorn, hrestQ.left.left⟩
        · intro x hx
          simp only [popCornerRow, hlen1, ↓reduceIte, List.map_cons, List.mem_cons] at hx
          rcases hx with rfl | hx'
          · have hdl_len : rQ.dropLast.length = rQ.length - 1 := List.length_dropLast
            omega
          · exact hrestQ.left.right x hx'
        · intro row hrow
          simp only [popCornerRow, hlen1, ↓reduceIte, List.mem_cons] at hrow
          rcases hrow with rfl | hrow'
          · exact hdl_pw
          · exact hrestQ.right.left row hrow'
        · intro i hi1 hi2 c hc1 hc2
          simp only [popCornerRow, hlen1, ↓reduceIte] at hi1 hi2 hc1 hc2 ⊢
          cases i with
          | zero =>
            have hclt : c < rQ.dropLast.length := hc1
            have hdl_len : rQ.dropLast.length = rQ.length - 1 := List.length_dropLast
            have hclt' : c < rQ.length := by omega
            have hget : rQ.dropLast[c]'hclt = rQ[c]'hclt' := by simp [List.getElem_dropLast]
            have h01 := hQ.right.right 0 (by simp) hi2 c hclt' hc2
            simpa [hget] using h01
          | succ i' =>
            exact hrestQ.right.right i' (Nat.lt_of_succ_lt_succ hi1)
              (Nat.lt_of_succ_lt_succ hi2) c hc1 hc2
        · intro row hrow x hx
          simp only [popCornerRow, hlen1, ↓reduceIte, List.mem_cons] at hrow
          rcases hrow with rfl | hrow'
          · exact ⟨rQ, List.mem_cons_self, by rw [← hsplit]; exact List.mem_append_left _ hx⟩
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
        · exact Or.inl (by simp at h1; omega)
        · exact Or.inr fun h => h2 (Nat.succ_lt_succ h)
      obtain ⟨hval', happ', hsh', hmem', hlt'⟩ := ih restQ hrestQ hr' hcorn' hlast
      have hrest_ne : restQ ≠ [] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hr')
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, by simp [popCornerRow, appendAtRow, happ'], ?_, ?_, ?_⟩
      · simp only [popCornerRow, List.map_cons, List.pairwise_cons]
        refine ⟨fun l hl => ?_, hval'.left.left⟩
        rw [hsh'] at hl
        split_ifs at hl with h1
        · rw [List.mem_map] at hl
          obtain ⟨row, hrow, rfl⟩ := hl
          have hrow_in : row ∈ restQ := List.dropLast_subset _ hrow
          exact (List.pairwise_cons.mp hQ.left.left).left _ (List.mem_map_of_mem hrow_in)
        · rw [List.mem_iff_getElem] at hl
          obtain ⟨k, hk, rfl⟩ := hl
          have hk' : k < restQ.length := by simp at hk; omega
          by_cases hkr : k = r'
          · subst hkr
            have hle := (List.pairwise_cons.mp hQ.left.left).left restQ[k].length
              (List.mem_map_of_mem (List.getElem_mem hk'))
            simp only [List.getElem_set_self, List.getElem_cons_succ] at *
            omega
          · simp only [List.getElem_set_ne (Ne.symm hkr), List.getElem_map]
            exact (List.pairwise_cons.mp hQ.left.left).left _
              (List.mem_map_of_mem (List.getElem_mem hk'))
      · intro x hx
        simp only [popCornerRow, List.map_cons, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact hQ.left.right rQ.length (by simp)
        · exact hval'.left.right x hx'
      · intro row hrow
        simp only [popCornerRow, List.mem_cons] at hrow
        rcases hrow with rfl | hrow'
        · exact hQ.right.left row List.mem_cons_self
        · exact hval'.right.left row hrow'
      · intro i hi1 hi2 c hc1 hc2
        simp only [popCornerRow] at hi1 hi2 hc1 hc2 ⊢
        cases i with
        | zero =>
          have h0_lt' : 0 < (popCornerRow r' restQ).length := Nat.lt_of_succ_lt_succ hi2
          have h0_lt : 0 < restQ.length := Nat.zero_lt_of_lt hr'
          have hc_r0 : c < (restQ[0]'h0_lt).length := by
            cases r' with
            | zero =>
              cases restQ with
              | nil => simp at h0_lt
              | cons r1 rest1 =>
                simp only [popCornerRow] at h0_lt' hc2
                split_ifs at h0_lt' hc2 with h1
                · exfalso
                  rcases hcorn' with hc1' | hc2'
                  · simp only [List.length_cons, Nat.add_right_cancel_iff] at hc1'
                    have : rest1 = [] := List.eq_nil_of_length_eq_zero hc1'.symm
                    subst this; simp at h0_lt'
                  · cases rest1 with
                    | nil => simp at h0_lt'
                    | cons r2 rest2 =>
                      have hlt2 := hc2' (by simp)
                      have hr2_pos : 1 ≤ r2.length := hrestQ.left.right r2.length (by simp)
                      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt2
                      omega
                · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hc2 ⊢
                  have hdl : r1.dropLast.length = r1.length - 1 := List.length_dropLast; omega
            | succ r'' =>
              have heq := hlt' 0 (Nat.zero_lt_succ r'') h0_lt'
              simpa [heq] using hc2
          have hrow0 : ((popCornerRow r' restQ)[0]'h0_lt')[c]'hc2 =
              (restQ[0]'h0_lt)[c]'hc_r0 := by
            cases r' with
            | zero =>
              cases restQ with
              | nil => simp at h0_lt
              | cons r1 rest1 =>
                simp only [popCornerRow] at h0_lt' hc2 ⊢
                split_ifs with h1
                · exfalso
                  rcases hcorn' with hc1' | hc2'
                  · simp only [List.length_cons, Nat.add_right_cancel_iff] at hc1'
                    have : rest1 = [] := List.eq_nil_of_length_eq_zero hc1'.symm
                    subst this; simp [h1] at h0_lt'
                  · cases rest1 with
                    | nil => simp [h1] at h0_lt'
                    | cons r2 rest2 =>
                      have hlt2 := hc2' (by simp)
                      have hr2_pos : 1 ≤ r2.length := hrestQ.left.right r2.length (by simp)
                      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt2
                      omega
                · simp [List.getElem_dropLast]
            | succ r'' =>
              have heq := hlt' 0 (Nat.zero_lt_succ r'') h0_lt'
              simp [heq]
          have h01 := hQ.right.right 0 (by simp) (Nat.succ_lt_succ h0_lt) c hc1 hc_r0
          simpa only [List.getElem_cons_zero, List.getElem_cons_succ, hrow0] using h01
        | succ i' =>
          exact hval'.right.right i' (Nat.lt_of_succ_lt_succ hi1)
            (Nat.lt_of_succ_lt_succ hi2) c hc1 hc2
      · simp only [popCornerRow, List.map_cons, hsh', List.getElem_cons_succ]
        by_cases h1 : (restQ[r']'hr').length ≤ 1
        · simp [h1, List.dropLast_cons_of_ne_nil hrest_ne]
        · simp [h1]
      · intro row hrow x hx
        simp only [popCornerRow, List.mem_cons] at hrow
        rcases hrow with rfl | hrow'
        · exact ⟨row, List.mem_cons_self, hx⟩
        · obtain ⟨row', hrow'_in, hx'⟩ := hmem' row hrow' x hx
          exact ⟨row', List.mem_cons_of_mem _ hrow'_in, hx'⟩
      · intro i hi hi'
        cases i with
        | zero => rfl
        | succ i' => exact hlt' i' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')

private theorem list_sum_set_succ (L : List ℕ) (k : ℕ) (hk : k < L.length) :
    (L.set k (L[k]'hk + 1)).sum = L.sum + 1 := by
  induction L generalizing k with
  | nil => simp at hk
  | cons a as ihL =>
    cases k with
    | zero => simp; omega
    | succ k' =>
      have h1 := ihL k' (Nat.lt_of_succ_lt_succ hk)
      simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ] at h1 ⊢
      omega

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
    refine ⟨⟨⟨by simp [foldRsk], fun _ h => by simp [foldRsk] at h⟩,
        fun _ h => by simp [foldRsk] at h, fun _ h => by simp [foldRsk] at h⟩,
      ⟨⟨by simp [foldRsk], fun _ h => by simp [foldRsk] at h⟩,
        fun _ h => by simp [foldRsk] at h, fun _ h => by simp [foldRsk] at h⟩,
      rfl, rfl, fun _ => rfl, fun _ => rfl,
      fun _ _ _ => ⟨fun _ h => by simp [foldRsk] at h, fun _ hi => by simp [foldRsk] at hi⟩, rfl⟩
  | append_singleton bw₀ qp ih =>
    rcases qp with ⟨q, p⟩
    have hbw_split := List.pairwise_append.mp hbw
    have hbw₀ : bw₀.Pairwise (biwordRel strict) := hbw_split.left
    have hall_qp : ∀ x ∈ bw₀, biwordRel strict x (q, p) :=
      fun x hx => hbw_split.right.right x hx (q, p) List.mem_cons_self
    obtain ⟨hP, hQ, hsh, hlen_sum, hcntP, hcntQ, hmax_fn, hunfold⟩ := ih hbw₀
    let P := (foldRsk strict bw₀).fst
    let Q := (foldRsk strict bw₀).snd
    have hsh_PQ : Q.map List.length = P.map List.length := hsh
    have hlen_PQ : Q.length = P.length := by
      have := congrArg List.length hsh_PQ; simpa using this
    have hstep : foldRsk strict (bw₀ ++ [(q, p)]) =
        (insertP strict P p, appendAtRow (insertPos strict P p).fst q Q) := by
      rw [foldRsk_append_singleton, rskInsertStep_eq strict P Q hlen_PQ q p]
    obtain ⟨hP', hr_le, hr_lt, hr_eq, hcntP'⟩ := insertP_spec strict P p hP
    have hsh_and_cNew :
        (appendAtRow (insertPos strict P p).fst q Q).map List.length =
          (insertP strict P p).map List.length ∧
        (insertPos strict P p).snd =
          if h : (insertPos strict P p).fst < Q.length then Q[(insertPos strict P p).fst].length
          else 0 := by
      rw [appendAtRow_map_length _ q Q (by omega)]
      by_cases hlt : (insertPos strict P p).fst < P.length
      · have hltQ : (insertPos strict P p).fst < Q.length := by omega
        obtain ⟨hc_eq, hmap_eq⟩ := hr_lt hlt
        have hlen_row : (Q[(insertPos strict P p).fst]'hltQ).length =
            (P[(insertPos strict P p).fst]'hlt).length := by
          have := congrArg (fun L => L[(insertPos strict P p).fst]?) hsh_PQ
          simp only [List.getElem?_map, List.getElem?_eq_getElem hltQ,
            List.getElem?_eq_getElem hlt, Option.map_some, Option.some.injEq] at this
          exact this
        exact ⟨by simp only [hltQ, ↓reduceDIte, hlen_row, ← hc_eq, hmap_eq]; rw [hsh_PQ],
          by simp only [hltQ, ↓reduceDIte, hlen_row, hc_eq]⟩
      · have heq : (insertPos strict P p).fst = P.length := by omega
        have hltQ : ¬ (insertPos strict P p).fst < Q.length := by omega
        obtain ⟨hc0, hmap_eq⟩ := hr_eq heq
        exact ⟨by simp only [hltQ, ↓reduceDIte, hmap_eq]; rw [hsh_PQ],
          by simp only [hltQ, ↓reduceDIte, hc0]⟩
    obtain ⟨hsh', hcNew⟩ := hsh_and_cNew
    have hmaxQ : QMaxColLt Q q (insertPos strict P p).snd := hmax_fn q p hall_qp
    have hQ' : ValidTab true (appendAtRow (insertPos strict P p).fst q Q) :=
      appendAtRow_validTab hQ (by omega) (hsh'.symm ▸ hP'.left) hcNew hmaxQ
    have hsum' : ((insertP strict P p).map List.length).sum = (bw₀ ++ [(q, p)]).length := by
      rw [List.length_append, List.length_singleton, ← hlen_sum]
      by_cases hlt : (insertPos strict P p).fst < P.length
      · obtain ⟨hc_eq, hmap_eq⟩ := hr_lt hlt
        rw [hmap_eq]
        have h1 := list_sum_set_succ (P.map List.length) (insertPos strict P p).fst
          (by simpa using hlt)
        simpa [hc_eq] using h1
      · have heq : (insertPos strict P p).fst = P.length := by omega
        rw [(hr_eq heq).right, List.sum_append, List.sum_singleton]
    have hmax_next : ∀ (q' : β) (p' : α),
        (∀ x ∈ bw₀ ++ [(q, p)], biwordRel strict x (q', p')) →
        QMaxColLt (appendAtRow (insertPos strict P p).fst q Q) q'
          (insertPos strict (insertP strict P p) p').snd := by
      intro q' p' hall'
      have hrel_last : biwordRel strict (q, p) (q', p') :=
        hall' (q, p) (List.mem_append_right _ List.mem_cons_self)
      have hQ'_len : (appendAtRow (insertPos strict P p).fst q Q).length =
          if (insertPos strict P p).fst < Q.length then Q.length else Q.length + 1 := by
        have h := congrArg List.length
          (appendAtRow_map_length (insertPos strict P p).fst q Q (by omega))
        simp only [List.length_map] at h
        split_ifs at h ⊢ <;> simp at h <;> omega
      have hq_le_q' : q ≤ q' := by
        rcases hrel_last with h1 | ⟨h1, _⟩
        · exact le_of_lt h1
        · exact le_of_eq h1
      let rIns := (insertPos strict P p).fst
      refine ⟨fun row hrow x hx => ?_, fun i hi c hc hval => ?_⟩
      · rw [List.mem_iff_getElem] at hrow
        obtain ⟨i, hi, rfl⟩ := hrow
        by_cases hir : i = rIns
        · subst i
          by_cases hltQ : rIns < Q.length
          · rw [appendAtRow_getElem_eq_lt rIns q Q hltQ] at hx
            rcases List.mem_append.mp hx with hx1 | hx2
            · exact (hmaxQ.left Q[rIns] (List.getElem_mem _) x hx1).trans hq_le_q'
            · rw [List.mem_singleton] at hx2; subst hx2; exact hq_le_q'
          · have heqQ : rIns = Q.length := by omega
            have hrow_s : (appendAtRow rIns q Q)[rIns]'hi = [q] := by
              have h1 := appendAtRow_getElem_eq_len q Q
              simpa only [heqQ] using h1
            rw [hrow_s, List.mem_singleton] at hx; subst hx; exact hq_le_q'
        · have hiQ : i < Q.length := by split_ifs at hQ'_len <;> omega
          rw [appendAtRow_getElem_of_ne rIns q Q (by omega) hiQ hir] at hx
          exact (hmaxQ.left Q[i] (List.getElem_mem _) x hx).trans hq_le_q'
      · rcases hrel_last with hq_lt | ⟨rfl, hp_rel⟩
        · exfalso
          have hle_q : (appendAtRow rIns q Q)[i][c]'hc ≤ q := by
            by_cases hir : i = rIns
            · subst i
              by_cases hltQ : rIns < Q.length
              · have hm : (appendAtRow rIns q Q)[rIns][c]'hc ∈ Q[rIns] ++ [q] := by
                  rw [← appendAtRow_getElem_eq_lt rIns q Q hltQ]; exact List.getElem_mem _
                rcases List.mem_append.mp hm with hm1 | hm2
                · exact hmaxQ.left Q[rIns] (List.getElem_mem _) _ hm1
                · rw [List.mem_singleton] at hm2; exact le_of_eq hm2
              · have heqQ : rIns = Q.length := by omega
                have hrow_s : (appendAtRow rIns q Q)[rIns]'hi = [q] := by
                  have h1 := appendAtRow_getElem_eq_len q Q
                  simpa only [heqQ] using h1
                have hm : (appendAtRow rIns q Q)[rIns][c]'hc ∈ [q] := by
                  rw [← hrow_s]; exact List.getElem_mem _
                rw [List.mem_singleton] at hm; exact le_of_eq hm
            · have hiQ : i < Q.length := by split_ifs at hQ'_len <;> omega
              have hm : (appendAtRow rIns q Q)[i][c]'hc ∈ Q[i] := by
                rw [← appendAtRow_getElem_of_ne rIns q Q (by omega) hiQ hir]
                exact List.getElem_mem _
              exact hmaxQ.left Q[i] (List.getElem_mem _) _ hm
          exact not_lt_of_ge (hval ▸ hle_q) hq_lt
        · have hc_lt_c' : (insertPos strict P p).snd <
              (insertPos strict (insertP strict P p) p').snd :=
            (insertPos_path_comparison strict P p p' hP hp_rel).right
          by_cases hir : i = rIns
          · subst i
            by_cases hltQ : rIns < Q.length
            · have hlen_r : ((appendAtRow rIns q Q)[rIns]'hi).length = Q[rIns].length + 1 := by
                rw [appendAtRow_getElem_eq_lt rIns q Q hltQ]; simp
              have hc_lt_r : c < ((appendAtRow rIns q Q)[rIns]'hi).length := hc
              have hc_le : c ≤ Q[rIns].length := by omega
              have hcNew' : (insertPos strict P p).snd = Q[rIns].length := by
                have hltQ' : (insertPos strict P p).fst < Q.length := hltQ
                simpa [hltQ', rIns] using hcNew
              omega
            · have heqQ : rIns = Q.length := by omega
              have hrow_s : (appendAtRow rIns q Q)[rIns]'hi = [q] := by
                have h1 := appendAtRow_getElem_eq_len q Q
                simpa only [heqQ] using h1
              have hlen_r : ((appendAtRow rIns q Q)[rIns]'hi).length = 1 := by rw [hrow_s]; simp
              have hc_lt_r : c < ((appendAtRow rIns q Q)[rIns]'hi).length := hc
              have hcNew' : (insertPos strict P p).snd = 0 := by
                have hltQ' : ¬ (insertPos strict P p).fst < Q.length := hltQ
                simpa [hltQ', rIns] using hcNew
              omega
          · have hiQ : i < Q.length := by split_ifs at hQ'_len <;> omega
            have hrow_eq : (appendAtRow rIns q Q)[i]'hi = Q[i] :=
              appendAtRow_getElem_of_ne rIns q Q (by omega) hiQ hir
            have hvalQ : (Q[i]'hiQ)[c]'(by rw [← hrow_eq]; exact hc) = q := by
              dsimp only [rIns] at hrow_eq
              simpa [hrow_eq] using hval
            exact lt_trans (hmaxQ.right i hiQ c (by rw [← hrow_eq]; exact hc) hvalQ) hc_lt_c'
    have hunstep : rskUninsertStep strict (insertP strict P p)
        (appendAtRow (insertPos strict P p).fst q Q) = some ((P, Q), (q, p)) := by
      unfold rskUninsertStep
      rw [maxRowIdx_appendAtRow _ _ q Q hQ (by omega) (hsh'.symm ▸ hP'.left) hcNew hmaxQ]
      dsimp only
      rw [unbumpFromRow_insertP strict P p hP]
      dsimp only
      rw [popCornerRow_appendAtRow _ q Q (fun r hr => hQ.left.right _ (List.mem_map_of_mem hr))
        (by omega)]
    rw [hstep]
    refine ⟨hP', hQ', hsh', hsum', ?_, ?_, hmax_next, ?_⟩
    · intro a
      rw [hcntP' a, hcntP a, List.map_append, List.map_singleton, List.count_append]
      have hs : ([p] : List α).count a = if p = a then 1 else 0 := by
        by_cases h : p = a <;> simp [h]
      rw [hs]
    · intro b
      rw [appendAtRow_count _ q Q (by omega) b, hcntQ b, List.map_append, List.map_singleton,
        List.count_append]
      have hs : ([q] : List β).count b = if q = b then 1 else 0 := by
        by_cases h : q = b <;> simp [h]
      rw [hs]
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
  induction N generalizing P Q with
  | zero =>
    have hP_nil : P = [] := by
      cases P with
      | nil => rfl
      | cons rP restP =>
        have hrP := hP.left.right rP.length (by simp)
        simp only [List.map_cons, List.sum_cons] at hN; omega
    have hQ_nil : Q = [] := by
      subst hP_nil; cases Q with
      | nil => rfl
      | cons _ _ => simp at hsh
    subst hP_nil hQ_nil
    exact ⟨rfl, List.Pairwise.nil, rfl⟩
  | succ N ih =>
    have hP_ne : P ≠ [] := by
      intro h0; subst h0; simp at hN
    have hQ_ne : Q ≠ [] := by
      intro h0; subst h0; cases P with
      | nil => exact hP_ne rfl
      | cons _ _ => simp at hsh
    obtain ⟨r, q, hmax, hrQ, hlast, hleQ, hltQ, hcornQ⟩ := maxRowIdx_spec Q hQ hQ_ne
    have hlen_QP : Q.length = P.length := by have := congrArg List.length hsh; simpa using this
    have hrP : r < P.length := by omega
    have hrow_eq_len : ∀ k (hkQ : k < Q.length) (hkP : k < P.length),
        (Q[k]'hkQ).length = (P[k]'hkP).length := fun k hkQ hkP => by
      have := congrArg (fun L => L[k]?) hsh
      simp only [List.getElem?_map, List.getElem?_eq_getElem hkQ,
        List.getElem?_eq_getElem hkP, Option.map_some, Option.some.injEq] at this
      exact this
    have hcornP : r + 1 = P.length ∨
        ∀ h : r + 1 < P.length, P[r + 1].length < (P[r]'hrP).length := by
      rcases hcornQ with h1 | h2
      · exact Or.inl (by omega)
      · refine Or.inr fun h => ?_
        have hlt := h2 (by omega)
        rw [hrow_eq_len (r + 1) (by omega) h, hrow_eq_len r hrQ hrP] at hlt
        exact hlt
    obtain ⟨P₀, p, hubP, hP₀_val, hinsP, hposP, hrelP⟩ :=
      unbumpFromRow_spec strict r P hP hrP hcornP
    obtain ⟨hQ₀_val, happQ, hshQ₀, hmemQ₀, hltQ₀⟩ :=
      popCornerRow_spec r Q hQ hrQ hcornQ hlast
    let Q₀ := popCornerRow r Q
    have hsh₀ : Q₀.map List.length = P₀.map List.length := by
      -- Both `appendAtRow r q Q₀ = Q` and `insertP strict P₀ p = P` add 1 to row `r` (or append
      -- `[1]`),
      -- and `Q.map List.length = P.map List.length`, so `Q₀.map List.length = P₀.map List.length`!
      have hshP := insertP_spec strict P₀ p hP₀_val
      rw [hinsP, hposP] at hshP
      have hrP_len : (Q[r]'hrQ).length = (P[r]'hrP).length := hrow_eq_len r hrQ hrP
      rw [hshQ₀]
      by_cases hlen1 : (Q[r]'hrQ).length ≤ 1
      · simp only [hlen1, ↓reduceIte]
        have hlen1P : (P[r]'hrP).length = 1 := by
          have := hP.left.right _ (List.mem_map_of_mem (List.getElem_mem hrP)); omega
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
          have heq_P₀ : r = P₀.length := le_antisymm hshP.right.left (not_lt.mp hge)
          have h0 := (hshP.right.right.right.left heq_P₀).left
          omega
        obtain ⟨hc_eq, hmap_P⟩ := hshP.right.right.left hr_lt_P₀
        rw [hsh, hmap_P, List.set_set, hrP_len]
        have hP₀_r : (P₀.map List.length)[r]'(by simpa using hr_lt_P₀) = (P[r]'hrP).length - 1 := by
          simp [← hc_eq]
        rw [← hP₀_r, List.set_getElem_self]
    have hN₀ : (P₀.map List.length).sum = N := by
      have hshP := insertP_spec strict P₀ p hP₀_val
      rw [hinsP] at hshP
      by_cases hlt : (insertPos strict P₀ p).fst < P₀.length
      · obtain ⟨hc_eq, hmap_eq⟩ := hshP.right.right.left hlt
        have h1 := list_sum_set_succ (P₀.map List.length) (insertPos strict P₀ p).fst
          (by simpa using hlt)
        simp only [List.getElem_map, ← hc_eq, ← hmap_eq] at h1
        omega
      · have heq : (insertPos strict P₀ p).fst = P₀.length :=
        le_antisymm hshP.right.left (not_lt.mp hlt)
        have hm := (hshP.right.right.right.left heq).right
        rw [hm, List.sum_append, List.sum_singleton] at hN
        omega
    obtain ⟨hbw₀_len, hbw₀_pw, hbw₀_fold⟩ := ih P₀ Q₀ hP₀_val hQ₀_val hsh₀ hN₀
    have hunstep : rskUninsertStep strict P Q = some ((P₀, Q₀), (q, p)) := by
      simp [rskUninsertStep, hmax, hubP, Q₀]
    have hunfold_eq : unfoldRskAux strict (N + 1) P Q =
      unfoldRskAux strict N P₀ Q₀ ++ [(q, p)] := by
      rw [unfoldRskAux, hunstep]
    have hlen_Q₀P₀ : Q₀.length = P₀.length := by
      have := congrArg List.length hsh₀; simpa using this
    have hfold_eq : foldRsk strict (unfoldRskAux strict N P₀ Q₀ ++ [(q, p)]) = (P, Q) := by
      rw [foldRsk_append_singleton, hbw₀_fold, rskInsertStep_eq strict P₀ Q₀ hlen_Q₀P₀ q p,
        hinsP, hposP, happQ]
    refine ⟨by rw [hunfold_eq, List.length_append, List.length_singleton, hbw₀_len], ?_,
      by rw [hunfold_eq]; exact hfold_eq⟩
    rw [hunfold_eq, List.pairwise_append]
    refine ⟨hbw₀_pw, by simp, fun qp₁ hqp₁ qp₂ hqp₂ => ?_⟩
    rw [List.mem_singleton] at hqp₂; subst hqp₂
    -- Show every element of `bw₀ := unfoldRskAux strict N P₀ Q₀` precedes `(q, p)` under `biwordRel
    -- strict`!
    -- Since `bw₀` is nonempty and sorted, it suffices to show the LAST element of `bw₀` precedes
    -- `(q, p)`!
    cases hN_cases : N with
    | zero =>
      have : unfoldRskAux strict N P₀ Q₀ = [] := by subst hN_cases; rfl
      rw [this] at hqp₁; simp at hqp₁
    | succ N' =>
      have hP₀_ne : P₀ ≠ [] := by
        intro h0; subst h0; simp [hN_cases] at hN₀
      have hQ₀_ne : Q₀ ≠ [] := by
        intro h0; rw [h0] at hlen_Q₀P₀; exact hP₀_ne (List.eq_nil_of_length_eq_zero hlen_Q₀P₀.symm)
      obtain ⟨r₁, q₁, hmax₁, hrQ₁, hlast₁, _, _, hcornQ₁⟩ := maxRowIdx_spec Q₀ hQ₀_val hQ₀_ne
      have hrP₁ : r₁ < P₀.length := by omega
      have hcornP₁ : r₁ + 1 = P₀.length ∨
          ∀ h : r₁ + 1 < P₀.length, P₀[r₁ + 1].length < (P₀[r₁]'hrP₁).length := by
        rcases hcornQ₁ with h1 | h2
        · exact Or.inl (by omega)
        · refine Or.inr fun h => ?_
          have hlt := h2 (by omega)
          have hl1 : (Q₀[r₁ + 1]'(by omega)).length = (P₀[r₁ + 1]'h).length := by
            have := congrArg (fun L => L[r₁ + 1]?) hsh₀
            simp only [List.getElem?_map, List.getElem?_eq_getElem (by omega : r₁ + 1 < Q₀.length),
              List.getElem?_eq_getElem h, Option.map_some, Option.some.injEq] at this; exact this
          have hl0 : (Q₀[r₁]'hrQ₁).length = (P₀[r₁]'hrP₁).length := by
            have := congrArg (fun L => L[r₁]?) hsh₀
            simp only [List.getElem?_map, List.getElem?_eq_getElem hrQ₁,
              List.getElem?_eq_getElem hrP₁, Option.map_some, Option.some.injEq] at this; exact this
          omega
      obtain ⟨P₁, p₁, hubP₁, _, _, _, _⟩ := unbumpFromRow_spec strict r₁ P₀ hP₀_val hrP₁ hcornP₁
      have hunstep₁ : rskUninsertStep strict P₀ Q₀ = some ((P₁, popCornerRow r₁ Q₀), (q₁, p₁)) := by
        simp [rskUninsertStep, hmax₁, hubP₁]
      have hbw₀_split : unfoldRskAux strict N P₀ Q₀ =
          unfoldRskAux strict N' P₁ (popCornerRow r₁ Q₀) ++ [(q₁, p₁)] := by
        rw [hN_cases, unfoldRskAux, hunstep₁]
      have hrel_last : biwordRel strict (q₁, p₁) (q, p) := by
        have hq₁_mem : q₁ ∈ Q₀[r₁]'hrQ₁ := by
          have hne_r₁ : Q₀[r₁]'hrQ₁ ≠ [] :=
            List.ne_nil_of_length_pos (hQ₀_val.left.right _ (List.mem_map_of_mem (List.getElem_mem
              _)))
          have hlv : (Q₀[r₁]'hrQ₁).getLast hne_r₁ = q₁ := by
            rw [List.getLast?_eq_some_getLast hne_r₁] at hlast₁; exact Option.some.inj hlast₁
          have hm := List.getLast_mem hne_r₁; rw [hlv] at hm; exact hm
        obtain ⟨row', hrow', hq₁_in⟩ := hmemQ₀ (Q₀[r₁]'hrQ₁) (List.getElem_mem hrQ₁) q₁ hq₁_mem
        have hq₁_le : q₁ ≤ q := hleQ row' hrow' q₁ hq₁_in
        rcases lt_or_eq_of_le hq₁_le with hlt | rfl
        · exact Or.inl hlt
        · refine Or.inr ⟨rfl, ?_⟩
          have hr_le_r₁ : r ≤ r₁ := by
            by_contra hlt_r
            have hr₁_lt : r₁ < r := not_le.mp hlt_r
            have heq_row := hltQ₀ r₁ hr₁_lt hrQ₁
            rw [heq_row] at hq₁_mem
            exact lt_irrefl q₁ (hltQ r₁ hr₁_lt q₁ hq₁_mem)
          exact hrelP r₁ hrP₁ P₁ p₁ hr_le_r₁ hubP₁
      rw [hbw₀_split] at hqp₁ hbw₀_pw
      rcases List.mem_append.mp hqp₁ with h1 | h2
      · have hrel₁ :=
        (List.pairwise_append.mp hbw₀_pw).right.right qp₁ h1 (q₁, p₁) List.mem_cons_self
        exact biwordRel_trans hrel₁ hrel_last
      · rw [List.mem_singleton] at h2; subst h2; exact hrel_last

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
        rcases (List.pairwise_cons.mp h₁).left a h with hlt | ⟨_, hlt⟩
        · exact lt_irrefl _ hlt
        · exact lt_irrefl _ hlt
      have ha_not_bs : a ∉ bs := fun h => by
        rcases (List.pairwise_cons.mp h₂).left a h with hlt | ⟨_, hlt⟩
        · exact lt_irrefl _ hlt
        · exact lt_irrefl _ hlt
      refine ih (List.pairwise_cons.mp h₁).right (List.pairwise_cons.mp h₂).right fun p => ?_
      by_cases hpa : p = a
      · subst hpa; exact ⟨fun h => absurd h ha_not_as, fun h => absurd h ha_not_bs⟩
      · have hm := hmem p
        simp only [List.mem_cons, hpa, false_or] at hm
        exact hm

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
      dsimp only [Function.comp_def]
      rw [List.count_replicate]
      have hne : (i, j') ≠ (i, j) := fun h => hj' (Prod.ext_iff.mp h).right
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i' _ hi'
    dsimp only [Function.comp_def]
    rw [List.count_flatMap, list_sum_map_finRange]
    refine Finset.sum_eq_zero fun j' _ => ?_
    dsimp only [Function.comp_def]
    rw [List.count_replicate]
    have hne : (i', j') ≠ (i, j) := fun h => hi' (Prod.ext_iff.mp h).left
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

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
  refine ⟨fun i _ => ?_, ?_⟩
  · rw [List.pairwise_flatMap]
    refine ⟨fun j _ => List.pairwise_replicate.mpr (Or.inr (Or.inr ⟨rfl, le_rfl⟩)), ?_⟩
    have hfr : (List.finRange n).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab; simp [Fin.lt_def, hab]
    exact hfr.imp fun {j₁ j₂} hj x hx y hy => by
      rw [List.mem_replicate] at hx hy
      rw [hx.right, hy.right]
      exact Or.inr ⟨rfl, le_of_lt hj⟩
  · have hfr : (List.finRange m).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab; simp [Fin.lt_def, hab]
    exact hfr.imp fun {i₁ i₂} hi x hx y hy => by
      rw [List.mem_flatMap] at hx hy
      rcases hx with ⟨j₁, _, hx⟩
      rcases hy with ⟨j₂, _, hy⟩
      rw [List.mem_replicate] at hx hy
      rw [hx.right, hy.right]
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
        · intro j _ hj; simp [beq_iff_eq, Prod.ext_iff, Ne.symm hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [beq_iff_eq, Prod.ext_iff, Ne.symm hi]
      · intro h; exact absurd (Finset.mem_univ _) h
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
      · have hp : e.symm ((e p).fst, b) = p := by
          rw [← hpb]; exact e.symm_apply_apply p
        rw [hp]; simp [hpb]
      · intro c _ hc
        have hne : p ≠ e.symm (c, b) := fun h => hc (by
          have := congrArg (fun x => (e x).fst) h
          simpa using this.symm)
        simp [beq_iff_eq, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have h0 : ∑ c : γ, (if (p == e.symm (c, b)) = true then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun c _ => by
          have hne : p ≠ e.symm (c, b) := fun h => hpb (by
            have := congrArg (fun x => (e x).snd) h
            simpa using this)
          simp [beq_iff_eq, hne]
      rw [h0]; simp [beq_iff_eq, hpb]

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
  left_inv A := by
    apply Subtype.ext; ext i j
    exact matrixBiword_count A.val i j
  right_inv bw := by
    apply Subtype.ext
    refine list_eq_of_pairwise_biwordRel_true_of_count_eq
      (matrixBiword_pairwise _) bw.property.right fun ⟨i, j⟩ => ?_
    exact matrixBiword_count _ i j

private def boolMatrixBiword {m n : ℕ} (B : Matrix (Fin m) (Fin n) Bool) : List (Fin m × Fin n) :=
  (List.finRange m).flatMap fun i =>
    (List.finRange n).filterMap fun j => if B i j then some (i, j) else none

private theorem mem_boolMatrixBiword_iff {m n : ℕ} (B : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) (j : Fin n) :
    (i, j) ∈ boolMatrixBiword B ↔ B i j = true := by
  unfold boolMatrixBiword
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
  constructor
  · rintro ⟨i', j', h⟩
    by_cases hb : B i' j' = true
    · simp only [hb, ↓reduceIte, Option.some.injEq] at h
      rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; exact hb
    · simp [hb] at h
  · intro hb
    exact ⟨i, j, by simp [hb]⟩

private theorem boolMatrixBiword_pairwise {m n : ℕ} (B : Matrix (Fin m) (Fin n) Bool) :
    (boolMatrixBiword B).Pairwise (biwordRel false) := by
  unfold boolMatrixBiword
  rw [List.pairwise_flatMap]
  have hfr_m : (List.finRange m).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]; intro a b _ _ hab; simp [Fin.lt_def, hab]
  have hfr_n : (List.finRange n).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]; intro a b _ _ hab; simp [Fin.lt_def, hab]
  refine ⟨fun i _ => ?_, ?_⟩
  · rw [List.pairwise_filterMap]
    exact hfr_n.imp fun {j₁ j₂} hj x hx y hy => by
      by_cases h1 : B i j₁ = true
      · simp only [h1, ↓reduceIte, Option.some.injEq] at hx
        by_cases h2 : B i j₂ = true
        · simp only [h2, ↓reduceIte, Option.some.injEq] at hy
          rw [← hx, ← hy]; exact Or.inr ⟨rfl, hj⟩
        · simp [h2] at hy
      · simp [h1] at hx
  · exact hfr_m.imp fun {i₁ i₂} hi x hx y hy => by
      rw [List.mem_filterMap] at hx hy
      rcases hx with ⟨j₁, _, hx⟩
      rcases hy with ⟨j₂, _, hy⟩
      by_cases h1 : B i₁ j₁ = true
      · simp only [h1, ↓reduceIte, Option.some.injEq] at hx
        by_cases h2 : B i₂ j₂ = true
        · simp only [h2, ↓reduceIte, Option.some.injEq] at hy
          rw [← hx, ← hy]; exact Or.inl hi
        · simp [h2] at hy
      · simp [h1] at hx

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
    ext ⟨i, j⟩; simp [mem_boolMatrixBiword_iff]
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
      subst hxy; rcases h with hlt | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt
    have h1 : bw.val.toFinset =
        Finset.univ.filter fun p : Fin m × Fin n => decide ((p.fst, p.snd) ∈ bw.val) = true := by
      ext ⟨i, j⟩; simp
    rw [← h1, List.toFinset_card_of_nodup hnd, bw.property.left]⟩
  left_inv B := by
    apply Subtype.ext; ext i j
    simp [mem_boolMatrixBiword_iff]
  right_inv bw := by
    apply Subtype.ext
    refine list_eq_of_pairwise_biwordRel_false_of_mem_iff
      (boolMatrixBiword_pairwise _) bw.property.right fun ⟨i, j⟩ => ?_
    rw [mem_boolMatrixBiword_iff]
    simp

theorem validTab_col_lt_of_lt {α : Type*} [LinearOrder α] {strict : Bool}
    {P : List (List α)} (hP : ValidTab strict P) {i₁ i₂ : ℕ} (hi1 : i₁ < P.length)
    (hi2 : i₂ < P.length) (hlt : i₁ < i₂) {c : ℕ} (hc1 : c < P[i₁].length)
    (hc2 : c < P[i₂].length) :
    colRel strict (P[i₁]'hi1)[c] (P[i₂]'hi2)[c] := by
  obtain ⟨d, hd⟩ : ∃ d, i₂ = i₁ + 1 + d := ⟨i₂ - i₁ - 1, by omega⟩
  induction d generalizing i₂ with
  | zero =>
    subst hd; exact hP.right.right i₁ hi1 hi2 c hc1 hc2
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
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro i c₁ c₂ hle
      have hpw := hP.right.left (P[i.val]'(by simpa using i.isLt)) (List.getElem_mem _)
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hpw c₁.val c₂.val (by simpa using c₁.isLt)
          (by simpa using c₂.isLt) hlt
    · intro i₁ i₂ c₁ c₂ hlt heq
      rcases c₁ with ⟨c₁v, hc₁⟩
      rcases c₂ with ⟨c₂v, hc₂⟩
      dsimp only at heq; subst heq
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
  rcases c₁ with ⟨i₁, j₁⟩; rcases c₂ with ⟨i₂, j₂⟩
  have hi : i₁ = i₂ := Fin.ext h1; subst hi
  exact Sigma.ext rfl (heq_of_eq (Fin.ext h2))

private def castSSYT {sh₁ sh₂ : List ℕ} {m : ℕ} (h : sh₁ = sh₂) (T : SSYT sh₁ m) : SSYT sh₂ m :=
  h ▸ T

private def ssytToListTab {n : ℕ} (lam : List ℕ) (T : ShapeCell lam → Fin n) :
    List (List (Fin n)) :=
  (List.finRange lam.length).map fun i => (List.finRange (lam.get i)).map fun c => T ⟨i, c⟩

private theorem ssytToListTab_map_length {n : ℕ} (lam : List ℕ) (T : ShapeCell lam → Fin n) :
    (ssytToListTab lam T).map List.length = lam := by
  refine List.ext_getElem (by simp [ssytToListTab]) fun i hi1 hi2 => by
    simp [ssytToListTab]

private theorem ssytToListTab_validTab {N n : ℕ} (lam : PartitionShape N) (T : SSYT lam.val n) :
    ValidTab true (ssytToListTab lam.val T.val) := by
  obtain ⟨hpw, hpos, _⟩ := mem_partitionShapes_iff.mp lam.property
  have hT := (Finset.mem_filter.mp T.property).right
  refine ⟨by rw [ssytToListTab_map_length]; exact ⟨hpw, hpos⟩, ?_, ?_⟩
  · intro row hrow
    simp only [ssytToListTab, List.mem_map, List.mem_finRange, true_and] at hrow
    rcases hrow with ⟨i, rfl⟩
    rw [List.pairwise_iff_getElem]
    intro c₁ c₂ hc1 hc2 hlt
    simp only [List.length_map, List.length_finRange] at hc1 hc2
    simp only [List.getElem_map, List.getElem_finRange]
    exact hT.left i ⟨c₁, hc1⟩ ⟨c₂, hc2⟩ (le_of_lt hlt)
  · intro i hi1 hi2 c hc1 hc2
    simp only [ssytToListTab, List.length_map, List.length_finRange] at hi1 hi2
    simp only [ssytToListTab, List.getElem_map, List.length_map, List.length_finRange] at hc1 hc2 ⊢
    have hf1 : (List.finRange lam.val.length)[i]'(by simpa using hi1) = ⟨i, hi1⟩ := by simp
    have hf2 : (List.finRange lam.val.length)[i + 1]'(by simpa using hi2) = ⟨i + 1, hi2⟩ := by simp
    have hc1' : c < lam.val.get ⟨i, hi1⟩ := by simpa [hf1] using hc1
    have hc2' : c < lam.val.get ⟨i + 1, hi2⟩ := by simpa [hf2] using hc2
    have h1 : T.val ⟨(List.finRange lam.val.length)[i]'(by simpa using hi1),
        (List.finRange (lam.val.get ((List.finRange lam.val.length)[i]'(by simpa using hi1))))[c]'
          (by simpa using hc1)⟩ = T.val ⟨⟨i, hi1⟩, ⟨c, hc1'⟩⟩ :=
      congrArg T.val (shapeCell_ext (by simp) (by simp))
    have h2 : T.val ⟨(List.finRange lam.val.length)[i + 1]'(by simpa using hi2),
        (List.finRange (lam.val.get ((List.finRange lam.val.length)[i + 1]'(by simpa using
          hi2))))[c]'
          (by simpa using hc2)⟩ = T.val ⟨⟨i + 1, hi2⟩, ⟨c, hc2'⟩⟩ :=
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
    (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun j _ => ⟨Fin.cast hlen.symm j, Finset.mem_univ _, by ext; simp⟩) fun i _ => ?_
  simp only [List.getElem_map, Fin.val_cast]
  rw [List.count_eq_countP, list_countP_eq_card_fin]
  refine Finset.card_bij
    (fun c _ => ⟨c.val, by simpa using c.isLt⟩)
    (fun c hc => by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      beq_iff_eq] at hc ⊢; exact hc)
    (fun c₁ _ c₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun c hc => ⟨⟨c.val, by simp⟩, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at hc ⊢; exact hc,
      by ext; simp⟩)

private theorem listTabToSSYT_count {n : ℕ} (P : List (List (Fin n))) (hP : ValidTab true P)
    (a : Fin n) :
    ssytCountWeight (listTabToSSYT P hP).val a = (P.map (·.count a)).sum :=
  card_shapeCell_eq_sum_count P a

private def listTabToConjSSYT {N n : ℕ} (P : List (List (Fin n))) (hP : ValidTab false P)
    (_hN : (P.map List.length).sum = N) :
    SSYT (conjShape (P.map List.length)) n :=
  ⟨fun c =>
    have hlt : c.snd.val < (conjShape (P.map List.length)).getD c.fst.val 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem c.fst.isLt,
        Option.getD_some, ← List.get_eq_getElem]
      exact c.snd.isLt
    have hex := (lt_conjShape_getD_iff hP.left.left).mp hlt
    (P[c.snd.val]'(by simpa using hex.fst))[c.fst.val]'(by simpa using hex.snd), by
    rw [rskSsytFinset, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro j i₁ i₂ hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · have h1 := (lt_conjShape_getD_iff hP.left.left).mp (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt,
            Option.getD_some, ← List.get_eq_getElem]
          exact i₁.isLt)
        have h2 := (lt_conjShape_getD_iff hP.left.left).mp (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt,
            Option.getD_some, ← List.get_eq_getElem]
          exact i₂.isLt)
        exact validTab_col_lt_of_lt hP (by simpa using h1.fst) (by simpa using h2.fst) hlt
          (by simpa using h1.snd) (by simpa using h2.snd)
    · intro j₁ j₂ i₁ i₂ hlt heq
      have h1 := (lt_conjShape_getD_iff hP.left.left).mp (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j₁.isLt,
          Option.getD_some, ← List.get_eq_getElem]
        exact i₁.isLt)
      have h2 := (lt_conjShape_getD_iff hP.left.left).mp (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j₂.isLt,
          Option.getD_some, ← List.get_eq_getElem]
        exact i₂.isLt)
      have hpw := hP.right.left (P[i₁.val]'(by simpa using h1.fst)) (List.getElem_mem _)
      have hlt_row := List.pairwise_iff_getElem.mp hpw j₁.val j₂.val
        (by simpa using h1.snd) (by simpa [← heq] using h2.snd) hlt
      rcases i₁ with ⟨i₁v, hi₁⟩
      rcases i₂ with ⟨i₂v, hi₂⟩
      dsimp only at heq; subst heq
      exact hlt_row⟩

private def conjSSYTToListTab {N n : ℕ} (lam : PartitionShape N)
    (T : SSYT (conjShape lam.val) n) : List (List (Fin n)) :=
  have hpw := (mem_partitionShapes_iff.mp lam.property).left
  (List.finRange lam.val.length).map fun i =>
    (List.finRange (lam.val.get i)).map fun (j : Fin (lam.val.get i)) =>
      have hj_lt : j.val < (conjShape lam.val).length := by
        rw [conjShape_length]
        exact lt_of_lt_of_le j.isLt (list_getElem_le_headD hpw i.isLt)
      have hi_lt : i.val < (conjShape lam.val).get ⟨j.val, hj_lt⟩ := by
        have h := (lt_conjShape_getD_iff hpw).mpr ⟨i.isLt, j.isLt⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some] at h
        rw [List.get_eq_getElem]; exact h
      T.val ⟨⟨j.val, hj_lt⟩, ⟨i.val, hi_lt⟩⟩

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
  have hcell : ∀ {i j : ℕ} (hi : i < lam.val.length), j < lam.val[i] →
      ∃ (hj' : j < (conjShape lam.val).length), i < (conjShape lam.val).get ⟨j, hj'⟩ := by
    intro i j hi hj
    have hj' : j < (conjShape lam.val).length := by
      rw [conjShape_length]; exact lt_of_lt_of_le hj (list_getElem_le_headD hpw hi)
    have hi' : i < (conjShape lam.val).get ⟨j, hj'⟩ := by
      have h := (lt_conjShape_getD_iff hpw).mpr ⟨hi, hj⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some] at h
      rw [List.get_eq_getElem]; exact h
    exact ⟨hj', hi'⟩
  have hcell_eq : ∀ {j i : ℕ} (hj : j < (conjShape lam.val).length)
      (hi : i < (conjShape lam.val).get ⟨j, hj⟩)
      (a : Fin (conjShape lam.val).length) (b : Fin ((conjShape lam.val).get a)),
      a.val = j → b.val = i → T.val ⟨a, b⟩ = T.val ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ :=
    fun _ _ _ _ ha hb => congrArg T.val (shapeCell_ext ha hb)
  refine ⟨by rw [conjSSYTToListTab_map_length]; exact ⟨hpw, hpos⟩, ?_, ?_⟩
  · intro row hrow
    simp only [conjSSYTToListTab, List.mem_map, List.mem_finRange, true_and] at hrow
    rcases hrow with ⟨i, rfl⟩
    rw [List.pairwise_iff_getElem]
    intro j₁ j₂ hj1 hj2 hlt
    simp only [List.length_map, List.length_finRange] at hj1 hj2
    simp only [List.getElem_map]
    obtain ⟨hj1', hi1'⟩ := hcell i.isLt hj1
    obtain ⟨hj2', hi2'⟩ := hcell i.isLt hj2
    dsimp only [rowRel, Bool.false_eq_true, ↓reduceIte]
    exact lt_of_eq_of_lt (hcell_eq hj1' hi1' _ _ (by simp) rfl)
      (lt_of_lt_of_eq (hT.right ⟨j₁, hj1'⟩ ⟨j₂, hj2'⟩ ⟨i.val, hi1'⟩ ⟨i.val, hi2'⟩
        (Fin.mk_lt_mk.mpr hlt) rfl) (hcell_eq hj2' hi2' _ _ (by simp) rfl).symm)
  · intro i hi1 hi2 j hj1 hj2
    simp only [conjSSYTToListTab, List.length_map, List.length_finRange] at hi1 hi2
    simp only [conjSSYTToListTab, List.getElem_map, List.length_map, List.length_finRange]
      at hj1 hj2 ⊢
    have hj1' : j < lam.val[i]'hi1 := by simpa [List.getElem_finRange] using hj1
    have hj2' : j < lam.val[i + 1]'hi2 := by simpa [List.getElem_finRange] using hj2
    obtain ⟨hj_c, hi1_c⟩ := hcell hi1 hj1'
    obtain ⟨_, hi2_c⟩ := hcell hi2 hj2'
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
          a).card := by
    refine Finset.card_bij
      (fun c _ =>
        have hlt : c.snd.val < (conjShape (P.map List.length)).getD c.fst.val 0 := by
          simp [List.getD_eq_getElem?_getD]
        have hex := (lt_conjShape_getD_iff hP.left.left).mp hlt
        ⟨⟨c.snd.val, hex.fst⟩, ⟨c.fst.val, hex.snd⟩⟩)
      (fun c hc => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        exact hc)
      (fun c₁ _ c₂ _ h => by
        have hfst : c₁.snd.val = c₂.snd.val := by
          have := congrArg (fun x : ShapeCell (P.map List.length) => x.fst.val) h; exact this
        have hsnd : c₁.fst.val = c₂.fst.val := by
          have := congrArg (fun x : ShapeCell (P.map List.length) => x.snd.val) h; exact this
        cases c₁; cases c₂
        have hj : _ = _ := Fin.ext hsnd
        subst hj
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hfst)))
      (fun c hc => by
        have hj_lt : c.snd.val < (conjShape (P.map List.length)).length := by
          rw [conjShape_length]
          exact lt_of_lt_of_le c.snd.isLt (list_getElem_le_headD hP.left.left c.fst.isLt)
        have hi_lt : c.fst.val < (conjShape (P.map List.length)).get ⟨c.snd.val, hj_lt⟩ := by
          have h := (lt_conjShape_getD_iff hP.left.left).mpr ⟨c.fst.isLt, c.snd.isLt⟩
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt,
            List.get_eq_getElem] using h
        refine ⟨⟨⟨c.snd.val, hj_lt⟩, ⟨c.fst.val, hi_lt⟩⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          exact hc
        · cases c; rfl)
  rw [hbij]
  exact card_shapeCell_eq_sum_count P a

private def listTabPairToSSYTEquiv (m n N : ℕ) :
    ValidTabPair true m n N ≃
      Σ lam : PartitionShape N, SSYT lam.val n × SSYT lam.val m where
  toFun pq :=
    let lam : PartitionShape N := ⟨pq.val.fst.map List.length,
      mem_partitionShapes_iff.mpr ⟨pq.property.left.left.left, pq.property.left.left.right,
        pq.property.right.right.right⟩⟩
    let P : SSYT lam.val n := listTabToSSYT pq.val.fst pq.property.left
    let Q₀ : SSYT (pq.val.snd.map List.length) m := listTabToSSYT pq.val.snd pq.property.right.left
    let Q : SSYT lam.val m := castSSYT pq.property.right.right.left Q₀
    ⟨lam, (P, Q)⟩
  invFun s :=
    let P := ssytToListTab s.fst.val s.snd.fst.val
    let Q := ssytToListTab s.fst.val s.snd.snd.val
    ⟨(P, Q), ssytToListTab_validTab s.fst s.snd.fst, ssytToListTab_validTab s.fst s.snd.snd,
      by rw [ssytToListTab_map_length, ssytToListTab_map_length],
      by
        rw [ssytToListTab_map_length]
        exact (mem_partitionShapes_iff.mp s.fst.property).right.right⟩
  left_inv pq := by
    apply Subtype.ext
    dsimp only
    refine Prod.ext (ssytToListTab_listTabToSSYT pq.val.fst pq.property.left) ?_
    have hsh := pq.property.right.right.left
    have hcast : ∀ (sh : List ℕ) (h : pq.val.snd.map List.length = sh)
        (Q0 : SSYT (pq.val.snd.map List.length) m),
        ssytToListTab sh (castSSYT h Q0).val =
          ssytToListTab (pq.val.snd.map List.length) Q0.val := by
      rintro _ rfl _; rfl
    rw [hcast _ hsh]
    exact ssytToListTab_listTabToSSYT pq.val.snd pq.property.right.left
  right_inv s := by
    rcases s with ⟨lam, ⟨P, Q⟩⟩
    have hshP : (ssytToListTab lam.val P.val).map List.length = lam.val :=
      ssytToListTab_map_length lam.val P.val
    have hlam : (⟨(ssytToListTab lam.val P.val).map List.length,
        mem_partitionShapes_iff.mpr ⟨(ssytToListTab_validTab lam P).left.left,
          (ssytToListTab_validTab lam P).left.right,
          by rw [hshP]; exact (mem_partitionShapes_iff.mp lam.property).right.right⟩⟩ :
          PartitionShape N) = lam := Subtype.ext hshP
    dsimp only
    refine Sigma.ext hlam ?_
    have hPQ : ∀ (lam' : PartitionShape N) (h : lam' = lam)
        (P' : SSYT lam'.val n) (Q' : SSYT lam'.val m),
        (∀ c : ShapeCell lam'.val, P'.val c =
          P.val ⟨⟨c.fst.val, (congrArg Subtype.val h) ▸ c.fst.isLt⟩,
          ⟨c.snd.val, by have := c.snd.isLt; subst h; exact this⟩⟩) →
        (∀ c : ShapeCell lam'.val, Q'.val c =
          Q.val ⟨⟨c.fst.val, (congrArg Subtype.val h) ▸ c.fst.isLt⟩,
          ⟨c.snd.val, by have := c.snd.isLt; subst h; exact this⟩⟩) →
        HEq (P', Q') (P, Q) := by
      rintro _ rfl P' Q' h1 h2
      refine heq_of_eq (Prod.ext (Subtype.ext (funext fun c => h1 c))
        (Subtype.ext (funext fun c => h2 c)))
    refine hPQ _ hlam _ _ (fun c => ?_) (fun c => ?_)
    · simp only [listTabToSSYT, ssytToListTab, List.getElem_map]
      exact congrArg P.val (shapeCell_ext (by simp) (by simp))
    · have hcast : ∀ (sh1 sh2 : List ℕ) (heq : sh1 = sh2) (T1 : SSYT sh1 m) (c : ShapeCell sh2),
          (castSSYT heq T1).val c = T1.val ⟨⟨c.fst.val, heq ▸ c.fst.isLt⟩,
            ⟨c.snd.val, by have := c.snd.isLt; subst heq; exact this⟩⟩ := by
        rintro sh1 _ rfl T1 c; rfl
      rw [hcast]
      simp only [listTabToSSYT, ssytToListTab, List.getElem_map]
      exact congrArg Q.val (shapeCell_ext (by simp) (by simp))

private def dualListTabPairToSSYTEquiv (m n N : ℕ) :
    ValidTabPair false m n N ≃
      Σ lam : PartitionShape N, SSYT (conjShape lam.val) n × SSYT lam.val m where
  toFun pq :=
    let lam : PartitionShape N := ⟨pq.val.fst.map List.length,
      mem_partitionShapes_iff.mpr ⟨pq.property.left.left.left, pq.property.left.left.right,
        pq.property.right.right.right⟩⟩
    let P : SSYT (conjShape lam.val) n :=
      listTabToConjSSYT pq.val.fst pq.property.left pq.property.right.right.right
    let Q₀ : SSYT (pq.val.snd.map List.length) m := listTabToSSYT pq.val.snd pq.property.right.left
    let Q : SSYT lam.val m := castSSYT pq.property.right.right.left Q₀
    ⟨lam, (P, Q)⟩
  invFun s :=
    let P := conjSSYTToListTab s.fst s.snd.fst
    let Q := ssytToListTab s.fst.val s.snd.snd.val
    ⟨(P, Q), conjSSYTToListTab_validTab s.fst s.snd.fst, ssytToListTab_validTab s.fst s.snd.snd,
      by rw [ssytToListTab_map_length, conjSSYTToListTab_map_length],
      by
        rw [conjSSYTToListTab_map_length]
        exact (mem_partitionShapes_iff.mp s.fst.property).right.right⟩
  left_inv pq := by
    apply Subtype.ext
    dsimp only
    refine Prod.ext ?_ ?_
    · refine List.ext_getElem (by simp [conjSSYTToListTab]) fun i hi1 hi2 => ?_
      refine List.ext_getElem (by simp [conjSSYTToListTab, List.get_eq_getElem]) fun j hj1 hj2 => ?_
      simp [conjSSYTToListTab, listTabToConjSSYT]
    · have hsh := pq.property.right.right.left
      have hcast : ∀ (sh : List ℕ) (h : pq.val.snd.map List.length = sh)
          (Q0 : SSYT (pq.val.snd.map List.length) m),
          ssytToListTab sh (castSSYT h Q0).val =
            ssytToListTab (pq.val.snd.map List.length) Q0.val := by
        rintro _ rfl _; rfl
      rw [hcast _ hsh, ssytToListTab_listTabToSSYT]
  right_inv s := by
    rcases s with ⟨lam, ⟨P, Q⟩⟩
    have hshP : (conjSSYTToListTab lam P).map List.length = lam.val :=
      conjSSYTToListTab_map_length lam P
    have hlam : (⟨(conjSSYTToListTab lam P).map List.length,
        mem_partitionShapes_iff.mpr ⟨(conjSSYTToListTab_validTab lam P).left.left,
          (conjSSYTToListTab_validTab lam P).left.right,
          by rw [hshP]; exact (mem_partitionShapes_iff.mp lam.property).right.right⟩⟩ :
          PartitionShape N) = lam := Subtype.ext hshP
    dsimp only
    refine Sigma.ext hlam ?_
    have hPQ : ∀ (lam' : PartitionShape N) (h : lam' = lam)
        (P' : SSYT (conjShape lam'.val) n) (Q' : SSYT lam'.val m),
        (∀ c : ShapeCell (conjShape lam'.val),
          P'.val c = P.val ⟨⟨c.fst.val, (congrArg Subtype.val h) ▸ c.fst.isLt⟩,
            ⟨c.snd.val, by have := c.snd.isLt; subst h; exact this⟩⟩) →
        (∀ c : ShapeCell lam'.val, Q'.val c =
          Q.val ⟨⟨c.fst.val, (congrArg Subtype.val h) ▸ c.fst.isLt⟩,
          ⟨c.snd.val, by have := c.snd.isLt; subst h; exact this⟩⟩) →
        HEq (P', Q') (P, Q) := by
      rintro _ rfl P' Q' h1 h2
      refine heq_of_eq (Prod.ext (Subtype.ext (funext fun c => h1 c))
        (Subtype.ext (funext fun c => h2 c)))
    refine hPQ _ hlam _ _ (fun c => ?_) (fun c => ?_)
    · simp only [listTabToConjSSYT, conjSSYTToListTab, List.getElem_map]
      exact congrArg P.val (shapeCell_ext (by simp) (by simp))
    · have hcast : ∀ (sh1 sh2 : List ℕ) (heq : sh1 = sh2) (T1 : SSYT sh1 m) (c : ShapeCell sh2),
          (castSSYT heq T1).val c = T1.val ⟨⟨c.fst.val, heq ▸ c.fst.isLt⟩,
            ⟨c.snd.val, by have := c.snd.isLt; subst heq; exact this⟩⟩ := by
        rintro sh1 _ rfl T1 c; rfl
      rw [hcast]
      simp only [listTabToSSYT, ssytToListTab, List.getElem_map]
      exact congrArg Q.val (shapeCell_ext (by simp) (by simp))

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
  have hpq : pq = foldRsk true (matrixBiword A.val) := rfl
  refine ⟨rfl, fun c => ⟨?_, ?_⟩⟩
  · have hi0 : c.fst.val < (pq.fst.map List.length).length := c.fst.isLt
    have hi : c.fst.val < pq.fst.length := by simpa using hi0
    have hj0 : c.snd.val < (pq.fst.map List.length)[c.fst.val]'hi0 := c.snd.isLt
    have hj : c.snd.val < pq.fst[c.fst.val].length :=
      lt_of_lt_of_eq hj0 (List.getElem_map List.length)
    rw [List.getElem?_eq_getElem hi, Option.bind_some, List.getElem?_eq_getElem hj]
    rfl
  · have hsh : pq.snd.map List.length = pq.fst.map List.length := hspec.right.right.left
    have hcast : ∀ (sh1 sh2 : List ℕ) (heq : sh1 = sh2) (T1 : SSYT sh1 m) (c : ShapeCell sh2),
        (castSSYT heq T1).val c = T1.val (castShapeCell heq.symm c) := by
      rintro sh1 _ rfl T1 c; rfl
    have hi0 : c.fst.val < (pq.fst.map List.length).length := c.fst.isLt
    have hi1 : c.fst.val < pq.fst.length := by simpa using hi0
    have hl : pq.snd.length = pq.fst.length := by
      have := congrArg List.length hsh; simpa using this
    have hi : c.fst.val < pq.snd.length := by omega
    have hj0 : c.snd.val < (pq.fst.map List.length)[c.fst.val]'hi0 := c.snd.isLt
    have hj1 : c.snd.val < pq.fst[c.fst.val].length :=
      lt_of_lt_of_eq hj0 (List.getElem_map List.length)
    have hj : c.snd.val < pq.snd[c.fst.val].length := by
      have hg := congrArg (fun L => L[c.fst.val]?) hsh
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi1,
        Option.map_some, Option.some.injEq] at hg
      omega
    rw [List.getElem?_eq_getElem hi, Option.bind_some, List.getElem?_eq_getElem hj]
    change some ((castSSYT hsh (listTabToSSYT pq.snd hspec.right.left)).val c) = some _
    congr 1
    rw [hcast _ _ hsh (listTabToSSYT pq.snd hspec.right.left) c]
    exact list_getElem_getElem_congr pq.snd _ _ _ _ (castShapeCell_fst _ c) (castShapeCell_snd _ c)

/-- Content weights of the RSK tableaux equal the column sums and row sums of `A`. -/
theorem rskMatrixEquiv_weights {m n N : ℕ}
    (A : { A : Matrix (Fin m) (Fin n) ℕ // ∑ i : Fin m, ∑ j : Fin n, A i j = N }) :
    let ⟨_, (P, Q)⟩ := rskMatrixEquiv m n N A
    (∀ j : Fin n, ssytCountWeight P.val j =
      ∑ i : Fin m, A.val i j) ∧
    (∀ i : Fin m, ssytCountWeight Q.val i =
      ∑ j : Fin n, A.val i j) := by
  dsimp only
  have hspec := foldRsk_spec true (matrixBiword A.val) (matrixBiword_pairwise A.val)
  let pq := foldRsk true (matrixBiword A.val)
  refine ⟨fun j => ?_, fun i => ?_⟩
  · change ssytCountWeight (listTabToSSYT pq.fst hspec.left).val j = _
    rw [listTabToSSYT_count, hspec.right.right.right.right.left j, matrixBiword_map_snd_count]
  · have hsh : pq.snd.map List.length = pq.fst.map List.length := hspec.right.right.left
    have hcast_wt : ∀ (sh1 sh2 : List ℕ) (heq : sh1 = sh2) (T1 : SSYT sh1 m),
        ssytCountWeight (castSSYT heq T1).val i = ssytCountWeight T1.val i := by
      rintro sh1 _ rfl T1; rfl
    change ssytCountWeight (castSSYT hsh (listTabToSSYT pq.snd hspec.right.left)).val i = _
    rw [hcast_wt, listTabToSSYT_count, hspec.right.right.right.right.right.left i,
      matrixBiword_map_fst_count]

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
    dsimp only
    have hsum : ∑ i : Fin m, ∑ j : Fin n, A.val i j = ∑ i : Fin m, rowWt i :=
      Finset.sum_congr rfl fun i _ => A.property.left i
    have hinv := congrArg Subtype.val ((rskMatrixEquiv m n (∑ i : Fin m, rowWt i)).symm_apply_apply
      ⟨A.val, hsum⟩)
    cases hres : rskMatrixEquiv m n (∑ i : Fin m, rowWt i) ⟨A.val, hsum⟩ with
    | mk lam pq =>
      cases pq with
      | mk P Q =>
        dsimp only
        rw [hres] at hinv
        exact hinv
  right_inv s := by
    rcases s with ⟨lam, ⟨⟨P, hP⟩, ⟨Q, hQ⟩⟩⟩
    dsimp only
    let A := (rskMatrixEquiv m n (∑ i : Fin m, rowWt i)).symm ⟨lam, (P, Q)⟩
    have hback : rskMatrixEquiv m n (∑ i : Fin m, rowWt i) ⟨A.val, A.property⟩ = ⟨lam, (P, Q)⟩ :=
      (rskMatrixEquiv m n (∑ i : Fin m, rowWt i)).apply_symm_apply ⟨lam, (P, Q)⟩
    have hfst : (rskMatrixEquiv m n (∑ i : Fin m, rowWt i) ⟨A.val, A.property⟩).fst = lam :=
      congrArg Sigma.fst hback
    refine Sigma.ext hfst ?_
    have hpack : ∀ (x y : Σ lam : PartitionShape (∑ i : Fin m, rowWt i),
          SSYT lam.val n × SSYT lam.val m)
        (hxy : x = y) (hxP : ssytCountWeight x.snd.fst.val = colWt)
        (hxQ : ssytCountWeight x.snd.snd.val = rowWt)
        (hyP : ssytCountWeight y.snd.fst.val = colWt)
        (hyQ : ssytCountWeight y.snd.snd.val = rowWt),
        HEq ((⟨x.snd.fst, hxP⟩ : { P : SSYT x.fst.val n // ssytCountWeight P.val = colWt }),
             (⟨x.snd.snd, hxQ⟩ : { Q : SSYT x.fst.val m // ssytCountWeight Q.val = rowWt }))
            ((⟨y.snd.fst, hyP⟩ : { P : SSYT y.fst.val n // ssytCountWeight P.val = colWt }),
             (⟨y.snd.snd, hyQ⟩ : { Q : SSYT y.fst.val m // ssytCountWeight Q.val = rowWt })) := by
      rintro _ _ rfl _ _ _ _; rfl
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
  dsimp only
  have hspec := foldRsk_spec false (boolMatrixBiword B.val) (boolMatrixBiword_pairwise B.val)
  let pq := foldRsk false (boolMatrixBiword B.val)
  have hsum : (pq.fst.map List.length).sum = N :=
    hspec.right.right.right.left.trans ((boolMatrixBiword_length B.val).trans B.property)
  refine ⟨fun j => ?_, fun i => ?_⟩
  · change ssytCountWeight (listTabToConjSSYT pq.fst hspec.left hsum).val j = _
    rw [listTabToConjSSYT_count, hspec.right.right.right.right.left j,
      boolMatrixBiword_map_snd_count]
  · have hsh : pq.snd.map List.length = pq.fst.map List.length := hspec.right.right.left
    have hcast_wt : ∀ (sh1 sh2 : List ℕ) (heq : sh1 = sh2) (T1 : SSYT sh1 m),
        ssytCountWeight (castSSYT heq T1).val i = ssytCountWeight T1.val i := by
      rintro sh1 _ rfl T1; rfl
    change ssytCountWeight (castSSYT hsh (listTabToSSYT pq.snd hspec.right.left)).val i = _
    rw [hcast_wt, listTabToSSYT_count, hspec.right.right.right.right.right.left i,
      boolMatrixBiword_map_fst_count]

section PermRskHelpers

private def permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℕ :=
  fun i j => if σ i = j then 1 else 0

private theorem permMatrix_rowSum {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ∑ j : Fin n, permMatrix σ i j = 1 := by
  rw [Finset.sum_eq_single (σ i)]
  · simp [permMatrix]
  · intro j _ hj; simp [permMatrix, Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem permMatrix_colSum {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    ∑ i : Fin n, permMatrix σ i j = 1 := by
  rw [Finset.sum_eq_single (σ⁻¹ j)]
  · simp [permMatrix]
  · intro i _ hi
    have hne : σ i ≠ j := fun h => hi (by rw [← h]; exact (Equiv.symm_apply_apply σ i).symm)
    simp [permMatrix, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private def permToContingencyEquiv (n : ℕ) :
    Equiv.Perm (Fin n) ≃
      { A : Matrix (Fin n) (Fin n) ℕ //
          (∀ i : Fin n, ∑ j : Fin n, A i j = 1) ∧
          (∀ j : Fin n, ∑ i : Fin n, A i j = 1) } where
  toFun σ := ⟨permMatrix σ, permMatrix_rowSum σ, permMatrix_colSum σ⟩
  invFun A :=
    have hex_j : ∀ i : Fin n, ∃ j : Fin n, A.val i j = 1 := fun i => by
      have hs := A.property.left i
      by_contra hnone; push Not at hnone
      have h0 : ∀ j : Fin n, A.val i j = 0 := fun j => by
        have hle : A.val i j ≤ ∑ k : Fin n, A.val i k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        have hne := hnone j; omega
      have : ∑ j : Fin n, A.val i j = 0 := Finset.sum_eq_zero fun j _ => h0 j
      omega
    have huniq_j : ∀ i j₁ j₂ : Fin n, A.val i j₁ = 1 → A.val i j₂ = 1 → j₁ = j₂ :=
      fun i j₁ j₂ h1 h2 => by
      by_contra hne
      have hs := A.property.left i
      have hle : A.val i j₁ + A.val i j₂ ≤ ∑ j : Fin n, A.val i j := by
        rw [← Finset.sum_pair (f := fun j => A.val i j) hne]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ =>
          Nat.zero_le _)
      omega
    have hex_i : ∀ j : Fin n, ∃ i : Fin n, A.val i j = 1 := fun j => by
      have hs := A.property.right j
      by_contra hnone; push Not at hnone
      have h0 : ∀ i : Fin n, A.val i j = 0 := fun i => by
        have hle : A.val i j ≤ ∑ k : Fin n, A.val k j :=
          Finset.single_le_sum (f := fun k => A.val k j) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ i)
        have hne := hnone i; omega
      have : ∑ i : Fin n, A.val i j = 0 := Finset.sum_eq_zero fun i _ => h0 i
      omega
    have huniq_i : ∀ j i₁ i₂ : Fin n, A.val i₁ j = 1 → A.val i₂ j = 1 → i₁ = i₂ :=
      fun j i₁ i₂ h1 h2 => by
      by_contra hne
      have hs := A.property.right j
      have hle : A.val i₁ j + A.val i₂ j ≤ ∑ i : Fin n, A.val i j := by
        rw [← Finset.sum_pair (f := fun i => A.val i j) hne]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ =>
          Nat.zero_le _)
      omega
    let f : Fin n → Fin n := fun i =>
      ((List.finRange n).find? (fun j => decide (A.val i j = 1))).getD i
    let g : Fin n → Fin n := fun j =>
      ((List.finRange n).find? (fun i => decide (A.val i j = 1))).getD j
    have hf : ∀ i, A.val i (f i) = 1 := fun i => by
      obtain ⟨j, hj⟩ := hex_j i
      cases hfind : (List.finRange n).find? (fun j' => decide (A.val i j' = 1)) with
      | none =>
        have := List.find?_eq_none.mp hfind j (List.mem_finRange j)
        simp [hj] at this
      | some j' =>
        have := List.find?_some hfind
        simpa [f, hfind] using this
    have hg : ∀ j, A.val (g j) j = 1 := fun j => by
      obtain ⟨i, hi⟩ := hex_i j
      cases hfind : (List.finRange n).find? (fun i' => decide (A.val i' j = 1)) with
      | none =>
        have := List.find?_eq_none.mp hfind i (List.mem_finRange i)
        simp [hi] at this
      | some i' =>
        have := List.find?_some hfind
        simpa [g, hfind] using this
    ⟨f, g, fun i => huniq_i (f i) (g (f i)) i (hg (f i)) (hf i),
      fun j => huniq_j (g j) (f (g j)) j (hf (g j)) (hg j)⟩
  left_inv σ := by
    ext i
    dsimp only
    have hfind : (List.finRange n).find? (fun j => decide (permMatrix σ i j = 1)) = some (σ i) := by
      cases h : (List.finRange n).find? (fun j => decide (permMatrix σ i j = 1)) with
      | none =>
        have := List.find?_eq_none.mp h (σ i) (List.mem_finRange _)
        simp [permMatrix] at this
      | some j' =>
        have hj' := List.find?_some h
        by_cases heq : σ i = j'
        · rw [heq]
        · simp [permMatrix, heq] at hj'
    simp [hfind]
  right_inv A := by
    apply Subtype.ext; ext i j
    dsimp only [permMatrix]
    have hex_j : ∃ j' : Fin n, A.val i j' = 1 := by
      have hs := A.property.left i
      by_contra hnone; push Not at hnone
      have h0 : ∀ j' : Fin n, A.val i j' = 0 := fun j' => by
        have hle : A.val i j' ≤ ∑ k : Fin n, A.val i k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j')
        have hne := hnone j'; omega
      have : ∑ j' : Fin n, A.val i j' = 0 := Finset.sum_eq_zero fun j' _ => h0 j'
      omega
    obtain ⟨j₀, hj₀⟩ := hex_j
    have hfind_eq : ((List.finRange n).find? (fun j' => decide (A.val i j' = 1))).getD i = j₀ := by
      cases h : (List.finRange n).find? (fun j' => decide (A.val i j' = 1)) with
      | none =>
        have := List.find?_eq_none.mp h j₀ (List.mem_finRange _)
        simp [hj₀] at this
      | some j' =>
        have hj' : A.val i j' = 1 := by simpa using List.find?_some h
        by_contra hne
        simp only [Option.getD_some] at hne
        have hs := A.property.left i
        have hle : A.val i j' + A.val i j₀ ≤ ∑ k : Fin n, A.val i k := by
          rw [← Finset.sum_pair (f := fun k => A.val i k) hne]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => Nat.zero_le _)
        omega
    dsimp only [Equiv.coe_fn_mk]
    simp only [hfind_eq]
    by_cases h : j₀ = j
    · subst h; simp [hj₀]
    · simp only [h, ↓reduceIte]
      have hs := A.property.left i
      have hle : A.val i j₀ + A.val i j ≤ ∑ k : Fin n, A.val i k := by
        rw [← Finset.sum_pair (f := fun k => A.val i k) h]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => Nat.zero_le _)
      omega

private def ssytOneWeightEquivSYT {n : ℕ} (lam : PartitionShape n) :
    { T : SSYT lam.val n // ssytCountWeight T.val = fun _ => 1 } ≃ SYT lam.val :=
  let hsum : lam.val.sum = n := (mem_partitionShapes_iff.mp lam.property).right.right
  { toFun := fun ⟨T, hwt⟩ =>
      ⟨fun c => Fin.cast hsum.symm (T.val c), by
        rw [sytFinset, Finset.mem_filter]
        have hT := (Finset.mem_filter.mp T.property).right
        have hinj : Function.Injective T.val := fun c₁ c₂ heq => by
          have hc1 : (Finset.univ.filter fun c : ShapeCell lam.val => T.val c = T.val c₁).card =
            1 :=
            congrFun hwt (T.val c₁)
          rw [Finset.card_eq_one] at hc1
          obtain ⟨c₀, hc₀⟩ := hc1
          have h1 : c₁ = c₀ :=
            Finset.mem_singleton.mp (hc₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
          have h2 : c₂ = c₀ :=
            Finset.mem_singleton.mp (hc₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩)
          exact h1.trans h2.symm
        have hsurj : Function.Surjective T.val := fun k => by
          have hc1 : (Finset.univ.filter fun c : ShapeCell lam.val => T.val c = k).card = 1 :=
            congrFun hwt k
          obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [hc1]; exact Nat.zero_lt_one)
          exact ⟨c, (Finset.mem_filter.mp hc).right⟩
        refine ⟨Finset.mem_univ _, ⟨fun c₁ c₂ h => hinj (by
            have := congrArg Fin.val h; exact Fin.ext (by simpa using this)),
          fun k => by
            obtain ⟨c, hc⟩ := hsurj (Fin.cast hsum k)
            exact ⟨c, Fin.ext (by simpa using congrArg Fin.val hc)⟩⟩,
          fun i c₁ c₂ hlt => by
            have hle : (T.val ⟨i, c₁⟩).val ≤ (T.val ⟨i, c₂⟩).val := hT.left i c₁ c₂ (le_of_lt hlt)
            have hne : (T.val ⟨i, c₁⟩).val ≠ (T.val ⟨i, c₂⟩).val := fun h => by
              have := hinj (Fin.ext h); cases this; exact lt_irrefl _ hlt
            exact Fin.lt_def.mpr (lt_of_le_of_ne hle hne),
          fun i₁ i₂ c₁ c₂ hlt heq => hT.right i₁ i₂ c₁ c₂ hlt heq⟩⟩
    invFun := fun T =>
      have hT := (Finset.mem_filter.mp T.property).right
      ⟨⟨fun c => Fin.cast hsum (T.val c), by
        rw [rskSsytFinset, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun i c₁ c₂ hle => ?_, fun i₁ i₂ c₁ c₂ hlt heq => ?_⟩
        · rcases eq_or_lt_of_le hle with rfl | hlt
          · exact le_rfl
          · exact le_of_lt (hT.right.left i c₁ c₂ hlt)
        · exact hT.right.right i₁ i₂ c₁ c₂ hlt heq⟩,
        funext fun a => by
          unfold ssytCountWeight
          obtain ⟨c₀, hc₀⟩ := hT.left.surjective (Fin.cast hsum.symm a)
          have hfilt : (Finset.univ.filter fun c : ShapeCell lam.val =>
              Fin.cast hsum (T.val c) = a) = {c₀} := by
            ext c
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro h
              exact hT.left.injective (hc₀ ▸ Fin.ext (by simpa using congrArg Fin.val h))
            · rintro rfl; exact Fin.ext (by simpa using congrArg Fin.val hc₀)
          rw [hfilt, Finset.card_singleton]⟩
    left_inv := fun ⟨⟨T, _⟩, _⟩ => by apply Subtype.ext; apply Subtype.ext; funext c; ext; simp
    right_inv := fun ⟨T, _⟩ => by apply Subtype.ext; funext c; ext; simp }

private def sigmaSSYTOneWeightToSYT {m n : ℕ} (hm : m = n) :
    (Σ lam : PartitionShape m,
        { P : SSYT lam.val n // ssytCountWeight P.val = fun _ => 1 } ×
        { Q : SSYT lam.val n // ssytCountWeight Q.val = fun _ => 1 }) ≃
      Σ lam : PartitionShape n, SYT lam.val × SYT lam.val := by
  subst hm
  exact Equiv.sigmaCongrRight fun lam =>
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
    apply le_antisymm
    · refine Finset.sup_le fun l _ => ?_
      exact Finset.le_sup (f := fun l =>
        if hl : l < bw.length then
          if bw[l].snd ≤ bw[k].snd then shadowClass bw (l + 1) else 0
        else 0) l.property
    · refine Finset.sup_le fun l hl => ?_
      exact Finset.le_sup (f := fun l : { x // x ∈ Finset.range k } =>
        if hl : l.val < bw.length then
          if bw[l.val].snd ≤ bw[k].snd then shadowClass bw (l.val + 1) else 0
        else 0) (Finset.mem_attach _ ⟨l, hl⟩)
  · rfl

private theorem shadowClass_pos {m n : ℕ} (bw : List (Fin m × Fin n)) {k : ℕ}
    (hk : k < bw.length) : 1 ≤ shadowClass bw (k + 1) := by
  rw [shadowClass_unfold]; simp only [hk, ↓reduceDIte]; omega

private theorem shadowClass_gt_of_lt_le {m n : ℕ} (bw : List (Fin m × Fin n)) {l k : ℕ}
    (hlk : l < k) (hk : k < bw.length) (hle : (bw[l]'(lt_trans hlk hk)).snd ≤ bw[k].snd) :
    shadowClass bw (l + 1) < shadowClass bw (k + 1) := by
  rw [shadowClass_unfold bw k]; simp only [hk, ↓reduceDIte]
  have hl_mem : l ∈ Finset.range k := Finset.mem_range.mpr hlk
  have hle_sup := Finset.le_sup (f := fun l =>
    if hl : l < bw.length then
      if bw[l].snd ≤ bw[k].snd then shadowClass bw (l + 1) else 0
    else 0) hl_mem
  have hl : l < bw.length := lt_trans hlk hk
  simp only [hl, ↓reduceDIte, hle, ↓reduceIte] at hle_sup
  omega

private theorem shadowClass_eq_succ_iff {m n : ℕ} (bw : List (Fin m × Fin n)) {k c : ℕ}
    (hk : k < bw.length) :
    shadowClass bw (k + 1) = c + 1 ↔
      (∀ l (hlk : l < k), (bw[l]'(lt_trans hlk hk)).snd ≤ bw[k].snd →
        shadowClass bw (l + 1) ≤ c) ∧
      (c = 0 ∨ ∃ l, ∃ hlk : l < k,
        (bw[l]'(lt_trans hlk hk)).snd ≤ bw[k].snd ∧ shadowClass bw (l + 1) = c) := by
  rw [shadowClass_unfold bw k]; simp only [hk, ↓reduceDIte]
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
      have hl : l < bw.length := lt_trans hlk hk
      simp only [f, hl, ↓reduceDIte, hle, ↓reduceIte] at hle_sup
      exact hle_sup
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
        have hl : l < bw.length := lt_trans hlk hk
        rw [hsup] at hl_max
        simp only [f, hl, ↓reduceDIte] at hl_max
        split_ifs at hl_max with hle
        · exact ⟨l, hlk, hle, hl_max.symm⟩
        · exact absurd hl_max hc0
  · rintro ⟨hall, hzero | ⟨l, hlk, hle, hcl⟩⟩
    · subst hzero
      refine le_antisymm ?_ (Nat.zero_le _)
      refine Finset.sup_le fun l hl_mem => ?_
      have hlk : l < k := Finset.mem_range.mp hl_mem
      have hl : l < bw.length := lt_trans hlk hk
      simp only [f, hl, ↓reduceDIte]
      split_ifs with hle
      · exact hall l hlk hle
      · exact le_rfl
    · refine le_antisymm ?_ ?_
      · refine Finset.sup_le fun l' hl'_mem => ?_
        have hlk' : l' < k := Finset.mem_range.mp hl'_mem
        have hl' : l' < bw.length := lt_trans hlk' hk
        simp only [f, hl', ↓reduceDIte]
        split_ifs with hle'
        · exact hall l' hlk' hle'
        · exact Nat.zero_le _
      · have hle_sup := Finset.le_sup (f := f) (Finset.mem_range.mpr hlk)
        have hl : l < bw.length := lt_trans hlk hk
        simp only [f, hl, ↓reduceDIte, hle, ↓reduceIte, hcl] at hle_sup
        exact hle_sup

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
      have htake : bw.take (k + 1) = bw.take k ++ [bw[k]'hk'] :=
        List.take_succ_eq_append_getElem hk'
      rw [htake, rowPass_append_singleton]
      dsimp only
      set st := rowPass (bw.take k)
      set p := bw[k]'hk'
      have hck_pos : 1 ≤ shadowClass bw (k + 1) := shadowClass_pos bw hk'
      obtain ⟨c₀, hc₀⟩ : ∃ c₀, shadowClass bw (k + 1) = c₀ + 1 :=
        ⟨shadowClass bw (k + 1) - 1, by omega⟩
      have hck_iff := (shadowClass_eq_succ_iff bw hk').mp hc₀
      have hcol_ge : ∀ c (hc : c < st.fst.length), c < c₀ → st.fst[c]'hc ≤ p.snd := by
        intro c hc hlt
        have hc0_pos : c₀ ≠ 0 := by omega
        obtain ⟨l, hlk, hle_lp, hcl⟩ := hck_iff.right.resolve_left hc0_pos
        have hc0_lt : c₀ - 1 < st.fst.length := by
          rw [hlen_sup]
          have := Finset.le_sup (f := fun t => shadowClass bw (t + 1)) (Finset.mem_range.mpr hlk)
          omega
        obtain ⟨hne0, hmax0, _⟩ := hcells (c₀ - 1) hc0_lt (by omega)
        have hl_mem : l ∈ shadowSet bw k (c₀ - 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlk, by omega⟩
        have hl_le_max : l ≤ (shadowSet bw k (c₀ - 1)).max' hne0 := Finset.le_max' _ l hl_mem
        have hmax_le_l : (bw[(shadowSet bw k (c₀ - 1)).max' hne0]'(by
            exact lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp
              (Finset.max'_mem _ hne0)).left) (le_of_lt hk'))).snd ≤
                (bw[l]'(lt_trans hlk hk')).snd := by
          rcases eq_or_lt_of_le hl_le_max with heq | hlt_m
          · simp [heq]
          · exact le_of_lt (shadowSet_strict_order hbw (le_of_lt hk') hl_mem
              (Finset.max'_mem _ hne0) hlt_m).right
        have hc_le_c0 : st.fst[c]'hc ≤ st.fst[c₀ - 1]'hc0_lt := by
          rcases eq_or_lt_of_le (by omega : c ≤ c₀ - 1) with rfl | hlt_c
          · exact le_rfl
          · exact List.pairwise_iff_getElem.mp hpw c (c₀ - 1) hc hc0_lt hlt_c
        exact hc_le_c0.trans (hmax0 ▸ hmax_le_l.trans hle_lp)
      have hcol_gt : ∀ hc : c₀ < st.fst.length, p.snd < st.fst[c₀]'hc := by
        intro hc
        obtain ⟨hne, hmax, _⟩ := hcells c₀ hc (by omega)
        by_contra hle
        have hm := Finset.max'_mem _ hne
        have hlk : (shadowSet bw k c₀).max' hne < k :=
          Finset.mem_range.mp (Finset.mem_filter.mp hm).left
        have hcl : shadowClass bw ((shadowSet bw k c₀).max' hne + 1) = c₀ + 1 :=
          (Finset.mem_filter.mp hm).right
        have hbound := hck_iff.left _ hlk (hmax ▸ not_lt.mp hle)
        omega
      have hspec_bm := bumpRow_spec true p.snd st.fst hpw
      have hbm_idx : bumpIdx true p.snd st.fst = c₀ := by
        have hnot_lt : bumpIdx true p.snd st.fst < c₀ →
            bumpIdx true p.snd st.fst < st.fst.length → False := by
          intro hlt1 hlt_len
          cases hbm : bumpRow true p.snd st.fst with
          | mk r' out =>
            rw [hbm] at hspec_bm; dsimp only at hspec_bm
            cases out with
            | none => have := hspec_bm.right.right.right.left; omega
            | some y =>
              obtain ⟨pre, suf, heq, _, hplen, hpy, _, _⟩ := hspec_bm.right.right
              have hy : st.fst[bumpIdx true p.snd st.fst]'hlt_len = y :=
                list_getElem_split_eq heq hlt_len hplen.symm
              exact not_lt_of_ge (hcol_ge _ hlt_len hlt1) (hy ▸ hpy)
        by_cases hlt : c₀ < st.fst.length
        · have hle1 : bumpIdx true p.snd st.fst ≤ c₀ := bumpIdx_le_of_colRel hlt (hcol_gt hlt)
          by_contra hne
          have hlt1 : bumpIdx true p.snd st.fst < c₀ := lt_of_le_of_ne hle1 hne
          exact hnot_lt hlt1 (lt_trans hlt1 hlt)
        · have hge : st.fst.length ≤ c₀ := not_lt.mp hlt
          have hle_c0 : c₀ ≤ st.fst.length := by
            by_cases hc0 : c₀ = 0
            · omega
            · obtain ⟨l, hlk, _, hcl⟩ := hck_iff.right.resolve_left hc0
              rw [hlen_sup]
              have := Finset.le_sup (f :=
                fun t => shadowClass bw (t + 1)) (Finset.mem_range.mpr hlk)
              omega
          have heq_len : c₀ = st.fst.length := le_antisymm hle_c0 hge
          have hle1 := bumpIdx_le_length true p.snd st.fst
          by_contra hne
          exact hnot_lt (by omega) (by omega)
      have hsup_succ : (Finset.range (k + 1)).sup (fun l => shadowClass bw (l + 1)) =
          max st.fst.length (c₀ + 1) := by
        rw [Finset.range_add_one, Finset.sup_insert, ← hlen_sup, hc₀, max_comm]
      have hset_succ : ∀ c, shadowSet bw (k + 1) c =
          if c = c₀ then insert k (shadowSet bw k c) else shadowSet bw k c := by
        intro c; ext l
        split_ifs with hcc
        · subst hcc
          simp only [shadowSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hlt, hcl⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | rfl
            · exact Or.inr ⟨h1, hcl⟩
            · exact Or.inl rfl
          · rintro (hl_eq | ⟨h1, hcl⟩)
            · subst hl_eq; exact ⟨Nat.lt_succ_self _, hc₀⟩
            · exact ⟨Nat.lt_succ_of_lt h1, hcl⟩
        · simp only [shadowSet, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hlt, hcl⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | rfl
            · exact ⟨h1, hcl⟩
            · exact absurd (by omega : c = c₀) hcc
          · rintro ⟨h1, hcl⟩; exact ⟨Nat.lt_succ_of_lt h1, hcl⟩
      have hpred_k : shadowPred bw k =
          if h : (shadowSet bw k c₀).Nonempty then some ((shadowSet bw k c₀).max' h) else none := by
        unfold shadowPred shadowSet
        have hset : ((Finset.range k).filter fun l' =>
            shadowClass bw (l' + 1) = shadowClass bw (k + 1)) =
          ((Finset.range k).filter fun l' => shadowClass bw (l' + 1) = c₀ + 1) := by
          congr 1; ext l'; rw [hc₀]
        simp only [hset]
      cases hbm : bumpRow true p.snd st.fst with
      | mk r0' out =>
        rw [hbm] at hspec_bm; dsimp only at hspec_bm
        cases out with
        | none =>
          obtain ⟨hr0'_eq, hidx_eq, _⟩ := hspec_bm.right.right
          have hc0_eq : c₀ = st.fst.length := hbm_idx.symm.trans hidx_eq
          have hsh_emp : shadowSet bw k c₀ = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro l hl
            have hlk := Finset.mem_range.mp (Finset.mem_filter.mp hl).left
            have hcl := (Finset.mem_filter.mp hl).right
            have hle := Finset.le_sup (f :=
              fun t => shadowClass bw (t + 1)) (Finset.mem_range.mpr hlk)
            omega
          have hpred_none : shadowPred bw k = none := by
            rw [hpred_k, hsh_emp]; simp
          refine ⟨hspec_bm.left, by simp [hr0'_eq, hlen_eq],
            by rw [hsup_succ, hr0'_eq, List.length_append, List.length_singleton, hc0_eq]; omega,
            ?_, hbw'_pw, ?_⟩
          · intro c hc1 hc2
            have hc_le : c ≤ c₀ := by
              rw [hr0'_eq, List.length_append, List.length_singleton] at hc1; omega
            rcases eq_or_lt_of_le hc_le with rfl | hclt
            · have hs_sing : shadowSet bw (k + 1) c = {k} := by
                rw [hset_succ, ite_eq_left rfl, hsh_emp]; simp
              have hne_s : (shadowSet bw (k + 1) c).Nonempty := by
                rw [hs_sing]; exact Finset.singleton_nonempty k
              have hmax_s : (shadowSet bw (k + 1) c).max' hne_s = k := by
                apply le_antisymm
                · refine Finset.max'_le _ _ _ fun x hx => ?_
                  rw [hs_sing, Finset.mem_singleton] at hx; exact le_of_eq hx
                · exact Finset.le_max' _ _ (by rw [hs_sing]; exact Finset.mem_singleton_self k)
              have hmin_s : (shadowSet bw (k + 1) c).min' hne_s = k := by
                apply le_antisymm
                · exact Finset.min'_le _ _ (by rw [hs_sing]; exact Finset.mem_singleton_self k)
                · refine Finset.le_min' _ _ _ fun x hx => ?_
                  rw [hs_sing, Finset.mem_singleton] at hx; exact le_of_eq hx.symm
              have hbw_idx : ∀ a b (ha : a < bw.length) (hb : b < bw.length),
                  a = b → bw[a]'ha = bw[b]'hb := by rintro a _ ha _ rfl; rfl
              refine ⟨hne_s, ?_, ?_⟩
              · have hlhs : r0'[c]'hc1 = p.snd := by
                  simp only [hr0'_eq, hc0_eq,
                    List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
                rw [hlhs]
                exact congrArg Prod.snd (hbw_idx _ _ _ _ hmax_s.symm)
              · have hlhs : (st.snd.fst ++ [p.fst])[c]'hc2 = p.fst := by
                  simp only [hlen_eq.symm ▸ hc0_eq,
                    List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
                rw [hlhs]
                exact congrArg Prod.fst (hbw_idx _ _ _ _ hmin_s.symm)
            · have hc_old : c < st.fst.length := by omega
              obtain ⟨hne, hmax, hmin⟩ := hcells c hc_old (by omega)
              have hs_eq : shadowSet bw (k + 1) c = shadowSet bw k c := by
                rw [hset_succ, ite_eq_right (ne_of_lt hclt)]
              refine ⟨hs_eq ▸ hne, ?_, ?_⟩
              · simp only [hs_eq, hr0'_eq, List.getElem_append_left hc_old]; exact hmax
              · simp only [hs_eq, List.getElem_append_left (by omega : c < st.snd.fst.length)]
                exact hmin
          · intro q
            rw [hbw'_cnt q]
            congr 1; ext l
            simp only [Finset.mem_filter, Finset.mem_range]
            constructor
            · rintro ⟨hlt, rest⟩; exact ⟨Nat.lt_succ_of_lt hlt, rest⟩
            · rintro ⟨hlt, hl, l', hl', hp, hf, hs⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | rfl
              · exact ⟨h1, hl, l', hl', hp, hf, hs⟩
              · rw [hpred_none] at hp; cases hp
        | some p' =>
          dsimp only
          obtain ⟨pre, suf, hst_eq, hr0'_eq, hplen, hpp', _, _⟩ := hspec_bm.right.right
          have hr0'_len : r0'.length = st.fst.length := by simp [hst_eq, hr0'_eq]
          have hc0_lt : c₀ < st.fst.length := by rw [← hbm_idx, ← hplen, hst_eq]; simp
          obtain ⟨hne0, hmax0, hmin0⟩ := hcells c₀ hc0_lt (by omega)
          let l₀ := (shadowSet bw k c₀).max' hne0
          have hl₀_mem := Finset.max'_mem _ hne0
          have hl₀_lt : l₀ < k := Finset.mem_range.mp (Finset.mem_filter.mp hl₀_mem).left
          have hp'_eq : p' = (bw[l₀]'(lt_trans hl₀_lt hk')).snd := by
            have h1 : st.fst[c₀]'hc0_lt = p' :=
              list_getElem_split_eq hst_eq hc0_lt (hplen.trans hbm_idx).symm
            rw [← h1]; exact hmax0
          have hpred_some : shadowPred bw k = some l₀ := by
            rw [hpred_k]; simp [hne0, l₀]
          refine ⟨hspec_bm.left, by omega, by rw [hsup_succ, hr0'_len]; omega, ?_, ?_, ?_⟩
          · intro c hc1 hc2
            have hc_old : c < st.fst.length := by omega
            by_cases hcc : c = c₀
            · subst hcc
              have hs_eq : shadowSet bw (k + 1) c = insert k (shadowSet bw k c) := by
                rw [hset_succ, ite_eq_left rfl]
              have hne' : (shadowSet bw (k + 1) c).Nonempty := ⟨k, by rw [hs_eq]; simp⟩
              have hmax' : (shadowSet bw (k + 1) c).max' hne' = k := by
                apply le_antisymm
                · refine Finset.max'_le _ _ _ fun l hl => ?_
                  have := Finset.mem_range.mp (Finset.mem_filter.mp hl).left; omega
                · exact Finset.le_max' _ k (by rw [hs_eq]; simp)
              have hmin' : (shadowSet bw (k + 1) c).min' hne' = (shadowSet bw k c).min' hne0 := by
                have hmin_lt : (shadowSet bw k c).min' hne0 < k :=
                  Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem _ hne0)).left
                apply le_antisymm
                · exact Finset.min'_le _ _
                    (by rw [hs_eq]; exact Finset.mem_insert_of_mem (Finset.min'_mem _ hne0))
                · refine Finset.le_min' _ _ _ fun l hl => ?_
                  rw [hs_eq, Finset.mem_insert] at hl
                  rcases hl with rfl | hl'
                  · exact le_of_lt hmin_lt
                  · exact Finset.min'_le _ l hl'
              refine ⟨hne', ?_, ?_⟩
              · have h1 : r0'[c]'hc1 = p.snd :=
                  list_getElem_split_eq hr0'_eq hc1 (hplen.trans hbm_idx).symm
                simp only [h1, hmax', p]
              · simp only [hmin']; exact hmin0
            · obtain ⟨hne, hmax, hmin⟩ := hcells c hc_old (by omega)
              have hs_eq : shadowSet bw (k + 1) c = shadowSet bw k c := by
                rw [hset_succ, ite_eq_right hcc]
              refine ⟨hs_eq ▸ hne, ?_, ?_⟩
              · have h1 : r0'[c]'hc1 = st.fst[c]'hc_old :=
                  list_getElem_split_ne hst_eq hr0'_eq hc_old hc1 (by omega)
                simp only [hs_eq, h1]; exact hmax
              · simp only [hs_eq]; exact hmin
          · rw [List.pairwise_append]
            refine ⟨hbw'_pw, by simp, fun q₁ hq₁ q₂ hq₂ => ?_⟩
            rw [List.mem_singleton] at hq₂; subst hq₂
            have hcnt_pos : 0 < st.snd.snd.count q₁ := List.count_pos_iff.mpr hq₁
            rw [hbw'_cnt q₁, Finset.card_pos] at hcnt_pos
            obtain ⟨l₁, hl₁_mem⟩ := hcnt_pos
            obtain ⟨hl₁_k, hl₁_len, l₁', hl₁'_len, hpred₁, hq1_f, hq1_s⟩ :=
              Finset.mem_filter.mp hl₁_mem
            have hl₁_lt : l₁ < k := Finset.mem_range.mp hl₁_k
            have hrel_1k := List.pairwise_iff_getElem.mp hbw l₁ k hl₁_len hk' hl₁_lt
            rcases hrel_1k with hfst_lt | ⟨hfst_eq, hsnd_le⟩
            · exact Or.inl (hq1_f ▸ hfst_lt)
            · refine Or.inr ⟨hq1_f.symm.trans hfst_eq, ?_⟩
              have hc1_lt_ck : shadowClass bw (l₁ + 1) < shadowClass bw (k + 1) :=
                shadowClass_gt_of_lt_le bw hl₁_lt hk' hsnd_le
              have hc1_pos : 1 ≤ shadowClass bw (l₁ + 1) := shadowClass_pos bw hl₁_len
              let c₁ := shadowClass bw (l₁ + 1) - 1
              have hc1_lt_c0 : c₁ < c₀ := by omega
              have hl₀_lt_l₁ : l₀ < l₁ := by
                by_contra hge
                have hle : l₁ ≤ l₀ := not_lt.mp hge
                have hf_l0 : (bw[l₀]'(lt_trans hl₀_lt hk')).fst = p.fst := by
                  have h1 : (bw[l₁]'hl₁_len).fst ≤ (bw[l₀]'(lt_trans hl₀_lt hk')).fst := by
                    rcases eq_or_lt_of_le hle with rfl | hlt
                    · exact le_rfl
                    · have hrel_10 :=
                        List.pairwise_iff_getElem.mp hbw l₁ l₀ hl₁_len (lt_trans hl₀_lt hk') hlt
                      rcases hrel_10 with h | ⟨h, _⟩
                      · exact le_of_lt h
                      · exact le_of_eq h
                  have h2 : (bw[l₀]'(lt_trans hl₀_lt hk')).fst ≤ p.fst := by
                    rcases List.pairwise_iff_getElem.mp hbw l₀ k (lt_trans hl₀_lt hk') hk' hl₀_lt
                      with h | ⟨h, _⟩
                    · exact le_of_lt h
                    · exact le_of_eq h
                  exact le_antisymm h2 (hfst_eq ▸ h1)
                have hs_l0 : (bw[l₀]'(lt_trans hl₀_lt hk')).snd ≤ p.snd := by
                  rcases List.pairwise_iff_getElem.mp hbw l₀ k (lt_trans hl₀_lt hk') hk' hl₀_lt
                    with h | ⟨_, h⟩
                  · exact absurd hf_l0 (ne_of_lt h)
                  · exact h
                have hgt := shadowClass_gt_of_lt_le bw hl₀_lt hk' hs_l0
                have hcl0 : shadowClass bw (l₀ + 1) = c₀ + 1 := (Finset.mem_filter.mp hl₀_mem).right
                omega
              obtain ⟨hpw₁, hlen_eq₁, hlen_sup₁, hcells₁, _, _⟩ :=
                ih l₁ (Nat.lt_succ_of_lt hl₁_lt) (le_of_lt hl₁_len)
              have hcl_l0 : shadowClass bw (l₀ + 1) = c₀ + 1 := (Finset.mem_filter.mp hl₀_mem).right
              have hc0_lt₁ : c₀ < (rowPass (bw.take l₁)).fst.length := by
                rw [hlen_sup₁]
                have := Finset.le_sup (f := fun t => shadowClass bw (t + 1))
                  (Finset.mem_range.mpr hl₀_lt_l₁)
                omega
              have hc1_lt₁ : c₁ < (rowPass (bw.take l₁)).fst.length := lt_trans hc1_lt_c0 hc0_lt₁
              obtain ⟨hne_c1, hmax_c1, _⟩ := hcells₁ c₁ hc1_lt₁ (by omega)
              obtain ⟨hne_c0, hmax_c0, _⟩ := hcells₁ c₀ hc0_lt₁ (by omega)
              have hmax_c1_eq : (shadowSet bw l₁ c₁).max' hne_c1 = l₁' := by
                unfold shadowPred at hpred₁
                have hset_eq : ((Finset.range l₁).filter fun l' =>
                    shadowClass bw (l' + 1) = shadowClass bw (l₁ + 1)) = shadowSet bw l₁ c₁ := by
                  unfold shadowSet; congr 1; ext l'; omega
                simp only [hset_eq, hne_c1, ↓reduceDIte, Option.some.injEq] at hpred₁
                exact hpred₁
              have hmax_c0_eq : (shadowSet bw l₁ c₀).max' hne_c0 = l₀ := by
                apply le_antisymm
                · refine Finset.max'_le _ _ _ fun l hl => ?_
                  have hl_in_k : l ∈ shadowSet bw k c₀ :=
                    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
                      (lt_trans (Finset.mem_range.mp (Finset.mem_filter.mp hl).left) hl₁_lt),
                      (Finset.mem_filter.mp hl).right⟩
                  exact Finset.le_max' _ l hl_in_k
                · exact Finset.le_max' _ l₀ (Finset.mem_filter.mpr
                    ⟨Finset.mem_range.mpr hl₀_lt_l₁, hcl_l0⟩)
              have hle_row := List.pairwise_iff_getElem.mp hpw₁ c₁ c₀ hc1_lt₁ hc0_lt₁ hc1_lt_c0
              rw [hmax_c1, hmax_c0] at hle_row
              simp only [hmax_c1_eq, hmax_c0_eq] at hle_row
              rw [← hq1_s, hp'_eq]
              exact hle_row
          · intro q
            rw [List.count_append, hbw'_cnt q]
            have hsing : ([(p.fst, p')] : List (Fin m × Fin n)).count q =
                if (p.fst, p') = q then 1 else 0 := by
              by_cases h : (p.fst, p') = q <;> simp [h]
            rw [hsing]
            have hfilt_split :
                ((Finset.range (k + 1)).filter fun l =>
                  ∃ hl : l < bw.length, ∃ l' : ℕ, ∃ hl' : l' < bw.length,
                    shadowPred bw l = some l' ∧ bw[l].fst = q.fst ∧ bw[l'].snd = q.snd) =
                ((Finset.range k).filter fun l =>
                  ∃ hl : l < bw.length, ∃ l' : ℕ, ∃ hl' : l' < bw.length,
                    shadowPred bw l = some l' ∧ bw[l].fst = q.fst ∧ bw[l'].snd = q.snd) ∪
                (if (p.fst, p') = q then {k} else ∅) := by
              ext l
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
              split_ifs with hq
              · simp only [Finset.mem_singleton]
                constructor
                · rintro ⟨hlt, hl, l', hl', hp, hf, hs⟩
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | rfl
                  · exact Or.inl ⟨h1, hl, l', hl', hp, hf, hs⟩
                  · exact Or.inr rfl
                · rintro (⟨h1, rest⟩ | hl_eq)
                  · exact ⟨Nat.lt_succ_of_lt h1, rest⟩
                  · subst hl_eq
                    refine ⟨Nat.lt_succ_self _, hk', l₀, lt_trans hl₀_lt hk', hpred_some, ?_, ?_⟩
                    · exact (Prod.ext_iff.mp hq).left
                    · rw [← hp'_eq]; exact (Prod.ext_iff.mp hq).right
              · simp only [Finset.notMem_empty, or_false]
                constructor
                · rintro ⟨hlt, hl, l', hl', hp, hf, hs⟩
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | hlk_eq
                  · exact ⟨h1, hl, l', hl', hp, hf, hs⟩
                  · subst hlk_eq
                    rw [hpred_some] at hp
                    have hl'_eq : l₀ = l' := Option.some.inj hp
                    subst hl'_eq
                    exact absurd (Prod.ext (x := (p.fst, p')) (y := q) hf (hp'_eq.trans hs)) hq
                · rintro ⟨h1, rest⟩; exact ⟨Nat.lt_succ_of_lt h1, rest⟩
            have hdisj : Disjoint
                ((Finset.range k).filter fun l =>
                  ∃ hl : l < bw.length, ∃ l' : ℕ, ∃ hl' : l' < bw.length,
                    shadowPred bw l = some l' ∧ bw[l].fst = q.fst ∧ bw[l'].snd = q.snd)
                (if (p.fst, p') = q then ({k} : Finset ℕ) else ∅) := by
              split_ifs
              · rw [Finset.disjoint_singleton_right, Finset.mem_filter, Finset.mem_range]
                rintro ⟨hlt, _⟩; exact lt_irrefl k hlt
              · simp
            rw [hfilt_split, Finset.card_union_of_disjoint hdisj]
            split_ifs <;> simp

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
    have hfst : bw[l.val].fst ≤ bw[k.val].fst := by
      rcases List.pairwise_iff_getElem.mp hbw l.val k.val l.isLt k.isLt hlk with h | ⟨h, _⟩
      · exact le_of_lt h
      · exact le_of_eq h
    have hsnd' : bwT[(π l).val].snd ≤ bwT[(π k).val].snd := by
      rw [(hπ_val l).left, (hπ_val k).left]; exact hfst
    refine ⟨?_, hsnd'⟩
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
    · have := π.injective (Fin.ext heq.symm); omega
    · rcases List.pairwise_iff_getElem.mp hbwT (π k).val (π l).val (π k).isLt (π l).isLt hgt
        with h1 | ⟨h1, h2⟩
      · rw [(hπ_val k).left, (hπ_val l).left] at h1
        exact not_lt_of_ge hsnd h1
      · rw [(hπ_val k).left, (hπ_val l).left] at h1 h2
        dsimp only at h1 h2
        exact hno_cross l k hlk hgt
          (Prod.ext (le_antisymm hfst h2) (le_antisymm hsnd (le_of_eq h1)))
  constructor
  · exact hrel_iff l k
  · rintro ⟨hlkT, hsndT⟩
    have hfstT : bwT[(π l).val].fst ≤ bwT[(π k).val].fst := by
      rcases List.pairwise_iff_getElem.mp hbwT (π l).val (π k).val (π l).isLt (π k).isLt hlkT with
        h | ⟨h, _⟩
      · exact le_of_lt h
      · exact le_of_eq h
    have hsnd : bw[l.val].snd ≤ bw[k.val].snd := by
      rw [(hπ_val l).left, (hπ_val k).left] at hfstT; exact hfstT
    have hfst : bw[l.val].fst ≤ bw[k.val].fst := by
      rw [(hπ_val l).left, (hπ_val k).left] at hsndT; exact hsndT
    refine ⟨?_, hsnd⟩
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
    · have := congrArg (fun x => (π x).val) (Fin.ext heq); omega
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
        rw [matrixBiword_length]; simp only [Matrix.transpose_apply]; rw [Finset.sum_comm]; exact hA
      rw [List.eq_nil_of_length_eq_zero h1, List.eq_nil_of_length_eq_zero h2]
      rfl
    | succ N' =>
      set bw := matrixBiword A
      set bwT := matrixBiword A.transpose
      have hlen_bw : bw.length = N' + 1 := (matrixBiword_length A).trans hA
      have hlen_bwT : bwT.length = N' + 1 := by
        rw [matrixBiword_length]; simp only [Matrix.transpose_apply]; rw [Finset.sum_comm]; exact hA
      have hne_bw : bw ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hne_bwT : bwT ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hbw_pw : bw.Pairwise (biwordRel true) := matrixBiword_pairwise A
      have hbwT_pw : bwT.Pairwise (biwordRel true) := matrixBiword_pairwise A.transpose
      obtain ⟨π, hπ_swap, hπ_ord⟩ := exists_transpose_biword_equiv A
      have hcls_eq : ∀ k : Fin bw.length,
          shadowClass bwT ((π k).val + 1) = shadowClass bw (k.val + 1) := by
        intro k
        suffices ∀ r : ℕ, ∀ k : Fin bw.length, k.val = r →
            shadowClass bwT ((π k).val + 1) = shadowClass bw (k.val + 1) from this k.val k rfl
        intro r
        induction r using Nat.strong_induction_on with
        | ind r ihr =>
          intro k hkr
          subst hkr
          obtain ⟨c, hc⟩ : ∃ c, shadowClass bw (k.val + 1) = c + 1 :=
            ⟨shadowClass bw (k.val + 1) - 1, by have := shadowClass_pos bw k.isLt; omega⟩
          rw [hc, shadowClass_eq_succ_iff bwT (π k).isLt]
          obtain ⟨hall, hbot⟩ := (shadowClass_eq_succ_iff bw k.isLt).mp hc
          refine ⟨fun l' hl' hle' => ?_, ?_⟩
          · let l := π.symm ⟨l', lt_trans hl' (π k).isLt⟩
            have hπl : π l = ⟨l', lt_trans hl' (π k).isLt⟩ := π.apply_symm_apply _
            have hord : l.val < k.val ∧ bw[l.val].snd ≤ bw[k.val].snd :=
              (hπ_ord l k).mpr ⟨by simpa [hπl] using hl', by simpa [hπl] using hle'⟩
            have hih := ihr l.val hord.left l rfl
            rw [hπl] at hih
            rw [hih]
            exact hall l.val hord.left hord.right
          · rcases hbot with rfl | ⟨l, hlk, hle, hcl⟩
            · exact Or.inl rfl
            · right
              let lFin : Fin bw.length := ⟨l, lt_trans hlk k.isLt⟩
              have hord := (hπ_ord lFin k).mp ⟨hlk, hle⟩
              have hih := ihr l hlk lFin rfl
              exact ⟨(π lFin).val, hord.left, hord.right, hih.trans hcl⟩
      have hinv_A := rowPass_shadow_inv bw hbw_pw bw.length le_rfl
      have hinv_AT := rowPass_shadow_inv bwT hbwT_pw bwT.length le_rfl
      simp only [List.take_length] at hinv_A hinv_AT
      obtain ⟨_, hlen_eq_A, hlen_sup_A, hcells_A, hbw'_pw_A, hbw'_cnt_A⟩ := hinv_A
      obtain ⟨_, hlen_eq_AT, hlen_sup_AT, hcells_AT, hbw'_pw_AT, hbw'_cnt_AT⟩ := hinv_AT
      have hlen_r0 : (rowPass bwT).fst.length = (rowPass bw).fst.length := by
        rw [hlen_sup_AT, hlen_sup_A]
        apply le_antisymm
        · refine Finset.sup_le fun l' hl' => ?_
          let k := π.symm ⟨l', Finset.mem_range.mp hl'⟩
          have hπk : π k = ⟨l', Finset.mem_range.mp hl'⟩ := π.apply_symm_apply _
          have h := hcls_eq k
          rw [hπk] at h
          rw [h]
          exact Finset.le_sup (f := fun l => shadowClass bw (l + 1)) (Finset.mem_range.mpr k.isLt)
        · refine Finset.sup_le fun l hl => ?_
          let k : Fin bw.length := ⟨l, Finset.mem_range.mp hl⟩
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
        constructor
        · intro hlt
          have hst := shadowSet_strict_order hbw_pw le_rfl h1 h2 hlt
          have h1T := (hπ_mem_class c k₁).mp h1
          have h2T := (hπ_mem_class c k₂).mp h2
          by_contra hge
          rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hltT
          · have := π.injective (Fin.ext heq); omega
          · have hstT := shadowSet_strict_order hbwT_pw le_rfl h1T h2T hltT
            rw [hπ_swap k₁, hπ_swap k₂] at hstT
            exact not_lt_of_gt hst.right hstT.left
        · intro hltT
          have h1T := (hπ_mem_class c k₁).mp h1
          have h2T := (hπ_mem_class c k₂).mp h2
          have hstT := shadowSet_strict_order hbwT_pw le_rfl h2T h1T hltT
          by_contra hge
          rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt
          · have := congrArg (fun x => (π x).val) (Fin.ext heq); omega
          · have hst := shadowSet_strict_order hbw_pw le_rfl h2 h1 hlt
            rw [hπ_swap k₁, hπ_swap k₂] at hstT
            exact not_lt_of_gt hst.left hstT.right
      have hπ_rev_le : ∀ c (k₁ k₂ : Fin bw.length),
          k₁.val ∈ shadowSet bw bw.length c → k₂.val ∈ shadowSet bw bw.length c →
          k₁.val ≤ k₂.val → (π k₂).val ≤ (π k₁).val := by
        intro c k₁ k₂ h1 h2 hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [Fin.ext heq]
        · exact le_of_lt ((hπ_rev_class c k₁ k₂ h1 h2).mp hlt)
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
        have hmaxT_eq : (shadowSet bwT bwT.length c).max' hneT = (π kMin).val := by
          apply le_antisymm
          · refine Finset.max'_le _ _ _ fun l' hl' => ?_
            obtain ⟨k, hk_in, rfl⟩ := hπ_pull c l' hl'
            exact hπ_rev_le c kMin k (Finset.min'_mem _ hneA) hk_in (Finset.min'_le _ _ hk_in)
          · exact Finset.le_max' _ _ ((hπ_mem_class c kMin).mp (Finset.min'_mem _ hneA))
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
        have hminT_eq : (shadowSet bwT bwT.length c).min' hneT = (π kMax).val := by
          apply le_antisymm
          · exact Finset.min'_le _ _ ((hπ_mem_class c kMax).mp (Finset.max'_mem _ hneA))
          · refine Finset.le_min' _ _ _ fun l' hl' => ?_
            obtain ⟨k, hk_in, rfl⟩ := hπ_pull c l' hl'
            exact hπ_rev_le c k kMax hk_in (Finset.max'_mem _ hneA) (Finset.le_max' _ _ hk_in)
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
              shadowPred bwT (π k₁).val = some (π k₂).val := by
          intro k₁ k₂
          have hiff : ∀ {p₁ p₂ : ℕ} (bw0 : List (Fin p₁ × Fin p₂)) (a b : ℕ),
              shadowPred bw0 b = some a ↔
                a < b ∧ shadowClass bw0 (a + 1) = shadowClass bw0 (b + 1) ∧
                ∀ t, a < t → t < b → shadowClass bw0 (t + 1) ≠ shadowClass bw0 (b + 1) := by
            intro p₁ p₂ bw0 a b
            unfold shadowPred
            dsimp only
            set S := (Finset.range b).filter fun l' =>
              shadowClass bw0 (l' + 1) = shadowClass bw0 (b + 1)
            constructor
            · intro h
              by_cases hne : S.Nonempty
              · simp only [hne, ↓reduceDIte, Option.some.injEq] at h
                have hmem := Finset.max'_mem S hne
                rw [h] at hmem
                have hmem' := Finset.mem_filter.mp hmem
                refine ⟨Finset.mem_range.mp hmem'.left, hmem'.right, fun t hat htb hcl => ?_⟩
                have htS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htb, hcl⟩
                have hle := Finset.le_max' S t htS
                omega
              · simp only [hne, ↓reduceDIte] at h; cases h
            · rintro ⟨hab, hcl, hnone⟩
              have hne : S.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hab, hcl⟩⟩
              simp only [hne, ↓reduceDIte, Option.some.injEq]
              apply le_antisymm
              · refine Finset.max'_le S _ _ fun t ht => ?_
                have htb := Finset.mem_range.mp (Finset.mem_filter.mp ht).left
                have hct := (Finset.mem_filter.mp ht).right
                by_contra hgt
                exact hnone t (not_le.mp hgt) htb hct
              · exact Finset.le_max' S a (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hab, hcl⟩)
          rw [hiff bw, hiff bwT, hcls_eq k₁, hcls_eq k₂]
          let c := shadowClass bw (k₂.val + 1) - 1
          have hpos2 := shadowClass_pos bw k₂.isLt
          have hc2 : k₂.val ∈ shadowSet bw bw.length c :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k₂.isLt, by omega⟩
          have hmem_c : ∀ k : Fin bw.length,
              shadowClass bw (k.val + 1) = shadowClass bw (k₂.val + 1) →
              k.val ∈ shadowSet bw bw.length c := fun k hk =>
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.isLt, by omega⟩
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
            have h1 := (hπ_rev_class c k₁ kt hc1 hct_mem).mpr (by simpa [hπkt] using ht2)
            have h2 := (hπ_rev_class c kt k₂ hct_mem hc2).mpr (by simpa [hπkt] using ht1)
            exact hnone kt.val h1 h2 hckt
          · rintro ⟨hltT, hcl, hnoneT⟩
            have hc1 := hmem_c k₁ hcl.symm
            refine ⟨(hπ_rev_class c k₁ k₂ hc1 hc2).mpr hltT, hcl.symm, fun t ht1 ht2 hct => ?_⟩
            let kt : Fin bw.length := ⟨t, lt_trans ht2 k₂.isLt⟩
            have hct_mem := hmem_c kt hct
            have h1T := (hπ_rev_class c k₁ kt hc1 hct_mem).mp ht1
            have h2T := (hπ_rev_class c kt k₂ hct_mem hc2).mp ht2
            exact hnoneT (π kt).val h2T h1T (by rw [hcls_eq kt]; exact hct.trans hcl)
        symm
        refine Finset.card_bij
          (fun l _ =>
            match shadowPred bw l with
            | none => 0
            | some l₁ =>
              if hl₁ : l₁ < bw.length then (π ⟨l₁, hl₁⟩).val else 0)
          (fun l hl => by
            obtain ⟨hl_lt, hl_len, l₁, hl₁_len, hpred, hf, hs⟩ := Finset.mem_filter.mp hl
            simp only [hpred, hl₁_len, ↓reduceDIte]
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (π ⟨l₁, hl₁_len⟩).isLt,
              (π ⟨l₁, hl₁_len⟩).isLt, (π ⟨l, hl_len⟩).val, (π ⟨l, hl_len⟩).isLt,
              (hpred_swap ⟨l₁, hl₁_len⟩ ⟨l, hl_len⟩).mp hpred, ?_, ?_⟩
            · rw [hπ_swap ⟨l₁, hl₁_len⟩]; exact hs
            · rw [hπ_swap ⟨l, hl_len⟩]; exact hf)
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
                have := hπ_swap k₂
                simpa only [hπ2] using this
              exact (Prod.ext_iff.mp h2).right.symm.trans hsT
            · have h1 : bwT[lT]'hlT_len = (bw[k₁.val].snd, bw[k₁.val].fst) := by
                have := hπ_swap k₁
                simpa only [hπ1] using this
              exact (Prod.ext_iff.mp h1).left.symm.trans hfT
            · have hk1_lt : k₁.val < bw.length := k₁.isLt
              simp only [hpred, hk1_lt, ↓reduceDIte, Fin.eta]
              exact congrArg Fin.val hπ1)
      -- Let `A' i j := (rowPass bw).snd.snd.count (i, j)`. Show `bw' = matrixBiword A'`,
      -- `bwT' = matrixBiword A'.transpose`, and `∑ A' < N' + 1`!
      let A' : Matrix (Fin m) (Fin n) ℕ := fun i j => (rowPass bw).snd.snd.count (i, j)
      have hbw'_eq : (rowPass bw).snd.snd = matrixBiword A' :=
        list_eq_of_pairwise_biwordRel_true_of_count_eq hbw'_pw_A (matrixBiword_pairwise A')
          fun ⟨i, j⟩ => (matrixBiword_count A' i j).symm
      have hbwT'_eq : (rowPass bwT).snd.snd = matrixBiword A'.transpose :=
        list_eq_of_pairwise_biwordRel_true_of_count_eq hbw'_pw_AT (matrixBiword_pairwise
          A'.transpose)
          fun ⟨j, i⟩ => by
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
  have hlam : (rskMatrixEquiv n m N ⟨A.transpose, by
      simp only [Matrix.transpose_apply]; rw [Finset.sum_comm]; exact hA⟩).fst =
      (rskMatrixEquiv m n N ⟨A, hA⟩).fst := by
    apply Subtype.ext
    change pqAT.fst.map List.length = pqA.fst.map List.length
    rw [hP_eq, hshA]
  refine Sigma.ext hlam ?_
  have hPQ : ∀ (lam₁ lam₂ : PartitionShape N) (hl : lam₁ = lam₂)
      (p₁ : SSYT lam₁.val m × SSYT lam₁.val n) (p₂ : SSYT lam₂.val m × SSYT lam₂.val n),
      (∀ c : ShapeCell lam₁.val, p₁.fst.val c =
        p₂.fst.val (castShapeCell (congrArg Subtype.val hl) c)) →
      (∀ c : ShapeCell lam₁.val, p₁.snd.val c =
        p₂.snd.val (castShapeCell (congrArg Subtype.val hl) c)) →
      HEq p₁ p₂ := by
    rintro _ _ rfl p₁ p₂ h1 h2
    exact heq_of_eq (Prod.ext (Subtype.ext (funext fun c => h1 c))
      (Subtype.ext (funext fun c => h2 c)))
  refine hPQ _ _ hlam _ _ (fun c => ?_) (fun c => ?_)
  · have hcast : ∀ (sh1 sh2 : List ℕ) (heq : sh1 = sh2) (T1 : SSYT sh1 m) (c : ShapeCell sh2),
        (castSSYT heq T1).val c = T1.val (castShapeCell heq.symm c) := by
      rintro sh1 _ rfl T1 c; rfl
    change (listTabToSSYT pqAT.fst hspecAT.left).val c =
      (castSSYT hshA (listTabToSSYT pqA.snd hspecA.right.left)).val
        (castShapeCell (congrArg Subtype.val hlam) c)
    rw [hcast _ _ hshA]
    simp only [listTabToSSYT, hP_eq]
    exact list_getElem_getElem_congr pqA.snd _ _ _ _
      ((castShapeCell_fst _ _).trans (castShapeCell_fst _ _)).symm
      ((castShapeCell_snd _ _).trans (castShapeCell_snd _ _)).symm
  · have hcast : ∀ (sh1 sh2 : List ℕ) (heq : sh1 = sh2) (T1 : SSYT sh1 n) (c : ShapeCell sh2),
        (castSSYT heq T1).val c = T1.val (castShapeCell heq.symm c) := by
      rintro sh1 _ rfl T1 c; rfl
    have hce := hcast _ _ hshAT (listTabToSSYT pqAT.snd hspecAT.right.left) c
    change (castSSYT hshAT (listTabToSSYT pqAT.snd hspecAT.right.left)).val c =
      (listTabToSSYT pqA.fst hspecA.left).val (castShapeCell (congrArg Subtype.val hlam) c)
    rw [hce]
    simp only [listTabToSSYT, hQ_eq]
    exact list_getElem_getElem_congr pqA.fst _ _ _ _
      ((castShapeCell_fst _ _).trans (castShapeCell_fst _ _).symm)
      ((castShapeCell_snd _ _).trans (castShapeCell_snd _ _).symm)

private theorem matrixBiword_permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    matrixBiword (permMatrix σ) = (List.finRange n).map fun i => (i, σ i) := by
  unfold matrixBiword
  have h1 : ∀ i : Fin n,
      ((List.finRange n).flatMap fun j => List.replicate (permMatrix σ i j) (i, j)) =
        [(i, σ i)] := by
    intro i
    have hpw : ((List.finRange n).flatMap fun j =>
        List.replicate (permMatrix σ i j) (i, j)).Pairwise (biwordRel true) := by
      rw [List.pairwise_flatMap]
      refine ⟨fun j _ => List.pairwise_replicate.mpr (Or.inr (Or.inr ⟨rfl, le_rfl⟩)), ?_⟩
      have hfr : (List.finRange n).Pairwise (· < ·) := by
        rw [List.pairwise_iff_getElem]; intro a b _ _ hab; simp [Fin.lt_def, hab]
      exact hfr.imp fun {j₁ j₂} hj x hx y hy => by
        rw [List.mem_replicate] at hx hy; rw [hx.right, hy.right]; exact Or.inr ⟨rfl, le_of_lt hj⟩
    refine list_eq_of_pairwise_biwordRel_true_of_count_eq hpw (by simp) fun ⟨i', j'⟩ => ?_
    rw [List.count_flatMap, list_sum_map_finRange]
    by_cases hi : i' = i
    · subst hi
      rw [Finset.sum_eq_single j']
      · dsimp only [Function.comp_def]
        rw [List.count_replicate]
        by_cases hj : σ i' = j'
        · subst hj; simp [permMatrix]
        · simp [permMatrix, hj]
      · intro j _ hj
        dsimp only [Function.comp_def]
        rw [List.count_replicate]
        have hne : (i', j) ≠ (i', j') := fun h => hj (Prod.ext_iff.mp h).right
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have h0 : ∑ j : Fin n,
          (List.count (i', j') ∘ fun j => List.replicate (permMatrix σ i j) (i, j)) j = 0 :=
        Finset.sum_eq_zero fun j _ => by
          dsimp only [Function.comp_def]
          rw [List.count_replicate]
          have hne : (i, j) ≠ (i', j') := fun h => hi (Prod.ext_iff.mp h).left.symm
          simp [hne]
      have hne : (i, σ i) ≠ (i', j') := fun h => hi (Prod.ext_iff.mp h).left.symm
      rw [h0]; simp [List.count_singleton, beq_eq_false_iff_ne.mpr hne]
  have hflat : ((List.finRange n).flatMap fun i =>
      (List.finRange n).flatMap fun j => List.replicate (permMatrix σ i j) (i, j)) =
      (List.finRange n).flatMap fun i => [(i, σ i)] := by
    congr 1; funext i; exact h1 i
  have hfm : ∀ (L : List (Fin n)) (f : Fin n → Fin n × Fin n),
      L.flatMap (fun i => [f i]) = L.map f := fun L f => by
    induction L with
    | nil => rfl
    | cons a as ih => simp [ih]
  rw [hflat, hfm]

private theorem permMatrix_transpose {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permMatrix σ).transpose = permMatrix σ⁻¹ := by
  ext i j
  simp only [Matrix.transpose_apply, permMatrix]
  have hiff : σ j = i ↔ σ⁻¹ i = j := by
    constructor
    · intro h; rw [← h]; exact Equiv.symm_apply_apply σ j
    · intro h; rw [← h]; exact Equiv.apply_symm_apply σ i
  by_cases h : σ j = i
  · simp only [h, hiff.mp h, ↓reduceIte]
  · have h' : ¬ σ⁻¹ i = j := fun h2 => h (hiff.mpr h2)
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
      refine ⟨rfl, fun _ c => ⟨?_, ?_⟩⟩
      · apply Fin.ext
        change ((ssytOneWeightEquivSYT lam ⟨P, hP⟩).val c).val = (P.val c).val
        rfl
      · apply Fin.ext
        change ((ssytOneWeightEquivSYT lam ⟨Q, hQ⟩).val c).val = (Q.val c).val
        rfl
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
      rintro m rfl _; exact ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩
    have h1 := haux (∑ _ : Fin n, 1) hsum_ones
      (rskContingencyEquiv (fun _ => 1) (fun _ => 1) (permToContingencyEquiv n τ))
    have h2 := hgen (∑ _ : Fin n, 1) hsum_ones
      (Finset.sum_congr rfl fun i _ => permMatrix_rowSum τ i)
    have hfst : (rskPermEquiv n τ).fst = (rskMatrixEquiv n n n ⟨permMatrix τ, hτ⟩).fst :=
      Subtype.ext (h1.left.trans h2.left)
    refine ⟨hfst, fun heq c => ?_⟩
    have hc1 := h1.right h1.left c
    have hc2 := h2.right h2.left (castShapeCell h1.left c)
    refine ⟨?_, ?_⟩
    · refine (hc1.left.trans hc2.left).trans ?_
      exact congrArg _ (shapeCell_ext
        (((castShapeCell_fst _ _).trans (castShapeCell_fst _ _)).trans (castShapeCell_fst _ _).symm)
        (((castShapeCell_snd _ _).trans (castShapeCell_snd _ _)).trans (castShapeCell_snd _
          _).symm))
    · refine (hc1.right.trans hc2.right).trans ?_
      exact congrArg _ (shapeCell_ext
        (((castShapeCell_fst _ _).trans (castShapeCell_fst _ _)).trans (castShapeCell_fst _ _).symm)
        (((castShapeCell_snd _ _).trans (castShapeCell_snd _ _)).trans (castShapeCell_snd _
          _).symm))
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
      convert htr using 2; apply Subtype.ext; exact (permMatrix_transpose σ).symm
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
      rintro _ _ rfl c₁ c₂ ha hb; rw [shapeCell_ext ha hb]; exact ⟨rfl, rfl⟩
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
  refine ⟨?_, ?_, hinv_eq, ?_⟩
  · rw [congrArg Subtype.val hσ.left]; exact hfold.left
  · intro c
    have hc := hσ.right (congrArg Subtype.val hσ.left) c
    rw [hc.left, hc.right]
    have hfold' : ∀ c' : ShapeCell (rskMatrixEquiv n n n ⟨permMatrix σ, hsum_perm⟩).fst.val,
        some ((rskMatrixEquiv n n n ⟨permMatrix σ, hsum_perm⟩).snd.fst.val c') =
          (((List.finRange n).map fun i => (i, σ i)).foldl
            (fun (acc : List (List (Fin n)) × List (List (Fin n))) p =>
              rskInsertStep true acc.fst acc.snd p.fst p.snd) ([], [])).fst[c'.fst.val]?.bind
            (fun row => row[c'.snd.val]?) ∧
        some ((rskMatrixEquiv n n n ⟨permMatrix σ, hsum_perm⟩).snd.snd.val c') =
          (((List.finRange n).map fun i => (i, σ i)).foldl
            (fun (acc : List (List (Fin n)) × List (List (Fin n))) p =>
              rskInsertStep true acc.fst acc.snd p.fst p.snd) ([], [])).snd[c'.fst.val]?.bind
            (fun row => row[c'.snd.val]?) := by
      rcases hres : rskMatrixEquiv n n n ⟨permMatrix σ, hsum_perm⟩ with ⟨lam0, P0, Q0⟩
      rw [hres] at hfold
      exact hfold.right
    have hf := hfold' (castShapeCell (congrArg Subtype.val hσ.left) c)
    simpa only [castShapeCell_fst, castShapeCell_snd] using hf
  · have hmul_iff : σ * σ = 1 ↔ σ⁻¹ = σ := by
      constructor
      · intro h; exact inv_eq_of_mul_eq_one_right h
      · intro h; calc σ * σ = σ⁻¹ * σ := by rw [h]
          _ = 1 := inv_mul_cancel σ
    rw [hmul_iff, ← (rskPermEquiv n).injective.eq_iff, hinv_eq]
    constructor
    · intro h
      have hs : (rskPermEquiv n σ).snd.swap = (rskPermEquiv n σ).snd :=
        eq_of_heq (Sigma.ext_iff.mp h).right
      exact (Prod.ext_iff.mp hs).left.symm
    · intro h
      refine Sigma.ext rfl (heq_of_eq (Prod.ext h.symm h))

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
      refine Finset.sum_congr rfl fun lam _ => (Fintype.card_coe _).symm
    rw [hbij, ← Finset.card_univ]
    refine Finset.card_bij
      (fun x _ => (rskPermEquiv n).symm ⟨x.fst, (x.snd, x.snd)⟩)
      (fun x _ => by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hp := rskPermEquiv_eq_foldl_and_inv ((rskPermEquiv n).symm ⟨x.fst, (x.snd, x.snd)⟩)
        rw [(rskPermEquiv n).apply_symm_apply] at hp
        exact hp.right.right.right.mpr rfl)
      (fun x₁ _ x₂ _ h => by
        have h1 := congrArg (rskPermEquiv n) h
        rw [(rskPermEquiv n).apply_symm_apply, (rskPermEquiv n).apply_symm_apply] at h1
        have hf : x₁.fst = x₂.fst :=
          congrArg (fun z : Σ lam : PartitionShape n, SYT lam.val × SYT lam.val => z.fst) h1
        refine Sigma.ext hf ?_
        have h2 := (Sigma.ext_iff.mp h1).right
        rcases x₁ with ⟨l₁, t₁⟩; rcases x₂ with ⟨l₂, t₂⟩
        dsimp only at hf; subst hf
        exact heq_of_eq (Prod.ext_iff.mp (eq_of_heq h2)).left)
      (fun σ hσ => by
        have heq := (rskPermEquiv_eq_foldl_and_inv σ).right.right.right.mp
          (Finset.mem_filter.mp hσ).right
        refine ⟨⟨(rskPermEquiv n σ).fst, (rskPermEquiv n σ).snd.fst⟩, Finset.mem_univ _, ?_⟩
        apply (rskPermEquiv n).injective
        rw [(rskPermEquiv n).apply_symm_apply]
        refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl heq)))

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
      rw [hres] at hw; exact hw

private theorem prod_bool_matrix_fiber {M : Type*} [CommMonoid M] {ι κ σ : Type*}
    [Fintype ι] [Fintype κ] [Fintype σ]
    (e : ι × κ ≃ σ) (P : σ → Prop) [DecidablePred P] (v : ι → M) :
    ∏ i : ι, v i ^ (Finset.univ.filter fun k : κ => P (e (i, k))).card =
      ∏ p ∈ Finset.univ.filter (fun s : σ => P s), v (e.symm p).fst := by
  classical
  have hfib := Finset.prod_fiberwise_of_maps_to
    (s := Finset.univ.filter fun s : σ => P s)
    (t := (Finset.univ : Finset ι)) (g := fun s => (e.symm s).fst)
    (f := fun s => v (e.symm s).fst) (fun _ _ => Finset.mem_univ _)
  rw [← hfib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hconst : (∏ s ∈ (Finset.univ.filter fun s : σ => P s).filter (fun s => (e.symm s).fst = i),
        v (e.symm s).fst) =
      v i ^ ((Finset.univ.filter fun s : σ => P s).filter (fun s => (e.symm s).fst = i)).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).right]
  rw [hconst]
  congr 1
  refine Finset.card_bij (fun k _ => e (i, k))
    (fun k hk => Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).right⟩, by simp⟩)
    (fun _ _ _ _ h => (Prod.ext_iff.mp (e.injective h)).right)
    (fun s hs => by
      obtain ⟨h1, hi⟩ := Finset.mem_filter.mp hs
      refine ⟨(e.symm s).snd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have heq : e (i, (e.symm s).snd) = s := by
          rw [← hi, Prod.mk.eta, e.apply_symm_apply]
        rw [heq]; exact (Finset.mem_filter.mp h1).right
      · rw [← hi, Prod.mk.eta, e.apply_symm_apply])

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
        rw [hres] at hw; exact hw
  refine ⟨hdeg N, ?_⟩
  rw [Finset.sum_congr rfl fun d _ => hdeg d]
  -- Partition `Matrix (Fin m) (Fin n) Bool` by Hamming weight `d ≤ m * n`, then apply
  -- `Finset.prod_add`!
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
    have hmaps : ∀ B ∈ (Finset.univ : Finset (Matrix (Fin m) (Fin n) Bool)),
        wt B ∈ Finset.range (m * n + 1) := fun B _ => by
      rw [Finset.mem_range]
      have hle : wt B ≤ Fintype.card (Fin m × Fin n) := Finset.card_le_univ _
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hle
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun d _ => ?_
    refine Finset.sum_bij (fun B _ => B.val)
      (fun B _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.property⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun B hB => ⟨⟨B, (Finset.mem_filter.mp hB).right⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  change (∑ d ∈ Finset.range (m * n + 1),
      ∑ B : { B : Matrix (Fin m) (Fin n) Bool // wt B = d }, term B.val) = _
  rw [hsum_all]
  -- Rewrite RHS `∏ i, ∏ j, (1 + X (inl j) * X (inr i))` via `Finset.prod_add` over `Fin m × Fin n`.
  have hrhs : (∏ i : Fin m, ∏ j : Fin n,
        (1 + (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin m) R) *
          MvPolynomial.X (Sum.inr i))) =
      ∑ S : Finset (Fin m × Fin n),
        ∏ p ∈ S, ((MvPolynomial.X (Sum.inl p.snd) : MvPolynomial (Fin n ⊕ Fin m) R) *
          MvPolynomial.X (Sum.inr p.fst)) := by
    rw [← Fintype.prod_prod_type']
    have hcomm : (∏ p : Fin m × Fin n,
        (1 + (MvPolynomial.X (Sum.inl p.snd) : MvPolynomial (Fin n ⊕ Fin m) R) *
          MvPolynomial.X (Sum.inr p.fst))) =
      ∏ p : Fin m × Fin n,
        (((MvPolynomial.X (Sum.inl p.snd) : MvPolynomial (Fin n ⊕ Fin m) R) *
          MvPolynomial.X (Sum.inr p.fst)) + 1) :=
      Finset.prod_congr rfl fun _ _ => add_comm _ _
    rw [hcomm, Finset.prod_add]
    have hpow : (Finset.univ : Finset (Fin m × Fin n)).powerset = Finset.univ := by ext S; simp
    rw [hpow]
    refine Finset.sum_congr rfl fun S _ => by simp
  rw [hrhs]
  -- Biject `Matrix (Fin m) (Fin n) Bool` with `Finset (Fin m × Fin n)`!
  refine Finset.sum_bij
    (fun B _ => Finset.univ.filter fun p : Fin m × Fin n => B p.fst p.snd = true)
    (fun _ _ => Finset.mem_univ _)
    (fun B₁ _ B₂ _ h => by
      ext i j
      have hm := Finset.ext_iff.mp h (i, j)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact Bool.eq_iff_iff.mpr hm)
    (fun S _ => ⟨fun i j => decide ((i, j) ∈ S), Finset.mem_univ _, by
      ext ⟨i, j⟩; simp⟩)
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
