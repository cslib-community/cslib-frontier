/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.Nodup

/-!
# All-CommRing Lindström–Gessel–Viennot Lemma on Topologically Ordered Finite DAGs

Pure, characteristic-free, strictly zero-`Real` and zero-`Complex` development of finite DAG
paths, the resolvent/geometric-series identity `dagPathWeightSum_eq_geom_sum_and_mul_inv`, and
the all-`CommRing` Lindström–Gessel–Viennot lemma (`det_dagPathWeightSum_eq_sum_nonIntersecting`
and `det_dagPathWeightSum_eq_nonIntersecting_of_compatible`), cancelling intersecting tuples via
an explicit `Bad⁺ ≃ Bad⁻` tail-swap bijection without dividing by `2` (valid over `ℤ`, `ZMod 2`,
`ZMod 4`, and polynomial rings).

Lattice-path applications to Jacobi–Trudi identities, Cauchy's bialternant identity, Weyl's `GL_n`
dimension formula, binomial total nonnegativity, Catalan Hankel determinants, and MacMahon's
plane-partition box formula live in
`CslibFrontier.Foundations.Combinatorics.SymmetricFunctions.JacobiTrudiAndMacMahon`.

## References

* B. Lindström, *On the vector representations of induced matroids*, Bull. London Math. Soc. 5
  (1973), 85–90.
* I. Gessel and G. Viennot, *Binomial determinants, paths, and hook length formulae*, Adv. Math.
  58 (1985), 300–321.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.LGV

open scoped BigOperators

universe u

/-! ### 1. Topologically ordered finite DAG paths & all-`CommRing` Lindström–Gessel–Viennot -/

/-- Computable `Finset` of all strictly increasing vertex sequences in `Fin N` from `s` to `t`. -/
@[expose] def dagPaths (N : ℕ) (s t : Fin N) : Finset (List (Fin N)) :=
  ((List.finRange N).sublists'.toFinset).filter fun p => p.head? = some s ∧ p.getLast? = some t

/-- Multiplicative weight of a vertex path `p : List (Fin N)` under arc weights `w`. -/
@[expose] def dagPathWeight {R : Type u} [CommRing R] {N : ℕ}
    (w : Fin N → Fin N → R) : List (Fin N) → R
  | [] => 1
  | [_] => 1
  | u :: v :: rest => w u v * dagPathWeight w (v :: rest)

/-- Total path weight from `s` to `t` in the strictly upper-triangular DAG `(Fin N, w)`. -/
@[expose] def dagPathWeightSum {R : Type u} [CommRing R] {N : ℕ}
    (w : Fin N → Fin N → R) (s t : Fin N) : R :=
  ∑ p ∈ dagPaths N s t, dagPathWeight w p

/-- Computable `Finset` of pairwise vertex-disjoint `k`-tuples of DAG paths `a i → b i`. -/
@[expose] def nonIntersectingPathTuples (N : ℕ) {k : ℕ}
    (a b : Fin k → Fin N) : Finset (Fin k → List (Fin N)) :=
  (Fintype.piFinset fun i => dagPaths N (a i) (b i)).filter fun P =>
    ∀ i j : Fin k, i ≠ j → ∀ v : Fin N, v ∈ P i → v ∉ P j

section LGVProofs

private theorem sublist_drop_finRange_of_pairwise {N : ℕ} :
    ∀ (r : ℕ), r ≤ N → ∀ p : List (Fin N), p.Pairwise (· < ·) →
      (∀ u ∈ p, N - r ≤ u.val) → p.Sublist ((List.finRange N).drop (N - r)) := by
  intro r
  induction r with
  | zero =>
    intro _ p _ hge
    cases p with
    | nil => exact List.nil_sublist _
    | cons a _ =>
      have h := hge a (List.mem_cons_self ..)
      have hlt := a.isLt
      omega
  | succ r ih =>
    intro hr p hpw hge
    have hidx : N - (r + 1) < (List.finRange N).length := by rw [List.length_finRange]; omega
    have hdrop : (List.finRange N).drop (N - (r + 1)) =
        ⟨N - (r + 1), by omega⟩ :: (List.finRange N).drop (N - r) := by
      have h1 := List.cons_getElem_drop_succ (l := List.finRange N) (n := N - (r + 1)) (h := hidx)
      have h2 : N - (r + 1) + 1 = N - r := by omega
      rw [h2, List.getElem_finRange] at h1
      exact h1.symm
    rw [hdrop]
    cases p with
    | nil => exact List.nil_sublist _
    | cons a as =>
      have ha_ge := hge a (List.mem_cons_self ..)
      have hpw_cons := List.pairwise_cons.mp hpw
      by_cases ha_eq : a.val = N - (r + 1)
      · have hfin : a = ⟨N - (r + 1), by omega⟩ := Fin.ext ha_eq
        rw [hfin]
        refine List.Sublist.cons_cons _ (ih (by omega) as hpw_cons.right ?_)
        intro u hu
        have hlt : a.val < u.val := hpw_cons.left u hu
        omega
      · refine List.Sublist.cons _ (ih (by omega) (a :: as) hpw ?_)
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · omega
        · have hlt : a.val < u.val := hpw_cons.left u hu'
          omega

/-- Membership characterization for `dagPaths N s t`. -/
theorem mem_dagPaths_iff {N : ℕ} {s t : Fin N} {p : List (Fin N)} :
    p ∈ dagPaths N s t ↔ p.Pairwise (· < ·) ∧ p.head? = some s ∧ p.getLast? = some t := by
  simp only [dagPaths, Finset.mem_filter, List.mem_toFinset, List.mem_sublists']
  constructor
  · rintro ⟨hsub, hh, hl⟩
    exact ⟨List.Pairwise.sublist hsub (List.pairwise_lt_finRange N), hh, hl⟩
  · rintro ⟨hpw, hh, hl⟩
    have hsub := sublist_drop_finRange_of_pairwise N le_rfl p hpw (fun _ _ => by omega)
    rw [Nat.sub_self, List.drop_zero] at hsub
    exact ⟨hsub, hh, hl⟩

private theorem dagPathWeight_append_cons {R : Type u} [CommRing R] {N : ℕ}
    (w : Fin N → Fin N → R) (pref : List (Fin N)) (v : Fin N) (suff : List (Fin N)) :
    dagPathWeight w (pref ++ v :: suff) =
      dagPathWeight w (pref ++ [v]) * dagPathWeight w (v :: suff) := by
  induction pref with
  | nil => simp [dagPathWeight]
  | cons a rest ih =>
    cases rest with
    | nil => simp [dagPathWeight]
    | cons b rest' =>
      simp only [List.cons_append, dagPathWeight] at ih ⊢
      rw [ih, mul_assoc]

private theorem pairwise_lt_filter_split {N : ℕ} {p : List (Fin N)}
    (hpw : p.Pairwise (· < ·)) (v : Fin N) (hv : v ∈ p) :
    p = p.filter (fun u => decide (u < v)) ++ v :: p.filter (fun u => decide (v < u)) := by
  induction p with
  | nil => cases hv
  | cons a as ih =>
    have hcons := List.pairwise_cons.mp hpw
    rcases List.mem_cons.mp hv with rfl | hvas
    · have hlt : as.filter (fun u => decide (u < v)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro u hu
        simp only [decide_eq_true_eq, not_lt]
        exact le_of_lt (hcons.left u hu)
      have hgt : as.filter (fun u => decide (v < u)) = as := by
        rw [List.filter_eq_self]
        intro u hu
        simp only [decide_eq_true_eq]
        exact hcons.left u hu
      simp only [List.filter_cons, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte,
        hlt, hgt, List.nil_append]
    · have hav : a < v := hcons.left v hvas
      have hne : ¬ (v < a) := not_lt.mpr hav.le
      simp only [List.filter_cons, decide_eq_true hav, decide_eq_false hne, ↓reduceIte,
        Bool.false_eq_true, List.cons_append]
      exact congrArg (a :: ·) (ih hcons.right hvas)

private theorem pairwise_lt_tail_swap {N : ℕ} {p q : List (Fin N)}
    (hp : p.Pairwise (· < ·)) (hq : q.Pairwise (· < ·)) (v : Fin N) :
    (p.filter (fun u => decide (u < v)) ++ v :: q.filter (fun u => decide (v < u))).Pairwise
      (· < ·) := by
  rw [List.pairwise_append]
  refine ⟨hp.filter _, ?_, ?_⟩
  · rw [List.pairwise_cons]
    refine ⟨fun u hu => ?_, hq.filter _⟩
    exact of_decide_eq_true (List.mem_filter.mp hu).right
  · intro a ha b hb
    have hav : a < v := of_decide_eq_true (List.mem_filter.mp ha).right
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact hav
    · exact hav.trans (of_decide_eq_true (List.mem_filter.mp hb').right)

private theorem head_tail_swap {N : ℕ} {p q : List (Fin N)}
    (hp : p.Pairwise (· < ·)) (v : Fin N) (hv : v ∈ p) :
    (p.filter (fun u => decide (u < v)) ++ v :: q.filter (fun u => decide (v < u))).head? =
      p.head? := by
  have hsp := pairwise_lt_filter_split hp v hv
  cases hpre : p.filter (fun u => decide (u < v)) with
  | nil =>
    rw [hpre, List.nil_append] at hsp
    rw [hsp]; rfl
  | cons a as =>
    rw [hpre, List.cons_append] at hsp
    rw [hsp]; rfl

private theorem getLast_tail_swap {N : ℕ} {p q : List (Fin N)}
    (hq : q.Pairwise (· < ·)) (v : Fin N) (hv : v ∈ q) :
    (p.filter (fun u => decide (u < v)) ++ v :: q.filter (fun u => decide (v < u))).getLast? =
      q.getLast? := by
  have hsq := pairwise_lt_filter_split hq v hv
  conv_rhs => rw [hsq]
  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v _),
    List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v _)]

private theorem filter_lt_tail_swap {N : ℕ} (p q : List (Fin N)) (v : Fin N) :
    (p.filter (fun u => decide (u < v)) ++ v :: q.filter (fun u => decide (v < u))).filter
      (fun u => decide (u < v)) = p.filter (fun u => decide (u < v)) := by
  rw [List.filter_append, List.filter_cons]
  have h1 : (p.filter (fun u => decide (u < v))).filter (fun u => decide (u < v)) =
      p.filter (fun u => decide (u < v)) :=
    List.filter_eq_self.mpr fun u hu => (List.mem_filter.mp hu).right
  have h2 : (q.filter (fun u => decide (v < u))).filter (fun u => decide (u < v)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro u hu
    have hvu : v < u := of_decide_eq_true (List.mem_filter.mp hu).right
    simp [not_lt.mpr hvu.le]
  simp [h1, h2]

private theorem filter_gt_tail_swap {N : ℕ} (p q : List (Fin N)) (v : Fin N) :
    (p.filter (fun u => decide (u < v)) ++ v :: q.filter (fun u => decide (v < u))).filter
      (fun u => decide (v < u)) = q.filter (fun u => decide (v < u)) := by
  rw [List.filter_append, List.filter_cons]
  have h1 : (p.filter (fun u => decide (u < v))).filter (fun u => decide (v < u)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro u hu
    have huv : u < v := of_decide_eq_true (List.mem_filter.mp hu).right
    simp [not_lt.mpr huv.le]
  have h2 : (q.filter (fun u => decide (v < u))).filter (fun u => decide (v < u)) =
      q.filter (fun u => decide (v < u)) :=
    List.filter_eq_self.mpr fun u hu => (List.mem_filter.mp hu).right
  simp [h1, h2]

private theorem mem_tail_swap_iff {N : ℕ} {p q : List (Fin N)}
    (v : Fin N) (hpv : v ∈ p) (u : Fin N) :
    u ∈ p.filter (fun x => decide (x < v)) ++ v :: q.filter (fun x => decide (v < x)) ↔
      (u ≤ v ∧ u ∈ p) ∨ (v < u ∧ u ∈ q) := by
  simp only [List.mem_append, List.mem_cons, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (⟨hup, huv⟩ | rfl | ⟨huq, hvu⟩)
    · exact Or.inl ⟨huv.le, hup⟩
    · exact Or.inl ⟨le_rfl, hpv⟩
    · exact Or.inr ⟨hvu, huq⟩
  · rintro (⟨huv, hup⟩ | ⟨hvu, huq⟩)
    · rcases eq_or_lt_of_le huv with rfl | hlt
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl ⟨hup, hlt⟩
    · exact Or.inr (Or.inr ⟨huq, hvu⟩)

private theorem dagPaths_eq_filter_len_one {N : ℕ} (s t : Fin N) :
    (dagPaths N s t).filter (fun p => p.length = 1) = if s = t then {[s]} else ∅ := by
  ext p
  simp only [Finset.mem_filter, mem_dagPaths_iff]
  split_ifs with hst
  · subst hst
    simp only [Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hh, _⟩, hlen⟩
      cases p with
      | nil => simp at hlen
      | cons a as =>
        cases as with
        | nil =>
          simp only [List.head?_cons, Option.some.injEq] at hh
          rw [hh]
        | cons _ _ => simp at hlen
    · rintro rfl; simp
  · simp only [Finset.notMem_empty, iff_false]
    rintro ⟨⟨_, hh, hl⟩, hlen⟩
    cases p with
    | nil => simp at hlen
    | cons a as =>
      cases as with
      | nil =>
        simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hh hl
        exact hst (hh.symm.trans hl)
      | cons _ _ => simp at hlen

private theorem matrix_pow_eq_sum_dagPaths_len {R : Type u} [CommRing R] {N : ℕ}
    (w : Fin N → Fin N → R) (hdag : ∀ i j : Fin N, j ≤ i → w i j = 0) :
    ∀ r : ℕ, ∀ s t : Fin N,
      (Matrix.of w ^ r) s t =
        ∑ p ∈ (dagPaths N s t).filter (fun p => p.length = r + 1), dagPathWeight w p
  | 0, s, t => by
    rw [pow_zero, Matrix.one_apply, dagPaths_eq_filter_len_one]
    split_ifs <;> simp [dagPathWeight]
  | r + 1, s, t => by
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [Matrix.of_apply, matrix_pow_eq_sum_dagPaths_len w hdag r]
    let step (u : Fin N) : Finset (List (Fin N)) :=
      if s < u then
        ((dagPaths N u t).filter (fun q => q.length = r + 1)).map
          ⟨fun q => s :: q, List.cons_injective⟩
      else ∅
    have hterm : ∀ u : Fin N,
        w s u * (∑ q ∈ (dagPaths N u t).filter (fun q => q.length = r + 1), dagPathWeight w q) =
          ∑ p ∈ step u, dagPathWeight w p := by
      intro u
      by_cases hsu : s < u
      · simp only [step, hsu, ↓reduceIte, Finset.sum_map, Function.Embedding.coeFn_mk,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hq' := (Finset.mem_filter.mp hq).left
        have hhead := (mem_dagPaths_iff.mp hq').right.left
        cases q with
        | nil => simp at hhead
        | cons u' qs =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          rfl
      · have hle : u ≤ s := not_lt.mp hsu
        simp [step, hsu, hdag s u hle]
    simp_rw [hterm]
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin N)) : Set (Fin N)) step := by
      intro u₁ _ u₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p h1 h2
      by_cases hs1 : s < u₁
      · by_cases hs2 : s < u₂
        · simp only [step, hs1, hs2, ↓reduceIte, Finset.mem_map, Function.Embedding.coeFn_mk,
            Finset.mem_filter, mem_dagPaths_iff] at h1 h2
          rcases h1 with ⟨q₁, ⟨⟨_, hh₁, _⟩, _⟩, rfl⟩
          rcases h2 with ⟨q₂, ⟨⟨_, hh₂, _⟩, _⟩, heq⟩
          have hqeq : q₂ = q₁ := (List.cons.inj heq).right
          rw [hqeq] at hh₂
          exact hne (Option.some.inj (hh₁.symm.trans hh₂))
        · simp [step, hs2] at h2
      · simp [step, hs1] at h1
    rw [← Finset.sum_biUnion hdisj]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, mem_dagPaths_iff]
    constructor
    · rintro ⟨u, hu⟩
      by_cases hsu : s < u
      · simp only [step, hsu, ↓reduceIte, Finset.mem_map, Function.Embedding.coeFn_mk,
          Finset.mem_filter, mem_dagPaths_iff] at hu
        rcases hu with ⟨q, ⟨⟨hqpw, hqh, hql⟩, hqlen⟩, rfl⟩
        refine ⟨⟨?_, rfl, ?_⟩, by simp [hqlen]⟩
        · rw [List.pairwise_cons]
          refine ⟨fun v hv => ?_, hqpw⟩
          cases q with
          | nil => cases hv
          | cons u' qs =>
            simp only [List.head?_cons, Option.some.injEq] at hqh
            subst hqh
            rcases List.mem_cons.mp hv with rfl | hv'
            · exact hsu
            · exact hsu.trans ((List.pairwise_cons.mp hqpw).left v hv')
        · cases q with
          | nil => simp at hqh
          | cons u' qs => simpa using hql
      · simp [step, hsu] at hu
    · rintro ⟨⟨hpw, hh, hl⟩, hlen⟩
      cases p with
      | nil => simp at hlen
      | cons a as =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        cases as with
        | nil => simp at hlen
        | cons u qs =>
          have hcons := List.pairwise_cons.mp hpw
          have hsu : a < u := hcons.left u (List.mem_cons_self ..)
          refine ⟨u, ?_⟩
          simp only [step, hsu, ↓reduceIte, Finset.mem_map, Function.Embedding.coeFn_mk,
            Finset.mem_filter, mem_dagPaths_iff]
          exact ⟨u :: qs, ⟨⟨hcons.right, rfl, by simpa using hl⟩,
            by simp only [List.length_cons] at hlen ⊢; omega⟩, rfl⟩

/-- Exact matrix-resolvent characterization of `dagPathWeightSum`. -/
theorem dagPathWeightSum_eq_geom_sum_and_mul_inv {R : Type u} [CommRing R] {N : ℕ}
    (w : Fin N → Fin N → R) (hdag : ∀ i j : Fin N, j ≤ i → w i j = 0) :
    Matrix.of w ^ N = 0 ∧
      Matrix.of (dagPathWeightSum w) = ∑ r ∈ Finset.range N, Matrix.of w ^ r ∧
      (1 - Matrix.of w) * Matrix.of (dagPathWeightSum w) = 1 := by
  have hpowN : Matrix.of w ^ N = 0 := by
    ext s t
    rw [matrix_pow_eq_sum_dagPaths_len w hdag N s t, Matrix.zero_apply]
    have hempty : (dagPaths N s t).filter (fun p => p.length = N + 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp hlen
      have hnodup : p.Nodup := (mem_dagPaths_iff.mp hp).left.imp ne_of_lt
      have hle : p.length ≤ N := by
        simpa [Fintype.card_fin] using hnodup.length_le_card
      omega
    rw [hempty, Finset.sum_empty]
  have hgeom : Matrix.of (dagPathWeightSum w) = ∑ r ∈ Finset.range N, Matrix.of w ^ r := by
    ext s t
    rw [Matrix.of_apply, Matrix.sum_apply]
    simp_rw [matrix_pow_eq_sum_dagPaths_len w hdag]
    have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ)
        (fun r => (dagPaths N s t).filter (fun p => p.length = r + 1)) := by
      intro r₁ _ r₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p h1 h2
      have l1 := (Finset.mem_filter.mp h1).right
      have l2 := (Finset.mem_filter.mp h2).right
      omega
    rw [← Finset.sum_biUnion hdisj]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hp
      have hinfo := mem_dagPaths_iff.mp hp
      have hnodup : p.Nodup := hinfo.left.imp ne_of_lt
      have hle : p.length ≤ N := by simpa [Fintype.card_fin] using hnodup.length_le_card
      have hpos : 1 ≤ p.length := by
        cases p with
        | nil => simp at hinfo
        | cons _ _ => simp
      exact ⟨p.length - 1, by omega, hp, by omega⟩
    · rintro ⟨_, _, hp, _⟩; exact hp
  have hinv : (1 - Matrix.of w) * Matrix.of (dagPathWeightSum w) = 1 := by
    rw [hgeom, sub_mul, one_mul, Finset.mul_sum]
    have htele : ∀ m : ℕ,
        (∑ r ∈ Finset.range m, Matrix.of w ^ r) -
          (∑ r ∈ Finset.range m, Matrix.of w * Matrix.of w ^ r) = 1 - Matrix.of w ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ← pow_succ']
        have h1 : (∑ x ∈ Finset.range m, Matrix.of w ^ x) + Matrix.of w ^ m -
            ((∑ x ∈ Finset.range m, Matrix.of w * Matrix.of w ^ x) + Matrix.of w ^ (m + 1)) =
            ((∑ x ∈ Finset.range m, Matrix.of w ^ x) -
              ∑ x ∈ Finset.range m, Matrix.of w * Matrix.of w ^ x) +
              (Matrix.of w ^ m - Matrix.of w ^ (m + 1)) := by abel
        rw [h1, ih]
        abel
    rw [htele N, hpowN, sub_zero]
  exact ⟨hpowN, hgeom, hinv⟩

/-- Duplicate source or sink vanishing of `nonIntersectingPathTuples`. -/
theorem nonIntersectingPathTuples_eq_empty_of_not_injective (N : ℕ) {k : ℕ}
    (a b : Fin k → Fin N) (h : ¬ Function.Injective a ∨ ¬ Function.Injective b) :
    nonIntersectingPathTuples N a b = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro P hP
  have hpi := (Finset.mem_filter.mp hP).left
  have hdisj := (Finset.mem_filter.mp hP).right
  have hkill : ∀ f : Fin k → Fin N, ¬ Function.Injective f → (∀ r, f r ∈ P r) → False := by
    intro f hnf hmem
    rw [Function.Injective] at hnf
    push Not at hnf
    obtain ⟨i, j, hfij, hne⟩ := hnf
    exact hdisj i j hne (f i) (hmem i) (hfij ▸ hmem j)
  rcases h with ha | hb
  · exact hkill a ha fun r =>
      List.mem_of_head? (mem_dagPaths_iff.mp ((Fintype.mem_piFinset.mp hpi) r)).right.left
  · exact hkill b hb fun r =>
      List.mem_of_getLast? (mem_dagPaths_iff.mp ((Fintype.mem_piFinset.mp hpi) r)).right.right

private def lgvBadVerts {N k : ℕ} (P : Fin k → List (Fin N)) : Finset (Fin N) :=
  Finset.univ.filter fun v => ∃ i j : Fin k, i ≠ j ∧ v ∈ P i ∧ v ∈ P j

private def lgvHitsAt {N k : ℕ} (P : Fin k → List (Fin N)) (v : Fin N) : Finset (Fin k) :=
  Finset.univ.filter fun i => v ∈ P i

private def lgvSwapTuple {N k : ℕ} (v : Fin N) (i j : Fin k)
    (P : Fin k → List (Fin N)) : Fin k → List (Fin N) := fun r =>
  if r = i then
    (P i).filter (fun u => decide (u < v)) ++ v :: (P j).filter (fun u => decide (v < u))
  else if r = j then
    (P j).filter (fun u => decide (u < v)) ++ v :: (P i).filter (fun u => decide (v < u))
  else P r

private theorem lgvBadVerts_swapTuple {N k : ℕ} {v : Fin N} {i j : Fin k} (hij : i ≠ j)
    {P : Fin k → List (Fin N)} (hvi : v ∈ P i) (hvj : v ∈ P j) :
    lgvBadVerts (lgvSwapTuple v i j P) = lgvBadVerts P ∧
      lgvHitsAt (lgvSwapTuple v i j P) v = lgvHitsAt P v := by
  have hmem_eq : ∀ u : Fin N, ∀ r : Fin k,
      u ∈ lgvSwapTuple v i j P r ↔
        if u ≤ v then u ∈ P r else u ∈ P (Equiv.swap i j r) := by
    intro u r
    by_cases hri : r = i
    · subst hri
      simp only [lgvSwapTuple, ↓reduceIte, Equiv.swap_apply_left]
      rw [mem_tail_swap_iff v hvi u]
      split_ifs with huv
      · exact ⟨fun h => h.elim (fun h1 => h1.right) (fun h2 => absurd h2.left (not_lt.mpr huv)),
          fun h => Or.inl ⟨huv, h⟩⟩
      · have hvu : v < u := lt_of_not_ge huv
        exact ⟨fun h => h.elim (fun h1 => absurd h1.left huv) (fun h2 => h2.right),
          fun h => Or.inr ⟨hvu, h⟩⟩
    · by_cases hrj : r = j
      · subst hrj
        simp only [lgvSwapTuple, hri, ↓reduceIte, Equiv.swap_apply_right]
        rw [mem_tail_swap_iff v hvj u]
        split_ifs with huv
        · exact ⟨fun h => h.elim (fun h1 => h1.right) (fun h2 => absurd h2.left (not_lt.mpr huv)),
            fun h => Or.inl ⟨huv, h⟩⟩
        · have hvu : v < u := lt_of_not_ge huv
          exact ⟨fun h => h.elim (fun h1 => absurd h1.left huv) (fun h2 => h2.right),
            fun h => Or.inr ⟨hvu, h⟩⟩
      · simp [lgvSwapTuple, hri, hrj, Equiv.swap_apply_of_ne_of_ne hri hrj]
  refine ⟨?_, ?_⟩
  · ext u
    simp only [lgvBadVerts, Finset.mem_filter, Finset.mem_univ, true_and, hmem_eq]
    by_cases huv : u ≤ v
    · simp [huv]
    · simp only [huv, ↓reduceIte]
      constructor
      · rintro ⟨r₁, r₂, hne, h1, h2⟩
        exact ⟨Equiv.swap i j r₁, Equiv.swap i j r₂,
          (Equiv.swap i j).injective.ne hne, h1, h2⟩
      · rintro ⟨r₁, r₂, hne, h1, h2⟩
        refine ⟨Equiv.swap i j r₁, Equiv.swap i j r₂,
          (Equiv.swap i j).injective.ne hne, ?_, ?_⟩
        · simpa using h1
        · simpa using h2
  · ext r
    simp only [lgvHitsAt, Finset.mem_filter, Finset.mem_univ, true_and, hmem_eq, le_rfl, ↓reduceIte]

private theorem lgvSwapTuple_involutive {N k : ℕ} {v : Fin N} {i j : Fin k} (hij : i ≠ j)
    {P : Fin k → List (Fin N)} (hpi : (P i).Pairwise (· < ·)) (hpj : (P j).Pairwise (· < ·))
    (hvi : v ∈ P i) (hvj : v ∈ P j) :
    lgvSwapTuple v i j (lgvSwapTuple v i j P) = P := by
  funext r
  by_cases hri : r = i
  · subst hri
    simp only [lgvSwapTuple, ↓reduceIte, hij.symm]
    rw [filter_lt_tail_swap, filter_gt_tail_swap]
    exact (pairwise_lt_filter_split hpi v hvi).symm
  · by_cases hrj : r = j
    · subst hrj
      simp only [lgvSwapTuple, hri, ↓reduceIte]
      rw [filter_lt_tail_swap, filter_gt_tail_swap]
      exact (pairwise_lt_filter_split hpj v hvj).symm
    · simp [lgvSwapTuple, hri, hrj]

private theorem prod_dagPathWeight_swapTuple {R : Type u} [CommRing R] {N k : ℕ}
    (w : Fin N → Fin N → R) {v : Fin N} {i j : Fin k} (hij : i ≠ j)
    {P : Fin k → List (Fin N)} (hpi : (P i).Pairwise (· < ·)) (hpj : (P j).Pairwise (· < ·))
    (hvi : v ∈ P i) (hvj : v ∈ P j) :
    (∏ r : Fin k, dagPathWeight w (lgvSwapTuple v i j P r)) =
      ∏ r : Fin k, dagPathWeight w (P r) := by
  let S : Finset (Fin k) := (Finset.univ.erase i).erase j
  have hi_mem : i ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ i
  have hj_mem : j ∈ (Finset.univ : Finset (Fin k)).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase Finset.univ _ hi_mem,
    ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem,
    ← Finset.mul_prod_erase Finset.univ _ hi_mem,
    ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
  have hrest : (∏ r ∈ S, dagPathWeight w (lgvSwapTuple v i j P r)) =
      ∏ r ∈ S, dagPathWeight w (P r) := by
    refine Finset.prod_congr rfl fun r hr => ?_
    have hrj : r ≠ j := (Finset.mem_erase.mp hr).left
    have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).right).left
    simp [lgvSwapTuple, hri, hrj]
  change dagPathWeight w (lgvSwapTuple v i j P i) *
      (dagPathWeight w (lgvSwapTuple v i j P j) *
        ∏ r ∈ S, dagPathWeight w (lgvSwapTuple v i j P r)) =
    dagPathWeight w (P i) * (dagPathWeight w (P j) * ∏ r ∈ S, dagPathWeight w (P r))
  rw [hrest, ← mul_assoc, ← mul_assoc]
  congr 1
  simp only [lgvSwapTuple, ↓reduceIte, hij.symm]
  conv_rhs => rw [pairwise_lt_filter_split hpi v hvi, pairwise_lt_filter_split hpj v hvj]
  have hw1 := dagPathWeight_append_cons w ((P i).filter fun u => decide (u < v)) v
    ((P j).filter fun u => decide (v < u))
  have hw2 := dagPathWeight_append_cons w ((P j).filter fun u => decide (u < v)) v
    ((P i).filter fun u => decide (v < u))
  have hw3 := dagPathWeight_append_cons w ((P i).filter fun u => decide (u < v)) v
    ((P i).filter fun u => decide (v < u))
  have hw4 := dagPathWeight_append_cons w ((P j).filter fun u => decide (u < v)) v
    ((P j).filter fun u => decide (v < u))
  rw [hw1, hw2, hw3, hw4]
  ring

private def lgvPick {N k : ℕ} (P : Fin k → List (Fin N)) : Option (Fin N × Fin k × Fin k) :=
  if hv : (lgvBadVerts P).Nonempty then
    let v := (lgvBadVerts P).min' hv
    let S := lgvHitsAt P v
    if hS : S.Nonempty then
      let i := S.min' hS
      if hS' : (S.erase i).Nonempty then
        some (v, i, (S.erase i).min' hS')
      else none
    else none
  else none

private theorem lgvPick_spec {N k : ℕ} {P : Fin k → List (Fin N)}
    (hbad : (lgvBadVerts P).Nonempty) :
    ∃ v i j, lgvPick P = some (v, i, j) ∧ i < j ∧ v ∈ P i ∧ v ∈ P j := by
  set v := (lgvBadVerts P).min' hbad
  have hv_mem : v ∈ lgvBadVerts P := Finset.min'_mem _ hbad
  obtain ⟨r₁, r₂, hne, h1, h2⟩ := (Finset.mem_filter.mp hv_mem).right
  have hS : (lgvHitsAt P v).Nonempty := ⟨r₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
  set i := (lgvHitsAt P v).min' hS
  have hi_mem : i ∈ lgvHitsAt P v := Finset.min'_mem _ hS
  have hS' : ((lgvHitsAt P v).erase i).Nonempty := by
    by_cases hr₁ : r₁ = i
    · exact ⟨r₂, Finset.mem_erase.mpr
        ⟨hr₁ ▸ hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩⟩
    · exact ⟨r₁, Finset.mem_erase.mpr ⟨hr₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩⟩
  set j := ((lgvHitsAt P v).erase i).min' hS'
  have hj_erase : j ∈ (lgvHitsAt P v).erase i := Finset.min'_mem _ hS'
  have hj_ne : j ≠ i := (Finset.mem_erase.mp hj_erase).left
  have hj_mem : j ∈ lgvHitsAt P v := (Finset.mem_erase.mp hj_erase).right
  have hij : i < j := lt_of_le_of_ne (Finset.min'_le _ j hj_mem) hj_ne.symm
  refine ⟨v, i, j, ?_, hij,
    (Finset.mem_filter.mp hi_mem).right, (Finset.mem_filter.mp hj_mem).right⟩
  simp only [lgvPick, hbad, hS, hS', ↓reduceDIte, v, i, j]

/-- **Lindström–Gessel–Viennot All-`CommRing` Non-Intersecting Path Determinant Theorem.** -/
theorem det_dagPathWeightSum_eq_sum_nonIntersecting {R : Type u} [CommRing R] {N k : ℕ}
    (w : Fin N → Fin N → R) (a b : Fin k → Fin N) :
    Matrix.det (Matrix.of fun i j : Fin k => dagPathWeightSum w (a i) (b j)) =
      ∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ •
        ∑ P ∈ nonIntersectingPathTuples N a (b ∘ σ), ∏ i : Fin k, dagPathWeight w (P i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  have hprod : ∀ σ : Equiv.Perm (Fin k),
      (∏ i : Fin k,
          (Matrix.of fun r c : Fin k => dagPathWeightSum w (a r) (b c)).transpose (σ i) i) =
        ∑ P ∈ Fintype.piFinset (fun i : Fin k => dagPaths N (a i) (b (σ i))),
          ∏ i : Fin k, dagPathWeight w (P i) := fun σ => by
    simp only [Matrix.transpose_apply, Matrix.of_apply, dagPathWeightSum]
    rw [Finset.prod_univ_sum]
  simp_rw [hprod]
  let All : Finset (Σ σ : Equiv.Perm (Fin k), (Fin k → List (Fin N))) :=
    Finset.univ.sigma fun σ => Fintype.piFinset fun i => dagPaths N (a i) (b (σ i))
  let isNI (P : Fin k → List (Fin N)) : Prop :=
    ∀ i j : Fin k, i ≠ j → ∀ v : Fin N, v ∈ P i → v ∉ P j
  let term (x : Σ σ : Equiv.Perm (Fin k), (Fin k → List (Fin N))) : R :=
    Equiv.Perm.sign x.fst • ∏ i : Fin k, dagPathWeight w (x.snd i)
  have hsplit_sigma :
      (∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ •
        ∑ P ∈ Fintype.piFinset (fun i => dagPaths N (a i) (b (σ i))),
          ∏ i : Fin k, dagPathWeight w (P i)) =
      ∑ x ∈ All, term x := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.smul_sum]
  have hgood_eq :
      (∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ •
        ∑ P ∈ nonIntersectingPathTuples N a (b ∘ σ), ∏ i : Fin k, dagPathWeight w (P i)) =
      ∑ x ∈ All.filter (fun x => isNI x.snd), term x := by
    have hf : All.filter (fun x => isNI x.snd) =
        Finset.univ.sigma fun σ : Equiv.Perm (Fin k) => nonIntersectingPathTuples N a (b ∘ σ) := by
      ext ⟨σ, P⟩
      simp only [All, nonIntersectingPathTuples, isNI, Function.comp_apply, Finset.mem_filter,
        Finset.mem_sigma, Finset.mem_univ, true_and]
    rw [hf, Finset.sum_sigma]
    exact Finset.sum_congr rfl fun _ _ => Finset.smul_sum
  rw [hsplit_sigma, hgood_eq]
  rw [← Finset.sum_filter_add_sum_filter_not All (fun x => isNI x.snd) term]
  suffices hbad0 : ∑ x ∈ All.filter (fun x => ¬ isNI x.snd), term x = 0 by
    rw [hbad0, add_zero]
  let Bad := All.filter (fun x => ¬ isNI x.snd)
  have hBad_ne : ∀ x ∈ Bad, (lgvBadVerts x.snd).Nonempty := by
    intro x hx
    have hnot := (Finset.mem_filter.mp hx).right
    by_contra hempty
    apply hnot
    intro i j hij v hvi hvj
    exact hempty ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, j, hij, hvi, hvj⟩⟩
  let inv (x : Σ σ : Equiv.Perm (Fin k), (Fin k → List (Fin N))) :
      Σ σ : Equiv.Perm (Fin k), (Fin k → List (Fin N)) :=
    match lgvPick x.snd with
    | some (v, i, j) => ⟨x.fst * Equiv.swap i j, lgvSwapTuple v i j x.snd⟩
    | none => x
  let isPos (x : Σ σ : Equiv.Perm (Fin k), (Fin k → List (Fin N))) : Prop :=
    match lgvPick x.snd with
    | some (_, i, j) => x.fst i < x.fst j
    | none => False
  have : DecidablePred isPos := fun x => by
    dsimp only [isPos]
    cases lgvPick x.snd with
    | none => exact instDecidableFalse
    | some t => exact inferInstanceAs (Decidable (x.fst t.snd.fst < x.fst t.snd.snd))
  have hinv_props : ∀ x ∈ Bad,
      inv x ∈ Bad ∧
      inv (inv x) = x ∧
      (isPos x ↔ ¬ isPos (inv x)) ∧
      term (inv x) = -term x := by
    intro x hx
    have hxAll : x ∈ All := (Finset.mem_filter.mp hx).left
    have hpi : ∀ r : Fin k, x.snd r ∈ dagPaths N (a r) (b (x.fst r)) :=
      Fintype.mem_piFinset.mp (Finset.mem_sigma.mp hxAll).right
    obtain ⟨v, i, j, hpick, hij, hvi, hvj⟩ := lgvPick_spec (hBad_ne x hx)
    have hpi_pw := (mem_dagPaths_iff.mp (hpi i)).left
    have hpj_pw := (mem_dagPaths_iff.mp (hpi j)).left
    have hinv_eq : inv x = ⟨x.fst * Equiv.swap i j, lgvSwapTuple v i j x.snd⟩ := by
      simp [inv, hpick]
    have hbad_inv : lgvBadVerts (lgvSwapTuple v i j x.snd) = lgvBadVerts x.snd ∧
        lgvHitsAt (lgvSwapTuple v i j x.snd) v = lgvHitsAt x.snd v :=
      lgvBadVerts_swapTuple hij.ne hvi hvj
    have hpick_inv : lgvPick (lgvSwapTuple v i j x.snd) = some (v, i, j) := by
      have hv_orig : (lgvBadVerts x.snd).Nonempty := hBad_ne x hx
      have hbad_eq : lgvBadVerts (lgvSwapTuple v i j x.snd) = lgvBadVerts x.snd := hbad_inv.left
      have hv_new : (lgvBadVerts (lgvSwapTuple v i j x.snd)).Nonempty := hbad_eq ▸ hv_orig
      have hmin_v : (lgvBadVerts (lgvSwapTuple v i j x.snd)).min' hv_new =
          (lgvBadVerts x.snd).min' hv_orig := by
        congr 1
      have hmin_eq : (lgvBadVerts x.snd).min' hv_orig = v := by
        simp only [lgvPick, hv_orig, ↓reduceDIte] at hpick
        split_ifs at hpick with h1 h2
        · exact (Prod.mk.inj (Option.some.inj hpick)).left
      have hhits_eq : lgvHitsAt (lgvSwapTuple v i j x.snd) ((lgvBadVerts x.snd).min' hv_orig) =
          lgvHitsAt x.snd ((lgvBadVerts x.snd).min' hv_orig) := by
        rw [hmin_eq, hbad_inv.right]
      simp only [lgvPick, hv_orig, hv_new, ↓reduceDIte] at hpick ⊢
      rw [hmin_v, hhits_eq]
      exact hpick
    have hinv_All : inv x ∈ All := by
      rw [hinv_eq]
      refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr fun r => ?_⟩
      by_cases hri : r = i
      · subst hri
        simp only [lgvSwapTuple, ↓reduceIte, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        rw [mem_dagPaths_iff]
        exact ⟨pairwise_lt_tail_swap hpi_pw hpj_pw v,
          (head_tail_swap hpi_pw v hvi).trans (mem_dagPaths_iff.mp (hpi r)).right.left,
          (getLast_tail_swap hpj_pw v hvj).trans (mem_dagPaths_iff.mp (hpi j)).right.right⟩
      · by_cases hrj : r = j
        · subst hrj
          simp only [lgvSwapTuple, hri, ↓reduceIte, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
          rw [mem_dagPaths_iff]
          exact ⟨pairwise_lt_tail_swap hpj_pw hpi_pw v,
            (head_tail_swap hpj_pw v hvj).trans (mem_dagPaths_iff.mp (hpi r)).right.left,
            (getLast_tail_swap hpi_pw v hvi).trans (mem_dagPaths_iff.mp (hpi i)).right.right⟩
        · simp only [lgvSwapTuple, hri, hrj, ↓reduceIte, Equiv.Perm.mul_apply,
            Equiv.swap_apply_of_ne_of_ne hri hrj]
          exact hpi r
    have hinv_Bad : inv x ∈ Bad := by
      refine Finset.mem_filter.mpr ⟨hinv_All, ?_⟩
      intro hni
      have hv_mem : v ∈ lgvBadVerts (inv x).snd := by
        rw [hinv_eq, hbad_inv.left]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, j, hij.ne, hvi, hvj⟩
      obtain ⟨r₁, r₂, hne, h1, h2⟩ := (Finset.mem_filter.mp hv_mem).right
      exact hni r₁ r₂ hne v h1 h2
    have hinv_invol : inv (inv x) = x := by
      rw [hinv_eq]
      dsimp only [inv]
      rw [hpick_inv]
      cases x with
      | mk σ P =>
        dsimp only at hpi_pw hpj_pw hvi hvj ⊢
        congr 1
        · rw [mul_assoc, Equiv.swap_mul_self, mul_one]
        · exact lgvSwapTuple_involutive hij.ne hpi_pw hpj_pw hvi hvj
    have hpos_flip : isPos x ↔ ¬ isPos (inv x) := by
      dsimp only [isPos]
      rw [hinv_eq, hpick, hpick_inv]
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      have hne : x.fst i ≠ x.fst j := x.fst.injective.ne hij.ne
      constructor
      · intro h; exact not_lt.mpr h.le
      · intro h; exact lt_of_le_of_ne (not_lt.mp h) hne
    have hterm_neg : term (inv x) = -term x := by
      dsimp only [term]
      rw [hinv_eq]
      dsimp only
      rw [prod_dagPathWeight_swapTuple w hij.ne hpi_pw hpj_pw hvi hvj,
        map_mul, Equiv.Perm.sign_swap hij.ne, mul_neg_one]
      simp only [Units.smul_def, Units.val_neg, neg_zsmul]
    exact ⟨hinv_Bad, hinv_invol, hpos_flip, hterm_neg⟩
  rw [← Finset.sum_filter_add_sum_filter_not Bad isPos term]
  have hneg_sum : ∑ x ∈ Bad.filter (fun x => ¬ isPos x), term x =
      ∑ x ∈ Bad.filter isPos, (-term x) := by
    refine (Finset.sum_bij (fun x _ => inv x) ?_ ?_ ?_ ?_).symm
    · intro x hx
      have hp := hinv_props x (Finset.mem_filter.mp hx).left
      exact Finset.mem_filter.mpr ⟨hp.left, hp.right.right.left.mp (Finset.mem_filter.mp hx).right⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := (hinv_props x₁ (Finset.mem_filter.mp hx₁).left).right.left
      have h2 := (hinv_props x₂ (Finset.mem_filter.mp hx₂).left).right.left
      rw [← h1, ← h2, heq]
    · intro y hy
      have hp := hinv_props y (Finset.mem_filter.mp hy).left
      have hy_not := (Finset.mem_filter.mp hy).right
      exact ⟨inv y, Finset.mem_filter.mpr ⟨hp.left,
        by_contra fun h => hy_not (hp.right.right.left.mpr h)⟩, hp.right.left⟩
    · intro x hx
      exact (hinv_props x (Finset.mem_filter.mp hx).left).right.right.right.symm
  rw [hneg_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun x _ => add_neg_cancel (term x)

/-- Planar / LGV-compatible unsigned corollary. -/
theorem det_dagPathWeightSum_eq_nonIntersecting_of_compatible {R : Type u} [CommRing R] {N k : ℕ}
    (w : Fin N → Fin N → R) (a b : Fin k → Fin N)
    (hcompat : ∀ σ : Equiv.Perm (Fin k), σ ≠ 1 →
      ∀ P ∈ nonIntersectingPathTuples N a (b ∘ σ), ∏ i : Fin k, dagPathWeight w (P i) = 0) :
    Matrix.det (Matrix.of fun i j : Fin k => dagPathWeightSum w (a i) (b j)) =
      ∑ P ∈ nonIntersectingPathTuples N a b, ∏ i : Fin k, dagPathWeight w (P i) := by
  rw [det_dagPathWeightSum_eq_sum_nonIntersecting, Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
  · simp
  · intro σ _ hne
    rw [Finset.sum_eq_zero (hcompat σ hne), smul_zero]
  · intro h; exact absurd (Finset.mem_univ 1) h

end LGVProofs

/-! ### 2. Step-restricted (`List.IsChain`) DAG paths and non-intersecting helpers -/

/-- Path weight vanishes when `p` is not a valid `step`-chain and off-step arcs have weight `0`. -/
theorem dagPathWeight_eq_zero_of_not_isChain {R : Type u} [CommRing R] {N : ℕ}
    {w : Fin N → Fin N → R} {step : Fin N → Fin N → Prop}
    (hzero : ∀ u v : Fin N, ¬ step u v → w u v = 0) :
    ∀ p : List (Fin N), ¬ p.IsChain step → dagPathWeight w p = 0
  | [], h => absurd List.IsChain.nil h
  | [_], h => absurd (List.IsChain.singleton _) h
  | u :: v :: rest, h => by
    rw [List.isChain_cons_cons] at h
    rw [dagPathWeight]
    by_cases huv : step u v
    · have hrest : ¬ (v :: rest).IsChain step := fun hr => h ⟨huv, hr⟩
      rw [dagPathWeight_eq_zero_of_not_isChain hzero (v :: rest) hrest, mul_zero]
    · rw [hzero u v huv, zero_mul]

/-- Restricting `dagPathWeightSum` to `step`-chains when off-step arcs have weight `0`. -/
theorem dagPathWeightSum_eq_sum_isChain {R : Type u} [CommRing R] {N : ℕ}
    {w : Fin N → Fin N → R} (step : Fin N → Fin N → Prop) [DecidableRel step]
    (hzero : ∀ u v : Fin N, ¬ step u v → w u v = 0) (s t : Fin N) :
    dagPathWeightSum w s t =
      ∑ p ∈ (dagPaths N s t).filter (fun p => p.IsChain step), dagPathWeight w p := by
  rw [dagPathWeightSum]
  refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
  intro p hp hnot
  simp only [Finset.mem_filter, hp, true_and] at hnot
  exact dagPathWeight_eq_zero_of_not_isChain hzero p hnot

private theorem prod_dagPathWeight_eq_zero_of_not_forall_isChain {R : Type u} [CommRing R]
    {N k : ℕ} {w : Fin N → Fin N → R} {step : Fin N → Fin N → Prop}
    (hzero : ∀ u v : Fin N, ¬ step u v → w u v = 0)
    {P : Fin k → List (Fin N)} (hnot : ¬ ∀ i : Fin k, (P i).IsChain step) :
    ∏ i : Fin k, dagPathWeight w (P i) = 0 := by
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  exact Finset.prod_eq_zero (Finset.mem_univ i) (dagPathWeight_eq_zero_of_not_isChain hzero _ hi)

private theorem strictMono_perm_eq_one {k : ℕ} {σ : Equiv.Perm (Fin k)} (h : StrictMono σ) :
    σ = 1 := by
  have hall : ∀ m : ℕ, ∀ x : Fin k, x.val < m → σ x = x := by
    intro m
    induction m with
    | zero => intro x hx; omega
    | succ m ih =>
      intro x hx
      by_cases hlt : x.val < m
      · exact ih x hlt
      · have hxm : x.val = m := by omega
        have hge : x ≤ σ x := h.id_le x
        by_contra hne
        have hlt_sx : x < σ x := lt_of_le_of_ne hge (Ne.symm hne)
        have hsym_lt : σ.symm x < x := by
          by_contra hge2
          have hlt2 : x < σ.symm x := lt_of_le_of_ne (not_lt.mp hge2) fun heq =>
            hlt_sx.ne (by simpa using (congrArg σ heq).symm)
          have h1 := h hlt2
          rw [Equiv.apply_symm_apply] at h1
          exact not_lt.mpr hge h1
        have hval_lt : (σ.symm x).val < m := hxm ▸ hsym_lt
        have hfix := ih (σ.symm x) hval_lt
        rw [Equiv.apply_symm_apply] at hfix
        exact hlt_sx.ne (by simpa using (congrArg σ hfix).symm)
  ext i
  exact congrArg Fin.val (hall k i i.isLt)

private theorem exists_inversion_of_perm_ne_one {k : ℕ} {σ : Equiv.Perm (Fin k)} (hσ : σ ≠ 1) :
    ∃ i j : Fin k, i < j ∧ σ j < σ i := by
  by_contra hno
  apply hσ
  apply strictMono_perm_eq_one
  intro i j hij
  by_contra hle
  have hlt : σ j < σ i := lt_of_le_of_ne (not_lt.mp hle) (σ.injective.ne hij.ne.symm)
  exact hno ⟨i, j, hij, hlt⟩

/-- Unsigned LGV specialization to `step`-chains ruling out every permutation inversion. -/
theorem det_dagPathWeightSum_eq_sum_nonIntersecting_isChain
    {R : Type u} [CommRing R] {N k : ℕ}
    (w : Fin N → Fin N → R) (step : Fin N → Fin N → Prop) [DecidableRel step]
    (hzero : ∀ u v : Fin N, ¬ step u v → w u v = 0)
    (A B : Fin k → Fin N)
    (hno_inv : ∀ (σ : Equiv.Perm (Fin k)) (i j : Fin k), i < j → σ j < σ i →
      ∀ P ∈ nonIntersectingPathTuples N A (B ∘ σ),
        (∀ r : Fin k, (P r).IsChain step) → False) :
    Matrix.det (Matrix.of fun i j : Fin k => dagPathWeightSum w (A i) (B j)) =
      ∑ P ∈ (nonIntersectingPathTuples N A B).filter (fun P => ∀ r : Fin k, (P r).IsChain step),
        ∏ r : Fin k, dagPathWeight w (P r) := by
  have hcompat : ∀ σ : Equiv.Perm (Fin k), σ ≠ 1 →
      ∀ P ∈ nonIntersectingPathTuples N A (B ∘ σ), ∏ r : Fin k, dagPathWeight w (P r) = 0 := by
    intro σ hσ P hP
    by_cases hall : ∀ r : Fin k, (P r).IsChain step
    · obtain ⟨i, j, hij, hσji⟩ := exists_inversion_of_perm_ne_one hσ
      exact False.elim (hno_inv σ i j hij hσji P hP hall)
    · exact prod_dagPathWeight_eq_zero_of_not_forall_isChain hzero hall
  rw [det_dagPathWeightSum_eq_nonIntersecting_of_compatible w A B hcompat]
  refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
  intro P hP hnot
  simp only [Finset.mem_filter, hP, true_and] at hnot
  exact prod_dagPathWeight_eq_zero_of_not_forall_isChain hzero hnot

/-- Extracting pairwise disjointness between paths `j` and `i` (`i < j`) from
`nonIntersectingPathTuples`. -/
theorem nonIntersecting_disjoint_of_lt {N k : ℕ} {a b : Fin k → Fin N}
    {P : Fin k → List (Fin N)} (hP : P ∈ nonIntersectingPathTuples N a b)
    {i j : Fin k} (hij : i < j) {p q : List (Fin N)} (hp : P j = p) (hq : P i = q) :
    ∀ v : Fin N, v ∈ p → v ∉ q := fun v hv hq' =>
  (Finset.mem_filter.mp hP).right j i hij.ne' v (hp.symm ▸ hv) (hq.symm ▸ hq')

/-- Symmetry reduction for pairwise vertex disjointness of an ordered `ℓ`-tuple of paths. -/
theorem nonIntersecting_of_lt {V : Type*} {ℓ : ℕ} {P : Fin ℓ → List V}
    (hlt : ∀ i₁ i₂ : Fin ℓ, i₁ < i₂ → ∀ v : V, v ∈ P i₁ → v ∉ P i₂) :
    ∀ i₁ i₂ : Fin ℓ, i₁ ≠ i₂ → ∀ v : V, v ∈ P i₁ → v ∉ P i₂ := by
  intro i₁ i₂ hne v hv1 hv2
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt i₁ i₂ h v hv1 hv2
  · exact hlt i₂ i₁ h v hv2 hv1

end Cslib.Combinatorics.LGV
