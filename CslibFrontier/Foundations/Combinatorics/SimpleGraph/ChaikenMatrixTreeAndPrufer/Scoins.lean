/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ChaikenMatrixTreeAndPrufer.UndirectedForests

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Cayley's `W`-Rooted Forest Formula and Scoins's (1962) `K_{m, n}` Formulas

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
determinantal enumerations of rooted spanning forests and spanning trees of complete and complete
bipartite graphs, derived from Chaiken's principal-minor theorem
(`chaiken_principal_minor_inForest`) and the undirected Kirchhoff–Chaiken correspondence
(`kirchhoff_chaiken_undirected_rootedForest`).

## Main definitions

* `scoinsForestCount`: closed-form count of spanning `W`-rooted forests of `K_{m, n}` with `a` left
  roots and `b` right roots.

## Main results

* `card_rootedInForests_complete`: Cayley's `W`-rooted spanning-forest count on `Fin n`
  (`1` if `W.card = n`, else `W.card * n ^ (n - W.card - 1)`).
* `scoins_card_rootedForests_completeBipartite`: generalized Scoins `W`-rooted forest formula for
  `completeBipartiteGraph (Fin m) (Fin n)`.
* `scoins_card_spanningTrees_completeBipartite`: Scoins's (1962) `m ^ (n - 1) * n ^ (m - 1)`
  spanning-tree formula for `completeBipartiteGraph (Fin m) (Fin n)`.

## Implementation notes

Both the complete-graph and complete-bipartite determinant evaluations factor through a single
rank-1 matrix-determinant-lemma helper (`det_diag_sub_const`), evaluating
`det (a • 1 - b • J) = a ^ k * (1 - k * b / a)` over `ℚ` (zero `Real` / `Complex` dependency).
For `completeBipartiteGraph (Fin m) (Fin n)`, we reindex vertices into `Fin (m + n)` via
`finCompleteBipartiteIso`, partition `Wᶜ` into left and right blocks, and take the Schur complement
with respect to the diagonal left block `n • 1`.

## References

* H. I. Scoins, *The number of trees with nodes of alternate parity*, Proc. Cambridge Philos. Soc.
  58 (1962).
* S. Chaiken, *A combinatorial proof of the all minors matrix tree theorem*, SIAM J. Alg. Disc.
  Meth. 3 (1982).
* [A. Cayley, *A theorem on trees*][Cayley1889] (see also [Kirchhoff1847] and [Tutte1948]).
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.ChaikenAndPrufer

open scoped BigOperators

/-- Scoins's closed-form count of spanning rooted forests of
`completeBipartiteGraph (Fin m) (Fin n)` having `a` left roots and `b` right roots: `m ^ (n - b)`
when `a = m`, `n ^ (m - a)` when `b = n`, and
`n ^ (m - a - 1) * m ^ (n - b - 1) * (a * n + b * m - a * b)` otherwise. -/
@[expose] def scoinsForestCount (m n a b : ℕ) : ℕ :=
  if a = m then m ^ (n - b)
  else if b = n then n ^ (m - a)
  else n ^ (m - a - 1) * m ^ (n - b - 1) * (a * n + b * m - a * b)

private theorem det_diag_sub_const {k : ℕ} (a b : ℚ) (ha : a ≠ 0) :
    (Matrix.of fun i j : Fin k => (if i = j then a else 0) - b).det =
      a ^ k * (1 - (k : ℚ) * b / a) := by
  let u : Fin k → ℚ := fun _ => 1
  have hmat : (Matrix.of fun i j : Fin k => (if i = j then a else 0) - b) =
      a • (1 + Matrix.replicateCol Unit (-(b / a) • u) * Matrix.replicateRow Unit u) := by
    ext i j
    have hmul : (Matrix.replicateCol Unit (-(b / a) • u) * Matrix.replicateRow Unit u) i j =
        -(b / a) := by
      simp [Matrix.mul_apply, u]
    rw [Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, hmul, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ite_eq_left rfl]
      field_simp
      ring
    · rw [ite_eq_right hij, ite_eq_right hij]
      field_simp
      ring
  rw [hmat, Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow, Fintype.card_fin]
  have hdot : dotProduct u (-(b / a) • u) = -((k : ℚ) * (b / a)) := by
    simp [u, dotProduct]
  rw [hdot]
  ring

private def finCompleteBipartite (m n : ℕ) : SimpleGraph (Fin (m + n)) where
  Adj i j := (i.val < m ∧ m ≤ j.val) ∨ (j.val < m ∧ m ≤ i.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact Nat.not_lt.mpr h2 h1⟩

private instance instDecidableRelFinCompleteBipartiteAdj (m n : ℕ) :
    DecidableRel (finCompleteBipartite m n).Adj :=
  fun i j => inferInstanceAs (Decidable ((i.val < m ∧ m ≤ j.val) ∨ (j.val < m ∧ m ≤ i.val)))

private theorem card_leftPart_fin_add (m n : ℕ) :
    (Finset.univ.filter fun i : Fin (m + n) => i.val < m).card = m := by
  refine (Finset.card_nbij (fun x : Fin m => (⟨x.val, by omega⟩ : Fin (m + n))) ?_ ?_ ?_).symm.trans
    (Finset.card_fin m)
  · intro x _
    simp [x.isLt]
  · intro x₁ _ x₂ _ h
    exact Fin.ext (Fin.mk.inj h)
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact ⟨⟨y.val, hy⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩

private theorem card_rightPart_fin_add (m n : ℕ) :
    (Finset.univ.filter fun i : Fin (m + n) => m ≤ i.val).card = n := by
  refine (Finset.card_nbij
    (fun y : Fin n => (⟨m + y.val, by omega⟩ : Fin (m + n))) ?_ ?_ ?_).symm.trans
    (Finset.card_fin n)
  · intro y _
    simp
  · intro y₁ _ y₂ _ h
    have hm_eq := Fin.mk.inj h
    exact Fin.ext (by omega)
  · intro z hz
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    refine ⟨⟨z.val - m, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    exact Fin.ext (Nat.add_sub_cancel' hz)

private theorem sum_forestArcWeight_indicator {R : Type*} [CommRing R] {N : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (W : Finset (Fin N)) :
    (∑ f ∈ Finset.univ.filter (IsRootedInForest W),
      forestArcWeight (Matrix.of fun i j => if G.Adj i j then (1 : R) else 0) W f) =
    ((Finset.univ.filter fun f : Fin N → Fin N =>
      IsRootedInForest W f ∧ ∀ i ∈ Wᶜ, G.Adj i (f i)).card : R) := by
  have hterm : ∀ f ∈ Finset.univ.filter (IsRootedInForest W),
      forestArcWeight (Matrix.of fun i j => if G.Adj i j then (1 : R) else 0) W f =
        if ∀ i ∈ Wᶜ, G.Adj i (f i) then 1 else 0 := by
    intro f _
    dsimp only [forestArcWeight, Matrix.of_apply]
    by_cases hadj : ∀ i ∈ Wᶜ, G.Adj i (f i)
    · rw [ite_eq_left hadj]
      exact Finset.prod_eq_one fun i hi => ite_eq_left (hadj i hi)
    · rw [ite_eq_right hadj]
      push Not at hadj
      obtain ⟨i₀, hi₀, hnot⟩ := hadj
      exact Finset.prod_eq_zero hi₀ (ite_eq_right hnot)
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.filter_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem card_rootedInForests_finCompleteBipartite {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (W : Finset (Fin (m + n))) (hW : W.Nonempty) :
    (Finset.univ.filter fun f : Fin (m + n) → Fin (m + n) =>
        IsRootedInForest W f ∧ ∀ i ∈ Wᶜ, (finCompleteBipartite m n).Adj i (f i)).card =
      scoinsForestCount m n
        (W.filter fun i : Fin (m + n) => i.val < m).card
        (W.filter fun i : Fin (m + n) => m ≤ i.val).card := by
  obtain ⟨w₀, hw₀⟩ := hW
  set a := (W.filter fun i : Fin (m + n) => i.val < m).card
  set b := (W.filter fun i : Fin (m + n) => m ≤ i.val).card
  have hab_pos : 1 ≤ a + b := by
    by_cases hw₀_lt : w₀.val < m
    · have ha_pos : 0 < a :=
        Finset.card_pos.mpr ⟨w₀, Finset.mem_filter.mpr ⟨hw₀, hw₀_lt⟩⟩
      omega
    · have hb_pos : 0 < b :=
        Finset.card_pos.mpr ⟨w₀, Finset.mem_filter.mpr ⟨hw₀, not_lt.mp hw₀_lt⟩⟩
      omega
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let w : Matrix (Fin (m + n)) (Fin (m + n)) ℚ :=
    Matrix.of fun i j => if (finCompleteBipartite m n).Adj i j then 1 else 0
  have hdet := chaiken_principal_minor_inForest w W
  have hrhs : (∑ f ∈ Finset.univ.filter (IsRootedInForest W), forestArcWeight w W f) =
      ((Finset.univ.filter fun f : Fin (m + n) → Fin (m + n) =>
        IsRootedInForest W f ∧ ∀ i ∈ Wᶜ, (finCompleteBipartite m n).Adj i (f i)).card : ℚ) :=
    sum_forestArcWeight_indicator (finCompleteBipartite m n) W
  -- Phase 1: Partition `Wᶜ` into left vertices `WLc` (`p = m - a`) and right `WRc` (`q = n - b`).
  set WLc := Wᶜ.filter fun i : Fin (m + n) => i.val < m
  set WRc := Wᶜ.filter fun i : Fin (m + n) => m ≤ i.val
  have hp_add : WLc.card + a = m := by
    have hdisj : Disjoint WLc (W.filter fun i : Fin (m + n) => i.val < m) :=
      Finset.disjoint_filter_filter disjoint_compl_left
    have hunion : WLc ∪ (W.filter fun i : Fin (m + n) => i.val < m) =
        Finset.univ.filter fun i : Fin (m + n) => i.val < m := by
      ext i
      simp only [WLc, Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ,
        true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_leftPart_fin_add]
  have hq_add : WRc.card + b = n := by
    have hdisj : Disjoint WRc (W.filter fun i : Fin (m + n) => m ≤ i.val) :=
      Finset.disjoint_filter_filter disjoint_compl_left
    have hunion : WRc ∪ (W.filter fun i : Fin (m + n) => m ≤ i.val) =
        Finset.univ.filter fun i : Fin (m + n) => m ≤ i.val := by
      ext i
      simp only [WRc, Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ,
        true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_rightPart_fin_add]
  set p := WLc.card
  set q := WRc.card
  have hp_eq : p = m - a := by omega
  have hq_eq : q = n - b := by omega
  have ha_le : a ≤ m := by omega
  have hb_le : b ≤ n := by omega
  let lEmb := WLc.orderEmbOfFin rfl
  let rEmbR := WRc.orderEmbOfFin rfl
  let wcIso := Wᶜ.orderIsoOfFin rfl
  have hl_wc : ∀ x : Fin p, lEmb x ∈ Wᶜ :=
    fun x => (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem WLc rfl x)).left
  have hr_wc : ∀ y : Fin q, rEmbR y ∈ Wᶜ :=
    fun y => (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem WRc rfl y)).left
  let e : Fin p ⊕ Fin q ≃ Fin Wᶜ.card := {
    toFun := Sum.elim (fun x => wcIso.symm ⟨lEmb x, hl_wc x⟩)
      (fun y => wcIso.symm ⟨rEmbR y, hr_wc y⟩)
    invFun := fun z =>
      if hz : (wcIso z).val.val < m then
        Sum.inl ((WLc.orderIsoOfFin rfl).symm
          ⟨(wcIso z).val, Finset.mem_filter.mpr ⟨(wcIso z).property, hz⟩⟩)
      else
        Sum.inr ((WRc.orderIsoOfFin rfl).symm
          ⟨(wcIso z).val, Finset.mem_filter.mpr ⟨(wcIso z).property, not_lt.mp hz⟩⟩)
    left_inv := fun s => by
      cases s with
      | inl x =>
        dsimp only [Sum.elim_inl]
        have hx_lt : (lEmb x).val < m :=
          (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem WLc rfl x)).right
        have hwc : (wcIso (wcIso.symm ⟨lEmb x, hl_wc x⟩)).val = lEmb x := by
          rw [wcIso.apply_symm_apply]
        have hz : (wcIso (wcIso.symm ⟨lEmb x, hl_wc x⟩)).val.val < m := by rwa [hwc]
        rw [dite_eq_left hz]
        congr 1
        have hsub : (⟨(wcIso (wcIso.symm ⟨lEmb x, hl_wc x⟩)).val,
            Finset.mem_filter.mpr ⟨(wcIso (wcIso.symm ⟨lEmb x, hl_wc x⟩)).property, hz⟩⟩ :
            {v // v ∈ WLc}) = (WLc.orderIsoOfFin rfl) x := Subtype.ext hwc
        rw [hsub, (WLc.orderIsoOfFin rfl).symm_apply_apply]
      | inr y =>
        dsimp only [Sum.elim_inr]
        have hy_ge : m ≤ (rEmbR y).val :=
          (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem WRc rfl y)).right
        have hwc : (wcIso (wcIso.symm ⟨rEmbR y, hr_wc y⟩)).val = rEmbR y := by
          rw [wcIso.apply_symm_apply]
        have hz : ¬ (wcIso (wcIso.symm ⟨rEmbR y, hr_wc y⟩)).val.val < m := by
          rw [hwc]
          exact not_lt.mpr hy_ge
        rw [dite_eq_right hz]
        congr 1
        have hsub : (⟨(wcIso (wcIso.symm ⟨rEmbR y, hr_wc y⟩)).val,
            Finset.mem_filter.mpr
              ⟨(wcIso (wcIso.symm ⟨rEmbR y, hr_wc y⟩)).property, not_lt.mp hz⟩⟩ :
            {v // v ∈ WRc}) = (WRc.orderIsoOfFin rfl) y := Subtype.ext hwc
        rw [hsub, (WRc.orderIsoOfFin rfl).symm_apply_apply]
    right_inv := fun z => by
      dsimp only
      by_cases hz : (wcIso z).val.val < m
      · rw [dite_eq_left hz, Sum.elim_inl]
        set x := (WLc.orderIsoOfFin rfl).symm
          ⟨(wcIso z).val, Finset.mem_filter.mpr ⟨(wcIso z).property, hz⟩⟩
        have hl : lEmb x = (wcIso z).val := by
          change ((WLc.orderIsoOfFin rfl) x).val = (wcIso z).val
          rw [(WLc.orderIsoOfFin rfl).apply_symm_apply]
        have hsub : (⟨lEmb x, hl_wc x⟩ : {v // v ∈ Wᶜ}) = wcIso z := Subtype.ext hl
        rw [hsub, wcIso.symm_apply_apply]
      · rw [dite_eq_right hz, Sum.elim_inr]
        set y := (WRc.orderIsoOfFin rfl).symm
          ⟨(wcIso z).val, Finset.mem_filter.mpr ⟨(wcIso z).property, not_lt.mp hz⟩⟩
        have hr : rEmbR y = (wcIso z).val := by
          change ((WRc.orderIsoOfFin rfl) y).val = (wcIso z).val
          rw [(WRc.orderIsoOfFin rfl).apply_symm_apply]
        have hsub : (⟨rEmbR y, hr_wc y⟩ : {v // v ∈ Wᶜ}) = wcIso z := Subtype.ext hr
        rw [hsub, wcIso.symm_apply_apply]
  }
  -- Phase 2: Express the reduced Laplacian in `2 × 2` block form `[n • I, -J; -J, m • I]`.
  have hout_left : ∀ i : Fin (m + n), i.val < m → (∑ j : Fin (m + n), w i j) = (n : ℚ) := by
    intro i hi
    have hfilt : Finset.univ.filter (fun j => (finCompleteBipartite m n).Adj i j) =
        Finset.univ.filter fun j : Fin (m + n) => m ≤ j.val := by
      ext j
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, finCompleteBipartite]
      constructor
      · rintro (⟨_, hj⟩ | ⟨_, hmi⟩)
        · exact hj
        · omega
      · exact fun hj => Or.inl ⟨hi, hj⟩
    simp only [w, Matrix.of_apply]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilt, Finset.sum_const,
      card_rightPart_fin_add, nsmul_eq_mul, mul_one]
  have hout_right : ∀ i : Fin (m + n), m ≤ i.val → (∑ j : Fin (m + n), w i j) = (m : ℚ) := by
    intro i hi
    have hfilt : Finset.univ.filter (fun j => (finCompleteBipartite m n).Adj i j) =
        Finset.univ.filter fun j : Fin (m + n) => j.val < m := by
      ext j
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, finCompleteBipartite]
      constructor
      · rintro (⟨him, _⟩ | ⟨hj, _⟩)
        · omega
        · exact hj
      · exact fun hj => Or.inr ⟨hj, hi⟩
    simp only [w, Matrix.of_apply]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilt, Finset.sum_const,
      card_leftPart_fin_add, nsmul_eq_mul, mul_one]
  let A : Matrix (Fin p) (Fin p) ℚ := (n : ℚ) • 1
  let B : Matrix (Fin p) (Fin q) ℚ := Matrix.of fun _ _ => -1
  let C : Matrix (Fin q) (Fin p) ℚ := Matrix.of fun _ _ => -1
  let D : Matrix (Fin q) (Fin q) ℚ := (m : ℚ) • 1
  have hblock : (finsetComplMinor w.laplacian W W rfl).submatrix e e =
      Matrix.fromBlocks A B C D := by
    have hwc_e_inl : ∀ x : Fin p, (Wᶜ.orderEmbOfFin rfl) (e (Sum.inl x)) = lEmb x := fun x => by
      change (wcIso (wcIso.symm ⟨lEmb x, _⟩)).val = lEmb x
      rw [wcIso.apply_symm_apply]
    have hwc_e_inr : ∀ y : Fin q, (Wᶜ.orderEmbOfFin rfl) (e (Sum.inr y)) = rEmbR y := fun y => by
      change (wcIso (wcIso.symm ⟨rEmbR y, _⟩)).val = rEmbR y
      rw [wcIso.apply_symm_apply]
    have hoff_adj : ∀ {i j : Fin (m + n)}, (finCompleteBipartite m n).Adj i j →
        w.laplacian i j = -1 := fun hadj => by
      simp [Matrix.laplacian_apply, hadj.ne, w, hadj]
    ext u v
    cases u with
    | inl x₁ =>
      have hx₁ : (lEmb x₁).val < m :=
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem WLc rfl x₁)).right
      cases v with
      | inl x₂ =>
        have hx₂ : (lEmb x₂).val < m :=
          (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem WLc rfl x₂)).right
        rw [Matrix.submatrix_apply, finsetComplMinor, Matrix.submatrix_apply, hwc_e_inl, hwc_e_inl,
          Matrix.laplacian_apply, Matrix.fromBlocks_apply₁₁]
        by_cases hx : x₁ = x₂
        · subst hx
          have hself : w (lEmb x₁) (lEmb x₁) = 0 := by simp [w]
          simp [A, hout_left _ hx₁, hself]
        · have hne : lEmb x₁ ≠ lEmb x₂ := lEmb.injective.ne hx
          have hnadj : ¬ (finCompleteBipartite m n).Adj (lEmb x₁) (lEmb x₂) := by
            simp only [finCompleteBipartite]
            omega
          simp [A, hne, hx, w, hnadj]
      | inr y₂ =>
        have hy₂ : m ≤ (rEmbR y₂).val :=
          (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem WRc rfl y₂)).right
        rw [Matrix.submatrix_apply, finsetComplMinor, Matrix.submatrix_apply, hwc_e_inl, hwc_e_inr,
          hoff_adj (Or.inl ⟨hx₁, hy₂⟩)]
        rfl
    | inr y₁ =>
      have hy₁ : m ≤ (rEmbR y₁).val :=
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem WRc rfl y₁)).right
      cases v with
      | inl x₂ =>
        have hx₂ : (lEmb x₂).val < m :=
          (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem WLc rfl x₂)).right
        rw [Matrix.submatrix_apply, finsetComplMinor, Matrix.submatrix_apply, hwc_e_inr, hwc_e_inl,
          hoff_adj (Or.inr ⟨hx₂, hy₁⟩)]
        rfl
      | inr y₂ =>
        have hy₂ : m ≤ (rEmbR y₂).val :=
          (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem WRc rfl y₂)).right
        rw [Matrix.submatrix_apply, finsetComplMinor, Matrix.submatrix_apply, hwc_e_inr, hwc_e_inr,
          Matrix.laplacian_apply, Matrix.fromBlocks_apply₂₂]
        by_cases hy : y₁ = y₂
        · subst hy
          have hself : w (rEmbR y₁) (rEmbR y₁) = 0 := by simp [w]
          simp [D, hout_right _ hy₁, hself]
        · have hne : rEmbR y₁ ≠ rEmbR y₂ := rEmbR.injective.ne hy
          have hnadj : ¬ (finCompleteBipartite m n).Adj (rEmbR y₁) (rEmbR y₂) := by
            simp only [finCompleteBipartite]
            omega
          simp [D, hne, hy, w, hnadj]
  -- Phase 3: Compute the determinant via the Schur complement `D - C * A⁻¹ * B`.
  let instInvA : Invertible A :=
    ⟨(n : ℚ)⁻¹ • 1,
      by
        simp only [A, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
        rw [mul_inv_cancel₀ hn_ne, one_smul],
      by
        simp only [A, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
        rw [inv_mul_cancel₀ hn_ne, one_smul]⟩
  have hschur : D - C * ⅟A * B =
      Matrix.of fun y₁ y₂ : Fin q => (if y₁ = y₂ then (m : ℚ) else 0) - (p : ℚ) * (n : ℚ)⁻¹ := by
    ext y₁ y₂
    have hinvA : (⅟A : Matrix (Fin p) (Fin p) ℚ) = (n : ℚ)⁻¹ • 1 := rfl
    have hCAB : (C * ⅟A * B) y₁ y₂ = (p : ℚ) * (n : ℚ)⁻¹ := by
      rw [hinvA, Matrix.mul_apply]
      have hCA : ∀ x : Fin p, (C * ((n : ℚ)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℚ))) y₁ x =
          -(n : ℚ)⁻¹ := by
        intro x
        simp [C, Matrix.mul_apply, Matrix.one_apply]
      simp [hCA, B]
    rw [Matrix.sub_apply, hCAB, Matrix.of_apply]
    by_cases hy : y₁ = y₂
    · subst hy
      simp [D]
    · simp [D, hy]
  have hdet_val : (finsetComplMinor w.laplacian W W rfl).det =
      (n : ℚ) ^ p * ((m : ℚ) ^ q * (1 - (q : ℚ) * (p : ℚ) / ((m : ℚ) * (n : ℚ)))) := by
    rw [← Matrix.det_submatrix_equiv_self e, hblock, Matrix.det_fromBlocks₁₁, hschur,
      det_diag_sub_const (m : ℚ) ((p : ℚ) * (n : ℚ)⁻¹) hm_ne]
    have hdetA : A.det = (n : ℚ) ^ p := by
      dsimp only [A]
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    rw [hdetA]
    field_simp
  -- Phase 4: Match the `ℚ` determinant with the closed-form `ℕ` count `scoinsForestCount`.
  apply Nat.cast_injective (R := ℚ)
  rw [← hrhs, ← hdet, hdet_val]
  dsimp only [scoinsForestCount]
  split_ifs with ham hbn
  · have hp0 : p = 0 := by omega
    rw [hp0, hq_eq, pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_div, sub_zero, mul_one,
      Nat.cast_pow]
  · have hq0 : q = 0 := by omega
    rw [hq0, hp_eq, pow_zero, Nat.cast_zero, zero_mul, zero_div, sub_zero, mul_one, mul_one,
      Nat.cast_pow]
  · have hp_succ : p = (m - a - 1) + 1 := by omega
    have hq_succ : q = (n - b - 1) + 1 := by omega
    have hab_lt : a * b < a * n + b * m := by
      by_cases ha0 : 1 ≤ a
      · have hbn_lt : b < n := lt_of_le_of_ne hb_le hbn
        have hlt : a * b < a * n := Nat.mul_lt_mul_of_pos_left hbn_lt ha0
        omega
      · have hb0 : 1 ≤ b := by omega
        have ham_lt : a < m := lt_of_le_of_ne ha_le ham
        have hlt : a * b < m * b := Nat.mul_lt_mul_of_pos_right ham_lt hb0
        rw [mul_comm m b] at hlt
        omega
    have hpow_p : (n : ℚ) ^ p = (n : ℚ) ^ (m - a - 1) * (n : ℚ) := by
      conv_lhs => rw [hp_succ]
      rw [pow_succ]
    have hpow_q : (m : ℚ) ^ q = (m : ℚ) ^ (n - b - 1) * (m : ℚ) := by
      conv_lhs => rw [hq_succ]
      rw [pow_succ]
    have hpQ : (p : ℚ) = (m : ℚ) - (a : ℚ) := eq_sub_of_add_eq (by exact_mod_cast hp_add)
    have hqQ : (q : ℚ) = (n : ℚ) - (b : ℚ) := eq_sub_of_add_eq (by exact_mod_cast hq_add)
    rw [hpow_p, hpow_q, hpQ, hqQ]
    push_cast [Nat.cast_sub (le_of_lt hab_lt)]
    field_simp
    ring

private theorem natCard_isSpanningRootedForest_eq_card_rootedInForest {N : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (W : Finset (Fin N)) :
    Nat.card {F : SimpleGraph (Fin N) // IsSpanningRootedForest G W F} =
      (Finset.univ.filter fun f : Fin N → Fin N =>
        IsRootedInForest W f ∧ ∀ i ∈ Wᶜ, G.Adj i (f i)).card := by
  let _ : DecidablePred fun E : Finset (Sym2 (Fin N)) =>
      IsSpanningRootedForest G W (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N)))) :=
    Classical.decPred _
  let S := G.edgeFinset.powerset.filter fun E : Finset (Sym2 (Fin N)) =>
    IsSpanningRootedForest G W (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N))))
  have hundir := kirchhoff_chaiken_undirected_rootedForest G (fun _ => (1 : ℤ)) W
  have hdir := chaiken_principal_minor_inForest
    (Matrix.of fun i j => if G.Adj i j then (1 : ℤ) else 0) W
  have hforest_card :
      (Finset.univ.filter fun f : Fin N → Fin N =>
        IsRootedInForest W f ∧ ∀ i ∈ Wᶜ, G.Adj i (f i)).card = S.card := by
    apply Nat.cast_injective (R := ℤ)
    have hlhs := sum_forestArcWeight_indicator (R := ℤ) G W
    have hrhs : (∑ E ∈ S, ∏ _e ∈ E, (1 : ℤ)) = (S.card : ℤ) := by
      simp only [Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← hlhs, ← hdir, hundir, hrhs]
  have hcardS : S.card = Nat.card {E : Finset (Sym2 (Fin N)) // E ∈ S} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hforest_card, hcardS]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun E : {E // E ∈ S} =>
      ⟨SimpleGraph.fromEdgeSet (E.val : Set (Sym2 (Fin N))),
        (Finset.mem_filter.mp E.property).right⟩) ⟨?_, ?_⟩)).symm
  · intro E₁ E₂ heq
    have hG_eq := Subtype.mk.inj heq
    have hE_eq : ∀ E : {E // E ∈ S},
        (SimpleGraph.fromEdgeSet (E.val : Set (Sym2 (Fin N)))).edgeSet =
          (E.val : Set (Sym2 (Fin N))) := by
      intro E
      have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp E.property).left
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      ext e
      simp only [Set.mem_sdiff, Finset.mem_coe, Sym2.mem_diagSet, and_iff_left_iff_imp]
      intro he
      exact G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (hsub he))
    have hset_eq : (E₁.val : Set (Sym2 (Fin N))) = (E₂.val : Set (Sym2 (Fin N))) := by
      rw [← hE_eq E₁, ← hE_eq E₂, hG_eq]
    exact Subtype.ext (Finset.coe_injective hset_eq)
  · rintro ⟨F, hF⟩
    let _ : DecidableRel F.Adj := Classical.decRel F.Adj
    let E : Finset (Sym2 (Fin N)) := F.edgeFinset
    have hfrom : SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin N))) = F := by
      simp only [E, SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]
    have hE_sub : E ⊆ G.edgeFinset := by
      intro e he
      exact SimpleGraph.mem_edgeFinset.mpr
        (SimpleGraph.edgeSet_mono hF.le (SimpleGraph.mem_edgeFinset.mp he))
    have hE_mem : E ∈ S := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hE_sub, by rwa [hfrom]⟩
    exact ⟨⟨E, hE_mem⟩, Subtype.ext hfrom⟩

private theorem isSpanningRootedForest_comap_of_iso {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂)
    {W : Finset V₁} {F : SimpleGraph V₁} (hF : IsSpanningRootedForest G₁ W F) :
    IsSpanningRootedForest G₂ (W.map φ.toEquiv.toEmbedding) (F.comap φ.symm) := by
  let isoF : F ≃g F.comap φ.symm :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := by
        intro a b
        change F.Adj (φ.symm (φ a)) (φ.symm (φ b)) ↔ F.Adj a b
        rw [φ.symm_apply_apply, φ.symm_apply_apply] }
  refine ⟨fun u v huv => φ.symm.map_rel_iff.mp (hF.le huv),
    isoF.isAcyclic_iff.mp hF.isAcyclic, fun v => ?_⟩
  obtain ⟨r, ⟨hrW, ⟨p⟩⟩, huniq⟩ := hF.existsUnique_root (φ.symm v)
  have hreach : (F.comap φ.symm).Reachable v (φ r) := by
    have hq : (F.comap φ.symm).Walk (φ (φ.symm v)) (φ r) := p.map isoF.toHom
    rw [φ.apply_symm_apply] at hq
    exact ⟨hq⟩
  refine ⟨φ r, ⟨Finset.mem_map.mpr ⟨r, hrW, rfl⟩, hreach⟩, ?_⟩
  rintro r' ⟨hr'W, ⟨q⟩⟩
  obtain ⟨r₀, hr₀W, rfl⟩ := Finset.mem_map.mp hr'W
  have hq' : F.Walk (φ.symm v) (φ.symm (φ r₀)) := q.map isoF.symm.toHom
  rw [φ.symm_apply_apply] at hq'
  exact congrArg φ (huniq r₀ ⟨hr₀W, ⟨hq'⟩⟩)

private theorem natCard_isSpanningRootedForest_congr {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) (W : Finset V₁) :
    Nat.card {F : SimpleGraph V₁ // IsSpanningRootedForest G₁ W F} =
      Nat.card {F : SimpleGraph V₂ //
        IsSpanningRootedForest G₂ (W.map φ.toEquiv.toEmbedding) F} := by
  have hW_back : (W.map φ.toEquiv.toEmbedding).map φ.symm.toEquiv.toEmbedding = W := by
    ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
      have hback : φ.symm.toEquiv (φ.toEquiv y) = y := φ.symm_apply_apply y
      rw [hback] at hxy
      exact hxy ▸ hy
    · intro hx
      exact ⟨φ x, ⟨x, hx, rfl⟩, φ.symm_apply_apply x⟩
  refine Nat.card_congr
    { toFun := fun F => ⟨F.val.comap φ.symm, isSpanningRootedForest_comap_of_iso φ F.property⟩
      invFun := fun F =>
        ⟨F.val.comap φ, by
          have h := isSpanningRootedForest_comap_of_iso φ.symm F.property
          rwa [hW_back] at h⟩
      left_inv := fun F => Subtype.ext (by
        ext u v
        simp only [SimpleGraph.comap_adj, φ.symm_apply_apply])
      right_inv := fun F => Subtype.ext (by
        ext u v
        simp only [SimpleGraph.comap_adj, φ.apply_symm_apply]) }

private def finCompleteBipartiteIso (m n : ℕ) :
    completeBipartiteGraph (Fin m) (Fin n) ≃g finCompleteBipartite m n where
  toEquiv := finSumFinEquiv
  map_rel_iff' := by
    intro u v
    cases u with
    | inl i =>
      cases v with
      | inl j =>
        simp only [finSumFinEquiv_apply_left, finCompleteBipartite, completeBipartiteGraph_adj]
        simp [i.isLt, j.isLt]
      | inr j =>
        simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCompleteBipartite,
          completeBipartiteGraph_adj]
        simp [i.isLt]
    | inr i =>
      cases v with
      | inl j =>
        simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCompleteBipartite,
          completeBipartiteGraph_adj]
        simp [j.isLt]
      | inr j =>
        simp only [finSumFinEquiv_apply_right, finCompleteBipartite, completeBipartiteGraph_adj]
        simp

private theorem natCard_isSpanningRootedForest_bot {V : Type*} [Fintype V] [DecidableEq V]
    (W : Finset V) :
    Nat.card {F : SimpleGraph V // IsSpanningRootedForest (⊥ : SimpleGraph V) W F} =
      if W = Finset.univ then 1 else 0 := by
  have hbot_reach : ∀ {u v : V}, (⊥ : SimpleGraph V).Reachable u v ↔ u = v := by
    intro u v
    constructor
    · rintro ⟨p⟩
      cases p with
      | nil => rfl
      | cons h _ => exact False.elim h
    · rintro rfl
      exact SimpleGraph.Reachable.refl u
  split_ifs with hW
  · subst hW
    have huniq : Unique {F : SimpleGraph V //
        IsSpanningRootedForest (⊥ : SimpleGraph V) Finset.univ F} :=
      { default := ⟨⊥, le_rfl, SimpleGraph.isAcyclic_bot, fun v =>
          ⟨v, ⟨Finset.mem_univ v, SimpleGraph.Reachable.refl v⟩,
            fun r hr => (hbot_reach.mp hr.right).symm⟩⟩
        uniq := fun ⟨F, hF⟩ => Subtype.ext (le_bot_iff.mp hF.le) }
    exact Nat.card_unique
  · have hnot_all : ∃ v : V, v ∉ W := by
      by_contra hall
      push Not at hall
      exact hW (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨v₀, hv₀⟩ := hnot_all
    have hempty : IsEmpty {F : SimpleGraph V // IsSpanningRootedForest (⊥ : SimpleGraph V) W F} :=
      ⟨fun ⟨F, hF⟩ => by
        have hFbot : F = ⊥ := le_bot_iff.mp hF.le
        obtain ⟨r, ⟨hrW, hreach⟩, _⟩ := hF.existsUnique_root v₀
        rw [hFbot, hbot_reach] at hreach
        exact hv₀ (hreach ▸ hrW)⟩
    exact Nat.card_eq_zero.mpr (Or.inl hempty)

/-- **Cayley's `W`-rooted spanning-forest formula:** for every `W : Finset (Fin n)`, the number of
spanning `W`-rooted in-forests on `Fin n` is `1` if `W.card = n` and
`W.card * n ^ (n - W.card - 1)` if `W.card < n`. -/
theorem card_rootedInForests_complete {n : ℕ} (W : Finset (Fin n)) :
    (Finset.univ.filter (IsRootedInForest W)).card =
      if W.card = n then 1 else W.card * n ^ (n - W.card - 1) := by
  by_cases hW : W.Nonempty
  · obtain ⟨r₀, _⟩ := hW
    have hn_pos : 1 ≤ n := Fin.pos r₀
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcard_le : W.card ≤ n := by
      simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ W
    apply Nat.cast_injective (R := ℚ)
    let wAll : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun _ _ => 1
    have hdet := chaiken_principal_minor_inForest wAll W
    have hrhs : (∑ f ∈ Finset.univ.filter (IsRootedInForest W), forestArcWeight wAll W f) =
        ((Finset.univ.filter (IsRootedInForest W)).card : ℚ) := by
      have h1 : ∀ f ∈ Finset.univ.filter (IsRootedInForest W), forestArcWeight wAll W f = 1 :=
        fun _ _ => Finset.prod_const_one
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← hrhs, ← hdet]
    split_ifs with hWn
    · have hWc0 : Wᶜ.card = 0 := by
        rw [Finset.card_compl, Fintype.card_fin, hWn, Nat.sub_self]
      have : IsEmpty (Fin Wᶜ.card) := ⟨fun a => absurd a.isLt (by omega)⟩
      rw [Matrix.det_isEmpty, Nat.cast_one]
    · have hWlt : W.card < n := lt_of_le_of_ne hcard_le hWn
      have hmat : finsetComplMinor wAll.laplacian W W rfl =
          Matrix.of fun a b : Fin Wᶜ.card => (if a = b then (n : ℚ) else 0) - 1 := by
        ext a b
        rw [finsetComplMinor, Matrix.submatrix_apply, Matrix.laplacian_apply, Matrix.of_apply]
        by_cases hab : a = b
        · subst hab
          simp [wAll]
        · have hne : Wᶜ.orderEmbOfFin rfl a ≠ Wᶜ.orderEmbOfFin rfl b :=
            (Wᶜ.orderEmbOfFin rfl).injective.ne hab
          simp [wAll, hab, hne]
      rw [hmat, det_diag_sub_const (n : ℚ) 1 hn_ne]
      have hs_eq : Wᶜ.card = (n - W.card - 1) + 1 := by
        rw [Finset.card_compl, Fintype.card_fin]
        omega
      have hk_eq : (n : ℚ) - (Wᶜ.card : ℚ) = (W.card : ℚ) := by
        have hadd : Wᶜ.card + W.card = n := by
          rw [Finset.card_compl_add_card, Fintype.card_fin]
        exact (eq_sub_of_add_eq' (by exact_mod_cast hadd)).symm
      have hpow : (n : ℚ) ^ Wᶜ.card = (n : ℚ) ^ (n - W.card - 1) * (n : ℚ) := by
        conv_lhs => rw [hs_eq]
        rw [pow_succ]
      rw [hpow]
      push_cast
      rw [← hk_eq]
      field_simp
  · rw [Finset.not_nonempty_iff_eq_empty] at hW
    subst hW
    simp only [Finset.card_empty, zero_mul]
    split_ifs with h0n
    · subst h0n
      have huniv : Finset.univ.filter (IsRootedInForest (∅ : Finset (Fin 0))) = Finset.univ := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨fun _ hr => absurd hr (Finset.notMem_empty _), fun i => Fin.elim0 i,
          fun i => Fin.elim0 i⟩
      rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f _ hf
      exact Finset.notMem_empty _ (hf.iterate_mem ⟨0, Nat.pos_of_ne_zero (Ne.symm h0n)⟩)

/-- **Generalized Scoins `W`-rooted complete-bipartite forest formula:** for all `m, n : ℕ` and
any root set `W : Finset (Fin m ⊕ Fin n)` having `a` left roots and `b` right roots, the number of
spanning `W`-rooted forests of `completeBipartiteGraph (Fin m) (Fin n)` equals
`scoinsForestCount m n a b` (`m ^ (n - b)` if `a = m`, `n ^ (m - a)` if `b = n`, and
`n ^ (m - a - 1) * m ^ (n - b - 1) * (a * n + b * m - a * b)` otherwise). -/
theorem scoins_card_rootedForests_completeBipartite {m n : ℕ}
    (W : Finset (Fin m ⊕ Fin n)) :
    Nat.card {F : SimpleGraph (Fin m ⊕ Fin n) //
        IsSpanningRootedForest (completeBipartiteGraph (Fin m) (Fin n)) W F} =
      scoinsForestCount m n
        (W.filter fun v => v.isLeft).card
        (W.filter fun v => v.isRight).card := by
  set a := (W.filter fun v => v.isLeft).card
  set b := (W.filter fun v => v.isRight).card
  have ha_le : a ≤ m := by
    have hsub : W.filter (fun v => v.isLeft) ⊆
        (Finset.univ : Finset (Fin m)).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      intro v hv
      rcases v with i | j
      · exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
      · exact absurd (Finset.mem_filter.mp hv).right (by simp)
    calc a ≤ ((Finset.univ : Finset (Fin m)).map ⟨Sum.inl, Sum.inl_injective⟩).card :=
          Finset.card_le_card hsub
      _ = m := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hb_le : b ≤ n := by
    have hsub : W.filter (fun v => v.isRight) ⊆
        (Finset.univ : Finset (Fin n)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      intro v hv
      rcases v with i | j
      · exact absurd (Finset.mem_filter.mp hv).right (by simp)
      · exact Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
    calc b ≤ ((Finset.univ : Finset (Fin n)).map ⟨Sum.inr, Sum.inr_injective⟩).card :=
          Finset.card_le_card hsub
      _ = n := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hab_card : a + b = W.card := by
    have hdisj : Disjoint (W.filter fun v => v.isLeft) (W.filter fun v => v.isRight) := by
      rw [Finset.disjoint_filter]
      intro v _ hl hr
      cases v <;> simp at hl hr
    have hunion : (W.filter fun v => v.isLeft) ∪ (W.filter fun v => v.isRight) = W := by
      ext v
      cases v <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have huniv_iff : W = Finset.univ ↔ a = m ∧ b = n := by
    rw [← Finset.card_eq_iff_eq_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      ← hab_card]
    omega
  -- Handle degenerate empty-part cases `m = 0` or `n = 0`, where `K_{m, n} = ⊥`.
  by_cases hm : m = 0
  · subst hm
    have hbot : completeBipartiteGraph (Fin 0) (Fin n) = ⊥ := by
      ext u v
      cases u with
      | inl i => exact Fin.elim0 i
      | inr i =>
        cases v with
        | inl j => exact Fin.elim0 j
        | inr j => simp
    have ha0 : a = 0 := by omega
    rw [hbot, natCard_isSpanningRootedForest_bot]
    dsimp only [scoinsForestCount]
    simp only [huniv_iff, ha0, ↓reduceIte, true_and]
    split_ifs with hbn
    · rw [hbn, Nat.sub_self, pow_zero]
    · exact (zero_pow (by omega)).symm
  · by_cases hn : n = 0
    · subst hn
      have hbot : completeBipartiteGraph (Fin m) (Fin 0) = ⊥ := by
        ext u v
        cases u with
        | inl i =>
          cases v with
          | inl j => simp
          | inr j => exact Fin.elim0 j
        | inr i => exact Fin.elim0 i
      have hb0 : b = 0 := by omega
      rw [hbot, natCard_isSpanningRootedForest_bot]
      dsimp only [scoinsForestCount]
      simp only [huniv_iff, hb0, ↓reduceIte, and_true]
      split_ifs with ham
      · rw [Nat.sub_self, pow_zero]
      · exact (zero_pow (by omega)).symm
    · -- Main case `m ≥ 1, n ≥ 1`: transfer to `finCompleteBipartite m n` if `W` is nonempty.
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      by_cases hW : W.Nonempty
      · set W' := W.map finSumFinEquiv.toEmbedding
        have hW' : W'.Nonempty := hW.map
        have ha' : (W'.filter fun i : Fin (m + n) => i.val < m).card = a := by
          dsimp only [W', a]
          rw [Finset.filter_map, Finset.card_map]
          congr 1
          ext v
          simp only [Finset.mem_filter, Function.comp_apply, Equiv.coe_toEmbedding]
          refine and_congr_right fun _ => ?_
          cases v with
          | inl i => simp [i.isLt]
          | inr j =>
            simp only [finSumFinEquiv_apply_right, Fin.val_natAdd, Sum.isLeft_inr,
              Bool.false_eq_true, iff_false]
            omega
        have hb' : (W'.filter fun i : Fin (m + n) => m ≤ i.val).card = b := by
          dsimp only [W', b]
          rw [Finset.filter_map, Finset.card_map]
          congr 1
          ext v
          simp only [Finset.mem_filter, Function.comp_apply, Equiv.coe_toEmbedding]
          refine and_congr_right fun _ => ?_
          cases v with
          | inl i =>
            simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, Sum.isRight_inl,
              Bool.false_eq_true, iff_false]
            omega
          | inr j => simp
        rw [natCard_isSpanningRootedForest_congr (finCompleteBipartiteIso m n) W]
        have hmap_eq : W.map (finCompleteBipartiteIso m n).toEquiv.toEmbedding = W' := rfl
        rw [hmap_eq, natCard_isSpanningRootedForest_eq_card_rootedInForest]
        have hfin := card_rootedInForests_finCompleteBipartite hm1 hn1 W' hW'
        rw [ha', hb'] at hfin
        exact hfin
      · rw [Finset.not_nonempty_iff_eq_empty] at hW
        have ha0 : a = 0 := by simp [a, hW]
        have hb0 : b = 0 := by simp [b, hW]
        have hempty : IsEmpty {F : SimpleGraph (Fin m ⊕ Fin n) //
            IsSpanningRootedForest (completeBipartiteGraph (Fin m) (Fin n)) W F} :=
          ⟨fun ⟨_, hF⟩ => by
            obtain ⟨r, ⟨hrW, _⟩, _⟩ := hF.existsUnique_root (Sum.inl ⟨0, hm1⟩)
            exact Finset.notMem_empty r (hW ▸ hrW)⟩
        rw [Nat.card_eq_zero.mpr (Or.inl hempty)]
        dsimp only [scoinsForestCount]
        rw [ha0, hb0]
        have hne_m : (0 : ℕ) ≠ m := by omega
        have hne_n : (0 : ℕ) ≠ n := by omega
        simp [hne_m, hne_n]

/-- **Scoins's Complete-Bipartite Spanning-Tree Formula (1962):** for all `m, n : ℕ` with
`1 ≤ m + n`, `completeBipartiteGraph (Fin m) (Fin n)` has exactly `m ^ (n - 1) * n ^ (m - 1)`
labelled spanning trees. -/
theorem scoins_card_spanningTrees_completeBipartite (m n : ℕ) (hmn : 1 ≤ m + n) :
    Nat.card {T : SimpleGraph (Fin m ⊕ Fin n) //
        T ≤ completeBipartiteGraph (Fin m) (Fin n) ∧ T.IsTree} =
      m ^ (n - 1) * n ^ (m - 1) := by
  let G := completeBipartiteGraph (Fin m) (Fin n)
  let r₀ : Fin m ⊕ Fin n :=
    if hm : 1 ≤ m then Sum.inl ⟨0, hm⟩ else Sum.inr ⟨0, by omega⟩
  have htree_iff : ∀ F : SimpleGraph (Fin m ⊕ Fin n),
      IsSpanningRootedForest G {r₀} F ↔ F ≤ G ∧ F.IsTree := by
    intro F
    rw [SimpleGraph.isTree_iff]
    refine ⟨fun hF => ⟨hF.le, ?_, hF.isAcyclic⟩, fun ⟨hle, hconn, hacyc⟩ =>
      ⟨hle, hacyc, fun v => ⟨r₀, ⟨Finset.mem_singleton_self r₀, hconn v r₀⟩,
        fun r hr => Finset.mem_singleton.mp hr.left⟩⟩⟩
    have : Nonempty (Fin m ⊕ Fin n) := ⟨r₀⟩
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨r₀, fun v => ?_⟩
    obtain ⟨r, ⟨hr_mem, hvr⟩, _⟩ := hF.existsUnique_root v
    rw [Finset.mem_singleton.mp hr_mem] at hvr
    exact hvr.symm
  have hcard_eq : Nat.card {T : SimpleGraph (Fin m ⊕ Fin n) // T ≤ G ∧ T.IsTree} =
      Nat.card {F : SimpleGraph (Fin m ⊕ Fin n) // IsSpanningRootedForest G {r₀} F} :=
    Nat.card_congr
      { toFun := fun T => ⟨T.val, (htree_iff T.val).mpr T.property⟩
        invFun := fun F => ⟨F.val, (htree_iff F.val).mp F.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hcard_eq, scoins_card_rootedForests_completeBipartite (m := m) (n := n) {r₀}]
  dsimp only [scoinsForestCount]
  by_cases hm : 1 ≤ m
  · have hr₀ : r₀ = Sum.inl ⟨0, hm⟩ := dite_eq_left hm
    have ha1 : (({r₀} : Finset (Fin m ⊕ Fin n)).filter fun v => v.isLeft).card = 1 := by
      rw [hr₀, Finset.filter_singleton, Sum.isLeft_inl, ite_eq_left rfl, Finset.card_singleton]
    have hb0 : (({r₀} : Finset (Fin m ⊕ Fin n)).filter fun v => v.isRight).card = 0 := by
      rw [hr₀, Finset.filter_singleton, Sum.isRight_inl, ite_eq_right Bool.false_ne_true,
        Finset.card_empty]
    rw [ha1, hb0]
    split_ifs with h1m h0n
    · subst h1m
      simp
    · subst h0n
      simp
    · have hexp : m - 1 - 1 + 1 = m - 1 := by omega
      have hm_pow : n ^ (m - 1 - 1) * n = n ^ (m - 1) := by
        rw [← pow_succ, hexp]
      calc n ^ (m - 1 - 1) * m ^ (n - 0 - 1) * (1 * n + 0 * m - 1 * 0)
          = m ^ (n - 1) * (n ^ (m - 1 - 1) * n) := by
            simp only [Nat.sub_zero, one_mul, zero_mul, add_zero, mul_zero]
            ring
        _ = m ^ (n - 1) * n ^ (m - 1) := by rw [hm_pow]
  · have hm0 : m = 0 := by omega
    have hr₀ : r₀ = Sum.inr ⟨0, by omega⟩ := dite_eq_right hm
    have ha0 : (({r₀} : Finset (Fin m ⊕ Fin n)).filter fun v => v.isLeft).card = 0 := by
      rw [hr₀, Finset.filter_singleton, Sum.isLeft_inr, ite_eq_right Bool.false_ne_true,
        Finset.card_empty]
    have hb1 : (({r₀} : Finset (Fin m ⊕ Fin n)).filter fun v => v.isRight).card = 1 := by
      rw [hr₀, Finset.filter_singleton, Sum.isRight_inr, ite_eq_left rfl, Finset.card_singleton]
    rw [ha0, hb1, hm0]
    simp

end Cslib.Combinatorics.ChaikenAndPrufer
