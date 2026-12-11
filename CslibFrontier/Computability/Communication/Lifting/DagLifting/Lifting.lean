/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Lifting.DagLifting.Defs
public import CslibFrontier.Logics.Propositional.Resolution.ExistentialPebble
import CslibFrontier.Computability.Communication.Lifting.Partition
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# GGKS Bottom-Up Error-Stripping and DAG-like Lifting

Proves the core DAG-like query-to-communication lifting theorem of Garg, Göös, Kamath, and Sokolov
[GargGoosKamathSokolov2020]: any Resolution width lower bound (expressed as a Duplicator strategy
in the existential pebble game [AtseriasDalmau2008]) lifts through the index gadget `ind` of
polynomial block size `m = 2 ^ (1000 * ⌈log₂ n⌉)` to exponential size lower bounds for binary
triangle-DAGs (`TriangleDag`), binary rectangle-DAGs (`RectangleDag`), and dag-like protocols
(`Cslib.Communication.DagProtocol`) solving `CnfSearch φ m`.

## Main results

* `Cslib.Communication.Lifting.two_pow_lt_triangleDag_of_duplicatorStrategy`: **GGKS DAG-like
  lifting** from `CNF.DuplicatorStrategy φ (w₀ + 1)` to `TriangleDag` size `> 2 ^ (⌈log₂ n⌉ * d)`.
* `Cslib.Communication.Lifting.two_pow_lt_triangleDag_of_not_refutableInWidth`: corollary stated
  directly in terms of Resolution refutation width (`¬ φ.RefutableInWidth w₀`).
* `Cslib.Communication.Lifting.two_pow_lt_rectangleDag_of_duplicatorStrategy`: corollary for
  combinatorial `RectangleDag`s.
* `Cslib.Communication.Lifting.two_pow_lt_dagProtocol_of_duplicatorStrategy`: corollary for
  `DagProtocol`s of `k` inner nodes and depth `t`.

## Implementation notes

The proof proceeds in two phases:

1. **Bottom-up error-stripping (`cumErrors`):** Walking along topological order `u = 0, …, s - 1`,
   at each node `u` we decompose the surviving Alice domain into dense pieces (`outerDecomp`,
   reusing `Cslib.Communication.Lifting.Piece` and `exists_dense_agreeOn`) and greedily peel
   `a_u`-maximal elements inside each piece (`innerPeel`), while thresholding Bob's fibers over
   all small coordinate triples (`SmallTriple`) via suffix quantiles (`stepNodeYSet`). Cumulative
   Alice and Bob error sets remain below `1 / 4` of the domain whenever `s ≤ 2 ^ (K * d)`.
2. **Top-down invariant descent (`GoodState`):** Starting from the root (outside the cumulative
   error sets), each internal node step picks a dense subrectangle inside one child triangle via
   median thresholding (`exists_subrectangle_of_triangle_union`), finds a surviving `(x, y)` pair
   matching a Duplicator extension via `exists_fix_blocks` and `exists_forall_eq_of_isDense`, and
   descends to a strictly smaller node index. At a leaf, the same full-range lemma produces an
   assignment contradicting the Duplicator invariant (`goodState_leaf_false`).

## References

* [A. Atserias and V. Dalmau, *A combinatorial characterization of resolution
  width*][AtseriasDalmau2008]
* [A. Garg, M. Göös, P. Kamath, and D. Sokolov, *Monotone Circuit Lower Bounds from
  Resolution*][GargGoosKamathSokolov2020]
-/

public section

namespace Cslib.Communication.Lifting

open Cslib Cslib.Communication Cslib.Logic.PL
open Finset

/-! ### Median thresholding and subrectangle extraction -/

section TriangleSplit

private theorem exists_median_threshold {X : Type*} {P₀ : Finset X} (hP₀ : P₀.Nonempty)
    (a : X → ℤ) :
    ∃ θ : ℤ,
      P₀.card ≤ 2 * (P₀.filter fun x => a x ≤ θ).card ∧
      P₀.card ≤ 2 * (P₀.filter fun x => θ ≤ a x).card := by
  classical
  let T := P₀.image a
  have hT : T.Nonempty := hP₀.image a
  let S := T.filter fun θ => P₀.card ≤ 2 * (P₀.filter fun x => a x ≤ θ).card
  have hS : S.Nonempty := by
    refine ⟨T.max' hT, mem_filter.2 ⟨max'_mem T hT, ?_⟩⟩
    have hsub : P₀.filter (fun x => a x ≤ T.max' hT) = P₀ :=
      filter_true_of_mem fun x hx => le_max' T _ (mem_image_of_mem _ hx)
    rw [hsub]
    omega
  -- Choose the minimal threshold achieving at least half of `P₀` below or at `θ`.
  let θ := S.min' hS
  refine ⟨θ, (mem_filter.1 (min'_mem S hS)).2, ?_⟩
  let Plt := P₀.filter fun x => a x < θ
  have hpart : Plt.card + (P₀.filter fun x => θ ≤ a x).card = P₀.card := by
    have hdisj : Disjoint Plt (P₀.filter fun x => θ ≤ a x) := by
      rw [disjoint_filter]
      intro x _ h1 h2
      omega
    have hunion : Plt ∪ P₀.filter (fun x => θ ≤ a x) = P₀ := by
      ext x
      simp only [Plt, mem_union, mem_filter]
      exact ⟨by rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx, fun hx => by
        rcases lt_or_ge (a x) θ with h | h
        · exact .inl ⟨hx, h⟩
        · exact .inr ⟨hx, h⟩⟩
    rw [← card_union_of_disjoint hdisj, hunion]
  -- By minimality of `θ`, strictly fewer than half of `P₀` lie strictly below `θ`.
  by_cases hPlt : Plt.Nonempty
  · let Tlt := Plt.image a
    have hTlt : Tlt.Nonempty := hPlt.image a
    let θ' := Tlt.max' hTlt
    obtain ⟨x₀, hx₀, hax₀⟩ := mem_image.1 (max'_mem Tlt hTlt)
    have hθ'_mem_T : θ' ∈ T := mem_image.2 ⟨x₀, (mem_filter.1 hx₀).1, hax₀⟩
    have hθ'_lt : θ' < θ := by
      have hxlt : a x₀ < θ := (mem_filter.1 hx₀).2
      omega
    have hθ'_not_S : θ' ∉ S := fun hm => (not_lt_of_ge (min'_le S θ' hm)) hθ'_lt
    have hPlt_eq : Plt = P₀.filter fun x => a x ≤ θ' := by
      ext x
      simp only [Plt, mem_filter, and_congr_right_iff]
      intro hx
      exact ⟨fun h => le_max' Tlt _ (mem_image.2 ⟨x, mem_filter.2 ⟨hx, h⟩, rfl⟩),
        fun h => lt_of_le_of_lt h hθ'_lt⟩
    simp only [S, mem_filter, hθ'_mem_T, true_and, not_le] at hθ'_not_S
    rw [← hPlt_eq] at hθ'_not_S
    omega
  · rw [not_nonempty_iff_eq_empty.1 hPlt, card_empty, zero_add] at hpart
    omega

private theorem exists_subrectangle_of_triangle_union {X Y : Type*}
    {P₀ : Finset X} {Q₀ : Finset Y} (hP₀ : P₀.Nonempty)
    (a₁ a₂ : X → ℤ) (b₁ b₂ : Y → ℤ)
    (hcov : ∀ x ∈ P₀, ∀ y ∈ Q₀, a₁ x < b₁ y ∨ a₂ x < b₂ y) :
    ∃ (useFirst : Bool) (A' : Finset X) (B' : Finset Y),
      A' ⊆ P₀ ∧ B' ⊆ Q₀ ∧ P₀.card ≤ 2 * A'.card ∧ Q₀.card ≤ 2 * B'.card ∧
      ∀ x ∈ A', ∀ y ∈ B', (if useFirst then a₁ x < b₁ y else a₂ x < b₂ y) := by
  classical
  obtain ⟨θ, hle_θ, hge_θ⟩ := exists_median_threshold hP₀ a₁
  by_cases hQ1 : Q₀.card ≤ 2 * (Q₀.filter fun y => θ < b₁ y).card
  · refine ⟨true, P₀.filter (fun x => a₁ x ≤ θ), Q₀.filter (fun y => θ < b₁ y),
      filter_subset _ _, filter_subset _ _, hle_θ, hQ1, fun x hx y hy => ?_⟩
    simp only [↓reduceIte]
    exact lt_of_le_of_lt (mem_filter.1 hx).2 (mem_filter.1 hy).2
  · have hQpart : (Q₀.filter fun y => θ < b₁ y).card +
        (Q₀.filter fun y => b₁ y ≤ θ).card = Q₀.card := by
      have hdisj : Disjoint (Q₀.filter fun y => θ < b₁ y) (Q₀.filter fun y => b₁ y ≤ θ) := by
        rw [disjoint_filter]
        intro y _ h1 h2
        omega
      have hunion : Q₀.filter (fun y => θ < b₁ y) ∪ Q₀.filter (fun y => b₁ y ≤ θ) = Q₀ := by
        ext y
        simp only [mem_union, mem_filter]
        refine ⟨by rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy, fun hy => ?_⟩
        rcases lt_or_ge θ (b₁ y) with h | h
        · exact .inl ⟨hy, h⟩
        · exact .inr ⟨hy, h⟩
      rw [← card_union_of_disjoint hdisj, hunion]
    refine ⟨false, P₀.filter (fun x => θ ≤ a₁ x), Q₀.filter (fun y => b₁ y ≤ θ),
      filter_subset _ _, filter_subset _ _, hge_θ, by omega, fun x hx y hy => ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hx' := mem_filter.1 hx
    have hy' := mem_filter.1 hy
    rcases hcov x hx'.1 y hy'.1 with h1 | h2
    · exact absurd h1 (by omega)
    · exact h2

end TriangleSplit

/-! ### Counting small coordinate triples and Alice/Bob error-stripping -/

section ErrorStripping

/-- A small coordinate set `coords` (`|coords| ≤ r`) together with Alice pointers and target gadget
bits on `coords`, indexing Bob's fiber thresholds. -/
private structure SmallTriple (n m r : ℕ) where
  coords : Finset (Fin n)
  card_le : coords.card ≤ r
  assign : coords → Fin m
  bits : coords → Bool

private def smallTripleEquiv (n m r : ℕ) :
    SmallTriple n m r ≃
      Σ I : {I : Finset (Fin n) // I.card ≤ r}, (I.val → Fin m) × (I.val → Bool) where
  toFun t := ⟨⟨t.coords, t.card_le⟩, t.assign, t.bits⟩
  invFun := fun ⟨⟨coords, card_le⟩, assign, bits⟩ => ⟨coords, card_le, assign, bits⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance instFintypeSmallTriple (n m r : ℕ) :
    Fintype (SmallTriple n m r) :=
  Fintype.ofEquiv _ (smallTripleEquiv n m r).symm

private def smallTripleEncode {n m r : ℕ} (t : SmallTriple n m r) :
    Fin r → Option (Fin n × Fin m × Bool) :=
  fun k =>
    if hk : k.val < t.coords.card then
      let v := t.coords.orderIsoOfFin rfl ⟨k.val, hk⟩
      some (v.val, t.assign v, t.bits v)
    else none

private theorem smallTripleEncode_injective {n m r : ℕ} :
    Function.Injective (@smallTripleEncode n m r) := by
  intro ⟨I₁, hI₁, α₁, β₁⟩ ⟨I₂, hI₂, α₂, β₂⟩ h
  have hcard : I₁.card = I₂.card := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h0 := congrFun h ⟨I₁.card, lt_of_lt_of_le hlt hI₂⟩
      simp [smallTripleEncode, hlt] at h0
    · have h0 := congrFun h ⟨I₂.card, lt_of_lt_of_le hlt hI₁⟩
      simp [smallTripleEncode, hlt] at h0
  let e₁ := I₁.orderIsoOfFin rfl
  let e₂ := I₂.orderIsoOfFin rfl
  have hext : ∀ t : Fin I₁.card, (e₁ t).val = (e₂ (Fin.cast hcard t)).val := fun t => by
    have ht := congrFun h ⟨t.val, lt_of_lt_of_le t.isLt hI₁⟩
    have ht1 : t.val < I₁.card := t.isLt
    have ht2 : t.val < I₂.card := hcard ▸ t.isLt
    simp only [smallTripleEncode, dite_eq_left, ht1, ht2, Option.some.injEq, Prod.mk.injEq] at ht
    exact ht.1
  have hIeq : I₁ = I₂ := by
    ext v
    constructor
    · intro hv
      have he1 := hext (e₁.symm ⟨v, hv⟩)
      have hv1 : (e₁ (e₁.symm ⟨v, hv⟩)).val = v := by simp [e₁]
      rw [hv1] at he1
      rw [he1]
      exact (e₂ _).property
    · intro hv
      have h1 := hext (Fin.cast hcard.symm (e₂.symm ⟨v, hv⟩))
      have h2 : (e₂ (Fin.cast hcard (Fin.cast hcard.symm (e₂.symm ⟨v, hv⟩)))).val = v := by
        simp [e₂]
      rw [h2] at h1
      rw [← h1]
      exact (e₁ _).property
  subst hIeq
  have hα : α₁ = α₂ := by
    ext v
    have ht := congrFun h ⟨(e₁.symm v).val, lt_of_lt_of_le (e₁.symm v).isLt hI₁⟩
    simp only [smallTripleEncode, dite_eq_left, (e₁.symm v).isLt, Option.some.injEq,
      Prod.mk.injEq] at ht
    obtain ⟨_, hαv, _⟩ := ht
    simpa [e₁] using congrArg Fin.val hαv
  have hβ : β₁ = β₂ := by
    funext v
    have ht := congrFun h ⟨(e₁.symm v).val, lt_of_lt_of_le (e₁.symm v).isLt hI₁⟩
    simp only [smallTripleEncode, dite_eq_left, (e₁.symm v).isLt, Option.some.injEq,
      Prod.mk.injEq] at ht
    obtain ⟨_, _, hβv⟩ := ht
    simpa [e₁] using hβv
  subst hα
  subst hβ
  rfl

private theorem card_smallTriple_le {n m r d K : ℕ} (hn : n ≤ 2 ^ K) (hK : 1 ≤ K)
    (hm : m = 2 ^ (1000 * K)) (hr : r ≤ d / 46) :
    Fintype.card (SmallTriple n m r) ≤ 2 ^ (22 * K * d) := by
  classical
  have hcard_le : Fintype.card (SmallTriple n m r) ≤
      Fintype.card (Fin r → Option (Fin n × Fin m × Bool)) :=
    Fintype.card_le_of_injective smallTripleEncode smallTripleEncode_injective
  have htarget :
      Fintype.card (Fin r → Option (Fin n × Fin m × Bool)) = (n * m * 2 + 1) ^ r := by
    simp [Fintype.card_option, Fintype.card_prod]
    ring
  have hbase : n * m * 2 + 1 ≤ 2 ^ (1003 * K) := by
    have hK0 : K ≠ 0 := by omega
    have h2K : 2 ≤ 2 ^ K := Nat.le_self_pow hK0 2
    calc n * m * 2 + 1
        ≤ 2 ^ K * 2 ^ (1000 * K) * 2 + 2 ^ K := by
          have : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by decide)
          rw [hm]
          gcongr
      _ ≤ 2 ^ (1002 * K) + 2 ^ K := by
          have h1 : 2 ^ K * 2 ^ (1000 * K) * 2 ≤ 2 ^ K * 2 ^ (1000 * K) * 2 ^ K :=
            Nat.mul_le_mul_left _ h2K
          have h2 : 2 ^ K * 2 ^ (1000 * K) * 2 ^ K = 2 ^ (1002 * K) := by
            rw [← pow_add, ← pow_add]
            congr 1
            omega
          linarith
      _ ≤ 2 ^ (1002 * K) + 2 ^ (1002 * K) :=
          Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)) _
      _ = 2 * 2 ^ (1002 * K) := by ring
      _ ≤ 2 ^ K * 2 ^ (1002 * K) := Nat.mul_le_mul_right _ h2K
      _ = 2 ^ (1003 * K) := by
          rw [← pow_add]
          congr 1
          omega
  have hexp : 1003 * K * r ≤ 22 * K * d := by
    have hdiv : 1003 * r ≤ 22 * d := by
      have h1 : 1003 * r ≤ 1003 * (d / 46) := Nat.mul_le_mul_left _ hr
      have h2 : 46 * (d / 46) ≤ d := Nat.mul_div_le d 46
      omega
    calc 1003 * K * r = K * (1003 * r) := by ring
      _ ≤ K * (22 * d) := Nat.mul_le_mul_left K hdiv
      _ = 22 * K * d := by ring
  refine hcard_le.trans ?_
  rw [htarget]
  calc (n * m * 2 + 1) ^ r
      ≤ (2 ^ (1003 * K)) ^ r := Nat.pow_le_pow_left hbase r
    _ = 2 ^ (1003 * K * r) := by rw [← pow_mul]
    _ ≤ 2 ^ (22 * K * d) := Nat.pow_le_pow_right (by decide) hexp

private theorem fixed_coord_card_le {n m : ℕ} {P : Finset (Fin n → Fin m)}
    {I : Finset (Fin n)} {α : Fin n → Fin m} (hfix : ∀ x ∈ P, ∀ i ∈ I, x i = α i) :
    P.card ≤ m ^ (n - I.card) := by
  classical
  let proj : (Fin n → Fin m) → (↥Iᶜ → Fin m) := fun x i => x i.val
  have hinj : Set.InjOn proj (P : Set (Fin n → Fin m)) := by
    intro x hx y hy heq
    funext i
    by_cases hi : i ∈ I
    · rw [hfix x hx i hi, hfix y hy i hi]
    · exact congrFun heq ⟨i, mem_compl.2 hi⟩
  have hle : P.card ≤ Fintype.card (↥Iᶜ → Fin m) := by
    rw [← card_image_of_injOn hinj]
    exact card_le_univ _
  simpa [Fintype.card_fun, card_compl] using hle

private theorem coord_bound_of_dense {n m K E : ℕ} (hm : m = 2 ^ (1000 * K))
    {I : Finset (Fin n)} {α : Fin n → Fin m} {P : Finset (Fin n → Fin m)}
    (hfix : ∀ x ∈ P, ∀ i ∈ I, x i = α i)
    (hlt : ((m : ℝ) ^ n) < (2 : ℝ) ^ E * (P.card * ((2 : ℝ) ^ (20 * K)) ^ I.card)) :
    980 * K * I.card < E := by
  have hP_le : (P.card : ℝ) ≤ (m : ℝ) ^ (n - I.card) := by
    exact_mod_cast fixed_coord_card_le hfix
  have hI_le : I.card ≤ n := (card_le_univ I).trans_eq (Fintype.card_fin n)
  have hm_pos : (0 : ℝ) < m := by
    rw [hm]
    positivity
  have hm_eq : (m : ℝ) ^ n = (m : ℝ) ^ (n - I.card) * (m : ℝ) ^ I.card := by
    rw [← pow_add, Nat.sub_add_cancel hI_le]
  have hlt1 : (m : ℝ) ^ (n - I.card) * (m : ℝ) ^ I.card <
      (2 : ℝ) ^ E * ((m : ℝ) ^ (n - I.card) * ((2 : ℝ) ^ (20 * K)) ^ I.card) := by
    rw [← hm_eq]
    have hτnn : (0 : ℝ) ≤ ((2 : ℝ) ^ (20 * K)) ^ I.card := by positivity
    have hmul : (P.card : ℝ) * ((2 : ℝ) ^ (20 * K)) ^ I.card ≤
        (m : ℝ) ^ (n - I.card) * ((2 : ℝ) ^ (20 * K)) ^ I.card :=
      mul_le_mul_of_nonneg_right hP_le hτnn
    exact hlt.trans_le (mul_le_mul_of_nonneg_left hmul (by positivity))
  have hlt2 : (m : ℝ) ^ I.card < (2 : ℝ) ^ E * ((2 : ℝ) ^ (20 * K)) ^ I.card := by
    have hm_sub_pos : (0 : ℝ) < (m : ℝ) ^ (n - I.card) := pow_pos hm_pos _
    nlinarith
  have hpow : (2 : ℝ) ^ (980 * K * I.card) * ((2 : ℝ) ^ (20 * K)) ^ I.card =
      (m : ℝ) ^ I.card := by
    rw [hm]
    push_cast
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  rw [← hpow] at hlt2
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ (20 * K)) ^ I.card := by positivity
  have hlt3 : (2 : ℝ) ^ (980 * K * I.card) < (2 : ℝ) ^ E := lt_of_mul_lt_mul_right hlt2 hpos.le
  by_contra hge
  push Not at hge
  exact absurd (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hge) (not_le_of_gt hlt3)

/-- Structured witness extracted from `exists_dense_agreeOn`, avoiding tuple projection chains. -/
private structure DenseAgreePiece {n m : ℕ} (τ : ℝ) (F : Finset (Fin n))
    (W : Finset (Fin n → Fin m)) where
  I : Finset (Fin n)
  α : Fin n → Fin m
  subset_free : I ⊆ F
  nonempty : (agreeOn W I α).Nonempty
  subset_dom : agreeOn W I α ⊆ W
  fixed : ∀ x ∈ agreeOn W I α, ∀ i ∈ I, x i = α i
  dense : IsDense τ (F \ I) (agreeOn W I α)
  card_le : (W.card : ℝ) ≤ (agreeOn W I α).card * τ ^ I.card

private theorem nonempty_denseAgreePiece {n m : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (F : Finset (Fin n)) {W : Finset (Fin n → Fin m)} (hWne : W.Nonempty) :
    Nonempty (DenseAgreePiece τ F W) := by
  obtain ⟨I, α, hsub, hne, hdom, hfix, hdn, hcard⟩ := exists_dense_agreeOn hτ F hWne
  exact ⟨⟨I, α, hsub, hne, hdom, hfix, hdn, hcard⟩⟩

private noncomputable def chooseDenseAgreePiece {n m : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (F : Finset (Fin n)) {W : Finset (Fin n → Fin m)} (hWne : W.Nonempty) :
    DenseAgreePiece τ F W :=
  Classical.choice (nonempty_denseAgreePiece hτ F hWne)

/-- Specification of a single outer density-restored piece `q` inside `W`. -/
private structure OuterPieceSpec {n m : ℕ} (K thresh : ℕ) (W : Finset (Fin n → Fin m))
    (q : Piece n m) : Prop where
  subset : q.P ⊆ W
  nonempty : q.P.Nonempty
  fixed : ∀ x ∈ q.P, ∀ i ∈ q.I, x i = q.α i
  dense : IsDense ((2 : ℝ) ^ (20 * K)) q.Iᶜ q.P
  card_bound : ((thresh + 1 : ℕ) : ℝ) ≤ q.P.card * ((2 : ℝ) ^ (20 * K)) ^ q.I.card

/-- Output of `outerDecomp`: disjoint dense pieces covering all of `W` outside a small error set. -/
private structure OuterDecompResult {n m : ℕ} (K thresh : ℕ) (W : Finset (Fin n → Fin m)) where
  pieces : List (Piece n m)
  err : Finset (Fin n → Fin m)
  err_subset : err ⊆ W
  err_card_le : err.card ≤ thresh
  piece_spec : ∀ q ∈ pieces, OuterPieceSpec K thresh W q
  mem_or_exists : ∀ x ∈ W, x ∈ err ∨ ∃ q ∈ pieces, x ∈ q.P
  pairwise_disjoint : pieces.Pairwise (fun q₁ q₂ => Disjoint q₁.P q₂.P)
  sum_card_le : (pieces.map fun q => q.P.card).sum ≤ W.card

private theorem outerDecomp_piece_spec_cons {n m K thresh : ℕ} {W : Finset (Fin n → Fin m)}
    (hW : ¬ W.card ≤ thresh) (dp : DenseAgreePiece ((2 : ℝ) ^ (20 * K)) univ W)
    (rest : OuterDecompResult K thresh (W \ agreeOn W dp.I dp.α)) :
    ∀ q ∈ (⟨dp.I, dp.α, agreeOn W dp.I dp.α⟩ : Piece n m) :: rest.pieces,
      OuterPieceSpec K thresh W q := by
  intro q hq
  simp only [List.mem_cons] at hq
  rcases hq with rfl | hq'
  · refine ⟨dp.subset_dom, dp.nonempty, dp.fixed, ?_, ?_⟩
    · simpa only [compl_eq_univ_sdiff] using dp.dense
    · have hth : ((thresh + 1 : ℕ) : ℝ) ≤ W.card := by
        exact_mod_cast (by omega : thresh + 1 ≤ W.card)
      exact hth.trans dp.card_le
  · have hs := rest.piece_spec q hq'
    exact ⟨hs.subset.trans sdiff_subset, hs.nonempty, hs.fixed, hs.dense, hs.card_bound⟩

private theorem outerDecomp_mem_cons {n m K thresh : ℕ} {W : Finset (Fin n → Fin m)}
    (dp : DenseAgreePiece ((2 : ℝ) ^ (20 * K)) univ W)
    (rest : OuterDecompResult K thresh (W \ agreeOn W dp.I dp.α)) :
    ∀ x ∈ W, x ∈ rest.err ∨
      ∃ q ∈ (⟨dp.I, dp.α, agreeOn W dp.I dp.α⟩ : Piece n m) :: rest.pieces, x ∈ q.P := by
  intro x hx
  by_cases hxP : x ∈ agreeOn W dp.I dp.α
  · exact .inr ⟨⟨dp.I, dp.α, agreeOn W dp.I dp.α⟩, List.mem_cons_self, hxP⟩
  · rcases rest.mem_or_exists x (mem_sdiff.2 ⟨hx, hxP⟩) with herr | ⟨q, hq, hxq⟩
    · exact .inl herr
    · exact .inr ⟨q, List.mem_cons_of_mem _ hq, hxq⟩

private theorem outerDecomp_sum_card_cons {n m K thresh : ℕ} {W : Finset (Fin n → Fin m)}
    (dp : DenseAgreePiece ((2 : ℝ) ^ (20 * K)) univ W)
    (rest : OuterDecompResult K thresh (W \ agreeOn W dp.I dp.α)) :
    (((⟨dp.I, dp.α, agreeOn W dp.I dp.α⟩ : Piece n m) :: rest.pieces).map
      fun q => q.P.card).sum ≤ W.card := by
  have hpart := card_sdiff_add_card_eq_card dp.subset_dom
  have hsum := rest.sum_card_le
  simp only [List.map_cons, List.sum_cons]
  omega

private noncomputable def outerDecomp {n m : ℕ} (K thresh : ℕ)
    (W : Finset (Fin n → Fin m)) : OuterDecompResult K thresh W :=
  if hW : W.card ≤ thresh then
    { pieces := []
      err := W
      err_subset := Subset.rfl
      err_card_le := hW
      piece_spec := by simp
      mem_or_exists := fun x hx => .inl hx
      pairwise_disjoint := List.Pairwise.nil
      sum_card_le := by simp }
  else
    let hWne : W.Nonempty := Finset.card_pos.1 (by omega)
    let dp := chooseDenseAgreePiece (τ := (2 : ℝ) ^ (20 * K)) (by positivity) univ hWne
    let rest := outerDecomp K thresh (W \ agreeOn W dp.I dp.α)
    { pieces := ⟨dp.I, dp.α, agreeOn W dp.I dp.α⟩ :: rest.pieces
      err := rest.err
      err_subset := rest.err_subset.trans sdiff_subset
      err_card_le := rest.err_card_le
      piece_spec := outerDecomp_piece_spec_cons hW dp rest
      mem_or_exists := outerDecomp_mem_cons dp rest
      pairwise_disjoint := List.pairwise_cons.2
        ⟨fun q hq => disjoint_sdiff_self_right.mono_right (rest.piece_spec q hq).subset,
          rest.pairwise_disjoint⟩
      sum_card_le := outerDecomp_sum_card_cons dp rest }
termination_by W.card
decreasing_by exact card_lt_card (sdiff_ssubset dp.subset_dom dp.nonempty)

/-- Witness of a dense Alice piece containing `x` on which `a_u` is maximized at `x`. -/
private structure AlicePieceWitness {n m : ℕ} (K d : ℕ) (a_u : (Fin n → Fin m) → ℤ)
    (dom : Finset (Fin n → Fin m)) (x : Fin n → Fin m) (p : Piece n m) : Prop where
  subset : p.P ⊆ dom
  mem : x ∈ p.P
  nonempty : p.P.Nonempty
  card_le : p.I.card ≤ d / 46
  fixed : ∀ z ∈ p.P, ∀ i ∈ p.I, z i = p.α i
  dense : IsDense ((2 : ℝ) ^ (20 * K)) p.Iᶜ p.P
  max_weight : ∀ z ∈ p.P, a_u z ≤ a_u x

/-- Output of `innerPeel`: a small error subset `err ⊆ W` outside which every element `x` admits
an `a_u`-maximal dense subpiece inside `q.P`. -/
private structure InnerPeelResult {n m : ℕ} (K d thresh : ℕ) (a_u : (Fin n → Fin m) → ℤ)
    (q : Piece n m) (W : Finset (Fin n → Fin m)) where
  err : Finset (Fin n → Fin m)
  err_subset : err ⊆ W
  err_card_le : err.card ≤ thresh
  mem_witness : ∀ x ∈ W \ err, ∃ p : Piece n m, AlicePieceWitness K d a_u q.P x p

private theorem alicePieceWitness_of_denseAgree {n m K d thresh : ℕ}
    (hK : 1 ≤ K) (hm : m = 2 ^ (1000 * K)) (a_u : (Fin n → Fin m) → ℤ)
    {q : Piece n m} (hq_card : m ^ n ≤ 2 ^ (11 * K * d) * q.P.card)
    (hq_fix : ∀ x ∈ q.P, ∀ i ∈ q.I, x i = q.α i)
    (hthresh : q.P.card < 2 ^ (10 * K * d) * (thresh + 1))
    {W : Finset (Fin n → Fin m)} (hWsub : W ⊆ q.P) (hW : ¬ W.card ≤ thresh)
    (dp : DenseAgreePiece ((2 : ℝ) ^ (20 * K)) q.Iᶜ W)
    {zStar : Fin n → Fin m} (hzStar_P' : zStar ∈ agreeOn W dp.I dp.α)
    (hzStar_max : ∀ z ∈ agreeOn W dp.I dp.α, a_u z ≤ a_u zStar) :
    ∃ p : Piece n m, AlicePieceWitness K d a_u q.P zStar p := by
  classical
  let P' := agreeOn W dp.I dp.α
  let I' := q.I ∪ dp.I
  let α' := fun i => if i ∈ q.I then q.α i else dp.α i
  have hτ1 : (1 : ℝ) ≤ (2 : ℝ) ^ (20 * K) := one_le_pow₀ (by norm_num)
  have hdisj : Disjoint q.I dp.I := disjoint_compl_right.mono_right dp.subset_free
  have hfix' : ∀ z ∈ P', ∀ i ∈ I', z i = α' i := fun z hz i hi => by
    dsimp only [α']
    split_ifs with hiq
    · exact hq_fix z (dp.subset_dom.trans hWsub hz) i hiq
    · have hi1 : i ∈ dp.I := (mem_union.1 hi).resolve_left hiq
      exact dp.fixed z hz i hi1
  refine ⟨⟨I', α', P'⟩, dp.subset_dom.trans hWsub, hzStar_P', dp.nonempty, ?_, hfix', ?_,
    hzStar_max⟩
  -- Bound `|I'| ≤ d / 46` from the combined cardinality loss across `outerDecomp` and `W`.
  · have hI'_card : I'.card = q.I.card + dp.I.card := card_union_of_disjoint hdisj
    have hW_ge : ((thresh + 1 : ℕ) : ℝ) ≤ W.card := by
      exact_mod_cast (by omega : thresh + 1 ≤ W.card)
    have hmn_lt : (m : ℝ) ^ n <
        (2 : ℝ) ^ (21 * K * d) * (P'.card * ((2 : ℝ) ^ (20 * K)) ^ I'.card) := by
      have h1 : (m : ℝ) ^ n < (2 : ℝ) ^ (21 * K * d) * W.card := by
        have hqR : (m : ℝ) ^ n ≤ (2 : ℝ) ^ (11 * K * d) * q.P.card := by exact_mod_cast hq_card
        have htR : (q.P.card : ℝ) < (2 : ℝ) ^ (10 * K * d) * (thresh + 1 : ℕ) := by
          exact_mod_cast hthresh
        calc (m : ℝ) ^ n ≤ (2 : ℝ) ^ (11 * K * d) * q.P.card := hqR
          _ < (2 : ℝ) ^ (11 * K * d) * ((2 : ℝ) ^ (10 * K * d) * (thresh + 1 : ℕ)) :=
              mul_lt_mul_of_pos_left htR (pow_pos (by norm_num) _)
          _ ≤ (2 : ℝ) ^ (11 * K * d) * ((2 : ℝ) ^ (10 * K * d) * W.card) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hW_ge (pow_nonneg (by norm_num) _))
                (pow_nonneg (by norm_num) _)
          _ = (2 : ℝ) ^ (21 * K * d) * W.card := by
              rw [← mul_assoc, ← pow_add]
              congr 2
              ring
      have hτI : ((2 : ℝ) ^ (20 * K)) ^ dp.I.card ≤ ((2 : ℝ) ^ (20 * K)) ^ I'.card :=
        pow_le_pow_right₀ hτ1 (by
          rw [hI'_card]
          omega)
      calc (m : ℝ) ^ n < (2 : ℝ) ^ (21 * K * d) * W.card := h1
        _ ≤ (2 : ℝ) ^ (21 * K * d) * (P'.card * ((2 : ℝ) ^ (20 * K)) ^ dp.I.card) :=
            mul_le_mul_of_nonneg_left dp.card_le (pow_nonneg (by norm_num) _)
        _ ≤ (2 : ℝ) ^ (21 * K * d) * (P'.card * ((2 : ℝ) ^ (20 * K)) ^ I'.card) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hτI (Nat.cast_nonneg _))
              (pow_nonneg (by norm_num) _)
    have hbound := coord_bound_of_dense hm hfix' hmn_lt
    have hdiv : 980 * I'.card < 21 * d := (Nat.mul_lt_mul_left (by omega : 0 < K)).1 (by nlinarith)
    dsimp only
    omega
  · have hcompl : I'ᶜ = q.Iᶜ \ dp.I := by
      dsimp only [I']
      rw [compl_union, ← sdiff_eq_inter_compl]
    rw [hcompl]
    exact dp.dense

private noncomputable def innerPeel {n m K : ℕ} (d : ℕ) (hK : 1 ≤ K) (hm : m = 2 ^ (1000 * K))
    (a_u : (Fin n → Fin m) → ℤ)
    (q : Piece n m) (hq_card : m ^ n ≤ 2 ^ (11 * K * d) * q.P.card)
    (hq_fix : ∀ x ∈ q.P, ∀ i ∈ q.I, x i = q.α i)
    (thresh : ℕ) (hthresh : q.P.card < 2 ^ (10 * K * d) * (thresh + 1))
    (W : Finset (Fin n → Fin m)) (hWsub : W ⊆ q.P) :
    InnerPeelResult K d thresh a_u q W :=
  if hW : W.card ≤ thresh then
    { err := W
      err_subset := Subset.rfl
      err_card_le := hW
      mem_witness := fun x hx => absurd (mem_sdiff.1 hx).1 (mem_sdiff.1 hx).2 }
  else
    let hWne : W.Nonempty := Finset.card_pos.1 (by omega)
    let dp := chooseDenseAgreePiece (τ := (2 : ℝ) ^ (20 * K)) (by positivity) q.Iᶜ hWne
    let hexMax := Finset.exists_max_image (agreeOn W dp.I dp.α) a_u dp.nonempty
    let zStar := hexMax.choose
    let rest := innerPeel d hK hm a_u q hq_card hq_fix thresh hthresh (W.erase zStar)
      ((erase_subset _ _).trans hWsub)
    { err := rest.err
      err_subset := rest.err_subset.trans (erase_subset _ _)
      err_card_le := rest.err_card_le
      mem_witness := fun x hx =>
        if hxz : x = zStar then
          hxz ▸ alicePieceWitness_of_denseAgree hK hm a_u hq_card hq_fix hthresh hWsub hW dp
            hexMax.choose_spec.1 hexMax.choose_spec.2
        else
          rest.mem_witness x
            (mem_sdiff.2 ⟨mem_erase.2 ⟨hxz, (mem_sdiff.1 hx).1⟩, (mem_sdiff.1 hx).2⟩) }
termination_by W.card
decreasing_by exact card_erase_lt_of_mem (dp.subset_dom hexMax.choose_spec.1)

private theorem outerPiece_card_lower {n m K : ℕ} (d : ℕ) (hK : 1 ≤ K) (hm : m = 2 ^ (1000 * K))
    (q : Piece n m) (hq_fix : ∀ x ∈ q.P, ∀ i ∈ q.I, x i = q.α i)
    (hbd : (m : ℝ) ^ n <
      (2 : ℝ) ^ (10 * K * d) * (q.P.card * ((2 : ℝ) ^ (20 * K)) ^ q.I.card)) :
    m ^ n ≤ 2 ^ (11 * K * d) * q.P.card := by
  have hI_bound := coord_bound_of_dense hm hq_fix hbd
  have hdiv : 980 * q.I.card < 10 * d := (Nat.mul_lt_mul_left (by omega : 0 < K)).1 (by nlinarith)
  have hτ_le : ((2 : ℝ) ^ (20 * K)) ^ q.I.card ≤ (2 : ℝ) ^ (K * d) := by
    rw [← pow_mul]
    refine pow_le_pow_right₀ (by norm_num) ?_
    have : 20 * q.I.card ≤ d := by omega
    calc 20 * K * q.I.card = K * (20 * q.I.card) := by ring
      _ ≤ K * d := Nat.mul_le_mul_left K this
  have hR : (m : ℝ) ^ n ≤ (2 : ℝ) ^ (11 * K * d) * q.P.card := by
    calc (m : ℝ) ^ n
        ≤ (2 : ℝ) ^ (10 * K * d) * (q.P.card * ((2 : ℝ) ^ (20 * K)) ^ q.I.card) := hbd.le
      _ ≤ (2 : ℝ) ^ (10 * K * d) * (q.P.card * (2 : ℝ) ^ (K * d)) := by gcongr
      _ = (2 : ℝ) ^ (11 * K * d) * q.P.card := by
          have : (2 : ℝ) ^ (10 * K * d) * (q.P.card * (2 : ℝ) ^ (K * d)) =
              ((2 : ℝ) ^ (10 * K * d) * (2 : ℝ) ^ (K * d)) * q.P.card := by ring
          rw [this, ← pow_add]
          congr 2
          ring
  exact_mod_cast hR

private theorem card_foldr_union_le {α β : Type*} [DecidableEq β]
    (L : List α) (f : α → Finset β) :
    (L.foldr (fun q acc => f q ∪ acc) ∅).card ≤ (L.map fun q => (f q).card).sum := by
  induction L with
  | nil => simp
  | cons q qs ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    exact (card_union_le _ _).trans (Nat.add_le_add_left ih _)

private theorem subset_foldr_union {α β : Type*} [DecidableEq β]
    {L : List α} (f : α → Finset β) {q : α} (hq : q ∈ L) :
    f q ⊆ L.foldr (fun r acc => f r ∪ acc) ∅ := by
  induction L with
  | nil => contradiction
  | cons r rs ih =>
    rcases List.mem_cons.1 hq with rfl | hrs
    · exact subset_union_left
    · exact (ih hrs).trans subset_union_right

section NodeErrorSets

variable {n m K s : ℕ}

private theorem outerDecomp_piece_card_lower (d : ℕ) (hK : 1 ≤ K)
    (hm : m = 2 ^ (1000 * K)) (X' : Finset (Fin n → Fin m)) {q : Piece n m}
    (hq : q ∈ (outerDecomp K (m ^ n / 2 ^ (10 * K * d)) X').pieces) :
    m ^ n ≤ 2 ^ (11 * K * d) * q.P.card := by
  have hthresh_lt : (m : ℝ) ^ n <
      (2 : ℝ) ^ (10 * K * d) * (((m ^ n / 2 ^ (10 * K * d) + 1 : ℕ)) : ℝ) := by
    exact_mod_cast Nat.lt_mul_div_succ (m ^ n) (Nat.two_pow_pos (10 * K * d))
  have hspec :=
    (outerDecomp K (m ^ n / 2 ^ (10 * K * d)) X').piece_spec q hq
  have hmul : (2 : ℝ) ^ (10 * K * d) * (((m ^ n / 2 ^ (10 * K * d) + 1 : ℕ)) : ℝ) ≤
      (2 : ℝ) ^ (10 * K * d) * (q.P.card * ((2 : ℝ) ^ (20 * K)) ^ q.I.card) :=
    mul_le_mul_of_nonneg_left hspec.card_bound (by positivity)
  exact outerPiece_card_lower d hK hm q hspec.fixed (hthresh_lt.trans_le hmul)

private noncomputable def stepNodeXPeel (d : ℕ) (hK : 1 ≤ K)
    (hm : m = 2 ^ (1000 * K)) (a_u : (Fin n → Fin m) → ℤ)
    (prevX : Finset (Fin n → Fin m)) (q : Piece n m) : Finset (Fin n → Fin m) :=
  open Classical in
  let X' := (univ : Finset (Fin n → Fin m)) \ prevX
  let out := outerDecomp K (m ^ n / 2 ^ (10 * K * d)) X'
  if hq : q ∈ out.pieces then
    (innerPeel d hK hm a_u q (outerDecomp_piece_card_lower d hK hm X' hq)
      (out.piece_spec q hq).fixed (q.P.card / 2 ^ (10 * K * d))
      (Nat.lt_mul_div_succ q.P.card (Nat.two_pow_pos (10 * K * d))) q.P Subset.rfl).err
  else ∅

private noncomputable def stepNodeXSet (d : ℕ) (hK : 1 ≤ K)
    (hm : m = 2 ^ (1000 * K)) (a_u : (Fin n → Fin m) → ℤ)
    (prevX : Finset (Fin n → Fin m)) : Finset (Fin n → Fin m) :=
  open Classical in
  let out := outerDecomp K (m ^ n / 2 ^ (10 * K * d))
    ((univ : Finset (Fin n → Fin m)) \ prevX)
  out.err ∪ out.pieces.foldr (fun q acc => stepNodeXPeel d hK hm a_u prevX q ∪ acc) ∅

private theorem stepNodeXSet_card_le (d : ℕ) (hK : 1 ≤ K)
    (hm : m = 2 ^ (1000 * K)) (a_u : (Fin n → Fin m) → ℤ)
    (prevX : Finset (Fin n → Fin m)) :
    (stepNodeXSet d hK hm a_u prevX).card * 2 ^ (10 * K * d) ≤ 2 * m ^ n := by
  classical
  let X' := (univ : Finset (Fin n → Fin m)) \ prevX
  let out := outerDecomp K (m ^ n / 2 ^ (10 * K * d)) X'
  let peel := stepNodeXPeel d hK hm a_u prevX
  let errIn := out.pieces.foldr (fun q acc => peel q ∪ acc) ∅
  have houtC : out.err.card * 2 ^ (10 * K * d) ≤ m ^ n :=
    (Nat.mul_le_mul_right _ out.err_card_le).trans (Nat.div_mul_le_self _ _)
  have hpeelC : ∀ q ∈ out.pieces, (peel q).card * 2 ^ (10 * K * d) ≤ q.P.card := by
    intro q hq
    dsimp only [peel, stepNodeXPeel]
    split_ifs with h
    · have hle := (innerPeel d hK hm a_u q (outerDecomp_piece_card_lower d hK hm X' h)
        (out.piece_spec q h).fixed (q.P.card / 2 ^ (10 * K * d))
        (Nat.lt_mul_div_succ q.P.card (Nat.two_pow_pos (10 * K * d))) q.P Subset.rfl).err_card_le
      exact (Nat.mul_le_mul_right _ hle).trans (Nat.div_mul_le_self _ _)
    · exact absurd hq h
  have hlistC : ∀ (Ls : List (Piece n m)), (∀ q ∈ Ls, q ∈ out.pieces) →
      (Ls.map fun q => (peel q).card).sum * 2 ^ (10 * K * d) ≤
        (Ls.map fun q => q.P.card).sum := by
    intro Ls
    induction Ls with
    | nil =>
      intro _
      simp
    | cons q qs ih =>
      intro hqs
      simp only [List.map_cons, List.sum_cons, add_mul]
      exact Nat.add_le_add (hpeelC q (hqs q List.mem_cons_self))
        (ih fun r hr => hqs r (List.mem_cons_of_mem _ hr))
  have hinC : errIn.card * 2 ^ (10 * K * d) ≤ m ^ n := by
    calc errIn.card * 2 ^ (10 * K * d)
        ≤ (out.pieces.map fun q => (peel q).card).sum * 2 ^ (10 * K * d) :=
          Nat.mul_le_mul_right _ (card_foldr_union_le out.pieces peel)
      _ ≤ (out.pieces.map fun q => q.P.card).sum := hlistC out.pieces fun _ h => h
      _ ≤ X'.card := out.sum_card_le
      _ ≤ m ^ n := by simpa [Fintype.card_fun] using card_le_univ X'
  calc (stepNodeXSet d hK hm a_u prevX).card * 2 ^ (10 * K * d)
      ≤ (out.err.card + errIn.card) * 2 ^ (10 * K * d) :=
        Nat.mul_le_mul_right _ (card_union_le _ _)
    _ = out.err.card * 2 ^ (10 * K * d) + errIn.card * 2 ^ (10 * K * d) := add_mul _ _ _
    _ ≤ m ^ n + m ^ n := Nat.add_le_add houtC hinC
    _ = 2 * m ^ n := by ring

private theorem stepNodeXSet_lookup (d : ℕ) (hK : 1 ≤ K)
    (hm : m = 2 ^ (1000 * K)) (a_u : (Fin n → Fin m) → ℤ)
    (prevX : Finset (Fin n → Fin m)) {x : Fin n → Fin m}
    (hxPrev : x ∉ prevX) (hxErr : x ∉ stepNodeXSet d hK hm a_u prevX) :
    ∃ p : Piece n m, AlicePieceWitness K d a_u (univ \ prevX) x p := by
  classical
  let X' := (univ : Finset (Fin n → Fin m)) \ prevX
  let out := outerDecomp K (m ^ n / 2 ^ (10 * K * d)) X'
  let peel := stepNodeXPeel d hK hm a_u prevX
  have hxNotOut : x ∉ out.err := fun h => hxErr (mem_union_left _ h)
  have hxNotIn : x ∉ out.pieces.foldr (fun q acc => peel q ∪ acc) ∅ :=
    fun h => hxErr (mem_union_right _ h)
  rcases out.mem_or_exists x (mem_sdiff.2 ⟨mem_univ x, hxPrev⟩) with h | ⟨q, hqL, hxq⟩
  · exact absurd h hxNotOut
  · have hnotPeel : x ∉ peel q := fun h => hxNotIn (subset_foldr_union peel hqL h)
    let inRes := innerPeel d hK hm a_u q (outerDecomp_piece_card_lower d hK hm X' hqL)
      (out.piece_spec q hqL).fixed (q.P.card / 2 ^ (10 * K * d))
      (Nat.lt_mul_div_succ q.P.card (Nat.two_pow_pos (10 * K * d))) q.P Subset.rfl
    have hnotIn : x ∉ inRes.err := by
      dsimp only [peel, stepNodeXPeel] at hnotPeel
      split_ifs at hnotPeel with h
      · exact hnotPeel
      · exact absurd hqL h
    obtain ⟨p, hp⟩ := inRes.mem_witness x (mem_sdiff.2 ⟨hxq, hnotIn⟩)
    exact ⟨p, hp.subset.trans (out.piece_spec q hqL).subset, hp.mem, hp.nonempty, hp.card_le,
      hp.fixed, hp.dense, hp.max_weight⟩

private noncomputable def stepNodeYAllow (d : ℕ)
    (prevY : Finset (Fin n → Fin m → Bool)) (t : SmallTriple n m (d / 46)) :
    Finset (Fin n → Fin m → Bool) :=
  open Classical in
  ((univ : Finset (Fin n → Fin m → Bool)) \ prevY).filter fun y =>
    ∀ i : t.coords, y i.val (t.assign i) = t.bits i

private noncomputable def stepNodeYBad (d : ℕ)
    (b_u : (Fin n → Fin m → Bool) → ℤ) (prevY : Finset (Fin n → Fin m → Bool))
    (t : SmallTriple n m (d / 46)) : Finset (Fin n → Fin m → Bool) :=
  open Classical in
  (stepNodeYAllow d prevY t).filter fun y =>
    ((stepNodeYAllow d prevY t).filter fun y' => b_u y ≤ b_u y').card * 2 ^ (40 * K * d) <
      2 ^ (m * n)

private noncomputable def stepNodeYSet (d : ℕ)
    (b_u : (Fin n → Fin m → Bool) → ℤ) (prevY : Finset (Fin n → Fin m → Bool)) :
    Finset (Fin n → Fin m → Bool) :=
  open Classical in
  (univ : Finset (SmallTriple n m (d / 46))).biUnion (stepNodeYBad (K := K) d b_u prevY)

private theorem stepNodeYSet_card_le (d : ℕ) (hn : n ≤ 2 ^ K) (hK : 1 ≤ K)
    (hm : m = 2 ^ (1000 * K)) (b_u : (Fin n → Fin m → Bool) → ℤ)
    (prevY : Finset (Fin n → Fin m → Bool)) :
    (stepNodeYSet (K := K) d b_u prevY).card * 2 ^ (18 * K * d) ≤ 2 ^ (m * n) := by
  classical
  have hbad_card : ∀ t : SmallTriple n m (d / 46),
      (stepNodeYBad (K := K) d b_u prevY t).card * 2 ^ (40 * K * d) ≤ 2 ^ (m * n) := by
    intro t
    by_cases hne : (stepNodeYBad (K := K) d b_u prevY t).Nonempty
    · obtain ⟨yMin, hyMin, hmin⟩ :=
        Finset.exists_min_image (stepNodeYBad (K := K) d b_u prevY t) b_u hne
      have hsub : stepNodeYBad (K := K) d b_u prevY t ⊆
          (stepNodeYAllow d prevY t).filter fun y' => b_u yMin ≤ b_u y' :=
        fun y hy => mem_filter.2 ⟨(mem_filter.1 hy).1, hmin y hy⟩
      exact (Nat.mul_le_mul_right _ (card_le_card hsub)).trans (mem_filter.1 hyMin).2.le
    · rw [not_nonempty_iff_eq_empty.1 hne, card_empty, zero_mul]
      exact Nat.zero_le _
  have hsum_le : (stepNodeYSet (K := K) d b_u prevY).card * 2 ^ (40 * K * d) ≤
      2 ^ (22 * K * d) * 2 ^ (m * n) := by
    calc (stepNodeYSet (K := K) d b_u prevY).card * 2 ^ (40 * K * d)
        ≤ (∑ t : SmallTriple n m (d / 46),
            (stepNodeYBad (K := K) d b_u prevY t).card) * 2 ^ (40 * K * d) :=
          Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ t : SmallTriple n m (d / 46),
            (stepNodeYBad (K := K) d b_u prevY t).card * 2 ^ (40 * K * d) := sum_mul _ _ _
      _ ≤ ∑ _t : SmallTriple n m (d / 46), 2 ^ (m * n) := sum_le_sum fun t _ => hbad_card t
      _ = Fintype.card (SmallTriple n m (d / 46)) * 2 ^ (m * n) := by simp
      _ ≤ 2 ^ (22 * K * d) * 2 ^ (m * n) :=
          Nat.mul_le_mul_right _ (card_smallTriple_le hn hK hm le_rfl)
  have hsplit : 2 ^ (40 * K * d) = 2 ^ (18 * K * d) * 2 ^ (22 * K * d) := by
    rw [← pow_add]
    congr 1
    ring
  rw [hsplit, ← mul_assoc, mul_comm (2 ^ (22 * K * d)) (2 ^ (m * n))] at hsum_le
  exact Nat.le_of_mul_le_mul_right hsum_le (by positivity)

private theorem stepNodeYSet_lower (d : ℕ)
    (b_u : (Fin n → Fin m → Bool) → ℤ) (prevY : Finset (Fin n → Fin m → Bool))
    {I : Finset (Fin n)} {α : Fin n → Fin m} {β : Fin n → Bool} (hI : I.card ≤ d / 46)
    {y : Fin n → Fin m → Bool} (hyPrev : y ∉ prevY)
    (hyErr : y ∉ stepNodeYSet (K := K) d b_u prevY) (hyAllow : ∀ i ∈ I, y i (α i) = β i) :
    2 ^ (m * n) ≤ 2 ^ (40 * K * d) *
      (((univ \ prevY).filter fun y' =>
        (∀ i ∈ I, y' i (α i) = β i) ∧ b_u y ≤ b_u y')).card := by
  classical
  let t : SmallTriple n m (d / 46) := ⟨I, hI, fun i => α i.val, fun i => β i.val⟩
  have hyAllowT : y ∈ stepNodeYAllow d prevY t :=
    mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ y, hyPrev⟩, fun i => hyAllow i.val i.property⟩
  have hyNotBad : y ∉ stepNodeYBad (K := K) d b_u prevY t :=
    fun h => hyErr (mem_biUnion.2 ⟨t, mem_univ t, h⟩)
  simp only [stepNodeYBad, mem_filter, not_and, not_lt] at hyNotBad
  have hyNotBad' := hyNotBad hyAllowT
  have heq : ((stepNodeYAllow d prevY t).filter fun y' => b_u y ≤ b_u y') =
      (univ \ prevY).filter fun y' => (∀ i ∈ I, y' i (α i) = β i) ∧ b_u y ≤ b_u y' := by
    ext y'
    simp only [stepNodeYAllow, mem_filter]
    exact ⟨fun ⟨⟨hy1, hy2⟩, hy3⟩ => ⟨hy1, fun i hi => hy2 ⟨i, hi⟩, hy3⟩,
      fun ⟨hy1, hy2, hy3⟩ => ⟨⟨hy1, fun i => hy2 i.val i.property⟩, hy3⟩⟩
  rw [← heq]
  linarith

/-- Cumulative Alice and Bob error sets accumulated up to node `u`. -/
private structure ErrorPair (n m : ℕ) where
  alice : Finset (Fin n → Fin m)
  bob : Finset (Fin n → Fin m → Bool)

variable {φ : CNF (Fin n)}

private noncomputable def cumErrors (d : ℕ) (hK : 1 ≤ K) (hm : m = 2 ^ (1000 * K))
    (D : TriangleDag (CnfSearch (n := n) φ m) s) : ℕ → ErrorPair n m
  | 0 => ⟨∅, ∅⟩
  | u + 1 =>
    let prev := cumErrors d hK hm D u
    if hu : u < s then
      ⟨prev.alice ∪ stepNodeXSet d hK hm (D.aliceWeight ⟨u, hu⟩) prev.alice,
       prev.bob ∪ stepNodeYSet (K := K) d (D.bobWeight ⟨u, hu⟩) prev.bob⟩
    else prev

private theorem cumErrors_mono (d : ℕ) (hK : 1 ≤ K) (hm : m = 2 ^ (1000 * K))
    (D : TriangleDag (CnfSearch φ m) s) {u v : ℕ} (huv : u ≤ v) :
    (cumErrors d hK hm D u).alice ⊆ (cumErrors d hK hm D v).alice ∧
      (cumErrors d hK hm D u).bob ⊆ (cumErrors d hK hm D v).bob := by
  induction huv with
  | refl => exact ⟨Subset.rfl, Subset.rfl⟩
  | @step k _ ih =>
    refine ⟨ih.1.trans ?_, ih.2.trans ?_⟩
    · dsimp only [cumErrors]
      split_ifs <;> [exact subset_union_left; exact Subset.rfl]
    · dsimp only [cumErrors]
      split_ifs <;> [exact subset_union_left; exact Subset.rfl]

private theorem cumErrors_card_le (d : ℕ) (hn : n ≤ 2 ^ K) (hK : 1 ≤ K) (hm : m = 2 ^ (1000 * K))
    (D : TriangleDag (CnfSearch φ m) s) (u : ℕ) :
    (cumErrors d hK hm D u).alice.card * 2 ^ (10 * K * d) ≤ u * (2 * m ^ n) ∧
      (cumErrors d hK hm D u).bob.card * 2 ^ (18 * K * d) ≤ u * 2 ^ (m * n) := by
  induction u with
  | zero => simp [cumErrors]
  | succ u ih =>
    have stepCard : ∀ {α : Type} [DecidableEq α] (prev step : Finset α) (W M : ℕ),
        prev.card * W ≤ u * M → step.card * W ≤ M → (prev ∪ step).card * W ≤ (u + 1) * M :=
      fun prev step W M h1 h2 =>
        calc (prev ∪ step).card * W ≤ (prev.card + step.card) * W :=
              Nat.mul_le_mul_right _ (card_union_le prev step)
          _ = prev.card * W + step.card * W := add_mul _ _ _
          _ ≤ u * M + M := Nat.add_le_add h1 h2
          _ = (u + 1) * M := by ring
    dsimp only [cumErrors]
    split_ifs with hu
    · exact ⟨stepCard _ _ _ _ ih.1 (stepNodeXSet_card_le d hK hm (D.aliceWeight ⟨u, hu⟩) _),
        stepCard _ _ _ _ ih.2 (stepNodeYSet_card_le d hn hK hm (D.bobWeight ⟨u, hu⟩) _)⟩
    · exact ⟨ih.1.trans (Nat.mul_le_mul_right _ (Nat.le_succ u)),
        ih.2.trans (Nat.mul_le_mul_right _ (Nat.le_succ u))⟩

private theorem stepNodeX_lookup_below (d : ℕ) (hK : 1 ≤ K) (hm : m = 2 ^ (1000 * K))
    (D : TriangleDag (CnfSearch φ m) s)
    {u : Fin s} {x : Fin n → Fin m} (hx : x ∉ (cumErrors d hK hm D (u.val + 1)).alice) :
    ∃ p : Piece n m,
      AlicePieceWitness K d (D.aliceWeight u) (univ \ (cumErrors d hK hm D u.val).alice) x p := by
  have hx' : x ∉ (cumErrors d hK hm D u.val).alice ∪
      stepNodeXSet d hK hm (D.aliceWeight u) (cumErrors d hK hm D u.val).alice := by
    simpa [cumErrors, dite_eq_left, u.isLt] using hx
  exact stepNodeXSet_lookup d hK hm (D.aliceWeight u) (cumErrors d hK hm D u.val).alice
    (fun h => hx' (mem_union_left _ h)) (fun h => hx' (mem_union_right _ h))

private theorem stepNodeY_below (d : ℕ) (hK : 1 ≤ K) (hm : m = 2 ^ (1000 * K))
    (D : TriangleDag (CnfSearch φ m) s)
    {u : Fin s} {I : Finset (Fin n)} {α : Fin n → Fin m} {β : Fin n → Bool}
    (hI : I.card ≤ d / 46) {y : Fin n → Fin m → Bool}
    (hy : y ∉ (cumErrors d hK hm D (u.val + 1)).bob)
    (hyAllow : ∀ i ∈ I, y i (α i) = β i) :
    2 ^ (m * n) ≤ 2 ^ (40 * K * d) *
      (((univ \ (cumErrors d hK hm D u.val).bob).filter fun y' =>
        (∀ i ∈ I, y' i (α i) = β i) ∧ D.bobWeight u y ≤ D.bobWeight u y')).card := by
  have hy' : y ∉ (cumErrors d hK hm D u.val).bob ∪
      stepNodeYSet (K := K) d (D.bobWeight u) (cumErrors d hK hm D u.val).bob := by
    simpa [cumErrors, dite_eq_left, u.isLt] using hy
  exact stepNodeYSet_lower (K := K) d (D.bobWeight u) (cumErrors d hK hm D u.val).bob hI
    (fun h => hy' (mem_union_left _ h)) (fun h => hy' (mem_union_right _ h)) hyAllow

end NodeErrorSets

end ErrorStripping

/-! ### Top-down invariant descent and GGKS lifting theorems -/

section TopDownDescent

private structure GoodState {n m K s w₀ : ℕ} (d : ℕ) (φ : CNF (Fin n))
    (S : CNF.DuplicatorStrategy φ (w₀ + 1)) (hK : 1 ≤ K)
    (hm : m = 2 ^ (1000 * K))
    (D : TriangleDag (CnfSearch φ m) s) (v : Fin s) where
  I : Finset (Fin n)
  hI : I.card ≤ d / 46
  α : Fin n → Fin m
  ρ : Fin n → Bool
  hMem : S.Mem ρ I
  P : Finset (Fin n → Fin m)
  hPne : P.Nonempty
  hPsub : P ⊆ univ \ (cumErrors d hK hm D v.val).alice
  hPfix : ∀ x ∈ P, ∀ i ∈ I, x i = α i
  hPdense : IsDense ((3 : ℝ) / 4 * (2 : ℝ) ^ (20 * K)) Iᶜ P
  Q : Finset (Fin n → Fin m → Bool)
  hQsub : Q ⊆ univ \ (cumErrors d hK hm D v.val).bob
  hQallow : ∀ y ∈ Q, ∀ i ∈ I, y i (α i) = ρ i
  hQcard : 2 ^ (m * n) ≤ 2 ^ (40 * K * d) * Q.card
  hTri : ∀ x ∈ P, ∀ y ∈ Q, D.aliceWeight v x < D.bobWeight v y

private theorem spread_condition {n K d : ℕ} (hn : n ≤ 2 ^ K) (hK : 1 ≤ K) (hd : d ≤ n) :
    16 * (n : ℝ) * ((40 * K * d + 1 : ℕ) + 1 : ℝ) ≤
      (3 : ℝ) / 8 * (2 : ℝ) ^ (20 * K) := by
  have hd2K : d ≤ 2 ^ K := hd.trans hn
  have hK2K : K ≤ 2 ^ K := (Nat.lt_pow_self (a := 2) (n := K) (by decide)).le
  have h1_le : 1 ≤ 2 ^ K * 2 ^ K :=
    (Nat.one_le_pow K 2 (by decide)).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos K))
  have hKd : K * d ≤ 2 ^ K * 2 ^ K := Nat.mul_le_mul hK2K hd2K
  have h40 : 40 * K * d + 2 ≤ 42 * (2 ^ K * 2 ^ K) := by nlinarith
  have hnat : 8 * (16 * n * (40 * K * d + 2)) ≤ 3 * 2 ^ (20 * K) := by
    have h13 : 16 * n * (40 * K * d + 2) ≤ 2 ^ (13 * K) :=
      calc 16 * n * (40 * K * d + 2)
          ≤ 16 * 2 ^ K * (42 * (2 ^ K * 2 ^ K)) := by gcongr
        _ = 672 * 2 ^ (3 * K) := by ring
        _ ≤ 2 ^ 10 * 2 ^ (3 * K) := Nat.mul_le_mul_right _ (by decide)
        _ ≤ 2 ^ (10 * K) * 2 ^ (3 * K) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
        _ = 2 ^ (13 * K) := by
            rw [← pow_add]
            congr 1
            ring
    have hpow : 8 * 2 ^ (13 * K) ≤ 2 ^ (20 * K) := by
      calc 8 * 2 ^ (13 * K) = 2 ^ 3 * 2 ^ (13 * K) := by norm_num
        _ = 2 ^ (3 + 13 * K) := (pow_add 2 3 (13 * K)).symm
        _ ≤ 2 ^ (20 * K) := Nat.pow_le_pow_right (by decide) (by omega)
    calc 8 * (16 * n * (40 * K * d + 2))
        ≤ 8 * 2 ^ (13 * K) := Nat.mul_le_mul_left 8 h13
      _ ≤ 2 ^ (20 * K) := hpow
      _ ≤ 3 * 2 ^ (20 * K) := by omega
  have hR : (8 : ℝ) * (16 * (n : ℝ) * ((40 * K * d + 1 : ℕ) + 1 : ℝ)) ≤
      3 * (2 : ℝ) ^ (20 * K) := by
    push_cast
    cast_linarith [hnat]
  linarith

private theorem isDense_mono_rate {n m : ℕ} {τ τ' : ℝ} {F : Finset (Fin n)}
    {X : Finset (Fin n → Fin m)} (h : τ' ≤ τ) (h0 : 0 ≤ τ') (hd : IsDense τ F X) :
    IsDense τ' F X := by
  intro J hJ hJne α
  have h1 := hd J hJ hJne α
  have h2 : τ' ^ J.card ≤ τ ^ J.card := pow_le_pow_left₀ h0 h _
  have h3 : (0 : ℝ) ≤ ((X.filter fun x => ∀ i ∈ J, x i = α i).card : ℝ) := Nat.cast_nonneg _
  exact (mul_le_mul_of_nonneg_left h2 h3).trans h1

private theorem exists_fix_blocks_of_card_ge {n m : ℕ}
    (B : Finset (Fin n → Fin m → Bool)) (I : Finset (Fin n))
    (α : Fin n → Fin m) (ρ : Fin n → Bool) (D_Q : ℕ)
    (hBallow : ∀ y ∈ B, ∀ i ∈ I, y i (α i) = ρ i)
    (hBcard : 2 ^ (m * n) ≤ 2 ^ D_Q * B.card) :
    ∃ Yf ⊆ B, (∀ y ∈ Yf, ∀ y' ∈ Yf, ∀ i ∉ Iᶜ, y i = y' i) ∧
      (2 : ℝ) ^ (Iᶜ.card * m) ≤ (2 : ℝ) ^ D_Q * Yf.card := by
  classical
  have hB_eq : allowing B I α ρ = B := filter_true_of_mem hBallow
  obtain ⟨η, _, hYf_card⟩ := exists_fix_blocks B I α ρ
  let Yf := B.filter fun y => ∀ i ∈ I, y i = η i
  rw [hB_eq] at hYf_card
  refine ⟨Yf, filter_subset _ _, fun y hy y' hy' i hi => ?_, ?_⟩
  · simp only [mem_compl, not_not] at hi
    rw [(mem_filter.1 hy).2 i hi, (mem_filter.1 hy').2 i hi]
  · have hsplit : m * n = Iᶜ.card * m + I.card * m := by
      have : Iᶜ.card + I.card = n := by rw [card_compl_add_card, Fintype.card_fin]
      calc m * n = n * m := mul_comm _ _
        _ = (Iᶜ.card + I.card) * m := by rw [this]
        _ = Iᶜ.card * m + I.card * m := add_mul _ _ _
    have h1 : (2 : ℝ) ^ (Iᶜ.card * m) * (2 : ℝ) ^ (I.card * m) ≤
        (2 : ℝ) ^ D_Q * (Yf.card * (2 : ℝ) ^ (m * I.card)) := by
      have hA : (2 : ℝ) ^ (m * n) ≤ (2 : ℝ) ^ D_Q * B.card := by exact_mod_cast hBcard
      have hC : (B.card : ℝ) ≤ (Yf.card : ℝ) * (2 : ℝ) ^ (m * I.card) := by
        simpa only [Yf] using hYf_card
      rw [← pow_add, ← hsplit]
      exact hA.trans (mul_le_mul_of_nonneg_left hC (by positivity))
    rw [mul_comm m I.card] at h1
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (I.card * m) := by positivity
    nlinarith

private theorem GoodState.q_nonempty {n m K s w₀ d : ℕ} {φ : CNF (Fin n)}
    {S : CNF.DuplicatorStrategy φ (w₀ + 1)} {hK : 1 ≤ K} {hm : m = 2 ^ (1000 * K)}
    {D : TriangleDag (CnfSearch φ m) s} {v : Fin s} (hv : GoodState d φ S hK hm D v) :
    hv.Q.Nonempty := by
  refine card_pos.1 ?_
  by_contra hq0
  simp only [not_lt, Nat.le_zero] at hq0
  have hq := hv.hQcard
  rw [hq0, mul_zero] at hq
  exact absurd hq (not_le_of_gt (Nat.two_pow_pos (m * n)))

private theorem goodState_leaf_false {n K s w₀ cWidth d : ℕ} {φ : CNF (Fin n)}
    {S : CNF.DuplicatorStrategy φ (w₀ + 1)} (hn : n ≤ 2 ^ K) (hK : 1 ≤ K)
    (hd : d ≤ n) (hdc : d + cWidth ≤ w₀ + 1) (hcw : ∀ c ∈ φ, c.width ≤ cWidth)
    {D : TriangleDag (CnfSearch φ (2 ^ (1000 * K))) s} {v : Fin s}
    (hv : GoodState d φ S hK rfl D v) {c : Clause (Fin n)}
    (hcLeaf : ∀ x y, D.aliceWeight v x < D.bobWeight v y → CnfSearch φ (2 ^ (1000 * K)) x y c) :
    False := by
  classical
  -- Extend the Duplicator assignment to cover the variables of clause `c`.
  let I_c := c.toFinset.image Prod.fst
  have hIc_le : I_c.card ≤ c.width := card_image_le
  have hQne := hv.q_nonempty
  have hcφ : c ∈ φ := (hcLeaf hv.hPne.choose hQne.choose
    (hv.hTri _ hv.hPne.choose_spec _ hQne.choose_spec)).1
  obtain ⟨ρ', hMem', hρ'⟩ := S.exists_extend_union hv.hMem I_c (by
    have := hv.hI.trans (Nat.div_le_self d 46)
    have := hcw c hcφ
    omega)
  -- Realize `ρ'` via the full-range lemma on `(hv.P, Yf)` inside the leaf triangle.
  obtain ⟨Yf, hYf_sub, hYf_fix, hYf_card⟩ :=
    exists_fix_blocks_of_card_ge hv.Q hv.I hv.α hv.ρ (40 * K * d) hv.hQallow hv.hQcard
  have hXfix : ∀ x ∈ hv.P, ∀ x' ∈ hv.P, ∀ i ∉ hv.Iᶜ, x i = x' i := fun x hx x' hx' i hi => by
    simp only [mem_compl, not_not] at hi
    rw [hv.hPfix x hx i hi, hv.hPfix x' hx' i hi]
  have hrD : 16 * (hv.Iᶜ.card : ℝ) * ((40 * K * d : ℕ) + 1 : ℝ) ≤
      (3 : ℝ) / 4 * (2 : ℝ) ^ (20 * K) := by
    have h1 : hv.Iᶜ.card ≤ n := (card_le_univ hv.Iᶜ).trans_eq (Fintype.card_fin n)
    have h2 : (40 * K * d : ℕ) ≤ 40 * K * d + 1 := Nat.le_succ _
    calc 16 * (hv.Iᶜ.card : ℝ) * ((40 * K * d : ℕ) + 1 : ℝ)
        ≤ 16 * (n : ℝ) * ((40 * K * d + 1 : ℕ) + 1 : ℝ) := by gcongr
      _ ≤ (3 : ℝ) / 8 * (2 : ℝ) ^ (20 * K) := spread_condition hn hK hd
      _ ≤ (3 : ℝ) / 4 * (2 : ℝ) ^ (20 * K) := by
          have : (0 : ℝ) ≤ (2 : ℝ) ^ (20 * K) := by positivity
          linarith
  obtain ⟨x, hxP, y, hyYf, hind⟩ := exists_forall_eq_of_isDense (by positivity) hv.hPne hXfix
    hv.hPdense hYf_fix hYf_card hrD (fun _ i => ρ' i)
  have hyQ : y ∈ hv.Q := hYf_sub hyYf
  -- Since `ind x y` agrees with `ρ'` on `hv.I ∪ I_c`, `ρ'` falsifies `c`, contradicting `hMem'`.
  have hfal : CNF.Falsifies (ind x y) (hv.I ∪ I_c) c := by
    have heval := (hcLeaf x y (hv.hTri x hxP y hyQ)).2
    intro l hl
    refine ⟨mem_union_right _ (mem_image.2 ⟨l, List.mem_toFinset.2 hl, rfl⟩), fun heq => ?_⟩
    have ht : c.eval (ind x y) = true := (Clause.eval_eq_true_iff _ _).2 ⟨l, hl, heq⟩
    rw [ht] at heval
    contradiction
  have hcongr : ∀ i ∈ hv.I ∪ I_c, ind x y i = ρ' i := fun i _ => by
    by_cases hi : i ∈ hv.I
    · rw [ind_apply, hv.hPfix x hxP i hi, hv.hQallow y hyQ i hi, hρ' i hi]
    · exact hind i (mem_compl.2 hi)
  have hfal' : CNF.Falsifies ρ' (hv.I ∪ I_c) c := fun l hl => by
    obtain ⟨hlm, hln⟩ := hfal l hl
    refine ⟨hlm, ?_⟩
    rw [← hcongr l.1 hlm]
    exact hln
  exact S.not_falsifies hMem' c hcφ hfal'

private theorem goodState_choose_child {n K s w₀ d : ℕ} {φ : CNF (Fin n)}
    {S : CNF.DuplicatorStrategy φ (w₀ + 1)} {hK : 1 ≤ K}
    {D : TriangleDag (CnfSearch φ (2 ^ (1000 * K))) s} {v : Fin s}
    (hv : GoodState d φ S hK rfl D v) {i₁ i₂ : Fin v.val}
    (hcov : ∀ x y, D.aliceWeight v x < D.bobWeight v y →
      D.aliceWeight (Fin.castLE v.isLt.le i₁) x < D.bobWeight (Fin.castLE v.isLt.le i₁) y ∨
      D.aliceWeight (Fin.castLE v.isLt.le i₂) x < D.bobWeight (Fin.castLE v.isLt.le i₂) y) :
    ∃ (u : Fin s) (A' : Finset (Fin n → Fin (2 ^ (1000 * K))))
      (B' : Finset (Fin n → Fin (2 ^ (1000 * K)) → Bool)),
      u.val < v.val ∧ A' ⊆ hv.P ∧ B' ⊆ hv.Q ∧ A'.Nonempty ∧
      IsDense ((3 : ℝ) / 8 * (2 : ℝ) ^ (20 * K)) hv.Iᶜ A' ∧
      2 ^ (2 ^ (1000 * K) * n) ≤ 2 ^ (40 * K * d + 1) * B'.card ∧
      ∀ x ∈ A', ∀ y ∈ B', D.aliceWeight u x < D.bobWeight u y := by
  obtain ⟨useFirst, A', B', hA'P, hB'Q, hPA', hQB', hAB⟩ :=
    exists_subrectangle_of_triangle_union hv.hPne
      (D.aliceWeight (Fin.castLE v.isLt.le i₁)) (D.aliceWeight (Fin.castLE v.isLt.le i₂))
      (D.bobWeight (Fin.castLE v.isLt.le i₁)) (D.bobWeight (Fin.castLE v.isLt.le i₂))
      (fun x hx y hy => hcov x y (hv.hTri x hx y hy))
  let u : Fin s := if useFirst then Fin.castLE v.isLt.le i₁ else Fin.castLE v.isLt.le i₂
  have hA'ne : A'.Nonempty := by
    refine card_pos.1 ?_
    have := hv.hPne.card_pos
    omega
  refine ⟨u, A', B', by dsimp only [u]; split_ifs <;> [exact i₁.isLt; exact i₂.isLt],
    hA'P, hB'Q, hA'ne, ?_, ?_, ?_⟩
  · have hsub := hv.hPdense.of_subset (τ := (3 : ℝ) / 4 * (2 : ℝ) ^ (20 * K))
      (c := 2) (by positivity) (by norm_num) hA'P (by exact_mod_cast hPA')
    have hrate : ((3 : ℝ) / 4 * (2 : ℝ) ^ (20 * K)) / 2 = (3 : ℝ) / 8 * (2 : ℝ) ^ (20 * K) := by
      ring
    rwa [hrate] at hsub
  · calc 2 ^ (2 ^ (1000 * K) * n) ≤ 2 ^ (40 * K * d) * hv.Q.card := hv.hQcard
      _ ≤ 2 ^ (40 * K * d) * (2 * B'.card) := Nat.mul_le_mul_left _ hQB'
      _ = 2 ^ (40 * K * d + 1) * B'.card := by
          rw [pow_succ]
          ring
  · intro x hx y hy
    have h := hAB x hx y hy
    dsimp only [u]
    cases useFirst <;> simpa using h

private theorem goodState_step_next {n K s w₀ cWidth d : ℕ} {φ : CNF (Fin n)}
    {S : CNF.DuplicatorStrategy φ (w₀ + 1)} (hn : n ≤ 2 ^ K) (hK : 1 ≤ K)
    (hd : d ≤ n) (hdc : d + cWidth ≤ w₀ + 1)
    {D : TriangleDag (CnfSearch φ (2 ^ (1000 * K))) s} {v : Fin s}
    (hv : GoodState d φ S hK rfl D v) {i₁ i₂ : Fin v.val}
    (hcov : ∀ x y, D.aliceWeight v x < D.bobWeight v y →
      D.aliceWeight (Fin.castLE v.isLt.le i₁) x < D.bobWeight (Fin.castLE v.isLt.le i₁) y ∨
      D.aliceWeight (Fin.castLE v.isLt.le i₂) x < D.bobWeight (Fin.castLE v.isLt.le i₂) y) :
    ∃ u : Fin s, u.val < v.val ∧ Nonempty (GoodState d φ S hK rfl D u) := by
  classical
  -- Step 1: Pick a dense subrectangle `A' × B'` contained in a child triangle `u < v`.
  obtain ⟨u, A', B', huv_lt, hA'P, hB'Q, hA'ne, hA'dense, hB'card, hAB'⟩ :=
    goodState_choose_child hv hcov
  have hcumX := (cumErrors_mono d hK rfl D huv_lt).1
  have hcumY := (cumErrors_mono d hK rfl D huv_lt).2
  -- Step 2: Look up each `x ∈ A'`'s dense `a_u`-maximal piece and extend the Duplicator state.
  have hxNode : ∀ x ∈ A', ∃ p : Piece n (2 ^ (1000 * K)),
      AlicePieceWitness K d (D.aliceWeight u) (univ \ (cumErrors d hK rfl D u.val).alice) x p :=
    fun x hx =>
      stepNodeX_lookup_below d hK rfl D fun h => (mem_sdiff.1 (hv.hPsub (hA'P hx))).2 (hcumX h)
  have : Nonempty (Piece n (2 ^ (1000 * K))) := ⟨⟨∅, fun _ => ⟨0, by positivity⟩, ∅⟩⟩
  choose! p₁ hp₁ using hxNode
  have hρ_ext : ∀ x ∈ A', ∃ ρ' : Fin n → Bool,
      S.Mem ρ' (hv.I ∪ (p₁ x).I) ∧ ∀ i ∈ hv.I, ρ' i = hv.ρ i := fun x hx =>
    S.exists_extend_union hv.hMem (p₁ x).I (by
      have h1 := hv.hI
      have h2 := (hp₁ x hx).card_le
      omega)
  choose! ρ' hρ'_spec using hρ_ext
  -- Step 3: Fix Bob's blocks on `hv.I` and use full-range to pick a consistent `(x, y) ∈ A' × B'`.
  obtain ⟨Yf, hYf_sub, hYf_fix, hYf_card⟩ := exists_fix_blocks_of_card_ge B' hv.I hv.α hv.ρ
    (40 * K * d + 1) (fun y hy => hv.hQallow y (hB'Q hy)) hB'card
  have hXfix : ∀ x ∈ A', ∀ x' ∈ A', ∀ i ∉ hv.Iᶜ, x i = x' i := fun x hx x' hx' i hi => by
    simp only [mem_compl, not_not] at hi
    rw [hv.hPfix x (hA'P hx) i hi, hv.hPfix x' (hA'P hx') i hi]
  have hrD : 16 * (hv.Iᶜ.card : ℝ) * ((40 * K * d + 1 : ℕ) + 1 : ℝ) ≤
      (3 : ℝ) / 8 * (2 : ℝ) ^ (20 * K) := by
    have h1 : hv.Iᶜ.card ≤ n := (card_le_univ hv.Iᶜ).trans_eq (Fintype.card_fin n)
    exact (by gcongr : 16 * (hv.Iᶜ.card : ℝ) * ((40 * K * d + 1 : ℕ) + 1 : ℝ) ≤
      16 * (n : ℝ) * ((40 * K * d + 1 : ℕ) + 1 : ℝ)).trans (spread_condition hn hK hd)
  obtain ⟨x, hxA', y, hyYf, hind⟩ := exists_forall_eq_of_isDense (by positivity) hA'ne
    hXfix hA'dense hYf_fix hYf_card hrD (fun x i => ρ' x i)
  -- Step 4: Assemble the new `GoodState` at node `u` from `p₁ x` and Bob's suffix fiber above `y`.
  have hyB' : y ∈ B' := hYf_sub hyYf
  have hp := hp₁ x hxA'
  have hy_not_err : y ∉ (cumErrors d hK rfl D (u.val + 1)).bob := fun h =>
    (mem_sdiff.1 (hv.hQsub (hB'Q hyB'))).2 (hcumY h)
  have hy_allow : ∀ i ∈ (p₁ x).I, y i ((p₁ x).α i) = ρ' x i := fun i hi => by
    rw [← hp.fixed x hp.mem i hi]
    by_cases hiv : i ∈ hv.I
    · rw [hv.hPfix x (hA'P hxA') i hiv, hv.hQallow y (hB'Q hyB') i hiv, (hρ'_spec x hxA').2 i hiv]
    · exact hind i (mem_compl.2 hiv)
  refine ⟨u, huv_lt, ⟨{
    I := (p₁ x).I, hI := hp.card_le, α := (p₁ x).α, ρ := ρ' x
    hMem := S.restrict (hρ'_spec x hxA').1 subset_union_right
    P := (p₁ x).P, hPne := hp.nonempty, hPsub := hp.subset, hPfix := hp.fixed
    hPdense := isDense_mono_rate
      (by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (20 * K) by positivity])
      (by positivity) hp.dense
    Q := (univ \ (cumErrors d hK rfl D u.val).bob).filter fun y' =>
      (∀ i ∈ (p₁ x).I, y' i ((p₁ x).α i) = ρ' x i) ∧ D.bobWeight u y ≤ D.bobWeight u y'
    hQsub := filter_subset _ _
    hQallow := fun _ hy' => by
      obtain ⟨_, hallow, _⟩ := mem_filter.1 hy'
      exact hallow
    hQcard := stepNodeY_below d hK rfl D hp.card_le hy_not_err hy_allow
    hTri := fun z hz y' hy' => by
      have h1 := hp.max_weight z hz
      have h2 := hAB' x hxA' y hyB'
      obtain ⟨_, _, h3⟩ := mem_filter.1 hy'
      omega }⟩⟩

private theorem goodState_contradiction {n K s w₀ cWidth : ℕ} (d : ℕ) {φ : CNF (Fin n)}
    (S : CNF.DuplicatorStrategy φ (w₀ + 1)) (hn : n ≤ 2 ^ K) (hK : 1 ≤ K)
    (hd : d ≤ n) (hdc : d + cWidth ≤ w₀ + 1)
    (hcw : ∀ c ∈ φ, c.width ≤ cWidth)
    (D : TriangleDag (CnfSearch φ (2 ^ (1000 * K))) s)
    (v : Fin s) (hv : GoodState d φ S hK rfl D v) : False := by
  have hmain : ∀ k (v : Fin s), v.val = k → GoodState d φ S hK rfl D v → False := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hvk hv
      rcases D.step v with ⟨c, hcLeaf⟩ | ⟨i₁, i₂, hcov⟩
      · exact goodState_leaf_false hn hK hd hdc hcw hv hcLeaf
      · obtain ⟨u, huv_lt, ⟨hgood_u⟩⟩ := goodState_step_next hn hK hd hdc hv hcov
        exact ih u.val (hvk ▸ huv_lt) u rfl hgood_u
  exact hmain v.val v rfl hv

private theorem four_mul_le_of_cumError_bound {c u K d M : ℕ} (e s₀ : ℕ)
    (hu : u ≤ 2 ^ (K * d)) (he : 2 + s₀ + K * d ≤ e * K * d)
    (hcum : c * 2 ^ (e * K * d) ≤ u * (2 ^ s₀ * M)) : 4 * c ≤ M := by
  have hpow : 4 * 2 ^ s₀ * 2 ^ (K * d) ≤ 2 ^ (e * K * d) := by
    calc 4 * 2 ^ s₀ * 2 ^ (K * d)
        = 2 ^ (2 + s₀ + K * d) := by
          rw [pow_add, pow_add]
          norm_num
      _ ≤ 2 ^ (e * K * d) := Nat.pow_le_pow_right (by decide) he
  have hmul : (4 * c) * (2 ^ s₀ * 2 ^ (K * d)) ≤ M * (2 ^ s₀ * 2 ^ (K * d)) := by
    calc (4 * c) * (2 ^ s₀ * 2 ^ (K * d))
        = c * (4 * 2 ^ s₀ * 2 ^ (K * d)) := by ring
      _ ≤ c * 2 ^ (e * K * d) := Nat.mul_le_mul_left c hpow
      _ ≤ u * (2 ^ s₀ * M) := hcum
      _ ≤ 2 ^ (K * d) * (2 ^ s₀ * M) := Nat.mul_le_mul_right _ hu
      _ = M * (2 ^ s₀ * 2 ^ (K * d)) := by ring
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

private theorem root_dense_sdiff {n K : ℕ}
    {E : Finset (Fin n → Fin (2 ^ (1000 * K)))}
    (hE : 4 * E.card ≤ (2 ^ (1000 * K)) ^ n) :
    IsDense ((3 : ℝ) / 4 * (2 : ℝ) ^ (20 * K)) (∅ : Finset (Fin n))ᶜ (univ \ E) := by
  let m := 2 ^ (1000 * K)
  have hP₀_card : 3 * m ^ n ≤ 4 * (univ \ E).card := by
    have hE' : 4 * E.card ≤ m ^ n := hE
    have h1 : (univ \ E).card + E.card = m ^ n := by
      simpa [m, Fintype.card_fun] using card_sdiff_add_card_eq_card (subset_univ E)
    omega
  have hm_pos : (2 : ℝ) ^ (20 * K) ≤ m := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 20 * K ≤ 1000 * K)
  have hUdense : IsDense ((2 : ℝ) ^ (20 * K)) (∅ : Finset (Fin n))ᶜ
      (univ : Finset (Fin n → Fin m)) := by
    rw [compl_empty]
    exact isDense_univ (by positivity) hm_pos _
  have hsub := hUdense.of_subset (c := (4 : ℝ) / 3) (by positivity) (by norm_num)
    (subset_univ (univ \ E)) (by
      have hR : (3 : ℝ) * ((univ : Finset (Fin n → Fin m)).card : ℝ) ≤ 4 * (univ \ E).card := by
        have hmR : (3 * m ^ n : ℝ) ≤ 4 * (univ \ E).card := by exact_mod_cast hP₀_card
        simpa [Fintype.card_fun] using hmR
      linarith)
  have hrate : ((2 : ℝ) ^ (20 * K)) / ((4 : ℝ) / 3) = (3 : ℝ) / 4 * (2 : ℝ) ^ (20 * K) := by
    ring
  rwa [hrate] at hsub

/-- **GGKS DAG-like lifting for `TriangleDag`**: if `S` is a Duplicator strategy for `φ` with
`w₀ + 1` pebbles, `2 ≤ n`, `1 ≤ d ≤ n`, `d + cWidth ≤ w₀ + 1`, and every clause of `φ` has width at
most `cWidth`, then every binary `TriangleDag` solving `CnfSearch φ (2 ^ (1000 * ⌈log₂ n⌉))` has
strictly more than `2 ^ (⌈log₂ n⌉ * d)` nodes. -/
theorem two_pow_lt_triangleDag_of_duplicatorStrategy {n w₀ d cWidth s : ℕ}
    {φ : CNF (Fin n)} (S : CNF.DuplicatorStrategy φ (w₀ + 1))
    (hn2 : 2 ≤ n) (hd1 : 1 ≤ d) (hd : d ≤ n) (hdc : d + cWidth ≤ w₀ + 1)
    (hcw : ∀ c ∈ φ, c.width ≤ cWidth)
    (D : TriangleDag (CnfSearch φ (2 ^ (1000 * Nat.clog 2 n))) s) :
    2 ^ (Nat.clog 2 n * d) < s := by
  classical
  by_contra hs
  push Not at hs
  let K := Nat.clog 2 n
  have hK : 1 ≤ K := Nat.clog_pos (by decide) (by omega)
  have hn : n ≤ 2 ^ K := Nat.le_pow_clog (by decide) n
  let m := 2 ^ (1000 * K)
  -- Bound the cumulative Alice and Bob error sets at the root by `1 / 4` of the domain.
  have hcum := cumErrors_card_le d hn hK (rfl : m = 2 ^ (1000 * K)) D D.root.val
  have hu : D.root.val ≤ 2 ^ (K * d) := (Nat.lt_of_lt_of_le D.root.isLt hs).le
  have hXerr4 : 4 * (cumErrors d hK rfl D D.root.val).alice.card ≤ m ^ n :=
    four_mul_le_of_cumError_bound 10 1 hu (by nlinarith) (by simpa using hcum.1)
  have hYerr4 : 4 * (cumErrors d hK rfl D D.root.val).bob.card ≤ 2 ^ (m * n) :=
    four_mul_le_of_cumError_bound 18 0 hu (by nlinarith) (by simpa using hcum.2)
  -- Construct the initial `GoodState` at `D.root` and derive a contradiction by descent.
  let P₀ : Finset (Fin n → Fin m) := univ \ (cumErrors d hK rfl D D.root.val).alice
  let Q₀ : Finset (Fin n → Fin m → Bool) := univ \ (cumErrors d hK rfl D D.root.val).bob
  have hP₀ne : P₀.Nonempty := card_pos.1 (by
    have h1 : P₀.card + (cumErrors d hK rfl D D.root.val).alice.card = m ^ n := by
      simpa [P₀, Fintype.card_fun] using
        card_sdiff_add_card_eq_card (subset_univ (cumErrors d hK rfl D D.root.val).alice)
    have : 0 < m ^ n := by positivity
    omega)
  have hQ₀_card : 3 * 2 ^ (m * n) ≤ 4 * Q₀.card := by
    have hcard_univ : (univ : Finset (Fin n → Fin m → Bool)).card = 2 ^ (m * n) := by
      simp [← pow_mul, mul_comm]
    have h1 : Q₀.card + (cumErrors d hK rfl D D.root.val).bob.card = 2 ^ (m * n) := by
      simpa [Q₀, hcard_univ] using
        card_sdiff_add_card_eq_card (subset_univ (cumErrors d hK rfl D D.root.val).bob)
    omega
  have hQ₀bound : 2 ^ (m * n) ≤ 2 ^ (40 * K * d) * Q₀.card := by
    have hpow : 2 ≤ 2 ^ (40 * K * d) := Nat.le_self_pow (by nlinarith) 2
    nlinarith
  obtain ⟨σ₀, d₀, hσ₀⟩ := S.nonempty
  exact goodState_contradiction d S hn hK hd hdc hcw D D.root
    { I := ∅, hI := by simp, α := fun _ => ⟨0, by positivity⟩, ρ := σ₀
      hMem := S.restrict hσ₀ (empty_subset d₀), P := P₀, hPne := hP₀ne
      hPsub := Subset.rfl, hPfix := by simp, hPdense := root_dense_sdiff hXerr4
      Q := Q₀, hQsub := Subset.rfl, hQallow := by simp, hQcard := hQ₀bound
      hTri := fun x _ y _ => D.rootUniv x y }

/-- GGKS DAG-like lifting from Resolution refutation width (`¬ φ.RefutableInWidth w₀`) to
`TriangleDag` size. -/
theorem two_pow_lt_triangleDag_of_not_refutableInWidth {n w₀ d cWidth s : ℕ}
    {φ : CNF (Fin n)} (hwidth : ¬ φ.RefutableInWidth w₀)
    (hn2 : 2 ≤ n) (hd1 : 1 ≤ d) (hd : d ≤ n) (hdc : d + cWidth ≤ w₀ + 1)
    (hcw : ∀ c ∈ φ, c.width ≤ cWidth)
    (D : TriangleDag (CnfSearch φ (2 ^ (1000 * Nat.clog 2 n))) s) :
    2 ^ (Nat.clog 2 n * d) < s := by
  have hne : ∀ c ∈ φ, c.width ≠ w₀ + 1 := by
    intro c hc
    have := hcw c hc
    omega
  exact two_pow_lt_triangleDag_of_duplicatorStrategy
    (CNF.DuplicatorStrategy.ofNotRefutableInWidth hne hwidth) hn2 hd1 hd hdc hcw D

/-- **GGKS DAG-like lifting for `RectangleDag`**: every binary rectangle-DAG solving
`CnfSearch φ m` has strictly more than `2 ^ (⌈log₂ n⌉ * d)` nodes. -/
theorem two_pow_lt_rectangleDag_of_duplicatorStrategy {n w₀ d cWidth s : ℕ}
    {φ : CNF (Fin n)} (S : CNF.DuplicatorStrategy φ (w₀ + 1))
    (hn2 : 2 ≤ n) (hd1 : 1 ≤ d) (hd : d ≤ n) (hdc : d + cWidth ≤ w₀ + 1)
    (hcw : ∀ c ∈ φ, c.width ≤ cWidth)
    (D : RectangleDag (CnfSearch φ (2 ^ (1000 * Nat.clog 2 n))) s) :
    2 ^ (Nat.clog 2 n * d) < s := by
  classical
  exact two_pow_lt_triangleDag_of_duplicatorStrategy S hn2 hd1 hd hdc hcw D.toTriangleDag

/-- **GGKS DAG-like lifting for `DagProtocol`**: every dag-like protocol with `k` inner nodes and
depth `t` solving `CnfSearch φ (2 ^ (1000 * ⌈log₂ n⌉))` satisfies
`2 ^ (⌈log₂ n⌉ * d) < (k * 2 ^ t + 1) * 2 ^ (t + 1)`. -/
theorem two_pow_lt_dagProtocol_of_duplicatorStrategy {n w₀ d cWidth k t : ℕ}
    {φ : CNF (Fin n)} (S : CNF.DuplicatorStrategy φ (w₀ + 1))
    (hn2 : 2 ≤ n) (hd1 : 1 ≤ d) (hd : d ≤ n) (hdc : d + cWidth ≤ w₀ + 1)
    (hcw : ∀ c ∈ φ, c.width ≤ cWidth)
    {P : DagProtocol (Fin n → Fin (2 ^ (1000 * Nat.clog 2 n)))
      (Fin n → Fin (2 ^ (1000 * Nat.clog 2 n)) → Bool) (Clause (Fin n)) k}
    (hP : P.Solves (CnfSearch φ (2 ^ (1000 * Nat.clog 2 n))) Set.univ Set.univ)
    (ht : P.depth ≤ t) :
    2 ^ (Nat.clog 2 n * d) < (k * 2 ^ t + 1) * 2 ^ (t + 1) := by
  obtain ⟨s, D, hs⟩ := DagProtocol.Solves.exists_triangleDag hP ht
  exact (two_pow_lt_triangleDag_of_duplicatorStrategy S hn2 hd1 hd hdc hcw D).trans_le hs

end TopDownDescent

end Cslib.Communication.Lifting
