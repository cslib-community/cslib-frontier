/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Disjoint
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Choose.Basic

import CslibFrontier.Foundations.Combinatorics.SetFamily.HiltonMilnerGreeneKleitmanAndBaranyai.ErdosKoRado
import CslibFrontier.Foundations.Combinatorics.SetFamily.HiltonMilnerGreeneKleitmanAndBaranyai.LeftShifting
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Baranyai's (1975) Complete Uniform Hypergraph `1`-Factorization Theorem

Pure-Mathlib, strictly zero-`Real` (`assert_not_exists Real`) proof of Baranyai's (1975) theorem
decomposing the complete `k`-uniform hypergraph `K_n^{(k)}` (when `1 ≤ k ≤ n` and `k ∣ n`) into
`(n - 1).choose (k - 1)` pairwise-disjoint perfect `1`-factors, each of size `n / k`.

## Main definitions

* `Cslib.Combinatorics.ExtremalSetFamily.IsHypergraphOneFactor`: a perfect `1`-factor (regular
  exact partition) of the complete `k`-uniform hypergraph on `Fin n`.

## Main results

* `Cslib.Combinatorics.ExtremalSetFamily.baranyai_complete_hypergraph_factorization`: Baranyai's
  `1`-factorization theorem for all `1 ≤ k ≤ n` with `k ∣ n`.

## Implementation notes

The proof follows Brouwer and Schrijver's inductive stage-by-stage construction (`AlmostFactor`)
over `r = 0, 1, …, n`. At each step `r → r + 1`, a doubly-stochastic `ℚ`-valued weight matrix
between `Fin M` and cloned small subsets `S` (`S.card < k`, multiplicity `(n - r - 1).choose
(k - S.card - 1)`) establishes Hall's marriage condition directly over `ℚ`, avoiding any `Real`
import or continuous flow machinery.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.ExtremalSetFamily

open Finset
open LeftShifting
open Splitting
open scoped BigOperators

/-- A perfect `1`-factor (regular exact partition) of the complete `k`-uniform hypergraph on
`Fin n`: every edge has size `k` and every vertex `x : Fin n` lies in a unique edge of `M`. -/
structure IsHypergraphOneFactor (n k : ℕ) (M : Finset (Finset (Fin n))) : Prop where
  /-- Every edge in `M` is a `k`-subset of `Fin n`. -/
  subset_powersetCard : M ⊆ univ.powersetCard k
  /-- Every vertex belongs to a unique edge of `M`. -/
  existsUnique_mem : ∀ x : Fin n, ∃! e : Finset (Fin n), e ∈ M ∧ x ∈ e

section BaranyaiHelpers

/-- Inductive `r`-stage Baranyai multiplicity table on `Fin r` (`0 ≤ r ≤ n`). -/
private structure AlmostFactor (n k m M r : ℕ) where
  a : Fin M → Finset (Fin r) → ℕ
  hcard_le : ∀ i S, 0 < a i S → S.card ≤ k
  hrow_sum : ∀ i : Fin M, ∑ S : Finset (Fin r), a i S = m
  hvert_deg : ∀ (i : Fin M) (x : Fin r), ∑ S ∈ univ.filter (fun S => x ∈ S), a i S = 1
  hcol_sum : ∀ S : Finset (Fin r), S.card ≤ k →
    ∑ i : Fin M, a i S = (n - r).choose (k - S.card)

/-- Splitting equivalence `Finset (Fin (r + 1)) ≃ Bool × Finset (Fin r)` recording membership of
`Fin.last r` and the restriction to `Fin r`. -/
private def finsetSuccEquiv (r : ℕ) : Finset (Fin (r + 1)) ≃ Bool × Finset (Fin r) where
  toFun T := (decide (Fin.last r ∈ T), restrictCastSucc T)
  invFun p :=
    if p.fst then insert (Fin.last r) (p.snd.map (Fin.castSuccEmb (n := r)))
    else p.snd.map (Fin.castSuccEmb (n := r))
  left_inv T := by
    dsimp only
    by_cases h : Fin.last r ∈ T
    · simp only [h, decide_true, ↓reduceIte]
      exact insert_last_map_preimage_of_mem h
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact map_castSucc_preimage_of_notMem h
  right_inv := fun ⟨b, S⟩ => by
    dsimp only
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, decide_eq_false_iff_not]
      refine ⟨by simp [Fin.castSucc_ne_last], ?_⟩
      ext x
      simp [restrictCastSucc]
    · simp only [↓reduceIte, Prod.mk.injEq, decide_eq_true_eq]
      refine ⟨Finset.mem_insert_self _ _, ?_⟩
      ext x
      simp [restrictCastSucc, Fin.castSucc_ne_last]

/-- Multiplicity of clones `(n - r - 1).choose (k - S.card - 1)` for a small subset `S` at stage `r`
in Brouwer–Schrijver's inductive Baranyai proof. -/
private def baranyaiCloneCard (n k r : ℕ) (S : Finset (Fin r)) : ℕ :=
  (n - r - 1).choose (k - S.card - 1)

/-- Small subsets of `Fin r` (those with strictly fewer than `k` elements) at Baranyai stage `r`. -/
private abbrev BaranyaiSmall (r k : ℕ) := {S : Finset (Fin r) // S.card < k}

/-- Cloned right-hand side vertex type in the Brouwer–Schrijver Hall matching at stage `r`. -/
private abbrev BaranyaiClone (n k r : ℕ) :=
  Σ S : BaranyaiSmall r k, Fin (baranyaiCloneCard n k r S.val)

section AlmostFactorStep

variable {n k m M r : ℕ}

/-- Total remaining vertex-slot deficit in row `i` of an `r`-stage `AlmostFactor` equals `n - r`. -/
private lemma AlmostFactor.row_deficit (hkm : k * m = n) (af : AlmostFactor n k m M r)
    (i : Fin M) :
    ∑ S : Finset (Fin r), af.a i S * (k - S.card) = n - r := by
  have hsum_k : ∑ S : Finset (Fin r), af.a i S * k = n := by
    rw [← Finset.sum_mul, af.hrow_sum i, mul_comm, hkm]
  have hsum_card : ∑ S : Finset (Fin r), af.a i S * S.card = r := by
    have h1 : ∀ S : Finset (Fin r), af.a i S * S.card =
        ∑ x : Fin r, if x ∈ S then af.a i S else 0 := fun S => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]
      congr 2
      ext x
      simp
    simp_rw [h1]
    rw [Finset.sum_comm]
    calc ∑ x : Fin r, ∑ S : Finset (Fin r), (if x ∈ S then af.a i S else 0)
        = ∑ x : Fin r, ∑ S ∈ univ.filter (fun S : Finset (Fin r) => x ∈ S), af.a i S :=
            Finset.sum_congr rfl fun x _ => (Finset.sum_filter _ _).symm
      _ = ∑ _x : Fin r, 1 := Finset.sum_congr rfl fun x _ => af.hvert_deg i x
      _ = r := by simp
  have hadd : (∑ S : Finset (Fin r), af.a i S * (k - S.card)) +
      (∑ S : Finset (Fin r), af.a i S * S.card) = ∑ S : Finset (Fin r), af.a i S * k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases h0 : af.a i S = 0
    · simp [h0]
    · have hSk := af.hcard_le i S (Nat.pos_of_ne_zero h0)
      rw [← Nat.mul_add, Nat.sub_add_cancel hSk]
  omega

/-- Brouwer–Schrijver `ℚ`-fractional Hall matching: there exists a bijection
`f : Fin M ≃ BaranyaiClone n k r` selecting for each row `i` an active small subset
(`1 ≤ af.a i (f i).fst.val`). -/
private lemma AlmostFactor.exists_hall_matching (hkm : k * m = n) (hr : r < n)
    (af : AlmostFactor n k m M r) :
    ∃ f : Fin M → BaranyaiClone n k r,
      Function.Bijective f ∧ ∀ i : Fin M, 1 ≤ af.a i (f i).fst.val := by
  set Small := BaranyaiSmall r k
  set R := BaranyaiClone n k r
  let Nbd (i : Fin M) : Finset R := univ.filter fun y : R => 1 ≤ af.a i y.fst.val
  let wt (i : Fin M) (y : R) : ℚ :=
    ((af.a i y.fst.val * (k - y.fst.val.card) : ℕ) : ℚ) /
      (((n - r) * baranyaiCloneCard n k r y.fst.val : ℕ) : ℚ)
  have ha_zero_of_d_zero : ∀ (S : Finset (Fin r)), S.card < k → baranyaiCloneCard n k r S = 0 →
      ∀ i : Fin M, af.a i S = 0 := by
    intro S hSk hd0 i
    have hlt : n - r - 1 < k - S.card - 1 := by
      by_contra hge
      have hpos : 0 < baranyaiCloneCard n k r S := Nat.choose_pos (by omega)
      omega
    have hch0 : (n - r).choose (k - S.card) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hsum0 := af.hcol_sum S hSk.le
    rw [hch0] at hsum0
    exact Finset.sum_eq_zero_iff.mp hsum0 i (Finset.mem_univ i)
  -- Phase 1: Every row sum of `wt` equals `1`.
  have hwt_row : ∀ i : Fin M, ∑ y : R, wt i y = 1 := by
    intro i
    rw [Fintype.sum_sigma]
    have hfiber : ∀ S : Small,
        ∑ _c : Fin (baranyaiCloneCard n k r S.val), wt i ⟨S, _c⟩ =
          ((af.a i S.val * (k - S.val.card) : ℕ) : ℚ) / ((n - r : ℕ) : ℚ) := fun S => by
      by_cases hd0 : baranyaiCloneCard n k r S.val = 0
      · have ha0 : af.a i S.val = 0 := ha_zero_of_d_zero S.val S.property hd0 i
        have hemp : IsEmpty (Fin (baranyaiCloneCard n k r S.val)) := by
          rw [hd0]
          infer_instance
        rw [Fintype.sum_empty, ha0]
        simp
      · have hconst : ∀ c : Fin (baranyaiCloneCard n k r S.val), wt i ⟨S, c⟩ =
            ((af.a i S.val * (k - S.val.card) : ℕ) : ℚ) /
              (((n - r) * baranyaiCloneCard n k r S.val : ℕ) : ℚ) :=
          fun _ => rfl
        simp_rw [hconst]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hd_ne : (baranyaiCloneCard n k r S.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
        have hnr_ne : ((n - r : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        field_simp [hd_ne, hnr_ne]
    simp_rw [hfiber, ← Finset.sum_div]
    have hsum_small : ∑ S : Small, ((af.a i S.val * (k - S.val.card) : ℕ) : ℚ) =
        ((n - r : ℕ) : ℚ) := by
      rw [← Nat.cast_sum]
      congr 1
      have h1 : ∑ S : Small, af.a i S.val * (k - S.val.card) =
          ∑ S : Finset (Fin r), af.a i S * (k - S.card) := by
        let filt := univ.filter fun S : Finset (Fin r) => S.card < k
        have heq : ∑ S : Small, af.a i S.val * (k - S.val.card) =
            ∑ S : {S : Finset (Fin r) // S ∈ filt}, af.a i S.val * (k - S.val.card) :=
          Fintype.sum_equiv
            { toFun := fun ⟨S, hS⟩ => ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩⟩
              invFun := fun ⟨S, hS⟩ => ⟨S, (Finset.mem_filter.mp hS).right⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl } _ _ (fun _ => rfl)
        rw [heq, Finset.sum_coe_sort filt (fun S => af.a i S * (k - S.card))]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hnot => ?_
        have hge : k ≤ S.card := by
          by_contra hlt
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
        simp [Nat.sub_eq_zero_of_le hge]
      rw [h1, af.row_deficit hkm i]
    rw [hsum_small]
    exact div_self (Nat.cast_ne_zero.mpr (by omega))
  -- Phase 2: Every column sum of `wt` equals `1`, giving `|R| = M` and Hall's condition.
  have hwt_col : ∀ y : R, ∑ i : Fin M, wt i y = 1 := by
    intro ⟨S, c⟩
    have hd_pos : 0 < baranyaiCloneCard n k r S.val := Nat.pos_of_ne_zero fun h0 => by
      have hc := c.isLt
      omega
    have hnr_pos : 0 < n - r := by omega
    have hks_pos : 0 < k - S.val.card := Nat.sub_pos_of_lt S.property
    dsimp only [wt]
    rw [← Finset.sum_div, ← Nat.cast_sum, ← Finset.sum_mul, af.hcol_sum S.val S.property.le]
    have habs : (n - r).choose (k - S.val.card) * (k - S.val.card) =
        (n - r) * baranyaiCloneCard n k r S.val := by
      have h1 : n - r = (n - r - 1) + 1 := by omega
      have h2 : k - S.val.card = (k - S.val.card - 1) + 1 := by omega
      have h := Nat.add_one_mul_choose_eq (n - r - 1) (k - S.val.card - 1)
      rw [← h1, ← h2] at h
      exact h.symm
    rw [habs]
    exact div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos hnr_pos hd_pos)))
  have hwt_nn : ∀ i y, 0 ≤ wt i y := fun i y => by
    dsimp only [wt]
    positivity
  have hwt_zero_of_notMem : ∀ i y, y ∉ Nbd i → wt i y = 0 := fun i y hnot => by
    have ha0 : af.a i y.fst.val = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩)
    simp [wt, ha0]
  have hcard_R : Fintype.card R = M := by
    have hL : ∑ i : Fin M, ∑ y : R, wt i y = (M : ℚ) := by
      simp_rw [hwt_row, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hR : ∑ y : R, ∑ i : Fin M, wt i y = (Fintype.card R : ℚ) := by
      simp_rw [hwt_col, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have heq : (M : ℚ) = (Fintype.card R : ℚ) := by
      rw [← hL, Finset.sum_comm, hR]
    exact (Nat.cast_injective heq).symm
  have hHall : ∀ X : Finset (Fin M), X.card ≤ (X.biUnion Nbd).card := by
    intro X
    have hQ : (X.card : ℚ) ≤ ((X.biUnion Nbd).card : ℚ) := by
      calc (X.card : ℚ)
          = ∑ i ∈ X, ∑ y : R, wt i y := by
              simp_rw [hwt_row, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = ∑ i ∈ X, ∑ y ∈ X.biUnion Nbd, wt i y := Finset.sum_congr rfl fun i hi => by
              symm
              refine Finset.sum_subset (Finset.subset_univ _) fun y _ hnot => ?_
              exact hwt_zero_of_notMem i y (fun h => hnot (Finset.mem_biUnion.mpr ⟨i, hi, h⟩))
        _ = ∑ y ∈ X.biUnion Nbd, ∑ i ∈ X, wt i y := Finset.sum_comm
        _ ≤ ∑ y ∈ X.biUnion Nbd, ∑ i : Fin M, wt i y := Finset.sum_le_sum fun y _ =>
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X) (fun i _ _ => hwt_nn i y)
        _ = ((X.biUnion Nbd).card : ℚ) := by
              simp_rw [hwt_col, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact Nat.cast_le.mp hQ
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' Nbd).mp hHall
  refine ⟨f, (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, by rw [Fintype.card_fin, hcard_R]⟩, fun i => (Finset.mem_filter.mp (hf_mem i)).right⟩

/-- Brouwer–Schrijver `ℚ`-fractional Hall step advancing `AlmostFactor n k m M r` to `r + 1`. -/
private lemma almostFactor_step (hkm : k * m = n) (hr : r < n) (af : AlmostFactor n k m M r) :
    Nonempty (AlmostFactor n k m M (r + 1)) := by
  -- Phase 1: Obtain the Hall bijection `f` and count its fibers over `Finset (Fin r)`.
  obtain ⟨f, hf_bij, hf_ge1⟩ := af.exists_hall_matching hkm hr
  have hf_inj : Function.Injective f := hf_bij.left
  have hfiber_f : ∀ S : Finset (Fin r),
      (univ.filter fun i : Fin M => (f i).fst.val = S).card =
        if S.card < k then baranyaiCloneCard n k r S else 0 := by
    intro S
    split_ifs with hSk
    · rw [← Finset.card_fin (baranyaiCloneCard n k r S)]
      refine Finset.card_bij (fun i hi =>
        cast (congrArg (fun T : BaranyaiSmall r k => Fin (baranyaiCloneCard n k r T.val))
          (show (f i).fst =
            ⟨S, hSk⟩ from Subtype.ext (Finset.mem_filter.mp hi).right)) (f i).snd) ?_ ?_ ?_
      · intro _ _
        exact Finset.mem_univ _
      · intro i₁ h1 i₂ h2 heq
        have hs1 : (f i₁).fst = ⟨S, hSk⟩ := Subtype.ext (Finset.mem_filter.mp h1).right
        have hs2 : (f i₂).fst = ⟨S, hSk⟩ := Subtype.ext (Finset.mem_filter.mp h2).right
        apply hf_inj
        refine Sigma.ext (hs1.trans hs2.symm) ?_
        have h1' : HEq (f i₁).snd
          (cast (congrArg (fun T : BaranyaiSmall r k => Fin (baranyaiCloneCard n k r T.val)) hs1)
            (f i₁).snd) :=
          (cast_heq _ _).symm
        have h2' : HEq (f i₂).snd
          (cast (congrArg (fun T : BaranyaiSmall r k => Fin (baranyaiCloneCard n k r T.val)) hs2)
            (f i₂).snd) :=
          (cast_heq _ _).symm
        exact h1'.trans (heq_of_eq heq |>.trans h2'.symm)
      · intro c _
        obtain ⟨i, hi⟩ := hf_bij.right ⟨⟨S, hSk⟩, c⟩
        have hfst : (f i).fst.val = S := congrArg (fun y : BaranyaiClone n k r => y.fst.val) hi
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfst⟩, ?_⟩
        apply eq_of_heq
        have h1' : HEq (cast
            (congrArg (fun T : BaranyaiSmall r k => Fin (baranyaiCloneCard n k r T.val))
              (show (f i).fst = ⟨S, hSk⟩ from Subtype.ext hfst)) (f i).snd) (f i).snd :=
          cast_heq _ _
        have h2' : HEq (f i).snd c := (Sigma.ext_iff.mp hi).right
        exact h1'.trans h2'
    · rw [Finset.card_eq_zero]
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro heq
      exact hSk (heq ▸ (f i).fst.property)
  -- Phase 2: Define the stage-`(r + 1)` multiplicity table `a'` and verify all four invariants.
  let proj (T : Finset (Fin (r + 1))) : Finset (Fin r) := restrictCastSucc T
  let a' (i : Fin M) (T : Finset (Fin (r + 1))) : ℕ :=
    if Fin.last r ∈ T then (if (f i).fst.val = proj T then 1 else 0)
    else af.a i (proj T) - (if (f i).fst.val = proj T then 1 else 0)
  let eSet := finsetSuccEquiv r
  have hcard_T : ∀ T : Finset (Fin (r + 1)),
      T.card = (proj T).card + if Fin.last r ∈ T then 1 else 0 := fun T => by
    by_cases h : Fin.last r ∈ T
    · have heq := congrArg Finset.card (insert_last_map_preimage_of_mem h)
      have hnot : Fin.last r ∉ (proj T).map (Fin.castSuccEmb (n := r)) := by
        simp [Fin.castSucc_ne_last]
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map] at heq
      rw [ite_eq_left h, ← heq]
    · have heq := congrArg Finset.card (map_castSucc_preimage_of_notMem h)
      rw [Finset.card_map] at heq
      rw [ite_eq_right h, add_zero, ← heq]
  have hlast_true : ∀ S : Finset (Fin r), Fin.last r ∈ eSet.symm (true, S) := fun S => by
    simp [eSet, finsetSuccEquiv]
  have hlast_false : ∀ S : Finset (Fin r), Fin.last r ∉ eSet.symm (false, S) := fun S => by
    simp [eSet, finsetSuccEquiv, Fin.castSucc_ne_last]
  have hproj_true : ∀ S : Finset (Fin r), proj (eSet.symm (true, S)) = S := fun S => by
    ext x
    simp [eSet, finsetSuccEquiv, proj, restrictCastSucc, Fin.castSucc_ne_last]
  have hproj_false : ∀ S : Finset (Fin r), proj (eSet.symm (false, S)) = S := fun S => by
    ext x
    simp [eSet, finsetSuccEquiv, proj, restrictCastSucc]
  -- Phase 3: Verify the four `AlmostFactor` invariants for `a'`.
  refine ⟨⟨a', ?_, ?_, ?_, ?_⟩⟩
  · -- (1) Support sets have size `≤ k`.
    intro i T hpos
    have hT := hcard_T T
    dsimp only [a'] at hpos
    split_ifs at hpos with hlast hfeq hfeq
    · have hSk : (proj T).card < k := hfeq ▸ (f i).fst.property
      rw [hT, ite_eq_left hlast]
      omega
    · omega
    · have hS : (proj T).card ≤ k := af.hcard_le i (proj T) (by omega)
      rw [hT, ite_eq_right hlast, add_zero]
      exact hS
    · have hS : (proj T).card ≤ k := af.hcard_le i (proj T) (by omega)
      rw [hT, ite_eq_right hlast, add_zero]
      exact hS
  · -- (2) Row sums equal `m`.
    intro i
    rw [← Equiv.sum_comp eSet.symm, Fintype.sum_prod_type, Fintype.sum_bool]
    have hterm_true : ∀ S : Finset (Fin r),
        a' i (eSet.symm (true, S)) = if (f i).fst.val = S then 1 else 0 := fun S => by
      simp [a', hlast_true, hproj_true]
    have hterm_false : ∀ S : Finset (Fin r),
        a' i (eSet.symm (false, S)) = af.a i S - (if (f i).fst.val = S then 1 else 0) := fun S => by
      simp [a', hlast_false, hproj_false]
    simp_rw [hterm_true, hterm_false]
    rw [← Finset.sum_add_distrib]
    calc ∑ S : Finset (Fin r),
            ((if (f i).fst.val = S then 1 else 0) +
              (af.a i S - if (f i).fst.val = S then 1 else 0))
        = ∑ S : Finset (Fin r), af.a i S := Finset.sum_congr rfl fun S _ => by
            split_ifs with heq
            · have hge := hf_ge1 i
              rw [heq] at hge
              omega
            · omega
      _ = m := af.hrow_sum i
  · -- (3) Every vertex `x : Fin (r + 1)` has degree `1` in row `i`.
    intro i x
    rw [Finset.sum_filter, ← Equiv.sum_comp eSet.symm, Fintype.sum_prod_type, Fintype.sum_bool]
    refine Fin.lastCases ?_ (fun y => ?_) x
    · -- New vertex `Fin.last r`: appears only in the `true` half, summing to `1`.
      have hT : ∀ S : Finset (Fin r),
          (if Fin.last r ∈ eSet.symm (true, S) then a' i (eSet.symm (true, S)) else 0) =
            if (f i).fst.val = S then 1 else 0 := fun S => by
        simp [a', hlast_true, hproj_true]
      have hF : ∀ S : Finset (Fin r),
          (if Fin.last r ∈ eSet.symm (false, S) then a' i (eSet.symm (false, S)) else 0) = 0 :=
        fun S => by simp [hlast_false]
      simp only [hT, hF, Finset.sum_const_zero, add_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
    · -- Old vertex `y.castSucc`: the `true` and `false` halves recombine to `af.a i S`.
      have hT : ∀ S : Finset (Fin r),
          (if y.castSucc ∈ eSet.symm (true, S) then a' i (eSet.symm (true, S)) else 0) =
            if y ∈ S then (if (f i).fst.val = S then 1 else 0) else 0 := fun S => by
        have h3 : y.castSucc ∈ eSet.symm (true, S) ↔ y ∈ S := by
          simp [eSet, finsetSuccEquiv, Fin.castSucc_ne_last]
        simp [a', hlast_true, hproj_true, h3]
      have hF : ∀ S : Finset (Fin r),
          (if y.castSucc ∈ eSet.symm (false, S) then a' i (eSet.symm (false, S)) else 0) =
            if y ∈ S then af.a i S - (if (f i).fst.val = S then 1 else 0) else 0 := fun S => by
        have h3 : y.castSucc ∈ eSet.symm (false, S) ↔ y ∈ S := by simp [eSet, finsetSuccEquiv]
        simp [a', hlast_false, hproj_false, h3]
      simp_rw [hT, hF]
      rw [← Finset.sum_add_distrib]
      have hcomb : ∀ S : Finset (Fin r),
          (if y ∈ S then (if (f i).fst.val = S then 1 else 0) else 0) +
          (if y ∈ S then af.a i S - (if (f i).fst.val = S then 1 else 0) else 0) =
            if y ∈ S then af.a i S else 0 := fun S => by
        by_cases hy : y ∈ S
        · simp only [hy, ↓reduceIte]
          split_ifs with heq
          · have hge := hf_ge1 i
            rw [heq] at hge
            omega
          · omega
        · simp [hy]
      simp_rw [hcomb, ← Finset.sum_filter]
      exact af.hvert_deg i y
  · -- (4) Column sums equal `(n - (r + 1)).choose (k - T.card)`.
    intro T hTk
    set S := proj T
    have hT := hcard_T T
    by_cases hlast : Fin.last r ∈ T
    · have hT' : T.card = S.card + 1 := by
        rw [ite_eq_left hlast] at hT
        exact hT
      have hSk : S.card < k := by omega
      have hterm : ∀ i : Fin M, a' i T = if (f i).fst.val = S then 1 else 0 := fun i => by
        simp [a', hlast, S]
      simp_rw [hterm, ← Finset.card_filter]
      rw [hfiber_f S, ite_eq_left hSk]
      dsimp only [baranyaiCloneCard]
      have hnr : n - (r + 1) = n - r - 1 := by omega
      have hkt : k - T.card = k - S.card - 1 := by omega
      rw [hnr, hkt]
    · have hTcard : T.card = S.card := by
        rw [ite_eq_right hlast, add_zero] at hT
        exact hT
      have hSk_le : S.card ≤ k := by omega
      have hterm : ∀ i : Fin M, a' i T = af.a i S - (if (f i).fst.val = S then 1 else 0) :=
        fun i => by simp [a', hlast, S]
      simp_rw [hterm]
      have hadd : (∑ i : Fin M, (af.a i S - if (f i).fst.val = S then 1 else 0)) +
          (∑ i : Fin M, if (f i).fst.val = S then 1 else 0) = ∑ i : Fin M, af.a i S := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with heq
        · have hge := hf_ge1 i
          rw [heq] at hge
          omega
        · omega
      rw [← Finset.card_filter, hfiber_f S, af.hcol_sum S hSk_le] at hadd
      rw [hTcard]
      by_cases hSk : S.card < k
      · rw [ite_eq_left hSk] at hadd
        have hP : (n - r).choose (k - S.card) =
            (n - (r + 1)).choose (k - S.card - 1) + (n - (r + 1)).choose (k - S.card) := by
          simpa only [show n - r - 1 = n - (r + 1) by omega] using
            choose_pascal_pred (a := n - r) (b := k - S.card) (by omega) (by omega)
        have hnr : n - r - 1 = n - (r + 1) := by omega
        have hd_eq : baranyaiCloneCard n k r S = (n - (r + 1)).choose (k - S.card - 1) := by
          dsimp only [baranyaiCloneCard]
          rw [hnr]
        omega
      · have hSeq : S.card = k := by omega
        rw [ite_eq_right hSk, add_zero] at hadd
        rw [hSeq, Nat.sub_self, Nat.choose_zero_right] at hadd ⊢
        exact hadd

end AlmostFactorStep

end BaranyaiHelpers

/-- **Baranyai's (1975) Complete Uniform Hypergraph `1`-Factorization Theorem (`0 Real`):**
whenever `1 ≤ k`, `k ≤ n`, and `k ∣ n`, the complete `k`-uniform hypergraph `univ.powersetCard k`
on `Fin n` decomposes into `(n - 1).choose (k - 1)` pairwise-disjoint perfect `1`-factors, each
of size `n / k`. -/
theorem baranyai_complete_hypergraph_factorization {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hdvd : k ∣ n) :
    ∃ F : Fin ((n - 1).choose (k - 1)) → Finset (Finset (Fin n)),
      (∀ i, IsHypergraphOneFactor n k (F i) ∧ (F i).card = n / k) ∧
      Pairwise (fun i j => Disjoint (F i) (F j)) ∧
      univ.biUnion F = univ.powersetCard k := by
  set m : ℕ := n / k
  set M : ℕ := (n - 1).choose (k - 1)
  have hkm : k * m = n := Nat.mul_div_cancel' hdvd
  have hMm : M * m = n.choose k := by
    have habs : k * n.choose k = n * M := by
      have h1 : n = (n - 1) + 1 := by omega
      have h2 : k = (k - 1) + 1 := by omega
      have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
      rw [← h1, ← h2] at h
      rw [mul_comm]
      exact h.symm
    have hmul : k * (M * m) = k * n.choose k := by
      rw [habs]
      calc k * (M * m) = (k * m) * M := by ring
        _ = n * M := by rw [hkm]
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) hmul
  -- Phase 1: Induct `r = 0, …, n` to obtain a final stage `AlmostFactor n k m M n`.
  have hbuild : ∀ r : ℕ, r ≤ n → Nonempty (AlmostFactor n k m M r) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨⟨fun _ _ => m, fun _ S _ => ?_, fun _ => ?_, fun _ x => x.elim0, fun S hSk => ?_⟩⟩
      · have hS0 : S = ∅ := Finset.eq_empty_of_isEmpty S
        rw [hS0, Finset.card_empty]
        exact Nat.zero_le k
      · have huniv : (univ : Finset (Finset (Fin 0))) = {∅} := by
          ext S
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Finset.eq_empty_of_isEmpty S
        rw [huniv, Finset.sum_singleton]
      · have hS0 : S = ∅ := Finset.eq_empty_of_isEmpty S
        rw [hS0, Finset.card_empty, Nat.sub_zero, Nat.sub_zero, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, hMm]
    | succ r ih =>
      intro hr
      obtain ⟨af⟩ := ih (by omega)
      exact almostFactor_step hkm (by omega) af
  obtain ⟨af⟩ := hbuild n le_rfl
  -- Phase 2: Read off the `0`-`1` indicator table on `k`-subsets at `r = n`.
  have ha_zero_lt : ∀ (S : Finset (Fin n)), S.card < k → ∀ i : Fin M, af.a i S = 0 := by
    intro S hSk i
    have hsum := af.hcol_sum S hSk.le
    rw [Nat.sub_self, Nat.choose_eq_zero_of_lt (by omega)] at hsum
    exact Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i)
  have ha_zero_gt : ∀ (S : Finset (Fin n)), k < S.card → ∀ i : Fin M, af.a i S = 0 := by
    intro S hSk i
    by_contra hne
    have hle := af.hcard_le i S (Nat.pos_of_ne_zero hne)
    omega
  have ha_uniq : ∀ S : Finset (Fin n), S.card = k →
      ∃! i : Fin M, af.a i S = 1 ∧ ∀ j : Fin M, j ≠ i → af.a j S = 0 := by
    intro S hSk
    have hsum := af.hcol_sum S hSk.le
    rw [Nat.sub_self, hSk, Nat.sub_self, Nat.choose_zero_right] at hsum
    obtain ⟨i, _, hi_ne⟩ :=
      Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ j : Fin M, af.a j S ≠ 0)
    have hi_le : af.a i S ≤ 1 := hsum ▸
      Finset.single_le_sum (fun j _ => Nat.zero_le (af.a j S)) (Finset.mem_univ i)
    have hi1 : af.a i S = 1 := by omega
    have hrest0 : ∀ j : Fin M, j ≠ i → af.a j S = 0 := by
      intro j hji
      have h0 : ∑ u ∈ univ.erase i, af.a u S = 0 := by
        have hadd := Finset.add_sum_erase univ (fun u : Fin M => af.a u S) (Finset.mem_univ i)
        omega
      exact Finset.sum_eq_zero_iff.mp h0 j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    refine ⟨i, ⟨hi1, hrest0⟩, fun j ⟨hj1, _⟩ => ?_⟩
    by_contra hji
    have hj0 := hrest0 j hji
    omega
  have ha_zero_or_one : ∀ (i : Fin M) (S : Finset (Fin n)), af.a i S = 0 ∨ af.a i S = 1 := by
    intro i S
    rcases lt_trichotomy S.card k with hlt | heq | hgt
    · exact Or.inl (ha_zero_lt S hlt i)
    · obtain ⟨i₀, ⟨hi0, hrest⟩, _⟩ := ha_uniq S heq
      by_cases hi : i = i₀
      · exact Or.inr (hi ▸ hi0)
      · exact Or.inl (hrest i hi)
    · exact Or.inl (ha_zero_gt S hgt i)
  -- Phase 3: Assemble the `M` pairwise-disjoint perfect `1`-factors covering `univ.powersetCard k`.
  let F : Fin M → Finset (Finset (Fin n)) := fun i =>
    (univ.powersetCard k).filter fun S => af.a i S = 1
  have hmem_F : ∀ (i : Fin M) (S : Finset (Fin n)), S ∈ F i ↔ af.a i S = 1 := fun i S => by
    simp only [F, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      and_iff_right_iff_imp]
    intro h1
    rcases lt_trichotomy S.card k with hlt | heq | hgt
    · rw [ha_zero_lt S hlt i] at h1
      omega
    · exact heq
    · rw [ha_zero_gt S hgt i] at h1
      omega
  refine ⟨F, fun i => ⟨⟨Finset.filter_subset _ _, fun x => ?_⟩, ?_⟩, ?_, ?_⟩
  · -- Unique edge of `F i` containing `x`.
    have hdeg := af.hvert_deg i x
    obtain ⟨e, he_mem, he_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by omega : ∑ S ∈ univ.filter (fun S : Finset (Fin n) => x ∈ S), af.a i S ≠ 0)
    have hx_in : x ∈ e := (Finset.mem_filter.mp he_mem).right
    have he1 : af.a i e = 1 := (ha_zero_or_one i e).resolve_left he_ne
    refine ⟨e, ⟨(hmem_F i e).mpr he1, hx_in⟩, fun e' ⟨he'F, hxe'⟩ => ?_⟩
    by_contra hne
    have he'1 : af.a i e' = 1 := (hmem_F i e').mp he'F
    have hsub : ({e, e'} : Finset (Finset (Fin n))) ⊆ univ.filter fun S => x ∈ S := by
      intro S hS
      rcases Finset.mem_insert.mp hS with rfl | hS'
      · exact he_mem
      · rw [Finset.mem_singleton.mp hS']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxe'⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun S => af.a i S) hsub
      (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair (Ne.symm hne), he1, he'1] at hle
    omega
  · -- `(F i).card = m = n / k`.
    have hsum := af.hrow_sum i
    have hterm : ∀ S : Finset (Fin n), af.a i S = if S ∈ F i then 1 else 0 := fun S => by
      rcases ha_zero_or_one i S with h0 | h1
      · have hnot : S ∉ F i := fun h => by
          have hmem := (hmem_F i S).mp h
          omega
        simp [h0, hnot]
      · simp [h1, (hmem_F i S).mpr h1]
    simp_rw [hterm, ← Finset.card_filter] at hsum
    have heq : univ.filter (fun S => S ∈ F i) = F i := by
      ext S
      simp
    rwa [heq] at hsum
  · -- Pairwise disjoint `F i`.
    intro i j hij
    refine Finset.disjoint_left.mpr fun S hiS hjS => ?_
    have hSk : S.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hiS).left).right
    obtain ⟨i₀, ⟨_, hrest⟩, _⟩ := ha_uniq S hSk
    have hi1 : af.a i S = 1 := (hmem_F i S).mp hiS
    have hj1 : af.a j S = 1 := (hmem_F j S).mp hjS
    have h1 : i = i₀ := by
      by_contra h
      have h0 := hrest i h
      omega
    have h2 : j = i₀ := by
      by_contra h
      have h0 := hrest j h
      omega
    exact hij (h1.trans h2.symm)
  · -- `univ.biUnion F = univ.powersetCard k`.
    ext S
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    constructor
    · rintro ⟨i, hiS⟩
      exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hiS).left).right
    · intro hSk
      obtain ⟨i, ⟨hi1, _⟩, _⟩ := ha_uniq S hSk
      exact ⟨i, (hmem_F i S).mpr hi1⟩

end Cslib.Combinatorics.ExtremalSetFamily
