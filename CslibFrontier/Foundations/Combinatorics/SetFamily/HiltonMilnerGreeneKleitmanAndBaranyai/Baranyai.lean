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

private lemma choose_mul_eq_mul_choose_pred {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a.choose b * b = a * (a - 1).choose (b - 1) := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  exact (Nat.add_one_mul_choose_eq a' b').symm

private lemma existsUnique_eq_one_of_sum_eq_one {α : Type*}
    {s : Finset α} {g : α → ℕ} (hsum : ∑ x ∈ s, g x = 1) :
    ∃ x ∈ s, g x = 1 ∧ ∀ y ∈ s, y ≠ x → g y = 0 := by
  classical
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ x ∈ s, g x ≠ 0)
  have hle : g x ≤ 1 := hsum ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx
  have h0 : ∑ y ∈ s.erase x, g y = 0 := by
    have hadd := Finset.add_sum_erase s g hx
    omega
  exact ⟨x, hx, by omega, fun y hy hne' =>
    Finset.sum_eq_zero_iff.mp h0 y (Finset.mem_erase.mpr ⟨hne', hy⟩)⟩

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
  have ha_zero_of_d_zero (S : Finset (Fin r)) (hSk : S.card < k)
      (hd0 : baranyaiCloneCard n k r S = 0) (i : Fin M) : af.a i S = 0 := by
    have hlt : n - r - 1 < k - S.card - 1 := by_contra fun hge => by
      have : 0 < baranyaiCloneCard n k r S := Nat.choose_pos (by omega)
      omega
    have hsum0 := af.hcol_sum S hSk.le
    rw [Nat.choose_eq_zero_of_lt (by omega)] at hsum0
    exact Finset.sum_eq_zero_iff.mp hsum0 i (Finset.mem_univ i)
  -- Phase 1: Every row sum of `wt` equals `1`.
  have hwt_row (i : Fin M) : ∑ y : R, wt i y = 1 := by
    rw [Fintype.sum_sigma]
    have hfiber (S : Small) :
        ∑ _c : Fin (baranyaiCloneCard n k r S.val), wt i ⟨S, _c⟩ =
          ((af.a i S.val * (k - S.val.card) : ℕ) : ℚ) / ((n - r : ℕ) : ℚ) := by
      by_cases hd0 : baranyaiCloneCard n k r S.val = 0
      · have hemp : IsEmpty (Fin (baranyaiCloneCard n k r S.val)) := hd0 ▸ Fin.isEmpty
        simp [ha_zero_of_d_zero S.val S.property hd0 i]
      · simp only [wt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hd_ne : (baranyaiCloneCard n k r S.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
        have hnr_ne : ((n - r : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        field_simp [hd_ne, hnr_ne]
    simp_rw [hfiber, ← Finset.sum_div]
    have hsum_small : ∑ S : Small, ((af.a i S.val * (k - S.val.card) : ℕ) : ℚ) =
        ((n - r : ℕ) : ℚ) := by
      rw [← Nat.cast_sum]
      congr 1
      let filt := univ.filter fun S : Finset (Fin r) => S.card < k
      rw [Fintype.sum_equiv (Equiv.subtypeEquivRight fun S => by simp [filt])
          (fun S : Small => af.a i S.val * (k - S.val.card))
          (fun S : {S // S ∈ filt} => af.a i S.val * (k - S.val.card)) (fun _ => rfl),
        Finset.sum_coe_sort filt (fun S => af.a i S * (k - S.card)),
        Finset.sum_subset (Finset.filter_subset _ _) fun S _ hnot => by
          have hge : k ≤ S.card := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
            exact hnot
          simp [Nat.sub_eq_zero_of_le hge],
        af.row_deficit hkm i]
    rw [hsum_small, div_self (Nat.cast_ne_zero.mpr (by omega))]
  -- Phase 2: Every column sum of `wt` equals `1`, giving `|R| = M` and Hall's condition.
  have hwt_col (y : R) : ∑ i : Fin M, wt i y = 1 := by
    rcases y with ⟨S, c⟩
    have hd_pos : 0 < baranyaiCloneCard n k r S.val := Nat.pos_of_ne_zero fun h0 => by
      have := c.isLt
      omega
    have hnr_pos : 0 < n - r := by omega
    have hks_pos : 0 < k - S.val.card := Nat.sub_pos_of_lt S.property
    dsimp only [wt]
    rw [← Finset.sum_div, ← Nat.cast_sum, ← Finset.sum_mul, af.hcol_sum S.val S.property.le,
      choose_mul_eq_mul_choose_pred hnr_pos hks_pos]
    exact div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos hnr_pos hd_pos)))
  have hcard_R : Fintype.card R = M := by
    have heq : (M : ℚ) = (Fintype.card R : ℚ) := by
      calc (M : ℚ) = ∑ i : Fin M, ∑ y : R, wt i y := by simp [hwt_row]
        _ = ∑ y : R, ∑ i : Fin M, wt i y := Finset.sum_comm
        _ = (Fintype.card R : ℚ) := by simp [hwt_col]
    exact (Nat.cast_injective heq).symm
  have hHall (X : Finset (Fin M)) : X.card ≤ (X.biUnion Nbd).card := Nat.cast_le.mp <| by
    calc (X.card : ℚ) = ∑ i ∈ X, ∑ y : R, wt i y := by simp [hwt_row]
      _ = ∑ i ∈ X, ∑ y ∈ X.biUnion Nbd, wt i y := Finset.sum_congr rfl fun i hi =>
          (Finset.sum_subset (Finset.subset_univ _) fun y _ hnot => by
            have ha0 : af.a i y.fst.val = 0 := by_contra fun hne => hnot <|
              Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩⟩
            simp [wt, ha0]).symm
      _ = ∑ y ∈ X.biUnion Nbd, ∑ i ∈ X, wt i y := Finset.sum_comm
      _ ≤ ∑ y ∈ X.biUnion Nbd, ∑ i : Fin M, wt i y := Finset.sum_le_sum fun y _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X) fun i _ _ => by
            dsimp only [wt]
            positivity
      _ = ((X.biUnion Nbd).card : ℚ) := by simp [hwt_col]
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' Nbd).mp hHall
  exact ⟨f, (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, by rw [Fintype.card_fin, hcard_R]⟩, fun i => (Finset.mem_filter.mp (hf_mem i)).right⟩

/-- Brouwer–Schrijver `ℚ`-fractional Hall step advancing `AlmostFactor n k m M r` to `r + 1`. -/
private lemma almostFactor_step (hkm : k * m = n) (hr : r < n) (af : AlmostFactor n k m M r) :
    Nonempty (AlmostFactor n k m M (r + 1)) := by
  -- Phase 1: Obtain the Hall bijection `f` and count its fibers over `Finset (Fin r)`.
  obtain ⟨f, hf_bij, hf_ge1⟩ := af.exists_hall_matching hkm hr
  have hfiber_f (S : Finset (Fin r)) :
      (univ.filter fun i : Fin M => (f i).fst.val = S).card =
        if S.card < k then baranyaiCloneCard n k r S else 0 := by
    rw [Finset.card_filter,
      Fintype.sum_equiv (Equiv.ofBijective f hf_bij)
        (fun i => if (f i).fst.val = S then 1 else 0)
        (fun y => if y.fst.val = S then 1 else 0) (fun _ => rfl),
      Fintype.sum_sigma]
    have hinner (T : BaranyaiSmall r k) :
        (∑ _c : Fin (baranyaiCloneCard n k r T.val), if T.val = S then 1 else 0) =
          if T.val = S then baranyaiCloneCard n k r T.val else 0 := by
      split_ifs <;> simp
    simp_rw [hinner]
    split_ifs with hSk
    · rw [Finset.sum_eq_single (⟨S, hSk⟩ : BaranyaiSmall r k)
        (fun T _ hT => ite_eq_right fun h => hT (Subtype.ext h))
        (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
    · exact Finset.sum_eq_zero fun T _ =>
        ite_eq_right fun (h : T.val = S) => hSk (h ▸ T.property)
  -- Phase 2: Define the stage-`(r + 1)` multiplicity table `a'` and its `finsetSuccEquiv` values.
  have hrecomb (i : Fin M) (S : Finset (Fin r)) :
      (if (f i).fst.val = S then 1 else 0) +
        (af.a i S - if (f i).fst.val = S then 1 else 0) = af.a i S := by
    split_ifs with heq
    · have := hf_ge1 i
      rw [heq] at this
      omega
    · omega
  let proj (T : Finset (Fin (r + 1))) : Finset (Fin r) := restrictCastSucc T
  let a' (i : Fin M) (T : Finset (Fin (r + 1))) : ℕ :=
    if Fin.last r ∈ T then (if (f i).fst.val = proj T then 1 else 0)
    else af.a i (proj T) - (if (f i).fst.val = proj T then 1 else 0)
  let eSet := finsetSuccEquiv r
  have hcard_T (T : Finset (Fin (r + 1))) :
      T.card = (proj T).card + if Fin.last r ∈ T then 1 else 0 := by
    by_cases h : Fin.last r ∈ T
    · have heq := congrArg Finset.card (insert_last_map_preimage_of_mem h)
      have hnot : Fin.last r ∉ (proj T).map (Fin.castSuccEmb (n := r)) := by
        simp [Fin.castSucc_ne_last]
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map] at heq
      rw [ite_eq_left h, ← heq]
    · have heq := congrArg Finset.card (map_castSucc_preimage_of_notMem h)
      rw [Finset.card_map] at heq
      rw [ite_eq_right h, add_zero, ← heq]
  have hlast_true (S : Finset (Fin r)) : Fin.last r ∈ eSet.symm (true, S) := by
    simp [eSet, finsetSuccEquiv]
  have hlast_false (S : Finset (Fin r)) : Fin.last r ∉ eSet.symm (false, S) := by
    simp [eSet, finsetSuccEquiv, Fin.castSucc_ne_last]
  have hproj_eq (b : Bool) (S : Finset (Fin r)) : proj (eSet.symm (b, S)) = S := by
    ext x
    cases b <;> simp [eSet, finsetSuccEquiv, proj, restrictCastSucc, Fin.castSucc_ne_last]
  have ha'_true (i : Fin M) (S : Finset (Fin r)) :
      a' i (eSet.symm (true, S)) = if (f i).fst.val = S then 1 else 0 := by
    simp [a', hlast_true, hproj_eq]
  have ha'_false (i : Fin M) (S : Finset (Fin r)) :
      a' i (eSet.symm (false, S)) = af.a i S - (if (f i).fst.val = S then 1 else 0) := by
    simp [a', hlast_false, hproj_eq]
  -- Phase 3: Verify the four `AlmostFactor` invariants for `a'`.
  refine ⟨⟨a', ?_, ?_, ?_, ?_⟩⟩
  · -- (1) Support sets have size `≤ k`.
    intro i T hpos
    have hT := hcard_T T
    dsimp only [a'] at hpos
    split_ifs at hpos with hlast hfeq hfeq
    · have := hfeq ▸ (f i).fst.property
      rw [hT, ite_eq_left hlast]
      omega
    · omega
    · have := af.hcard_le i (proj T) (by omega)
      rw [hT, ite_eq_right hlast, add_zero]
      exact this
    · have := af.hcard_le i (proj T) (by omega)
      rw [hT, ite_eq_right hlast, add_zero]
      exact this
  · -- (2) Row sums equal `m`.
    intro i
    rw [← Equiv.sum_comp eSet.symm, Fintype.sum_prod_type, Fintype.sum_bool]
    simp_rw [ha'_true, ha'_false, ← Finset.sum_add_distrib, hrecomb]
    exact af.hrow_sum i
  · -- (3) Every vertex `x : Fin (r + 1)` has degree `1` in row `i`.
    intro i x
    rw [Finset.sum_filter, ← Equiv.sum_comp eSet.symm, Fintype.sum_prod_type, Fintype.sum_bool]
    refine Fin.lastCases ?_ (fun y => ?_) x
    · simp [hlast_true, hlast_false, ha'_true]
    · have hmem_y (b : Bool) (S : Finset (Fin r)) : y.castSucc ∈ eSet.symm (b, S) ↔ y ∈ S := by
        cases b <;> simp [eSet, finsetSuccEquiv, Fin.castSucc_ne_last]
      simp_rw [hmem_y, ha'_true, ha'_false, ← Finset.sum_add_distrib]
      have hcomb (S : Finset (Fin r)) :
          (if y ∈ S then (if (f i).fst.val = S then 1 else 0) else 0) +
          (if y ∈ S then af.a i S - (if (f i).fst.val = S then 1 else 0) else 0) =
            if y ∈ S then af.a i S else 0 := by
        by_cases hy : y ∈ S
        · simp only [hy, ↓reduceIte]
          exact hrecomb i S
        · simp [hy]
      simp_rw [hcomb, ← Finset.sum_filter]
      exact af.hvert_deg i y
  · -- (4) Column sums equal `(n - (r + 1)).choose (k - T.card)`.
    intro T hTk
    set S := proj T
    have hT : T.card = S.card + if Fin.last r ∈ T then 1 else 0 := hcard_T T
    by_cases hlast : Fin.last r ∈ T
    · rw [ite_eq_left hlast] at hT
      have hSk : S.card < k := by omega
      simp_rw [show ∀ i : Fin M, a' i T = if (f i).fst.val = S then 1 else 0 from
        fun i => by simp [a', hlast, S], ← Finset.card_filter, hfiber_f S, ite_eq_left hSk]
      simp only [baranyaiCloneCard, show n - (r + 1) = n - r - 1 by omega,
        show k - T.card = k - S.card - 1 by omega]
    · rw [ite_eq_right hlast, add_zero] at hT
      simp_rw [show ∀ i : Fin M, a' i T = af.a i S - (if (f i).fst.val = S then 1 else 0) from
        fun i => by simp [a', hlast, S]]
      have hadd : (∑ i : Fin M, (af.a i S - if (f i).fst.val = S then 1 else 0)) +
          (∑ i : Fin M, if (f i).fst.val = S then 1 else 0) = ∑ i : Fin M, af.a i S := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => (add_comm _ _).trans (hrecomb i S)
      rw [← Finset.card_filter, hfiber_f S, af.hcol_sum S (by omega)] at hadd
      rw [hT]
      by_cases hSk : S.card < k
      · rw [ite_eq_left hSk] at hadd
        have hP : (n - r).choose (k - S.card) =
            baranyaiCloneCard n k r S + (n - (r + 1)).choose (k - S.card) := by
          rw [baranyaiCloneCard, Nat.sub_sub]
          conv_lhs =>
            rw [show n - r = (n - (r + 1)) + 1 by omega,
              show k - S.card = (k - S.card - 1) + 1 by omega]
          rw [Nat.choose_succ_succ, Nat.succ_eq_add_one,
            ← show k - S.card = (k - S.card - 1) + 1 by omega]
        omega
      · have hSeq : S.card = k := by omega
        rw [ite_eq_right hSk, add_zero, hSeq, Nat.sub_self, Nat.choose_zero_right] at hadd
        simpa [hSeq] using hadd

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
  have hMm : M * m = n.choose k := Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) <| by
    have habs : n.choose k * k = n * M := choose_mul_eq_mul_choose_pred (by omega) hk
    calc k * (M * m) = (k * m) * M := by ring
      _ = n * M := by rw [hkm]
      _ = n.choose k * k := habs.symm
      _ = k * n.choose k := by ring
  -- Phase 1: Induct `r = 0, …, n` to obtain a final stage `AlmostFactor n k m M n`.
  have hbuild : ∀ r : ℕ, r ≤ n → Nonempty (AlmostFactor n k m M r) := fun r => by
    induction r with
    | zero =>
      intro _
      refine ⟨⟨fun _ _ => m, fun _ S _ => ?_, fun _ => ?_, fun _ x => x.elim0, fun S _ => ?_⟩⟩
      · rw [Finset.eq_empty_of_isEmpty S, Finset.card_empty]
        exact Nat.zero_le k
      · have huniv : (univ : Finset (Finset (Fin 0))) = {∅} := by
          ext S
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Finset.eq_empty_of_isEmpty S
        rw [huniv, Finset.sum_singleton]
      · rw [Finset.eq_empty_of_isEmpty S, Finset.card_empty, Nat.sub_zero, Nat.sub_zero,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, hMm]
    | succ r ih =>
      intro hr
      obtain ⟨af⟩ := ih (by omega)
      exact almostFactor_step hkm (by omega) af
  obtain ⟨af⟩ := hbuild n le_rfl
  -- Phase 2: Read off the `0`-`1` indicator table on `k`-subsets at `r = n`.
  have ha_zero_ne (S : Finset (Fin n)) (hSk : S.card ≠ k) (i : Fin M) : af.a i S = 0 := by
    rcases lt_or_gt_of_ne hSk with hlt | hgt
    · have hsum := af.hcol_sum S hlt.le
      rw [Nat.sub_self, Nat.choose_eq_zero_of_lt (by omega)] at hsum
      exact Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i)
    · exact by_contra fun hne => absurd (af.hcard_le i S (Nat.pos_of_ne_zero hne)) (by omega)
  have ha_uniq (S : Finset (Fin n)) (hSk : S.card = k) :
      ∃ i : Fin M, af.a i S = 1 ∧ ∀ j : Fin M, j ≠ i → af.a j S = 0 := by
    obtain ⟨i, _, hi1, hrest⟩ :=
      existsUnique_eq_one_of_sum_eq_one (by simpa [hSk] using af.hcol_sum S hSk.le)
    exact ⟨i, hi1, fun j hji => hrest j (Finset.mem_univ j) hji⟩
  -- Phase 3: Assemble the `M` pairwise-disjoint perfect `1`-factors covering `univ.powersetCard k`.
  let F : Fin M → Finset (Finset (Fin n)) := fun i =>
    (univ.powersetCard k).filter fun S => af.a i S = 1
  have hmem_F (i : Fin M) (S : Finset (Fin n)) : S ∈ F i ↔ af.a i S = 1 := by
    simp only [F, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      and_iff_right_iff_imp]
    intro h1
    by_contra hne
    rw [ha_zero_ne S hne i] at h1
    cases h1
  refine ⟨F, fun i => ⟨⟨Finset.filter_subset _ _, fun x => ?_⟩, ?_⟩, ?_, ?_⟩
  · obtain ⟨e, he_mem, he1, hrest⟩ := existsUnique_eq_one_of_sum_eq_one (af.hvert_deg i x)
    refine ⟨e, ⟨(hmem_F i e).mpr he1, (Finset.mem_filter.mp he_mem).right⟩,
      fun e' ⟨he'F, hxe'⟩ => by_contra fun hne => ?_⟩
    have h0 := hrest e' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxe'⟩) hne
    have h1 := (hmem_F i e').mp he'F
    omega
  · have hsum := af.hrow_sum i
    have hterm (S : Finset (Fin n)) : af.a i S = if S ∈ F i then 1 else 0 := by
      by_cases hSk : S.card = k
      · obtain ⟨i₀, hi0, hrest⟩ := ha_uniq S hSk
        by_cases hi : i = i₀
        · subst hi
          simp [hi0, (hmem_F i S).mpr hi0]
        · simp [hrest i hi, hmem_F]
      · simp [ha_zero_ne S hSk i, hmem_F]
    simp_rw [hterm, ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] at hsum
    exact hsum
  · intro i j hij
    refine Finset.disjoint_left.mpr fun S hiS hjS => ?_
    obtain ⟨i₀, _, hrest⟩ :=
      ha_uniq S (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hiS).left).right
    have hi1 := (hmem_F i S).mp hiS
    have hj1 := (hmem_F j S).mp hjS
    have h1 : i = i₀ := by_contra fun h => by
      have := hrest i h
      omega
    have h2 : j = i₀ := by_contra fun h => by
      have := hrest j h
      omega
    exact hij (h1.trans h2.symm)
  · ext S
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    refine ⟨fun ⟨_, hiS⟩ => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hiS).left).right,
      fun hSk => ?_⟩
    obtain ⟨i, hi1, _⟩ := ha_uniq S hSk
    exact ⟨i, (hmem_F i S).mpr hi1⟩

end Cslib.Combinatorics.ExtremalSetFamily
