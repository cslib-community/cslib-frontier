/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.GameTheory.FairDivision.Indivisible.LeximinAndCommonOrderEFX
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Sort

/-!
# Regression tests for `Leximin++`, `2`-agent cut-and-choose, and common-order `EFX`

Strict `module` client test suite verifying:
* zero `Real` and zero `Complex` dependency (`assert_not_exists Real`, `assert_not_exists Complex`);
* binder-free non-vacuous witnesses for identical non-additive zero-marginal `Leximin++`, strict
  marginal `IsLeximinValMax` (`IsEFX ∧ IsParetoOptimal`), zero-marginal `EFX + PO` impossibility,
  distinct `2`-agent monotone cut-and-choose `twoAgentEFX`, general-`n` common-order additive
  `sortedEnvyCycleAllocate` under a non-identity permutation, and boundary regimes (`n = 0`,
  `n = 1`, `m = 0`).
-/

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.GameTheory.FairDivision.Indivisible.LeximinTests

open Cslib.GameTheory.FairDivision.Indivisible

-- Identical 3-agent 4-good non-additive valuation with pure complementarity `{0, 1}` and a
-- zero-marginal good `3`: `leximinPPAllocate` achieves `IsLeximinPPMax` and `IsEFX`, strictly
-- dominating the zero-bundle allocation `![0, 0, 1, 0]` (`[(0, 0), (3, 1), (5, 3)]`) via the
-- witness partition `![0, 0, 1, 2]` (`[(0, 1), (3, 1), (5, 2)]`).
example :
    ∃ (v : Finset (Fin 4) → ℕ) (hmono : Monotone v),
      let A := leximinPPAllocate 3 v
      IsLeximinPPMax v A ∧
        (MonotoneValuation.identical 3 v hmono).IsEFX A ∧
        (∀ i : Fin 3, (A.bundle i).Nonempty) ∧
        List.Lex (· < ·)
          [toLex (0, 0), toLex (3, 1), toLex (5, 3)]
          [toLex (0, 1), toLex (3, 1), toLex (5, 2)] := by
  let v : Finset (Fin 4) → ℕ := fun S =>
    if (0 : Fin 4) ∈ S ∧ (1 : Fin 4) ∈ S then 5 else if (2 : Fin 4) ∈ S then 3 else 0
  have hmono : Monotone v := fun S T hST => by
    dsimp only [v]
    by_cases hS01 : (0 : Fin 4) ∈ S ∧ (1 : Fin 4) ∈ S
    · have hT01 : (0 : Fin 4) ∈ T ∧ (1 : Fin 4) ∈ T := ⟨hST hS01.1, hST hS01.2⟩
      simp only [hS01, hT01, and_self, ↓reduceIte, le_rfl]
    · simp only [hS01, ↓reduceIte]
      by_cases hS2 : (2 : Fin 4) ∈ S
      · have hT2 : (2 : Fin 4) ∈ T := hST hS2
        simp only [hS2, hT2, ↓reduceIte]
        split_ifs <;> omega
      · simp only [hS2, ↓reduceIte, Nat.zero_le]
  have hmax_all : IsLeximinPPMax v (leximinPPAllocate 3 v) := isLeximinPPMax_leximinPPAllocate 3 v
  have hne_of_max (A : BundleAllocation 3 4) (hmax : IsLeximinPPMax v A) (i : Fin 3) :
      (A.bundle i).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    let B : BundleAllocation 3 4 := BundleAllocation.ofAssignment ![0, 0, 1, 2]
    have hsortB : leximinPPSort v B = [toLex (0, 1), toLex (3, 1), toLex (5, 2)] := by
      have hofFnB : (List.ofFn fun k : Fin 3 => toLex (v (B.bundle k), (B.bundle k).card)) =
          [toLex (5, 2), toLex (3, 1), toLex (0, 1)] := by
        simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.succ_zero_eq_one,
          Fin.succ_one_eq_two]
        decide
      have hpermB : (leximinPPSort v B).Perm [toLex (0, 1), toLex (3, 1), toLex (5, 2)] :=
        (List.mergeSort_perm _ _).trans (by rw [hofFnB]; decide)
      exact hpermB.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
        (List.pairwise_mergeSort' (· ≤ ·) _) (by decide)
    have h00_mem : toLex (0, 0) ∈ leximinPPSort v A := (List.mergeSort_perm _ _).mem_iff.2
      (List.mem_ofFn.2 ⟨i, by simp only [hemp, Finset.card_empty]; rfl⟩)
    have hpwA : (leximinPPSort v A).Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) _
    cases hs : leximinPPSort v A with
    | nil => rw [hs] at h00_mem; cases h00_mem
    | cons a as =>
      rw [hs] at h00_mem hpwA
      have ha00 : a = toLex (0, 0) :=
        (List.mem_cons.1 h00_mem).elim Eq.symm fun hmem =>
          le_antisymm ((List.pairwise_cons.1 hpwA).1 _ hmem) (Prod.Lex.toLex_le_toLex'.2
            ⟨Nat.zero_le _, fun _ => Nat.zero_le _⟩)
      refine hmax.2 B (BundleAllocation.isComplete_ofAssignment _) ?_
      rw [hs, ha00, hsortB]
      exact List.Lex.rel (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, Nat.zero_lt_one⟩))
  exact ⟨v, hmono, hmax_all, hmax_all.isEFX hmono, hne_of_max _ hmax_all, by decide⟩

-- Strict-marginal plain `IsLeximinValMax` achieves both `IsEFX` and `IsParetoOptimal` on `n = 2`,
-- `m = 3` with item values `(3, 2, 2)` and sorted signature `[3, 4]`.
example :
    ∃ (v : Finset (Fin 3) → ℕ) (hstrict : StrictMono v) (A : BundleAllocation 2 3),
      IsLeximinValMax v A ∧
        leximinValSort v A = [3, 4] ∧
        (MonotoneValuation.identical 2 v hstrict.monotone).IsEFX A ∧
        (MonotoneValuation.identical 2 v hstrict.monotone).IsParetoOptimal A := by
  let w : Fin 3 → ℕ := ![3, 2, 2]
  let v : Finset (Fin 3) → ℕ := fun S => ∑ g ∈ S, w g
  have hw_pos : ∀ g : Fin 3, 0 < w g := by decide
  have hstrict : StrictMono v := fun S T hST => by
    obtain ⟨g, hgT, hgS⟩ := Finset.exists_of_ssubset hST
    have hsub : insert g S ⊆ T := Finset.insert_subset hgT hST.subset
    calc v S < v (insert g S) := by
          simp only [v, Finset.sum_insert hgS]
          exact Nat.lt_add_of_pos_left (hw_pos g)
      _ ≤ v T := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
  have hpair (x y : ℕ) : ([x, y] : List ℕ).mergeSort = if x ≤ y then [x, y] else [y, x] := by
    have hpw : ([x, y] : List ℕ).mergeSort.Pairwise (· ≤ ·) :=
      List.pairwise_mergeSort' (· ≤ ·) [x, y]
    split_ifs with hxy
    · exact (List.mergeSort_perm [x, y] _).eq_of_pairwise
        (fun _ _ _ _ => le_antisymm) hpw (by simp [hxy])
    · exact ((List.mergeSort_perm [x, y] _).trans (List.Perm.swap y x [])).eq_of_pairwise
        (fun _ _ _ _ => le_antisymm) hpw (by simp; omega)
  let A : BundleAllocation 2 3 := BundleAllocation.ofAssignment ![0, 1, 1]
  have hA0 : v (A.bundle 0) = 3 := by decide
  have hA1 : v (A.bundle 1) = 4 := by decide
  have hsortA : leximinValSort v A = [3, 4] := by
    simp only [leximinValSort, List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.succ_zero_eq_one,
      hA0, hA1, hpair]
    decide
  have hmax : IsLeximinValMax v A := by
    refine ⟨BundleAllocation.isComplete_ofAssignment _, fun B hB hlex => ?_⟩
    rw [hsortA] at hlex
    set x := v (B.bundle 0)
    set y := v (B.bundle 1)
    have hsum : x + y = 7 := by
      have hdisj : Disjoint (B.bundle 0) (B.bundle 1) := B.pairwiseDisjoint (by decide)
      have hunion : B.bundle 0 ∪ B.bundle 1 = Finset.univ := Finset.ext fun g => by
        simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        obtain ⟨i, hi⟩ := hB g
        exact match i with | 0 => Or.inl hi | 1 => Or.inr hi
      calc x + y
          = ∑ g ∈ B.bundle 0 ∪ B.bundle 1, w g := (Finset.sum_union hdisj).symm
        _ = ∑ g : Fin 3, w g := by rw [hunion]
        _ = 7 := by decide
    have hsortB : leximinValSort v B = if x ≤ y then [x, y] else [y, x] := by
      simp only [leximinValSort, List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.succ_zero_eq_one]
      exact hpair x y
    rw [hsortB] at hlex
    have hno (a b : ℕ) (hab : a ≤ b) (hs : a + b = 7)
        (hl : List.Lex (· < ·) [3, 4] [a, b]) : False := by
      cases hl with
      | rel h => omega
      | cons h =>
        cases h with
        | rel h' => omega
        | cons h' => nomatch h'
    split_ifs at hlex with hle
    · exact hno x y hle hsum hlex
    · exact hno y x (by omega) (by omega) hlex
  have hboth := hmax.isEFX_and_isParetoOptimal hstrict
  exact ⟨v, hstrict, A, hmax, hsortA, hboth.1, hboth.2⟩

-- Zero-marginal impossibility (`exists_additive_forall_not_isEFX_and_isParetoOptimal`): the witness
-- profile admits complete `IsEFX` allocations (via `twoAgentEFX`) and admits no allocation that is
-- simultaneously `IsEFX` and `IsParetoOptimal`.
example :
    ∃ W : AdditiveValuation 2 3 ℕ,
      (∃ A₁ : BundleAllocation 2 3, A₁.IsComplete ∧ W.toMonotoneValuation.IsEFX A₁) ∧
        ∀ A : BundleAllocation 2 3,
          ¬ (W.toMonotoneValuation.IsEFX A ∧ W.toMonotoneValuation.IsParetoOptimal A) := by
  obtain ⟨W, hW⟩ := exists_additive_forall_not_isEFX_and_isParetoOptimal
  have h2 := W.toMonotoneValuation.isComplete_and_isEFX_twoAgentEFX
  exact ⟨W, ⟨W.toMonotoneValuation.twoAgentEFX, h2.1, h2.2.1⟩, hW⟩

-- Distinct 2-agent monotone cut-and-choose over `ℤ` (including negative baseline values), checking
-- all three conjuncts of `isComplete_and_isEFX_twoAgentEFX` plus strict chooser advantage.
example :
    ∃ V : MonotoneValuation 2 3 ℤ,
      V.twoAgentEFX.IsComplete ∧
        V.IsEFX V.twoAgentEFX ∧
        V.val 1 (V.twoAgentEFX.bundle 0) ≤ V.val 1 (V.twoAgentEFX.bundle 1) ∧
        V.val 1 (V.twoAgentEFX.bundle 0) < V.val 1 (V.twoAgentEFX.bundle 1) := by
  let V : MonotoneValuation 2 3 ℤ :=
    { val := fun i S =>
        if i = 0 then (S.card : ℤ) - 2
        else if (0 : Fin 3) ∈ S then 10 + (S.card : ℤ) else (S.card : ℤ) - 5
      mono := fun i S T hST => by
        have hcard : (S.card : ℤ) ≤ (T.card : ℤ) := Int.ofNat_le.2 (Finset.card_le_card hST)
        by_cases hi : i = 0
        · simp only [hi, ↓reduceIte]
          omega
        · simp only [hi, ↓reduceIte]
          by_cases h0 : (0 : Fin 3) ∈ S
          · simp only [h0, hST h0, ↓reduceIte]
            omega
          · simp only [h0, ↓reduceIte]
            split_ifs <;> omega }
  have hv1 (S : Finset (Fin 3)) :
      V.val 1 S = if (0 : Fin 3) ∈ S then 10 + (S.card : ℤ) else (S.card : ℤ) - 5 := rfl
  have hlt_of (A : BundleAllocation 2 3) (hc : A.IsComplete)
      (hle : V.val 1 (A.bundle 0) ≤ V.val 1 (A.bundle 1)) :
      V.val 1 (A.bundle 0) < V.val 1 (A.bundle 1) := by
    have hmem : (0 : Fin 3) ∈ A.bundle 0 ∨ (0 : Fin 3) ∈ A.bundle 1 := by
      obtain ⟨i, hi⟩ := hc 0
      exact match i with | 0 => Or.inl hi | 1 => Or.inr hi
    have hdisj : ¬ ((0 : Fin 3) ∈ A.bundle 0 ∧ (0 : Fin 3) ∈ A.bundle 1) :=
      fun ⟨h0, h1⟩ => (by decide : (0 : Fin 2) ≠ 1) (A.eq_of_mem_bundle h0 h1)
    have hc0 : (A.bundle 0).card ≤ 3 := Finset.card_le_univ _
    have hc1 : (A.bundle 1).card ≤ 3 := Finset.card_le_univ _
    rw [hv1, hv1] at hle ⊢
    rcases hmem with h0 | h1
    · have hn1 : (0 : Fin 3) ∉ A.bundle 1 := fun h => hdisj ⟨h0, h⟩
      simp only [h0, hn1, ↓reduceIte] at hle
      omega
    · have hn0 : (0 : Fin 3) ∉ A.bundle 0 := fun h => hdisj ⟨h, h1⟩
      simp only [h1, hn0, ↓reduceIte]
      omega
  obtain ⟨hc, hefx, hle⟩ := V.isComplete_and_isEFX_twoAgentEFX
  exact ⟨V, hc, hefx, hle, hlt_of _ hc hle⟩

-- General-`n` common-order additive `EFX` on `n = 3` agents and `m = 5` goods with a non-identity
-- common ranking `σ = swap 0 4` (including zero weights and ties).
example :
    ∃ (W : AdditiveValuation 3 5 ℕ) (σ : Equiv.Perm (Fin 5)),
      σ ≠ Equiv.refl (Fin 5) ∧
        W.HasCommonGoodOrder σ ∧
        (W.sortedEnvyCycleSteps (by decide) σ 2 (by decide)).allocatedGoods.card = 2 ∧
        (W.sortedEnvyCycleAllocate (by decide) σ).IsComplete ∧
        W.toMonotoneValuation.IsEFX (W.sortedEnvyCycleAllocate (by decide) σ) := by
  let σ : Equiv.Perm (Fin 5) := Equiv.swap 0 4
  let raw : Fin 3 → Fin 5 → ℕ :=
    ![![9, 7, 4, 4, 0], ![8, 5, 5, 1, 0], ![6, 6, 3, 2, 1]]
  let W : AdditiveValuation 3 5 ℕ :=
    { weight := fun i g => raw i (σ.symm g)
      weight_nonneg := fun _ _ => Nat.zero_le _ }
  have hraw : ∀ (i : Fin 3) (r s : Fin 5), r ≤ s → raw i s ≤ raw i r := by decide
  have hord : W.HasCommonGoodOrder σ := fun i r s hrs => by
    simpa only [Function.comp_apply, W, σ.symm_apply_apply] using hraw i r s hrs
  obtain ⟨hc, hefx⟩ := W.isComplete_and_isEFX_sortedEnvyCycleAllocate (by decide) hord
  exact ⟨W, σ, by decide, hord, by decide, hc, hefx⟩

-- Strict-marginal plain `IsLeximinValMax` nonvacuity via `exists_isLeximinValMax` on `n = 3`,
-- `m = 4` with a non-additive strictly monotone valuation (complementarity bonus `+2` on `{0, 1}`):
-- directly produces a complete `IsLeximinValMax` allocation that is both `IsEFX` and
-- `IsParetoOptimal`, without hand-constructing the maximizer.
example :
    ∃ (v : Finset (Fin 4) → ℕ) (hstrict : StrictMono v) (A : BundleAllocation 3 4),
      IsLeximinValMax v A ∧
        A.IsComplete ∧
        (MonotoneValuation.identical 3 v hstrict.monotone).IsEFX A ∧
        (MonotoneValuation.identical 3 v hstrict.monotone).IsParetoOptimal A := by
  let w : Fin 4 → ℕ := ![3, 2, 2, 1]
  let v : Finset (Fin 4) → ℕ := fun S =>
    (∑ g ∈ S, w g) + if (0 : Fin 4) ∈ S ∧ (1 : Fin 4) ∈ S then 2 else 0
  have hw_pos : ∀ g : Fin 4, 0 < w g := by decide
  have hstrict : StrictMono v := fun S T hST => by
    obtain ⟨g, hgT, hgS⟩ := Finset.exists_of_ssubset hST
    have hsub : insert g S ⊆ T := Finset.insert_subset hgT hST.subset
    have hsum : ∑ x ∈ S, w x < ∑ x ∈ T, w x :=
      calc ∑ x ∈ S, w x < ∑ x ∈ insert g S, w x := by
            rw [Finset.sum_insert hgS]
            exact Nat.lt_add_of_pos_left (hw_pos g)
        _ ≤ ∑ x ∈ T, w x := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    have hbonus : (if (0 : Fin 4) ∈ S ∧ (1 : Fin 4) ∈ S then 2 else 0) ≤
        if (0 : Fin 4) ∈ T ∧ (1 : Fin 4) ∈ T then 2 else 0 := by
      split_ifs with hS hT
      · exact le_rfl
      · exact absurd ⟨hST.subset hS.1, hST.subset hS.2⟩ hT
      · exact Nat.zero_le _
      · exact le_rfl
    dsimp only [v]
    omega
  obtain ⟨A, hmax⟩ := exists_isLeximinValMax 3 v
  have hboth := hmax.isEFX_and_isParetoOptimal hstrict
  exact ⟨v, hstrict, A, hmax, hmax.1, hboth.1, hboth.2⟩

-- Boundary regimes `n = 0`, `n = 1`, and `m = 0` across `IsLeximinPPMax`, `leximinPPAllocate`,
-- `IsLeximinValMax`, `exists_isLeximinValMax`, `twoAgentEFX`, and `sortedEnvyCycleAllocate`,
-- plus the negative boundary `n = 0, m = 1` witnessing sharpness of `[NeZero n]`.
example :
    let v0 : Finset (Fin 0) → ℕ := fun _ => 0
    let v1 : Finset (Fin 1) → ℕ := fun S => S.card
    let W : AdditiveValuation 1 0 ℕ :=
      { weight := fun _ g => g.elim0, weight_nonneg := fun _ g => g.elim0 }
    (MonotoneValuation.identical 0 v0 (fun _ _ _ => le_rfl)).IsEFX
        (BundleAllocation.empty : BundleAllocation 0 0) ∧
      IsLeximinPPMax v0 (leximinPPAllocate 1 v0) ∧
      IsLeximinValMax v0 (BundleAllocation.empty : BundleAllocation 0 0) ∧
      (∃ A : BundleAllocation 1 1, IsLeximinValMax v1 A ∧ A.bundle 0 = Finset.univ) ∧
      (¬ ∃ A : BundleAllocation 0 1, IsLeximinValMax v1 A) ∧
      W.toMonotoneValuation.IsEFX (W.sortedEnvyCycleAllocate Nat.one_pos (Equiv.refl (Fin 0))) ∧
      (MonotoneValuation.identical 2 v0 (fun _ _ _ => le_rfl)).twoAgentEFX.IsComplete := by
  intro v0 v1 W
  have h0max : IsLeximinPPMax v0 (BundleAllocation.empty : BundleAllocation 0 0) :=
    ⟨fun g => g.elim0, fun B _ => by simp [leximinPPSort]⟩
  have h0val : IsLeximinValMax v0 (BundleAllocation.empty : BundleAllocation 0 0) :=
    ⟨fun g => g.elim0, fun B _ => by simp [leximinValSort]⟩
  have h1val : ∃ A : BundleAllocation 1 1, IsLeximinValMax v1 A ∧ A.bundle 0 = Finset.univ := by
    obtain ⟨A, hA⟩ := exists_isLeximinValMax 1 v1
    refine ⟨A, hA, Finset.eq_univ_iff_forall.2 fun g => ?_⟩
    obtain ⟨i, hi⟩ := hA.1 g
    rwa [Subsingleton.elim i 0] at hi
  have h01_no : ¬ ∃ A : BundleAllocation 0 1, IsLeximinValMax v1 A := by
    rintro ⟨A, hcomp, -⟩
    obtain ⟨i, -⟩ := hcomp 0
    exact Fin.elim0 i
  have hord : W.HasCommonGoodOrder (Equiv.refl (Fin 0)) := fun _ r => r.elim0
  exact ⟨h0max.isEFX (fun _ _ _ => le_rfl),
    isLeximinPPMax_leximinPPAllocate 1 v0,
    h0val,
    h1val,
    h01_no,
    (W.isComplete_and_isEFX_sortedEnvyCycleAllocate Nat.one_pos hord).2,
    (MonotoneValuation.identical 2 v0 (fun _ _ _ => le_rfl)).isComplete_and_isEFX_twoAgentEFX.1⟩

end Cslib.GameTheory.FairDivision.Indivisible.LeximinTests
