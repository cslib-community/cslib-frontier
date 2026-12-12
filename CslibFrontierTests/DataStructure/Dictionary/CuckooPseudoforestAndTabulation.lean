/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.Dictionary.CuckooPseudoforestAndTabulation
public import Mathlib.Data.ZMod.Basic

/-!
# Concrete Witnesses for `CuckooPseudoforestAndTabulation`

Closed concrete witnesses exercising every public theorem (every conjunct and both `iff`
directions) of `Cslib.DataStructure.Dictionary.CuckooAndTabulation`, together with zero transitive
`Real` / `Complex` import guards.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace CslibFrontierTests.DataStructure.Dictionary.CuckooPseudoforestAndTabulation

open Cslib.DataStructure.Dictionary.CuckooAndTabulation

/-! ### 1. Capacitated `(d, b)`-Cuckoo Hall–Hakimi and Pseudoforest Witnesses -/

/-- Concrete placeable `(d, b)`-cuckoo choice family (`b = 2`, 4 keys, 2 buckets). -/
@[expose] def capGoodChoices : Fin 4 → Finset (Fin 2)
  | 0 => {0}
  | 1 => {0, 1}
  | 2 => {0, 1}
  | 3 => {1}

/-- Non-placeable `(d, b)`-cuckoo choice family (`b = 2`, 3 keys all restricted to `{0}`). -/
@[expose] def capBadChoices : Fin 3 → Finset (Fin 2) := fun _ => {0}

/-- Concrete positive and negative witnesses exercising both `iff`s of `isCapacitatedPlaceable_tfae`
in both directions. -/
theorem witness_isCapacitatedPlaceable_tfae :
    (IsCapacitatedPlaceable 2 capGoodChoices ∧
      SatisfiesKeyHall 2 capGoodChoices ∧
      SatisfiesBucketDensity 2 capGoodChoices) ∧
    (¬ IsCapacitatedPlaceable 2 capBadChoices ∧
      ¬ SatisfiesKeyHall 2 capBadChoices ∧
      ¬ SatisfiesBucketDensity 2 capBadChoices) := by
  have htGood := isCapacitatedPlaceable_tfae 2 capGoodChoices
  have hplaceGood : IsCapacitatedPlaceable 2 capGoodChoices :=
    ⟨![0, 0, 1, 1], by decide, by decide⟩
  have hhallGood : SatisfiesKeyHall 2 capGoodChoices := htGood.1.mp hplaceGood
  have hdensGood : SatisfiesBucketDensity 2 capGoodChoices := htGood.2.mp hhallGood
  have hplaceGood' : IsCapacitatedPlaceable 2 capGoodChoices :=
    htGood.1.mpr (htGood.2.mpr hdensGood)
  have htBad := isCapacitatedPlaceable_tfae 2 capBadChoices
  have hnotDensBad : ¬ SatisfiesBucketDensity 2 capBadChoices := by
    intro hdens
    have h0 := hdens {0}
    have hcard : (Finset.univ.filter fun x : Fin 3 => capBadChoices x ⊆ ({0} : Finset (Fin 2))).card
        = 3 := by decide
    rw [hcard, Finset.card_singleton] at h0
    omega
  have hnotHallBad : ¬ SatisfiesKeyHall 2 capBadChoices := fun h => hnotDensBad (htBad.2.mp h)
  have hnotPlaceBad : ¬ IsCapacitatedPlaceable 2 capBadChoices :=
    fun h => hnotHallBad (htBad.1.mp h)
  exact ⟨⟨hplaceGood', hhallGood, hdensGood⟩, ⟨hnotPlaceBad, hnotHallBad, hnotDensBad⟩⟩

/-- Concrete tree component (`3 = 2 + 1`), self-loop component (`2 ≤ 2 + 1`), and parallel-edge
component (`2 ≤ 2 + 1`) witnessing `card_cuckooComponent_le_inducedEdgeCount_add_one`. -/
theorem witness_card_cuckooComponent_le_inducedEdgeCount_add_one :
    let hTree₀ : Fin 2 → Fin 3 := ![0, 1]
    let hTree₁ : Fin 2 → Fin 3 := ![1, 2]
    let hLoop₀ : Fin 2 → Fin 2 := ![0, 0]
    let hLoop₁ : Fin 2 → Fin 2 := ![0, 1]
    (cuckooComponent hTree₀ hTree₁ 0).card = 3 ∧
    inducedEdgeCount hTree₀ hTree₁ (cuckooComponent hTree₀ hTree₁ 0) = 2 ∧
    (cuckooComponent hTree₀ hTree₁ 0).card ≤
      inducedEdgeCount hTree₀ hTree₁ (cuckooComponent hTree₀ hTree₁ 0) + 1 ∧
    (cuckooComponent hLoop₀ hLoop₁ 0).card = 2 ∧
    inducedEdgeCount hLoop₀ hLoop₁ (cuckooComponent hLoop₀ hLoop₁ 0) = 2 ∧
    (cuckooComponent hLoop₀ hLoop₁ 0).card ≤
      inducedEdgeCount hLoop₀ hLoop₁ (cuckooComponent hLoop₀ hLoop₁ 0) + 1 := by
  refine ⟨by decide, by decide,
    card_cuckooComponent_le_inducedEdgeCount_add_one (![0, 1] : Fin 2 → Fin 3) ![1, 2] 0,
    by decide, by decide,
    card_cuckooComponent_le_inducedEdgeCount_add_one (![0, 0] : Fin 2 → Fin 2) ![0, 1] 0⟩

/-- First endpoint map for a placeable 4-key multigraph with parallel edges and a self-loop. -/
@[expose] def goodMultigraph₀ : Fin 4 → Fin 4 := ![0, 0, 2, 2]
/-- Second endpoint map for a placeable 4-key multigraph with parallel edges and a self-loop. -/
@[expose] def goodMultigraph₁ : Fin 4 → Fin 4 := ![1, 1, 2, 3]

/-- First endpoint map for a non-placeable 3-key multigraph with a self-loop and parallel edges. -/
@[expose] def badMultigraph₀ : Fin 3 → Fin 2 := ![0, 0, 0]
/-- Second endpoint map for a non-placeable 3-key multigraph with a self-loop and parallel edges. -/
@[expose] def badMultigraph₁ : Fin 3 → Fin 2 := ![0, 1, 1]

/-- Concrete multigraph witnesses with both self-loops and parallel edges exercising all three
equivalences of `isCuckooPlaceable_iff_pseudoforest` in both directions. -/
theorem witness_isCuckooPlaceable_iff_pseudoforest :
    (IsCuckooPlaceable goodMultigraph₀ goodMultigraph₁ ∧
      (∀ T : Finset (Fin 4), T.card ≤ (T.image goodMultigraph₀ ∪ T.image goodMultigraph₁).card) ∧
      (∀ U : Finset (Fin 4), inducedEdgeCount goodMultigraph₀ goodMultigraph₁ U ≤ U.card) ∧
      IsCuckooPseudoforest goodMultigraph₀ goodMultigraph₁) ∧
    (¬ IsCuckooPlaceable badMultigraph₀ badMultigraph₁ ∧
      ¬ (∀ T : Finset (Fin 3), T.card ≤ (T.image badMultigraph₀ ∪ T.image badMultigraph₁).card) ∧
      ¬ (∀ U : Finset (Fin 2), inducedEdgeCount badMultigraph₀ badMultigraph₁ U ≤ U.card) ∧
      ¬ IsCuckooPseudoforest badMultigraph₀ badMultigraph₁) := by
  have heqG := isCuckooPlaceable_iff_pseudoforest goodMultigraph₀ goodMultigraph₁
  have hpG : IsCuckooPseudoforest goodMultigraph₀ goodMultigraph₁ := by
    unfold IsCuckooPseudoforest
    decide
  have hplG : IsCuckooPlaceable goodMultigraph₀ goodMultigraph₁ := heqG.iff_pseudoforest.mpr hpG
  have hkeyG := heqG.iff_keyHall.mp hplG
  have hdenG := heqG.iff_bucketDensity.mp hplG
  have hplG' : IsCuckooPlaceable goodMultigraph₀ goodMultigraph₁ := heqG.iff_keyHall.mpr hkeyG
  have hpG' : IsCuckooPseudoforest goodMultigraph₀ goodMultigraph₁ :=
    heqG.iff_pseudoforest.mp (heqG.iff_bucketDensity.mpr hdenG)
  have heqB := isCuckooPlaceable_iff_pseudoforest badMultigraph₀ badMultigraph₁
  have hnotPB : ¬ IsCuckooPseudoforest badMultigraph₀ badMultigraph₁ := by
    unfold IsCuckooPseudoforest
    decide
  have hnotPlB : ¬ IsCuckooPlaceable badMultigraph₀ badMultigraph₁ :=
    fun h => hnotPB (heqB.iff_pseudoforest.mp h)
  have hnotKeyB : ¬ (∀ T : Finset (Fin 3),
      T.card ≤ (T.image badMultigraph₀ ∪ T.image badMultigraph₁).card) :=
    fun h => hnotPlB (heqB.iff_keyHall.mpr h)
  have hnotDenB :
      ¬ (∀ U : Finset (Fin 2), inducedEdgeCount badMultigraph₀ badMultigraph₁ U ≤ U.card) :=
    fun h => hnotPlB (heqB.iff_bucketDensity.mpr h)
  exact ⟨⟨hplG', hkeyG, hdenG, hpG'⟩, ⟨hnotPlB, hnotKeyB, hnotDenB, hnotPB⟩⟩

/-- First endpoint map for base insertion graph (saturated self-loop `{0}` plus tree `{1, 2}`). -/
@[expose] def baseIns₀ : Fin 2 → Fin 3 := ![0, 1]
/-- Second endpoint map for base insertion graph (saturated self-loop `{0}` plus tree `{1, 2}`). -/
@[expose] def baseIns₁ : Fin 2 → Fin 3 := ![0, 2]

/-- Concrete positive (bridging saturated self-loop `{0}` to unsaturated tree `{1, 2}`) and negative
(self-loop on saturated `{0}`) witnesses for `isCuckooPlaceable_insert_iff`. -/
theorem witness_isCuckooPlaceable_insert_iff :
    IsCuckooPlaceable (fun o : Option (Fin 2) => o.elim (0 : Fin 3) baseIns₀)
      (fun o : Option (Fin 2) => o.elim (1 : Fin 3) baseIns₁) ∧
    (inducedEdgeCount baseIns₀ baseIns₁ (cuckooComponent baseIns₀ baseIns₁ 0) <
        (cuckooComponent baseIns₀ baseIns₁ 0).card ∨
      inducedEdgeCount baseIns₀ baseIns₁ (cuckooComponent baseIns₀ baseIns₁ 1) <
        (cuckooComponent baseIns₀ baseIns₁ 1).card) ∧
    ¬ IsCuckooPlaceable (fun o : Option (Fin 2) => o.elim (0 : Fin 3) baseIns₀)
      (fun o : Option (Fin 2) => o.elim (0 : Fin 3) baseIns₁) := by
  have hbase : IsCuckooPlaceable baseIns₀ baseIns₁ :=
    ⟨![0, 1], by decide, by decide⟩
  have hiffPos := isCuckooPlaceable_insert_iff hbase (0 : Fin 3) (1 : Fin 3)
  have hrhsPos : inducedEdgeCount baseIns₀ baseIns₁ (cuckooComponent baseIns₀ baseIns₁ 0) <
        (cuckooComponent baseIns₀ baseIns₁ 0).card ∨
      inducedEdgeCount baseIns₀ baseIns₁ (cuckooComponent baseIns₀ baseIns₁ 1) <
        (cuckooComponent baseIns₀ baseIns₁ 1).card := Or.inr (by decide)
  have hpos : IsCuckooPlaceable (fun o : Option (Fin 2) => o.elim (0 : Fin 3) baseIns₀)
      (fun o : Option (Fin 2) => o.elim (1 : Fin 3) baseIns₁) := hiffPos.mpr hrhsPos
  have hrhsPos' := hiffPos.mp hpos
  have hiffNeg := isCuckooPlaceable_insert_iff hbase (0 : Fin 3) (0 : Fin 3)
  have hnotNeg : ¬ IsCuckooPlaceable (fun o : Option (Fin 2) => o.elim (0 : Fin 3) baseIns₀)
      (fun o : Option (Fin 2) => o.elim (0 : Fin 3) baseIns₁) := by
    intro h
    have hbad := hiffNeg.mp h
    have hsat : ¬ (inducedEdgeCount baseIns₀ baseIns₁ (cuckooComponent baseIns₀ baseIns₁ 0) <
        (cuckooComponent baseIns₀ baseIns₁ 0).card) := by decide
    rcases hbad with h0 | h0 <;> exact hsat h0
  exact ⟨hpos, hrhsPos', hnotNeg⟩

/-- Concrete positive and negative witnesses for `twoTableCuckoo_iff_card_le_add`. -/
theorem witness_twoTableCuckoo_iff_card_le_add :
    let h₀ : Fin 3 → Fin 2 := ![0, 0, 1]
    let h₁ : Fin 3 → Fin 2 := ![0, 1, 1]
    let b₀ : Fin 3 → Fin 1 := fun _ => 0
    let b₁ : Fin 3 → Fin 1 := fun _ => 0
    IsCuckooPlaceable (fun x : Fin 3 => (Sum.inl (h₀ x) : Fin 2 ⊕ Fin 2))
      (fun x : Fin 3 => Sum.inr (h₁ x)) ∧
    (∀ T : Finset (Fin 3), T.card ≤ (T.image h₀).card + (T.image h₁).card) ∧
    ¬ IsCuckooPlaceable (fun x : Fin 3 => (Sum.inl (b₀ x) : Fin 1 ⊕ Fin 1))
      (fun x : Fin 3 => Sum.inr (b₁ x)) := by
  let h₀ : Fin 3 → Fin 2 := ![0, 0, 1]
  let h₁ : Fin 3 → Fin 2 := ![0, 1, 1]
  let b₀ : Fin 3 → Fin 1 := fun _ => 0
  let b₁ : Fin 3 → Fin 1 := fun _ => 0
  have hiffGood := twoTableCuckoo_iff_card_le_add h₀ h₁
  have hrhsGood : ∀ T : Finset (Fin 3), T.card ≤ (T.image h₀).card + (T.image h₁).card := by decide
  have hplGood := hiffGood.mpr hrhsGood
  have hrhsGood' := hiffGood.mp hplGood
  have hiffBad := twoTableCuckoo_iff_card_le_add b₀ b₁
  have hnotBad : ¬ IsCuckooPlaceable (fun x : Fin 3 => (Sum.inl (b₀ x) : Fin 1 ⊕ Fin 1))
      (fun x : Fin 3 => Sum.inr (b₁ x)) := by
    intro h
    have hbad := hiffBad.mp h Finset.univ
    have hval : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
    have h0 : ((Finset.univ : Finset (Fin 3)).image b₀).card = 1 := by decide
    have h1 : ((Finset.univ : Finset (Fin 3)).image b₁).card = 1 := by decide
    omega
  exact ⟨hplGood, hrhsGood', hnotBad⟩

/-! ### 2. Simple Tabulation Exact `3`-Wise and `4`-Tuple Dichotomy Witnesses -/

/-- Three concrete distinct `2`-bit keys for `3`-wise independence tests. -/
@[expose] def threeKeys : Fin 3 → (Fin 2 → Bool)
  | 0 => ![false, false]
  | 1 => ![true, false]
  | 2 => ![false, true]

/-- Concrete closed witness for `isExactKWiseSimpleTab_of_le_three` at `k = 3, c = 2`. -/
theorem witness_isExactKWiseSimpleTab_of_le_three :
    (Finset.univ.filter fun T : Fin 2 → Bool → ZMod 2 =>
      ∀ r : Fin 3, simpleTabEvalGroup T (threeKeys r) = (![1, 0, 1] : Fin 3 → ZMod 2) r).card =
      2 := by
  have h3 := isExactKWiseSimpleTab_of_le_three (k := 3) (c := 2) (by decide) (by decide)
    Bool (ZMod 2)
  have hinj : Function.Injective threeKeys := by decide
  have hfib := h3 3 le_rfl threeKeys hinj ![1, 0, 1]
  have hG : Fintype.card (ZMod 2) ^ 3 = 8 := by decide
  have hDom : Fintype.card (Fin 2 → Bool → ZMod 2) = 16 := by decide
  rw [hG, hDom] at hfib
  omega

/-- Concrete `4`-tuple violating `IsEvenQuad` (column `0` has three `0`s and one `1`). -/
@[expose] def nonEvenQuad : Fin 4 → (Fin 2 → Fin 3)
  | 0 => ![0, 0]
  | 1 => ![0, 1]
  | 2 => ![0, 2]
  | 3 => ![1, 0]

/-- Concrete `2 × 2` XOR-rectangle satisfying `IsEvenQuad`. -/
@[expose] def evenQuad : Fin 4 → (Fin 2 → Bool)
  | 0 => ![false, false]
  | 1 => ![true, false]
  | 2 => ![false, true]
  | 3 => ![true, true]

/-- Concrete closed witnesses exercising BOTH branches of `simpleTab_fourTuple_dichotomy`
(`¬ IsEvenQuad` uniform fiber `4`, and `IsEvenQuad` zero-sum identity plus fibers `2` and `0`). -/
theorem witness_simpleTab_fourTuple_dichotomy :
    ((Finset.univ.filter fun T : Fin 2 → Fin 3 → ZMod 2 =>
      ∀ r : Fin 4, simpleTabEvalGroup T (nonEvenQuad r) = (![1, 0, 0, 0] : Fin 4 → ZMod 2) r).card
      = 4) ∧
    (∑ r : Fin 4, simpleTabEvalGroup (fun (i : Fin 2) (a : Bool) =>
      if i = 0 ∧ a then (1 : ZMod 2) else 0) (evenQuad r) = 0) ∧
    ((Finset.univ.filter fun T : Fin 2 → Bool → ZMod 2 =>
      ∀ r : Fin 4, simpleTabEvalGroup T (evenQuad r) = (![1, 1, 0, 0] : Fin 4 → ZMod 2) r).card
      = 2) ∧
    ((Finset.univ.filter fun T : Fin 2 → Bool → ZMod 2 =>
      ∀ r : Fin 4, simpleTabEvalGroup T (evenQuad r) = (![1, 0, 0, 0] : Fin 4 → ZMod 2) r).card
      = 0) := by
  have hchar2 : ∀ g : ZMod 2, g + g = 0 := by decide
  have hNonInj : Function.Injective nonEvenQuad := by decide
  have hNotEven : ¬ IsEvenQuad nonEvenQuad := by
    intro he
    have h00 := he 0 0
    have hcard : (Finset.univ.filter fun r : Fin 4 => nonEvenQuad r 0 = 0).card = 3 := by decide
    rw [hcard] at h00
    rcases h00 with ⟨m, hm⟩
    omega
  have hNonFib := (simpleTab_fourTuple_dichotomy hchar2 hNonInj).uniform_of_not_even hNotEven
    ![1, 0, 0, 0]
  have hG4 : Fintype.card (ZMod 2) ^ 4 = 16 := by decide
  have hDomNon : Fintype.card (Fin 2 → Fin 3 → ZMod 2) = 64 := by decide
  rw [hG4, hDomNon] at hNonFib
  have hEvenInj : Function.Injective evenQuad := by decide
  have hEven : IsEvenQuad evenQuad := by
    intro i a
    fin_cases i <;> cases a <;> exact ⟨1, by decide⟩
  have hDich := simpleTab_fourTuple_dichotomy (G := ZMod 2) hchar2 hEvenInj
  have hZero := hDich.sum_eq_zero_of_even hEven (fun i a => if i = 0 ∧ a then (1 : ZMod 2) else 0)
  have hFibEven := hDich.fiber_of_even hEven ![1, 1, 0, 0]
  have hFibOdd := hDich.fiber_of_even hEven ![1, 0, 0, 0]
  have hSumEven : ∑ r : Fin 4, (![1, 1, 0, 0] : Fin 4 → ZMod 2) r = 0 := by decide
  have hSumOdd : ∑ r : Fin 4, (![1, 0, 0, 0] : Fin 4 → ZMod 2) r ≠ 0 := by decide
  have hG3 : Fintype.card (ZMod 2) ^ 3 = 8 := by decide
  have hDomEven : Fintype.card (Fin 2 → Bool → ZMod 2) = 16 := by decide
  simp only [hSumEven, ↓reduceIte, hG3, hDomEven] at hFibEven
  simp only [hSumOdd, ↓reduceIte, hG3] at hFibOdd
  exact ⟨by omega, hZero, by omega, by omega⟩

/-- Concrete positive (`c = 1`, `c = 2, |α| = 1`) and negative (`c = 0`, `c = 2, |α| = 2`)
witnesses exercising both directions of `isExactFourWiseSimpleTab_iff` over `ZMod 2` and
`ZMod 3`. -/
theorem witness_isExactFourWiseSimpleTab_iff :
    IsExactKWiseSimpleTab 4 1 (Fin 4) (ZMod 2) ∧
    IsExactKWiseSimpleTab 4 2 Unit (ZMod 2) ∧
    ¬ IsExactKWiseSimpleTab 4 0 Bool (ZMod 2) ∧
    ¬ IsExactKWiseSimpleTab 4 0 Empty (ZMod 2) ∧
    ¬ IsExactKWiseSimpleTab 4 2 Bool (ZMod 2) ∧
    ¬ IsExactKWiseSimpleTab 4 2 Bool (ZMod 3) := by
  have hG2 : 2 ≤ Fintype.card (ZMod 2) := by decide
  have hG3 : 2 ≤ Fintype.card (ZMod 3) := by decide
  have hPos := (isExactFourWiseSimpleTab_iff (c := 1) (α := Fin 4) hG2).mpr ⟨le_rfl, Or.inl rfl⟩
  have hUnit := (isExactFourWiseSimpleTab_iff (c := 2) (α := Unit) hG2).mpr
    ⟨by decide, Or.inr (by decide)⟩
  have hZeroBool : ¬ IsExactKWiseSimpleTab 4 0 Bool (ZMod 2) := fun h => by
    have hdisj := (isExactFourWiseSimpleTab_iff (c := 0) (α := Bool) hG2).mp h
    omega
  have hZeroEmpty : ¬ IsExactKWiseSimpleTab 4 0 Empty (ZMod 2) := fun h => by
    have hdisj := (isExactFourWiseSimpleTab_iff (c := 0) (α := Empty) hG2).mp h
    omega
  have hNeg2 : ¬ IsExactKWiseSimpleTab 4 2 Bool (ZMod 2) := by
    intro h
    have hdisj := (isExactFourWiseSimpleTab_iff (c := 2) (α := Bool) hG2).mp h
    have hcard : Fintype.card Bool = 2 := by decide
    omega
  have hNeg3 : ¬ IsExactKWiseSimpleTab 4 2 Bool (ZMod 3) := by
    intro h
    have hdisj := (isExactFourWiseSimpleTab_iff (c := 2) (α := Bool) hG3).mp h
    have hcard : Fintype.card Bool = 2 := by decide
    omega
  exact ⟨hPos, hUnit, hZeroBool, hZeroEmpty, hNeg2, hNeg3⟩

/-! ### 3. Linear Probing and `3`-Wise Affine Hashing Witnesses -/

/-- Concrete wrap-around permutation witness for `linearProbeOccupiedList_perm`. -/
theorem witness_linearProbeOccupiedList_perm :
    linearProbeOccupiedList 5 [3, 4, 3, 4] = linearProbeOccupiedList 5 [4, 3, 4, 3] ∧
    linearProbeOccupiedList 5 [3, 4, 3, 4] = ({0, 1, 3, 4} : Finset (Fin 5)) := by
  have hperm : ([3, 4, 3, 4] : List (Fin 5)).Perm [4, 3, 4, 3] := by
    have h1 : ([3, 4, 3, 4] : List (Fin 5)).Perm [4, 3, 3, 4] := List.Perm.swap 4 3 [3, 4]
    have h2 : ([4, 3, 3, 4] : List (Fin 5)).Perm [4, 3, 4, 3] :=
      (List.Perm.swap 4 3 []).cons 3 |>.cons 4
    exact h1.trans h2
  exact ⟨linearProbeOccupiedList_perm 5 hperm, by decide⟩

/-- Concrete cyclic overflow witness for `mem_linearProbeOccupiedList_of_overflow`. -/
theorem witness_mem_linearProbeOccupiedList_of_overflow :
    cyclicSlot 6 4 (2 + 0) ∈ linearProbeOccupiedList 6 [4, 5, 4, 5] ∧
    cyclicSlot 6 4 (2 + 1) ∈ linearProbeOccupiedList 6 [4, 5, 4, 5] := by
  have hover : 2 + 2 ≤
      (([4, 5, 4, 5] : List (Fin 6)).filter
        fun h => decide (h ∈ (Finset.range 2).image (cyclicSlot 6 4))).length := by decide
  exact ⟨mem_linearProbeOccupiedList_of_overflow 6 [4, 5, 4, 5] 4 hover (by decide),
    mem_linearProbeOccupiedList_of_overflow 6 [4, 5, 4, 5] 4 hover (by decide)⟩

/-- Concrete `b = 4` witness for `threeQuarterKeyList_spec`. -/
theorem witness_threeQuarterKeyList_spec :
    (threeQuarterKeyList 4 (by decide)).Nodup ∧
    (threeQuarterKeyList 4 (by decide)).length = 12 ∧
    zeroKey 4 ∉ threeQuarterKeyList 4 (by decide) :=
  let h := threeQuarterKeyList_spec 4 (by decide)
  ⟨h.nodup, h.length_eq, h.zeroKey_notMem⟩

/-- Concrete `b = 2` witness for `affineBitHash_threeWise` (exact fiber cardinality `1`). -/
theorem witness_affineBitHash_threeWise :
    (Finset.univ.filter fun s : AffineSeed 2 =>
      ∀ r : Fin 3, affineBitHash 2 s (threeKeys r) = (![3, 1, 2] : Fin 3 → Fin 4) r).card = 1 := by
  have hinj : Function.Injective threeKeys := by decide
  have hfib := affineBitHash_threeWise 2 hinj ![3, 1, 2]
  have hcard : Fintype.card (AffineSeed 2) = 64 := by
    rw [card_affineSeed]
    decide
  rw [hcard] at hfib
  omega

/-- Concrete `b = 4` and `b = 5` non-trivial `> 1` probe lower-bound witnesses for
`affineBitHash_linearProbing_omega_log`, together with a concrete `b = 2` seed exhibiting
`4` unsuccessful probes on `zeroKey 2` (wrapping across all three stored keys). -/
theorem witness_affineBitHash_linearProbing_omega_log :
    (0 < Fintype.card (AffineSeed 4)) ∧
    (257 * Fintype.card (AffineSeed 4) ≤
      256 * ∑ s : AffineSeed 4,
        linearProbingProbes (2 ^ 4) (affineBitHash 4 s)
          (threeQuarterKeyList 4 (by decide)) (zeroKey 4)) ∧
    (0 < Fintype.card (AffineSeed 5)) ∧
    (258 * Fintype.card (AffineSeed 5) ≤
      256 * ∑ s : AffineSeed 5,
        linearProbingProbes (2 ^ 5) (affineBitHash 5 s)
          (threeQuarterKeyList 5 (by decide)) (zeroKey 5)) ∧
    (linearProbingProbes (2 ^ 2)
      (affineBitHash 2 ⟨fun _ _ => false, fun _ => false⟩)
      (threeQuarterKeyList 2 (by decide)) (zeroKey 2) = 4) := by
  have hzero : ∀ x : Fin 2 → Bool,
      affineBitHash 2 ⟨fun _ _ => false, fun _ => false⟩ x = 0 := by
    intro x
    unfold affineBitHash ofBits boolDot
    ext
    simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil, Bool.false_and, Bool.xor_false, Bool.false_eq_true,
      ↓reduceIte, Finset.sum_const_zero, Fin.val_zero]
  have hmap : (threeQuarterKeyList 2 (by decide)).map
      (affineBitHash 2 ⟨fun _ _ => false, fun _ => false⟩) = [0, 0, 0] := by
    rw [List.map_congr_left (fun x _ => hzero x), List.map_const',
      (threeQuarterKeyList_spec 2 (by decide)).length_eq]
    rfl
  have h4 := affineBitHash_linearProbing_omega_log 4 (by decide)
  have h5 := affineBitHash_linearProbing_omega_log 5 (by decide)
  have h257 : 256 + (4 - 3) = 257 := by decide
  have h258 : 256 + (5 - 3) = 258 := by decide
  rw [h257] at h4
  rw [h258] at h5
  refine ⟨by
      rw [card_affineSeed]
      decide,
    le_trans h4 (Nat.mul_le_mul_left 256 (Finset.sum_le_sum fun _ _ => le_rfl)),
    by
      rw [card_affineSeed]
      decide,
    le_trans h5 (Nat.mul_le_mul_left 256 (Finset.sum_le_sum fun _ _ => le_rfl)), ?_⟩
  unfold linearProbingProbes
  rw [hmap, hzero]
  decide

end CslibFrontierTests.DataStructure.Dictionary.CuckooPseudoforestAndTabulation
