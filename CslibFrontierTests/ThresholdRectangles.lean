/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.TranscriptTree
import CslibFrontier.Computability.DecisionTree.InnerProduct
import CslibFrontier.Computability.DecisionTree.Observations
import CslibFrontier.Computability.DecisionTree.Separable
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.Data.Finset.Quantile
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases

/-!
# Separable-comparison rectangles, inner-product trees, and transcript trees

Concrete boundary witnesses for finite quantiles, `SeparableComparison` and `BiMonotoneComparison`
decision trees, monochromatic inner-product rectangles, and weighted-threshold transcript trees.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ThresholdRectangles

open Cslib Cslib.BitString Cslib.Circuits Matrix

/-! ### Finite quantiles and separable/bi-monotone leaf rectangles -/

example :
    (∃ p ∈ ({-2, 0, 3} : Finset ℤ), p = -2 ∧
      3 ≤ (({-2, 0, 3} : Finset ℤ).filter fun x => p ≤ x).card) ∧
    (∃ p ∈ ({-2, 0, 3} : Finset ℤ), p = 3 ∧
      3 ≤ (({-2, 0, 3} : Finset ℤ).filter fun x => x ≤ p).card) := by
  constructor
  · obtain ⟨p, hp, -, hge⟩ := Finset.exists_quantile ({-2, 0, 3} : Finset ℤ) (by simp) id
      (a := 0) (by norm_num) (by norm_num)
    have hge' : 3 ≤ (({-2, 0, 3} : Finset ℤ).filter fun x => p ≤ x).card := by simpa using hge
    clear hge
    refine ⟨p, hp, ?_, hge'⟩
    revert p hp hge'
    decide
  · obtain ⟨p, hp, hle, -⟩ := Finset.exists_quantile ({-2, 0, 3} : Finset ℤ) (by simp) id
      (a := 1) (by norm_num) (by norm_num)
    have hle' : 3 ≤ (({-2, 0, 3} : Finset ℤ).filter fun x => x ≤ p).card := by simpa using hle
    clear hle
    refine ⟨p, hp, ?_, hle'⟩
    revert p hp hle'
    decide

private def tied : SeparableComparison (Fin 5) (Fin 7) := ⟨fun _ => 0, fun _ => 0, 0⟩
private def compare : SeparableComparison (Fin 5) (Fin 7) := ⟨fun x => x.val, fun y => y.val, 3⟩
private def unbalanced : DecisionTree (SeparableComparison (Fin 5) (Fin 7)) ℕ :=
  .node compare (.leaf 0) (.node tied (.leaf 1) (.leaf 1))

example :
    compare.eval 0 0 = false ∧ compare.eval 1 2 = true ∧
    unbalanced.leafCount = 3 ∧ unbalanced.nodeCount = 2 ∧
    unbalanced.rank = 1 ∧ unbalanced.energy = 2 ∧
    unbalanced.path (fun q => q.eval 0 0) = [false] ∧
    unbalanced.path (fun q => q.eval 1 2) = [true, true] ∧
    unbalanced.eval (fun q => q.eval 1 2) = 1 ∧
    unbalanced.IsDecisionList := by
  refine ⟨by norm_num [SeparableComparison.eval, compare],
    by norm_num [SeparableComparison.eval, compare], rfl, rfl, rfl, rfl,
    by norm_num [unbalanced, DecisionTree.path, SeparableComparison.eval, compare],
    by norm_num [unbalanced, DecisionTree.path, SeparableComparison.eval, compare, tied],
    by norm_num [unbalanced, DecisionTree.eval, SeparableComparison.eval, compare, tied],
    Or.inl ⟨rfl, Or.inl ⟨rfl, trivial⟩⟩⟩

private theorem xor_area (A B : Finset Bool) (b : Bool)
    (h : ∀ x ∈ A, ∀ y ∈ B, (x ^^ y) = b) : A.card * B.card ≤ 2 := by
  revert A B b
  decide

private def xorTree : DecisionTree (SeparableComparison Bool Bool) Bool :=
  .node ⟨fun x => x.toNat, fun y => y.toNat, 1⟩ (.leaf false)
    (.node ⟨fun x => x.toNat, fun y => y.toNat, 2⟩ (.leaf true) (.leaf false))

example :
    (∀ t : DecisionTree (SeparableComparison Bool Bool) Bool,
      (∀ x y, t.eval (fun q => q.eval x y) = (x ^^ y)) → 2 ≤ t.leafCount) ∧
    (∀ x y, xorTree.eval (fun q => q.eval x y) = (x ^^ y)) := by
  refine ⟨fun t ht => ?_, fun x y => by
    cases x <;> cases y <;> norm_num [xorTree, DecisionTree.eval, SeparableComparison.eval]⟩
  have h := t.card_mul_le_mul_leafCount_sq Finset.univ Finset.univ (by simp) (by simp)
    (R := 2) (fun A _ B _ b hb => xor_area A B b fun x hx y hy =>
      (ht x y).symm.trans (hb x hx y hy))
  norm_num only [Finset.card_univ, Fintype.card_bool] at h
  nlinarith [t.leafCount_pos]

private noncomputable def maxCompare : BiMonotoneComparison (Fin 5) (Fin 7) :=
  BiMonotoneComparison.ofMax (fun x => x.val) (fun y => y.val) 2

private noncomputable def minCompare : BiMonotoneComparison (Fin 5) (Fin 7) :=
  BiMonotoneComparison.ofMin (fun x => x.val) (fun y => y.val) 1

example : maxCompare.eval 0 1 = false ∧ maxCompare.eval 0 2 = true ∧
    minCompare.eval 1 0 = false ∧ minCompare.eval 1 2 = true := by
  refine ⟨by norm_num [maxCompare, BiMonotoneComparison.eval_ofMax],
    by norm_num [maxCompare, BiMonotoneComparison.eval_ofMax],
    by norm_num [minCompare, BiMonotoneComparison.eval_ofMin],
    by norm_num [minCompare, BiMonotoneComparison.eval_ofMin]⟩

/-! ### Inner-product monochromatic rectangles and tree lower bounds -/

/-- All rectangles and both colors on the 2-bit cube (`16 * 16 * 2 = 512` cases). -/
example (A B : Finset (Fin 2 → Bool)) (b : Bool) :
    (∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ y = b) → A.card * B.card ≤ 4 := by
  revert A B b
  decide

example : ¬ ∃ b, ∀ x : Fin 1 → Bool, ∀ y : Fin 1 → Bool, x ⬝ᵥ y = b := by
  rintro ⟨b, hb⟩
  have h := card_mul_le_two_pow_of_dotProduct_eq
    (Finset.univ : Finset (Fin 1 → Bool)) Finset.univ b (fun x _ y _ => hb x y)
  revert h
  decide

private def bitAndQuery (i : Fin 2) :
    SeparableComparison (Fin 2 → Bool) (Fin 2 → Bool) :=
  ⟨fun x => (x i).toNat, fun y => (y i).toNat, 2⟩

private def twoBitTree :
    DecisionTree (SeparableComparison (Fin 2 → Bool) (Fin 2 → Bool)) Bool :=
  .node (bitAndQuery 0) (.node (bitAndQuery 1) (.leaf false) (.leaf true))
    (.node (bitAndQuery 1) (.leaf true) (.leaf false))

private theorem twoBitTree_computes (x y : Fin 2 → Bool) :
    twoBitTree.eval (fun q => q.eval x y) = x ⬝ᵥ y := by
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hy0 : y 0 <;> cases hy1 : y 1 <;>
    norm_num [twoBitTree, bitAndQuery, DecisionTree.eval, SeparableComparison.eval,
      dotProduct, Fin.sum_univ_two, Bool.mul_eq_and, Bool.add_eq_xor, hx0, hx1, hy0, hy1]

example :
    twoBitTree.depth = 2 ∧ twoBitTree.rank = 2 ∧ twoBitTree.energy = 2 ∧
      4 ≤ twoBitTree.leafCount ^ 2 ∧
      (∀ t : DecisionTree (SeparableComparison (Fin 3 → Bool) (Fin 3 → Bool)) Bool,
        (∀ x y, t.eval (fun q => q.eval x y) = x ⬝ᵥ y) → 3 ≤ t.leafCount) ∧
      (∀ t : DecisionTree (SeparableComparison (Fin 3 → Bool) (Fin 3 → Bool)) Bool,
        t.IsDecisionList → (∀ x y, t.eval (fun q => q.eval x y) = x ⬝ᵥ y) → 2 ≤ t.depth) := by
  refine ⟨rfl, rfl, rfl,
    by simpa using twoBitTree.two_pow_le_leafCount_sq_of_dotProduct twoBitTree_computes,
    fun t ht => ?_, fun t hdl ht => ?_⟩
  · have h : 8 ≤ t.leafCount ^ 2 := by simpa using t.two_pow_le_leafCount_sq_of_dotProduct ht
    nlinarith
  · have h : 8 ≤ (t.depth + 1) ^ 2 := by
      simpa using t.two_pow_le_depth_add_one_sq_of_isDecisionList_dotProduct hdl ht
    nlinarith

private noncomputable def andBiTree :
    DecisionTree (BiMonotoneComparison (Fin 1 → Bool) (Fin 1 → Bool)) Bool :=
  .node (BiMonotoneComparison.ofMin (fun x => (x 0).toNat) (fun y => (y 0).toNat) 1)
    (.leaf false) (.leaf true)

example : 2 ≤ andBiTree.leafCount ^ 2 := by
  have hcomp (x y : Fin 1 → Bool) : andBiTree.eval (fun q => q.eval x y) = x ⬝ᵥ y := by
    cases hx : x 0 <;> cases hy : y 0 <;>
      norm_num [andBiTree, DecisionTree.eval, BiMonotoneComparison.eval_ofMin,
        dotProduct, Bool.mul_eq_and, hx, hy]
  simpa using andBiTree.two_pow_le_leafCount_sq_of_biMonotone_dotProduct hcomp

/-! ### Weighted-threshold transcript trees and linear-query trees -/

section TranscriptTrees

open Finset Cslib.Circuits.Boolean.WeightedThreshold

example : ∃ t : DecisionTree Unit Bool,
    (∀ x : Bool × Bool, t.eval (fun _ => x.1) = x.1) ∧ t.depth ≤ 1 ∧ t.leafCount ≤ 2 := by
  classical
  obtain ⟨t, ht, hd, hl⟩ := DecisionTree.exists_of_observations (univ : Finset (Bool × Bool))
    univ_nonempty (fun x (_ : Unit) => x.1) (fun (_ : Unit) x => x.1) Prod.fst
    (fun _ _ _ _ h => congrFun h ()) (by
      intro S _ _ hne
      obtain ⟨x, hx, y, hy, hxy⟩ := hne
      refine ⟨(), (), fun _ _ => rfl, fun b => ?_⟩
      by_cases hxb : x.1 = b
      · exact ⟨x, mem_filter.mpr ⟨hx, hxb⟩⟩
      · have hyb : y.1 = b := by
          have hxy' : x.1 ≠ y.1 := fun h => hxy (funext fun _ => h)
          cases hxi : x.1 <;> cases hyi : y.1 <;> cases b <;> simp_all
        exact ⟨y, mem_filter.mpr ⟨hy, hyb⟩⟩)
  exact ⟨t, fun x => ht x (mem_univ _), hd,
    hl.trans ((card_le_card (subset_univ _)).trans_eq (by decide))⟩

private def nullary : Program signature 0 1 :=
  Program.empty.gate ⟨⟨0, Fin.elim0, 0⟩, Fin.elim0⟩

private def cancelled : Program signature 1 1 :=
  Program.empty.gate ⟨⟨2, ![1, -1], 0⟩, fun _ => .input 0⟩

private def readOnce : Program signature 1 1 :=
  Program.empty.gate ⟨⟨1, fun _ => 1, 1⟩, fun _ => .input 0⟩

private def readTwice : Program signature 1 2 :=
  readOnce.gate ⟨⟨1, fun _ => 1, 1⟩, fun _ => .input 0⟩

private theorem readTwice_eval (x : Fin 1 → Bool) :
    readTwice.eval interpretation x = fun _ => x 0 := by
  funext gate
  fin_cases gate
  · change (readOnce.gate _).eval interpretation x (Fin.last 0).castSucc = x 0
    rw [Program.eval_gate_castSucc]
    change (Program.empty.gate _).eval interpretation x (Fin.last 0) = x 0
    rw [Program.eval_gate_last]
    cases hx : x 0 <;>
      dsimp only [Line.eval, interpretation, Function.comp_apply, Wire.elim] <;> norm_num [hx]
  · change (readOnce.gate _).eval interpretation x (Fin.last 1) = x 0
    rw [Program.eval_gate_last]
    cases hx : x 0 <;>
      dsimp only [Line.eval, interpretation, Function.comp_apply, Wire.elim] <;> norm_num [hx]

/-- Nullary gate and cancelled repeated wire both yield depth-zero trees; two identical input
gates have `2` input gates yet only `2` leaves, and free inputs cannot get a zero-depth tree. -/
example :
    (∃ t : DecisionTree (Line signature 0 0) Bool,
      (∀ x, t.eval (fun q => q.eval interpretation x Fin.elim0) = true) ∧
        t.depth = 0 ∧ t.leafCount = 1) ∧
    (∃ t : DecisionTree (SeparableComparison (Fin 1 → Bool) (Fin 0 → Bool)) Bool,
      (∀ x y, t.eval (fun q => q.eval x y) = true) ∧ t.depth = 0) ∧
    (∃ t : DecisionTree (Line signature 1 0) Bool,
      (∀ x, t.eval (fun q => q.eval interpretation x Fin.elim0) = x 0) ∧
        t.depth ≤ 2 ∧ t.leafCount ≤ 2) ∧
    (¬ ∃ t : DecisionTree (Line signature 1 0) Bool,
      t.depth ≤ (inputGates (Program.empty : Program signature 1 0)).card ∧
        ∀ x, t.eval (fun q => q.eval interpretation x Fin.elim0) = x 0) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨t, ht, hd, hl⟩ := exists_linear_transcript_tree nullary
      (fun x => nullary.eval interpretation x 0)
      (fun _ _ h => congrFun (eval_eq_of_transcript_eq nullary h) 0)
    have hg : inputGates nullary = ∅ := by ext i; simp
    refine ⟨t, fun x => ?_, Nat.eq_zero_of_le_zero (by simpa only [hg, card_empty] using hd),
      Nat.le_antisymm (hl.trans (card_image_le.trans (by decide))) t.leafCount_pos⟩
    rw [ht]
    change (Program.empty.gate _).eval interpretation x (Fin.last 0) = true
    rw [Program.eval_gate_last]
    norm_num [Line.eval, interpretation]
  · have hg : inputGates cancelled = ∅ := by
      ext gate
      simp only [mem_inputGates, Finset.notMem_empty, iff_false, not_exists]
      intro i
      fin_cases gate; fin_cases i
      change ¬lineWeight (⟨⟨2, ![1, -1], 0⟩, fun _ => .input 0⟩ : Line signature 1 1)
        (.input 0) ≠ 0
      dsimp only [lineWeight]
      norm_num [Fin.sum_univ_two]
    obtain ⟨t, ht, hd, _⟩ := exists_gate_readout_tree cancelled
      (finSumFinEquiv : Fin 1 ⊕ Fin 0 ≃ Fin 1).symm (fun z => z 0)
    refine ⟨t, fun x y => ?_, Nat.eq_zero_of_le_zero (by simpa only [hg, card_empty] using hd)⟩
    rw [ht]
    change (Program.empty.gate _).eval interpretation _ (Fin.last 0) = true
    rw [Program.eval_gate_last]
    dsimp only [Line.eval, interpretation, Function.comp_apply, Wire.elim]
    simp [Fin.sum_univ_two]
  · have htr : (univ.image (transcript readTwice)).card ≤ 2 := by
      calc (univ.image (transcript readTwice)).card
          ≤ (univ.image (fun b : Bool => fun _ : inputGates readTwice => b)).card :=
            card_le_card fun z hz => by
              obtain ⟨x, _, rfl⟩ := mem_image.mp hz
              exact mem_image.mpr ⟨x 0, mem_univ _, (congrArg
                (fun z : Fin 2 → Bool => fun i : inputGates readTwice => z i)
                (readTwice_eval x)).symm⟩
        _ ≤ 2 := card_image_le.trans (by decide)
    obtain ⟨t, ht, hd, hl⟩ := exists_linear_transcript_tree readTwice
      (fun x => readTwice.eval interpretation x 1)
      (fun _ _ h => congrFun (eval_eq_of_transcript_eq readTwice h) 1)
    exact ⟨t, fun x => by rw [ht, readTwice_eval], hd.trans (card_le_card (subset_univ _)),
      hl.trans htr⟩
  · rintro ⟨t, hd, ht⟩
    have hg : inputGates (Program.empty : Program signature 1 0) = ∅ :=
      Finset.eq_empty_of_forall_notMem (fun i => Fin.elim0 i)
    have hd' : t.depth = 0 := Nat.eq_zero_of_le_zero (by simpa only [hg, card_empty] using hd)
    cases t with
    | leaf b =>
      exact Bool.false_ne_true ((ht fun _ => false).symm.trans (ht fun _ => true))
    | node q left right => simp [DecisionTree.depth] at hd'

end TranscriptTrees

end CslibFrontierTests.ThresholdRectangles
