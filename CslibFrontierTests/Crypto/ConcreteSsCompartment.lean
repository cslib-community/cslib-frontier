/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Crypto.Protocols.SecretSharing.CompartmentConcrete
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import Mathlib.Algebra.Field.ZMod

set_option linter.privateModule false

/-!
# Concrete Finite-Resource Tests for Shamir Compartment Secret Sharing

Exercises the computable reconstruction operators, key-sampling query/cost bounds and PMF weights,
concrete `Game.IndistinguishableWithin` and `Game.SuccWithin` theorems over genuine resource
classes, sharp threshold-by-1 breaks, and `m = 0`, `m = 1`, `t = 0`, and deterministic `PMF.pure 0`
boundary separations from `CslibFrontier.Crypto.Protocols.SecretSharing.CompartmentConcrete` over
`ZMod 5` and `ZMod 7`.
-/

namespace Cslib.Crypto.Protocols.SecretSharing.Compartment.ConcreteTests

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### Fixtures over `ZMod 5` (`m = 2`, asymmetric `[3, 4]`, thresholds `[1, 2]`) and `ZMod 7` -/

private abbrev sizes5 : Fin 2 → ℕ := ![3, 4]

private instance (j : Fin 2) : NeZero (sizes5 j) :=
  ⟨by fin_cases j <;> decide⟩

private abbrev comp5 : ∀ j : Fin 2, Shamir.Params (ZMod 5) (Fin (sizes5 j))
  | 0 =>
    { threshold := 1
      threshold_lt_card := by decide
      point := fun i => ((i.val + 1 : ℕ) : ZMod 5)
      point_injective := by decide
      point_nonzero := by decide }
  | 1 =>
    { threshold := 2
      threshold_lt_card := by decide
      point := fun i => ((i.val + 1 : ℕ) : ZMod 5)
      point_injective := by decide
      point_nonzero := by decide }

private abbrev keyDisj5 : DisjKey (ZMod 5) sizes5 comp5
  | 0 => ![1]
  | 1 => ![3, 4]

private abbrev keyConj5 : ConjKey (ZMod 5) sizes5 comp5 where
  outer := ![2]
  inner := keyDisj5

private abbrev authConj5 : Finset (Member sizes5) :=
  {⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 2⟩}

private abbrev starvedConj5T : Finset (Member sizes5) :=
  {⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 2⟩}

private abbrev fullLeakConj5 : Finset (Member sizes5) :=
  {⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 2⟩, ⟨1, 3⟩}

private abbrev authConj5Insert : Finset (Member sizes5) :=
  insert ⟨0, 1⟩ starvedConj5T

private abbrev unauthDisj5 : Finset (Member sizes5) :=
  {⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩}

private abbrev authDisj5Insert : Finset (Member sizes5) :=
  insert ⟨1, 2⟩ unauthDisj5

private abbrev conjShares5 (p : Member sizes5) : ZMod 5 :=
  match p.comp.val, p.idx.val with
  | 0, 0 => 3
  | 0, 1 => 4
  | 1, 0 => 4
  | 1, 1 => 4
  | 1, 2 => 2
  | _, _ => 0

private abbrev disjShares5 (p : Member sizes5) : ZMod 5 :=
  match p.comp.val, p.idx.val with
  | 0, 0 => 4
  | 1, 0 => 0
  | 1, 1 => 0
  | 1, 2 => 3
  | _, _ => 0

private theorem authConj5_authorized :
    (conjAccess sizes5 comp5).authorized authConj5 := by
  intro j
  fin_cases j <;> decide

private theorem authDisj5Insert_authorized :
    (disjAccess sizes5 comp5).authorized authDisj5Insert := by
  refine ⟨1, by decide⟩

private theorem unauthDisj5_unauthorized :
    ¬ (disjAccess sizes5 comp5).authorized unauthDisj5 := by
  intro ⟨j, hj⟩
  fin_cases j <;> revert hj <;> decide

private abbrev sizes7 : Fin 3 → ℕ := ![2, 4, 3]

private instance (j : Fin 3) : NeZero (sizes7 j) :=
  ⟨by fin_cases j <;> decide⟩

private abbrev comp7 : ∀ j : Fin 3, Shamir.Params (ZMod 7) (Fin (sizes7 j))
  | 0 =>
    { threshold := 0
      threshold_lt_card := by decide
      point := fun i => ((i.val + 1 : ℕ) : ZMod 7)
      point_injective := by decide
      point_nonzero := by decide }
  | 1 =>
    { threshold := 2
      threshold_lt_card := by decide
      point := fun i => ((i.val + 1 : ℕ) : ZMod 7)
      point_injective := by decide
      point_nonzero := by decide }
  | 2 =>
    { threshold := 1
      threshold_lt_card := by decide
      point := fun i => ((i.val + 1 : ℕ) : ZMod 7)
      point_injective := by decide
      point_nonzero := by decide }

private abbrev unauthDisj7 : Finset (Member sizes7) :=
  {⟨1, 0⟩, ⟨1, 1⟩, ⟨2, 0⟩}

private abbrev authDisj7Insert : Finset (Member sizes7) :=
  insert ⟨1, 2⟩ unauthDisj7

private abbrev emptySizes : Fin 0 → ℕ := Fin.elim0

private abbrev emptyComp5 : ∀ j : Fin 0, Shamir.Params (ZMod 5) (Fin (emptySizes j)) :=
  fun j => j.elim0

private abbrev oneSizes : Fin 1 → ℕ := ![4]

private instance (j : Fin 1) : NeZero (oneSizes j) :=
  ⟨by fin_cases j; decide⟩

private abbrev oneComp5 : ∀ j : Fin 1, Shamir.Params (ZMod 5) (Fin (oneSizes j))
  | 0 =>
    { threshold := 2
      threshold_lt_card := by decide
      point := fun i => ((i.val + 1 : ℕ) : ZMod 5)
      point_injective := by decide
      point_nonzero := by decide }

private abbrev oneKey5 : ConjKey (ZMod 5) oneSizes oneComp5 where
  outer := Fin.elim0
  inner | 0 => ![(1 : ZMod 5), 2]

private abbrev detViewWithin {View : ℕ → Type*} :
    ℕ → Unit → ((κ : ℕ) → View κ → Game) → Prop :=
  fun k _ D => ∀ v, ∃ b, D k v = PMF.pure b

private abbrev queryPredictWithin {I : ℕ → Type*} {F : ℕ → Type} :
    ℕ → ℕ → ((κ : ℕ) → I κ → ProbComp (F κ)) → Prop :=
  fun k q A => ∀ v, (A k v).IsQueryBounded q

private abbrev querySecretWithin {F : ℕ → Type} :
    ℕ → ℕ → ((κ : ℕ) → ProbComp (F κ)) → Prop :=
  fun k q A => (A k).IsQueryBounded q

/-! ### 1. Computable Lagrange reconstruction verified directly by `decide` -/

private lemma sliceProd_eq {F ι : Type*} [Field F] [DecidableEq ι]
    (s : Finset ι) (x : ι → F) (i : s) :
    (∏ k ∈ Finset.univ.erase i, (0 - x k.val) / (x i.val - x k.val)) =
      ∏ k ∈ s.erase i.val, (0 - x k) / (x i.val - x k) := by
  have himg : (Finset.univ.erase i).image Subtype.val = s.erase i.val := by
    ext y
    constructor
    · intro hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_erase] at hk ⊢
      exact ⟨fun h => hk.1 (Subtype.ext h), k.property⟩
    · intro hy
      rw [Finset.mem_erase] at hy
      refine Finset.mem_image.mpr ⟨⟨y, hy.2⟩, ?_, rfl⟩
      rw [Finset.mem_erase]
      exact ⟨fun h => hy.1 (congrArg Subtype.val h), Finset.mem_univ _⟩
  rw [← himg, Finset.prod_image fun a _ b _ h => Subtype.ext h]

private lemma fin4_erase_zero :
    ({1, 2} : Finset (Fin (sizes5 1))).erase 0 = {1, 2} :=
  Finset.erase_eq_self.mpr (by decide)

private lemma fin4_erase_one :
    ({0, 1, 2} : Finset (Fin (sizes5 1))).erase 1 = {0, 2} := by
  rw [Finset.erase_insert_of_ne (by decide), Finset.erase_insert (by decide)]

private lemma fin4_erase_two :
    ({0, 1, 2} : Finset (Fin (sizes5 1))).erase 2 = {0, 1} := by
  rw [Finset.erase_insert_of_ne (by decide), Finset.erase_insert_of_ne (by decide),
    Finset.erase_singleton]
  rfl

example :
    computableConjReconstruct comp5 authConj5 (fun p => conjShares5 p.val) = (4 : ZMod 5) ∧
      conjReconstruct comp5 authConj5 (fun p => conjShares5 p.val) = (4 : ZMod 5) ∧
      conjReconstructTest (fun _ => comp5) (fun _ => authConj5) (fun _ => (4 : ZMod 5)) 0
        (fun p => conjShares5 p.val) = pure true ∧
      conjReconstructTest (fun _ => comp5) (fun _ => authConj5) (fun _ => (2 : ZMod 5)) 0
        (fun p => conjShares5 p.val) = pure false := by
  have hs0 : compSlice authConj5 0 = {0, 1} := by decide
  have hs1 : compSlice authConj5 1 = {0, 1, 2} := by decide
  have e10 : ({1} : Finset (Fin (sizes5 0))).erase 0 = {1} :=
    Finset.erase_eq_self.mpr (by decide)
  have e01 : ({0, 1} : Finset (Fin (sizes5 0))).erase 1 = {0} := by
    rw [Finset.erase_insert_of_ne (by decide), Finset.erase_singleton]
    rfl
  have hconj :
      computableConjReconstruct comp5 authConj5 (fun p => conjShares5 p.val) = (4 : ZMod 5) := by
    rw [computableConjReconstruct, Fin.sum_univ_two]
    simp_rw [sliceProd_eq _ (comp5 _).point]
    rw [Finset.sum_coe_sort (compSlice authConj5 0)
        (fun i => conjShares5 ⟨0, i⟩ * ∏ k ∈ (compSlice authConj5 0).erase i,
          (0 - (comp5 0).point k) / ((comp5 0).point i - (comp5 0).point k)),
      Finset.sum_coe_sort (compSlice authConj5 1)
        (fun i => conjShares5 ⟨1, i⟩ * ∏ k ∈ (compSlice authConj5 1).erase i,
          (0 - (comp5 1).point k) / ((comp5 1).point i - (comp5 1).point k)),
      hs0, hs1]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.isValue, Fin.reduceEq, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Finset.erase_insert_eq_erase]
    rw [e10, e01, fin4_erase_zero, fin4_erase_one, fin4_erase_two]
    simp only [Finset.mem_singleton, Fin.isValue, Fin.reduceEq, not_false_eq_true,
      Finset.prod_insert, Finset.prod_singleton]
    have h2 : (2 : ZMod 5)⁻¹ = 3 := inv_eq_of_mul_eq_one_right (by decide)
    norm_num [comp5, conjShares5, sizes5]
    simp only [div_eq_mul_inv, h2]
    decide
  refine ⟨hconj, (computableConjReconstruct_eq comp5 authConj5 _).symm.trans hconj, ?_, ?_⟩ <;>
    · simp only [conjReconstructTest, accessSchemeReconstructDistinguisher, hconj]
      exact congrArg pure (by decide)

example :
    computableDisjReconstruct comp5 authDisj5Insert (fun p => disjShares5 p.val) = (3 : ZMod 5) ∧
      disjReconstructTest (fun _ => comp5) (fun _ => authDisj5Insert) (fun _ => (3 : ZMod 5)) 0
        (fun p => disjShares5 p.val) = pure true ∧
      disjReconstructTest (fun _ => comp5) (fun _ => authDisj5Insert) (fun _ => (1 : ZMod 5)) 0
        (fun p => disjShares5 p.val) = pure false := by
  have hd0 : compSlice authDisj5Insert 0 = {0} := by decide
  have hd1 : compSlice authDisj5Insert 1 = {0, 1, 2} := by decide
  have hcard0 : (compSlice authDisj5Insert 0).card = 1 := by rw [hd0]; decide
  have hcard1 : (compSlice authDisj5Insert 1).card = 3 := by rw [hd1]; decide
  have h0 : decide ((comp5 0).threshold + 1 ≤ (compSlice authDisj5Insert 0).card) = false := by
    rw [hcard0]; decide
  have h1 : decide ((comp5 1).threshold + 1 ≤ (compSlice authDisj5Insert 1).card) = true := by
    rw [hcard1]; decide
  have hfind :
      (List.finRange 2).find?
        (fun j => decide ((comp5 j).threshold + 1 ≤ (compSlice authDisj5Insert j).card)) =
        some 1 := by
    rw [show List.finRange 2 = [0, 1] from rfl, List.find?_cons, h0, List.find?_cons, h1]
  have hdisj :
      computableDisjReconstruct comp5 authDisj5Insert (fun p => disjShares5 p.val) =
        (3 : ZMod 5) := by
    rw [computableDisjReconstruct, hfind]
    dsimp only
    simp_rw [sliceProd_eq _ (comp5 _).point]
    rw [Finset.sum_coe_sort (compSlice authDisj5Insert 1)
        (fun i => disjShares5 ⟨1, i⟩ * ∏ k ∈ (compSlice authDisj5Insert 1).erase i,
          (0 - (comp5 1).point k) / ((comp5 1).point i - (comp5 1).point k)),
      hd1]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.isValue, Fin.reduceEq, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Finset.erase_insert_eq_erase]
    rw [fin4_erase_zero, fin4_erase_one, fin4_erase_two]
    simp only [Finset.mem_singleton, Fin.isValue, Fin.reduceEq, not_false_eq_true,
      Finset.prod_insert, Finset.prod_singleton]
    have h2 : (2 : ZMod 5)⁻¹ = 3 := inv_eq_of_mul_eq_one_right (by decide)
    norm_num [comp5, disjShares5, sizes5]
    simp only [div_eq_mul_inv, h2]
    decide
  refine ⟨hdisj, ?_, ?_⟩ <;>
    · simp only [disjReconstructTest, accessSchemeReconstructDistinguisher, hdisj]
      exact congrArg pure (by decide)

example :
    (conjReconstructTest (fun _ => comp5) (fun _ => authConj5) (fun _ => (4 : ZMod 5)) 0
        (fun p => conjShare comp5 keyConj5 4 p.val)).eval = PMF.pure true ∧
      (disjReconstructTest (fun _ => comp5) (fun _ => authDisj5Insert) (fun _ => (3 : ZMod 5)) 0
        (fun p => disjShare comp5 keyDisj5 3 p.val)).eval = PMF.pure true := by
  simp [conjReconstructTest, disjReconstructTest, accessSchemeReconstructDistinguisher,
    computableConjReconstruct_conjShare comp5 keyConj5 4 authConj5_authorized,
    computableDisjReconstruct_disjShare comp5 keyDisj5 3 authDisj5Insert_authorized]

/-! ### 2. Probabilistic key samplers, PMF weights, and query/cost bounds -/

example :
    (ProbComp.eval (sampleShamirRandomness (comp5 1))) (keyDisj5 1) = (25 : ℝ≥0∞)⁻¹ ∧
      (sampleShamirRandomness (comp5 1)).IsCostBounded (fun n => n + 1) 10 ∧
      (sampleShamirRandomness (comp5 1)).IsQueryBounded 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [eval_sampleShamirRandomness, PMF.uniformOfFintype_apply]
    simp [Shamir.Randomness, comp5, ZMod.card]
  · simpa [comp5] using isCostBounded_sampleShamirRandomness (comp5 1) (fun n => n + 1)
  · simpa [comp5] using isQueryBounded_sampleShamirRandomness (comp5 1)

example :
    (ProbComp.eval (sampleDisjKey comp5)) keyDisj5 = (125 : ℝ≥0∞)⁻¹ ∧
      (sampleDisjKey comp5).IsCostBounded (fun n => n + 1) 15 ∧
      (sampleDisjKey comp5).IsQueryBounded 3 ∧
      (sampleDisjKey comp7).IsQueryBounded 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eval_sampleDisjKey, PMF.uniformOfFintype_apply, Fintype.card_pi]
    simp [Shamir.Randomness, comp5, Fin.prod_univ_two, ZMod.card]
  · simpa [comp5, Fin.sum_univ_two] using isCostBounded_sampleDisjKey comp5 (fun n => n + 1)
  · simpa [comp5, Fin.sum_univ_two] using isQueryBounded_sampleDisjKey comp5
  · simpa [comp7, Fin.sum_univ_three] using isQueryBounded_sampleDisjKey comp7

example :
    (ProbComp.eval (sampleConjKey comp5)) keyConj5 = (625 : ℝ≥0∞)⁻¹ ∧
      (sampleConjKey comp5).IsCostBounded (fun n => n + 1) 20 ∧
      (sampleConjKey comp5).IsQueryBounded 4 ∧
      (sampleConjKey comp7).IsQueryBounded 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eval_sampleConjKey, PMF.uniformOfFintype_apply]
    have hcard : Fintype.card (ConjKey (ZMod 5) sizes5 comp5) = 625 := by
      have heq :
          Fintype.card (ConjKey (ZMod 5) sizes5 comp5) =
            Fintype.card ((Fin (2 - 1) → ZMod 5) × DisjKey (ZMod 5) sizes5 comp5) :=
        Fintype.card_congr
          { toFun := fun k => (k.outer, k.inner)
            invFun := fun p => ⟨p.1, p.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [heq, Fintype.card_prod, Fintype.card_fun, Fintype.card_pi]
      simp [Shamir.Randomness, comp5, Fin.prod_univ_two, ZMod.card]
    rw [hcard]
    norm_num
  · simpa [comp5, Fin.sum_univ_two] using isCostBounded_sampleConjKey comp5 (fun n => n + 1)
  · simpa [comp5, Fin.sum_univ_two] using isQueryBounded_sampleConjKey comp5
  · simpa [comp7, Fin.sum_univ_three] using isQueryBounded_sampleConjKey comp7

/-! ### 3. Concrete privacy, ideal-view simulation, prediction, and reconstruction correctness -/

example :
    let D : (κ : ℕ) → ((i : fullLeakConj5) → ZMod 5) → Game := fun k v =>
      (conjReconstructTest (fun _ => comp5) (fun _ => fullLeakConj5) (fun _ => 4) k v).eval
    Game.IndistinguishableWithin
      (accessSchemeViewGame (fun _ => conjAccessScheme comp5)
        (fun _ => PMF.uniformOfFintype _) (fun _ => fullLeakConj5) (fun _ => 1) (fun _ => 4)
        false)
      (accessSchemeViewGame (fun _ => conjAccessScheme comp5)
        (fun _ => PMF.uniformOfFintype _) (fun _ => fullLeakConj5) (fun _ => 1) (fun _ => 4)
        true)
      detViewWithin (fun _ _ => 0) ∧
    Game.advantage
      (accessSchemeViewGame (fun _ => conjAccessScheme comp5)
        (fun _ => PMF.uniformOfFintype _) (fun _ => fullLeakConj5) (fun _ => 1) (fun _ => 4)
        false D 0)
      (accessSchemeViewGame (fun _ => conjAccessScheme comp5)
        (fun _ => PMF.uniformOfFintype _) (fun _ => fullLeakConj5) (fun _ => 1) (fun _ => 4)
        true D 0) = 0 := by
  intro D
  have hind := conjFullOtherLeak_indistinguishableWithin (fun _ => comp5)
    (fun _ => PMF.uniformOfFintype _)
    (fun _ => SourceClass.uniformOfFintype_mem_translationInvariant _)
    (fun _ => fullLeakConj5) (fun _ => 0) (fun _ => by decide)
    (fun _ => 1) (fun _ => 4) detViewWithin
  exact ⟨hind, le_antisymm (hind 0 () D fun _ => ⟨_, rfl⟩) bot_le⟩

example :
    let D : (κ : ℕ) → ((i : unauthDisj5) → ZMod 5) → Game :=
      fun k v => (disjReconstructTest (fun _ => comp5) (fun _ => unauthDisj5) (fun _ => 4) k v).eval
    Game.IndistinguishableWithin
      (accessSchemeViewGame (fun _ => disjUniformAccessScheme comp5)
        (fun _ => PMF.uniformOfFintype _) (fun _ => unauthDisj5)
        (fun _ => 1) (fun _ => 4) true)
      (disjIdealViewGame (F := fun _ => ZMod 5) (fun _ => unauthDisj5))
      detViewWithin (fun _ _ => 0) ∧
    Game.advantage
      (accessSchemeViewGame (fun _ => disjUniformAccessScheme comp5)
        (fun _ => PMF.uniformOfFintype _) (fun _ => unauthDisj5)
        (fun _ => 1) (fun _ => 4) true D 0)
      (disjIdealViewGame (F := fun _ => ZMod 5) (fun _ => unauthDisj5) D 0) = 0 := by
  intro D
  have hind := disjUniform_indistinguishableWithin_ideal (fun _ => comp5) (fun _ => unauthDisj5)
    (fun _ => unauthDisj5_unauthorized) (fun _ => 1) (fun _ => 4) true detViewWithin
  exact ⟨hind, le_antisymm (hind 0 () D fun _ => ⟨_, rfl⟩) bot_le⟩

example :
    let A : (κ : ℕ) → ((i : fullLeakConj5) → ZMod 5) → ProbComp (ZMod 5) :=
      fun _ v => pure (computableConjReconstruct comp5 fullLeakConj5 v)
    Game.SuccWithin
      (compartmentPredictGame (fun _ => conjAccessScheme comp5)
        (fun _ => PMF.uniformOfFintype _) (fun _ => fullLeakConj5))
      queryPredictWithin (fun _ _ => (5 : ℝ≥0)⁻¹) ∧
    Game.succProbability
      (compartmentPredictGame (fun _ => conjAccessScheme comp5)
        (fun _ => PMF.uniformOfFintype _) (fun _ => fullLeakConj5) A 0) ≤ (5 : ℝ≥0)⁻¹ := by
  intro A
  have hsucc :
      Game.SuccWithin
        (compartmentPredictGame (fun _ => conjAccessScheme comp5)
          (fun _ => PMF.uniformOfFintype _) (fun _ => fullLeakConj5))
        queryPredictWithin (fun _ _ => (5 : ℝ≥0)⁻¹) := by
    simpa [ZMod.card] using conjPredict_succWithin (fun _ => comp5)
      (fun _ => PMF.uniformOfFintype _)
      (fun _ => SourceClass.uniformOfFintype_mem_translationInvariant _)
      (fun _ => fullLeakConj5) (fun _ => 0) (fun _ => by decide) queryPredictWithin
  exact ⟨hsucc, hsucc 0 0 A fun _ => OracleComp.IsCostBounded.pure _ 0⟩

example :
    let A : (κ : ℕ) → ((i : unauthDisj7) → ZMod 7) → ProbComp (ZMod 7) :=
      fun _ v => pure (computableDisjReconstruct comp7 unauthDisj7 v)
    Game.SuccWithin
      (compartmentPredictGame (fun _ => disjAccessScheme comp7)
        (fun _ => PMF.uniformOfFintype _) (fun _ => unauthDisj7))
      queryPredictWithin (fun _ _ => (7 : ℝ≥0)⁻¹) ∧
    Game.succProbability
      (compartmentPredictGame (fun _ => disjAccessScheme comp7)
        (fun _ => PMF.uniformOfFintype _) (fun _ => unauthDisj7) A 0) ≤ (7 : ℝ≥0)⁻¹ := by
  intro A
  have hsucc :
      Game.SuccWithin
        (compartmentPredictGame (fun _ => disjAccessScheme comp7)
          (fun _ => PMF.uniformOfFintype _) (fun _ => unauthDisj7))
        queryPredictWithin (fun _ _ => (7 : ℝ≥0)⁻¹) := by
    simpa [ZMod.card] using disjPredict_succWithin (fun _ => comp7)
      (fun _ => PMF.uniformOfFintype _)
      (fun _ => SourceClass.uniformOfFintype_mem_translationInvariant _)
      (fun _ => unauthDisj7)
      (fun _ ⟨j, hj⟩ => by fin_cases j <;> revert hj <;> decide) queryPredictWithin
  exact ⟨hsucc, hsucc 0 0 A fun _ => OracleComp.IsCostBounded.pure _ 0⟩

example :
    let A : (κ : ℕ) → ProbComp (ZMod 5) := fun _ => ProbComp.uniform (ZMod 5)
    Game.SuccWithin
      (compartmentReconstructFailGame (fun _ => PMF.uniformOfFintype (ConjKey _ sizes5 comp5))
        (fun _ => authConj5) (fun _ => conjShare comp5)
        (fun _ => computableConjReconstruct comp5 authConj5))
      querySecretWithin (fun _ _ => 0) ∧
    Game.succProbability
      (compartmentReconstructFailGame (fun _ => PMF.uniformOfFintype (ConjKey _ sizes5 comp5))
        (fun _ => authConj5) (fun _ => conjShare comp5)
        (fun _ => computableConjReconstruct comp5 authConj5) A 0) = 0 := by
  intro A
  have hsucc := conjReconstructFail_succWithin (fun _ => comp5) (fun _ => PMF.uniformOfFintype _)
    (fun _ => authConj5) (fun _ => authConj5_authorized) querySecretWithin
  have hq : querySecretWithin 0 1 A := ProbComp.isQueryBounded_uniform (ZMod 5)
  exact ⟨hsucc, le_antisymm (hsucc 0 1 A hq) bot_le⟩

example :
    let A : (κ : ℕ) → ProbComp (ZMod 5) := fun _ => ProbComp.uniform (ZMod 5)
    Game.SuccWithin
      (compartmentReconstructFailGame (fun _ => PMF.uniformOfFintype (DisjKey _ sizes5 comp5))
        (fun _ => authDisj5Insert) (fun _ => disjShare comp5)
        (fun _ => computableDisjReconstruct comp5 authDisj5Insert))
      querySecretWithin (fun _ _ => 0) ∧
    Game.succProbability
      (compartmentReconstructFailGame (fun _ => PMF.uniformOfFintype (DisjKey _ sizes5 comp5))
        (fun _ => authDisj5Insert) (fun _ => disjShare comp5)
        (fun _ => computableDisjReconstruct comp5 authDisj5Insert) A 0) = 0 := by
  intro A
  have hsucc := disjReconstructFail_succWithin (fun _ => comp5) (fun _ => PMF.uniformOfFintype _)
    (fun _ => authDisj5Insert) (fun _ => authDisj5Insert_authorized) querySecretWithin
  have hq : querySecretWithin 0 1 A := ProbComp.isQueryBounded_uniform (ZMod 5)
  exact ⟨hsucc, le_antisymm (hsucc 0 1 A hq) bot_le⟩

/-! ### 4. Sharp threshold-by-1 separations and `Game.*.not_of_lt` refutations -/

example :
    Game.advantage
      (accessSchemeViewGame (fun _ => conjAccessScheme comp5)
        (fun _ => PMF.uniformOfFintype _) (fun _ => authConj5Insert)
        (fun _ => 1) (fun _ => 4) false
        (fun k v => (conjReconstructTest (fun _ => comp5) (fun _ => authConj5Insert)
          (fun _ => 4) k v).eval) 0)
      (accessSchemeViewGame (fun _ => conjAccessScheme comp5)
        (fun _ => PMF.uniformOfFintype _) (fun _ => authConj5Insert)
        (fun _ => 1) (fun _ => 4) true
        (fun k v => (conjReconstructTest (fun _ => comp5) (fun _ => authConj5Insert)
          (fun _ => 4) k v).eval) 0) = 1 ∧
    ¬ Game.IndistinguishableWithin
      (accessSchemeViewGame (fun _ => conjAccessScheme comp5)
        (fun _ => PMF.uniformOfFintype _) (fun _ => authConj5Insert)
        (fun _ => 1) (fun _ => 4) false)
      (accessSchemeViewGame (fun _ => conjAccessScheme comp5)
        (fun _ => PMF.uniformOfFintype _) (fun _ => authConj5Insert)
        (fun _ => 1) (fun _ => 4) true)
      detViewWithin (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hadv := advantage_conjViewGame_insertOne (fun _ => comp5) (fun _ => PMF.uniformOfFintype _)
    (fun _ => authConj5Insert) (κ := 0) starvedConj5T 0 1 rfl
    (fun j hj => match j, hj with
      | 0, hj => absurd rfl hj
      | 1, _ => by decide)
    (by decide) (by decide) (fun _ => 1) (fun _ => 4) (by decide)
  refine ⟨hadv, Game.IndistinguishableWithin.not_of_lt 0 ()
    (fun k v => (conjReconstructTest (fun _ => comp5) (fun _ => authConj5Insert)
      (fun _ => 4) k v).eval)
    (fun _ => ⟨_, rfl⟩) ?_⟩
  rw [hadv]
  norm_num

example :
    Game.advantage
      (accessSchemeViewGame (fun _ => disjAccessScheme comp5)
        (fun _ => PMF.uniformOfFintype _) (fun _ => authDisj5Insert)
        (fun _ => 1) (fun _ => 4) false
        (fun k v => (disjReconstructTest (fun _ => comp5) (fun _ => authDisj5Insert)
          (fun _ => 4) k v).eval) 0)
      (accessSchemeViewGame (fun _ => disjAccessScheme comp5)
        (fun _ => PMF.uniformOfFintype _) (fun _ => authDisj5Insert)
        (fun _ => 1) (fun _ => 4) true
        (fun k v => (disjReconstructTest (fun _ => comp5) (fun _ => authDisj5Insert)
          (fun _ => 4) k v).eval) 0) = 1 ∧
    ¬ Game.IndistinguishableWithin
      (accessSchemeViewGame (fun _ => disjAccessScheme comp5)
        (fun _ => PMF.uniformOfFintype _) (fun _ => authDisj5Insert)
        (fun _ => 1) (fun _ => 4) false)
      (accessSchemeViewGame (fun _ => disjAccessScheme comp5)
        (fun _ => PMF.uniformOfFintype _) (fun _ => authDisj5Insert)
        (fun _ => 1) (fun _ => 4) true)
      detViewWithin (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hadv := advantage_disjReconstructTest (fun _ => comp5) (fun _ => PMF.uniformOfFintype _)
    (fun _ => authDisj5Insert) (κ := 0) authDisj5Insert_authorized (fun _ => 1) (fun _ => 4)
    (by decide)
  refine ⟨hadv, Game.IndistinguishableWithin.not_of_lt 0 ()
    (fun k v => (disjReconstructTest (fun _ => comp5) (fun _ => authDisj5Insert)
      (fun _ => 4) k v).eval)
    (fun _ => ⟨_, rfl⟩) ?_⟩
  rw [hadv]
  norm_num

example :
    Game.succProbability
      (compartmentPredictGame (fun _ => conjAccessScheme comp5)
        (fun _ => PMF.uniformOfFintype _) (fun _ => authConj5Insert)
        (fun _ v => pure (computableConjReconstruct comp5 authConj5Insert v)) 0) = 1 ∧
    ¬ Game.SuccWithin
      (compartmentPredictGame (fun _ => conjAccessScheme comp5)
        (fun _ => PMF.uniformOfFintype _) (fun _ => authConj5Insert))
      queryPredictWithin (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hsucc := succProbability_conjPredict_insertOne (fun _ => comp5)
    (fun _ => PMF.uniformOfFintype _) (fun _ => authConj5Insert) 0 starvedConj5T 0 1 rfl
    (fun j hj => match j, hj with
      | 0, hj => absurd rfl hj
      | 1, _ => by decide)
    (by decide) (by decide)
  refine ⟨hsucc, Game.SuccWithin.not_of_lt 0 0
    (fun _ v => pure (computableConjReconstruct comp5 authConj5Insert v))
    (fun _ => OracleComp.IsCostBounded.pure _ 0) ?_⟩
  rw [hsucc]
  norm_num

example :
    Game.succProbability
      (compartmentPredictGame (fun _ => disjAccessScheme comp7)
        (fun _ => PMF.uniformOfFintype _) (fun _ => authDisj7Insert)
        (fun _ v => pure (computableDisjReconstruct comp7 authDisj7Insert v)) 0) = 1 ∧
    ¬ Game.SuccWithin
      (compartmentPredictGame (fun _ => disjAccessScheme comp7)
        (fun _ => PMF.uniformOfFintype _) (fun _ => authDisj7Insert))
      queryPredictWithin (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hsucc := succProbability_disjPredict_insertOne (fun _ => comp7)
    (fun _ => PMF.uniformOfFintype _) (fun _ => authDisj7Insert) 0 unauthDisj7 1 2 rfl
    (by decide) (by decide)
  refine ⟨hsucc, Game.SuccWithin.not_of_lt 0 0
    (fun _ v => pure (computableDisjReconstruct comp7 authDisj7Insert v))
    (fun _ => OracleComp.IsCostBounded.pure _ 0) ?_⟩
  rw [hsucc]
  norm_num

/-! ### 5. Boundary separations (`m = 0`, `m = 1`, `t = 0`, and `PMF.pure 0` keys) -/

example :
    (conjAccess emptySizes emptyComp5).authorized ∅ ∧
      Game.succProbability
        (compartmentReconstructFailGame
          (fun _ => PMF.uniformOfFintype (ConjKey _ emptySizes emptyComp5))
          (fun _ => (∅ : Finset (Member emptySizes))) (fun _ => conjShare emptyComp5)
          (fun _ => computableConjReconstruct emptyComp5 ∅) (fun _ => pure 1) 0) = 1 ∧
      ¬ Game.SuccWithin
        (compartmentReconstructFailGame
          (fun _ => PMF.uniformOfFintype (ConjKey _ emptySizes emptyComp5))
          (fun _ => (∅ : Finset (Member emptySizes))) (fun _ => conjShare emptyComp5)
          (fun _ => computableConjReconstruct emptyComp5 ∅))
        querySecretWithin (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hsucc := succProbability_conjReconstructFail_m_zero (fun _ => emptyComp5)
    (fun _ => PMF.uniformOfFintype _) (fun _ => ∅) 0
  refine ⟨fun j => j.elim0, hsucc, Game.SuccWithin.not_of_lt 0 0 (fun _ => pure 1)
    (OracleComp.IsCostBounded.pure _ 0) ?_⟩
  rw [hsucc]
  norm_num

example :
    let authOne5 : Finset (Member oneSizes) := {⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩}
    computableConjReconstruct oneComp5 authOne5
      (fun p => disjShare oneComp5 oneKey5.inner (3 : ZMod 5) p.val) = (3 : ZMod 5) := by
  intro authOne5
  have heq :
      (fun p : authOne5 => disjShare oneComp5 oneKey5.inner (3 : ZMod 5) p.val) =
        fun p => conjShare oneComp5 oneKey5 (3 : ZMod 5) p.val := by
    funext p
    exact (conjShare_one_eq_disjShare oneComp5 oneKey5 3 p.val).symm
  rw [heq]
  exact computableConjReconstruct_conjShare oneComp5 oneKey5 3 fun j => by
    fin_cases j
    decide

example :
    let I0 : Finset (Member sizes7) := {⟨0, 0⟩}
    let P : ∀ _ : ℕ, PMF (DisjKey (ZMod 7) sizes7 comp7) := fun _ => PMF.uniformOfFintype _
    ¬ (disjAccess sizes7 comp7).authorized ∅ ∧
    (disjAccess sizes7 comp7).authorized I0 ∧
    Game.advantage
      (accessSchemeViewGame (fun _ => disjAccessScheme comp7)
        P (fun _ => I0) (fun _ => 2) (fun _ => 5) false
        (fun k v => (disjReconstructTest (fun _ => comp7) (fun _ => I0) (fun _ => 5) k v).eval)
        0)
      (accessSchemeViewGame (fun _ => disjAccessScheme comp7)
        P (fun _ => I0) (fun _ => 2) (fun _ => 5) true
        (fun k v => (disjReconstructTest (fun _ => comp7) (fun _ => I0) (fun _ => 5) k v).eval)
        0) = 1 := by
  intro I0 P
  refine ⟨fun ⟨j, hj⟩ => by fin_cases j <;> revert hj <;> decide, ⟨0, by decide⟩,
    advantage_disjReconstructTest (fun _ => comp7) P (fun _ => I0) ⟨0, by decide⟩
      (fun _ => 2) (fun _ => 5) (by decide)⟩

example :
    let I : ∀ _ : ℕ, Finset (Member sizes7) := fun _ => {⟨1, 0⟩}
    let rec1 : ∀ _ : ℕ, ((i : I 0) → ZMod 7) → ZMod 7 :=
      fun _ v => v ⟨⟨1, 0⟩, Finset.mem_singleton_self _⟩
    ¬ (disjAccess sizes7 comp7).authorized (I 0) ∧
    Game.advantage
      (accessSchemeViewGame (fun _ => disjAccessScheme comp7)
        (fun _ => PMF.pure 0) I (fun _ => 2) (fun _ => 5) false
        (fun k v => (accessSchemeReconstructDistinguisher (rec1 k) 5 v).eval) 0)
      (accessSchemeViewGame (fun _ => disjAccessScheme comp7)
        (fun _ => PMF.pure 0) I (fun _ => 2) (fun _ => 5) true
        (fun k v => (accessSchemeReconstructDistinguisher (rec1 k) 5 v).eval) 0) = 1 := by
  refine ⟨?_, disj_pureZero_singleton_advantage (fun _ => comp7)
    (fun _ => 1) (fun _ => 0) (fun _ => 2) (fun _ => 5) (by decide)⟩
  intro ⟨j, hj⟩
  fin_cases j <;> revert hj <;> decide

example :
    let I : ∀ _ : ℕ, Finset (Member sizes7) := fun _ => {⟨(⊤ : Fin 3), 0⟩}
    let rec1 : ∀ _ : ℕ, ((i : I 0) → ZMod 7) → ZMod 7 :=
      fun _ v => v ⟨⟨(⊤ : Fin 3), 0⟩, Finset.mem_singleton_self _⟩
    ¬ (conjAccess sizes7 comp7).authorized (I 0) ∧
    Game.advantage
      (accessSchemeViewGame (fun _ => conjAccessScheme comp7)
        (fun _ => PMF.pure 0) I (fun _ => 2) (fun _ => 5) false
        (fun k v => (accessSchemeReconstructDistinguisher (rec1 k) 5 v).eval) 0)
      (accessSchemeViewGame (fun _ => conjAccessScheme comp7)
        (fun _ => PMF.pure 0) I (fun _ => 2) (fun _ => 5) true
        (fun k v => (accessSchemeReconstructDistinguisher (rec1 k) 5 v).eval) 0) = 1 :=
  ⟨fun h => absurd (h 2) (by decide),
    conj_pureZero_topSingleton_advantage (fun _ => comp7)
      (fun _ => 0) (fun _ => 2) (fun _ => 5) (by decide)⟩

end Cslib.Crypto.Protocols.SecretSharing.Compartment.ConcreteTests
