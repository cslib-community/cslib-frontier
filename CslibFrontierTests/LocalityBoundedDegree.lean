/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.Locality.BoundedDegree
public import CslibFrontier.Logics.FirstOrder.Locality.Reachability
import CslibFrontier.Foundations.ModelTheory.Graph
import CslibFrontier.Logics.FirstOrder.Basic
import CslibFrontier.Tactic.FirstOrder.Simp
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.SuccPred.Nat
import Mathlib.Tactic.FinCases

/-! # Bounded-degree locality and BNDP: checked instances and counterexamples

* **Directed paths lie in `STRUCT_1[graph]`.** On `(Fin n, ⋖)` (`relStructure (· ⋖ ·)`), every
  vertex has in-degree at most `1` and out-degree at most `1`, so `HasBoundedRelDegree` holds at
  bound `1`. Meanwhile, on `Fin 3`, vertex `1` has two Gaifman neighbors (`0` and `2`), so
  `HasBoundedGaifmanDegree Language.graph 1` fails, witnessing the constant factor in Lemma 4.15.
* **Positive FO / Gaifman-local witness.** The binary edge formula `edgeFormula := E(x, y)` is
  `0`-Gaifman-local (`IsGaifmanLocalAt Language.graph 0`) and `0`-Hanf-local (hence
  `gaifmanRank ≤ 1` by Theorem 4.11 and `= 0` directly), has the BNDP by Corollary 4.19, and on
  `Fin 3` has `degreeSet = {0, 1}` of cardinality `2`.
* **Transitive closure violates BNDP even on `STRUCT_1[graph]`.** On `(Fin n, ⋖)`,
  `Relation.TransGen` is strict order `<`, giving out-degrees `0, 1, …, n - 1`, so
  `n ≤ (degreeSet (tcQuery (Fin n))).ncard` while `HasBoundedRelDegree Language.graph 1` holds.
  Hence `tcQuery` lacks the BNDP and cannot be defined by any first-order formula even over
  bounded-degree structures of degree at most `1` (Corollary 4.19). -/

public section

namespace Cslib.Tests.LocalityBoundedDegree

open FirstOrder Language Structure
open Cslib.Logic.FO Cslib.Logic.FO.Locality

/-! ### Directed paths and Lemma 4.15 degree bounds -/

private theorem card_le_one_of_subsingleton {α : Type*} [Subsingleton α] : Nat.card α ≤ 1 := by
  have hinj : Function.Injective (fun _ : α => (0 : Fin 1)) :=
    fun _ _ _ => Subsingleton.elim _ _
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective _ hinj

private theorem covBy_unique {n : ℕ} {i : Fin 2} {a : Fin n} {t₁ t₂ : Fin 2 → Fin n}
    (ht₁ : t₁ 0 ⋖ t₁ 1) (hi₁ : t₁ i = a) (ht₂ : t₂ 0 ⋖ t₂ 1) (hi₂ : t₂ i = a) : t₁ = t₂ := by
  rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq] at ht₁ ht₂
  fin_cases i
  · have h0 : t₁ 0 = t₂ 0 := hi₁.trans hi₂.symm
    have h0' : (t₁ 0).val = (t₂ 0).val := congrArg Fin.val h0
    exact funext (Fin.forall_fin_two.2 ⟨h0, Fin.ext (by omega)⟩)
  · have h1 : t₁ 1 = t₂ 1 := hi₁.trans hi₂.symm
    have h1' : (t₁ 1).val = (t₂ 1).val := congrArg Fin.val h1
    exact funext (Fin.forall_fin_two.2 ⟨Fin.ext (by omega), h1⟩)

private theorem card_covBy_le_one {n : ℕ} {P : (Fin 2 → Fin n) → Prop}
    (hP : ∀ t, P t → t 0 ⋖ t 1) (i : Fin 2) (a : Fin n) :
    Nat.card {t : Fin 2 → Fin n // P t ∧ t i = a} ≤ 1 := by
  have : Subsingleton {t : Fin 2 → Fin n // P t ∧ t i = a} :=
    ⟨fun ⟨t₁, ht₁, hi₁⟩ ⟨t₂, ht₂, hi₂⟩ =>
      Subtype.ext (covBy_unique (hP t₁ ht₁) hi₁ (hP t₂ ht₂) hi₂)⟩
  exact card_le_one_of_subsingleton

/-- Every directed successor path `(Fin n, ⋖)` has in-degree and out-degree at most `1`, i.e.,
belongs to `STRUCT_1[graph]`. -/
theorem hasBoundedRelDegree_covBy (n : ℕ) :
    @HasBoundedRelDegree Language.graph 1 (Fin n) (relStructure (· ⋖ ·)) := by
  let := relStructure (M := Fin n) (· ⋖ ·)
  rintro _ ⟨_, ⟨⟩, i, a, rfl⟩
  refine card_covBy_le_one (fun t ht => ?_) i a
  have h : t = ![t 0, t 1] := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  rw [h, relMap_relStructure] at ht
  exact ht

/-- On `(Fin 3, ⋖)`, relation degrees are at most `1`, yet vertex `1` has Gaifman-graph degree
at least `2` (neighbors `0` and `2`), witnessing that relation-degree and Gaifman-graph-degree
bounds differ by a vocabulary-dependent factor ([Libkin, Lemma 4.15][Libkin2004]). -/
example :
    @HasBoundedRelDegree Language.graph 1 (Fin 3) (relStructure (· ⋖ ·)) ∧
      ¬ @HasBoundedGaifmanDegree Language.graph 1 (Fin 3) (relStructure (· ⋖ ·)) := by
  refine ⟨hasBoundedRelDegree_covBy 3, fun hdeg => ?_⟩
  let := relStructure (M := Fin 3) (· ⋖ ·)
  let pair : Fin 2 → (gaifmanGraph Language.graph (Fin 3)).neighborSet (1 : Fin 3) :=
    ![⟨0, (SimpleGraph.mem_neighborSet (gaifmanGraph Language.graph (Fin 3)) 1 0).2 (by
          rw [gaifmanGraph_covBy, SimpleGraph.hasse_adj]
          exact .inr (by decide))⟩,
      ⟨2, (SimpleGraph.mem_neighborSet (gaifmanGraph Language.graph (Fin 3)) 1 2).2 (by
          rw [gaifmanGraph_covBy, SimpleGraph.hasse_adj]
          exact .inl (by decide))⟩]
  have hinj : Function.Injective pair := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | exact absurd (congrArg Subtype.val hab) (by decide)
  have h2 : 2 ≤ Nat.card ((gaifmanGraph Language.graph (Fin 3)).neighborSet (1 : Fin 3)) := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective pair hinj
  have h1 := hdeg 1
  omega

/-! ### Positive FO witness and Theorem 4.11 rank check -/

/-- The atomic directed-edge formula `E(x, y)`. -/
def edgeFormula : Language.graph.Formula (Fin 2) :=
  rel₂ adj 0 1

/-- `edgeFormula` is Gaifman-local at radius `0` and Hanf-local at radius `0`. -/
theorem isGaifmanLocalAt_edgeFormula :
    IsGaifmanLocalAt Language.graph 0
      (fun (M : Type) [Language.graph.Structure M] a => edgeFormula.Realize a) := by
  intro M _ _ a₁ a₂ hab
  have hp := hab.partialIso.relMap_iff .adj id
  have h1 : a₁ ∘ id = ![a₁ 0, a₁ 1] := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have h2 : a₂ ∘ id = ![a₂ 0, a₂ 1] := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  rw [h1, h2] at hp
  simpa only [edgeFormula, realize_rel₂] using hp

theorem isHanfLocalAt_edgeFormula :
    IsHanfLocalAt Language.graph 0
      (fun (M : Type) [Language.graph.Structure M] a => edgeFormula.Realize a) := by
  intro M N _ _ _ _ a b hab
  have hp := hab.nbhdIso.partialIso.relMap_iff .adj id
  have h1 : a ∘ id = ![a 0, a 1] := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have h2 : b ∘ id = ![b 0, b 1] := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  rw [h1, h2] at hp
  simpa only [edgeFormula, realize_rel₂] using hp

/-- Check Theorem 4.11 (`lr ≤ 3 * hlr + 1`) and Corollary 4.19 (`HasBNDP`) on `edgeFormula`, plus
explicit output degrees `{0, 1}` on `(Fin 3, ⋖)`. -/
example :
    IsHanfLocal Language.graph
      (fun (M : Type) [Language.graph.Structure M] a => edgeFormula.Realize a) ∧
    HasBNDP Language.graph
      (fun (M : Type) [Language.graph.Structure M] a => edgeFormula.Realize a) :=
  ⟨⟨0, isHanfLocalAt_edgeFormula⟩, Formula.hasBNDP edgeFormula⟩

example :
    gaifmanRank Language.graph (IsHanfLocal.isGaifmanLocal ⟨0, isHanfLocalAt_edgeFormula⟩) ≤
      3 * hanfRank Language.graph ⟨0, isHanfLocalAt_edgeFormula⟩ + 1 :=
  gaifmanRank_le_of_isHanfLocal _

example :
    (letI := relStructure (M := Fin 3) (· ⋖ ·);
      degreeSet (M := Fin 3) (fun a => edgeFormula.Realize a)) = {0, 1} := by
  let := relStructure (M := Fin 3) (· ⋖ ·)
  ext d
  simp only [degreeSet, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, a, rfl⟩
    have hle : relDeg (fun a => edgeFormula.Realize a) i a ≤ 1 :=
      card_covBy_le_one (fun t ht => by
        simpa only [edgeFormula, realize_rel₂, relMap_relStructure] using ht) i a
    omega
  · rintro (rfl | rfl)
    · refine ⟨0, 2, Nat.card_eq_zero.2 (.inl (Subtype.isEmpty_of_false ?_))⟩
      rintro t ⟨ht, h0⟩
      simp only [edgeFormula, realize_rel₂, relMap_relStructure, Fin.covBy_iff,
        Nat.covBy_iff_add_one_eq, h0] at ht
      omega
    · refine ⟨0, 0, ?_⟩
      let e : {t : Fin 2 → Fin 3 // edgeFormula.Realize t ∧ t 0 = 0} ≃ Fin 1 :=
        { toFun := fun _ => 0
          invFun := fun _ => ⟨![0, 1], by
            simp only [edgeFormula, realize_rel₂, relMap_relStructure]; decide, rfl⟩
          left_inv := fun ⟨t, ht, h0⟩ => Subtype.ext (funext (Fin.forall_fin_two.2 ⟨h0.symm, by
            simp only [edgeFormula, realize_rel₂, relMap_relStructure, Fin.covBy_iff,
              Nat.covBy_iff_add_one_eq, h0, Fin.val_zero] at ht
            simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Fin.ext_iff, Fin.val_one]
            omega⟩))
          right_inv := fun k => Fin.ext (by omega) }
      dsimp only [relDeg]
      exact (Nat.card_congr e).trans (Nat.card_fin 1)

/-! ### Transitive closure lacks BNDP and is not FO-definable on `STRUCT_1[graph]` -/

/-- The directed transitive-closure query `TC(x, y)`. -/
def tcQuery (M : Type) [Language.graph.Structure M] (a : Fin 2 → M) : Prop :=
  Relation.TransGen (fun x y : M => RelMap adj ![x, y]) (a 0) (a 1)

theorem relDeg_tcQuery_covBy {n : ℕ} (a : Fin n) :
    (letI := relStructure (M := Fin n) (· ⋖ ·);
      relDeg (tcQuery (Fin n)) 0 a) = n - 1 - a.val := by
  let := relStructure (M := Fin n) (· ⋖ ·)
  have hiff : ∀ t : Fin 2 → Fin n, tcQuery (Fin n) t ↔ t 0 < t 1 := fun t => by
    simp only [tcQuery, relMap_relStructure, ← lt_iff_transGen_covBy]
  let e : {t : Fin 2 → Fin n // tcQuery (Fin n) t ∧ t 0 = a} ≃ Fin (n - 1 - a.val) :=
    { toFun := fun t => ⟨(t.val 1).val - a.val - 1, by
        have hlt := (hiff t.val).1 t.property.1
        rw [t.property.2, Fin.lt_def] at hlt
        omega⟩
      invFun := fun k => ⟨![a, ⟨a.val + 1 + k.val, by omega⟩],
        (hiff _).2 (Fin.lt_def.2 (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; omega)),
        rfl⟩
      left_inv := fun t => Subtype.ext (funext (Fin.forall_fin_two.2 ⟨t.property.2.symm, by
        have hlt := (hiff t.val).1 t.property.1
        rw [t.property.2, Fin.lt_def] at hlt
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Fin.ext_iff]
        omega⟩))
      right_inv := fun k => Fin.ext (by
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; omega) }
  dsimp only [relDeg]
  exact (Nat.card_congr e).trans (Nat.card_fin _)

/-- On `(Fin n, ⋖)`, `tcQuery` realizes every degree `0 ≤ d < n`. -/
theorem subset_degreeSet_tcQuery_covBy (n : ℕ) :
    (Finset.range n : Set ℕ) ⊆
      (letI := relStructure (M := Fin n) (· ⋖ ·); degreeSet (tcQuery (Fin n))) := by
  let := relStructure (M := Fin n) (· ⋖ ·)
  intro d hd
  rw [Finset.mem_coe, Finset.mem_range] at hd
  refine ⟨0, ⟨n - 1 - d, by omega⟩, ?_⟩
  rw [relDeg_tcQuery_covBy]
  dsimp only
  omega

private theorem finite_degreeSet {M : Type} {l : ℕ} [Finite M] (S : (Fin l → M) → Prop) :
    (degreeSet S).Finite := by
  have heq : degreeSet S = Set.range (fun p : Fin l × M => relDeg S p.1 p.2) := by
    ext d
    simp only [degreeSet, Set.mem_ofPred_eq, Set.mem_range, Prod.exists]
  rw [heq]
  exact Set.finite_range _

/-- Transitive closure does not have the BNDP, even on `STRUCT_1[graph]`. -/
theorem not_hasBNDP_tcQuery : ¬ HasBNDP Language.graph tcQuery := by
  intro h
  obtain ⟨c, hc⟩ := h 1
  let := relStructure (M := Fin (c + 1)) (· ⋖ ·)
  have hle : ((Finset.range (c + 1) : Set ℕ)).ncard ≤ (degreeSet (tcQuery (Fin (c + 1)))).ncard :=
    Set.ncard_le_ncard (subset_degreeSet_tcQuery_covBy (c + 1)) (finite_degreeSet _)
  rw [Set.ncard_coe_finset, Finset.card_range] at hle
  have hbound := hc (Fin (c + 1)) (hasBoundedRelDegree_covBy (c + 1))
  omega

/-- By Corollary 4.19 (`Formula.hasBNDP`), no first-order formula defines transitive closure
even when restricted to `STRUCT_1[graph]`. -/
theorem not_exists_formula_tcQuery_boundedRelDegree :
    ¬ ∃ φ : Language.graph.Formula (Fin 2), ∀ (M : Type) [Language.graph.Structure M] [Finite M],
      HasBoundedRelDegree Language.graph 1 M → ∀ a, tcQuery M a ↔ φ.Realize a := by
  rintro ⟨φ, hφ⟩
  obtain ⟨c, hc⟩ := (Formula.hasBNDP φ) 1
  let := relStructure (M := Fin (c + 1)) (· ⋖ ·)
  have hle : ((Finset.range (c + 1) : Set ℕ)).ncard ≤ (degreeSet (tcQuery (Fin (c + 1)))).ncard :=
    Set.ncard_le_ncard (subset_degreeSet_tcQuery_covBy (c + 1)) (finite_degreeSet _)
  rw [Set.ncard_coe_finset, Finset.card_range] at hle
  have heq : (fun a => φ.Realize a) = tcQuery (Fin (c + 1)) :=
    funext fun a => propext (hφ (Fin (c + 1)) (hasBoundedRelDegree_covBy (c + 1)) a).symm
  have hbound := hc (Fin (c + 1)) (hasBoundedRelDegree_covBy (c + 1))
  dsimp only at hbound
  rw [heq] at hbound
  omega

end Cslib.Tests.LocalityBoundedDegree
