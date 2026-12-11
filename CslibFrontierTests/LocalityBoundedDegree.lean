/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.FirstOrder.Locality.BoundedDegree
import CslibFrontier.Logics.FirstOrder.Locality.Reachability
import CslibFrontier.Foundations.ModelTheory.Graph
import CslibFrontier.Logics.FirstOrder.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases

/-! # Bounded-degree locality and BNDP: checked instances and counterexamples

* **Directed paths lie in `STRUCT_1[graph]`.** On `(Fin n, ⋖)` (`relStructure (· ⋖ ·)`), every
  vertex has in-degree at most `1` and out-degree at most `1`, so `HasBoundedRelDegree` holds at
  bound `1`. Meanwhile, on `Fin 3`, vertex `1` has two Gaifman neighbors (`0` and `2`), so
  `HasBoundedGaifmanDegree Language.graph 1` fails, witnessing the constant factor in Lemma 4.15.
* **Positive FO degree set on `(Fin 3, ⋖)`.** The binary edge formula `edgeFormula := E(x, y)`
  has `degreeSet = {0, 1}` on `(Fin 3, ⋖)`.
* **Transitive closure violates BNDP even on `STRUCT_1[graph]`.** On `(Fin n, ⋖)`,
  `Relation.TransGen` is strict order `<`, giving out-degrees `0, 1, …, n - 1`, so
  `n ≤ (degreeSet (tcQuery (Fin n))).ncard` while `HasBoundedRelDegree Language.graph 1` holds.
  Hence `tcQuery` lacks the BNDP and cannot be defined by any first-order formula even over
  bounded-degree structures of degree at most `1` (Corollary 4.19). Also verifies that
  infinite-degree `(ℕ, <)` does not satisfy `HasBoundedRelDegree Language.graph 0` or
  `HasBoundedGaifmanDegree Language.graph 0`. -/

set_option linter.privateModule false

namespace Cslib.Tests.LocalityBoundedDegree

open FirstOrder Language Structure
open Cslib.Logic.FO Cslib.Logic.FO.Locality

/-! ### Directed paths and Lemma 4.15 degree bounds -/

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
    ENat.card {t : Fin 2 → Fin n // P t ∧ t i = a} ≤ 1 := by
  have : Subsingleton {t : Fin 2 → Fin n // P t ∧ t i = a} :=
    ⟨fun ⟨t₁, ht₁, hi₁⟩ ⟨t₂, ht₂, hi₂⟩ =>
      Subtype.ext (covBy_unique (hP t₁ ht₁) hi₁ (hP t₂ ht₂) hi₂)⟩
  exact (ENat.card_le_one_iff_subsingleton _).2 inferInstance

/-- Every directed successor path `(Fin n, ⋖)` has in-degree and out-degree at most `1`, i.e.,
belongs to `STRUCT_1[graph]`. -/
private theorem hasBoundedRelDegree_covBy (n : ℕ) :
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
  have h1 : Nat.card ((gaifmanGraph Language.graph (Fin 3)).neighborSet (1 : Fin 3)) ≤ 1 :=
    ENat.toNat_le_of_le_natCast (hdeg 1)
  omega

/-! ### Positive FO witness and Theorem 4.11 rank check -/

/-- The atomic directed-edge formula `E(x, y)`. -/
private def edgeFormula : Language.graph.Formula (Fin 2) :=
  rel₂ adj 0 1

/-- Check explicit output degrees `{0, 1}` of `edgeFormula` on `(Fin 3, ⋖)`. -/
example :
    (letI := relStructure (M := Fin 3) (· ⋖ ·);
      degreeSet (M := Fin 3) (fun a => edgeFormula.Realize a)) = {(0 : ℕ∞), 1} := by
  let := relStructure (M := Fin 3) (· ⋖ ·)
  ext d
  simp only [degreeSet, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, a, rfl⟩
    have hle : relDeg (fun a => edgeFormula.Realize a) i a ≤ 1 :=
      card_covBy_le_one (fun t ht => by
        simpa only [edgeFormula, realize_rel₂, relMap_relStructure] using ht) i a
    lift relDeg (fun a => edgeFormula.Realize a) i a to ℕ using
      ne_top_of_le_ne_top ENat.one_ne_top hle with d hd
    norm_cast at hle ⊢
    omega
  · rintro (rfl | rfl)
    · refine ⟨0, 2, (ENat.card_eq_zero_iff_empty _).2 (Subtype.isEmpty_of_false ?_)⟩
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
      exact (ENat.card_congr e).trans
        (by simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_one])

/-! ### Transitive closure lacks BNDP and is not FO-definable on `STRUCT_1[graph]` -/

/-- The directed transitive-closure query `TC(x, y)`. -/
private def tcQuery (M : Type) [Language.graph.Structure M] (a : Fin 2 → M) : Prop :=
  Relation.TransGen (fun x y : M => RelMap adj ![x, y]) (a 0) (a 1)

private theorem relDeg_tcQuery_covBy {n : ℕ} (a : Fin n) :
    (letI := relStructure (M := Fin n) (· ⋖ ·);
      relDeg (tcQuery (Fin n)) 0 a) = ((n - 1 - a.val : ℕ) : ℕ∞) := by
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
  exact (ENat.card_congr e).trans
    (by simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin])

/-- On `(Fin n, ⋖)`, `tcQuery` realizes every degree `0 ≤ d < n`. -/
private theorem subset_degreeSet_tcQuery_covBy (n : ℕ) :
    Nat.cast '' (Finset.range n : Set ℕ) ⊆
      (letI := relStructure (M := Fin n) (· ⋖ ·); degreeSet (tcQuery (Fin n))) := by
  let := relStructure (M := Fin n) (· ⋖ ·)
  rintro _ ⟨d, hd, rfl⟩
  rw [Finset.mem_coe, Finset.mem_range] at hd
  refine ⟨0, ⟨n - 1 - d, by omega⟩, ?_⟩
  rw [relDeg_tcQuery_covBy]
  dsimp only
  congr 1
  omega

private theorem finite_degreeSet {M : Type} {l : ℕ} [Finite M] (S : (Fin l → M) → Prop) :
    (degreeSet S).Finite := by
  have heq : degreeSet S = Set.range (fun p : Fin l × M => relDeg S p.1 p.2) := by
    ext d
    simp only [degreeSet, Set.mem_ofPred_eq, Set.mem_range, Prod.exists]
  rw [heq]
  exact Set.finite_range _

/-- Transitive closure does not have the BNDP, even on `STRUCT_1[graph]`. -/
private theorem not_hasBNDP_tcQuery : ¬ HasBNDP Language.graph tcQuery := by
  intro h
  obtain ⟨c, hc⟩ := h 1
  let := relStructure (M := Fin (c + 1)) (· ⋖ ·)
  have hle : (Nat.cast '' (Finset.range (c + 1) : Set ℕ)).ncard ≤
      (degreeSet (tcQuery (Fin (c + 1)))).ncard :=
    Set.ncard_le_ncard (subset_degreeSet_tcQuery_covBy (c + 1)) (finite_degreeSet _)
  rw [Set.ncard_image_of_injective _ Nat.cast_injective, Set.ncard_coe_finset,
    Finset.card_range] at hle
  have hbound := hc (Fin (c + 1)) (hasBoundedRelDegree_covBy (c + 1))
  omega

/-- By Corollary 4.19 (`Formula.hasBNDP`), no first-order formula defines transitive closure
even when restricted to `STRUCT_1[graph]`. -/
private theorem not_exists_formula_tcQuery_boundedRelDegree :
    ¬ ∃ φ : Language.graph.Formula (Fin 2), ∀ (M : Type) [Language.graph.Structure M] [Finite M],
      HasBoundedRelDegree Language.graph 1 M → ∀ a, tcQuery M a ↔ φ.Realize a := by
  rintro ⟨φ, hφ⟩
  obtain ⟨c, hc⟩ := (Formula.hasBNDP φ) 1
  let := relStructure (M := Fin (c + 1)) (· ⋖ ·)
  have hle : (Nat.cast '' (Finset.range (c + 1) : Set ℕ)).ncard ≤
      (degreeSet (tcQuery (Fin (c + 1)))).ncard :=
    Set.ncard_le_ncard (subset_degreeSet_tcQuery_covBy (c + 1)) (finite_degreeSet _)
  rw [Set.ncard_image_of_injective _ Nat.cast_injective, Set.ncard_coe_finset,
    Finset.card_range] at hle
  have heq : (fun a => φ.Realize a) = tcQuery (Fin (c + 1)) :=
    funext fun a => propext (hφ (Fin (c + 1)) (hasBoundedRelDegree_covBy (c + 1)) a).symm
  have hbound := hc (Fin (c + 1)) (hasBoundedRelDegree_covBy (c + 1))
  dsimp only at hbound
  rw [heq] at hbound
  omega

/-- Infinite-degree structure `(ℕ, <)` does not vacuously satisfy `HasBoundedRelDegree 0` or
`HasBoundedGaifmanDegree 0`. -/
example :
    ¬ @HasBoundedRelDegree Language.graph 0 ℕ (relStructure (· < ·)) ∧
      ¬ @HasBoundedGaifmanDegree Language.graph 0 ℕ (relStructure (· < ·)) := by
  let := relStructure (M := ℕ) (· < ·)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hinf : Infinite {t : Fin 2 → ℕ // RelMap adj t ∧ t 0 = 0} :=
      Infinite.of_injective (fun n : ℕ => ⟨![0, n + 1], by
        rw [relMap_relStructure]; exact Nat.zero_lt_succ n, rfl⟩)
        (fun _ _ he => Nat.succ.inj (by simpa using congrFun (congrArg Subtype.val he) 1))
    have h0 := h (relDeg (RelMap adj) 0 0) ⟨2, adj, 0, 0, rfl⟩
    rw [relDeg, ENat.card_eq_top_of_infinite] at h0
    exact absurd h0 (by simp)
  · have hinf : Infinite ↑((gaifmanGraph Language.graph ℕ).neighborSet 0) :=
      Infinite.of_injective (fun n : ℕ => ⟨n + 1, (SimpleGraph.mem_neighborSet _ 0 _).2 (by
        rw [gaifmanGraph_adj]
        exact ⟨Nat.zero_ne_add_one n, 2, adj, ![0, n + 1], by
          rw [relMap_relStructure]; exact Nat.zero_lt_succ n, ⟨0, rfl⟩, 1, rfl⟩)⟩)
        (fun _ _ he => Nat.succ.inj (congrArg Subtype.val he))
    have h0 := h 0
    rw [ENat.card_eq_top_of_infinite] at h0
    exact absurd h0 (by simp)

end Cslib.Tests.LocalityBoundedDegree
