/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.SecondOrder.LeastFixedPoint

/-!
# Checked second-order quantifier interleaving, transitive closure, and mixed least fixed points
-/

set_option linter.privateModule false

namespace CslibFrontierTests.SecondOrder

open FirstOrder Language Cslib.Logic

/-! ### Quantifier interleaving and transitive closure -/

section QuantifiersAndTC

private def binaryArity : Unit → ℕ := fun _ => 2

private def diagonal {L : Language} :
    (L.sum (ESO.varLanguage binaryArity)).BoundedFormula Empty 1 :=
  let r : (L.sum (ESO.varLanguage binaryArity)).Relations 2 := .inr ⟨(), rfl⟩
  r.boundedFormula₂ (.var (.inr 0)) (.var (.inr 0))

private def allElements {L : Language} : SO.Sentence L :=
  .all (SO.BoundedFormula.exRel binaryArity (.ofFirstOrder diagonal))

example {L : Language} (M : Type) [L.Structure M] : (allElements (L := L)).Realize M := by
  rw [SO.Sentence.Realize, allElements, SO.BoundedFormula.Realize]
  intro a
  rw [SO.BoundedFormula.realize_exRel]
  exact ⟨fun _ => Set.univ, trivial⟩

private def allRelations {L : Language} : SO.Sentence L :=
  .allRel inferInstance binaryArity (SO.BoundedFormula.ex (.ofFirstOrder diagonal))

example {L : Language} (M : Type) [L.Structure M] : ¬(allRelations (L := L)).Realize M := by
  rw [SO.Sentence.Realize, allRelations, SO.BoundedFormula.Realize]
  intro h
  let _ := ESO.varLanguage.structure (M := M) (arity := binaryArity) fun _ => ∅
  have empty := h fun _ => ∅
  rw [SO.BoundedFormula.realize_ex] at empty
  obtain ⟨a, ha⟩ := empty
  exact ha

private def oneEdge {L : Language} (r s : L.Relations 1) : SO.TCFormula Bool L 0 :=
  let arity : Unit → ℕ := fun _ => 1
  let source : (L.sum (ESO.varLanguage (Sum.elim arity arity))).Relations 1 :=
    .inr ⟨.inl (), rfl⟩
  let target : (L.sum (ESO.varLanguage (Sum.elim arity arity))).Relations 1 :=
    .inr ⟨.inr (), rfl⟩
  .tc (k := 1) rfl inferInstance arity (fun _ => r) (fun _ => s)
    (fun _ => .var (.inl false)) (fun _ => .var (.inl true))
    (.ofFirstOrder
      ((source.boundedFormula₁ (.var (.inr 0))).not ⊓ target.boundedFormula₁ (.var (.inr 1))))

example {L : Language} [L.Structure Bool] (r s : L.Relations 1)
    (hempty : ∀ x : Fin 1 → Bool, ¬ Structure.RelMap r x) (h : Structure.RelMap s (fun _ => true)) :
    (oneEdge r s).Realize id Fin.elim0 := by
  rw [oneEdge, SO.BoundedFormula.Realize]
  refine Relation.TransGen.single ?_
  simp only [SO.BoundedFormula.Realize, BoundedFormula.realize_inf,
    Relations.boundedFormula₁, Relations.boundedFormula, BoundedFormula.Realize]
  change ¬ Structure.RelMap r _ ∧ Structure.RelMap s _
  refine ⟨hempty _, ?_⟩
  convert h using 1
  apply iff_of_eq
  congr 1
  funext i
  change Fin 1 at i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rfl

-- Equal endpoints alone give no path in an empty edge relation.
example {L : Language} [L.Structure Bool] :
    ¬ (SO.BoundedFormula.tc (k := 0) rfl inferInstance (fun _ : Empty => 0)
      (fun i => i.elim) (fun i => i.elim) Fin.elim0 Fin.elim0
      (.ofFirstOrder ⊥) : SO.TCFormula Bool L 0).Realize id Fin.elim0 := by
  rw [SO.BoundedFormula.Realize]
  intro path
  cases path with
  | single edge => simp [SO.BoundedFormula.Realize] at edge
  | tail _ edge => simp [SO.BoundedFormula.Realize] at edge

end QuantifiersAndTC

/-! ### Least fixed points on mixed second-order tuples -/

section LeastFixedPoint

open Cslib.Logic.SO.LFP

private def shape : Shape where
  elements := 1
  relations := 1
  arity _ := 1

private def recur {L : Language} :
    BoundedFormula Bool [shape] (L.sum (ESO.varLanguage shape.arity)) 1 :=
  .atom .here (fun _ => .var (.inr 0)) (fun i => .inr ⟨i, rfl⟩)

example {L : Language} [L.Structure Bool] (r : L.Relations 1) :
    ¬ (BoundedFormula.lfp (s := shape) (fun _ => .var (.inl true)) (fun _ => r) recur :
      BoundedFormula Bool [] L 0).Realize ScopedEnv.empty id Fin.elim0 := by
  have hpos : (recur (L := L)).Positive
      (Polarities.bind (Polarities.unrestricted []) shape) := by
    simp [recur, BoundedFormula.Positive, Polarities.bind]
  intro h
  have hm := (BoundedFormula.realize_lfp (s := shape) (terms := fun _ => .var (.inl true))
    (relations := fun _ => r) hpos ScopedEnv.empty id Fin.elim0).mp h
  let F := (recur (L := L)).operator hpos ScopedEnv.empty id Fin.elim0
  have hpre : F ∅ ⊆ ∅ := fun _ hh => hh
  exact F.lfp_le hpre hm

private def contains {L : Language} :
    BoundedFormula Bool [shape] (L.sum (ESO.varLanguage shape.arity)) 1 :=
  let r : (L.sum (ESO.varLanguage shape.arity)).Relations 1 := .inr ⟨⟨0, by decide⟩, rfl⟩
  .ofSO (.ofFirstOrder (r.boundedFormula₁ (.var (.inr 0))))

example {L : Language} [L.Structure Bool] (r : L.Relations 1)
    (hr : Structure.RelMap r fun _ => true) :
    (BoundedFormula.lfp (s := shape) (fun _ => .var (.inl true)) (fun _ => r) contains :
      BoundedFormula Bool [] L 0).Realize ScopedEnv.empty id Fin.elim0 := by
  have hpos : (contains (L := L)).Positive
      (Polarities.bind (Polarities.unrestricted []) shape) := trivial
  apply (BoundedFormula.realize_lfp (s := shape) (terms := fun _ => .var (.inl true))
    (relations := fun _ => r) hpos ScopedEnv.empty id Fin.elim0).2
  let F := (contains (L := L)).operator hpos ScopedEnv.empty id Fin.elim0
  change SO.MixedTuple.realize _ _ _ ∈ F.lfp
  rw [← F.map_lfp]
  change Structure.RelMap r _
  convert hr using 1
  apply iff_of_eq
  congr 1
  funext i
  change Fin 1 at i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rfl

example {L : Language} (r : L.Relations 1) :
    ¬ (BoundedFormula.lfp (s := shape) (fun _ => .var (.inl true)) (fun _ => r)
      (.imp recur (.ofSO (.ofFirstOrder ⊥))) :
      BoundedFormula Bool [] L 0).WellFormed := by
  simp [recur, BoundedFormula.WellFormed, BoundedFormula.Positive, Polarities.bind,
    Polarities.flip]

private def nested {L : Language} {n : ℕ} (r : L.Relations 1) (x : ScopedVar [shape, shape] shape) :
    BoundedFormula Bool [shape] L n :=
  .lfp (s := shape) (fun _ => .var (.inl true)) (fun _ => r)
    (.atom x (fun _ => .var (.inr (Fin.last n))) (fun i => .inr ⟨i, rfl⟩))

example {L : Language} (r : L.Relations 1) :
    ¬ (BoundedFormula.lfp (s := shape) (fun _ => .var (.inl true)) (fun _ => r)
      (.imp (nested (.inr ⟨⟨0, by decide⟩, rfl⟩) (.there .here)) (.ofSO (.ofFirstOrder ⊥))) :
      BoundedFormula Bool [] L 0).WellFormed := by
  simp [nested, BoundedFormula.WellFormed, BoundedFormula.Positive, Polarities.bind,
    Polarities.flip]

example {L : Language} (r : L.Relations 1) :
    (BoundedFormula.lfp (s := shape) (fun _ => .var (.inl true)) (fun _ => r)
      (.imp (nested (.inr ⟨⟨0, by decide⟩, rfl⟩) .here) (.ofSO (.ofFirstOrder ⊥))) :
      BoundedFormula Bool [] L 0).WellFormed := by
  simp [nested, BoundedFormula.WellFormed, BoundedFormula.Positive, Polarities.bind]

private def nestedLfp {L : Language} (r : L.Relations 1) (x : ScopedVar [shape, shape] shape) :
    BoundedFormula Bool [] L 0 :=
  let isFalse : BoundedFormula Bool [shape] (L.sum (ESO.varLanguage shape.arity)) 1 :=
    .ofSO (.ofFirstOrder (.var (.inr 0) =' .var (.inl false)))
  let inner : BoundedFormula Bool [shape] (L.sum (ESO.varLanguage shape.arity)) 1 :=
    .lfp (s := shape) (fun _ => .var (.inl false)) (fun i => .inr ⟨i, rfl⟩)
      (.atom x (fun _ => .var (.inr 1)) (fun i => .inr ⟨i, rfl⟩))
  .lfp (s := shape) (fun _ => .var (.inl true)) (fun _ => r)
    (.imp (.imp isFalse (.ofSO (.ofFirstOrder ⊥))) inner)

example {L : Language} [L.Structure Bool] (r : L.Relations 1) :
    (nestedLfp r (.there .here)).WellFormed ∧
      (nestedLfp r (.there .here)).Realize ScopedEnv.empty id Fin.elim0 := by
  refine ⟨by simp [nestedLfp, BoundedFormula.WellFormed, BoundedFormula.Positive,
    Polarities.bind], ?_⟩
  intro S hS
  have hfalse :
      SO.MixedTuple.realize (fun _ => .var (.inl false)) (fun _ => r)
        (Sum.elim id Fin.elim0) ∈ S :=
    hS fun h => (h rfl).elim
  exact hS fun _ T hT => hT hfalse

example {L : Language} [L.Structure Bool] (r : L.Relations 1) :
    (nestedLfp r .here).WellFormed ∧
      ¬ (nestedLfp r .here).Realize ScopedEnv.empty id Fin.elim0 := by
  refine ⟨by simp [nestedLfp, BoundedFormula.WellFormed, BoundedFormula.Positive,
    Polarities.bind], ?_⟩
  intro h
  have hmem := h {x : shape.Value Bool | x.elements ⟨0, by decide⟩ = false} fun x hx => by
    by_contra hne
    exact hx hne ∅ fun _ hy => hy
  exact Bool.noConfusion hmem

end LeastFixedPoint

end CslibFrontierTests.SecondOrder
