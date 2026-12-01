/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

import CslibFrontier.Logics.SecondOrder.LeastFixedPoint

/-! # Checked fixed points on mixed second-order tuples -/

set_option linter.privateModule false

namespace CslibFrontierTests.SecondOrderLeastFixedPoint

open FirstOrder Language Cslib.Logic Cslib.Logic.SO.LFP

private def shape : Shape where
  elements := 1
  relations := 1
  arity _ := 1

private def recur {L : Language} :
    BoundedFormula Bool [shape] (L.sum (ESO.varLanguage shape.arity)) 1 :=
  .atom .here (fun _ => .var (.inr 0)) (fun i => .inr ⟨i, rfl⟩)

/-- The least solution of `X(a, R) = X(a, R)` excludes every mixed tuple. -/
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
  have hpre : F ∅ ⊆ ∅ := by
    intro _ hh
    exact hh
  have hfixed : F.lfp ⊆ ∅ := F.lfp_le hpre
  exact hfixed hm

private def contains {L : Language} :
    BoundedFormula Bool [shape] (L.sum (ESO.varLanguage shape.arity)) 1 :=
  let r : (L.sum (ESO.varLanguage shape.arity)).Relations 1 := .inr ⟨⟨0, by decide⟩, rfl⟩
  .ofSO (.ofFirstOrder (r.boundedFormula₁ (.var (.inr 0))))

/-- A body can test membership of its bound element in its bound relation. -/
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

/-- A negated recursive atom is excluded by the positivity check. -/
example {L : Language} (r : L.Relations 1) :
    ¬ (BoundedFormula.lfp (s := shape) (fun _ => .var (.inl true)) (fun _ => r)
      (.imp recur (.ofSO (.ofFirstOrder ⊥))) :
      BoundedFormula Bool [] L 0).WellFormed := by
  simp [recur, BoundedFormula.WellFormed, BoundedFormula.Positive, Polarities.bind,
    Polarities.flip]

/-- A fixed point in the scope of an outer predicate of the same shape, whose body applies the
predicate `x` to the tuple bound by the inner binder: `ScopedVar.here` is the inner predicate and
`ScopedVar.there .here` the outer one. -/
private def nested {L : Language} {n : ℕ} (r : L.Relations 1) (x : ScopedVar [shape, shape] shape) :
    BoundedFormula Bool [shape] L n :=
  .lfp (s := shape) (fun _ => .var (.inl true)) (fun _ => r)
    (.atom x (fun _ => .var (.inr (Fin.last n))) (fun i => .inr ⟨i, rfl⟩))

/-- The positivity check tells the outer and inner predicates apart. Under a negation, an inner
body that applies the outer predicate makes it occur negatively in its own body. -/
example {L : Language} (r : L.Relations 1) :
    ¬ (BoundedFormula.lfp (s := shape) (fun _ => .var (.inl true)) (fun _ => r)
      (.imp (nested (.inr ⟨⟨0, by decide⟩, rfl⟩) (.there .here)) (.ofSO (.ofFirstOrder ⊥))) :
      BoundedFormula Bool [] L 0).WellFormed := by
  simp [nested, BoundedFormula.WellFormed, BoundedFormula.Positive, Polarities.bind,
    Polarities.flip]

/-- An inner body that applies its own predicate is accepted under the same negation: the inner
predicate is positive in its own body and the outer predicate does not occur. -/
example {L : Language} (r : L.Relations 1) :
    (BoundedFormula.lfp (s := shape) (fun _ => .var (.inl true)) (fun _ => r)
      (.imp (nested (.inr ⟨⟨0, by decide⟩, rfl⟩) .here) (.ofSO (.ofFirstOrder ⊥))) :
      BoundedFormula Bool [] L 0).WellFormed := by
  simp [nested, BoundedFormula.WellFormed, BoundedFormula.Positive, Polarities.bind]

/-- An outer fixed point that seeds `(false, R)` and derives `(true, R)` by evaluating an inner
fixed point whose body applies `x` to its bound tuple: `ScopedVar.there .here` reads the outer
predicate and `ScopedVar.here` reads the inner one. -/
private def nestedLfp {L : Language} (r : L.Relations 1) (x : ScopedVar [shape, shape] shape) :
    BoundedFormula Bool [] L 0 :=
  let isFalse : BoundedFormula Bool [shape] (L.sum (ESO.varLanguage shape.arity)) 1 :=
    .ofSO (.ofFirstOrder (.var (.inr 0) =' .var (.inl false)))
  let inner : BoundedFormula Bool [shape] (L.sum (ESO.varLanguage shape.arity)) 1 :=
    .lfp (s := shape) (fun _ => .var (.inl false)) (fun i => .inr ⟨i, rfl⟩)
      (.atom x (fun _ => .var (.inr 1)) (fun i => .inr ⟨i, rfl⟩))
  .lfp (s := shape) (fun _ => .var (.inl true)) (fun _ => r)
    (.imp (.imp isFalse (.ofSO (.ofFirstOrder ⊥))) inner)

/-- In `nestedLfp`, reading the outer predicate (`ScopedVar.there .here`) inside the inner fixed
point propagates the seeded `(false, r)` tuple to `(true, r)`. -/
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

/-- Reading the inner predicate (`ScopedVar.here`) instead leaves the inner least fixed point
empty, so only tuples with element `false` enter the outer least fixed point and `(true, r)`
fails. -/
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

end CslibFrontierTests.SecondOrderLeastFixedPoint
