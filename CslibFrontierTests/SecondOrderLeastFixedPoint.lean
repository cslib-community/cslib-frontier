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
  .atom .head (fun _ => .var (.inr 0)) (fun i => .inr ⟨i, rfl⟩)

/-- The least solution of `X(a, R) = X(a, R)` excludes every mixed tuple. -/
example {L : Language} [L.Structure Bool] (r : L.Relations 1) :
    ¬ (BoundedFormula.lfp (s := shape) (fun _ => .var (.inl true)) (fun _ => r) recur :
      BoundedFormula Bool [] L 0).Realize (fun v => nomatch v) id Fin.elim0 := by
  have hpos : (recur (L := L)).Positive
      (Polarities.bind (Polarities.unrestricted []) shape) := by
    simp [recur, BoundedFormula.Positive, Polarities.bind]
  intro h
  have hm := (BoundedFormula.realize_lfp (s := shape) (terms := fun _ => .var (.inl true))
    (relations := fun _ => r) hpos (fun v => nomatch v) id Fin.elim0).mp h
  let F := (recur (L := L)).operator hpos (fun v => nomatch v) id Fin.elim0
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
      BoundedFormula Bool [] L 0).Realize (fun v => nomatch v) id Fin.elim0 := by
  have hpos : (contains (L := L)).Positive
      (Polarities.bind (Polarities.unrestricted []) shape) := trivial
  apply (BoundedFormula.realize_lfp (s := shape) (terms := fun _ => .var (.inl true))
    (relations := fun _ => r) hpos (fun v => nomatch v) id Fin.elim0).2
  let F := (contains (L := L)).operator hpos (fun v => nomatch v) id Fin.elim0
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

/-- A fixed point in the scope of an outer predicate of the same shape, applied to the same
arguments as above. Its body applies the predicate `x` to the tuple bound by the inner binder:
`Var.head` is the inner predicate and `Var.tail .head` the outer one. -/
private def nested {L : Language} {n : ℕ} (r : L.Relations 1) (x : Var [shape, shape] shape) :
    BoundedFormula Bool [shape] L n :=
  .lfp (s := shape) (fun _ => .var (.inl true)) (fun _ => r)
    (.atom x (fun _ => .var (.inr (Fin.last n))) (fun i => .inr ⟨i, rfl⟩))

/-- Below the inner binder, `Var.tail .head` still denotes the outer predicate. The inner body is
then constantly the outer relation, here the full one, which is the inner least fixed point. -/
example {L : Language} [L.Structure Bool] (r : L.Relations 1) :
    (nested (n := 0) r (.tail .head)).Realize
      (Env.cons (Γ := []) (fun v => nomatch v) Set.univ) id Fin.elim0 :=
  fun _ hS => hS trivial

/-- `Var.head` denotes the inner predicate. With the same full outer relation the application
fails, because the least solution of `Y(b, S) = Y(b, S)` is empty. -/
example {L : Language} [L.Structure Bool] (r : L.Relations 1) :
    ¬ (nested (n := 0) r .head).Realize
      (Env.cons (Γ := []) (fun v => nomatch v) Set.univ) id Fin.elim0 :=
  fun h => h ∅ fun _ hx => hx

/-- The positivity check tells the two predicates apart in the same way. Under a negation, an
inner body that applies the outer predicate makes it occur negatively in its own body. -/
example {L : Language} (r : L.Relations 1) :
    ¬ (BoundedFormula.lfp (s := shape) (fun _ => .var (.inl true)) (fun _ => r)
      (.imp (nested (.inr ⟨⟨0, by decide⟩, rfl⟩) (.tail .head)) (.ofSO (.ofFirstOrder ⊥))) :
      BoundedFormula Bool [] L 0).WellFormed := by
  simp [nested, BoundedFormula.WellFormed, BoundedFormula.Positive, Polarities.bind,
    Polarities.flip]

/-- An inner body that applies its own predicate is accepted under the same negation: the inner
predicate is positive in its own body and the outer predicate does not occur. -/
example {L : Language} (r : L.Relations 1) :
    (BoundedFormula.lfp (s := shape) (fun _ => .var (.inl true)) (fun _ => r)
      (.imp (nested (.inr ⟨⟨0, by decide⟩, rfl⟩) .head) (.ofSO (.ofFirstOrder ⊥))) :
      BoundedFormula Bool [] L 0).WellFormed := by
  simp [nested, BoundedFormula.WellFormed, BoundedFormula.Positive, Polarities.bind]

/-- An outer fixed point that seeds `(false, R)` and derives `(true, R)` by evaluating an inner
fixed point whose body applies `x` to its bound tuple: `Var.tail .head` reads the outer predicate
and `Var.head` reads the inner one. -/
private def nestedLfp {L : Language} (r : L.Relations 1) (x : Var [shape, shape] shape) :
    BoundedFormula Bool [] L 0 :=
  let isFalse : BoundedFormula Bool [shape] (L.sum (ESO.varLanguage shape.arity)) 1 :=
    .ofSO (.ofFirstOrder (.var (.inr 0) =' .var (.inl false)))
  let inner : BoundedFormula Bool [shape] (L.sum (ESO.varLanguage shape.arity)) 1 :=
    .lfp (s := shape) (fun _ => .var (.inl false)) (fun i => .inr ⟨i, rfl⟩)
      (.atom x (fun _ => .var (.inr 1)) (fun i => .inr ⟨i, rfl⟩))
  .lfp (s := shape) (fun _ => .var (.inl true)) (fun _ => r)
    (.imp (.imp isFalse (.ofSO (.ofFirstOrder ⊥))) inner)

/-- In `nestedLfp`, reading the outer predicate (`Var.tail .head`) inside the inner fixed point
propagates the seeded `(false, r)` tuple to `(true, r)`. -/
example {L : Language} [L.Structure Bool] (r : L.Relations 1) :
    (nestedLfp r (.tail .head)).WellFormed ∧
      (nestedLfp r (.tail .head)).Realize (fun v => nomatch v) id Fin.elim0 := by
  refine ⟨by simp [nestedLfp, BoundedFormula.WellFormed, BoundedFormula.Positive,
    Polarities.bind], ?_⟩
  intro S hS
  have hfalse :
      SO.MixedTuple.realize (fun _ => .var (.inl false)) (fun _ => r)
        (Sum.elim id Fin.elim0) ∈ S :=
    hS fun h => (h rfl).elim
  exact hS fun _ T hT => hT hfalse

/-- Reading the inner predicate (`Var.head`) instead leaves the inner least fixed point empty, so
only tuples with element `false` enter the outer least fixed point and `(true, r)` fails. -/
example {L : Language} [L.Structure Bool] (r : L.Relations 1) :
    (nestedLfp r .head).WellFormed ∧
      ¬ (nestedLfp r .head).Realize (fun v => nomatch v) id Fin.elim0 := by
  refine ⟨by simp [nestedLfp, BoundedFormula.WellFormed, BoundedFormula.Positive,
    Polarities.bind], ?_⟩
  intro h
  have hmem := h {x : shape.Value Bool | x.elements ⟨0, by decide⟩ = false} fun x hx => by
    by_contra hne
    exact hx hne ∅ fun _ hy => hy
  exact Bool.noConfusion hmem

end CslibFrontierTests.SecondOrderLeastFixedPoint
