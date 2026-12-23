/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescentTour

/-!
# The region of a restoring visit of the descent tour

A restoring visit (`Turing.CounterProgram.WithCalls.Tour.visit_triple`) runs the descent tour from
a walk node `walk rs ℓ o` or a chosen node `chosen rs ℓ o` of a row until the record it opens
is closed, where the cursor is the position of the number `o`. It stops at the first state that
its stop test accepts. The test here only looks at the number of records of a pop node
(`PositionDescent.stopAt`): until the run closes a record on top of `rs`, every node has more
records than `rs`, or is not a pop. Until its first stop the run stays below the group it started
in (`PositionDescent.below_step`): in later groups of the row, or in rows opened from them
(`PositionDescent.Below`). This is the region in which a visit runs, and on which the procedures
of the tour are specified.

## Main definitions

* `PositionDescent.stopAt`: a pop node with `m` records.
* `PositionDescent.Below`: the nodes of a visit from a candidate of a group of a row.

## Main results

* `PositionDescent.below_step`: a visit from a candidate of a group of the row of `rs` stays
  below that group until it stops.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram.WithCalls

namespace PositionDescent

variable {ρ σ : Type*} {D : PositionDescent ρ σ} {root : ρ}

/-- The stop test of a visit: the node pops the top record of a list of `m` records, the first
node after the close of a record above them. -/
def stopAt (m : ℕ) : Node → Bool
  | .pop rs _ _ => rs.length == m
  | _ => false

/-- The records of a run below the group `ℓ` of the row of the records `rs`: a record opened at
a group code at least `ℓ` on top of `rs`, under any further records. -/
def Ext (rs : List Record) (ℓ : ℕ) (rs' : List Record) : Prop :=
  ∃ e r, rs' = e ++ r :: rs ∧ ℓ ≤ r.code

/-- **The nodes of a visit** from a candidate of the group `ℓ` of the row of the records `rs`, up
to its first stop: the later walks of the row, its chosen terms, leaves and pops from the group
`ℓ` on, and every node of a row opened there. -/
def Below (rs : List Record) (ℓ : ℕ) : Node → Prop
  | .start _ => False
  | .walk rs' ℓ' _ => rs' = rs ∧ ℓ < ℓ' ∨ Ext rs ℓ rs'
  | .chosen rs' ℓ' _ | .pop rs' ℓ' _ => rs' = rs ∧ ℓ ≤ ℓ' ∨ Ext rs ℓ rs'
  | .arrived rs' r => rs' = rs ∧ ℓ ≤ r.code ∨ Ext rs ℓ rs'
  | .done rs' => Ext rs ℓ rs'

private theorem ext_cons {rs rs' : List Record} {ℓ : ℕ} {r : Record} (h : Ext rs ℓ rs') :
    Ext rs ℓ (r :: rs') := by
  obtain ⟨e, r', rfl, h⟩ := h
  exact ⟨r :: e, r', rfl, h⟩

/-- A pop onto the records of a node below `rs`: a stop of the visit, or again below `rs`. -/
private theorem below_pop {rs rs' : List Record} {ℓ ℓ' n : ℕ} {r : Record}
    (h : rs' = rs ∧ ℓ ≤ r.code ∨ Ext rs ℓ (r :: rs')) (hℓ : ℓ' = r.code) :
    Below rs ℓ (.pop rs' ℓ' n) := by
  subst hℓ
  rcases h with ⟨rfl, h⟩ | ⟨e, r', he, h⟩
  · exact .inl ⟨rfl, h⟩
  cases e with
  | nil =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj he
    exact .inl ⟨rfl, h⟩
  | cons r₀ e =>
    obtain ⟨-, rfl⟩ := List.cons.inj he
    exact .inr ⟨e, r', rfl, h⟩

/-- **A visit stays below its group**: a step from a node below `rs` that is not a stop is again
below `rs`. -/
theorem below_step {rs : List Record} {ℓ : ℕ} {z y : σ × Node} (hb : Below rs ℓ z.2)
    (hs : stopAt rs.length z.2 = false) (hy : D.step root z = some y) : Below rs ℓ y.2 := by
  obtain ⟨x, k⟩ := z
  refine step_cases (Q := fun z y => Below rs ℓ z.2 → stopAt rs.length z.2 = false →
      Below rs ℓ y.2) hy (fun _ _ _ h => h.elim) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hb hs
  · rintro _ _ _ _ _ _ _ _ (⟨rfl, hℓ⟩ | h) -
    exacts [.inl ⟨rfl, by omega⟩, .inr h]
  · rintro _ _ _ _ _ _ _ _ (⟨rfl, hℓ⟩ | h) -
    exacts [.inl ⟨rfl, by omega⟩, .inr h]
  · rintro _ _ _ _ _ _ _ _ _ _ (⟨rfl, hℓ⟩ | h) -
    exacts [.inl ⟨rfl, hℓ⟩, .inr h]
  · rintro _ _ _ _ _ _ _ _ _ _ _ _ (⟨rfl, hℓ⟩ | h) -
    exacts [.inr ⟨[], _, rfl, hℓ⟩, .inr (ext_cons h)]
  · rintro _ _ rs' r k _ (rfl | rfl) _ _ _ h -
    · exact below_pop (h.imp_right ext_cons) rfl
    · exact below_pop (.inr h) rfl
  · rintro _ _ _ _ _ (⟨rfl, hℓ⟩ | h) -
    exacts [.inl ⟨rfl, hℓ⟩, .inr h]
  · rintro _ rs' _ _ (⟨rfl, -⟩ | h) hs
    · simp [stopAt] at hs
    · exact h
  · rintro _ rs' ℓ' _ _ (⟨rfl, -⟩ | h) hs
    · simp [stopAt] at hs
    · exact .inr h

end PositionDescent

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
