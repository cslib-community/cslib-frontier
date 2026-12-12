/-
Copyright (c) 2026 Luka Uljaj, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luka Uljaj, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Base
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Occurrences

/-!
# Consistency constraints for the host stations

Adapted from Luka Uljaj's rolling-die-np, commit
e66bec0db4b21567cfb6b5411a1b718ccc0cec54, DiceReduction/PlesnikDirect.lean.
-/

@[expose] public section

namespace Cslib.Complexity.Plesnik.Base

variable {m n r k : ℕ}
open SlotGraph Layout

/-- The coupling joining a literal site directly to its signed variable branch. -/
def literalLink (F : Formula n) (o : Occurrence F) : Coupling (Branch F.length r n) :=
  let l := target F o
  ((.literal o.1 o.2, false), (.variable l.1 l.2, true))

/-- The coupling that forces the two signs of a variable to have opposite selections. -/
def variableLink (x : Fin n) : Coupling (Branch m r n) :=
  ((.variable x true, false), (.variable x false, false))

/-- The coupling that forces opposite selections at the two spare branches. -/
def spareLink : Coupling (Branch m r n) := ((.spare true, false), (.spare false, false))

/-- The patch list with a direct coupling for each occurrence and a coupling for each sign pair. -/
def directProgram (F : Formula n) (r : Nat) : List (Patch (Branch F.length r n)) :=
  ((occurrences F).map fun o => .single (literalLink F o)) ++
  ((List.finRange n).map fun x => .single (variableLink x)) ++ [.single spareLink]

theorem occurrences_all (F : Formula n) (o : Occurrence F) : o ∈ occurrences F := by
  exact List.mem_flatMap.mpr ⟨o.1, List.mem_ofFn.mpr ⟨_, rfl⟩,
    List.mem_map.mpr ⟨o.2, List.mem_ofFn.mpr ⟨_, rfl⟩, rfl⟩⟩

theorem direct_valid (F : Formula n) (r : Nat) : ∀ op ∈ directProgram F r, op.Valid := by
  intro op stored
  simp only [directProgram, List.mem_append, List.mem_map, List.mem_singleton] at stored
  rcases stored with (⟨o, _, rfl⟩|⟨x, _, rfl⟩)|rfl
  all_goals intro eq; cases eq

/-- Each occurrence has the same selection as its signed variable branch. -/
def LiteralConsistency (F : Formula n) (p : Branch F.length r n → Bool) : Prop :=
  ∀ o : Occurrence F, p (.literal o.1 o.2) = p (.variable (target F o).1 (target F o).2)

/-- Each variable's two signed branches and the two spare branches have opposite selections. -/
def VarConsistency (p : Branch m r n → Bool) : Prop :=
  (∀ x, p (.variable x true) ≠ p (.variable x false)) ∧ p (.spare true) ≠ p (.spare false)

theorem literal_link_iff (F : Formula n) (o : Occurrence F) (p : Branch F.length r n → Bool) :
    agrees p (literalLink F o) ↔ p (.literal o.1 o.2) = p (.variable (target F o).1 (target F
      o).2) := by
  dsimp [agrees, selected, literalLink]
  cases p (.literal o.1 o.2) <;> cases p (.variable (target F o).1 (target F o).2) <;> decide

theorem variable_link_iff (p : Branch m r n → Bool) (x : Fin n) :
    agrees p (variableLink x) ↔ p (.variable x true) ≠ p (.variable x false) := by
  dsimp [agrees, selected, variableLink]
  cases p (.variable x true) <;> cases p (.variable x false) <;> decide

theorem spare_link_iff (p : Branch m r n → Bool) :
    agrees p spareLink ↔ p (.spare true) ≠ p (.spare false) := by
  dsimp [agrees, selected, spareLink]
  cases p (.spare true) <;> cases p (.spare false) <;> decide

theorem direct_checks (F : Formula n) (p : Branch F.length r n → Bool) :
    (∀ op ∈ directProgram F r, op.Satisfied p) ↔ LiteralConsistency F p ∧ VarConsistency p := by
  simp only [directProgram, List.forall_mem_append, List.forall_mem_map, List.forall_mem_singleton,
    Patch.Satisfied, literal_link_iff, variable_link_iff, spare_link_iff]
  constructor
  · rintro ⟨⟨occ, var⟩, spare⟩
    exact ⟨fun o => occ o (occurrences_all _ _), fun x => var x (List.mem_ofFn.mpr ⟨x, rfl⟩), spare⟩
  · rintro ⟨occ, var, spare⟩
    exact ⟨⟨fun o _ => occ o, fun x _ => var x⟩, spare⟩

theorem formula_modes (F : Formula n) (r : Nat) :
    (∃ p : Branch F.length r n → Bool, ClausesHold p ∧ LiteralConsistency F p ∧ VarConsistency p) ↔
      ∃ v, satisfies v F := by
  constructor
  · rintro ⟨p, nonzero, links, opposite, _⟩
    refine ⟨fun x => p (.variable x true),?_⟩
    intro C mem
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp mem
    let k : Fin F.length := ⟨j, hj⟩
    obtain ⟨i, yes⟩ := nonzero k
    let l := F[j] i
    have lit : p (.variable l.1 l.2) = true := (links (k, i)).symm.trans yes
    have diff := opposite l.1
    refine ⟨i,?_⟩
    change p (.variable l.1 true) = l.2
    cases s : l.2 <;> cases a : p (.variable l.1 true) <;> cases b : p (.variable l.1 false) <;>
      simp_all
  · rintro ⟨v, yes⟩
    let p : Branch F.length r n → Bool
      | .literal j i => v (F[j.val] i).1 == (F[j.val] i).2
      | .relay _ => false
      | .variable x s => v x == s
      | .spare s => s
    refine ⟨p,?_, fun _ => rfl, fun x => ?_, by change true ≠ false; decide⟩
    · intro j
      obtain ⟨i, h⟩ := yes F[j.val] (List.getElem_mem _)
      exact ⟨i, beq_iff_eq.mpr h⟩
    · change (v x == true) ≠ (v x == false)
      cases v x <;> decide

end Cslib.Complexity.Plesnik.Base
