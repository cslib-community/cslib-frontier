/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Computability.Circuit.Boolean.KtTournament.KwProtocol

/-!
# Client Tests for `KwProtocol`
-/

namespace CslibFrontierTests.Computability.Circuit.Boolean.KtTournament.KwProtocol

open Cslib.Circuits.Boolean.KtTournament

/-- Unsimplified negative-constant witness `¬(x₀ ∨ false)` checking gate-level round-trip,
NOT-count bound, `pruneConst` constant elimination/soundness, `toDagProtocol_solves`, and odd
inversion swap walk. -/
example :
    let negConstCircuit : NotCircuit 1 4 :=
      { gates := fun k =>
          match k.val, k.isLt with
          | 0, _ => .input ⟨0, by decide⟩
          | 1, _ => .const false
          | 2, _ => .or ⟨0, by decide⟩ ⟨1, by decide⟩
          | 3, _ => .not ⟨2, by decide⟩
        outputs := [⟨3, by decide⟩] }
    let f : (Fin 1 → Bool) → Bool := fun x => !x 0
    have hcomp : ∀ x, negConstCircuit.evalWire x ⟨3, by decide⟩ = f x := fun x => by
      rw [NotCircuit.evalWire_eq_match]
      change (!negConstCircuit.evalWire x ⟨2, by decide⟩) = !x 0
      rw [NotCircuit.evalWire_eq_match]
      change (!(negConstCircuit.evalWire x ⟨0, by decide⟩ ||
        negConstCircuit.evalWire x ⟨1, by decide⟩)) = !x 0
      rw [NotCircuit.evalWire_eq_match, NotCircuit.evalWire_eq_match]
      change (!(x ⟨0, by decide⟩ || false)) = !x 0
      rw [Bool.or_false]
      rfl
    let P := circuitToKw negConstCircuit ⟨3, by decide⟩ f hcomp
    let P' := pruneConst P
    (∀ k : Fin 4, (kwToCircuit P).gates k = negConstCircuit.gates k) ∧
    (kwToCircuit P).notCount ≤ negConstCircuit.notCount ∧
    P'.dag.nodes ⟨1, by decide⟩ = .const false ∧
    (∀ x, (kwToCircuit P').evalWire x P'.dag.root = f x) ∧
    (∃ i, Cslib.Communication.DiffersAt (fun _ : Fin 1 => false) (fun _ : Fin 1 => true) i) ∧
    (∃ ps i σe, KwWalk P (fun _ => false) (fun _ => true) P.dag.root .pos ps i σe ∧
      Odd ps.length) := by
  intro negConstCircuit f hcomp P P'
  refine ⟨kwToCircuit_circuitToKw_gates negConstCircuit ⟨3, by decide⟩ f hcomp,
    kwToCircuit_notCount_le P, ?_, kwToCircuit_computes P', ?_, ?_⟩
  · refine pruneConst_nodes_eq_false P ⟨1, by decide⟩ ⟨fun x hx => ?_, fun y hy => ?_⟩
    · rw [circuitToKw_rectA_iff] at hx
      have hval := hx.2
      rw [NotCircuit.evalWire_eq_match] at hval
      cases hval
    · rw [circuitToKw_rectB_iff] at hy
      have hval := hy.2
      rw [NotCircuit.evalWire_eq_match] at hval
      cases hval
  · exact (P.toDagProtocol_solves.exists_run_eq (by decide) (by decide)).imp fun _ h => h.2
  · obtain ⟨ps, i, σe, hw⟩ := exists_kwWalk P (x := fun _ => false) (y := fun _ => true)
      (by decide) (by decide)
    exact ⟨ps, i, σe, hw, kwWalk_odd_of_le (fun _ => Bool.false_le _) hw⟩

end CslibFrontierTests.Computability.Circuit.Boolean.KtTournament.KwProtocol
