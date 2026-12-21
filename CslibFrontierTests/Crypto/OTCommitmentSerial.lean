/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Crypto.Protocols.MPC.OTCommitment.CompleteSender.PolyTime
import CslibFrontier.Crypto.Protocols.MPC.OTCommitment.Program.PolyTime
import CslibFrontier.Crypto.Protocols.MPC.OTCommitment.SenderProgram.PolyTime
import CslibFrontier.Crypto.Protocols.MPC.OTCommitment.Serial.CompleteSender
import CslibFrontier.Crypto.Protocols.MPC.OTCommitment.Serial.Receiver
import CslibFrontier.Tactic.PPT

/-!
# Tests for OT commitment serial scheduling, session state machine, and growth contracts

Concrete boundary and negative witnesses for:
1. `Session.advance` / `completeSenderReal` / `completeSenderIdeal`: early open, excess tables,
   premature seal, terminal rejection of malformed first opening, and zero-round tie-false abort.
2. `Serial.world`: single consumption per row, duplicate pending table/seal abort, frozen
   selected component, `senderAdapter` routing, and `receiverAdapter` zero-round release/abort.
3. `decodeOpening` malformed-length rejection and non-existence of additive state-growth bounds for
   doubling / linear-padding PPT callbacks.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.OTCommitmentSerial

open Cslib Cslib.Probability Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.OTCommitment Cslib.Crypto.Protocols.Commitment
open Cslib.Crypto.Protocols.MPC.OTCommitment.Serial Turing.MultiTapeTM

/-! ### 1. Complete-sender session state machine and malformed-opening boundaries -/

private def commands : List (SenderOperation × List Bool) → FunctionOracleComp SenderOperation Unit
  | [] => pure ()
  | request :: rest => do
      let _ ← ProbOracleComp.query request
      commands rest

-- Early open ignored, excess table aborts, malformed retry terminal, premature seal stops.
example :
    Session.advance 0 (.open false, [])
      ((Session.initial.advance 0 (.open true, [])).advance 0 (.seal, [])) =
      { sealed := true, stopped := true, submission := some (false, []) } ∧
    Session.advance 0 (.seal, [])
      (Session.initial.advance 0 (.table (table false false), [])) = { stopped := true } ∧
    (Session.initial.advance 1 (.table (table false false), []) |>.advance 1 (.seal, [])
      |>.advance 1 (.open true, [true, true]) |>.advance 1 (.open false, [false, false])).submission
      = some (true, [true, true]) ∧
    (Session.initial.advance 1 (.seal, [])).stopped = true ∧
    Session.opening 1 { submission := some (false, []) } = none ∧
    Session.opening 1 { submission := some (false, [false, false, false]) } = none ∧
    decodeOpening 2 (some (true, [(false, true)])) = none ∧
    decodeOpening 1 (some (true, [(false, true), (false, true)])) = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Malformed first opening is terminal in real execution; zero-round ideal tie-false aborts `true`.
example :
    ProbComp.eval (completeSenderReal 1 (commands
      [(.table (table false false), []), (.seal, []), (.open true, [true, true]),
        (.open false, [false, false])])) =
      pure (Phased.Observation.receipt, .aborted, ()) ∧
    ProbComp.eval (completeSenderIdeal 0 (commands [(.seal, []), (.open true, [])])) =
      pure (Phased.Observation.receipt, .aborted, ()) ∧
    ProbComp.eval (completeSenderReal 0 (ProbOracleComp.sample (ProbComp.uniform Bool))) =
      (PMF.uniformOfFintype Bool).map (fun bit =>
        (Phased.Observation.idle, Phased.Observation.idle, bit)) := by
  refine ⟨?_, ?_, ?_⟩
  · let s : Session :=
      { tables := [table false false], sealed := true, stopped := true,
        submission := some (true, [true, true]) }
    have hs : sessionProgram 1 (commands
        [(.table (table false false), []), (.seal, []), (.open true, [true, true]),
          (.open false, [false, false])]) = pure ((), s) := rfl
    have ho (c : Fin 1 → Bool) :
        s.observation 1 (List.ofFn c) (selectedBits s.tables (List.ofFn c)) = .aborted := by
      cases hzero : c 0 <;>
        simp [s, Session.observation, Session.opening, selectedBits, openPairs, List.ofFn_succ,
          table, fin4ToBoolPair_boolPairToFin4, hzero]
    calc
      _ = (PMF.uniformOfFintype (Fin 1 → Bool)).map
          (fun _ => (Phased.Observation.receipt, Phased.Observation.aborted, ())) := by
        simp only [eval_completeSenderReal, hs, ProbComp.eval_pure, PMF.pure_bind,
          PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ho, PMF.map]; rfl
      _ = _ := PMF.map_const _ _
  · have hs : sessionProgram 0 (commands [(.seal, []), (.open true, [])]) =
        pure ((), { sealed := true, stopped := true, submission := some (true, []) }) := rfl
    simp [eval_completeSenderIdeal, hs, Session.receipt, Session.idealStore, Session.extracted,
      Session.opening, extractPairs, BitString.listStrictMajority, selectedBits, openPairs,
      Phased.observe]
  · simp [completeSenderReal, BitString.sampleList, ProbOracleComp.interpret_sample,
      OracleComp.run_interpret_lift, ProbComp.interpret_unifFin, Session.initial, Session.receipt,
      Session.observation]

/-! ### 2. Serial OT scheduling world and adapter tests -/

private def send (request : SenderOperation × List Bool) :
    ProbOracleComp (senderSpec ⊕ₒ receiverSpec) Unit :=
  ProbOracleComp.query (spec := senderSpec ⊕ₒ receiverSpec) (.inl request)

private def select (index : Fin 4) :
    ProbOracleComp (senderSpec ⊕ₒ receiverSpec) (Option Bool) :=
  ProbOracleComp.query (spec := senderSpec ⊕ₒ receiverSpec) (.inr (.select index))

private def inspect : ProbOracleComp (senderSpec ⊕ₒ receiverSpec)
    ((Phased.Observation × Phased.Observation) × Option (Bool × List Bool)) := do
  let observed ← ProbOracleComp.query (spec := senderSpec ⊕ₒ receiverSpec) (.inr .poll)
  let raw ← ProbOracleComp.query (spec := senderSpec ⊕ₒ receiverSpec) (.inr .readOpening)
  return (observed, raw)

private theorem ot_row (values : Fin 4 → Bool) (index : Fin 4) :
    ot14World () (Fin.cases values (fun _ => index)) =
      pure (Fin.cases () (fun _ => values index)) := rfl

private theorem answer_one (value : Bool) : (Fin.cases () (fun _ : Fin 1 => value) :
    (i : Fin 2) → ot14Spec.Answer () i) 1 = value := rfl

-- Single consumption per row, duplicate pending table abort, and frozen selected component.
example :
    (world 1).eval (do
      let before ← select 3
      send (.table (table true false), [])
      let first ← select 3
      let again ← select 2
      send (.seal, [])
      send (.open true, [false, true])
      let after ← select 2
      let view ← inspect
      return (before, first, again, after, view)) =
      pure (none, some true, none, none,
        ((Phased.Observation.receipt, .opened true), some (true, [false, true]))) ∧
    (world 1).eval (do
      send (.table (table false false), [])
      send (.table (table true true), [])
      let late ← select 0
      let view ← inspect
      return (late, view)) = pure (none, ((Phased.Observation.idle, .aborted), none)) ∧
    (world 1).eval (do
      send (.table (table false false), [])
      let _ ← select 1
      send (.seal, [])
      send (.open true, [false, true])
      let late ← select 0
      let view ← inspect
      return (late, view)) =
      pure (none, ((Phased.Observation.receipt, .aborted), some (true, [false, true]))) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Interactive.World.eval, send, select, inspect, ProbOracleComp.runWith_bind,
      world, handler, OracleComp.sumHandler, Store.send, Session.advance, Session.initial,
      Store.observations, Store.readOpening, Session.receipt, Session.observation, Session.opening,
      openPairs, ot_row, answer_one, table, fin4ToBoolPair]

-- `senderAdapter` and `receiverAdapter` route through the serial world cleanly.
example (release : Bool) :
    (world 0).eval (senderAdapter 0
      (commands [(.seal, []), (.open true, [false]), (.open false, [])])) =
      pure (Phased.Observation.receipt, .aborted, ()) ∧
    (world 0).eval
      (receiverAdapter (fun (_ : ℕ) (st : Bool × List Bool) =>
          (ProbComp.uniform Bool).map fun c => (boolPairToFin4 (c, st.1), (c, st.2)))
        (fun st a => pure (a, a :: st.2)) true 0 (false, [])
        (fun _ _ => pure (release, ()))
        (fun _ _ _ observed _ => pure observed)) =
      pure (Phased.Observation.receipt, if release then .opened true else .aborted,
        (Fin.elim0 : Fin 0 → Fin 4 × Bool), (false, []), (),
        if release then some (true, []) else none,
        if release then Phased.Observation.opened true else .aborted) := by
  refine ⟨?_, ?_⟩
  · rw [eval_senderAdapter]
    have hs : sessionProgram 0
        (commands [(.seal, []), (.open true, [false]), (.open false, [])]) =
        pure ((), { sealed := true, stopped := true, submission := some (true, [false]) }) := rfl
    simp [eval_completeSenderReal, hs, Session.receipt, Session.observation, Session.opening,
      selectedBits, openPairs]
  · rw [eval_receiverAdapter]
    cases release <;> simp [receiverReal, receiverCommit_zero, openingWord]

/-! ### 3. Iteration-growth contract boundary: PPT doubling callback lacks additive growth -/

private def doubling (bits : List Bool) (_ : Bool) : ProbComp (List Bool) := pure (bits ++ bits)

example : IsPPTOn (encProd encBits encBool) encBits (fun p => doubling p.1 p.2) ∧
    ¬ ∃ growth : ℕ, ∀ bits answer next,
      next ∈ (ProbComp.eval (doubling bits answer)).support →
      (encBits next).length ≤ (encBits bits).length + growth := by
  refine ⟨by unfold doubling; ppt, ?_⟩
  rintro ⟨growth, h⟩
  have h := h (List.replicate (growth + 1) false) false
    (List.replicate (growth + 1) false ++ List.replicate (growth + 1) false)
    (by simp [doubling])
  simp only [encBits_apply, List.length_append, List.length_replicate] at h
  omega

end CslibFrontierTests.Crypto.OTCommitmentSerial
