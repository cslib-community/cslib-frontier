/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.OTCommitment.CompleteSender
public import CslibFrontier.Crypto.Protocols.MPC.OTCommitment.SenderProgram.PolyTime
public import CslibFrontier.Computability.Probabilistic.OracleSimulation
public import CslibFrontier.Computability.Probabilistic.QueryBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Tactic.RealizePPT

/-!
# Native complete-sender execution

The adversary is one globally certified word-oracle program. Its actual input contains the unary
round count and charged auxiliary input. Only the session handler has a storage-growth proof;
there is no premise about intermediate states or callbacks inside the adversary.

## Main definitions

* `encSession`: honest list encoding of the retained tables and first opening attempt.

## Main results

* `sessionProgram_isPPT`: efficient interpretation of a complete adversary with constant replies.
* `completeSender_isPPT`: both actual complete executions are strict PPT, including full output.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.OTCommitment

open Probability Turing.MultiTapeTM Crypto.Protocols.Commitment

/-- Encoding of a single-session state as the tuple of its fields: the tables as a list of
`Fin 4 → Bool` values (each framed), the sealed and stopped flags, then the first opening attempt as
an optional framed pair of a bit and a bit word. The fixed table carrier and every byte of the
unbounded opening word are charged. -/
enc_structure encSession : Session where
  tables : (encList (encFinEnum (Fin 4 → Bool))), sealed : encBool, stopped : encBool,
  submission : (encSilentOption (encProd encBool encBits))

private theorem sessionAdvance_polyTime :
    ComputableInPolyTime
      (fun p : ℕ × (SenderOperation × List Bool) × Session => p.2.2.advance p.1 p.2.1)
      (encProd encUnary (encProd (encProd (encFinite SenderOperation) encBits) encSession))
      encSession := by
  refine ComputableInPolyTime.finite_cases
    (tag := fun p : ℕ × (SenderOperation × List Bool) × Session => p.2.1.1)
    (branch := fun op p => p.2.2.advance p.1 (op, p.2.1.2))
    (show ComputableInPolyTime _ _ (encFinite SenderOperation) by fun_prop) ?_
  intro op
  cases op <;> unfold Session.advance <;> fun_prop

private theorem sessionAdvance_length (k : ℕ) (request : SenderOperation × List Bool)
    (s : Session) :
    (encSession (s.advance k request)).length ≤
      (encSession s).length + 2 * request.2.length + 64 := by
  rcases request with ⟨op, word⟩
  cases hs : s.stopped <;> cases hc : s.sealed <;> cases op <;>
    simp only [Session.advance, hs, hc, Bool.false_eq_true, ite_false, ite_true]
  all_goals first
    | omega
    | (try split) <;>
        simp only [encSession_apply, length_encProd,
          encBool_apply, List.length_cons, List.length_nil, encSilentOption_none,
          encSilentOption_some, encBits_apply,
          encList_append, encList_cons, encList_nil, List.length_append, length_delimit]
  all_goals try omega
  rename_i values hlt
  have h := length_encFinEnum_lt values
  norm_num [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  omega

/-- A complete globally oracle-PPT sender is efficient under the real constant-reply interface.
The unary round count is part of the actual adversary input. No local adversary-state bound is
assumed: the global certificate already charges all of its internal computation and queries. -/
theorem sessionProgram_isPPT {Input Output : Type}
    (input : Input ↪ List Bool) (output : Output ↪ List Bool)
    (program : (ℕ × Input) → WordOracleComp SenderOperation Output)
    (hprogram : IsOraclePPTOn (encProd encUnary input) output program) :
    IsPPTOn (encProd encUnary input) (encProd output encSession)
      (fun p => sessionProgram p.1 (program p)) := by
  apply hprogram.run_interpret_preprocess
    (operationEncoding := encFinite SenderOperation)
    (prepare := id) (initial := fun _ => Session.initial)
    (resources := fun _ word => 2 * word.length + 64)
    (by fun_prop) ?_ (by fun_prop) (fun _ _ => True) (by simp) (by fun_prop) ?_
  · apply ComputableInPolyTime.isPPTOn
    exact (ComputableInPolyTime.const ([] : List Bool)).prod
      (sessionAdvance_polyTime.comp (g := fun p :
        (ℕ × Input) × (SenderOperation × List Bool) × Session => (p.1.1, p.2)) (by fun_prop))
  · intro a request state _ result hresult
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hresult
    subst result
    refine ⟨trivial, by simp, ?_⟩
    simpa only [Nat.add_assoc] using sessionAdvance_length a.1 request state

private theorem sessionOpening_polyTime :
    ComputableInPolyTime (fun p : ℕ × Session => p.2.opening p.1)
      (encProd encUnary encSession)
      (encSilentOption (encProd encBool encOpeningPairs)) := by
  realize_ppt [Session.opening]

private theorem sessionExtracted_polyTime :
    ComputableInPolyTime Session.extracted encSession encBool := by
  have := extractPairs_polyTime
  realize_ppt [Session.extracted]

private noncomputable def completeSenderPost {Input Output : Type} (ideal : Bool)
    (program : (ℕ × Input) → WordOracleComp SenderOperation Output) (p : ℕ × Input) :
    ProbComp (Phased.Observation × Phased.Observation × Output) := do
  let (out, s) ← sessionProgram p.1 (program p)
  let choices ← BitString.sampleList p.1
  return (s.receipt, if ideal then
    Phased.observe (s.idealStore p.1 choices (selectedBits s.tables choices))
    else s.observation p.1 choices (selectedBits s.tables choices), out)

private theorem completeSenderPost_isPPT {Input Output : Type} (ideal : Bool)
    (input : Input ↪ List Bool) (output : Output ↪ List Bool)
    (program : (ℕ × Input) → WordOracleComp SenderOperation Output)
    (hprogram : IsOraclePPTOn (encProd encUnary input) output program) :
    IsPPTOn (encProd encUnary input)
      (encProd (encFinite Phased.Observation) (encProd (encFinite Phased.Observation) output))
      (completeSenderPost ideal program) := by
  have := sessionProgram_isPPT input output program hprogram
  have := selectedBits_polyTime
  have := sessionOpening_polyTime
  have := openPairs_polyTime
  have := sessionExtracted_polyTime
  unfold completeSenderPost
  simp only [Session.receipt, Session.idealStore, Session.observation]
  realize_ppt

/-- Both actual complete executions are uniformly strict PPT from the adversary's existing
global certificate alone. Unary `k`, all auxiliary input, query words, internal computation,
the honest handler's storage and the complete output are charged. -/
theorem completeSender_isPPT {Input Output : Type}
    (input : Input ↪ List Bool) (output : Output ↪ List Bool)
    (program : (ℕ × Input) → WordOracleComp SenderOperation Output)
    (hprogram : IsOraclePPTOn (encProd encUnary input) output program) :
    IsPPTOn (encProd encUnary input)
        (encProd (encFinite Phased.Observation) (encProd (encFinite Phased.Observation) output))
        (fun p => completeSenderReal p.1 (program p)) ∧
      IsPPTOn (encProd encUnary input)
        (encProd (encFinite Phased.Observation) (encProd (encFinite Phased.Observation) output))
        (fun p => completeSenderIdeal p.1 (program p)) := by
  constructor
  · refine (completeSenderPost_isPPT false input output program hprogram).congr fun p => ?_
    simp [completeSenderPost, eval_completeSenderReal, ProbComp.eval_bind,
      BitString.eval_sampleList, BitString.uniformList, PMF.map, PMF.bind_bind, Function.comp_def]
  · refine (completeSenderPost_isPPT true input output program hprogram).congr fun p => ?_
    simp [completeSenderPost, eval_completeSenderIdeal, ProbComp.eval_bind,
      BitString.eval_sampleList, BitString.uniformList, PMF.map, PMF.bind_bind, Function.comp_def]

end Cslib.Crypto.Protocols.MPC.OTCommitment
