/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine.Call
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Tactic.Space

/-!
# Native space certificates for same-input calls

The composite stores a caller state or a suspended caller paired with a callee state, encoded by
`Turing.QueryMachine.encWithCalls`. These component certificates charge that compact encoded
state, independently of the original read-only input. Calls return the callee state; they do not
accumulate its output stream.
-/

public section

namespace Turing.QueryMachine

open MultiTapeTM MultiTapeTM.ComputableInSpace

variable {σ τ : Type} (M : QueryMachine σ) (N : QueryMachine τ)
  (request : σ → Option τ) (resume : σ → τ → σ)
  (encS : σ ↪ List Bool) (encT : τ ↪ List Bool)

/-- The encoding of the states of `M.withCalls N request resume`: one tag bit, then either a
caller state (`.inl s`) or a suspended caller paired with the callee state (`.inr (s, t)`), with
the caller framed. -/
abbrev encWithCalls : σ ⊕ (σ × τ) ↪ List Bool := encSum encS (encProd encS encT)

/-- A caller state pays only its payload and the sum tag. -/
theorem withCalls_encoding_inl_length (s : σ) :
    (encWithCalls encS encT (.inl s)).length = (encS s).length + 1 := rfl

/-- A suspended call stores one caller and one callee, with explicit framing overhead. -/
theorem withCalls_encoding_inr_length (s : σ) (t : τ) :
    (encWithCalls encS encT (.inr (s, t))).length =
      2 * (encS s).length + (encT t).length + 2 := by
  simp only [encSum_inr, List.length_cons, length_encProd]
  omega

/-- The composite halt test uses only the caller's halt test. -/
theorem withCalls_halted_inSpace
    (hhalted : ComputableInSpace M.halted encS encBool fun s => (encS s).length) :
    ComputableInSpace (M.withCalls N request resume).halted
      (encWithCalls encS encT) encBool
      (fun s => (encWithCalls encS encT s).length) := by
  exact (sumElim hhalted
    (budget_const (encIn := encProd encS encT) false)).of_enc_eq
      fun s => by cases s <;> rfl

/-- Only the caller contributes the final output word. -/
theorem withCalls_finish_inSpace
    (hfinish : ComputableInSpace M.finish encS encBits fun s => (encS s).length) :
    ComputableInSpace (M.withCalls N request resume).finish
      (encWithCalls encS encT) encBits
      (fun s => (encWithCalls encS encT s).length) := by
  exact (sumElim hfinish
    (budget_const (encIn := encProd encS encT) [])).of_enc_eq
      fun s => by cases s <;> rfl

/-- A call queries the original input through its active machine, without copying that input. -/
theorem withCalls_query_inSpace
    (hqueryM : ComputableInSpace M.query encS encNat fun s => (encS s).length)
    (hqueryN : ComputableInSpace N.query encT encNat fun t => (encT t).length)
    (hrequest : ComputableInSpace request encS (encSilentOption encT)
      fun s => (encS s).length) :
    ComputableInSpace (M.withCalls N request resume).query
      (encWithCalls encS encT) encNat
      (fun s => (encWithCalls encS encT s).length) := by
  have hleft := budget_comp_linear
    (optionElimSnd hqueryM (budget_const (encIn := encProd encS encT) (encB := encNat) 0))
    (by space : ComputableInSpace (fun s => (s, request s)) encS
      (encProd encS (encSilentOption encT)) fun s => (encS s).length)
  refine (sumElim hleft (budget_comp_linear hqueryN (snd encS encT))).of_enc_eq ?_
  rintro (s | ⟨s, t⟩)
  · cases h : request s <;> simp [withCalls, h]
  · rfl

/-- The callee output stream is discarded, so only ordinary caller steps emit. -/
theorem withCalls_emit_inSpace
    (hemit : ComputableInSpace M.emit (encStateRead encS) encBits
      fun p => (encStateRead encS p).length)
    (hrequest : ComputableInSpace request encS (encSilentOption encT)
      fun s => (encS s).length) :
    ComputableInSpace (M.withCalls N request resume).emit
      (encStateRead (encWithCalls encS encT)) encBits
      (fun p => (encStateRead (encWithCalls encS encT) p).length) := by
  let encSB := encProd encS (encSilentOption encBool)
  have hleft := budget_comp_linear
    (optionElimSnd hemit (budget_const (encIn := encProd encSB encT) (encB := encBits) []))
    (by space : ComputableInSpace (fun p : σ × Option Bool => (p, request p.1)) encSB
      (encProd encSB (encSilentOption encT)) fun p => (encSB p).length)
  refine (sumElimFst hleft (budget_const (encB := encBits) [])).of_enc_eq ?_
  rintro ⟨s | ⟨s, t⟩, b⟩
  · cases h : request s <;> simp [withCalls, h]
  · rfl

/-- Entering, running and returning from a call preserve linear compact-state space. -/
theorem withCalls_next_inSpace
    (hnextM : ComputableInSpace M.next (encStateRead encS) encS
      fun p => (encStateRead encS p).length)
    (hnextN : ComputableInSpace N.next (encStateRead encT) encT
      fun p => (encStateRead encT p).length)
    (hhaltedN : ComputableInSpace N.halted encT encBool fun t => (encT t).length)
    (hrequest : ComputableInSpace request encS (encSilentOption encT)
      fun s => (encS s).length)
    (hresume : ComputableInSpace (fun p : σ × τ => resume p.1 p.2)
      (encProd encS encT) encS fun p => (encProd encS encT p).length) :
    ComputableInSpace (M.withCalls N request resume).next
      (encStateRead (encWithCalls encS encT)) (encWithCalls encS encT)
      (fun p => (encStateRead (encWithCalls encS encT) p).length) := by
  let encSB := encProd encS (encSilentOption encBool)
  let encST := encProd encS encT
  have hleft := budget_comp_linear
    (optionElimSnd (budget_sumInl (encC := encST) hnextM)
      (by space : ComputableInSpace (fun p : (σ × Option Bool) × τ =>
        (Sum.inr (p.1.1, p.2) : σ ⊕ (σ × τ))) (encProd encSB encT) (encSum encS encST)
        fun p => (encProd encSB encT p).length))
    (by space : ComputableInSpace (fun p : σ × Option Bool => (p, request p.1)) encSB
      (encProd encSB (encSilentOption encT)) fun p => (encSB p).length)
  have hright : ComputableInSpace (fun p : (σ × τ) × Option Bool =>
      if N.halted p.1.2 then (Sum.inl (resume p.1.1 p.1.2) : σ ⊕ (σ × τ))
      else Sum.inr (p.1.1, N.next (p.1.2, p.2)))
      (encProd encST (encSilentOption encBool)) (encSum encS encST)
      fun p => (encProd encST (encSilentOption encBool) p).length := by
    space
  refine (sumElimFst hleft hright).of_enc_eq ?_
  rintro ⟨s | ⟨s, t⟩, b⟩
  · cases h : request s <;> simp [withCalls, h, encST]
  · rfl

end Turing.QueryMachine
