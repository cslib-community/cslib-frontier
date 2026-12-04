/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Lookup
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendCursor
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OnWords

/-!
# Transition lookup for a transcript control pass

The control pass has the current state, a bounded observation from the physical input
cursor, and the guessed work-symbol vector. Its transition request contains only the
description and these local values. In particular it contains neither the input word
nor the work-tape contents accumulated during the run.
-/

namespace Turing.MultiTapeTM.Universal.WorkTranscriptRow

open ComputableInO

/-- A request contains the framed description followed by the transition key. -/
public abbrev eLookupRequest : Desc × Key ↪ List Bool := encProd eDesc eKey

private theorem lookupRequest_inO :
    ComputableInO lookupAction eLookupRequest (encOption eAct)
      (fun r => ((eLookupRequest r).length + 1) ^ 3) (fun r => (eLookupRequest r).length) :=
  lookupAction_inO (ComputableInDegree.fst eDesc eKey).inO_one
    (ComputableInDegree.snd eDesc eKey).inO_one

/-- If the active state and guessed reads fit the description, the packed request length is
bounded by the description alone. The guess count is limited to the declared tape count. -/
public theorem length_lookupRequest_le (d : Desc) (q : ℕ) (inp : Option ℕ)
    (work : List (Option ℕ))
    (hq : q ≤ descLen d) (hi : inp.getD 0 ≤ descLen d + 1)
    (hn : work.length ≤ d.tapes) (hw : ∀ o ∈ work, o.getD 0 ≤ descLen d + 1) :
    (eLookupRequest (d, ⟨q, inp, work⟩)).length + 1 ≤ 8 * (descLen d + 1) ^ 2 := by
  have hni := length_eSym_le hi
  have hn' := hn.trans (tapes_le d)
  have hc := (length_cells_le hw).trans (Nat.mul_le_mul_right _ hn')
  simp only [eLookupRequest, length_encProd, eKey_apply, encUnary_apply,
    List.length_replicate, descLen] at *
  nlinarith

/-- The packed request is on the input tape of the word subroutine. Its other selected
work tapes are blank. -/
@[expose] public def lookupRegisters (scratch : ℕ) (r : Desc × Key) :
    Fin (scratch + 3) → List Bool :=
  Function.update (fun _ => []) (Fin.natAdd (scratch + 1) (0 : Fin 2)) (eLookupRequest r)

/-- A fixed native lookup works on embedded work registers. The input cursor, work-head
positions and unselected tapes stay where they started. Only the response register changes.
When the read vector is bounded by the description, so are the time and space of the lookup,
regardless of the input word's length or the already accumulated transcript. -/
public theorem exists_lookupAction :
    ∃ scratch, ∀ {K : ℕ} (registers : Fin (scratch + 3) ↪ Fin K),
      ∃ (State : Type) (_ : Finite State) (tm : MultiTapeTM K Bool State) (C : ℕ),
        ∀ (d : Desc) (q : ℕ) (inp : Option ℕ) (work : List (Option ℕ))
          {x : List Bool} (c : Cfg K Bool Unit x),
          q ≤ descLen d → work.length ≤ d.tapes →
          (∀ o ∈ work, o.getD 0 ≤ descLen d + 1) →
          (∀ i, c.workTapes (registers i) = tapeOfList (lookupRegisters scratch
            (d, ⟨q, inp.map (min (descLen d + 1)), work⟩) i)) →
          (∀ i, c.workTapePos (registers i) = 0) →
          let response := encOption eAct (lookupAction (d, ⟨q, inp, work⟩))
          let size := 8 * (descLen d + 1) ^ 2
          RunsBetween tm c
            { c with
              workTapes := Function.update c.workTapes (registers ((Fin.last scratch).castAdd 2))
                (tapeOfList response) }
            (C * (size ^ 3 + size + 1) + 6) ((3 * C + 2) * size + 3 * scratch + 18 + K) := by
  obtain ⟨b, ⟨k, State, _, tm, htm⟩, hsize⟩ := Internal.NormalForm.inO lookupRequest_inO
  let body := (tm.onWords true).freezeInput
  refine ⟨k, fun {K} e => ⟨_, inferInstance, body.extendTapes e, b, ?_⟩⟩
  intro d q inp work x c hq hn hw hwords hhead
  let clipped := inp.map (min (descLen d + 1))
  let r : Desc × Key := (d, ⟨q, clipped, work⟩)
  let response := encOption eAct (lookupAction (d, ⟨q, inp, work⟩))
  have heq : encOption eAct (lookupAction r) = response :=
    congrArg (encOption eAct) (lookupAction_clip d q inp work)
  have hrun := (htm r).runsBetween_onWords_embed true e c hwords hhead
  change RunsBetween _ c
    { c with
      workTapes := Function.update c.workTapes (e ((Fin.last k).castAdd 2))
        (tapeOfList (encOption eAct (lookupAction r))) } _ _ at hrun
  rw [heq] at hrun
  have hclip : clipped.getD 0 ≤ descLen d + 1 := by
    cases inp with
    | none => exact Nat.zero_le _
    | some a => exact Nat.min_le_left _ _
  have hrequest := length_lookupRequest_le d q clipped work hq hclip hn hw
  change (eLookupRequest r).length + 1 ≤ _ at hrequest
  have hresp : response.length ≤ b * ((eLookupRequest r).length + 1) := by
    rw [← heq]
    exact hsize r
  let size := 8 * (descLen d + 1) ^ 2
  change _ ≤ size at hrequest
  have hp := Nat.pow_le_pow_left hrequest 3
  have hlen : (eLookupRequest r).length ≤ size := (Nat.le_succ _).trans hrequest
  have hlarge := Nat.mul_le_mul_left b hrequest
  have hsmall := hresp.trans hlarge
  refine hrun.mono ?_ ?_
  · have hh := Nat.mul_le_mul_left b (Nat.add_le_add_right hp 1)
    have h := Nat.add_le_add_right (Nat.add_le_add hh hsmall) 6
    convert h using 1
    ring
  · have h := Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add hlarge (Nat.mul_le_mul_left 2 hlen))
        (Nat.mul_le_mul_left 2 hsmall))
      (show 3 * k + 18 + (K - (k + 3)) ≤ 3 * k + 18 + K from Nat.add_le_add_left
        (Nat.sub_le _ _) _)
    change b * ((eLookupRequest r).length + 1) + 2 * (eLookupRequest r).length +
      2 * response.length + 3 * k + 18 + (K - (k + 3)) ≤
        (3 * b + 2) * size + 3 * k + 18 + K
    rw [show (3 * b + 2) * size = b * size + 2 * size + 2 * (b * size) by ring]
    omega

end Turing.MultiTapeTM.Universal.WorkTranscriptRow
