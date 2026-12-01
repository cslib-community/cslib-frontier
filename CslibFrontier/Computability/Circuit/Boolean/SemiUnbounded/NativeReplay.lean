/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.ProofTreeReplay
public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.ReplayQuery
import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.GateAnswer
import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.WeightGenerator
import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.CompilerParametersSpace
import CslibFrontier.Computability.Machines.AuxPDA.StackTransfer
import CslibFrontier.Computability.Machines.AuxPDA.PrefixQuery
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.WorkWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WordMoves
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import Mathlib.Tactic.FinCases
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size

/-!
# Native proof-tree replay for semi-unbounded circuits

A counting auxiliary pushdown automaton stores pending gates in fixed-width Boolean stack frames.
It inspects each gate using bounded compiled queries, pushes both children of a binary AND in replay
order, and uses one branch per fixed-width OR choice. The stack potential bounds all visits, while
the replay trace identifies each tree of a given weight and is unique at an isolated minimum.

`ReplayVisitLayout` identifies the retained registers and scratch tapes. `ReplayVisitReady`
describes a prepared visit, including the pending stack and reset head positions. For a compiled
circuit family, `exists_compiledReplayRoot` supplies one finite replay machine with a polynomial
all-branches clock and logarithmic workspace. `replayReports` relates its successful traces to
the accumulated tree weight.
-/

public section

namespace Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit

open _root_.Turing _root_.Turing.CountingAuxPDA
open Cslib.BitString

variable {N k : ℕ} {input : List Bool}

/-- A prepared reversed gate frame is pushed by the native machine in one pass. The original
stack is retained and only the designated work head moves, to the end of the frame. -/
private theorem pushGateFrame_runBranch (tape : Fin k) (cfg : AuxPDA.Cfg k Bool Bool Unit input)
    (g : Fin N) (pending : List (Fin N)) (hstate : cfg.tapes.state = some ())
    (hstack : cfg.stack = pendingGateBits pending)
    (hword : ∀ j ≤ N.size,
      cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (j : ℤ)) =
        (finWord g).reverse[j]?) :
    ∃ out, (pushWorkWord tape).runBranch cfg (List.replicate (N.size + 1) 0) = some out ∧
      out.Halted ∧ out.stack = pendingGateBits (g :: pending) ∧
        out.tapes.workTapes = cfg.tapes.workTapes ∧
        out.tapes.workTapePos = Function.update cfg.tapes.workTapePos tape
          (cfg.tapes.workTapePos tape + (N.size : ℤ)) ∧
        out.tapes.inputPos = cfg.tapes.inputPos ∧ out.tapes.output = cfg.tapes.output := by
  let frame := finWord g
  have hlen : frame.reverse.length = N.size := by
    rw [List.length_reverse]
    exact length_finWord g
  have h := pushWorkWord_runBranch tape cfg frame.reverse hstate
    (by simpa only [hlen] using hword)
  rw [hlen] at h
  exact ⟨_, h, rfl, by simp [pendingGateBits, hstack, frame], rfl, rfl, rfl, rfl⟩

open MultiTapeTM in
/-- Pop a gate frame into the marked register and rewind its head for inspection. -/
private noncomputable def popGateRegister (tape : Fin k) :
    CountingAuxPDA k Bool Bool (Unit ⊕ RewindWorkState) :=
  (popWorkWord tape).seq (rewindAuxWorkWord tape)

open MultiTapeTM in
/-- Popping and rewinding a gate offers at most one transition per configuration. -/
private theorem popGateRegister_actions_length_le_one (tape : Fin k)
    (cfg : AuxPDA.Cfg k Bool Bool (Unit ⊕ RewindWorkState) input) :
    ((popGateRegister tape).actions cfg).length ≤ 1 :=
  seq_actions_length_le_one (popWorkWord tape) (rewindAuxWorkWord tape)
    (popWorkWord_actions_length_le_one tape) (rewindAuxWorkWord_actions_length_le_one tape) cfg

open MultiTapeTM in
/-- The popped gate becomes a complete binary word with its head at cell zero.
The other work tapes, input cursor, and pending gate frames below the popped frame are preserved.
The pop and rewind use a single complete trace, within `2 * N.size + 3` transitions. -/
private theorem popGateRegister_runBranch (tape : Fin k) (cfg : AuxPDA.Cfg k Bool Bool Unit input)
    (g : Fin N) (pending : List (Fin N)) (marks : List Bool)
    (hlen : marks.length = N.size) (hstate : cfg.tapes.state = some ())
    (hstack : cfg.stack = pendingGateBits (g :: pending))
    (hmarks : cfg.tapes.workTapes tape = tapeOfList marks)
    (hhead : cfg.tapes.workTapePos tape = 0) :
    let entry := Sequential.left (rewindAuxWorkWord tape) cfg
    let word := finWord g
    let finish : AuxPDA.Cfg k Bool Bool (Unit ⊕ RewindWorkState) input :=
      ⟨{ cfg.tapes.withState none with
        workTapes := Function.update cfg.tapes.workTapes tape (tapeOfList word) },
        pendingGateBits pending⟩
    (popGateRegister tape).HaltsWithin (2 * N.size + 3) entry ∧
      ∃! trace, (popGateRegister tape).runBranch entry trace = some finish := by
  let word := finWord g
  have hw : word.length = N.size :=
    length_finWord g
  let mid : AuxPDA.Cfg k Bool Bool Unit input :=
    ⟨{ cfg.tapes with
      state := none
      workTapes := Function.update cfg.tapes.workTapes tape (tapeOfList word)
      workTapePos := Function.update cfg.tapes.workTapePos tape (word.length : ℤ) },
      pendingGateBits pending⟩
  have hmarks' : ∀ j < word.length,
      (cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (j : ℤ))).isSome := by
    intro j hj
    rw [hmarks, hhead, zero_add, tapeOfList_ofNat,
      List.getElem?_eq_getElem (by simpa only [hw, hlen] using hj)]
    rfl
  have hblank : cfg.tapes.workTapes tape
      (cfg.tapes.workTapePos tape + (word.length : ℤ)) = none := by
    rw [hmarks, hhead, zero_add, tapeOfList_ofNat, List.getElem?_eq_none_iff, hlen, hw]
  have hpop : (popWorkWord tape).runBranch cfg (List.replicate (word.length + 1) 0) =
      some mid := by
    have hr := popWorkWord_runBranch tape cfg word (pendingGateBits pending) hstate
      (by simpa only [word, pendingGateBits, List.flatMap_cons] using hstack) hmarks' hblank
    simpa only [hmarks, hhead, zero_add,
      CopyBlock.writeBlock_tapeOfList marks word (hlen.trans hw.symm), mid] using hr
  obtain ⟨rewindTrace, ⟨htime, hrewind⟩, _⟩ := rewindAuxWorkWord_runBranch tape mid word
    word.length (Function.update_self _ _ _) (Function.update_self _ _ _) le_rfl
  have hfull := Sequential.runBranch_append (popWorkWord tape) (rewindAuxWorkWord tape)
    hpop rfl hrewind
  simp only [mid, Function.update_idem,
    show Function.update cfg.tapes.workTapePos tape 0 = cfg.tapes.workTapePos by
      rw [← hhead, Function.update_eq_self],
    Sequential.right, Cfg.withState, Cfg.mapState, Option.map_none] at hfull
  have hdet := popGateRegister_actions_length_le_one (input := input) tape
  have hc := haltsWithin_of_runBranch_of_actions_length_le_one _ hdet hfull rfl
  refine ⟨hc.mono ?_, _, hfull, fun _ hr =>
    runBranch_unique_of_actions_length_le_one _ hdet hr hfull rfl rfl⟩
  simp only [List.length_append, List.length_replicate]
  omega

/-! ## Gate visit controller -/

/-- Work tapes shared by the native gate visit and its query phases.
A caller prepares the popped-frame interval before entering the visit. -/
structure GateVisitTapes (k : ℕ) where
  /-- The marked interval into which the popped gate is read. -/
  frame : Fin k
  /-- The reversed frame of the left or sole AND child. -/
  left : Fin k
  /-- The reversed frame of the right AND child. -/
  right : Fin k
  /-- The marked interval in which an OR child word is guessed. -/
  guess : Fin k
  /-- A flag whose false value tells the surrounding replay loop to reject. -/
  status : Fin k
  /-- The first three gate-kind bits at three work heads, in code order. -/
  tagBits : Fin 3 → Fin k

/-- Read the gate-kind prefix using the tags of `encGateKind`, with payloads omitted.
A missing prefix bit required by the tag selects rejection. -/
private def gateVisitKind (tapes : GateVisitTapes k) (_ : Option Bool) (work : Fin k → Option Bool)
    (_ : Option Bool) : GateKind Unit :=
  match work (tapes.tagBits 0), work (tapes.tagBits 1), work (tapes.tagBits 2) with
  | some false, some b, _ => .leaf b
  | some true, some true, _ => .or
  | some true, some false, some false => .and (.unary ())
  | some true, some false, some true => .and (.binary () ())
  | _, _, _ => .leaf false

/-- The dispatcher's local view agrees with the existing gate encoding. The three cells
supply the first three code bits, with blank cells if the code ends earlier. -/
private theorem gateVisitKind_of_encoding {G : Type} (tapes : GateVisitTapes k)
    (child : G ↪ List Bool) (kind : GateKind G) (work : Fin k → Option Bool)
    (h : ∀ i : Fin 3, work (tapes.tagBits i) = (encGateKind child kind)[i.val]?)
    (inp top : Option Bool) :
    gateVisitKind tapes inp work top = kind.map (fun _ => ()) := by
  rw [gateVisitKind, h 0, h 1, h 2]
  cases kind with
  | leaf b => rfl
  | and inputs => cases inputs <;> rfl
  | or => rfl

open MultiTapeTM in
/-- Read a buffered inspection answer on the controller's selected tag and child tapes. -/
private noncomputable def decodeGateAnswerAux (e : Fin 7 ↪ Fin k) :
    CountingAuxPDA k Bool Bool GateAnswerDecoderState :=
  ofMultiTapeCTM (MultiTapeCTM.ofDeterministic
    ((decodeGateAnswer (Function.Embedding.refl (Fin 7))).extendTapes e))

open MultiTapeTM in
/-- The decoder sets the controller's local view and delivers both child payloads with heads
at their first cells. It preserves unselected tapes, the stack, and the physical input cursor.
Only the seven selected work heads need to start at cell zero. -/
private theorem decodeGateAnswerAux_runBranch (tapes : GateVisitTapes k) (e : Fin 7 ↪ Fin k)
    (htag : ∀ i : Fin 3, tapes.tagBits i = e ((i.castAdd 2).castAdd 2))
    (hleft : tapes.left = e 3) (hright : tapes.right = e 4)
    (kind : GateKind (List Bool)) (pos : Fin (input.length + 2)) (ws : Fin 7 → List Bool)
    (tapeCells : Fin k → ℤ → Option Bool) (heads : Fin k → ℤ) (stack output : List Bool)
    (hsource : ws 5 = encGateKind encBits kind) (hscratch : ws 6 = [])
    (hblank : ∀ i : Fin 5, ws (i.castAdd 2) = []) :
    let idTapes := Function.Embedding.refl (Fin 7)
    let tm := (decodeGateAnswer idTapes).extendTapes e
    let M := decodeGateAnswerAux e
    let start := embed e (wordsCfgAt input pos (some M.q₀) ws output) tapeCells heads
    let done := embed e (wordsCfgAt input pos (none : Option GateAnswerDecoderState)
      (decodedGateAnswerWords idTapes kind ws) output) tapeCells heads
    let time := 30 * (encGateKind encBits kind).length + 80
    (MultiTapeNTM.RunPath.ofDeterministic tm start time).space ≤
      30 * (encGateKind encBits kind).length + 130 + (k - 7) ∧
      M.HaltsWithin time ⟨start, stack⟩ ∧
      (∃! trace, trace.length ≤ time ∧ M.runBranch ⟨start, stack⟩ trace = some ⟨done, stack⟩) ∧
      gateVisitKind tapes done.inputSymbol done.workTapeSymbols stack.head? =
        kind.map (fun _ => ()) ∧
      done.workTapes tapes.left = tapeOfList (gateAnswerWord (.inr true) kind) ∧
      done.workTapes tapes.right = tapeOfList (gateAnswerWord (.inr false) kind) := by
  let idTapes := Function.Embedding.refl (Fin 7)
  let localTM := decodeGateAnswer idTapes
  let tm := localTM.extendTapes e
  let M := decodeGateAnswerAux e
  let before := wordsCfgAt input pos (some localTM.q₀) ws output
  let after := wordsCfgAt input pos (none : Option GateAnswerDecoderState)
    (decodedGateAnswerWords idTapes kind ws) output
  let start := embed e before tapeCells heads
  let done := embed e after tapeCells heads
  let time := 30 * (encGateKind encBits kind).length + 80
  have hm : M.q₀ = localTM.q₀ := by
    simp [M, localTM, idTapes, decodeGateAnswerAux, ofMultiTapeCTM,
      MultiTapeCTM.ofDeterministic, MultiTapeTM.extendTapes, MultiTapeTM.adapt]
  have h := transformsWordsAt_decodeGateAnswer idTapes kind input pos.val ws hsource hscratch hblank
  obtain ⟨p', _, _, hrun, ⟨_, hp', rfl, rfl⟩, hspace⟩ :=
    h input pos ws output ⟨rfl, rfl, rfl⟩
  have hp : p' = pos := Fin.ext hp'
  rw [hp, List.append_nil] at hrun
  have he : tm.runFrom start time = done := by
    dsimp only [tm, start, done]
    rw [← embedHom_apply localTM, runFrom_map, embedHom_apply,
      show localTM.runFrom before time = after from hrun]
  have hh : (tm.runFrom start time).Halted := by rw [he]; rfl
  have hc := (ofMultiTapeCTM_haltsWithin_iff (MultiTapeCTM.ofDeterministic tm) time start stack).mpr
    ((MultiTapeCTM.haltsWithin_ofDeterministic_iff tm time start).mpr hh)
  have htrace := existsUnique_runBranch_ofDeterministic tm
    (⟨start, stack⟩ : AuxPDA.Cfg k Bool Bool _ input) time hh
  rw [he] at htrace
  dsimp only
  change (MultiTapeNTM.RunPath.ofDeterministic tm
    (embed e (wordsCfgAt input pos (some M.q₀) ws output) tapeCells heads) time).space ≤ _ ∧ _
  rw [hm]
  refine ⟨(space_embed_le localTM e before tapeCells heads time).trans ?_, hc, htrace,
    ?_, ?_, ?_⟩
  · exact Nat.add_le_add_right hspace _
  · apply gateVisitKind_of_encoding tapes encBits kind
    intro i
    rw [htag, embed_workTapeSymbols_embed]
    change tapeOfList
      (decodedGateAnswerWords idTapes kind ws (idTapes ((i.castAdd 2).castAdd 2))) 0 = _
    rw [decodedGateAnswerWords_destination idTapes, tapeOfList_zero]
    have hi : gateAnswerPartAt (i.castAdd 2) = .inl i := by fin_cases i <;> rfl
    rw [hi, gateAnswerWord]
    cases (encGateKind encBits kind)[i.val]? <;> rfl
  · rw [hleft, embed_workTapes_embed]
    change tapeOfList (decodedGateAnswerWords idTapes kind ws (idTapes ((3 : Fin 5).castAdd 2))) = _
    rw [decodedGateAnswerWords_destination idTapes]
    rfl
  · rw [hright, embed_workTapes_embed]
    change tapeOfList (decodedGateAnswerWords idTapes kind ws (idTapes ((4 : Fin 5).castAdd 2))) = _
    rw [decodedGateAnswerWords_destination idTapes]
    rfl

/-- Finish a leaf case, leaving the stack in place and setting the rejection flag if false. -/
private def finishGateLeaf (tapes : GateVisitTapes k) (truth : Bool) :
    CountingAuxPDA k Bool Bool Unit where
  q₀ := ()
  tr _ _ _ _ :=
    [⟨⟨0, fun i => (if truth = false ∧ i = tapes.status then some (some false) else none, 0),
      none, none⟩, .stay⟩]

/-- The leaf transition keeps the pending stack and all head positions. A false leaf
clears the success flag, and a true leaf leaves all tape contents unchanged. -/
private theorem finishGateLeaf_runBranch (tapes : GateVisitTapes k)
    (cfg : AuxPDA.Cfg k Bool Bool Unit input) (truth : Bool) (hstate : cfg.tapes.state = some ()) :
    ∃ out, (finishGateLeaf tapes truth).runBranch cfg [0] = some out ∧
      out.Halted ∧ out.stack = cfg.stack ∧
      out.tapes.workTapeSymbols tapes.status =
        (if truth then cfg.tapes.workTapeSymbols tapes.status else some false) ∧
      out.tapes.workTapePos = cfg.tapes.workTapePos ∧
      out.tapes.inputPos = cfg.tapes.inputPos ∧ out.tapes.output = cfg.tapes.output ∧
      ∀ i, truth = true ∨ i ≠ tapes.status → out.tapes.workTapes i = cfg.tapes.workTapes i := by
  let act : Turing.Action k Bool Unit :=
    ⟨0, fun i => (if truth = false ∧ i = tapes.status then some (some false) else none, 0),
      none, none⟩
  let done : AuxPDA.Cfg k Bool Bool Unit input := ⟨act.apply cfg.tapes, cfg.stack⟩
  refine ⟨done, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [runBranch_cons, step?, actions, hstate, finishGateLeaf, List.getElem?_cons_zero,
      Option.bind_some, AuxPDA.Action.apply?, AuxPDA.StackOp.apply?_stay, Option.map_some,
      runBranch_nil, act, done]
  · cases truth <;> simp [done, act, Turing.Action.apply, Cfg.workTapeSymbols]
  · funext i
    simp [done, act, Turing.Action.apply]
  · exact moveInputPos_zero _
  · simp [done, act, Turing.Action.apply]
  · intro i hi
    have hwrite : ¬ (truth = false ∧ i = tapes.status) := by
      rintro ⟨hf, rfl⟩
      simp [hf] at hi
    funext z
    change (act.apply cfg.tapes).workTapes i z = _
    rw [Turing.Action.apply_workTapes_eq_ite]
    simp [act, hwrite]

/-- Push the prepared child frame only on a true verdict. A blank verdict also rejects. -/
private def orTransfer (tapes : GateVisitTapes k) :
    CountingAuxPDA k Bool Bool (Option (Σ _ : Bool, Unit)) :=
  dispatch (fun valid => if valid then pushWorkWord tapes.left else finishGateLeaf tapes false)
    (fun _ work _ => (work tapes.status).getD false)

/-- A rejected OR child leaves the stack and head positions unchanged and records a false
status. Every other work tape, the physical input cursor and the output are preserved. -/
private theorem orTransfer_rejected {State : Type} (tapes : GateVisitTapes k)
    (cfg : AuxPDA.Cfg k Bool Bool State input)
    (h : (cfg.tapes.workTapeSymbols tapes.status).getD false = false) :
    ∃ out, (orTransfer tapes).runBranch (Dispatch.entry (fun _ : Bool => Unit) cfg)
        [0, 0] = some out ∧ out.Halted ∧ out.stack = cfg.stack ∧
        out.tapes.workTapeSymbols tapes.status = some false ∧
        out.tapes.workTapePos = cfg.tapes.workTapePos ∧
        out.tapes.inputPos = cfg.tapes.inputPos ∧ out.tapes.output = cfg.tapes.output ∧
        ∀ i, i ≠ tapes.status → out.tapes.workTapes i = cfg.tapes.workTapes i := by
  unfold orTransfer
  rw [Dispatch.runBranch_entry]
  simp only [Dispatch.selected, h, ite_true, Bool.false_eq_true, ite_false]
  obtain ⟨out, hr, hh, hs, hf, hheads, hinput, houtput, hwork⟩ :=
    finishGateLeaf_runBranch tapes ⟨cfg.tapes.withState (some ()), cfg.stack⟩ false rfl
  refine ⟨Dispatch.embed (State := fun _ : Bool => Unit) false out, ?_,
    (Dispatch.embed_halted_iff (State := fun _ : Bool => Unit) false out).mpr hh,
    hs, hf, hheads, hinput, houtput, fun i hi => hwork i (Or.inr hi)⟩
  change ((finishGateLeaf tapes false).runBranch
    ⟨cfg.tapes.withState (some ()), cfg.stack⟩ [0]).map
      (Dispatch.embed (State := fun _ : Bool => Unit) false) = _
  rw [hr]
  rfl

/-- A true OR verdict and a prepared child buffer push exactly the corresponding gate
frame above the old pending frames. Only the child head moves. -/
private theorem orTransfer_accepted {State : Type} (tapes : GateVisitTapes k)
    (cfg : AuxPDA.Cfg k Bool Bool State input) (g : Fin N) (pending : List (Fin N))
    (hdisjoint : tapes.left ≠ tapes.status)
    (h : cfg.tapes.workTapeSymbols tapes.status = some true)
    (hstack : cfg.stack = pendingGateBits pending)
    (hword : ∀ j ≤ N.size,
      cfg.tapes.workTapes tapes.left (cfg.tapes.workTapePos tapes.left + (j : ℤ)) =
        (finWord g).reverse[j]?) :
    ∃ out, (orTransfer tapes).runBranch (Dispatch.entry (fun _ : Bool => Unit) cfg)
        (0 :: List.replicate (N.size + 1) 0) = some out ∧
        out.Halted ∧ out.stack = pendingGateBits (g :: pending) ∧
        out.tapes.workTapeSymbols tapes.status = some true ∧
        out.tapes.workTapePos = Function.update cfg.tapes.workTapePos tapes.left
          (cfg.tapes.workTapePos tapes.left + (N.size : ℤ)) ∧
        out.tapes.inputPos = cfg.tapes.inputPos ∧ out.tapes.output = cfg.tapes.output ∧
        out.tapes.workTapes = cfg.tapes.workTapes := by
  let start : AuxPDA.Cfg k Bool Bool Unit input :=
    ⟨cfg.tapes.withState (some ()), cfg.stack⟩
  obtain ⟨out, hr, hh, hs, hwork, hheads, hinput, houtput⟩ :=
    pushGateFrame_runBranch tapes.left start g pending rfl hstack hword
  let tagged := Dispatch.embed (State := fun _ : Bool => Unit) true out
  refine ⟨tagged, ?_, ?_, hs, ?_, hheads, hinput, houtput, hwork⟩
  · unfold orTransfer
    rw [Dispatch.runBranch_entry]
    simp only [Dispatch.selected, h, Option.getD_some, ite_true]
    change ((pushWorkWord tapes.left).runBranch start (List.replicate (N.size + 1) 0)).map
      (Dispatch.embed (State := fun _ : Bool => Unit) true) = _
    rw [hr]
    rfl
  · have he : out.tapes.state = none := hh
    change (Dispatch.embed (State := fun _ : Bool => Unit) true out).tapes.state = none
    simp [Dispatch.embed, Cfg.mapState, he]
  · change out.tapes.workTapes tapes.status (out.tapes.workTapePos tapes.status) = some true
    rw [hwork, hheads, Function.update_of_ne hdisjoint.symm]
    exact h

/-- Read the optional OR answer on the left child tape. Record its verdict and advance past
the presence tag on success, leaving the head at the reversed child frame. -/
private def prepareOrAnswer (tapes : GateVisitTapes k) : CountingAuxPDA k Bool Bool Unit where
  q₀ := ()
  tr _ _ work _ :=
    let valid := work tapes.left == some true
    [⟨⟨0, fun i => (if i = tapes.status then some (some valid) else none,
      if valid && i == tapes.left then 1 else 0), none, none⟩, .stay⟩]

/-- A buffered OR answer becomes the local verdict and child interval expected by
`orTransfer`. The preparation step writes the status cell and advances the child head past a
present tag. It preserves the stack, the other work tapes, the input cursor and the output. -/
private theorem prepareOrAnswer_runBranch (tapes : GateVisitTapes k)
    (cfg : AuxPDA.Cfg k Bool Bool Unit input) (answer : Option (List Bool))
    (hstate : cfg.tapes.state = some ()) (hdisjoint : tapes.left ≠ tapes.status)
    (hword : ∀ j : ℕ,
      cfg.tapes.workTapes tapes.left (cfg.tapes.workTapePos tapes.left + (j : ℤ)) =
        (MultiTapeTM.encOption MultiTapeTM.encBits answer)[j]?) :
    ∃ out, (prepareOrAnswer tapes).runBranch cfg [0] = some out ∧
      out.Halted ∧ out.stack = cfg.stack ∧
        out.tapes.workTapeSymbols tapes.status = some answer.isSome ∧
        (∀ word, answer = some word → ∀ j : ℕ,
          out.tapes.workTapes tapes.left (out.tapes.workTapePos tapes.left + (j : ℤ)) =
            word[j]?) ∧
        out.tapes.workTapePos =
          (if answer.isSome then Function.update cfg.tapes.workTapePos tapes.left
            (cfg.tapes.workTapePos tapes.left + 1) else cfg.tapes.workTapePos) ∧
        out.tapes.inputPos = cfg.tapes.inputPos ∧ out.tapes.output = cfg.tapes.output ∧
        ∀ i, i ≠ tapes.status → out.tapes.workTapes i = cfg.tapes.workTapes i := by
  let valid := (cfg.tapes.workTapeSymbols tapes.left == some true)
  have hv : valid = answer.isSome := by
    have h := hword 0
    cases answer <;> simpa [valid, Cfg.workTapeSymbols, MultiTapeTM.encBits_apply] using
      congrArg (· == some true) h
  let act : Turing.Action k Bool Unit :=
    ⟨0, fun i => (if i = tapes.status then some (some valid) else none,
      if valid && i == tapes.left then 1 else 0), none, none⟩
  let out : AuxPDA.Cfg k Bool Bool Unit input := ⟨act.apply cfg.tapes, cfg.stack⟩
  refine ⟨out, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [runBranch_cons, step?, actions, hstate, prepareOrAnswer, List.getElem?_cons_zero,
      Option.bind_some, AuxPDA.Action.apply?, AuxPDA.StackOp.apply?_stay, Option.map_some,
      runBranch_nil, valid, act, out]
  · simp [out, act, Turing.Action.apply, Cfg.workTapeSymbols, hdisjoint.symm, hv]
  · rintro word rfl j
    have hn : ((j + 1 : ℕ) : ℤ) = 1 + j := by push_cast; omega
    simpa only [out, act, Turing.Action.apply, hdisjoint, ite_false, hv, Option.isSome_some,
      beq_self_eq_true, Bool.and_self, ite_true, hn, SignType.coe_one, Int.add_assoc,
      MultiTapeTM.encOption_some, MultiTapeTM.encBits_apply, List.getElem?_cons_succ] using
      hword (j + 1)
  · funext i
    cases answer <;> by_cases hi : i = tapes.left <;>
      simp [out, act, Turing.Action.apply, hv, hi]
  · exact moveInputPos_zero _
  · simp [out, act, Turing.Action.apply]
  · intro i hi
    funext z
    change (act.apply cfg.tapes).workTapes i z = _
    rw [Turing.Action.apply_workTapes_eq_ite]
    simp [act, hi]

/-- Interpret a buffered optional frame at its first cell, then either push it or reject. -/
private def transferOrAnswer (tapes : GateVisitTapes k) :
    CountingAuxPDA k Bool Bool (Unit ⊕ Option (Σ _ : Bool, Unit)) :=
  (prepareOrAnswer tapes).seq (orTransfer tapes)

private theorem transferOrAnswer_actions_length_le_one (tapes : GateVisitTapes k)
    (cfg : AuxPDA.Cfg k Bool Bool (Unit ⊕ Option (Σ _ : Bool, Unit)) input) :
    ((transferOrAnswer tapes).actions cfg).length ≤ 1 := by
  apply seq_actions_length_le_one
  · intro c
    cases hc : c.tapes.state <;> simp [actions, hc, prepareOrAnswer]
  · intro c
    unfold orTransfer
    apply Dispatch.actions_length_le_one
    intro valid d
    cases valid
    · cases hd : d.tapes.state <;> simp [actions, hd, finishGateLeaf]
    · exact pushWorkWord_actions_length_le_one tapes.left d

/-- The tagged result of a query selects a stack transfer. A present child is pushed above the
old stack and its head moves to the closing blank. An absent result leaves the stack and heads
unchanged. The status is the only work tape whose contents may change. -/
private theorem transferOrAnswer_runBranch (tapes : GateVisitTapes k)
    (cfg : AuxPDA.Cfg k Bool Bool Unit input) (child : Option (Fin N)) (pending : List (Fin N))
    (hstate : cfg.tapes.state = some ()) (hdisjoint : tapes.left ≠ tapes.status)
    (hstack : cfg.stack = pendingGateBits pending)
    (hword : ∀ j : ℕ,
      cfg.tapes.workTapes tapes.left (cfg.tapes.workTapePos tapes.left + (j : ℤ)) =
        (MultiTapeTM.encOption MultiTapeTM.encBits
          (child.map fun g => (finWord g).reverse))[j]?) :
    ∃ out, (transferOrAnswer tapes).runBranch (Sequential.left (orTransfer tapes) cfg)
        (0 :: if child.isSome then 0 :: List.replicate (N.size + 1) 0 else [0, 0]) = some out ∧
      out.Halted ∧ out.stack = pendingGateBits (child.toList ++ pending) ∧
        out.tapes.workTapeSymbols tapes.status = some child.isSome ∧
        out.tapes.workTapePos =
          (if child.isSome then Function.update cfg.tapes.workTapePos tapes.left
            (cfg.tapes.workTapePos tapes.left + (N.size : ℤ) + 1) else cfg.tapes.workTapePos) ∧
        out.tapes.inputPos = cfg.tapes.inputPos ∧ out.tapes.output = cfg.tapes.output ∧
        ∀ i, i ≠ tapes.status → out.tapes.workTapes i = cfg.tapes.workTapes i := by
  obtain ⟨mid, hmid, hmhalt, hmstack, hflag, hframe, hmheads, hminput, hmoutput, hmwork⟩ :=
    prepareOrAnswer_runBranch tapes cfg _ hstate hdisjoint hword
  cases child with
  | none =>
    have hfalse : (mid.tapes.workTapeSymbols tapes.status).getD false = false := by
      simp [hflag]
    obtain ⟨out, hrun, hh, hstack', hstatus, hheads, hinput, houtput, hwork⟩ :=
      orTransfer_rejected tapes mid hfalse
    have hr := Sequential.runBranch_append (prepareOrAnswer tapes) (orTransfer tapes)
      hmid hmhalt hrun
    exact ⟨Sequential.right out, hr, Option.map_eq_none_iff.mpr hh,
      hstack'.trans (hmstack.trans hstack), hstatus, hheads.trans hmheads,
      hinput.trans hminput, houtput.trans hmoutput, fun i hi => (hwork i hi).trans (hmwork i hi)⟩
  | some g =>
    obtain ⟨out, hrun, hh, hstack', hstatus, hheads, hinput, houtput, hwork⟩ :=
      orTransfer_accepted tapes mid g pending hdisjoint
      (by simpa only [Option.map_some, Option.isSome_some] using hflag)
      (hmstack.trans hstack) (fun j _ => hframe _ rfl j)
    have hr := Sequential.runBranch_append (prepareOrAnswer tapes) (orTransfer tapes)
      hmid hmhalt hrun
    refine ⟨Sequential.right out, hr, Option.map_eq_none_iff.mpr hh, hstack', hstatus, ?_,
      hinput.trans hminput, houtput.trans hmoutput,
      fun i hi => (congrFun hwork i).trans (hmwork i hi)⟩
    change out.tapes.workTapePos = _
    have hp : mid.tapes.workTapePos = Function.update cfg.tapes.workTapePos tapes.left
        (cfg.tapes.workTapePos tapes.left + 1) := hmheads
    rw [hheads, hp, Function.update_self, Function.update_idem]
    simp [add_right_comm]

open MultiTapeTM in
/-- Consume the buffered output of a deterministic OR-child check. The composed machine
has a unique complete trace, and its transfer preserves the non-status tape contents,
physical input cursor and output left by the check. Transferring the answer enlarges the
work-head bound of the check by at most the frame width plus three. -/
private theorem transferOrAnswer_after_runBranch {State : Type}
    (check : CountingAuxPDA k Bool Bool State)
    (hdet : ∀ cfg : AuxPDA.Cfg k Bool Bool State input, (check.actions cfg).length ≤ 1)
    (tapes : GateVisitTapes k) (child : Option (Fin N)) (pending : List (Fin N))
    (hstatus : tapes.left ≠ tapes.status)
    {start done : AuxPDA.Cfg k Bool Bool State input} {indices : List ℕ}
    (hrun : check.runBranch start indices = some done) (hdone : done.Halted)
    (hstack : done.stack = pendingGateBits pending)
    (hword : ∀ j : ℕ,
      done.tapes.workTapes tapes.left (done.tapes.workTapePos tapes.left + (j : ℤ)) =
        (encOption encBits
          (child.map fun g => (finWord g).reverse))[j]?) :
    let machine := check.seq (transferOrAnswer tapes)
    let entry := Sequential.left (transferOrAnswer tapes) start
    let suffix := 0 :: if child.isSome then 0 :: List.replicate (N.size + 1) 0 else [0, 0]
    let trace := indices ++ suffix
    machine.HaltsWithin trace.length entry ∧ (∃ out, machine.runBranch entry trace = some out ∧
      out.Halted ∧ out.stack = pendingGateBits (child.toList ++ pending) ∧
        out.tapes.workTapeSymbols tapes.status = some child.isSome ∧
        out.tapes.workTapePos =
          (if child.isSome then Function.update done.tapes.workTapePos tapes.left
            (done.tapes.workTapePos tapes.left + (N.size : ℤ) + 1) else done.tapes.workTapePos) ∧
        out.tapes.inputPos = done.tapes.inputPos ∧ out.tapes.output = done.tapes.output ∧
        (∀ i, i ≠ tapes.status → out.tapes.workTapes i = done.tapes.workTapes i) ∧
        ∀ js target, machine.runBranch entry js = some target → target.Halted → js = trace) ∧
      ∀ {r : ℕ}, (∀ choices out, check.runBranch start choices = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (r : ℤ)) →
        ∀ choices out, machine.runBranch entry choices = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (r + (N.size + 3) : ℕ) := by
  let next : AuxPDA.Cfg k Bool Bool Unit input := ⟨done.tapes.withState (some ()), done.stack⟩
  obtain ⟨out, hrun', hhalt, hstack', hflag, hheads, hinput, houtput, hwork⟩ :=
    transferOrAnswer_runBranch tapes next child pending rfl hstatus hstack hword
  dsimp only
  have htransfer : (transferOrAnswer tapes).runBranch
      (Sequential.start (transferOrAnswer tapes) done)
      (0 :: if child.isSome then 0 :: List.replicate (N.size + 1) 0 else [0, 0]) =
        some out := by
    simpa only [Sequential.left, Sequential.start, next, Cfg.mapState, Cfg.withState,
      transferOrAnswer, seq_q₀, prepareOrAnswer, Option.elim_some] using hrun'
  have hfull := Sequential.runBranch_append check (transferOrAnswer tapes) hrun hdone htransfer
  have hh : (Sequential.right (First := State) out).Halted := Option.map_eq_none_iff.mpr hhalt
  let transfer := transferOrAnswer tapes
  have htdet := transferOrAnswer_actions_length_le_one (input := input) tapes
  have hboth := seq_actions_length_le_one check transfer hdet htdet
  refine ⟨haltsWithin_of_runBranch_of_actions_length_le_one _ hboth hfull hh,
    ⟨_, hfull, hh, hstack', hflag, hheads, hinput, houtput, hwork, ?_⟩, ?_⟩
  · exact fun _ _ hr ht => runBranch_unique_of_actions_length_le_one _ hboth hr hfull ht hh
  · intro r hpos choices final hr
    have hc := haltsWithin_of_runBranch_of_actions_length_le_one transfer htdet htransfer hhalt
    exact Sequential.abs_workTapePos_le_of_short_second check transfer hdet hrun hdone hpos
      (hc.mono (by cases child <;> simp)) hr

/-- The internal states of each gate case. The OR case guesses, checks, and then dispatches
to a transfer or a rejecting halt. -/
private abbrev GateCaseState (Check : Type) : GateKind Unit → Type
  | .leaf _ | .and (.unary _) => Unit
  | .and (.binary _ _) => Unit ⊕ Unit
  | .or => Unit ⊕ (Check ⊕ (Unit ⊕ Option (Σ _ : Bool, Unit)))

/-- Handle a gate kind after inspection. The AND cases push their prepared child frames with
the left child on top. The OR case guesses a marked word, checks it, and interprets the buffered
optional child frame. -/
private def gateVisitCase (tapes : GateVisitTapes k) {Check : Type}
    (orCheck : CountingAuxPDA k Bool Bool Check) :
    (kind : GateKind Unit) → CountingAuxPDA k Bool Bool (GateCaseState Check kind)
  | .leaf b => finishGateLeaf tapes b
  | .and (.unary _) => pushWorkWord tapes.left
  | .and (.binary _ _) => (pushWorkWord tapes.right).seq (pushWorkWord tapes.left)
  | .or => (guessWorkWord tapes.guess).seq (orCheck.seq (transferOrAnswer tapes))

open MultiTapeCTM.GuessMachine in
/-- A uniform bound on the completed continuation for each guessed word bounds every
branch of the OR visit. The marked guess contributes one occurrence per bit and one halt. -/
private theorem gateVisitCase_or_haltsWithin {Check : Type} (tapes : GateVisitTapes k)
    (check : CountingAuxPDA k Bool Bool Check)
    (hdet : ∀ cfg : AuxPDA.Cfg k Bool Bool Check input, (check.actions cfg).length ≤ 1)
    (cfg : AuxPDA.Cfg k Bool Bool Unit input) (width fuel : ℕ)
    (hstate : cfg.tapes.state = some ())
    (hmarks : ∀ j < width, (cfg.tapes.workTapes tapes.guess
      (cfg.tapes.workTapePos tapes.guess + (j : ℤ))).isSome)
    (hblank : cfg.tapes.workTapes tapes.guess (cfg.tapes.workTapePos tapes.guess + (width : ℤ)) =
      none)
    (hvisit : ∀ word : List Bool, word.length = width → ∃ suffix out, suffix.length ≤ fuel ∧
      (gateVisitCase tapes check .or).runBranch
        (Sequential.left (check.seq (transferOrAnswer tapes)) cfg) (trace word ++ suffix) =
          some out ∧ out.Halted) :
    (gateVisitCase tapes check .or).HaltsWithin (width + 1 + fuel)
      (Sequential.left (check.seq (transferOrAnswer tapes)) cfg) := by
  let guesser := guessWorkWord (StackSym := Bool) tapes.guess
  let continuation := check.seq (transferOrAnswer tapes)
  have hfirst := guessWorkWord_haltsWithin tapes.guess cfg width hstate hmarks hblank
  change (guesser.seq continuation).HaltsWithin _ _
  apply Sequential.haltsWithin_left guesser continuation hfirst
  intro before middle hrun hh
  have hmem : before ∈ guesser.branches (width + 1) cfg :=
    (mem_branches_iff _ _ _ _).mpr ⟨hfirst.length_le hrun, middle, hrun, hh⟩
  obtain ⟨word, hlen, rfl⟩ :=
    (guessWorkWord_mem_branches tapes.guess cfg width hstate hmarks hblank before).mp hmem
  obtain ⟨suffix, out, ht, hvisit', ho⟩ := hvisit word hlen
  change (guesser.seq continuation).runBranch
    (Sequential.left continuation cfg) (trace word ++ suffix) = some out at hvisit'
  rw [Sequential.runBranch_suffix guesser continuation hrun hh, Option.map_eq_some_iff] at hvisit'
  obtain ⟨final, hr, rfl⟩ := hvisit'
  have hboth := seq_actions_length_le_one check (transferOrAnswer tapes)
    hdet (transferOrAnswer_actions_length_le_one tapes)
  exact (haltsWithin_of_runBranch_of_actions_length_le_one continuation hboth hr
    (Option.map_eq_none_iff.mp ho)).mono ht

open MultiTapeTM in
/-- Rewind the freshly written child word and pass it with the parent to a packed query. -/
private noncomputable def packedOrCheck {Q : Type} (tm : MultiTapeTM k Bool Q)
    (layout : Fin (k + 1) ↪ Fin N) (e : Fin 4 ↪ Fin N) :=
  (rewindAuxWorkWord (e 3)).seq (packedPrefixQuery tm layout e Bool)

open MultiTapeTM in
/-- Rewinding and running the packed OR query offer at most one transition per configuration. -/
private theorem packedOrCheck_actions_length_le_one {Q : Type} (tm : MultiTapeTM k Bool Q)
    (layout : Fin (k + 1) ↪ Fin N) (e : Fin 4 ↪ Fin N)
    (cfg : AuxPDA.Cfg N Bool Bool _ input) :
    ((packedOrCheck tm layout e).actions cfg).length ≤ 1 :=
  seq_actions_length_le_one (rewindAuxWorkWord (e 3)) (packedPrefixQuery tm layout e Bool)
    (rewindAuxWorkWord_actions_length_le_one (e 3))
    (packedPrefixQuery_actions_length_le_one tm layout e) cfg

open MultiTapeTM MultiTapeCTM.GuessMachine in
/-- A native OR visit with a specified guess uses that word's occurrence trace, then follows
a unique continuation. The continuation rewinds the word and runs the packed check. A present
answer pushes its child over the pending stack and advances the child head over the tag and
frame. An absent answer sets the rejecting flag and leaves all heads where the query left them. -/
private theorem gateVisitCase_or_packed_runBranch {Q : Type} (tm : MultiTapeTM k Bool Q)
    (layout : Fin (k + 1) ↪ Fin N) (e : Fin 4 ↪ Fin N) (tapes : GateVisitTapes N)
    (hguess : tapes.guess = e 3) (hstatus : tapes.left ≠ tapes.status)
    (parent marks guess : List Bool) (hlen : marks.length = guess.length)
    {gateCount : ℕ} (child : Option (Fin gateCount)) (pending : List (Fin gateCount))
    (otherTapes : Fin N → ℤ → Option Bool) (otherHeads : Fin N → ℤ) :
    let origins : Fin 4 → ℤ := ![1, 0, 0, 0]
    let registers (word : List Bool) := FreezeInput.atPos (input := input) 0
      (tapesCfg [] ![[], parent, [], word] origins origins [])
    let entry := embed e (registers marks) otherTapes otherHeads
    let query := packedPrefixQuery tm layout e Bool
    let queryStart : AuxPDA.Cfg N Bool Bool _ input :=
      ⟨(embed e (registers guess) otherTapes otherHeads).withState (some query.q₀),
        pendingGateBits pending⟩
    let check := packedOrCheck tm layout e
    let start : AuxPDA.Cfg N Bool Bool Unit input :=
      ⟨entry.withState (some ()), pendingGateBits pending⟩
    let continuation := check.seq (transferOrAnswer tapes)
    let machine := gateVisitCase tapes check .or
    ∀ {queryTrace result},
      query.runBranch queryStart queryTrace = some result →
      result.Halted → result.stack = pendingGateBits pending →
      (∀ j : ℕ, result.tapes.workTapes tapes.left (result.tapes.workTapePos tapes.left + (j : ℤ)) =
        (encOption encBits
          (child.map fun g => (finWord g).reverse))[j]?) →
      (∃ tail out, machine.runBranch (Sequential.left continuation start) (trace guess ++ tail) =
        some out ∧ out.Halted ∧ out.stack = pendingGateBits (child.toList ++ pending) ∧
        out.tapes.workTapeSymbols tapes.status = some child.isSome ∧
        tail.length ≤ guess.length + 2 + queryTrace.length + (gateCount.size + 3) ∧
        out.tapes.workTapePos =
          (if child.isSome then Function.update result.tapes.workTapePos tapes.left
            (result.tapes.workTapePos tapes.left + (gateCount.size : ℤ) + 1)
            else result.tapes.workTapePos) ∧
        out.tapes.inputPos = result.tapes.inputPos ∧ out.tapes.output = result.tapes.output ∧
        (∀ i, i ≠ tapes.status → out.tapes.workTapes i = result.tapes.workTapes i) ∧
        ∀ js target, machine.runBranch (Sequential.left continuation start) (trace guess ++ js) =
          some target → target.Halted → js = tail) ∧
      ∀ {r q : ℕ}, (∀ i, |start.tapes.workTapePos i| ≤ (r : ℤ)) →
        (∀ js out, query.runBranch queryStart js = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (q : ℤ)) →
        ∀ js out, machine.runBranch (Sequential.left continuation start) (trace guess ++ js) =
          some out → ∀ i, |out.tapes.workTapePos i| ≤
            (max (r + (2 * guess.length + 3)) q + (gateCount.size + 3) : ℕ) := by
  dsimp only
  intro queryTrace result hquery hhalt hstack hword
  let origins : Fin 4 → ℤ := ![1, 0, 0, 0]
  let registers (word : List Bool) := FreezeInput.atPos (input := input) 0
    (tapesCfg [] ![[], parent, [], word] origins origins [])
  let entry := embed e (registers marks) otherTapes otherHeads
  let ready := embed e (registers guess) otherTapes otherHeads
  let start : AuxPDA.Cfg N Bool Bool Unit input :=
    ⟨entry.withState (some ()), pendingGateBits pending⟩
  let guessed : AuxPDA.Cfg N Bool Bool Unit input :=
    ⟨{ ready with workTapePos := Function.update ready.workTapePos (e 3) (guess.length : ℤ) },
      start.stack⟩
  have hhead : start.tapes.workTapePos (e 3) = 0 := by
    change entry.workTapePos (e 3) = 0
    rw [embed_workTapePos_embed]
    rfl
  have hmarks : start.tapes.workTapes (e 3) = tapeOfList marks := by
    change entry.workTapes (e 3) = tapeOfList marks
    rw [embed_workTapes_embed]
    simp [registers, origins, FreezeInput.atPos, tapesCfg]
  have hm (j : ℕ) (hj : j < guess.length) : (start.tapes.workTapes (e 3)
      (start.tapes.workTapePos (e 3) + (j : ℤ))).isSome := by
    rw [hhead, hmarks, zero_add, tapeOfList_ofNat, List.getElem?_eq_getElem (hlen.symm ▸ hj)]
    rfl
  have hb : start.tapes.workTapes (e 3) (start.tapes.workTapePos (e 3) + (guess.length : ℤ)) =
      none := by
    rw [hhead, hmarks, zero_add, tapeOfList_ofNat, List.getElem?_eq_none_iff, hlen]
  have htapes : Function.update entry.workTapes (e 3) (tapeOfList guess) = ready.workTapes := by
    funext i
    by_cases hi : i = e 3
    · subst i
      rw [Function.update_self, embed_workTapes_embed]
      simp [registers, origins, FreezeInput.atPos, tapesCfg]
    · rw [Function.update_of_ne hi]
      by_cases hi' : i ∈ Set.range e
      · obtain ⟨j, rfl⟩ := hi'
        have hj : j ≠ 3 := fun h => hi (congrArg e h)
        unfold entry ready
        rw [embed_workTapes_embed, embed_workTapes_embed]
        fin_cases j <;> first | rfl | exact (hj rfl).elim
      · unfold entry ready
        rw [embed_workTapes_of_notMem_range _ _ _ _ hi',
          embed_workTapes_of_notMem_range _ _ _ _ hi']
  have hg : (guessWorkWord tapes.guess).runBranch start (trace guess) = some guessed := by
    rw [hguess]
    have hr := guessWorkWord_runBranch (e 3) start guess rfl hm hb
    rw [hhead, hmarks, CopyBlock.writeBlock_tapeOfList marks guess hlen] at hr
    change _ = some (⟨{ entry with
      state := none
      workTapes := Function.update entry.workTapes (e 3) (tapeOfList guess)
      workTapePos := Function.update entry.workTapePos (e 3) (0 + (guess.length : ℤ)) },
      start.stack⟩ : AuxPDA.Cfg N Bool Bool Unit input) at hr
    rw [htapes, zero_add] at hr
    exact hr
  let query := packedPrefixQuery tm layout e Bool
  let rewind := rewindAuxWorkWord (Symbol := Bool) (StackSym := Bool) (e 3)
  have hraw : guessed.tapes.workTapes (e 3) = tapeOfList guess := by
    change ready.workTapes (e 3) = _
    rw [embed_workTapes_embed]
    simp [registers, origins, FreezeInput.atPos, tapesCfg]
  have hpos : guessed.tapes.workTapePos (e 3) = guess.length := Function.update_self _ _ _
  obtain ⟨revTrace, ⟨hrevLen, hrev⟩, _⟩ :=
    rewindAuxWorkWord_runBranch (e 3) guessed guess guess.length hraw hpos le_rfl
  have hsingle : Function.update guessed.tapes.workTapePos (e 3) 0 = ready.workTapePos := by
    change Function.update (Function.update ready.workTapePos (e 3) (guess.length : ℤ))
      (e 3) 0 = ready.workTapePos
    rw [Function.update_idem, ← show ready.workTapePos (e 3) = 0 from hhead,
      Function.update_eq_self]
  have hre : rewind.runBranch (Sequential.start rewind guessed) revTrace =
      some ⟨ready.withState none, start.stack⟩ := by
    change rewind.runBranch (Sequential.start rewind guessed) revTrace =
      some ⟨{ guessed.tapes.withState none with
        workTapePos := Function.update guessed.tapes.workTapePos (e 3) 0 }, guessed.stack⟩ at hrev
    rw [hsingle] at hrev
    exact hrev
  have hcheck := Sequential.runBranch_append rewind query hre rfl hquery
  have hchalt : (Sequential.right (First := RewindWorkState) result).Halted :=
    Option.map_eq_none_iff.mpr hhalt
  obtain ⟨_, ⟨out, hout, ho, hs, hf, hheads, hinput, houtput, hwork, hu⟩, htailSpace⟩ :=
    transferOrAnswer_after_runBranch
    (packedOrCheck tm layout e) (packedOrCheck_actions_length_le_one tm layout e)
    tapes child pending hstatus hcheck hchalt hstack hword
  let continuation := (packedOrCheck tm layout e).seq (transferOrAnswer tapes)
  let transferTrace := 0 :: if child.isSome then 0 :: List.replicate (gateCount.size + 1) 0
    else [0, 0]
  let tail := (revTrace ++ queryTrace) ++ transferTrace
  have hstart : Sequential.start continuation guessed =
      Sequential.left (transferOrAnswer tapes)
        (Sequential.left query (Sequential.start rewind guessed)) := by
    simp only [continuation, Sequential.start, Sequential.left, Cfg.mapState, Cfg.withState,
      seq_q₀, Option.elim_some, packedOrCheck, rewind]
  have hout' : continuation.runBranch (Sequential.start continuation guessed) tail =
      some out := by
    rw [hstart]
    exact hout
  have hall := Sequential.runBranch_append (guessWorkWord tapes.guess) continuation hg rfl hout'
  have htransferLen : transferTrace.length ≤ gateCount.size + 3 := by
    cases child <;> simp [transferTrace]
  have htailLen : tail.length ≤ guess.length + 2 + queryTrace.length + (gateCount.size + 3) := by
    simp only [tail, List.length_append]
    omega
  refine ⟨⟨tail, _, hall, Option.map_eq_none_iff.mpr ho, hs, hf, htailLen,
    hheads, hinput, houtput, hwork, ?_⟩, ?_⟩
  · intro js target hr ht
    change ((guessWorkWord tapes.guess).seq continuation).runBranch
      (Sequential.left continuation start) (trace guess ++ js) = some target at hr
    rw [Sequential.runBranch_suffix _ continuation hg rfl, Option.map_eq_some_iff] at hr
    obtain ⟨tailOut, hr, rfl⟩ := hr
    exact hu js tailOut (hstart ▸ hr) (Option.map_eq_none_iff.mp ht)
  · intro r q hentryPos hqueryPos js target hr i
    have hguessLen : (trace guess).length ≤ guess.length + 1 := (length_trace guess).le
    have hafterGuess := abs_workTapePos_le_of_length_le hg hentryPos hguessLen
    have hcheckPos (choices result) (h : (packedOrCheck tm layout e).runBranch
        (Sequential.left query (Sequential.start rewind guessed)) choices = some result) :
        ∀ i, |result.tapes.workTapePos i| ≤ (max (r + (2 * guess.length + 3)) q : ℕ) := by
      have hrecover (idx result) (hrun : query.runBranch
          (Sequential.start query (⟨ready.withState (none : Option RewindWorkState), start.stack⟩ :
            AuxPDA.Cfg N Bool Bool _ input)) idx = some result) :
          ∀ i, |result.tapes.workTapePos i| ≤ (q : ℤ) := hqueryPos idx result hrun
      have hb := Sequential.abs_workTapePos_le_of_deterministic_first rewind query
        (rewindAuxWorkWord_actions_length_le_one (e 3)) hre rfl hrevLen hafterGuess hrecover h
      intro i
      convert hb i using 1
      omega
    change ((guessWorkWord tapes.guess).seq continuation).runBranch
      (Sequential.left continuation start) (trace guess ++ js) = some target at hr
    rw [Sequential.runBranch_suffix _ continuation hg rfl, Option.map_eq_some_iff] at hr
    obtain ⟨tailOut, hr, rfl⟩ := hr
    exact htailSpace hcheckPos js tailOut (hstart ▸ hr) i

open MultiTapeCTM.GuessMachine in
private theorem orVisitSuccessEquiv {State : Type} {count fuel : ℕ}
    (machine : CountingAuxPDA N Bool Bool State) (entry : AuxPDA.Cfg N Bool Bool State input)
    (status : Fin N) (C : LayeredSemiUnboundedCircuit (Fin count)) [DecidableRel C.orChild]
    (parent : Fin count) (pending : List (Fin count))
    (hclock : machine.HaltsWithin fuel entry)
    (hvisit : ∀ guess : List Bool, guess.length = count.size →
      let child := C.replayOrChild parent guess
      ∃ tail out, machine.runBranch entry (trace guess ++ tail) = some out ∧ out.Halted ∧
        out.stack = pendingGateBits (child.toList ++ pending) ∧
        out.tapes.workTapeSymbols status = some child.isSome ∧
        ∀ js target, machine.runBranch entry (trace guess ++ js) = some target →
          target.Halted → js = tail)
    (hclass : ∀ indices out, machine.runBranch entry indices = some out → out.Halted →
      ∃ guess tail, guess.length = count.size ∧ indices = trace guess ++ tail ∧
        out.tapes.workTapeSymbols status = some (C.replayOrChild parent guess).isSome) :
    let successes := (machine.branches fuel entry).filter fun indices =>
      (machine.runBranch entry indices).any
        (fun out => out.tapes.workTapeSymbols status == some true)
    ∃ branches : {child : Fin count // C.orChild parent child} ≃ ↥successes,
      ∀ child, ∃ tail out, (branches child).val =
        trace (finWord child.val) ++ tail ∧
        machine.runBranch entry (branches child).val = some out ∧
        out.stack = pendingGateBits (child.val :: pending) := by
  classical
  let successes := (machine.branches fuel entry).filter fun indices =>
    (machine.runBranch entry indices).any (fun out => out.tapes.workTapeSymbols status == some true)
  let Child := {child : Fin count // C.orChild parent child}
  let word (child : Child) := finWord child.val
  have hlen (child : Child) : (word child).length = count.size :=
    length_finWord child.val
  have hchild (child : Child) : C.replayOrChild parent (word child) = some child.val :=
    (C.replayOrChild_eq_some_iff parent child.val _).mpr
      ⟨(decodeFinWord_eq_some_iff _ _).mpr rfl, child.property⟩
  have heach (child : Child) :
      ∃ tail out, machine.runBranch entry (trace (word child) ++ tail) = some out ∧ out.Halted ∧
        out.stack = pendingGateBits (child.val :: pending) ∧
        out.tapes.workTapeSymbols status = some true ∧
        ∀ js target, machine.runBranch entry (trace (word child) ++ js) = some target →
          target.Halted → js = tail := by
    have h := hvisit (word child) (hlen child)
    dsimp only at h
    simpa only [hchild child, Option.toList_some, List.singleton_append, Option.isSome_some]
      using h
  choose tail out hr hh hs hf hu using heach
  let follow (child : Child) : ↥successes :=
    ⟨trace (word child) ++ tail child, Finset.mem_filter.mpr
      ⟨(machine.mem_branches_iff _ _ _).mpr
        ⟨hclock.length_le (hr child), out child, hr child, hh child⟩,
        by simp [hr child, hf child]⟩⟩
  have hprefix (child : Child) : (follow child).val.take (count.size + 1) = trace (word child) := by
    have h := (length_trace (word child)).trans (congrArg (· + 1) (hlen child))
    change (trace (word child) ++ tail child).take (count.size + 1) = _
    rw [← h, List.take_append_of_le_length le_rfl, List.take_length]
  have hinj : Function.Injective follow := by
    intro a b hab
    have htr : trace (word a) = trace (word b) :=
      (hprefix a).symm.trans (hab ▸ hprefix b)
    have he := congrArg (C.replayOrChild parent) (trace_injective htr)
    rw [hchild a, hchild b] at he
    exact Subtype.ext (Option.some.inj he)
  have hsurj : Function.Surjective follow := by
    intro branch
    obtain ⟨hm, hsuc⟩ := Finset.mem_filter.mp branch.property
    obtain ⟨_, result, hrun, hhalt⟩ := (machine.mem_branches_iff _ _ _).mp hm
    have hstatus : result.tapes.workTapeSymbols status = some true := by
      simpa [hrun] using hsuc
    obtain ⟨guess, suffix, _, htrace, hflag⟩ := hclass branch.val result hrun hhalt
    cases hchoice : C.replayOrChild parent guess with
    | none => simp [hchoice, hstatus] at hflag
    | some child =>
      obtain ⟨hdecode, hedge⟩ := (C.replayOrChild_eq_some_iff parent child guess).mp hchoice
      let g : Child := ⟨child, hedge⟩
      have hw : guess = word g := (decodeFinWord_eq_some_iff _ _).mp hdecode
      have hn : machine.runBranch entry (trace (word g) ++ suffix) = some result := by
        rw [← hw, ← htrace]
        exact hrun
      have ht := hu g suffix result hn hhalt
      refine ⟨g, Subtype.ext ?_⟩
      change trace (word g) ++ tail g = branch.val
      rw [← ht, ← hw, htrace]
  exact ⟨Equiv.ofBijective follow ⟨hinj, hsurj⟩,
    fun child => ⟨tail child, out child, rfl, hr child, hs child⟩⟩

open MultiTapeTM MultiTapeCTM.GuessMachine in
/-- Lift a uniform clock for the buffered OR-child query to the full native gate visit.
Every fixed-width word has one complete continuation, with the decoded OR child pushed
on success and the pending stack preserved on failure. The clock adds the costs of
guessing, rewinding, packing, framing and transferring the answer. Every completed
trace starts with the occurrence trace of one fixed-width word. The successful traces
are in bijection with the OR children and each trace pushes its corresponding child.
Every occurrence prefix stays within the query's work-head bound enlarged by the linear
cost of preparation and transfer. The marked guess interval can contain any word of the
required width, including the guess retained from a previous visit. -/
private theorem gateVisitCase_or_of_prefixQuery {Q : Type} (tm : MultiTapeTM (k + 1) Bool Q)
    (layout : Fin (k + 1 + 1) ↪ Fin N) (e : Fin 4 ↪ Fin N) (tapes : GateVisitTapes N)
    (hshared : e 0 = layout (Fin.last (k + 1)))
    (hsep : ∀ i : Fin (k + 1), layout i.castSucc ∉ Set.range e)
    (hguess : tapes.guess = e 3) (hleft : tapes.left = layout (Fin.last k).castSucc)
    (hstatus : tapes.left ≠ tapes.status) {count : ℕ}
    (C : LayeredSemiUnboundedCircuit (Fin count)) [DecidableRel C.orChild]
    (parent : Fin count) (pending : List (Fin count))
    (marks : List Bool) (hmarks : marks.length = count.size)
    (otherTapes : Fin N → ℤ → Option Bool) (otherHeads : Fin N → ℤ)
    (hblank : ∀ i : Fin (k + 1), otherTapes (layout i.castSucc) = fun _ => none)
    (hhead : ∀ i : Fin (k + 1), otherHeads (layout i.castSucc) = 0)
    (queryClock : ℕ)
    (hquery : ∀ guess : List Bool, guess.length = count.size →
      let parentWord := finWord parent
      let pre := delimit (encPair encBits encBits (parentWord, guess))
      let ready := packedPrefixQueryReady (input := input) e parentWord guess otherTapes otherHeads
      let init := InputPrefix.config pre (tm.initCfg (pre ++ input))
      let answer := encOption encBits (C.replayOrFrame parent guess)
      let done := InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q)
        (Function.update (fun _ => []) (Fin.last k) answer) [])
      ∃ indices, indices.length ≤ queryClock ∧
        (prefixQuery tm layout).runBranch
          ⟨embed layout init ready.workTapes ready.workTapePos, pendingGateBits pending⟩
          indices = some ⟨embed layout done ready.workTapes ready.workTapePos,
            pendingGateBits pending⟩) :
    let parentWord := finWord parent
    let queryEntry (guess : List Bool) : AuxPDA.Cfg N Bool Bool _ input :=
      let pre := delimit (encPair encBits encBits (parentWord, guess))
      let ready := packedPrefixQueryReady (input := input) e parentWord guess otherTapes otherHeads
      ⟨embed layout (InputPrefix.config pre (tm.initCfg (pre ++ input)))
        ready.workTapes ready.workTapePos, pendingGateBits pending⟩
    let reply (guess : List Bool) :=
      let pre := delimit (encPair encBits encBits (parentWord, guess))
      let ready := packedPrefixQueryReady (input := input) e parentWord guess otherTapes otherHeads
      let words := Function.update (fun _ => []) (Fin.last k)
        (encOption encBits (C.replayOrFrame parent guess))
      embed layout (InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q) words []))
        ready.workTapes ready.workTapePos
    let data := FreezeInput.atPos (input := input) 0
      (tapesCfg [] ![[], parentWord, [], marks] ![1, 0, 0, 0] ![1, 0, 0, 0] [])
    let start : AuxPDA.Cfg N Bool Bool Unit input :=
      ⟨(embed e data otherTapes otherHeads).withState (some ()), pendingGateBits pending⟩
    let check := packedOrCheck tm layout e
    let machine := gateVisitCase tapes check .or
    let entry := Sequential.left (check.seq (transferOrAnswer tapes)) start
    machine.HaltsWithin (31 * count.size + 47 + queryClock) entry ∧
      (∀ guess : List Bool, guess.length = count.size →
        let child := C.replayOrChild parent guess
        ∃ tail out, machine.runBranch entry (trace guess ++ tail) = some out ∧ out.Halted ∧
          out.stack = pendingGateBits (child.toList ++ pending) ∧
          out.tapes.workTapeSymbols tapes.status = some child.isSome ∧
          ∀ js target, machine.runBranch entry (trace guess ++ js) = some target →
            target.Halted → js = tail) ∧
      (∀ indices out, machine.runBranch entry indices = some out → out.Halted →
        ∃ guess tail, guess.length = count.size ∧ indices = trace guess ++ tail ∧
          let child := C.replayOrChild parent guess
          out.stack = pendingGateBits (child.toList ++ pending) ∧
          out.tapes.workTapeSymbols tapes.status = some child.isSome ∧
          out.tapes.workTapePos =
            (if child.isSome then Function.update (reply guess).workTapePos tapes.left
              (count.size + 1 : ℕ) else (reply guess).workTapePos) ∧
          out.tapes.inputPos = 0 ∧ out.tapes.output = [] ∧
          (∀ i, i ≠ tapes.status → out.tapes.workTapes i = (reply guess).workTapes i)) ∧
      let successes := (machine.branches (31 * count.size + 47 + queryClock) entry).filter
        fun indices => (machine.runBranch entry indices).any
          (fun out => out.tapes.workTapeSymbols tapes.status == some true)
      (∃ branches : {child : Fin count // C.orChild parent child} ≃ ↥successes,
        ∀ child, ∃ tail out, (branches child).val =
          trace (finWord child.val) ++ tail ∧
          machine.runBranch entry (branches child).val = some out ∧
          out.stack = pendingGateBits (child.val :: pending)) ∧
      ∀ {r q : ℕ}, (∀ i, |start.tapes.workTapePos i| ≤ (r : ℤ)) →
        (∀ guess, guess.length = count.size → ∀ js out,
          (prefixQuery tm layout).runBranch (queryEntry guess) js = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (q : ℤ)) →
        ∀ js out, machine.runBranch entry js = some out → ∀ i,
          |out.tapes.workTapePos i| ≤
            (max (r + (28 * count.size + 41)) q + (count.size + 3) : ℕ) := by
  let parentWord := finWord parent
  let queryEntry (guess : List Bool) : AuxPDA.Cfg N Bool Bool _ input :=
    let pre := delimit (encPair encBits encBits (parentWord, guess))
    let ready := packedPrefixQueryReady (input := input) e parentWord guess otherTapes otherHeads
    ⟨embed layout (InputPrefix.config pre (tm.initCfg (pre ++ input)))
      ready.workTapes ready.workTapePos, pendingGateBits pending⟩
  let reply (guess : List Bool) :=
    let pre := delimit (encPair encBits encBits (parentWord, guess))
    let ready := packedPrefixQueryReady (input := input) e parentWord guess otherTapes otherHeads
    let words := Function.update (fun _ => []) (Fin.last k)
      (encOption encBits (C.replayOrFrame parent guess))
    embed layout (InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q) words []))
      ready.workTapes ready.workTapePos
  let data := FreezeInput.atPos (input := input) 0
    (tapesCfg [] ![[], parentWord, [], marks] ![1, 0, 0, 0] ![1, 0, 0, 0] [])
  let start : AuxPDA.Cfg N Bool Bool Unit input :=
    ⟨(embed e data otherTapes otherHeads).withState (some ()), pendingGateBits pending⟩
  let check := packedOrCheck tm layout e
  let machine := gateVisitCase tapes check .or
  let entry := Sequential.left (check.seq (transferOrAnswer tapes)) start
  let fuel := 30 * count.size + 46 + queryClock
  have hparent : parentWord.length = count.size :=
    length_finWord parent
  have hvisit (guess : List Bool) (hlen : guess.length = count.size) :
      let child := C.replayOrChild parent guess
      ∃ tail out, machine.runBranch entry (trace guess ++ tail) = some out ∧ out.Halted ∧
        out.stack = pendingGateBits (child.toList ++ pending) ∧
        out.tapes.workTapeSymbols tapes.status = some child.isSome ∧ tail.length ≤ fuel ∧
        out.tapes.workTapePos =
          (if child.isSome then Function.update (reply guess).workTapePos tapes.left
            (count.size + 1 : ℕ) else (reply guess).workTapePos) ∧
        out.tapes.inputPos = 0 ∧ out.tapes.output = [] ∧
        (∀ i, i ≠ tapes.status → out.tapes.workTapes i = (reply guess).workTapes i) ∧
        (∀ js target, machine.runBranch entry (trace guess ++ js) = some target →
          target.Halted → js = tail) ∧
        ∀ {r q : ℕ}, (∀ i, |start.tapes.workTapePos i| ≤ (r : ℤ)) →
          (∀ js out, (prefixQuery tm layout).runBranch (queryEntry guess) js = some out →
            ∀ i, |out.tapes.workTapePos i| ≤ (q : ℤ)) →
          ∀ js out, machine.runBranch entry (trace guess ++ js) = some out → ∀ i,
            |out.tapes.workTapePos i| ≤
            (max (r + (28 * count.size + 41)) q + (count.size + 3) : ℕ) := by
    let child := C.replayOrChild parent guess
    let answer := encOption encBits (C.replayOrFrame parent guess)
    let pre := delimit (encPair encBits encBits (parentWord, guess))
    let ready := packedPrefixQueryReady (input := input) e parentWord guess otherTapes otherHeads
    let answerCfg := wordsCfg (pre ++ input) (none : Option Q)
      (Function.update (fun _ => []) (Fin.last k) answer) []
    let done := embed layout (InputPrefix.config pre answerCfg) ready.workTapes ready.workTapePos
    obtain ⟨indices, hindices, hrun⟩ := hquery guess hlen
    have hhalt : done.Halted := (InputPrefix.config_halted_iff pre answerCfg).mpr rfl
    obtain ⟨hc, ⟨_, ⟨checked, hcheck, hh, htapes, hp, hs, hpos, hout⟩, _⟩, hpackedSpace⟩ :=
      packedPrefixQuery_runBranch (input := input) tm layout e hshared hsep parentWord guess
        otherTapes otherHeads hblank hhead (pendingGateBits pending) hrun hhalt
    have hword (j : ℕ) : checked.tapes.workTapes tapes.left
        (checked.tapes.workTapePos tapes.left + (j : ℤ)) = answer[j]? := by
      rw [htapes, hp, hleft]
      change done.workTapes (layout (Fin.last k).castSucc)
        (done.workTapePos (layout (Fin.last k).castSucc) + (j : ℤ)) = _
      rw [embed_workTapes_embed, embed_workTapePos_embed, InputPrefix.config_workTapes,
        InputPrefix.config_workTapePos]
      simp only [answerCfg, wordsCfg, zero_add, Function.update_self, tapeOfList_ofNat]
    have ha : answer = encOption encBits (child.map fun g =>
        (finWord g).reverse) :=
      congrArg (encOption encBits) (C.replayOrFrame_eq_map_child parent guess)
    simp only [ha] at hword
    have hm : marks.length = guess.length := hmarks.trans hlen.symm
    obtain ⟨⟨tail, out, hr, ho, hs', hf, ht, hfheads, hfpos, hfout, hfwork, hu⟩, hspace⟩ :=
      gateVisitCase_or_packed_runBranch
      tm layout e tapes hguess hstatus parentWord marks guess hm child pending
      otherTapes otherHeads hcheck hh hs hword
    have hsteps := hc.length_le hcheck
    rw [length_encPair, length_delimit, encBits_apply, encBits_apply, hparent, hlen] at hsteps
    have htail : tail.length ≤ fuel := by
      dsimp only [fuel]
      omega
    have hleftPos : done.workTapePos tapes.left = 0 := by
      rw [hleft, embed_workTapePos_embed, InputPrefix.config_workTapePos]
      rfl
    have hphysical := InputPrefix.config_wordsCfg (input := input) pre (delimit_ne_nil _)
      (none : Option Q) (Function.update (fun _ => []) (Fin.last k) answer) []
    have hzero : done.inputPos = 0 := congrArg Cfg.inputPos hphysical
    have hnil : done.output = [] := congrArg Cfg.output hphysical
    refine ⟨tail, out, hr, ho, hs', hf, htail, ?_, hfpos.trans (hpos.trans hzero),
      hfout.trans (hout.trans hnil), fun i hi => (hfwork i hi).trans (congrFun htapes i), hu, ?_⟩
    · rw [hfheads, hp, hleftPos, zero_add]
      rfl
    · intro r q hstart hquerySpace js result hexec i
      have he : (encPair encBits encBits (parentWord, guess)).length = 3 * count.size + 1 := by
        rw [length_encPair, encBits_apply, encBits_apply, hparent, hlen]
        omega
      have hb := hspace hstart (hpackedSpace hstart hquerySpace) js result hexec i
      have hshift : (delimit parentWord).length = 2 * count.size + 1 := by
        rw [length_delimit, hparent]
      rw [he, hshift, hlen, hparent] at hb
      have hclock : r + (6 * count.size + 15 +
          (2 * count.size + 1 + 1 + (2 * count.size + 1 + 2))) +
          (6 * (3 * count.size + 1) + 15) = r + (28 * count.size + 41) := by omega
      rw [hclock, max_eq_right (le_trans (by omega : r + (2 * count.size + 3) ≤
        r + (28 * count.size + 41)) (le_max_left _ _))] at hb
      exact hb
  have hp : start.tapes.workTapePos tapes.guess = 0 := by
    rw [hguess]
    change (embed e data otherTapes otherHeads).workTapePos (e 3) = 0
    rw [embed_workTapePos_embed]
    rfl
  have hmarkers : start.tapes.workTapes tapes.guess = tapeOfList marks := by
    rw [hguess]
    change (embed e data otherTapes otherHeads).workTapes (e 3) = _
    rw [embed_workTapes_embed]
    simp [data, FreezeInput.atPos, tapesCfg]
  have hmarked (j : ℕ) (hj : j < count.size) : (start.tapes.workTapes tapes.guess
      (start.tapes.workTapePos tapes.guess + (j : ℤ))).isSome := by
    rw [hp, hmarkers, zero_add, tapeOfList_ofNat,
      List.getElem?_eq_getElem (hmarks.symm ▸ hj)]
    rfl
  have hend : start.tapes.workTapes tapes.guess
      (start.tapes.workTapePos tapes.guess + (count.size : ℤ)) = none := by
    rw [hp, hmarkers, zero_add, tapeOfList_ofNat, List.getElem?_eq_none_iff, hmarks]
  have hclock : machine.HaltsWithin (31 * count.size + 47 + queryClock) entry := by
    have hclock := gateVisitCase_or_haltsWithin tapes check
      (packedOrCheck_actions_length_le_one tm layout e) start count.size fuel rfl hmarked hend
      (fun word hlen => by
        obtain ⟨tail, out, hr, hh, _, _, htail, _, _, _, _, _, _⟩ := hvisit word hlen
        exact ⟨tail, out, htail, hr, hh⟩)
    exact hclock.mono (by dsimp only [fuel]; omega)
  have heach (guess : List Bool) (hlen : guess.length = count.size) :
      let child := C.replayOrChild parent guess
      ∃ tail out, machine.runBranch entry (trace guess ++ tail) = some out ∧ out.Halted ∧
        out.stack = pendingGateBits (child.toList ++ pending) ∧
        out.tapes.workTapeSymbols tapes.status = some child.isSome ∧
        ∀ js target, machine.runBranch entry (trace guess ++ js) = some target →
          target.Halted → js = tail := by
    obtain ⟨tail, out, hr, hh, hs, hf, _, _, _, _, _, hu, _⟩ := hvisit guess hlen
    exact ⟨tail, out, hr, hh, hs, hf, hu⟩
  have hclass {indices out} (hr : machine.runBranch entry indices = some out)
      (ho : out.Halted) :
      ∃ guess tail, guess.length = count.size ∧ indices = trace guess ++ tail ∧
        let child := C.replayOrChild parent guess
        out.stack = pendingGateBits (child.toList ++ pending) ∧
        out.tapes.workTapeSymbols tapes.status = some child.isSome ∧
        out.tapes.workTapePos =
          (if child.isSome then Function.update (reply guess).workTapePos tapes.left
            (count.size + 1 : ℕ) else (reply guess).workTapePos) ∧
        out.tapes.inputPos = 0 ∧ out.tapes.output = [] ∧
        (∀ i, i ≠ tapes.status → out.tapes.workTapes i = (reply guess).workTapes i) := by
    let guesser := guessWorkWord (StackSym := Bool) tapes.guess
    let continuation := check.seq (transferOrAnswer tapes)
    obtain ⟨before, mid, after, _, rfl, hbefore, hmid, _, _, _⟩ :=
      Sequential.exists_runBranch_split guesser continuation hr ho
    have hguessClock := guessWorkWord_haltsWithin tapes.guess start count.size rfl hmarked hend
    obtain ⟨guess, hlen, rfl⟩ := (guessWorkWord_mem_branches tapes.guess start count.size
      rfl hmarked hend before).mp ((mem_branches_iff _ _ _ _).mpr
        ⟨hguessClock.length_le hbefore, mid, hbefore, hmid⟩)
    obtain ⟨tail, final', hr', _, hs, hf, _, hheads, hpos, hout, hwork, hu, _⟩ :=
      hvisit guess hlen
    have he := hu after out hr ho
    subst after
    rw [hr', Option.some.injEq] at hr
    exact ⟨guess, tail, hlen, rfl, hr ▸ hs, hr ▸ hf, hr ▸ hheads, hr ▸ hpos, hr ▸ hout,
      hr ▸ hwork⟩
  refine ⟨hclock, heach, fun _ _ => hclass, ?_, ?_⟩
  · apply orVisitSuccessEquiv machine entry tapes.status C parent pending hclock heach
    intro indices out hr hh
    obtain ⟨guess, tail, hlen, htrace, _, hf, _, _, _, _⟩ := hclass hr hh
    exact ⟨guess, tail, hlen, htrace, hf⟩
  · intro r q hstart hquerySpace js result hr
    let guesser := guessWorkWord (StackSym := Bool) tapes.guess
    let continuation := check.seq (transferOrAnswer tapes)
    have hg := guessWorkWord_haltsWithin tapes.guess start count.size rfl hmarked hend
    apply Sequential.runBranch_workTapePos guesser continuation start
      (P := fun pos => ∀ i, |pos i| ≤
        (max (r + (28 * count.size + 41)) q + (count.size + 3) : ℕ)) _ _ hr
    · intro js mid h i
      have hb := abs_workTapePos_le_of_length_le h hstart (hg.length_le h) i
      have he : r + (count.size + 1) ≤ r + (28 * count.size + 41) := by omega
      exact hb.trans (Int.ofNat_le.mpr
        (he.trans ((le_max_left _ _).trans (Nat.le_add_right _ _))))
    · intro before mid hb hh after final hf
      obtain ⟨guess, hlen, rfl⟩ := (guessWorkWord_mem_branches tapes.guess start count.size
        rfl hmarked hend before).mp ((mem_branches_iff _ _ _ _).mpr
          ⟨hg.length_le hb, mid, hb, hh⟩)
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hpos⟩ := hvisit guess hlen
      exact hpos hstart (hquerySpace guess hlen) after _
        (Sequential.runBranch_append guesser continuation hb hh hf)

/-- A deterministic inspection and case selection prepend the same trace to each
complete branch of the case. The case receives the full decoded tapes and stack. -/
private theorem inspect_dispatch_branches {Inspect Check : Type} (tapes : GateVisitTapes k)
    (inspect : CountingAuxPDA k Bool Bool Inspect) (orCheck : CountingAuxPDA k Bool Bool Check)
    (hdet : ∀ c : AuxPDA.Cfg k Bool Bool Inspect input, (inspect.actions c).length ≤ 1)
    {cfg done : AuxPDA.Cfg k Bool Bool Inspect input} {preTrace : List ℕ}
    (hrun : inspect.runBranch cfg preTrace = some done) (hh : done.Halted)
    {kind : GateKind Unit}
    (hkind : gateVisitKind tapes done.tapes.inputSymbol done.tapes.workTapeSymbols
      done.topSym = kind) (fuel : ℕ) :
    let cases := gateVisitCase tapes orCheck
    let selection := dispatch cases (gateVisitKind tapes)
    let entry := Sequential.left selection cfg
    let caseStart := Dispatch.start cases kind done
    let machine := inspect.seq selection
    machine.branches (preTrace.length + (fuel + 1)) entry =
      ((cases kind).branches fuel caseStart).image (fun trace => preTrace ++ 0 :: trace) ∧
      ((cases kind).HaltsWithin fuel caseStart →
        machine.HaltsWithin (preTrace.length + (fuel + 1)) entry) := by
  let cases := gateVisitCase tapes orCheck
  let selection := dispatch cases (gateVisitKind tapes)
  have hu (indices : List ℕ) (out : AuxPDA.Cfg k Bool Bool Inspect input)
      (hr : inspect.runBranch cfg indices = some out) (ho : out.Halted) : indices = preTrace :=
    runBranch_unique_of_actions_length_le_one inspect hdet hr hrun ho hh
  have hentry : Sequential.start selection done = Dispatch.entry (GateCaseState Check) done := rfl
  have hk : Dispatch.selected (gateVisitKind tapes) done = kind := hkind
  dsimp only
  constructor
  · change (inspect.seq selection).branches _ _ = _
    rw [Sequential.branches_of_unique_first inspect selection hrun hh hu, hentry,
      Dispatch.branches_entry, hk, Finset.image_image]
    rfl
  · intro hcase
    have hclock := haltsWithin_of_runBranch_of_actions_length_le_one inspect hdet hrun hh
    apply Sequential.haltsWithin_left inspect selection hclock
    intro indices out hr ho
    rw [hu indices out hr ho, hrun, Option.some.injEq] at hr
    rw [← hr, hentry]
    exact Dispatch.haltsWithin_entry cases (gateVisitKind tapes) done fuel (hk.symm ▸ hcase)

/-- Leaves and AND cases have at most one transition occurrence at each configuration. -/
private theorem gateVisitCase_actions_length_le_one {Check : Type} (tapes : GateVisitTapes k)
    (orCheck : CountingAuxPDA k Bool Bool Check) (kind : GateKind Unit)
    (hne : kind ≠ .or) (cfg : AuxPDA.Cfg k Bool Bool (GateCaseState Check kind) input) :
    ((gateVisitCase tapes orCheck kind).actions cfg).length ≤ 1 := by
  cases kind with
  | leaf b => cases hs : cfg.tapes.state <;> simp [actions, hs, gateVisitCase, finishGateLeaf]
  | or => exact (hne rfl).elim
  | and children =>
    cases children with
    | unary _ => exact pushWorkWord_actions_length_le_one tapes.left cfg
    | binary _ _ =>
      exact seq_actions_length_le_one _ _ (pushWorkWord_actions_length_le_one tapes.right)
        (pushWorkWord_actions_length_le_one tapes.left) cfg

/-- For prepared child buffers on distinct tapes, the binary case pushes both gate frames
in depth-first order. It moves just the two child heads to the ends of their words, preserving
the work contents and physical input and output. -/
private theorem gateVisitCase_binary_runBranch (tapes : GateVisitTapes k) {Check : Type}
    (orCheck : CountingAuxPDA k Bool Bool Check) (cfg : AuxPDA.Cfg k Bool Bool Unit input)
    (l r : Fin N) (pending : List (Fin N)) (hstate : cfg.tapes.state = some ())
    (hstack : cfg.stack = pendingGateBits pending) (hdisjoint : tapes.left ≠ tapes.right)
    (hleft : ∀ j ≤ N.size,
      cfg.tapes.workTapes tapes.left (cfg.tapes.workTapePos tapes.left + (j : ℤ)) =
        (finWord l).reverse[j]?)
    (hright : ∀ j ≤ N.size,
      cfg.tapes.workTapes tapes.right (cfg.tapes.workTapePos tapes.right + (j : ℤ)) =
        (finWord r).reverse[j]?) :
    ∃ out, (gateVisitCase tapes orCheck (.and (.binary () ()))).runBranch
      (Sequential.left (pushWorkWord tapes.left) cfg)
      (List.replicate (N.size + 1) 0 ++ List.replicate (N.size + 1) 0) = some out ∧
        out.Halted ∧ out.stack = pendingGateBits (l :: r :: pending) ∧
        out.tapes.workTapes = cfg.tapes.workTapes ∧
        out.tapes.workTapePos = Function.update
          (Function.update cfg.tapes.workTapePos tapes.right
            (cfg.tapes.workTapePos tapes.right + (N.size : ℤ))) tapes.left
          (cfg.tapes.workTapePos tapes.left + (N.size : ℤ)) ∧
        out.tapes.inputPos = cfg.tapes.inputPos ∧ out.tapes.output = cfg.tapes.output := by
  obtain ⟨middle, hr, hm, hmidStack, hmidWork, hmidPos, hmidInput, hmidOutput⟩ :=
    pushGateFrame_runBranch tapes.right cfg r pending hstate hstack hright
  let next := Sequential.start (pushWorkWord tapes.left) middle
  have hnextLeft : ∀ j ≤ N.size,
      next.tapes.workTapes tapes.left (next.tapes.workTapePos tapes.left + (j : ℤ)) =
        (finWord l).reverse[j]? := by
    intro j hj
    change middle.tapes.workTapes tapes.left (middle.tapes.workTapePos tapes.left + (j : ℤ)) = _
    rw [hmidWork, hmidPos, Function.update_of_ne hdisjoint]
    exact hleft j hj
  obtain ⟨out, hl, ho, hstack', hwork, hpos, hinput, houtput⟩ :=
    pushGateFrame_runBranch tapes.left next l (r :: pending) rfl hmidStack hnextLeft
  refine ⟨Sequential.right out, Sequential.runBranch_append _ _ hr hm hl,
    Option.map_eq_none_iff.mpr ho, hstack', hwork.trans hmidWork, ?_,
    hinput.trans hmidInput, houtput.trans hmidOutput⟩
  change out.tapes.workTapePos = _
  rw [hpos]
  change Function.update middle.tapes.workTapePos tapes.left
    (middle.tapes.workTapePos tapes.left + (N.size : ℤ)) = _
  rw [hmidPos, Function.update_of_ne hdisjoint]

open MultiTapeTM in
/-- Control states for popping and rewinding a gate, inspecting it, and dispatching to its case. -/
private abbrev GateVisitState (Inspect Check : Type) :=
  (Unit ⊕ RewindWorkState) ⊕ (Inspect ⊕ Option (Σ kind : GateKind Unit, GateCaseState Check kind))

/-- Pop and rewind the current gate, inspect its register, and dispatch to its gate case.
Inspection starts with the gate word head at its first cell and prepares the gate-kind
bits and child intervals. The OR
check puts the optional reversed child frame on the left tape with the head at the tag.
The controller records the verdict and pushes a frame on success. -/
private noncomputable def gateVisit (tapes : GateVisitTapes k) {Inspect Check : Type}
    (inspect : CountingAuxPDA k Bool Bool Inspect) (orCheck : CountingAuxPDA k Bool Bool Check) :
    CountingAuxPDA k Bool Bool (GateVisitState Inspect Check) :=
  (popGateRegister tapes.frame).seq
    (inspect.seq (dispatch (gateVisitCase tapes orCheck) (gateVisitKind tapes)))

open MultiTapeTM in
private noncomputable abbrev gateVisitEntry {Inspect Check : Type} (tapes : GateVisitTapes k)
    (inspect : CountingAuxPDA k Bool Bool Inspect) (check : CountingAuxPDA k Bool Bool Check)
    (cfg : AuxPDA.Cfg k Bool Bool Unit input) :
    AuxPDA.Cfg k Bool Bool (GateVisitState Inspect Check) input :=
  Sequential.left (inspect.seq (dispatch (gateVisitCase tapes check) (gateVisitKind tapes)))
    (Sequential.left (rewindAuxWorkWord tapes.frame) cfg)

open MultiTapeTM in
/-- Popping the gate frame and performing its inspection prepend fixed traces to every branch
of the selected case. The case clock bounds the complete visit together with those two traces.
Each prefix stays within the inspection and case bound enlarged by the short pop phase. -/
private theorem gateVisit_branches {Inspect Check : Type} (tapes : GateVisitTapes k)
    (inspect : CountingAuxPDA k Bool Bool Inspect) (orCheck : CountingAuxPDA k Bool Bool Check)
    (hdet : ∀ c : AuxPDA.Cfg k Bool Bool Inspect input, (inspect.actions c).length ≤ 1)
    {start popped : AuxPDA.Cfg k Bool Bool (Unit ⊕ RewindWorkState) input}
    {inspected : AuxPDA.Cfg k Bool Bool Inspect input} {popTrace queryTrace : List ℕ}
    (hpop : (popGateRegister tapes.frame).runBranch start popTrace = some popped)
    (hpopped : popped.Halted)
    (hquery : inspect.runBranch (Sequential.start inspect popped) queryTrace = some inspected)
    (hinspected : inspected.Halted) {kind : GateKind Unit}
    (hkind : gateVisitKind tapes inspected.tapes.inputSymbol inspected.tapes.workTapeSymbols
      inspected.topSym = kind) (fuel : ℕ) :
    let cases := gateVisitCase tapes orCheck
    let selection := dispatch cases (gateVisitKind tapes)
    let entry := Sequential.left (inspect.seq selection) start
    let target := Dispatch.start cases kind inspected
    let bound := popTrace.length + (queryTrace.length + (fuel + 1))
    (gateVisit tapes inspect orCheck).branches bound entry =
      ((cases kind).branches fuel target).image
        (fun trace => popTrace ++ queryTrace ++ 0 :: trace) ∧
      ((cases kind).HaltsWithin fuel target → (gateVisit tapes inspect orCheck).HaltsWithin
        bound entry) ∧
      ∀ {r q : ℕ}, (∀ i, |start.tapes.workTapePos i| ≤ (r : ℤ)) →
        (∀ choices out, inspect.runBranch (Sequential.start inspect popped) choices = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (q : ℤ)) →
        (∀ choices out, (cases kind).runBranch target choices = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (q : ℤ)) →
        ∀ choices out, (gateVisit tapes inspect orCheck).runBranch entry choices = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (max (r + popTrace.length) q : ℕ) := by
  let pop := popGateRegister tapes.frame
  let cases := gateVisitCase tapes orCheck
  let selection := dispatch cases (gateVisitKind tapes)
  let afterPop := inspect.seq selection
  have hpopDet := popGateRegister_actions_length_le_one (input := input) tapes.frame
  have hu (indices) (out : AuxPDA.Cfg k Bool Bool (Unit ⊕ RewindWorkState) input)
      (hr : pop.runBranch start indices = some out) (hh : out.Halted) : indices = popTrace :=
    runBranch_unique_of_actions_length_le_one pop hpopDet hr hpop hh hpopped
  have hentry : Sequential.start afterPop popped =
      Sequential.left selection (Sequential.start inspect popped) := by
    simp only [afterPop, Sequential.start, Sequential.left, seq_q₀, Cfg.withState, Cfg.mapState,
      Option.elim_some]
  obtain ⟨hbranches, hclock⟩ :=
    inspect_dispatch_branches tapes inspect orCheck hdet hquery hinspected hkind fuel
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · change (pop.seq afterPop).branches _ _ = _
    rw [Sequential.branches_of_unique_first pop afterPop hpop hpopped hu, hentry, hbranches,
      Finset.image_image]
    apply congrArg (fun f =>
      ((cases kind).branches fuel (Dispatch.start cases kind inspected)).image f)
    funext trace
    exact (List.append_assoc popTrace queryTrace (0 :: trace)).symm
  · intro hcase
    have hp := haltsWithin_of_runBranch_of_actions_length_le_one pop hpopDet hpop hpopped
    apply Sequential.haltsWithin_left pop afterPop hp
    intro indices out hr hh
    rw [hu indices out hr hh, hpop, Option.some.injEq] at hr
    rw [← hr, hentry]
    exact hclock hcase
  · intro r q hstart hinspect hcase choices out hr
    apply Sequential.abs_workTapePos_le_of_deterministic_first pop afterPop hpopDet hpop hpopped
      le_rfl hstart _ hr
    intro after final hrun
    rw [hentry] at hrun
    apply Sequential.runBranch_workTapePos inspect selection
      (P := fun pos => ∀ i, |pos i| ≤ (q : ℤ)) _ hinspect _ hrun
    intro before mid hb hm indices target ht
    have he := runBranch_unique_of_actions_length_le_one inspect hdet hb hquery hm hinspected
    rw [he, hquery, Option.some.injEq] at hb
    subst mid
    change selection.runBranch (Dispatch.entry _ inspected) indices = some target at ht
    cases indices with
    | nil =>
      obtain rfl := Option.some.inj ht
      exact hinspect queryTrace inspected hquery
    | cons j js =>
      rw [Dispatch.runBranch_entry, show Dispatch.selected (gateVisitKind tapes) inspected =
        kind from hkind] at ht
      cases j with
      | succ j => simp at ht
      | zero =>
        simp only [ite_true, Option.map_eq_some_iff] at ht
        obtain ⟨caseOut, hc, rfl⟩ := ht
        exact hcase js caseOut hc

open MultiTapeTM in
/-- Inspect the raw gate register and decode the buffered answer for the native dispatcher. -/
private noncomputable def inspectGateAnswer {Q : Type} (tm : MultiTapeTM (k + 1) Bool Q)
    (query : Fin (k + 1 + 1) ↪ Fin N) (framing : Fin 3 ↪ Fin N) (decoder : Fin 7 ↪ Fin N) :=
  ((ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic
    (frameWorkWord.extendTapes framing))).seq (prefixQuery tm query)).seq
      (decodeGateAnswerAux decoder)

open MultiTapeTM in
/-- An inspection query returning an encoded gate kind can hand its buffered output directly
to the decoder. From a prepared raw register, the composed phase has a unique complete trace
and gives the dispatcher the selected tag and both child words at their first cells. -/
private theorem inspectGateAnswer_runBranch {Q : Type} (tm : MultiTapeTM (k + 1) Bool Q)
    (query : Fin (k + 1 + 1) ↪ Fin N) (framing : Fin 3 ↪ Fin N) (decoder : Fin 7 ↪ Fin N)
    (tapes : GateVisitTapes N)
    (hshared : framing 0 = query (Fin.last (k + 1)))
    (hsep : ∀ i : Fin (k + 1), query i.castSucc ∉ Set.range framing)
    (hsource : decoder 5 = query (Fin.last k).castSucc)
    (htag : ∀ i : Fin 3, tapes.tagBits i = decoder ((i.castAdd 2).castAdd 2))
    (hleft : tapes.left = decoder 3) (hright : tapes.right = decoder 4)
    (word : List Bool) (kind : GateKind (List Bool))
    (otherTapes : Fin N → ℤ → Option Bool) (heads : Fin N → ℤ) (stack : List Bool)
    (hblank : ∀ i : Fin (k + 1), otherTapes (query i.castSucc) = fun _ => none)
    (hhead : ∀ i : Fin (k + 1), heads (query i.castSucc) = 0) :
    let pre := delimit word
    let packed := embed framing
      ((wordsCfgAt input 0 (some ()) ![pre, word, []] []).shift ![1, 0, 0]) otherTapes heads
    let source := Function.update (fun _ => []) (Fin.last k) (encGateKind encBits kind)
    let initial := InputPrefix.config pre (tm.initCfg (pre ++ input))
    let queryEntry : AuxPDA.Cfg N Bool Bool _ input :=
      ⟨embed query initial packed.workTapes packed.workTapePos, stack⟩
    let answer := InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q) source [])
    let buffered := embed query answer packed.workTapes packed.workTapePos
    let raw := (wordsCfgAt input 0 (some ()) ![[], word, []] []).shift ![1, 0, 0]
    let decoded := embed decoder (wordsCfgAt input 0 (none : Option GateAnswerDecoderState)
      (decodedGateAnswerWords (Function.Embedding.refl (Fin 7)) kind
        (Function.update (fun _ => []) 5 (encGateKind encBits kind))) [])
      buffered.workTapes buffered.workTapePos
    let machine := inspectGateAnswer tm query framing decoder
    let cfg := ⟨(embed framing raw otherTapes heads).withState (some machine.q₀), stack⟩
    ∀ {indices},
      (prefixQuery tm query).runBranch queryEntry indices =
        some ⟨buffered, stack⟩ →
      (∀ i : Fin 7, i ≠ 5 → buffered.workTapes (decoder i) = fun _ => none) →
      (∀ i : Fin 7, buffered.workTapePos (decoder i) = 0) →
      machine.HaltsWithin
        (6 * word.length + 15 + indices.length + (30 * (encGateKind encBits kind).length + 80))
        cfg ∧
        (∃! trace, ∃ out, machine.runBranch cfg trace = some out ∧ out.Halted ∧
          out.stack = stack ∧ out.tapes.inputPos = 0 ∧
          gateVisitKind tapes out.tapes.inputSymbol out.tapes.workTapeSymbols out.topSym =
            kind.map (fun _ => ()) ∧
          out.tapes.workTapePos tapes.left = 0 ∧ out.tapes.workTapePos tapes.right = 0 ∧
          out.tapes.workTapes tapes.left = tapeOfList (gateAnswerWord (.inr true) kind) ∧
          out.tapes.workTapes tapes.right = tapeOfList (gateAnswerWord (.inr false) kind) ∧
          out.tapes.workTapes = decoded.workTapes ∧ out.tapes.workTapePos = decoded.workTapePos ∧
          out.tapes.output = []) ∧
        ∀ {r q : ℕ}, (∀ i, |cfg.tapes.workTapePos i| ≤ (r : ℤ)) →
          (∀ choices out, (prefixQuery tm query).runBranch queryEntry choices = some out →
            ∀ i, |out.tapes.workTapePos i| ≤ (q : ℤ)) →
          ∀ choices out, machine.runBranch cfg choices = some out → ∀ i,
            |out.tapes.workTapePos i| ≤
              (max (r + (6 * word.length + 15)) q +
                (30 * (encGateKind encBits kind).length + 80) : ℕ) := by
  dsimp only
  intro indices hquery hspare hheads
  let pre := delimit word
  let packed := embed framing
    ((wordsCfgAt input 0 (some ()) ![pre, word, []] []).shift ![1, 0, 0]) otherTapes heads
  let source := Function.update (fun _ => []) (Fin.last k) (encGateKind encBits kind)
  let answer := InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q) source [])
  let buffered := embed query answer packed.workTapes packed.workTapePos
  let frameTM := frameWorkWord.extendTapes framing
  let prepare := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic frameTM)
  let inspect := prepare.seq (prefixQuery tm query)
  let decode := decodeGateAnswerAux decoder
  let raw := (wordsCfgAt input 0 (some ()) ![[], word, []] []).shift ![1, 0, 0]
  let start := embed framing raw otherTapes heads
  have hhalt : buffered.Halted := (InputPrefix.config_halted_iff pre _).mpr
    (show (wordsCfg (pre ++ input) (none : Option Q) source []).Halted from rfl)
  obtain ⟨hclock, ⟨queryTrace, hrun, _⟩, hquerySpace⟩ :=
    frameWorkWord_prefixQuery_runBranch tm query framing hshared hsep word 0
      otherTapes heads hblank hhead stack hquery hhalt
  have hqueryLen := hclock.length_le hrun
  let ws : Fin 7 → List Bool := Function.update (fun _ => []) 5 (encGateKind encBits kind)
  have hws (i : Fin 7) (hi : i ≠ 5) : ws i = [] := Function.update_of_ne hi _ _
  have hclear (i : Fin 5) : ws (i.castAdd 2) = [] := by
    apply hws
    intro he
    exact (Nat.ne_of_lt i.isLt) (congrArg Fin.val he)
  obtain ⟨_, _, ⟨decodeTrace, ⟨hdecodeLen, hdec⟩, _⟩, hkind, hl, hr⟩ :=
    decodeGateAnswerAux_runBranch (input := input) tapes decoder htag hleft hright kind 0 ws
      buffered.workTapes buffered.workTapePos stack []
      (Function.update_self _ _ _) (hws 6 (by decide)) hclear
  have htapes (i : Fin 7) :
      buffered.workTapes (decoder i) = (wordsCfgAt input 0 (some decode.q₀) ws []).workTapes i := by
    by_cases hi : i = 5
    · subst i
      rw [hsource, embed_workTapes_embed, InputPrefix.config_workTapes]
      simp [source, ws, wordsCfg, wordsCfgAt]
    · rw [hspare i hi]
      simp [wordsCfgAt, hws i hi]
  have hdata : embed decoder (wordsCfgAt input 0 (some decode.q₀) ws [])
      buffered.workTapes buffered.workTapePos = buffered.withState (some decode.q₀) := by
    rw [embed_eq_of_forall_embed decoder _ htapes hheads]
    have ha := InputPrefix.config_wordsCfg (input := input) pre
      (delimit_ne_nil word) (none : Option Q) source []
    refine Cfg.ext rfl ?_ rfl rfl ?_
    · exact (congrArg Cfg.inputPos ha).symm
    · exact (congrArg Cfg.output ha).symm
  let ready := embed decoder (wordsCfgAt input 0 (none : Option GateAnswerDecoderState)
    (decodedGateAnswerWords (Function.Embedding.refl (Fin 7)) kind ws) [])
    buffered.workTapes buffered.workTapePos
  change decode.runBranch
    ⟨embed decoder (wordsCfgAt input 0 (some decode.q₀) ws [])
      buffered.workTapes buffered.workTapePos, stack⟩ decodeTrace = some ⟨ready, stack⟩ at hdec
  rw [hdata] at hdec
  have hmid {State : Type} : (Sequential.right (First := State) (⟨buffered, stack⟩ :
      AuxPDA.Cfg N Bool Bool _ input)).Halted := Option.map_eq_none_iff.mpr hhalt
  have hfull := Sequential.runBranch_append inspect decode hrun hmid hdec
  have hentry : Sequential.left decode (Sequential.left (prefixQuery tm query)
      ⟨start.withState (some prepare.q₀), stack⟩) =
      ⟨start.withState (some (inspectGateAnswer tm query framing decoder).q₀), stack⟩ := by
    simp only [Sequential.left, Cfg.withState, Cfg.mapState, Option.elim_some, inspectGateAnswer,
      seq_q₀, prepare, frameTM]
  rw [hentry] at hfull
  have hinspectDet : ∀ c : AuxPDA.Cfg N Bool Bool _ input, (inspect.actions c).length ≤ 1 :=
    seq_actions_length_le_one prepare (prefixQuery tm query)
      (ofDeterministic_actions_length_le_one frameTM)
      (prefixQuery_actions_length_le_one tm query)
  have hdecodeDet : ∀ c : AuxPDA.Cfg N Bool Bool _ input, (decode.actions c).length ≤ 1 :=
    ofDeterministic_actions_length_le_one _
  have hdet := seq_actions_length_le_one inspect decode hinspectDet hdecodeDet
  have hfinished {State : Type} : (Sequential.right (First := State)
      (⟨ready, stack⟩ : AuxPDA.Cfg N Bool Bool _ input)).Halted := rfl
  have hbound := haltsWithin_of_runBranch_of_actions_length_le_one _ hdet hfull hfinished
  refine ⟨hbound.mono ?_, ⟨queryTrace ++ decodeTrace, ⟨_, hfull, hfinished, rfl, rfl,
    hkind, ?_, ?_, hl, hr, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add hqueryLen hdecodeLen
  · change ready.workTapePos tapes.left = 0
    rw [hleft, embed_workTapePos_embed]
    rfl
  · change ready.workTapePos tapes.right = 0
    rw [hright, embed_workTapePos_embed]
    rfl
  · rintro other ⟨out, hr, hh, _⟩
    exact runBranch_unique_of_actions_length_le_one _ hdet hr hfull hh hfinished
  · intro r q hstart hqueryPos trace out hrun'
    rw [← hentry] at hrun'
    have hd :=
      (haltsWithin_of_runBranch_of_actions_length_le_one _ hdecodeDet hdec rfl).mono hdecodeLen
    exact Sequential.abs_workTapePos_le_of_short_second inspect decode hinspectDet
      hrun hmid (hquerySpace hstart hqueryPos) hd hrun'

open MultiTapeTM in
/-- Unpack the guess after an OR query, or leave it in place for other gate kinds. -/
private noncomputable def restoreGateGuess (tape : Fin k) (packed : Bool) :
    MultiTapeTM k Bool (if packed then EraseFrameState else Unit) :=
  match packed with
  | true => eraseFrame.freezeInput.extendTapes (tapeEmb tape)
  | false => nop k Bool

open MultiTapeTM in
/-- Restore the work tapes before the next visit. An OR case removes the framed parent
from its guess tape, then all cases clear the selected scratch tapes. -/
private noncomputable def restoreGateScratch (tapes : GateVisitTapes k) (scratch : List (Fin k))
    (packed : Bool) : CountingAuxPDA k Bool Bool
      ((if packed then EraseFrameState else Unit) ⊕ ClearWorkTapesState scratch) :=
  ofMultiTapeCTM (MultiTapeCTM.ofDeterministic
    ((restoreGateGuess tapes.guess packed).seq (clearWorkTapes Bool scratch)))

/-- The data left after restoring a gate's scratch tapes and, when selected, unpacking
its guess. All selected scratch heads return to their original coordinates. -/
private def restoredGateScratch {State : Type} (tapes : GateVisitTapes k)
    (scratch : List (Fin k)) (origins : Fin k → ℤ) (packed : Bool) (guess : List Bool)
    (cfg : Cfg k Bool State input) : Cfg k Bool Unit input :=
  { cfg.withState none with
    workTapes := fun i => if i ∈ scratch then fun _ => none
      else if packed ∧ i = tapes.guess then tapeOfList guess else cfg.workTapes i
    workTapePos := fun i => if i ∈ scratch then origins i
      else if packed ∧ i = tapes.guess then 0 else cfg.workTapePos i }

open MultiTapeTM in
private theorem runsBetween_restoreGateGuess (tape : Fin k) (c : Cfg k Bool Unit input)
    (parent : Option (List Bool)) (guess : List Bool)
    (hpacked : ∀ word, parent = some word →
      c.workTapes tape = (fun z => tapeOfList (delimit word ++ guess) (z + (delimit word).length)) ∧
      c.workTapePos tape = -(delimit word).length) :
    let d : Cfg k Bool Unit input :=
      if parent.isSome then
        { c with workTapes := Function.update c.workTapes tape (tapeOfList guess)
                 workTapePos := Function.update c.workTapePos tape 0 }
      else c
    let cost := parent.elim 1 (fun word => 2 * word.length + 1)
    RunsBetween (restoreGateGuess tape parent.isSome) c d cost (k * (cost + 1)) := by
  cases parent with
  | none =>
    apply RunsBetween.of_runFrom
    change (nop k Bool).runFrom (c.withState (some ())) 1 = c.withState none
    exact runFrom_nop_withState c
  | some word =>
    obtain ⟨hw, hp⟩ := hpacked word rfl
    let o : ℤ := -(delimit word).length
    have hz : o + (delimit word).length = 0 := by simp [o]
    let start : Cfg 1 Bool Unit [] :=
      tapesCfg [] (fun _ => delimit word ++ guess) (fun _ => o) (fun _ => o) c.output
    let stop : Cfg 1 Bool Unit [] :=
      tapesCfg [] (fun _ => guess) (fun _ => 0) (fun _ => 0) c.output
    have hview : viewCfg (tapeEmb tape) c =
        (FreezeInput.atPos c.inputPos start).withState c.state := by
      refine Cfg.ext rfl rfl (funext fun _ => ?_) (funext fun _ => hp) rfl
      change c.workTapes tape = _
      rw [hw]
      funext z
      change tapeOfList (delimit word ++ guess) (z + (delimit word).length) =
        tapeOfList (delimit word ++ guess) (z - o)
      rw [show z - o = z + (delimit word).length by exact sub_neg_eq_add _ _]
    have hsmall : RunsBetween eraseFrame.freezeInput (viewCfg (tapeEmb tape) c)
        (FreezeInput.atPos c.inputPos stop) (2 * word.length + 1) (1 * (2 * word.length + 1 + 1)) :=
      RunsBetween.of_runFrom (by
        rw [hview]
        change eraseFrame.freezeInput.runFrom (FreezeInput.atPos c.inputPos
          (start.withState (some eraseFrame.q₀))) _ = _
        rw [FreezeInput.runFrom_atPos]
        exact congrArg (FreezeInput.atPos c.inputPos) (by
          simpa only [start, stop, hz] using (runsBetween_eraseFrame word guess o c.output).1))
    have h := hsmall.extendTapes (tapeEmb tape) (c := c)
    apply RunsBetween.of_runFrom
    simp only [Option.isSome_some, Option.elim_some, restoreGateGuess]
    rw [h.1, embed_tapeEmb]
    refine Cfg.ext rfl rfl ?_ rfl rfl
    exact congrArg (Function.update c.workTapes tape) (funext fun z => by
      simp [stop, FreezeInput.atPos])

open MultiTapeTM in
/-- Replace a packed replay register by the buffered query answer. Tape `copy 0` holds
the packed old register, `copy 1` holds the answer, and `copy 2` is blank scratch. -/
private noncomputable def commitReplayWeight (copy : Fin 3 ↪ Fin k) :=
  (restoreGateGuess (copy 0) true).seq (replaceWorkWord copy true)

open MultiTapeTM in
/-- An answer at cell zero replaces the packed register at cell zero. The source answer,
physical input head and other work tapes are retained. Both time and visited cells are
linear in the lengths of the gate word, old register and answer. -/
private theorem runsBetween_commitReplayWeight (copy : Fin 3 ↪ Fin k) (c : Cfg k Bool Unit input)
    (gate old next : List Bool)
    (hpack : c.workTapes (copy 0) =
      fun z => tapeOfList (delimit gate ++ old) (z + (delimit gate).length))
    (hpackHead : c.workTapePos (copy 0) = -(delimit gate).length)
    (hanswer : c.workTapes (copy 1) = tapeOfList next)
    (hscratch : c.workTapes (copy 2) = tapeOfList [])
    (hanswerHead : c.workTapePos (copy 1) = 0)
    (hscratchHead : c.workTapePos (copy 2) = 0) :
    let cost := (2 * gate.length + 1) + ((0 + 2 + 3 * (old.length + 1) + 1) +
      (3 * next.length + 10))
    RunsBetween (commitReplayWeight copy) c
      { c with
        workTapes := Function.update c.workTapes (copy 0) (tapeOfList next)
        workTapePos := Function.update c.workTapePos (copy 0) 0 }
      cost (k * (cost + 1)) := by
  let tape := copy 0
  let unpacked : Cfg k Bool Unit input := { c with
    workTapes := Function.update c.workTapes tape (tapeOfList old)
    workTapePos := Function.update c.workTapePos tape 0 }
  have hunpack := runsBetween_restoreGateGuess tape c (some gate) old
    (fun _ h => Option.some.inj h ▸ ⟨hpack, hpackHead⟩)
  have ht (i : Fin 3) : unpacked.workTapes (copy i) = tapeOfList (![old, next, []] i) := by
    fin_cases i <;> simp [unpacked, tape, copy.injective.eq_iff, hanswer, hscratch]
  have hp (i : Fin 3) : unpacked.workTapePos (copy i) = 0 := by
    fin_cases i <;> simp [unpacked, tape, copy.injective.eq_iff, hanswerHead, hscratchHead]
  have hfull := hunpack.seq (runsBetween_replaceWorkWord copy true unpacked old next ht hp)
  simp only [unpacked, tape, Function.update_idem] at hfull
  apply RunsBetween.of_runFrom
  exact hfull.1

open MultiTapeTM in
/-- Apply the packed weight query and install its answer on the live accumulator tape. -/
private noncomputable def advanceNativeReplayWeight {Q : Type} (tm : MultiTapeTM (k + 1) Bool Q)
    (layout : Fin (k + 1 + 1) ↪ Fin N) (registers : Fin 4 ↪ Fin N) (copy : Fin 3 ↪ Fin N) :=
  (packedPrefixQuery tm layout registers Bool).seq
    (ofMultiTapeCTM (MultiTapeCTM.ofDeterministic (commitReplayWeight copy)))

open MultiTapeTM in
/-- Running a buffered weight query on the live gate and accumulator installs the exact
answer back at the accumulator's original head coordinate. The phases have a unique
complete trace and preserve the popped gate, physical input cursor and pending stack. -/
private theorem advanceNativeReplayWeight_runBranch {Q : Type} (tm : MultiTapeTM (k + 1) Bool Q)
    (layout : Fin (k + 1 + 1) ↪ Fin N) (registers : Fin 4 ↪ Fin N) (copy : Fin 3 ↪ Fin N)
    (hshared : registers 0 = layout (Fin.last (k + 1)))
    (hsep : ∀ i : Fin (k + 1), layout i.castSucc ∉ Set.range registers)
    (hstate : copy 0 = registers 3) (hanswer : copy 1 = layout (Fin.last k).castSucc)
    (hscratch : copy 2 = registers 2)
    (gate old next : List Bool) (tapes : Fin N → ℤ → Option Bool) (heads : Fin N → ℤ)
    (hblank : ∀ i : Fin (k + 1), tapes (layout i.castSucc) = fun _ => none)
    (hhead : ∀ i : Fin (k + 1), heads (layout i.castSucc) = 0) (stack : List Bool) :
    let word := encPair encBits encBits (gate, old)
    let pre := delimit word
    let ready := packedPrefixQueryReady (input := input) registers gate old tapes heads
    let initial := InputPrefix.config pre (tm.initCfg (pre ++ input))
    let queryEntry : AuxPDA.Cfg N Bool Bool _ input :=
      ⟨embed layout initial ready.workTapes ready.workTapePos, stack⟩
    let reply := wordsCfg (pre ++ input) (none : Option Q)
      (Function.update (fun _ => []) (Fin.last k) next) []
    let done := embed layout (InputPrefix.config pre reply) ready.workTapes ready.workTapePos
    let origins : Fin 4 → ℤ := ![1, 0, 0, 0]
    let raw := FreezeInput.atPos (input := input) 0
      (tapesCfg [] ![[], gate, [], old] origins origins [])
    let query := packedPrefixQuery tm layout registers Bool
    let store := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic
      (commitReplayWeight copy))
    let entry := Sequential.left store
      ⟨(embed registers raw tapes heads).withState (some query.q₀), stack⟩
    let packSteps := 6 * gate.length + 15 + ((delimit gate).length + 1 +
      ((delimit gate).length + 2))
    let storeSteps := (2 * gate.length + 1) + ((0 + 2 + 3 * (old.length + 1) + 1) +
      (3 * next.length + 10))
    ∀ {indices},
      (prefixQuery tm layout).runBranch queryEntry indices =
        some ⟨done, stack⟩ →
      (advanceNativeReplayWeight tm layout registers copy).HaltsWithin
        (packSteps + (6 * word.length + 15 + indices.length) + storeSteps) entry ∧
      (∃! trace, ∃ final,
        (advanceNativeReplayWeight tm layout registers copy).runBranch entry trace = some final ∧
        final.Halted ∧ final.stack = stack ∧ final.tapes.inputPos = 0 ∧ final.tapes.output = [] ∧
        final.tapes.workTapes = Function.update done.workTapes (copy 0) (tapeOfList next) ∧
        final.tapes.workTapePos = Function.update done.workTapePos (copy 0) 0 ∧
        final.tapes.workTapes (registers 1) = tapeOfList gate ∧
        final.tapes.workTapePos (registers 1) = 0) ∧
      ∀ {r q : ℕ}, (∀ i, |entry.tapes.workTapePos i| ≤ (r : ℤ)) →
        (∀ choices out, (prefixQuery tm layout).runBranch queryEntry choices = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (q : ℤ)) →
        ∀ choices out, (advanceNativeReplayWeight tm layout registers copy).runBranch
          entry choices = some out → ∀ i,
          |out.tapes.workTapePos i| ≤ (max (r + packSteps + (6 * word.length + 15)) q +
            storeSteps : ℕ) := by
  dsimp only
  intro indices hquery
  let word := encPair encBits encBits (gate, old)
  let pre := delimit word
  let ready := packedPrefixQueryReady (input := input) registers gate old tapes heads
  let words := Function.update (fun _ => []) (Fin.last k) next
  let reply := wordsCfg (pre ++ input) (none : Option Q) words []
  let done := embed layout (InputPrefix.config pre reply) ready.workTapes ready.workTapePos
  let query := packedPrefixQuery tm layout registers Bool
  have hhalt : done.Halted := (InputPrefix.config_halted_iff pre reply).mpr rfl
  obtain ⟨hclock, ⟨trace, ⟨buffered, hr, hh, hw, hp, hs, hinput, hout⟩, _⟩, hquerySpace⟩ :=
    packedPrefixQuery_runBranch tm layout registers hshared hsep gate old tapes heads
      hblank hhead stack hquery hhalt
  have houtside {i : Fin 4} (hi : i ≠ 0) : registers i ∉ Set.range layout := by
    rintro ⟨j, hj⟩
    cases j using Fin.lastCases with
    | last => exact hi (registers.injective (hj.symm.trans hshared.symm))
    | cast j => exact hsep j ⟨i, hj.symm⟩
  have h3 := houtside (i := 3) (by decide)
  have h2 := houtside (i := 2) (by decide)
  have h1 := houtside (i := 1) (by decide)
  obtain ⟨hpacked, hpHead, hscratchBlank, hsHead, hgateWord, hgHead⟩ :=
    packedPrefixQueryReady_registers (input := input) registers gate old tapes heads
  let c := buffered.tapes.withState (none : Option Unit)
  have hdata : c.inputPos = 0 ∧ c.output = [] := by
    have hwords := InputPrefix.config_wordsCfg (input := input) pre
      (delimit_ne_nil word) (none : Option Q) words []
    exact ⟨hinput.trans (congrArg Cfg.inputPos hwords),
      hout.trans (congrArg Cfg.output hwords)⟩
  let storeSteps := (2 * gate.length + 1) +
    ((0 + 2 + 3 * (old.length + 1) + 1) + (3 * next.length + 10))
  have hc : RunsBetween (commitReplayWeight copy) c
      { c with
        workTapes := Function.update c.workTapes (copy 0) (tapeOfList next)
        workTapePos := Function.update c.workTapePos (copy 0) 0 }
      storeSteps (N * (storeSteps + 1)) := by
    apply runsBetween_commitReplayWeight copy c gate old next
    · change buffered.tapes.workTapes (copy 0) = _
      rw [hstate, hw, embed_workTapes_of_notMem_range _ _ _ _ h3]
      exact hpacked
    · change buffered.tapes.workTapePos (copy 0) = _
      rw [hstate, hp, embed_workTapePos_of_notMem_range _ _ _ _ h3]
      exact hpHead
    · change buffered.tapes.workTapes (copy 1) = _
      rw [hanswer, hw, embed_workTapes_embed, InputPrefix.config_workTapes]
      simp [wordsCfg]
    · change buffered.tapes.workTapes (copy 2) = _
      rw [hscratch, hw, embed_workTapes_of_notMem_range _ _ _ _ h2]
      exact hscratchBlank
    · change buffered.tapes.workTapePos (copy 1) = 0
      rw [hanswer, hp, embed_workTapePos_embed, InputPrefix.config_workTapePos]
      rfl
    · change buffered.tapes.workTapePos (copy 2) = 0
      rw [hscratch, hp, embed_workTapePos_of_notMem_range _ _ _ _ h2]
      exact hsHead
  let storeTM := commitReplayWeight copy
  let store := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic storeTM)
  have hentry : Sequential.start store buffered =
      (⟨c.withState (some storeTM.q₀), buffered.stack⟩ : AuxPDA.Cfg N Bool Bool _ input) := rfl
  have hfinish :
      (storeTM.runFrom (Sequential.start store buffered).tapes storeSteps).Halted := by
    rw [hentry, hc.1]
    rfl
  obtain ⟨suffix, ⟨hlen, hstore⟩, _⟩ :=
    existsUnique_runBranch_ofDeterministic storeTM (Sequential.start store buffered) _ hfinish
  have hrun := Sequential.runBranch_append query store hr hh hstore
  rw [hentry, hc.1] at hrun
  have hdet (cfg : AuxPDA.Cfg N Bool Bool _ input) :
      ((query.seq store).actions cfg).length ≤ 1 :=
    seq_actions_length_le_one query store (packedPrefixQuery_actions_length_le_one tm layout _)
      (ofDeterministic_actions_length_le_one storeTM) cfg
  have hclock' := haltsWithin_of_runBranch_of_actions_length_le_one _ hdet hrun rfl
  have hgate : registers 1 ≠ copy 0 := by
    rw [hstate, registers.injective.ne_iff]
    decide
  refine ⟨hclock'.mono ?_, ⟨trace ++ suffix,
    ⟨_, hrun, rfl, hs, hdata.1, hdata.2, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add (hclock.length_le hr) hlen
  · exact congrArg (Function.update · (copy 0) (tapeOfList next)) hw
  · exact congrArg (Function.update · (copy 0) 0) hp
  · change Function.update buffered.tapes.workTapes (copy 0) (tapeOfList next)
      (registers 1) = _
    rw [Function.update_of_ne hgate, hw, embed_workTapes_of_notMem_range _ _ _ _ h1]
    exact hgateWord
  · change Function.update buffered.tapes.workTapePos (copy 0) 0 (registers 1) = _
    rw [Function.update_of_ne hgate, hp, embed_workTapePos_of_notMem_range _ _ _ _ h1]
    exact hgHead
  · rintro other ⟨out, ho, hhalted, _⟩
    exact runBranch_unique_of_actions_length_le_one _ hdet ho hrun hhalted rfl
  · intro r q hstart hqueryPos choices out ho
    have hstoreClock := (ofMultiTapeCTM_haltsWithin_iff (MultiTapeCTM.ofDeterministic storeTM)
      storeSteps (Sequential.start store buffered).tapes buffered.stack).mpr
      ((MultiTapeCTM.haltsWithin_ofDeterministic_iff storeTM _ _).mpr hfinish)
    exact Sequential.abs_workTapePos_le_of_short_second query store
      (packedPrefixQuery_actions_length_le_one tm layout registers) hr hh
      (hquerySpace hstart hqueryPos) hstoreClock ho

open MultiTapeTM in
/-- Reusing a visit's scratch tapes adds one deterministic suffix. It returns each scratch head to
its original coordinate and, after an OR query, restores the original-width guess word at cell
zero. The pending stack, physical input and tapes outside the reset are preserved. -/
private theorem restoreGateScratch_runBranch {State : Type} (tapes : GateVisitTapes k)
    (scratch : List (Fin k)) (hn : scratch.Nodup) (hguess : tapes.guess ∉ scratch)
    (cfg : AuxPDA.Cfg k Bool Bool State input) (parent : Option (List Bool)) (guess : List Bool)
    (words : Fin k → List Bool) (origins : Fin k → ℤ) (offsets : Fin k → ℕ)
    (hpacked : ∀ word, parent = some word →
      cfg.tapes.workTapes tapes.guess =
        (fun z => tapeOfList (delimit word ++ guess) (z + (delimit word).length)) ∧
      cfg.tapes.workTapePos tapes.guess = -(delimit word).length)
    (ht : ∀ i ∈ scratch, cfg.tapes.workTapes i = fun z => tapeOfList (words i) (z - origins i))
    (hh : ∀ i ∈ scratch, cfg.tapes.workTapePos i = (offsets i : ℤ) + origins i)
    (hb : ∀ i ∈ scratch, offsets i ≤ (words i).length) :
    let machine := restoreGateScratch tapes scratch parent.isSome
    let cost := parent.elim 1 (fun word => 2 * word.length + 1) +
      ((scratch.map fun i => offsets i + 2 + 3 * ((words i).length + 1)).sum + 1)
    let data := restoredGateScratch tapes scratch origins parent.isSome guess cfg.tapes
    let finish : AuxPDA.Cfg k Bool Bool _ input := ⟨data.withState none, cfg.stack⟩
    machine.HaltsWithin cost (Sequential.start machine cfg) ∧
      ∃! trace, machine.runBranch (Sequential.start machine cfg) trace = some finish := by
  let c := cfg.tapes.withState (none : Option Unit)
  let d : Cfg k Bool Unit input :=
    if parent.isSome then { c with
      workTapes := Function.update c.workTapes tapes.guess (tapeOfList guess)
      workTapePos := Function.update c.workTapePos tapes.guess 0 } else c
  have hfirst := runsBetween_restoreGateGuess tapes.guess c parent guess hpacked
  have hd (i : Fin k) (hi : i ≠ tapes.guess) :
      d.workTapes i = cfg.tapes.workTapes i ∧ d.workTapePos i = cfg.tapes.workTapePos i := by
    by_cases hp : parent.isSome <;> simp [d, c, hp, Cfg.withState, Function.update_of_ne hi]
  have hne (i : Fin k) (hi : i ∈ scratch) : i ≠ tapes.guess := fun he => hguess (he ▸ hi)
  have hclear := runsBetween_clearWorkTapes scratch hn d words origins offsets
    (fun i hi => (hd i (hne i hi)).1.trans (ht i hi))
    (fun i hi => (hd i (hne i hi)).2.trans (hh i hi)) hb
  let tm := (restoreGateGuess tapes.guess parent.isSome).seq (clearWorkTapes Bool scratch)
  let machine := restoreGateScratch tapes scratch parent.isSome
  have hentry : Sequential.start machine cfg =
      ⟨c.withState (some tm.q₀), cfg.stack⟩ := rfl
  have hrun := (hfirst.seq hclear).1
  have hhalt : (tm.runFrom (c.withState (some tm.q₀))
      (parent.elim 1 (fun word => 2 * word.length + 1) +
        ((scratch.map fun i => offsets i + 2 + 3 * ((words i).length + 1)).sum + 1))).Halted := by
    rw [hrun]
    rfl
  obtain ⟨trace, ⟨hlen, hr⟩, _⟩ := existsUnique_runBranch_ofDeterministic tm
    (⟨c.withState (some tm.q₀), cfg.stack⟩ : AuxPDA.Cfg k Bool Bool _ input) _ hhalt
  have he : ∀ i, d.workTapes i =
        (if parent.isSome ∧ i = tapes.guess then tapeOfList guess else cfg.tapes.workTapes i) ∧
      d.workTapePos i =
        (if parent.isSome ∧ i = tapes.guess then 0 else cfg.tapes.workTapePos i) := by
    intro i
    by_cases hp : parent.isSome <;> by_cases hi : i = tapes.guess <;>
      simp [d, c, hp, hi, Cfg.withState]
  rw [hrun] at hr
  dsimp only
  rw [show Sequential.start (restoreGateScratch tapes scratch parent.isSome) cfg = _ from hentry]
  have hdata : d.inputPos = cfg.tapes.inputPos ∧ d.output = cfg.tapes.output := by
    by_cases hp : parent.isSome <;> simp [d, c, hp, Cfg.withState]
  have hf : ({ d with
      workTapes := fun i => if i ∈ scratch then fun _ => none else d.workTapes i
      workTapePos := fun i => if i ∈ scratch then origins i else d.workTapePos i } :
      Cfg k Bool Unit input).withState
        (none : Option ((if parent.isSome then EraseFrameState else Unit) ⊕
          ClearWorkTapesState scratch)) =
        (restoredGateScratch tapes scratch origins parent.isSome guess cfg.tapes).withState none :=
    Cfg.ext rfl hdata.1
      (funext fun i => by simp only [restoredGateScratch, Cfg.withState, (he i).1])
      (funext fun i => by simp only [restoredGateScratch, Cfg.withState, (he i).2]) hdata.2
  rw [hf] at hr
  have hdet := ofDeterministic_actions_length_le_one (input := input) (Stack := Bool) tm
  refine ⟨(haltsWithin_of_runBranch_of_actions_length_le_one _ hdet hr rfl).mono hlen,
    trace, hr, ?_⟩
  exact fun other ho => runBranch_unique_of_actions_length_le_one _ hdet ho hr rfl rfl

/-- The mutable tape layout of a replay visit. The gate register, guess register, status,
and weight stay live across visits. The scratch tapes return to their specified origins. -/
structure ReplayVisitLayout (k : ℕ) where
  /-- The tapes read by the gate dispatcher and transfer cases. -/
  gate : GateVisitTapes k
  /-- The live seed and weight register. -/
  weight : Fin k
  /-- The finite list of tapes to clear after each visit. -/
  scratch : List (Fin k)
  /-- The coordinate where each scratch word starts. -/
  origin : Fin k → ℤ
  /-- Each scratch tape is cleared once. -/
  scratch_nodup : scratch.Nodup
  /-- The four retained registers have distinct tapes. -/
  registers_nodup : [gate.frame, gate.guess, gate.status, weight].Nodup
  /-- The scratch sweep cannot overwrite retained registers. -/
  scratch_separate : ∀ i ∈ [gate.frame, gate.guess, gate.status, weight], i ∉ scratch
  /-- Every work tape is either a live register or a scratch tape. -/
  cover : ∀ i, i ∈ [gate.frame, gate.guess, gate.status, weight] ∨ i ∈ scratch

/-- The live part of a successful visit, before or after the scratch reset. -/
structure ReplayLiveRegisters {State : Type} (layout : ReplayVisitLayout k)
    (cfg : AuxPDA.Cfg k Bool Bool State input) (pending : List (Fin N))
    (weight : ReplayWeightState) : Prop where
  /-- The native stack holds the pending gates in visit order. -/
  stack_eq : cfg.stack = pendingGateBits pending
  /-- The visit still records success. -/
  success : cfg.tapes.workTapeSymbols layout.gate.status = some true
  /-- The input head is at the left boundary. -/
  input_pos : cfg.tapes.inputPos = 0
  /-- The visit has emitted no verdict. -/
  output_nil : cfg.tapes.output = []
  /-- The gate register still has a complete marked interval for the next pop. -/
  frame_word : ∃ word, word.length = N.size ∧
    cfg.tapes.workTapes layout.gate.frame = tapeOfList word
  /-- The gate register is at its first cell. -/
  frame_pos : cfg.tapes.workTapePos layout.gate.frame = 0
  /-- The encoded seed and total occupy the weight register from cell zero. -/
  weight_word : cfg.tapes.workTapes layout.weight = tapeOfList (encReplayWeightState weight)
  /-- The weight register is at its first cell. -/
  weight_pos : cfg.tapes.workTapePos layout.weight = 0
  /-- The head over the success flag stays at cell zero. -/
  status_pos : cfg.tapes.workTapePos layout.gate.status = 0

/-- The entry invariant for another visit. The guess register is marked, and the scratch
words are empty with their heads at their layout's origins. -/
structure ReplayVisitReady {State : Type} (layout : ReplayVisitLayout k)
    (cfg : AuxPDA.Cfg k Bool Bool State input) (pending : List (Fin N))
    (weight : ReplayWeightState) : Prop
    extends ReplayLiveRegisters layout cfg pending weight where
  /-- Guessing can overwrite a complete fixed-width marked interval. -/
  guess_word : ∃ word, word.length = N.size ∧
    cfg.tapes.workTapes layout.gate.guess = tapeOfList word
  /-- The guess register is at its first cell. -/
  guess_pos : cfg.tapes.workTapePos layout.gate.guess = 0
  /-- All clearable scratch words are empty. -/
  scratch_blank : ∀ i ∈ layout.scratch, cfg.tapes.workTapes i = fun _ => none
  /-- All scratch heads are back at their initial positions. -/
  scratch_pos : ∀ i ∈ layout.scratch, cfg.tapes.workTapePos i = layout.origin i

private theorem ReplayVisitReady.withState {State State' : Type} {layout : ReplayVisitLayout k}
    {cfg : AuxPDA.Cfg k Bool Bool State input} {pending : List (Fin N)} {weight : ReplayWeightState}
    (ready : ReplayVisitReady layout cfg pending weight) (state : Option State') :
    ReplayVisitReady layout ⟨cfg.tapes.withState state, cfg.stack⟩ pending weight :=
  ⟨⟨ready.stack_eq, ready.success, ready.input_pos, ready.output_nil, ready.frame_word,
    ready.frame_pos, ready.weight_word, ready.weight_pos, ready.status_pos⟩,
    ready.guess_word, ready.guess_pos, ready.scratch_blank, ready.scratch_pos⟩

/-- The starting head bound of a ready visit comes from the scratch origins and the
zero coordinates of the four live registers. -/
theorem ReplayVisitReady.abs_workTapePos_le {State : Type} {layout : ReplayVisitLayout k}
    {cfg : AuxPDA.Cfg k Bool Bool State input} {pending : List (Fin N)} {weight : ReplayWeightState}
    (ready : ReplayVisitReady layout cfg pending weight) (radius : ℕ)
    (horigin : ∀ i ∈ layout.scratch, |layout.origin i| ≤ (radius : ℤ)) :
    ∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ) := by
  intro i
  rcases layout.cover i with hi | hi
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    have hz : cfg.tapes.workTapePos i = 0 := by
      rcases hi with rfl | rfl | rfl | rfl
      · exact ready.frame_pos
      · exact ready.guess_pos
      · exact ready.status_pos
      · exact ready.weight_pos
    rw [hz, abs_zero]
    exact Int.natCast_nonneg _
  · rw [ready.scratch_pos i hi]
    exact horigin i hi

/-- The retained gate tag decides whether the guess on the OR tape must be unpacked. -/
private def replayVisitWasOr (layout : ReplayVisitLayout k) (inp : Option Bool)
    (work : Fin k → Option Bool) (top : Option Bool) : Bool :=
  match gateVisitKind layout.gate inp work top with
  | .or => true
  | _ => false

/-- Select the unpacking sweep for an OR gate and the ordinary sweep for the other cases. -/
private noncomputable def replayVisitReset (layout : ReplayVisitLayout k) :=
  dispatch (restoreGateScratch layout.gate layout.scratch) (replayVisitWasOr layout)

private theorem replayVisitReset_actions_length_le_one (layout : ReplayVisitLayout k)
    (cfg : AuxPDA.Cfg k Bool Bool _ input) :
    ((replayVisitReset layout).actions cfg).length ≤ 1 := by
  apply Dispatch.actions_length_le_one
  intro packed
  exact ofDeterministic_actions_length_le_one _

open MultiTapeTM in
/-- The selected cleanup sweep halts within the cost of erasing the allocated words and,
after an OR visit, unpacking the guess. This clock also applies when the visit rejected. -/
private theorem replayVisitReset_runBranch {State : Type} (layout : ReplayVisitLayout k)
    (cfg : AuxPDA.Cfg k Bool Bool State input) (parent : Option (List Bool))
    (hmode : Dispatch.selected (replayVisitWasOr layout) cfg = parent.isSome)
    (guess : List Bool) (words : Fin k → List Bool) (offsets : Fin k → ℕ)
    (hpacked : ∀ word, parent = some word →
      cfg.tapes.workTapes layout.gate.guess =
        (fun z => tapeOfList (delimit word ++ guess) (z + (delimit word).length)) ∧
      cfg.tapes.workTapePos layout.gate.guess = -(delimit word).length)
    (ht : ∀ i ∈ layout.scratch, cfg.tapes.workTapes i =
      fun z => tapeOfList (words i) (z - layout.origin i))
    (hh : ∀ i ∈ layout.scratch, cfg.tapes.workTapePos i = (offsets i : ℤ) + layout.origin i)
    (hb : ∀ i ∈ layout.scratch, offsets i ≤ (words i).length) :
    let machine := replayVisitReset layout
    let cost := parent.elim 1 (fun word => 2 * word.length + 1) +
      ((layout.scratch.map fun i => offsets i + 2 + 3 * ((words i).length + 1)).sum + 1)
    let data := restoredGateScratch layout.gate layout.scratch layout.origin parent.isSome
      guess cfg.tapes
    let done := Dispatch.embed
      (State := fun packed => (if packed then EraseFrameState else Unit) ⊕
        ClearWorkTapesState layout.scratch) parent.isSome ⟨data.withState none, cfg.stack⟩
    machine.HaltsWithin (cost + 1) (Sequential.start machine cfg) ∧
      ∃ trace, machine.runBranch (Sequential.start machine cfg) trace = some done := by
  let tapes := layout.gate
  have hg : tapes.guess ∉ layout.scratch :=
    layout.scratch_separate _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨hclock, trace, hrun, _⟩ := restoreGateScratch_runBranch tapes layout.scratch
    layout.scratch_nodup hg cfg parent guess words layout.origin offsets hpacked ht hh hb
  let phase := restoreGateScratch tapes layout.scratch
  let select := replayVisitWasOr layout
  let cost := parent.elim 1 (fun word => 2 * word.length + 1) +
    ((layout.scratch.map fun i => offsets i + 2 + 3 * ((words i).length + 1)).sum + 1)
  have hc : (phase (Dispatch.selected select cfg)).HaltsWithin cost
      (Dispatch.start phase (Dispatch.selected select cfg) cfg) := by
    rw [show Dispatch.selected select cfg = parent.isSome from hmode]
    exact hclock
  refine ⟨Dispatch.haltsWithin_entry phase select cfg cost hc, 0 :: trace, ?_⟩
  change (dispatch phase (replayVisitWasOr layout)).runBranch (Dispatch.entry _ cfg) _ = _
  rw [Dispatch.runBranch_entry, hmode]
  let data := restoredGateScratch tapes layout.scratch layout.origin parent.isSome guess cfg.tapes
  have hs : (phase parent.isSome).runBranch (Dispatch.start phase parent.isSome cfg) trace =
      some ⟨data.withState none, cfg.stack⟩ := hrun
  rw [hs]
  rfl

open MultiTapeTM in
/-- A successful visit whose scratch words still occupy their allocated intervals can restore
the full entry invariant. In the OR case the guess interval is recovered by removing its packed
prefix, and in every case the seed and accumulated weight are retained. -/
private theorem replayVisitReset_ready {State : Type} (layout : ReplayVisitLayout k)
    (cfg : AuxPDA.Cfg k Bool Bool State input) (pending : List (Fin N)) (weight : ReplayWeightState)
    (live : ReplayLiveRegisters layout cfg pending weight)
    (parent : Option (List Bool))
    (hmode : Dispatch.selected (replayVisitWasOr layout) cfg = parent.isSome)
    (guess : List Bool) (hglen : guess.length = N.size)
    (hguess : cfg.tapes.workTapes layout.gate.guess = match parent with
      | none => tapeOfList guess
      | some word => fun z => tapeOfList (delimit word ++ guess) (z + (delimit word).length))
    (hguessPos : cfg.tapes.workTapePos layout.gate.guess = match parent with
      | none => 0
      | some word => -(delimit word).length)
    (words : Fin k → List Bool) (offsets : Fin k → ℕ)
    (ht : ∀ i ∈ layout.scratch, cfg.tapes.workTapes i =
      fun z => tapeOfList (words i) (z - layout.origin i))
    (hh : ∀ i ∈ layout.scratch, cfg.tapes.workTapePos i = (offsets i : ℤ) + layout.origin i)
    (hb : ∀ i ∈ layout.scratch, offsets i ≤ (words i).length) :
    let machine := replayVisitReset layout
    let cost := parent.elim 1 (fun word => 2 * word.length + 1) +
      ((layout.scratch.map fun i => offsets i + 2 + 3 * ((words i).length + 1)).sum + 1)
    machine.HaltsWithin (cost + 1) (Sequential.start machine cfg) ∧
      ∃ trace out, machine.runBranch (Sequential.start machine cfg) trace = some out ∧
        out.Halted ∧ ReplayVisitReady layout out pending weight := by
  let tapes := layout.gate
  let cores := [tapes.frame, tapes.guess, tapes.status, layout.weight]
  have hg : tapes.guess ∉ layout.scratch :=
    layout.scratch_separate _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hpacked (word : List Bool) (he : parent = some word) :
      cfg.tapes.workTapes tapes.guess =
        (fun z => tapeOfList (delimit word ++ guess) (z + (delimit word).length)) ∧
      cfg.tapes.workTapePos tapes.guess = -(delimit word).length := by
    subst parent
    exact ⟨hguess, hguessPos⟩
  obtain ⟨hclock, trace, hrun⟩ :=
    replayVisitReset_runBranch layout cfg parent hmode guess words offsets hpacked ht hh hb
  let data := restoredGateScratch tapes layout.scratch layout.origin parent.isSome guess cfg.tapes
  have hkeep (i : Fin k) (hi : i ∈ cores) (hne : i ≠ tapes.guess) :
      data.workTapes i = cfg.tapes.workTapes i ∧ data.workTapePos i = cfg.tapes.workTapePos i := by
    simp [data, restoredGateScratch, Cfg.withState, layout.scratch_separate i hi, hne]
  have hn : cores.Nodup := layout.registers_nodup
  have hfg : tapes.frame ≠ tapes.guess := fun he =>
    (List.nodup_cons.mp hn).1 (he ▸ List.mem_cons_self)
  have hgs := (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1
  have hsg : tapes.status ≠ tapes.guess := fun he => hgs (he ▸ List.mem_cons_self)
  have hwg : layout.weight ≠ tapes.guess := fun he =>
    hgs (he ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  have hframe := hkeep tapes.frame (by simp [cores]) hfg
  have hstatus := hkeep tapes.status (by simp [cores]) hsg
  have hweight := hkeep layout.weight (by simp [cores]) hwg
  refine ⟨hclock, trace, _, hrun, rfl,
    ⟨⟨live.stack_eq, ?_, live.input_pos, live.output_nil, ?_, hframe.2.trans live.frame_pos,
      hweight.1.trans live.weight_word, hweight.2.trans live.weight_pos,
      hstatus.2.trans live.status_pos⟩,
      ⟨guess, hglen, ?_⟩, ?_, ?_, ?_⟩⟩
  · change data.workTapes tapes.status (data.workTapePos tapes.status) = some true
    rw [hstatus.1, hstatus.2]
    exact live.success
  · obtain ⟨word, hw, htape⟩ := live.frame_word
    exact ⟨word, hw, hframe.1.trans htape⟩
  · change data.workTapes tapes.guess = tapeOfList guess
    cases parent with
    | none => simpa [data, restoredGateScratch, Cfg.withState, tapes, hg] using hguess
    | some _ => simp [data, restoredGateScratch, Cfg.withState, hg]
  · change data.workTapePos tapes.guess = 0
    cases parent with
    | none => simpa [data, restoredGateScratch, Cfg.withState, tapes, hg] using hguessPos
    | some _ => simp [data, restoredGateScratch, Cfg.withState, hg]
  · intro i hi
    change data.workTapes i = _
    simp [data, restoredGateScratch, Cfg.withState, hi]
  · intro i hi
    change data.workTapePos i = _
    simp [data, restoredGateScratch, Cfg.withState, hi]

open MultiTapeTM in
/-- A scratch tape holds one contiguous word at its reset origin. Its head is on the word
or the blank cell immediately after it. -/
private def ReplayScratchWord (tape : ℤ → Option Bool) (head origin : ℤ) (width : ℕ) : Prop :=
  ∃ (word : List Bool) (offset : ℕ), word.length ≤ width ∧ offset ≤ word.length ∧
    tape = (fun z => tapeOfList word (z - origin)) ∧ head = (offset : ℤ) + origin

private theorem ReplayScratchWord.mono {tape : ℤ → Option Bool} {head origin : ℤ} {a b : ℕ}
    (h : ReplayScratchWord tape head origin a) (hle : a ≤ b) :
    ReplayScratchWord tape head origin b := by
  obtain ⟨word, offset, hlen, hpos, ht, hh⟩ := h
  exact ⟨word, offset, hlen.trans hle, hpos, ht, hh⟩

open MultiTapeTM in
private theorem replayScratchWord_atOrigin (word : List Bool) {origin : ℤ} {width : ℕ}
    (hwidth : word.length ≤ width) :
    ReplayScratchWord (fun z => tapeOfList word (z - origin)) origin origin width :=
  ⟨word, 0, hwidth, Nat.zero_le _, rfl, (zero_add _).symm⟩

private theorem replayScratchWord_blank (origin : ℤ) (width : ℕ) :
    ReplayScratchWord (fun _ => none) origin origin width := by
  simpa using replayScratchWord_atOrigin (origin := origin) [] (Nat.zero_le width)

private def ReplayScratchWithin {State : Type} (layout : ReplayVisitLayout k)
    (cfg : Cfg k Bool State input) (width : ℕ) : Prop :=
  ∀ i ∈ layout.scratch, ReplayScratchWord (cfg.workTapes i) (cfg.workTapePos i)
    (layout.origin i) width

open MultiTapeTM in
/-- A cap on each contiguous scratch word yields a uniform cleanup clock. On successful
branches, the same cleanup restores the full entry invariant for the next visit. -/
private theorem replayVisitReset_of_scratchWithin {State : Type} (layout : ReplayVisitLayout k)
    (cfg : AuxPDA.Cfg k Bool Bool State input) (parent : Option (List Bool))
    (hmode : Dispatch.selected (replayVisitWasOr layout) cfg = parent.isSome)
    (guess : List Bool) (hglen : guess.length = N.size)
    (hguess : cfg.tapes.workTapes layout.gate.guess = match parent with
      | none => tapeOfList guess
      | some word => fun z => tapeOfList (delimit word ++ guess) (z + (delimit word).length))
    (hguessPos : cfg.tapes.workTapePos layout.gate.guess = match parent with
      | none => 0
      | some word => -(delimit word).length)
    (width : ℕ) (hscratch : ReplayScratchWithin layout cfg.tapes width) :
    let machine := replayVisitReset layout
    let entry := Sequential.start machine cfg
    let fuel := parent.elim 1 (fun word => 2 * word.length + 1) +
      (layout.scratch.length * (4 * width + 5) + 2)
    machine.HaltsWithin fuel entry ∧
      (∀ trace out, machine.runBranch entry trace = some out → out.Halted →
        out.tapes.workTapeSymbols layout.gate.status =
          cfg.tapes.workTapeSymbols layout.gate.status) ∧
      ∀ (pending : List (Fin N)) (weight : ReplayWeightState),
        ReplayLiveRegisters layout cfg pending weight →
        ∃ trace out, machine.runBranch entry trace = some out ∧
          out.Halted ∧ ReplayVisitReady layout out pending weight := by
  classical
  intro machine entry fuel
  have hw (i : Fin k) :
      ∃ (word : List Bool) (offset : ℕ), i ∈ layout.scratch →
        word.length ≤ width ∧ offset ≤ word.length ∧
        cfg.tapes.workTapes i = (fun z => tapeOfList word (z - layout.origin i)) ∧
        cfg.tapes.workTapePos i = (offset : ℤ) + layout.origin i := by
    by_cases hi : i ∈ layout.scratch
    · obtain ⟨word, offset, h⟩ := hscratch i hi
      exact ⟨word, offset, fun _ => h⟩
    · exact ⟨[], 0, fun hm => (hi hm).elim⟩
  choose words offsets hword using hw
  have hbuf (i) (hi : i ∈ layout.scratch) := hword i hi
  have hsum :
      (layout.scratch.map fun i => offsets i + 2 + 3 * ((words i).length + 1)).sum ≤
        layout.scratch.length * (4 * width + 5) := by
    rw [← List.length_map (f := fun i => offsets i + 2 + 3 * ((words i).length + 1))]
    apply List.sum_le_length_nsmul
    rintro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hwidth, hoffset, _, _⟩ := hword i hi
    change offsets i + 2 + 3 * ((words i).length + 1) ≤ 4 * width + 5
    omega
  have hpacked (word : List Bool) (he : parent = some word) :
      cfg.tapes.workTapes layout.gate.guess =
        (fun z => tapeOfList (delimit word ++ guess) (z + (delimit word).length)) ∧
      cfg.tapes.workTapePos layout.gate.guess = -(delimit word).length := by
    subst parent
    exact ⟨hguess, hguessPos⟩
  have ht (i) (hi : i ∈ layout.scratch) := (hbuf i hi).2.2.1
  have hp (i) (hi : i ∈ layout.scratch) := (hbuf i hi).2.2.2
  have hl (i) (hi : i ∈ layout.scratch) := (hbuf i hi).2.1
  obtain ⟨hclock, cleanupTrace, hcleanup⟩ :=
    replayVisitReset_runBranch layout cfg parent hmode guess words offsets
    hpacked ht hp hl
  refine ⟨hclock.mono ?_, ?_, fun pending weight live => ?_⟩
  · dsimp only [fuel]
    omega
  · intro trace out hr hh
    have htrace := runBranch_unique_of_actions_length_le_one machine
      (replayVisitReset_actions_length_le_one layout) hr hcleanup hh rfl
    rw [htrace, hcleanup, Option.some.injEq] at hr
    subst out
    have hstatus : layout.gate.status ∉ layout.scratch :=
      layout.scratch_separate _ (by simp)
    have hne : layout.gate.status ≠ layout.gate.guess := by
      have h := (List.nodup_cons.mp (List.nodup_cons.mp layout.registers_nodup).2).1
      intro he
      exact h (he ▸ List.mem_cons_self)
    change (restoredGateScratch layout.gate layout.scratch layout.origin parent.isSome
      guess cfg.tapes).workTapeSymbols layout.gate.status = _
    simp [Cfg.workTapeSymbols, restoredGateScratch, Cfg.withState, hstatus, hne]
  · exact (replayVisitReset_ready layout cfg pending weight live parent hmode guess hglen
      hguess hguessPos words offsets ht hp hl).2

open MultiTapeTM in
/-- Start the pending stack with the root by pushing its reversed frame, then rewind the
same register so it can receive the first popped gate. -/
private noncomputable def startReplayStack (tape : Fin k) :
    CountingAuxPDA k Bool Bool (Unit ⊕ RewindWorkState) :=
  (pushWorkWord tape).seq (rewindAuxWorkWord tape)

open MultiTapeTM in
private theorem startReplayStack_actions_length_le_one (tape : Fin k)
    (cfg : AuxPDA.Cfg k Bool Bool (Unit ⊕ RewindWorkState) input) :
    ((startReplayStack tape).actions cfg).length ≤ 1 :=
  seq_actions_length_le_one (input := input) (pushWorkWord tape)
    (rewindAuxWorkWord tape) (pushWorkWord_actions_length_le_one tape)
    (rewindAuxWorkWord_actions_length_le_one tape) cfg

open MultiTapeTM in
/-- A ready setup with an empty stack and a reversed root word becomes ready for the first
visit. The start-up has one complete trace and keeps the seed, total, and scratch registers. -/
private theorem startReplayStack_runBranch (layout : ReplayVisitLayout k)
    (cfg : AuxPDA.Cfg k Bool Bool Unit input) (root : Fin N) (weight : ReplayWeightState)
    (ready : ReplayVisitReady layout cfg ([] : List (Fin N)) weight)
    (hstate : cfg.tapes.state = some ())
    (hframe : cfg.tapes.workTapes layout.gate.frame = tapeOfList (finWord root).reverse) :
    let machine := startReplayStack layout.gate.frame
    let entry := Sequential.left (rewindAuxWorkWord layout.gate.frame) cfg
    let finish : AuxPDA.Cfg k Bool Bool (Unit ⊕ RewindWorkState) input :=
      ⟨cfg.tapes.withState none, pendingGateBits [root]⟩
    machine.HaltsWithin (2 * N.size + 3) entry ∧
      (∃! trace, machine.runBranch entry trace = some finish) ∧
      ReplayVisitReady layout finish [root] weight := by
  let tape := layout.gate.frame
  let word := (finWord root).reverse
  have hw : word.length = N.size := by simp [word]
  have hread (j : ℕ) (_ : j ≤ N.size) :
      cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (j : ℤ)) = word[j]? := by
    rw [show cfg.tapes.workTapePos tape = 0 from ready.frame_pos, hframe, zero_add,
      tapeOfList_ofNat]
  obtain ⟨mid, hpush, hhalt, hstack, hwork, hheads, hinput, houtput⟩ :=
    pushGateFrame_runBranch tape cfg root [] hstate ready.stack_eq hread
  have hmid : mid.tapes.workTapePos tape = (N.size : ℤ) := by
    rw [hheads, Function.update_self, show cfg.tapes.workTapePos tape = 0 from ready.frame_pos,
      zero_add]
  obtain ⟨after, ⟨ht, hrewind⟩, _⟩ := rewindAuxWorkWord_runBranch tape mid word N.size
    (congrFun hwork tape |>.trans hframe) hmid hw.ge
  have hcleanHeads : Function.update mid.tapes.workTapePos tape 0 = cfg.tapes.workTapePos := by
    rw [hheads, Function.update_idem, ← show cfg.tapes.workTapePos tape = 0 from ready.frame_pos,
      Function.update_eq_self]
  let finish : AuxPDA.Cfg k Bool Bool (Unit ⊕ RewindWorkState) input :=
    ⟨cfg.tapes.withState none, pendingGateBits [root]⟩
  have hr := Sequential.runBranch_append (pushWorkWord tape) (rewindAuxWorkWord tape)
    hpush hhalt hrewind
  have hs : (startReplayStack tape).runBranch (Sequential.left (rewindAuxWorkWord tape) cfg)
      (List.replicate (N.size + 1) 0 ++ after) = some finish := by
    refine hr.trans (congrArg some (AuxPDA.Cfg.ext ?_ hstack))
    exact Cfg.ext rfl hinput hwork hcleanHeads houtput
  have hdet := startReplayStack_actions_length_le_one (input := input) tape
  have hc := haltsWithin_of_runBranch_of_actions_length_le_one _ hdet hs rfl
  have hlen : (List.replicate (N.size + 1) (0 : ℕ) ++ after).length ≤ 2 * N.size + 3 := by
    simp only [List.length_append, List.length_replicate]
    omega
  refine ⟨hc.mono hlen, ⟨_, hs, ?_⟩,
    ⟨⟨rfl, ready.success, ready.input_pos, ready.output_nil, ready.frame_word, ready.frame_pos,
      ready.weight_word, ready.weight_pos, ready.status_pos⟩, ready.guess_word, ready.guess_pos,
      ready.scratch_blank, ready.scratch_pos⟩⟩
  exact fun _ hu => runBranch_unique_of_actions_length_le_one _ hdet hu hs rfl rfl

/-- One visit of the repeated controller. It pops the current gate, advances its weight
register, inspects the gate and runs its transfer, then cleans the scratch tapes. -/
private noncomputable def nativeReplayVisit {Weight Inspect Check : Type}
    (layout : ReplayVisitLayout k)
    (weight : CountingAuxPDA k Bool Bool Weight) (inspect : CountingAuxPDA k Bool Bool Inspect)
    (check : CountingAuxPDA k Bool Bool Check) :=
  (gateVisit layout.gate (weight.seq inspect) check).seq (replayVisitReset layout)

/-- A bounded reset of the tapes left by each gate branch extends the same branch with a unique
suffix. Including the reset preserves the exact completed-branch multiplicity and adds at
most its clock to the time and head-position bounds. -/
private theorem nativeReplayVisit_branches {Weight Inspect Check : Type}
    (layout : ReplayVisitLayout k)
    (weight : CountingAuxPDA k Bool Bool Weight) (inspect : CountingAuxPDA k Bool Bool Inspect)
    (check : CountingAuxPDA k Bool Bool Check)
    (cfg : AuxPDA.Cfg k Bool Bool (GateVisitState (Weight ⊕ Inspect) Check) input)
    {fuel bound : ℕ} :
    let visit := gateVisit layout.gate (weight.seq inspect) check
    let reset := replayVisitReset layout
    let entry := Sequential.left reset cfg
    visit.HaltsWithin fuel cfg →
    (∀ before mid, visit.runBranch cfg before = some mid → mid.Halted →
      reset.HaltsWithin bound (Sequential.start reset mid)) →
    (nativeReplayVisit layout weight inspect check).HaltsWithin (fuel + bound) entry ∧
      (∃ correspondence : ↥(visit.branches fuel cfg) ≃
          ↥((nativeReplayVisit layout weight inspect check).branches (fuel + bound) entry),
        ∀ before, ∃ mid after final,
          visit.runBranch cfg before.val = some mid ∧ mid.Halted ∧
          reset.runBranch (Sequential.start reset mid) after = some final ∧ final.Halted ∧
          (correspondence before).val = before.val ++ after) ∧
      ∀ {r : ℕ}, (∀ choices out, visit.runBranch cfg choices = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (r : ℤ)) →
        ∀ choices out, (nativeReplayVisit layout weight inspect check).runBranch
          entry choices = some out → ∀ i, |out.tapes.workTapePos i| ≤ (r + bound : ℕ) := by
  intro visit reset entry hvisit hreset
  refine ⟨Sequential.haltsWithin_left visit reset hvisit hreset,
    Sequential.branches_equiv_of_deterministic_second visit reset cfg hvisit
      (replayVisitReset_actions_length_le_one layout) hreset, ?_⟩
  intro r hwork choices out hrun
  apply Sequential.runBranch_workTapePos visit reset cfg
    (P := fun pos => ∀ i, |pos i| ≤ (r + bound : ℕ)) _ _ hrun
  · intro before mid hb i
    exact (hwork before mid hb i).trans (Int.ofNat_le.mpr (Nat.le_add_right _ _))
  · intro before mid hb hh after final hf
    exact abs_workTapePos_le_of_length_le hf (hwork before mid hb)
      ((hreset before mid hb hh).length_le hf)

/-- A case trace first acquires the deterministic dispatcher prefix and then the reset
suffix. The correspondence tracks the resulting trace and its complete configuration. -/
private theorem nativeReplayVisit_case_equiv {Weight Inspect Check Case : Type}
    (layout : ReplayVisitLayout k) (weight : CountingAuxPDA k Bool Bool Weight)
    (inspect : CountingAuxPDA k Bool Bool Inspect) (check : CountingAuxPDA k Bool Bool Check)
    (cfg : AuxPDA.Cfg k Bool Bool (GateVisitState (Weight ⊕ Inspect) Check) input)
    (caseMachine : CountingAuxPDA k Bool Bool Case) (caseStart : AuxPDA.Cfg k Bool Bool Case input)
    (prefixTrace : List ℕ → List ℕ) (hinj : Function.Injective prefixTrace)
    (tagged : AuxPDA.Cfg k Bool Bool Case input →
      AuxPDA.Cfg k Bool Bool (GateVisitState (Weight ⊕ Inspect) Check) input)
    {fuel caseFuel bound radius : ℕ} :
    let visit := gateVisit layout.gate (weight.seq inspect) check
    let reset := replayVisitReset layout
    let body := nativeReplayVisit layout weight inspect check
    let entry := Sequential.left reset cfg
    visit.HaltsWithin fuel cfg →
    (∀ trace out, visit.runBranch cfg trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)) →
    visit.branches fuel cfg = (caseMachine.branches caseFuel caseStart).image prefixTrace →
    (∀ trace out, caseMachine.runBranch caseStart trace = some out →
      visit.runBranch cfg (prefixTrace trace) = some (tagged out)) →
    (∀ trace out, caseMachine.runBranch caseStart trace = some out → out.Halted →
      reset.HaltsWithin bound (Sequential.start reset (tagged out))) →
    body.HaltsWithin (fuel + bound) entry ∧
      (∀ trace out, body.runBranch entry trace = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (radius + bound : ℕ)) ∧
      ∃ traces : ↥(caseMachine.branches caseFuel caseStart) ≃ ↥(body.branches (fuel + bound) entry),
        ∀ before out, caseMachine.runBranch caseStart before.val = some out → out.Halted →
          ∃ after final, reset.runBranch (Sequential.start reset (tagged out)) after = some final ∧
            final.Halted ∧ (traces before).val = prefixTrace before.val ++ after ∧
            body.runBranch entry (traces before).val = some (Sequential.right final) := by
  intro visit reset body entry hc hpos hb happend hreset
  have hresetVisit (trace out) (hr : visit.runBranch cfg trace = some out) (hh : out.Halted) :
      reset.HaltsWithin bound (Sequential.start reset out) := by
    have hm := (visit.mem_branches_iff cfg fuel trace).mpr ⟨hc.length_le hr, out, hr, hh⟩
    rw [hb] at hm
    obtain ⟨suffix, hs, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨_, done, hcase, hd⟩ :=
      (caseMachine.mem_branches_iff caseStart caseFuel suffix).mp hs
    rw [happend suffix done hcase, Option.some.injEq] at hr
    exact hr ▸ hreset suffix done hcase hd
  obtain ⟨hbody, ⟨clean, hclean⟩, hspace⟩ :=
    nativeReplayVisit_branches layout weight inspect check cfg hc hresetVisit
  let encode : ↥(caseMachine.branches caseFuel caseStart) → ↥(visit.branches fuel cfg) :=
    fun b => ⟨prefixTrace b.val, by rw [hb]; exact Finset.mem_image.mpr ⟨_, b.property, rfl⟩⟩
  have encode_bij : Function.Bijective encode := by
    constructor
    · intro a b h
      exact Subtype.ext (hinj (congrArg Subtype.val h))
    · intro b
      have hm := congrArg (fun ts : Finset (List ℕ) => b.val ∈ ts) hb
      obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp (hm.mp b.property)
      exact ⟨⟨a, ha⟩, Subtype.ext hab⟩
  let lift := Equiv.ofBijective encode encode_bij
  refine ⟨hbody, hspace hpos, lift.trans clean, ?_⟩
  intro before out hr hh
  obtain ⟨mid, after, final, hm, hmHalted, ha, hf, htrace⟩ := hclean (lift before)
  have hrun := happend before.val out hr
  change visit.runBranch cfg (prefixTrace before.val) = some mid at hm
  rw [hrun, Option.some.injEq] at hm
  subst mid
  refine ⟨after, final, ha, hf, htrace, ?_⟩
  change body.runBranch entry (clean (lift before)).val = _
  rw [htrace]
  exact Sequential.runBranch_append visit reset hrun hmHalted ha

/-! ## Combined compiler-query workspace -/

/-- Four retained registers, eight local scratch registers, and a separate block for each
callback. Each callback's final tape supplies its stored input prefix. -/
private abbrev replayWorkTapes (kw ki ko : ℕ) :=
  12 + (kw + 1 + 1) + (ki + 1 + 1) + (ko + 1 + 1)

private def replayRegister (kw ki ko : ℕ) : Fin 12 ↪ Fin (replayWorkTapes kw ki ko) :=
  Fin.castLEEmb (by unfold replayWorkTapes; omega)

private def replayWeightQuery (kw ki ko : ℕ) :
    Fin (kw + 1 + 1) ↪ Fin (replayWorkTapes kw ki ko) :=
  ((Fin.natAddEmb 12).trans (Fin.castAddEmb (ki + 1 + 1))).trans (Fin.castAddEmb (ko + 1 + 1))

private def replayKindQuery (kw ki ko : ℕ) :
    Fin (ki + 1 + 1) ↪ Fin (replayWorkTapes kw ki ko) :=
  (Fin.natAddEmb (12 + (kw + 1 + 1))).trans (Fin.castAddEmb (ko + 1 + 1))

private def replayOrQuery (kw ki ko : ℕ) :
    Fin (ko + 1 + 1) ↪ Fin (replayWorkTapes kw ki ko) :=
  Fin.natAddEmb (12 + (kw + 1 + 1) + (ki + 1 + 1))

private theorem replayRegister_notMem_range_replayOrQuery {kw ki ko : ℕ}
    (i : Fin (replayWorkTapes kw ki ko)) (hi : i.val < 12) :
    i ∉ Set.range (replayOrQuery kw ki ko) := by
  rintro ⟨j, hj⟩
  have he := congrArg Fin.val hj
  change 12 + (kw + 1 + 1) + (ki + 1 + 1) + j.val = i.val at he
  omega

private def compiledReplayLayout (kw ki ko : ℕ) : ReplayVisitLayout (replayWorkTapes kw ki ko) where
  gate :=
    { frame := replayRegister kw ki ko 0
      guess := replayRegister kw ki ko 1
      status := replayRegister kw ki ko 2
      left := replayOrQuery kw ki ko (Fin.last ko).castSucc
      right := replayRegister kw ki ko 10
      tagBits := fun i => replayRegister kw ki ko ((Fin.natAdd 7 i).castAdd 2) }
  weight := replayRegister kw ki ko 3
  scratch := (List.finRange _).filter fun i => 4 ≤ i.val
  origin := fun i => if i = replayWeightQuery kw ki ko (Fin.last (kw + 1)) ∨
      i = replayKindQuery kw ki ko (Fin.last (ki + 1)) ∨
      i = replayOrQuery kw ki ko (Fin.last (ko + 1)) then 1 else 0
  scratch_nodup := (List.nodup_finRange _).filter _
  registers_nodup := by
    simp [replayRegister, List.nodup_cons, Fin.ext_iff]
  scratch_separate := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro i (rfl | rfl | rfl | rfl) <;> simp [replayRegister]
  cover := by
    intro i
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq, replayRegister, Fin.ext_iff, Fin.coe_castLEEmb, Fin.val_castLE]
    omega

private theorem replayTag_ne_status {kw ki ko : ℕ} (i : Fin 3) :
    (compiledReplayLayout kw ki ko).gate.tagBits i ≠
      (compiledReplayLayout kw ki ko).gate.status := by
  intro h
  have he := congrArg Fin.val h
  change 7 + i.val = 2 at he
  omega

private theorem compiledReplayLayout_origin_le (kw ki ko : ℕ)
    (i : Fin (replayWorkTapes kw ki ko)) :
    |(compiledReplayLayout kw ki ko).origin i| ≤ 1 := by
  unfold compiledReplayLayout
  dsimp only
  split <;> decide

private theorem compiledReplayLayout_ready_head_bound {kw ki ko count : ℕ}
    {State : Type} {input : List Bool}
    {c : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool State input}
    {pending : List (Fin count)} {weight : ReplayWeightState}
    (ready : ReplayVisitReady (compiledReplayLayout kw ki ko) c pending weight) :
    ∀ i, |c.tapes.workTapePos i| ≤ 1 :=
  ready.abs_workTapePos_le 1 fun i _ => compiledReplayLayout_origin_le kw ki ko i

private theorem compiledReplayLayout_query_scratch (kw ki ko : ℕ) :
    let layout := compiledReplayLayout kw ki ko
    (∀ i : Fin (kw + 1), replayWeightQuery kw ki ko i.castSucc ∈ layout.scratch ∧
      layout.origin (replayWeightQuery kw ki ko i.castSucc) = 0) ∧
    (∀ i : Fin (ki + 1), replayKindQuery kw ki ko i.castSucc ∈ layout.scratch ∧
      layout.origin (replayKindQuery kw ki ko i.castSucc) = 0) ∧
    (∀ i : Fin (ko + 1), replayOrQuery kw ki ko i.castSucc ∈ layout.scratch ∧
      layout.origin (replayOrQuery kw ki ko i.castSucc) = 0) := by
  dsimp only
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩ <;>
    simp [compiledReplayLayout, replayWeightQuery, replayKindQuery, replayOrQuery,
      Fin.ext_iff] <;> omega

private def replayWeightInput (kw ki ko : ℕ) : Fin 4 ↪ Fin (replayWorkTapes kw ki ko) where
  toFun := ![replayWeightQuery kw ki ko (Fin.last (kw + 1)), replayRegister kw ki ko 0,
    replayRegister kw ki ko 4, replayRegister kw ki ko 3]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [Fin.ext_iff, replayRegister, replayWeightQuery] at h ⊢ <;> omega

private def replayWeightOutput (kw ki ko : ℕ) : Fin 3 ↪ Fin (replayWorkTapes kw ki ko) where
  toFun := ![replayRegister kw ki ko 3, replayWeightQuery kw ki ko (Fin.last kw).castSucc,
    replayRegister kw ki ko 4]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [Fin.ext_iff, replayRegister, replayWeightQuery] at h ⊢ <;> omega

private def replayKindInput (kw ki ko : ℕ) : Fin 3 ↪ Fin (replayWorkTapes kw ki ko) where
  toFun := ![replayKindQuery kw ki ko (Fin.last (ki + 1)), replayRegister kw ki ko 0,
    replayRegister kw ki ko 5]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [Fin.ext_iff, replayRegister, replayKindQuery] at h ⊢ <;> omega

private def replayKindOutput (kw ki ko : ℕ) : Fin 7 ↪ Fin (replayWorkTapes kw ki ko) where
  toFun := ![replayRegister kw ki ko 7, replayRegister kw ki ko 8, replayRegister kw ki ko 9,
    replayOrQuery kw ki ko (Fin.last ko).castSucc, replayRegister kw ki ko 10,
    replayKindQuery kw ki ko (Fin.last ki).castSucc, replayRegister kw ki ko 11]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [Fin.ext_iff, replayRegister, replayOrQuery, replayKindQuery] at h ⊢ <;> omega

private def replayOrInput (kw ki ko : ℕ) : Fin 4 ↪ Fin (replayWorkTapes kw ki ko) where
  toFun := ![replayOrQuery kw ki ko (Fin.last (ko + 1)), replayRegister kw ki ko 0,
    replayRegister kw ki ko 6, replayRegister kw ki ko 1]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [Fin.ext_iff, replayRegister, replayOrQuery] at h ⊢ <;> omega

private theorem replayWeightQuery_separate (kw ki ko : ℕ) (i : Fin (kw + 1)) :
    replayWeightQuery kw ki ko i.castSucc ∉ Set.range (replayWeightInput kw ki ko) := by
  rintro ⟨j, hj⟩
  fin_cases j <;> simp [replayWeightInput, replayWeightQuery, replayRegister, Fin.ext_iff] at hj <;>
    omega

private theorem replayKindQuery_separate (kw ki ko : ℕ) (i : Fin (ki + 1)) :
    replayKindQuery kw ki ko i.castSucc ∉ Set.range (replayKindInput kw ki ko) := by
  rintro ⟨j, hj⟩
  fin_cases j <;> simp [replayKindInput, replayKindQuery, replayRegister, Fin.ext_iff] at hj <;>
    omega

private theorem replayOrQuery_separate (kw ki ko : ℕ) (i : Fin (ko + 1)) :
    replayOrQuery kw ki ko i.castSucc ∉ Set.range (replayOrInput kw ki ko) := by
  rintro ⟨j, hj⟩
  fin_cases j <;> simp [replayOrInput, replayOrQuery, replayRegister, Fin.ext_iff] at hj <;> omega

private theorem replayKindOutput_tagBits (kw ki ko : ℕ) (i : Fin 3) :
    (compiledReplayLayout kw ki ko).gate.tagBits i =
      replayKindOutput kw ki ko ((i.castAdd 2).castAdd 2) := by
  fin_cases i <;> rfl

open MultiTapeTM in
private noncomputable abbrev compiledReplayWeightAdvance {kw : ℕ} (ki ko : ℕ) {Q : Type}
    (tm : MultiTapeTM (kw + 1) Bool Q) :=
  advanceNativeReplayWeight tm (replayWeightQuery kw ki ko)
    (replayWeightInput kw ki ko) (replayWeightOutput kw ki ko)

open MultiTapeTM in
private noncomputable abbrev compiledReplayInspection {ki : ℕ} (kw ko : ℕ) {Q : Type}
    (tm : MultiTapeTM (ki + 1) Bool Q) :=
  inspectGateAnswer tm (replayKindQuery kw ki ko)
    (replayKindInput kw ki ko) (replayKindOutput kw ki ko)

open MultiTapeTM in
private noncomputable abbrev compiledReplayOrCheck {ko : ℕ} (kw ki : ℕ) {Q : Type}
    (tm : MultiTapeTM (ko + 1) Bool Q) :=
  packedOrCheck tm (replayOrQuery kw ki ko) (replayOrInput kw ki ko)

open MultiTapeTM in
/-- The three stored-prefix callbacks share the retained registers of one replay visit.
The OR callback's output tape doubles as the left child tape of the inspection phase. -/
private noncomputable def compiledReplayVisit {kw ki ko : ℕ} {Qw Qi Qo : Type}
    (weight : MultiTapeTM (kw + 1) Bool Qw) (kind : MultiTapeTM (ki + 1) Bool Qi)
    (orChild : MultiTapeTM (ko + 1) Bool Qo) :=
  nativeReplayVisit (compiledReplayLayout kw ki ko)
    (compiledReplayWeightAdvance ki ko weight)
    (compiledReplayInspection kw ko kind)
    (compiledReplayOrCheck kw ki orChild)

open MultiTapeTM in
private theorem compiledReplayVisit_finite {kw ki ko : ℕ} {Qw Qi Qo : Type}
    [Finite Qw] [Finite Qi] [Finite Qo]
    (weight : MultiTapeTM (kw + 1) Bool Qw) (kind : MultiTapeTM (ki + 1) Bool Qi)
    (orChild : MultiTapeTM (ko + 1) Bool Qo) :
    (fun {State : Type} (_ : CountingAuxPDA (replayWorkTapes kw ki ko) Bool Bool State) =>
      Finite State) (compiledReplayVisit weight kind orChild) := by
  let : Finite (GateKind Unit) := Finite.of_equiv _ (GateKind.equivSum Unit).symm
  let {Check : Type} [Finite Check] (tag : GateKind Unit) : Finite (GateCaseState Check tag) := by
    cases tag with
    | leaf => infer_instance
    | and inputs => cases inputs <;> infer_instance
    | or => infer_instance
  let (scratch : List (Fin (replayWorkTapes kw ki ko))) (packed : Bool) :
      Finite ((if packed then EraseFrameState else Unit) ⊕ ClearWorkTapesState scratch) := by
    cases packed
    · exact (inferInstance : Finite (Unit ⊕ ClearWorkTapesState scratch))
    · exact (inferInstance : Finite (EraseFrameState ⊕ ClearWorkTapesState scratch))
  simp only [ite_true]
  change Finite ((_ ⊕ (_ ⊕ Option (Σ tag : GateKind Unit, GateCaseState _ tag))) ⊕ _)
  repeat' first
    | exact inferInstance
    | refine @Finite.instSum _ _ ?_ ?_

open MultiTapeTM in
/-- A buffered deterministic callback can run with arbitrary surrounding tapes and stack.
The space bound includes one visited cell for each unselected tape. -/
private def ReplayBufferedQuery {k : ℕ} {Q : Type} (tm : MultiTapeTM (k + 1) Bool Q)
    (input request answer : List Bool) (clock space : ℕ) : Prop :=
  ∀ {m : ℕ} (layout : Fin (k + 1 + 1) ↪ Fin m)
    (tapes : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ) (stack : List Bool),
    let pre := delimit request
    let cfg := embed layout (InputPrefix.config pre (tm.initCfg (pre ++ input))) tapes heads
    let result := InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q)
      (Function.update (fun _ => []) (Fin.last k) answer) [])
    let query := prefixQuery tm layout (StackSym := Bool)
    ∃ fuel ≤ clock, query.HaltsWithin fuel ⟨cfg, stack⟩ ∧
      (MultiTapeNTM.RunPath.ofDeterministic ((InputPrefix.machine tm).extendTapes layout)
        cfg fuel).space ≤ space + (m - (k + 1 + 1)) ∧
      ∃ trace, query.runBranch ⟨cfg, stack⟩ trace = some ⟨embed layout result tapes heads, stack⟩

private def replayQueryBudget {R A : Type} (encR : R ↪ List Bool) (encA : A ↪ List Bool)
    (p : R × A) : ℕ :=
  (encR p.1).length + ((encA p.2).length.log2 + 1)

open MultiTapeTM.ComputableInSpace in
private theorem replayQueryBudget_covers {R A : Type}
    (encR : R ↪ List Bool) (encA : A ↪ List Bool) :
    CoversContext encR encA (replayQueryBudget encR encA) :=
  .of_le fun p => Nat.add_le_add_left (Nat.le_succ _) (encR p.1).length

open MultiTapeTM MultiTapeTM.ComputableInSpace in
private theorem exists_replayBufferedQuery_of_inSpace {Register Input Answer : Type}
    {encR : Register ↪ List Bool} {encI : Input ↪ List Bool} {encA : Answer ↪ List Bool}
    {f : Register × Input → Answer} (live : Register × Input → Prop) (s : ℕ)
    (h : ComputableInSpace f (encPair encR encI) encA (replayQueryBudget encR encI))
    (hctx : CoversContext encR encI (replayQueryBudget encR encI))
    (hlive : ∀ p, live p → (encR p.1).length ≤ s * ((encI p.2).length.log2 + 1)) :
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM (k + 1) Bool Q) (C d W : ℕ),
      ∀ p, live p → ReplayBufferedQuery tm (encI p.2) (encR p.1) (encA (f p))
        (C * ((encI p.2).length + 1) ^ d) (W * (Nat.log2 (encI p.2).length + 1)) := by
  have hbudget (p : Register × Input) (hp : live p) :
      replayQueryBudget encR encI p ≤ (s + 1) * ((encI p.2).length.log2 + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_right (hlive p hp) _
  obtain ⟨k, Q, hQ, tm, C, d, W, hrun⟩ :=
    exists_prefixQuery_of_inSpace live (s + 1) h hctx hbudget
  refine ⟨k, Q, hQ, tm, C, d, W, fun p hp _ layout tapes heads stack => ?_⟩
  obtain ⟨t, ht, h⟩ := hrun p hp
  obtain ⟨hs, hresult⟩ := h layout tapes heads
  obtain ⟨hc, ⟨trace, ⟨_, hr⟩, _⟩⟩ := hresult stack
  exact ⟨2 * t, ht, hc, hs, trace, hr⟩

open MultiTapeTM MultiTapeTM.ComputableInSpace in
/-- A query can use the compiler parameters computed on the original input. Its budget
adds the stored request length to the logarithmic budget of the input computations. -/
private theorem replayQuery_parameters {R A : Type}
    (encR : R ↪ List Bool) (encA : A ↪ List Bool) (s t : A → ℕ)
    (hs : ComputableInSpace s encA encNat (fun a => ((encA a).length.log2 + 1)))
    (ht : ComputableInSpace t encA encNat (fun a => ((encA a).length.log2 + 1)))
    (hradius : s ≼ fun a => ((encA a).length.log2 + 1)) :
    let budget := replayQueryBudget encR encA
    CoversContext encR encA budget ∧
      ComputableInSpace (fun p => s p.2) (encPair encR encA) encNat budget ∧
      (fun p : R × A => s p.2) ≼ budget ∧
      ComputableInSpace (fun p => t p.2) (encPair encR encA) encNat budget := by
  intro budget
  have hlog : (fun p : R × A => ((encA p.2).length.log2 + 1)) ≼ budget :=
    .of_le fun _ => Nat.le_add_left _ _
  have hcontext : CoversContext encR encA budget := replayQueryBudget_covers encR encA
  obtain ⟨r, hr⟩ := hradius
  exact ⟨hcontext, budget_ofInput hs hcontext hlog, .trans ⟨r, fun p => hr p.2⟩ hlog,
    budget_ofInput ht hcontext hlog⟩

open AuxPDA AuxPDACompiler MultiTapeTM MultiTapeTM.ComputableInSpace in
/-- Realize native gate inspection with one deterministic query machine for the entire
compiled family, using only the popped gate ID and the original input. -/
private theorem exists_compiledReplayKindQuery {A : Type} {encA : A ↪ List Bool}
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (s t : A → ℕ)
    (hs : ComputableInSpace s encA encNat (fun a => ((encA a).length.log2 + 1)))
    (ht : ComputableInSpace t encA encNat (fun a => ((encA a).length.log2 + 1)))
    (hradius : s ≼ fun a => ((encA a).length.log2 + 1))
    (widthFactor : ℕ)
    (hwidth : ∀ a, (compiledGateCount mStack mState k (encA a).length (s a) (t a)).size ≤
      widthFactor * ((encA a).length.log2 + 1)) :
    ∃ (ki : ℕ) (Qi : Type) (_ : Finite Qi) (kindTM : MultiTapeTM (ki + 1) Bool Qi) (B d W : ℕ),
      ∀ a (g : Fin (compiledGateCount mStack mState k (encA a).length (s a) (t a))),
        let C := compileAuxPDA M eStack eState (encA a) (s a) (t a)
        ReplayBufferedQuery kindTM (encA a) (finWord g)
          (encGateKind encBits ((C.kind g).map fun child => (finWord child).reverse))
          (B * ((encA a).length + 1) ^ d) (W * ((encA a).length.log2 + 1)) := by
  let live (p : List Bool × A) := p.1.length ≤ widthFactor * ((encA p.2).length.log2 + 1)
  obtain ⟨hcontext, hs', hradius', ht'⟩ := replayQuery_parameters encBits encA s t hs ht hradius
  have hkind := compileAuxPDA_replayGateKind_inSpace M eStack eState hcontext hs' hradius' ht'
  obtain ⟨ki, Qi, hQi, tm, B, d, W, hRun⟩ :=
    exists_replayBufferedQuery_of_inSpace live widthFactor hkind hcontext (fun _ hp => hp)
  refine ⟨ki, Qi, hQi, tm, B, d, W, fun a g => ?_⟩
  have hreq : live (finWord g, a) := by simpa only [live, length_finWord] using hwidth a
  intro circuit m layout tapes heads stack
  simpa only [circuit, encBits_apply, replayGateKind_binaryWord] using
    hRun (finWord g, a) hreq (m := m) layout tapes heads stack

open AuxPDA AuxPDACompiler MultiTapeTM MultiTapeTM.ComputableInSpace in
/-- One query machine checks each guessed OR child in the compiled family. Both fixed-width
IDs enter as stored registers and the compiled input remains read-only. -/
private theorem exists_compiledReplayOrQuery {A : Type} {encA : A ↪ List Bool}
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (s t : A → ℕ)
    (hs : ComputableInSpace s encA encNat (fun a => (encA a).length.log2 + 1))
    (ht : ComputableInSpace t encA encNat (fun a => (encA a).length.log2 + 1))
    (hradius : s ≼ fun a => (encA a).length.log2 + 1)
    (widthFactor : ℕ)
    (hwidth : ∀ a, (compiledGateCount mStack mState k (encA a).length (s a) (t a)).size ≤
      widthFactor * ((encA a).length.log2 + 1)) :
    ∃ (ko : ℕ) (Qo : Type) (_ : Finite Qo) (orTM : MultiTapeTM (ko + 1) Bool Qo) (B d W : ℕ),
      ∀ a (g : Fin (compiledGateCount mStack mState k (encA a).length (s a) (t a)))
        (guess : List Bool), guess.length =
          (compiledGateCount mStack mState k (encA a).length (s a) (t a)).size →
        let C := compileAuxPDA M eStack eState (encA a) (s a) (t a)
        ReplayBufferedQuery orTM (encA a) (encPair encBits encBits (finWord g, guess))
          (encOption encBits (@replayOrFrame _ C (fun g c =>
            Classical.propDecidable (C.orChild g c)) g guess))
          (B * ((encA a).length + 1) ^ d) (W * ((encA a).length.log2 + 1)) := by
  let encR := encPair encBits encBits
  let live (p : (List Bool × List Bool) × A) :=
    (encR p.1).length ≤ (3 * widthFactor + 1) * ((encA p.2).length.log2 + 1)
  obtain ⟨hcontext, hs', hradius', ht'⟩ := replayQuery_parameters encR encA s t hs ht hradius
  have hor := compileAuxPDA_replayOrWords_inSpace M eStack eState hcontext hs' hradius' ht'
  obtain ⟨ko, Qo, hQo, tm, B, d, W, hRun⟩ :=
    exists_replayBufferedQuery_of_inSpace live (3 * widthFactor + 1) hor hcontext (fun _ hp => hp)
  refine ⟨ko, Qo, hQo, tm, B, d, W, fun a g guess hguess => ?_⟩
  have hreq : live ((finWord g, guess), a) := by
    dsimp only [live, encR, Prod.fst, Prod.snd]
    simp only [length_encPair, encBits_apply, length_finWord, hguess, Nat.add_mul, Nat.one_mul,
      Nat.mul_assoc]
    have := hwidth a
    omega
  intro circuit m layout tapes heads stack
  simpa only [circuit, replayOrWords_binaryWord] using
    hRun ((finWord g, guess), a) hreq (m := m) layout tapes heads stack

/-- Width of the seed and total-weight register for a compiled replay. -/
def replayWeightWordWidth (count potential : ℕ) : ℕ :=
  2 * Cslib.Code.JustesenFamily.codeLength count 0 + 1 + potential.size

open MultiTapeTM in
private theorem length_encReplayWeightState_le {count total potential : ℕ}
    (seed : Fin (Cslib.Code.JustesenFamily.codeLength count 0) → Bool) (h : total ≤ potential) :
    (encReplayWeightState ⟨List.ofFn seed, total⟩).length ≤
      replayWeightWordWidth count potential := by
  change (delimit (List.ofFn seed) ++ encNat total).length ≤ _
  simpa only [List.length_append, length_delimit, List.length_ofFn, encNat_apply,
    ← Nat.size_eq_bits_len, replayWeightWordWidth] using
    Nat.add_le_add_left (Nat.size_le_size h)
      (2 * Cslib.Code.JustesenFamily.codeLength count 0 + 1)

open AuxPDA AuxPDACompiler MultiTapeTM MultiTapeTM.ComputableInSpace in
/-- One query machine adds the generated gate weight on all live seed and total registers.
The request bound is on the pair encoding that the native visit packs on its query tape. -/
private theorem exists_compiledReplayWeightQuery {A : Type} {encA : A ↪ List Bool}
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (s t : A → ℕ)
    (hs : ComputableInSpace s encA encNat (fun a => (encA a).length.log2 + 1))
    (ht : ComputableInSpace t encA encNat (fun a => (encA a).length.log2 + 1))
    (hradius : s ≼ fun a => (encA a).length.log2 + 1)
    (potential : A → ℕ) (gateFactor wordFactor : ℕ)
    (hgateWidth : ∀ a, (compiledGateCount mStack mState k (encA a).length (s a) (t a)).size ≤
      gateFactor * ((encA a).length.log2 + 1))
    (hwordWidth : ∀ a, replayWeightWordWidth
        (compiledGateCount mStack mState k (encA a).length (s a) (t a)) (potential a) ≤
      wordFactor * ((encA a).length.log2 + 1)) :
    ∃ (kw : ℕ) (Qw : Type) (_ : Finite Qw) (weightTM : MultiTapeTM (kw + 1) Bool Qw) (B d W : ℕ),
      ∀ a (g : Fin (compiledGateCount mStack mState k (encA a).length (s a) (t a)))
        (seed : Fin (Cslib.Code.JustesenFamily.codeLength
          (compiledGateCount mStack mState k (encA a).length (s a) (t a)) 0) → Bool)
        (total : ℕ), total ≤ potential a →
        let C := compileAuxPDA M eStack eState (encA a) (s a) (t a)
        ReplayBufferedQuery weightTM (encA a)
          (encReplayWeightQuery (finWord g, ⟨List.ofFn seed, total⟩))
          (encReplayWeightState ⟨List.ofFn seed, total + C.generatedGateWeight seed g⟩)
          (B * ((encA a).length + 1) ^ d) (W * ((encA a).length.log2 + 1)) := by
  let widthFactor := 2 * gateFactor + wordFactor + 1
  let live (p : (List Bool × ReplayWeightState) × A) :=
    (encReplayWeightQuery p.1).length ≤ widthFactor * ((encA p.2).length.log2 + 1)
  obtain ⟨hcontext, hs', hradius', ht'⟩ :=
    replayQuery_parameters encReplayWeightQuery encA s t hs ht hradius
  have hweight := compileAuxPDA_replayWeightAdvance_inSpace M eStack eState
    hcontext hs' hradius' ht'
  obtain ⟨kw, Qw, hQw, tm, B, d, W, hRun⟩ :=
    exists_replayBufferedQuery_of_inSpace live widthFactor hweight hcontext (fun _ hp => hp)
  refine ⟨kw, Qw, hQw, tm, B, d, W, fun a g seed total htotal => ?_⟩
  have hreq : live ((finWord g, ⟨List.ofFn seed, total⟩), a) := by
    dsimp only [live, widthFactor, encReplayWeightQuery, Prod.fst, Prod.snd]
    simp only [length_encPair, encBits_apply, length_finWord, Nat.add_mul, Nat.one_mul,
      Nat.mul_assoc]
    have hgate := hgateWidth a
    have hweightWord := (length_encReplayWeightState_le seed htotal).trans (hwordWidth a)
    omega
  intro circuit m layout tapes heads stack
  simpa only [circuit, replayWeightAdvance_binaryWord] using
    hRun ((finWord g, ⟨List.ofFn seed, total⟩), a) hreq (m := m) layout tapes heads stack

open MultiTapeTM in
private def replayWeightPreparationSteps (gate old : List Bool) : ℕ :=
  6 * gate.length + 15 + ((delimit gate).length + 1 + ((delimit gate).length + 2)) +
    (6 * (encPair encBits encBits (gate, old)).length + 15)

private def replayWeightInstallationSteps (gate old next : List Bool) : ℕ :=
  (2 * gate.length + 1) + ((0 + 2 + 3 * (old.length + 1) + 1) + (3 * next.length + 10))

open MultiTapeTM in
private def replayWeightHeadBound (gate old next : List Bool) (querySpace : ℕ) : ℕ :=
  max (1 + replayWeightPreparationSteps gate old) (max 1 (delimit gate).length + querySpace) +
    replayWeightInstallationSteps gate old next

open MultiTapeTM in
private def replayInspectionHeadBound (gate : List Bool) (kind : GateKind (List Bool))
    (radius querySpace : ℕ) : ℕ :=
  max (radius + (6 * gate.length + 15)) (max 1 radius + querySpace) +
    (30 * (encGateKind encBits kind).length + 80)

open MultiTapeTM in
/-- A normalized query reply leaves its stored prefix at cell one and its buffered answer
at cell zero. The remaining selected tapes hold the empty word. -/
private theorem replayQuery_scratchWord {m d : ℕ} {Q : Type}
    (e : Fin (d + 1 + 1) ↪ Fin m) (origins : Fin m → ℤ)
    (hp : origins (e (Fin.last (d + 1))) = 1)
    (hw : ∀ j : Fin (d + 1), origins (e j.castSucc) = 0)
    (pre answer : List Bool) (hne : pre ≠ [])
    (tapes : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ) (width : ℕ)
    (hpre : pre.length ≤ width) (hanswer : answer.length ≤ width)
    (j : Fin (d + 1 + 1)) :
    let words := Function.update (fun _ => []) (Fin.last d) answer
    let c := embed e (InputPrefix.config pre
      (wordsCfg (pre ++ input) (none : Option Q) words [])) tapes heads
    ReplayScratchWord (c.workTapes (e j)) (c.workTapePos (e j)) (origins (e j)) width := by
  dsimp only
  rw [embed_workTapes_embed, embed_workTapePos_embed, InputPrefix.config_wordsCfg pre hne]
  cases j using Fin.lastCases with
  | last =>
    rw [hp]
    change ReplayScratchWord (Fin.lastCases (fun z => tapeOfList pre (z - 1)) _
      (Fin.last (d + 1))) (Fin.lastCases (motive := fun _ => ℤ) 1 _
        (Fin.last (d + 1))) 1 width
    rw [Fin.lastCases_last, Fin.lastCases_last]
    exact replayScratchWord_atOrigin pre hpre
  | cast j =>
    rw [hw j]
    change ReplayScratchWord (Fin.lastCases (fun z => tapeOfList pre (z - 1))
      (fun i => tapeOfList (Function.update (fun _ => []) (Fin.last d) answer i)) j.castSucc)
      (Fin.lastCases (motive := fun _ => ℤ) 1 (fun _ => 0) j.castSucc) 0 width
    rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
    by_cases hj : j = Fin.last d
    · rw [hj, Function.update_self]
      simpa only [sub_zero] using replayScratchWord_atOrigin (origin := 0) answer hanswer
    · rw [Function.update_of_ne hj, tapeOfList_nil]
      exact replayScratchWord_blank 0 width

open MultiTapeTM in
/-- The weight callback runs directly after popping a marked gate. It updates the live
accumulator, preserves the other retained registers, and leaves the inspection workspace
untouched. Its bound charges the stored query's visited cells and the short tape sweeps. -/
private theorem compiledReplayVisit_weight_part {kw ki ko count : ℕ} {Q : Type}
    (tm : MultiTapeTM (kw + 1) Bool Q) (g : Fin count) (pending : List (Fin count))
    (old next : ReplayWeightState) (clock space : ℕ)
    (hquery : ReplayBufferedQuery tm input
      (encPair encBits encBits (finWord g, encReplayWeightState old))
      (encReplayWeightState next) clock space)
    (cfg : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit input)
    (ready : ReplayVisitReady (compiledReplayLayout kw ki ko) cfg (g :: pending) old)
    (hstate : cfg.tapes.state = some ()) :
    let layout := compiledReplayLayout kw ki ko
    let query := replayWeightQuery kw ki ko
    let registers := replayWeightInput kw ki ko
    let weight := advanceNativeReplayWeight tm query registers (replayWeightOutput kw ki ko)
    let pop := popGateRegister layout.gate.frame
    let start := Sequential.left (rewindAuxWorkWord layout.gate.frame) cfg
    let gate := finWord g
    let oldWord := encReplayWeightState old
    let newWord := encReplayWeightState next
    let pack := replayWeightPreparationSteps gate oldWord
    let store := replayWeightInstallationSteps gate oldWord newWord
    let scratchWidth := (delimit (encPair encBits encBits (gate, oldWord))).length + newWord.length
    let popClock := 2 * count.size + 3
    let radius := replayWeightHeadBound gate oldWord newWord
      (space + (replayWorkTapes kw ki ko - (kw + 1 + 1)))
    pop.HaltsWithin popClock start ∧
      ∃ popTrace popped weightTrace after, pop.runBranch start popTrace = some popped ∧
        popped.Halted ∧
        weight.HaltsWithin (pack + clock + store) (Sequential.start weight popped) ∧
        weight.runBranch (Sequential.start weight popped) weightTrace = some after ∧ after.Halted ∧
        (∀ trace out, weight.runBranch (Sequential.start weight popped) trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)) ∧
        ReplayLiveRegisters layout after pending next ∧
        ReplayScratchWithin layout after.tapes scratchWidth ∧
        after.tapes.workTapes layout.gate.frame = tapeOfList (finWord g) ∧
        ∀ i, i ∉ Set.range registers → i ∉ Set.range query →
          after.tapes.workTapes i = cfg.tapes.workTapes i ∧
          after.tapes.workTapePos i = cfg.tapes.workTapePos i := by
  intro layout query registers weight pop start gate oldWord newWord pack store scratchWidth
    popClock radius
  let copy := replayWeightOutput kw ki ko
  obtain ⟨marks, hmarks, hframe⟩ := ready.frame_word
  obtain ⟨hpopClock, ⟨popTrace, hpop, _⟩⟩ := popGateRegister_runBranch layout.gate.frame cfg
    g pending marks hmarks hstate ready.stack_eq hframe ready.frame_pos
  let popped : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool (Unit ⊕ RewindWorkState) input :=
    ⟨{ cfg.tapes.withState none with
        workTapes := Function.update cfg.tapes.workTapes layout.gate.frame (tapeOfList gate) },
      pendingGateBits pending⟩
  have hpopHalted : popped.Halted := rfl
  let tapes := popped.tapes.workTapes
  let heads := popped.tapes.workTapePos
  have hheads : ∀ i, |heads i| ≤ (1 : ℤ) :=
    fun i => compiledReplayLayout_ready_head_bound (c := cfg) ready i
  have hbackground (i : Fin (kw + 1)) :
      tapes (query i.castSucc) = (fun _ => none) ∧ heads (query i.castSucc) = 0 := by
    obtain ⟨hm, hz⟩ := (compiledReplayLayout_query_scratch kw ki ko).1 i
    have hne : query i.castSucc ≠ layout.gate.frame := by
      intro he
      exact layout.scratch_separate _ List.mem_cons_self (he ▸ hm)
    exact ⟨(Function.update_of_ne hne _ _).trans (ready.scratch_blank _ hm),
      (ready.scratch_pos _ hm).trans hz⟩
  have hprefixMem : registers 0 ∈ layout.scratch := by
    change replayWeightQuery kw ki ko (Fin.last (kw + 1)) ∈ layout.scratch
    simp [layout, compiledReplayLayout, replayWeightQuery]
    omega
  have hprefixPos : layout.origin (registers 0) = 1 := by
    change layout.origin (replayWeightQuery kw ki ko (Fin.last (kw + 1))) = 1
    simp [layout, compiledReplayLayout]
  have hscratchMem : registers 2 ∈ layout.scratch := by
    simp [layout, compiledReplayLayout, registers, replayWeightInput, replayRegister]
  have hscratchPos : layout.origin (registers 2) = 0 := by
    simp [layout, compiledReplayLayout, registers, replayWeightInput, replayRegister,
      replayWeightQuery, replayKindQuery, replayOrQuery, Fin.ext_iff]
    omega
  have hgate : registers 1 = layout.gate.frame := rfl
  have hretained (i) (hi : i ≠ layout.gate.frame) : tapes i = cfg.tapes.workTapes i :=
    Function.update_of_ne hi (tapeOfList gate) cfg.tapes.workTapes
  have hdata (j : Fin 4) :
      tapes (registers j) = tapeOfList (![[], gate, [], oldWord] j) ∧
      heads (registers j) = (![1, 0, 0, 0] : Fin 4 → ℤ) j := by
    have hp : registers 0 ≠ layout.gate.frame :=
      hgate ▸ registers.injective.ne (by decide : (0 : Fin 4) ≠ 1)
    have hs : registers 2 ≠ layout.gate.frame :=
      hgate ▸ registers.injective.ne (by decide : (2 : Fin 4) ≠ 1)
    have ha : registers 3 ≠ layout.gate.frame :=
      hgate ▸ registers.injective.ne (by decide : (3 : Fin 4) ≠ 1)
    fin_cases j
    · change tapes (registers 0) = tapeOfList [] ∧ heads (registers 0) = 1
      refine ⟨(hretained _ hp).trans ((ready.scratch_blank _ hprefixMem).trans
        tapeOfList_nil.symm), (ready.scratch_pos _ hprefixMem).trans hprefixPos⟩
    · change tapes (registers 1) = tapeOfList gate ∧ heads (registers 1) = 0
      rw [hgate]
      refine ⟨?_, ready.frame_pos⟩
      change Function.update cfg.tapes.workTapes layout.gate.frame (tapeOfList gate)
        layout.gate.frame = tapeOfList gate
      exact Function.update_self _ _ _
    · change tapes (registers 2) = tapeOfList [] ∧ heads (registers 2) = 0
      refine ⟨(hretained _ hs).trans ((ready.scratch_blank _ hscratchMem).trans
        tapeOfList_nil.symm), (ready.scratch_pos _ hscratchMem).trans hscratchPos⟩
    · change tapes (registers 3) = tapeOfList oldWord ∧ heads (registers 3) = 0
      exact ⟨(hretained _ ha).trans ready.weight_word, ready.weight_pos⟩
  let packed := packedPrefixQueryReady (input := input) registers gate oldWord tapes heads
  obtain ⟨fuel, hfuel, hqueryClock, hspace, queryTrace, hrun⟩ :=
    hquery query packed.workTapes packed.workTapePos popped.stack
  have hqueryLen := (hqueryClock.length_le hrun).trans hfuel
  obtain ⟨hwClock, ⟨weightTrace, ⟨after, hw, hh, hstack, hinput, houtput, htapes, hpos, hg, hp⟩, _⟩,
    hwork⟩ := advanceNativeReplayWeight_runBranch (input := input) tm query registers copy
      rfl (replayWeightQuery_separate kw ki ko) rfl rfl rfl gate oldWord newWord tapes heads
      (fun i => (hbackground i).1) (fun i => (hbackground i).2) popped.stack hrun
  let raw := FreezeInput.atPos (input := input) 0
    (tapesCfg [] ![[], gate, [], oldWord] ![1, 0, 0, 0] ![1, 0, 0, 0] [])
  have hraw :
      embed registers raw tapes heads = popped.tapes.withState raw.state := by
    have hw (j : Fin 4) : tapes (registers j) = raw.workTapes j := by
      rw [(hdata j).1]
      funext z
      fin_cases j <;> simp [raw, FreezeInput.atPos, tapesCfg]
    have hp (j : Fin 4) : heads (registers j) = raw.workTapePos j := (hdata j).2
    rw [embed_eq_of_forall_embed registers raw hw hp]
    exact Cfg.ext rfl ready.input_pos.symm rfl rfl ready.output_nil.symm
  have hwStart :
      Sequential.left (ofMultiTapeCTM (MultiTapeCTM.ofDeterministic (commitReplayWeight copy)))
        ⟨(embed registers raw tapes heads).withState
          (some (packedPrefixQuery tm query registers Bool).q₀), popped.stack⟩ =
        Sequential.start weight popped := by
    rw [hraw]
    simp only [weight, advanceNativeReplayWeight, Sequential.left, Sequential.start, seq_q₀,
      Cfg.withState, Cfg.mapState, Option.elim_some]
  rw [hwStart] at hw hwork hwClock
  have hwClock' : weight.HaltsWithin (pack + clock + store) (Sequential.start weight popped) :=
    hwClock.mono (by
      dsimp only [pack, store, replayWeightPreparationSteps, replayWeightInstallationSteps]
      omega)
  have hkeep (i) (hr : i ∉ Set.range registers) (hq : i ∉ Set.range query) :
      after.tapes.workTapes i = cfg.tapes.workTapes i ∧
        after.tapes.workTapePos i = cfg.tapes.workTapePos i := by
    have hnc : i ≠ copy 0 := fun he => hr ⟨3, he.symm⟩
    have hnf : i ≠ layout.gate.frame := fun he => hr ⟨1, he.symm⟩
    have hd := packedPrefixQueryReady_preserves (input := input)
      registers gate oldWord tapes heads hr
    constructor
    · rw [htapes, Function.update_of_ne hnc, embed_workTapes_of_notMem_range _ _ _ _ hq, hd.1]
      exact Function.update_of_ne hnf _ _
    · rw [hpos, Function.update_of_ne hnc, embed_workTapePos_of_notMem_range _ _ _ _ hq, hd.2]
      rfl
  have hstatusR : layout.gate.status ∉ Set.range registers := by
    rintro ⟨j, h⟩
    fin_cases j <;>
      simp [layout, compiledReplayLayout, registers, replayWeightInput, replayRegister,
        replayWeightQuery, Fin.ext_iff] at h
    omega
  have hstatusQ : layout.gate.status ∉ Set.range query := by
    rintro ⟨j, h⟩
    simp [layout, compiledReplayLayout, query, replayRegister, replayWeightQuery, Fin.ext_iff] at h
    omega
  have hbound (trace) (out) (hrun : weight.runBranch (Sequential.start weight popped) trace =
      some out) (i) :
      |out.tapes.workTapePos i| ≤ (radius : ℤ) := by
    let q := max 1 (delimit gate).length + (space + (replayWorkTapes kw ki ko - (kw + 1 + 1)))
    have hpacked := packedPrefixQueryReady_abs_workTapePos_le (input := input)
      registers gate oldWord tapes heads hheads
    let pre := delimit (encPair encBits encBits (gate, oldWord))
    have hinit := prefixQuery_initial_abs_workTapePos_le (input := input)
      tm pre (delimit_ne_nil _) query packed.workTapes packed.workTapePos hpacked
    have hpos' := hwork (r := 1) (q := q) hheads (fun js out hj j =>
      prefixQuery_abs_workTapePos_le_of_space tm query hqueryClock hspace hj j (by
        simpa only [← max_assoc, max_self] using hinit j)) trace out hrun i
    simpa only [q, radius, replayWeightHeadBound, replayWeightPreparationSteps,
      replayWeightInstallationSteps, Nat.add_assoc] using hpos'
  have hstatus := hkeep _ hstatusR hstatusQ
  have hlive : ReplayLiveRegisters layout after pending next := by
    refine ⟨hstack, ?_, hinput, houtput, ⟨gate, length_finWord g, hg⟩, hp, ?_, ?_,
      hstatus.2.trans ready.status_pos⟩
    · change after.tapes.workTapes layout.gate.status (after.tapes.workTapePos layout.gate.status) =
        some true
      rw [hstatus.1, hstatus.2]
      exact ready.success
    · change after.tapes.workTapes (copy 0) = tapeOfList newWord
      rw [htapes, Function.update_self]
    · change after.tapes.workTapePos (copy 0) = 0
      rw [hpos, Function.update_self]
  have hscratch : ReplayScratchWithin layout after.tapes scratchWidth := by
    intro i hi
    have hcopy : i ≠ copy 0 := by
      intro he
      have hweight : i = layout.weight := he
      exact layout.scratch_separate _ (by simp) (hweight ▸ hi)
    by_cases hq : i ∈ Set.range query
    · obtain ⟨j, rfl⟩ := hq
      rw [htapes, hpos, Function.update_of_ne hcopy, Function.update_of_ne hcopy]
      exact replayQuery_scratchWord (Q := Q) query layout.origin hprefixPos
        (fun j => ((compiledReplayLayout_query_scratch kw ki ko).1 j).2)
        (delimit (encPair encBits encBits (gate, oldWord))) newWord (delimit_ne_nil _)
        packed.workTapes packed.workTapePos scratchWidth
        (Nat.le_add_right _ _) (Nat.le_add_left _ _) j
    by_cases he : i ∈ Set.range registers
    · obtain ⟨j, rfl⟩ := he
      have hj : j = 2 := by
        fin_cases j
        · exact (hq ⟨Fin.last (kw + 1), rfl⟩).elim
        · exact (layout.scratch_separate layout.gate.frame List.mem_cons_self hi).elim
        · rfl
        · exact (layout.scratch_separate layout.weight (by simp) hi).elim
      subst j
      have hpacked := packedPrefixQueryReady_registers (input := input)
        registers gate oldWord tapes heads
      rw [htapes, hpos, Function.update_of_ne hcopy, Function.update_of_ne hcopy,
        embed_workTapes_of_notMem_range _ _ _ _ hq, embed_workTapePos_of_notMem_range _ _ _ _ hq]
      change ReplayScratchWord
        ((packedPrefixQueryReady (input := input) registers gate oldWord tapes heads).workTapes
          (registers 2))
        ((packedPrefixQueryReady (input := input) registers gate oldWord tapes heads).workTapePos
          (registers 2)) (layout.origin (registers 2)) scratchWidth
      rw [hpacked.2.2.1, hpacked.2.2.2.1, hscratchPos, tapeOfList_nil]
      exact replayScratchWord_blank 0 scratchWidth
    · obtain ⟨hw, hp⟩ := hkeep i he hq
      rw [hw, hp, ready.scratch_blank i hi, ready.scratch_pos i hi]
      exact replayScratchWord_blank (layout.origin i) scratchWidth
  exact ⟨hpopClock, popTrace, popped, weightTrace, after, hpop, hpopHalted, hwClock', hw, hh,
    hbound, hlive, hscratch, hg, hkeep⟩

open MultiTapeTM in
private def replayGateAnswerScratchWidth (kind : GateKind (List Bool)) : ℕ :=
  1 + (encGateKind encBits kind).length + (gateAnswerWord (.inr true) kind).length +
    (gateAnswerWord (.inr false) kind).length

open MultiTapeTM in
private theorem decodedGateAnswerWords_length_le_scratchWidth (kind : GateKind (List Bool))
    (j : Fin 7) :
    let ws : Fin 7 → List Bool :=
      Function.update (fun _ => []) 5 (encGateKind encBits kind)
    (decodedGateAnswerWords (Function.Embedding.refl (Fin 7)) kind ws j).length ≤
      replayGateAnswerScratchWidth kind := by
  intro ws
  let e := Function.Embedding.refl (Fin 7)
  change (decodedGateAnswerWords e kind ws j).length ≤ _
  by_cases hj : j.val < 5
  · let part : Fin 5 := ⟨j.val, hj⟩
    have he : e (part.castAdd 2) = j := Fin.ext rfl
    rw [← he, decodedGateAnswerWords_destination]
    generalize gateAnswerPartAt part = part'
    cases part' with
    | inl i =>
      have htag : (gateAnswerWord (.inl i) kind).length ≤ 1 := by
        simp only [gateAnswerWord]
        cases (encGateKind encBits kind)[i.val]? <;> simp
      dsimp only [replayGateAnswerScratchWidth]
      omega
    | inr left =>
      cases left <;> dsimp only [replayGateAnswerScratchWidth] <;> omega
  · rw [decodedGateAnswerWords_of_outside e kind ws
      (fun i he => hj (show j.val < 5 from (congrArg Fin.val he).symm ▸ i.isLt))]
    simp only [ws, Function.update_apply]
    split_ifs <;> simp only [List.length_nil, replayGateAnswerScratchWidth] <;> omega

open MultiTapeTM in
private theorem replayQuery_outputHead {d m : ℕ} {Q : Type}
    (e : Fin (d + 1 + 1) ↪ Fin m) (pre : List Bool) (hne : pre ≠ [])
    (work : Fin (d + 1) → List Bool)
    (tapes : Fin m → ℤ → Option Bool) (heads : Fin m → ℤ) :
    (embed e (InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q)
      work [])) tapes heads).workTapePos (e (Fin.last d).castSucc) = 0 := by
  rw [embed_workTapePos_embed, InputPrefix.config_wordsCfg pre hne]
  change Fin.lastCases (motive := fun _ : Fin (d + 1 + 1) => ℤ) 1
    (fun _ => 0) (Fin.last d).castSucc = 0
  exact Fin.lastCases_castSucc _

open MultiTapeTM in
/-- The preserved inspection tapes suffice to run the compiled kind query immediately
after the weight update. The decoder installs the tag and child words and leaves the live
accumulator and the other retained registers available to the gate transfer. -/
private theorem compiledReplayVisit_inspection_part {kw ki ko count : ℕ} {Q S : Type}
    (tm : MultiTapeTM (ki + 1) Bool Q) (g : Fin count) (pending : List (Fin count))
    (old next : ReplayWeightState) (kind : GateKind (List Bool)) (clock space radius : ℕ)
    (hquery : ReplayBufferedQuery tm input (finWord g) (encGateKind encBits kind) clock space)
    (cfg : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit input)
    (ready : ReplayVisitReady (compiledReplayLayout kw ki ko) cfg (g :: pending) old)
    (weighted : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool S input)
    (live : ReplayLiveRegisters (compiledReplayLayout kw ki ko) weighted pending next)
    (hframe : weighted.tapes.workTapes (compiledReplayLayout kw ki ko).gate.frame =
      tapeOfList (finWord g))
    (hkeep : ∀ i, i ∉ Set.range (replayWeightInput kw ki ko) →
      i ∉ Set.range (replayWeightQuery kw ki ko) →
      weighted.tapes.workTapes i = cfg.tapes.workTapes i ∧
      weighted.tapes.workTapePos i = cfg.tapes.workTapePos i)
    (hheads : ∀ i, |weighted.tapes.workTapePos i| ≤ (radius : ℤ))
    (width : ℕ) (hScratch : ReplayScratchWithin (compiledReplayLayout kw ki ko)
      weighted.tapes width) :
    let layout := compiledReplayLayout kw ki ko
    let query := replayKindQuery kw ki ko
    let framing := replayKindInput kw ki ko
    let decoder := replayKindOutput kw ki ko
    let inspect := inspectGateAnswer tm query framing decoder
    let start := Sequential.start inspect weighted
    let prepare := 6 * (finWord g).length + 15
    let decode := 30 * (encGateKind encBits kind).length + 80
    let scratchWidth := width + (delimit (finWord g)).length + replayGateAnswerScratchWidth kind
    let bound := replayInspectionHeadBound (finWord g) kind radius
      (space + (replayWorkTapes kw ki ko - (ki + 1 + 1)))
    inspect.HaltsWithin (prepare + clock + decode) start ∧
      (∀ trace out, inspect.runBranch start trace = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (bound : ℤ)) ∧
      ∃ trace out, inspect.runBranch start trace = some out ∧ out.Halted ∧
        gateVisitKind layout.gate out.tapes.inputSymbol out.tapes.workTapeSymbols out.topSym =
          kind.map (fun _ => ()) ∧
        out.tapes.workTapePos layout.gate.left = 0 ∧
        out.tapes.workTapePos layout.gate.right = 0 ∧
        out.tapes.workTapes layout.gate.left = tapeOfList (gateAnswerWord (.inr true) kind) ∧
        out.tapes.workTapes layout.gate.right = tapeOfList (gateAnswerWord (.inr false) kind) ∧
        ReplayLiveRegisters layout out pending next ∧
        ReplayScratchWithin layout out.tapes scratchWidth ∧
        out.tapes.workTapes layout.gate.frame = tapeOfList (finWord g) ∧
        ∀ i, i ∉ Set.range framing → i ∉ Set.range query → i ∉ Set.range decoder →
          out.tapes.workTapes i = weighted.tapes.workTapes i ∧
          out.tapes.workTapePos i = weighted.tapes.workTapePos i := by
  intro layout query framing decoder inspect start prepare decode scratchWidth bound
  let word := finWord g
  let tapes := weighted.tapes.workTapes
  let heads := weighted.tapes.workTapePos
  change tapes layout.gate.frame = tapeOfList word at hframe
  have hclean (i : Fin (replayWorkTapes kw ki ko)) (hi : 5 ≤ i.val)
      (hfar : i.val < 12 ∨ 12 + (kw + 1 + 1) ≤ i.val) :
      tapes i = (fun _ => none) ∧ heads i = layout.origin i := by
    have hr : i ∉ Set.range (replayWeightInput kw ki ko) := by
      rintro ⟨j, hj⟩
      fin_cases j <;> simp [replayWeightInput, replayWeightQuery, replayRegister,
        Fin.ext_iff] at hj <;> omega
    have hq : i ∉ Set.range (replayWeightQuery kw ki ko) := by
      rintro ⟨j, hj⟩
      have := j.isLt
      simp [replayWeightQuery, Fin.ext_iff] at hj
      omega
    have hm : i ∈ layout.scratch := by
      simp only [layout, compiledReplayLayout, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq]
      omega
    obtain ⟨ht, hp⟩ := hkeep i hr hq
    exact ⟨ht.trans (ready.scratch_blank i hm), hp.trans (ready.scratch_pos i hm)⟩
  have hqueryClean (i : Fin (ki + 1)) :
      tapes (query i.castSucc) = (fun _ => none) ∧ heads (query i.castSucc) = 0 := by
    have hc := hclean (query i.castSucc) (by simp [query, replayKindQuery]; omega)
      (Or.inr (by simp [query, replayKindQuery]))
    exact ⟨hc.1, hc.2.trans ((compiledReplayLayout_query_scratch kw ki ko).2.1 i).2⟩
  have hpreClean : tapes (framing 0) = (fun _ => none) ∧ heads (framing 0) = 1 := by
    change tapes (query (Fin.last (ki + 1))) = _ ∧ heads (query (Fin.last (ki + 1))) = _
    have hc := hclean (query (Fin.last (ki + 1))) (by simp [query, replayKindQuery]; omega)
      (Or.inr (by simp [query, replayKindQuery]))
    exact ⟨hc.1, hc.2.trans (by simp [query, layout, compiledReplayLayout])⟩
  have hsweepOrigin : layout.origin (framing 2) = 0 := by
    change layout.origin (replayRegister kw ki ko 5) = 0
    simp [layout, compiledReplayLayout, replayRegister, replayWeightQuery, replayKindQuery,
      replayOrQuery, Fin.ext_iff]
    omega
  have hsweepClean : tapes (framing 2) = (fun _ => none) ∧ heads (framing 2) = 0 := by
    change tapes (replayRegister kw ki ko 5) = _ ∧ heads (replayRegister kw ki ko 5) = _
    have hc := hclean (replayRegister kw ki ko 5) (by simp [replayRegister])
      (Or.inl (by simp [replayRegister]))
    exact ⟨hc.1, hc.2.trans hsweepOrigin⟩
  let raw := (wordsCfgAt input 0 (some ()) ![[], word, []] []).shift ![1, 0, 0]
  have hraw : embed framing raw tapes heads = weighted.tapes.withState raw.state := by
    have ht (i : Fin 3) : tapes (framing i) = raw.workTapes i := by
      funext z
      fin_cases i
      · change tapes (framing 0) z = tapeOfList [] (z - 1)
        rw [hpreClean.1, tapeOfList_nil]
      · change tapes layout.gate.frame z = tapeOfList word (z - 0)
        rw [hframe, sub_zero]
      · change tapes (framing 2) z = tapeOfList [] (z - 0)
        rw [hsweepClean.1, tapeOfList_nil]
    have hp (i : Fin 3) : heads (framing i) = raw.workTapePos i := by
      fin_cases i
      · exact hpreClean.2
      · exact live.frame_pos
      · exact hsweepClean.2
    rw [embed_eq_of_forall_embed framing raw ht hp]
    exact Cfg.ext rfl live.input_pos.symm rfl rfl live.output_nil.symm
  let pre := delimit word
  let prepareCfg := (wordsCfgAt input 0 (some ()) ![pre, word, []] []).shift ![1, 0, 0]
  let prepared := embed framing prepareCfg tapes heads
  obtain ⟨fuel, hfuel, hqueryClock, hspace, queryTrace, hrun⟩ :=
    hquery query prepared.workTapes prepared.workTapePos weighted.stack
  let source := Function.update (fun _ => []) (Fin.last ki) (encGateKind encBits kind)
  let answer := InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q) source [])
  let buffered := embed query answer prepared.workTapes prepared.workTapePos
  have hdecoderClean (i : Fin 7) (hi : i ≠ 5) :
      buffered.workTapes (decoder i) = (fun _ => none) ∧ buffered.workTapePos (decoder i) = 0 := by
    have hfar : 5 ≤ (decoder i).val ∧
        ((decoder i).val < 12 ∨ 12 + (kw + 1 + 1) ≤ (decoder i).val) := by
      fin_cases i <;>
        simp [decoder, replayKindOutput, replayRegister, replayOrQuery, replayKindQuery]
      all_goals omega
    have hqr : decoder i ∉ Set.range query := by
      rintro ⟨j, hj⟩
      have := j.isLt
      fin_cases i <;>
        simp [decoder, replayKindOutput, query, replayKindQuery, replayRegister, replayOrQuery,
          Fin.ext_iff] at hj hi
      all_goals omega
    have hfr : decoder i ∉ Set.range framing := by
      rintro ⟨j, hj⟩
      fin_cases i <;> fin_cases j <;>
        simp [decoder, replayKindOutput, framing, replayKindInput, replayKindQuery, replayRegister,
          replayOrQuery, Fin.ext_iff] at hj hi
      all_goals omega
    have hc := hclean (decoder i) hfar.1 hfar.2
    have hz : layout.origin (decoder i) = 0 := by
      fin_cases i <;>
        simp [decoder, replayKindOutput, layout, compiledReplayLayout, replayRegister,
          replayWeightQuery, replayKindQuery, replayOrQuery, Fin.ext_iff] at hi ⊢
      all_goals omega
    constructor
    · rw [show buffered.workTapes (decoder i) = _ from
          embed_workTapes_of_notMem_range _ _ _ _ hqr,
        show prepared.workTapes (decoder i) = _ from
          embed_workTapes_of_notMem_range _ _ _ _ hfr]
      exact hc.1
    · rw [show buffered.workTapePos (decoder i) = _ from
          embed_workTapePos_of_notMem_range _ _ _ _ hqr,
        show prepared.workTapePos (decoder i) = _ from
          embed_workTapePos_of_notMem_range _ _ _ _ hfr]
      exact hc.2.trans hz
  have hsource : buffered.workTapePos (decoder 5) = 0 := by
    change buffered.workTapePos (query (Fin.last ki).castSucc) = 0
    exact replayQuery_outputHead (Q := Q) query pre (delimit_ne_nil word) _ _ _
  obtain ⟨hclock, ⟨trace, ⟨out, hout, hhalt, hstack, hinput, hkind, hlp, hrp, hl, hr,
    htapes, hpositions, houtput⟩, _⟩, hwork⟩ :=
    inspectGateAnswer_runBranch (input := input) tm query framing decoder layout.gate rfl
      (replayKindQuery_separate kw ki ko) rfl (replayKindOutput_tagBits kw ki ko) rfl rfl word kind
      tapes heads weighted.stack (fun i => (hqueryClean i).1) (fun i => (hqueryClean i).2)
      hrun (fun i hi => (hdecoderClean i hi).1) (fun i => by
        by_cases hi : i = 5
        · rwa [hi]
        · exact (hdecoderClean i hi).2)
  have hstart : (⟨(embed framing raw tapes heads).withState (some inspect.q₀), weighted.stack⟩ :
      AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool _ input) = start := by
    rw [hraw]
    rfl
  rw [hstart] at hclock hout hwork
  have hpreserve (i) (hfr : i ∉ Set.range framing) (hqr : i ∉ Set.range query)
      (hdr : i ∉ Set.range decoder) :
      out.tapes.workTapes i = tapes i ∧ out.tapes.workTapePos i = heads i := by
    constructor
    · rw [htapes, embed_workTapes_of_notMem_range _ _ _ _ hdr,
        embed_workTapes_of_notMem_range _ _ _ _ hqr, embed_workTapes_of_notMem_range _ _ _ _ hfr]
    · rw [hpositions, embed_workTapePos_of_notMem_range _ _ _ _ hdr,
        embed_workTapePos_of_notMem_range _ _ _ _ hqr,
        embed_workTapePos_of_notMem_range _ _ _ _ hfr]
  have hpersist (i : Fin (replayWorkTapes kw ki ko)) (hlo : 0 < i.val) (hhi : i.val < 4) :
      out.tapes.workTapes i = tapes i ∧ out.tapes.workTapePos i = heads i := by
    apply hpreserve
    · rintro ⟨j, hj⟩
      fin_cases j <;>
        simp [framing, replayKindInput, replayKindQuery, replayRegister, Fin.ext_iff] at hj <;>
        omega
    · rintro ⟨j, hj⟩
      simp [query, replayKindQuery, Fin.ext_iff] at hj
      omega
    · rintro ⟨j, hj⟩
      fin_cases j <;>
        simp [decoder, replayKindOutput, replayKindQuery, replayOrQuery, replayRegister,
          Fin.ext_iff] at hj <;> omega
  have hframeData : out.tapes.workTapes layout.gate.frame = tapeOfList word ∧
      out.tapes.workTapePos layout.gate.frame = 0 := by
    have hqr : layout.gate.frame ∉ Set.range query := by
      rintro ⟨j, hj⟩
      have h := congrArg Fin.val hj
      change 12 + (kw + 1 + 1) + j.val = 0 at h
      omega
    have hdr : layout.gate.frame ∉ Set.range decoder := by
      rintro ⟨j, hj⟩
      change decoder j = replayRegister kw ki ko 0 at hj
      fin_cases j <;>
        simp [decoder, replayKindOutput, replayKindQuery, replayOrQuery, replayRegister,
          Fin.ext_iff] at hj
    have hfr : layout.gate.frame = framing 1 := rfl
    constructor
    · rw [htapes, embed_workTapes_of_notMem_range _ _ _ _ hdr,
        embed_workTapes_of_notMem_range _ _ _ _ hqr, hfr, embed_workTapes_embed]
      funext z
      change tapeOfList word (z - 0) = tapeOfList word z
      rw [sub_zero]
    · rw [hpositions, embed_workTapePos_of_notMem_range _ _ _ _ hdr,
        embed_workTapePos_of_notMem_range _ _ _ _ hqr, hfr, embed_workTapePos_embed]
      rfl
  have hstatus := hpersist layout.gate.status
    (by simp [layout, compiledReplayLayout, replayRegister])
    (by simp [layout, compiledReplayLayout, replayRegister])
  have hweight := hpersist layout.weight
    (by simp [layout, compiledReplayLayout, replayRegister])
    (by simp [layout, compiledReplayLayout, replayRegister])
  have hnext : ReplayLiveRegisters layout out pending next := by
    refine ⟨hstack.trans live.stack_eq, ?_, hinput, houtput,
      ⟨word, length_finWord g, hframeData.1⟩, hframeData.2, hweight.1.trans live.weight_word,
      hweight.2.trans live.weight_pos, hstatus.2.trans live.status_pos⟩
    change out.tapes.workTapes layout.gate.status (out.tapes.workTapePos layout.gate.status) =
      some true
    rw [hstatus.1, hstatus.2]
    exact live.success
  have houtScratch : ReplayScratchWithin layout out.tapes scratchWidth := by
    intro i hi
    by_cases hd : i ∈ Set.range decoder
    · obtain ⟨j, rfl⟩ := hd
      have horigin : layout.origin (decoder j) = 0 := by
        fin_cases j <;>
          simp [layout, compiledReplayLayout, decoder, replayKindOutput, replayRegister,
            replayWeightQuery, replayKindQuery, replayOrQuery, Fin.ext_iff]
        all_goals omega
      have hlen := decodedGateAnswerWords_length_le_scratchWidth kind j
      let ws : Fin 7 → List Bool :=
        Function.update (fun _ => []) 5 (encGateKind encBits kind)
      have hw : out.tapes.workTapes (decoder j) =
          tapeOfList (decodedGateAnswerWords (Function.Embedding.refl (Fin 7)) kind ws j) := by
        rw [htapes, embed_workTapes_embed]
        rfl
      have hp : out.tapes.workTapePos (decoder j) = 0 := by
        rw [hpositions, embed_workTapePos_embed]
        rfl
      rw [hw, hp, horigin]
      have hb : replayGateAnswerScratchWidth kind ≤ scratchWidth := by
        dsimp only [scratchWidth]
        omega
      simpa only [sub_zero] using
        replayScratchWord_atOrigin (origin := 0) _ (hlen.trans hb)
    by_cases hq : i ∈ Set.range query
    · obtain ⟨j, rfl⟩ := hq
      rw [htapes, hpositions, embed_workTapes_of_notMem_range _ _ _ _ hd,
        embed_workTapePos_of_notMem_range _ _ _ _ hd]
      have hp : layout.origin (query (Fin.last (ki + 1))) = 1 := by
        simp [layout, compiledReplayLayout, query]
      have hl : pre.length ≤ scratchWidth := by
        dsimp only [scratchWidth, pre, word]
        omega
      have ha : (encGateKind encBits kind).length ≤ scratchWidth := by
        dsimp only [scratchWidth, replayGateAnswerScratchWidth]
        omega
      exact replayQuery_scratchWord (Q := Q) query layout.origin hp
        (fun i => ((compiledReplayLayout_query_scratch kw ki ko).2.1 i).2)
        pre (encGateKind encBits kind) (delimit_ne_nil word)
        prepared.workTapes prepared.workTapePos scratchWidth hl ha j
    by_cases hfr : i ∈ Set.range framing
    · obtain ⟨j, rfl⟩ := hfr
      have hj : j = 2 := by
        fin_cases j
        · exact (hq ⟨Fin.last (ki + 1), rfl⟩).elim
        · exact (layout.scratch_separate layout.gate.frame List.mem_cons_self hi).elim
        · rfl
      subst j
      rw [htapes, hpositions, embed_workTapes_of_notMem_range _ _ _ _ hd,
        embed_workTapePos_of_notMem_range _ _ _ _ hd,
        embed_workTapes_of_notMem_range _ _ _ _ hq,
        embed_workTapePos_of_notMem_range _ _ _ _ hq, embed_workTapes_embed,
        embed_workTapePos_embed, hsweepOrigin]
      change ReplayScratchWord (fun z => tapeOfList ([] : List Bool) (z - 0)) 0 0 scratchWidth
      exact replayScratchWord_atOrigin [] (Nat.zero_le _)
    · obtain ⟨ht, hp⟩ := hpreserve i hfr hq hd
      rw [ht, hp]
      exact (hScratch i hi).mono (by dsimp only [scratchWidth]; omega)
  have htraceLen := (hqueryClock.length_le hrun).trans hfuel
  refine ⟨hclock.mono ?_, ?_, trace, out, hout, hhalt, hkind, hlp, hrp, hl, hr, ?_, ?_, ?_, ?_⟩
  · dsimp only [prepare, decode, word]
    omega
  · have hprepared (i : Fin (replayWorkTapes kw ki ko)) :
        |prepared.workTapePos i| ≤ (max 1 radius : ℕ) := by
      by_cases hi : i ∈ Set.range framing
      · obtain ⟨j, rfl⟩ := hi
        change |(embed framing prepareCfg tapes heads).workTapePos (framing j)| ≤ _
        rw [embed_workTapePos_embed]
        fin_cases j <;> simp [prepareCfg, Cfg.shift, wordsCfgAt]
      · change |(embed framing prepareCfg tapes heads).workTapePos i| ≤ _
        rw [embed_workTapePos_of_notMem_range _ _ _ _ hi]
        exact (hheads i).trans (Int.ofNat_le.mpr (le_max_right _ _))
    have hstartHeads : ∀ i, |start.tapes.workTapePos i| ≤ (radius : ℤ) := hheads
    have hqStart := prefixQuery_initial_abs_workTapePos_le (input := input)
      tm pre (delimit_ne_nil word) query prepared.workTapes prepared.workTapePos hprepared
    have hq {outTrace out} (hrun' : (prefixQuery tm query).runBranch
        ⟨embed query (InputPrefix.config pre (tm.initCfg (pre ++ input)))
          prepared.workTapes prepared.workTapePos, weighted.stack⟩ outTrace = some out) (i) :
        |out.tapes.workTapePos i| ≤
          (max 1 radius + (space + (replayWorkTapes kw ki ko - (ki + 1 + 1))) : ℕ) :=
      prefixQuery_abs_workTapePos_le_of_space tm query hqueryClock hspace hrun' i (by
        simpa only [← max_assoc, max_self] using hqStart i)
    exact hwork hstartHeads (fun _ _ h i => hq h i)
  · exact hnext
  · exact houtScratch
  · exact hframeData.1
  · exact hpreserve

private theorem compiledReplayLayout_guess_separate (kw ki ko : ℕ) :
    let guess := (compiledReplayLayout kw ki ko).gate.guess
    guess ∉ Set.range (replayWeightInput kw ki ko) ∧
      guess ∉ Set.range (replayWeightQuery kw ki ko) ∧
      guess ∉ Set.range (replayKindInput kw ki ko) ∧
      guess ∉ Set.range (replayKindQuery kw ki ko) ∧
      guess ∉ Set.range (replayKindOutput kw ki ko) := by
  intro guess
  have hval : guess.val = 1 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨j, hj⟩
    have hv := (congrArg Fin.val hj).trans hval
    fin_cases j <;> simp [replayWeightInput, replayWeightQuery, replayRegister] at hv
    omega
  · rintro ⟨j, hj⟩
    have hv := (congrArg Fin.val hj).trans hval
    change 12 + j.val = 1 at hv
    omega
  · rintro ⟨j, hj⟩
    have hv := (congrArg Fin.val hj).trans hval
    fin_cases j <;> simp [replayKindInput, replayKindQuery, replayRegister] at hv
    omega
  · rintro ⟨j, hj⟩
    have hv := (congrArg Fin.val hj).trans hval
    change 12 + (kw + 1 + 1) + j.val = 1 at hv
    omega
  · rintro ⟨j, hj⟩
    have hv := (congrArg Fin.val hj).trans hval
    fin_cases j <;>
      simp [replayKindOutput, replayKindQuery, replayOrQuery, replayRegister] at hv
    all_goals omega

open MultiTapeTM in
/-- The compiled prelude reaches the actual case dispatcher. The selector's occurrence
follows the pop, weight, and inspection traces and precedes every case trace. The resulting
case configuration retains the advanced accumulator and the native pending stack. -/
private theorem compiledReplayVisit_dispatch {kw ki ko count : ℕ} {Qw Qi Qo : Type}
    (weightTM : MultiTapeTM (kw + 1) Bool Qw) (kindTM : MultiTapeTM (ki + 1) Bool Qi)
    (orTM : MultiTapeTM (ko + 1) Bool Qo) (g : Fin count) (pending : List (Fin count))
    (old next : ReplayWeightState) (kind : GateKind (List Bool)) (clockW spaceW clockI spaceI : ℕ)
    (hweight : ReplayBufferedQuery weightTM input
      (encPair encBits encBits (finWord g, encReplayWeightState old))
      (encReplayWeightState next) clockW spaceW)
    (hkind : ReplayBufferedQuery kindTM input (finWord g) (encGateKind encBits kind) clockI spaceI)
    (cfg : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit input)
    (ready : ReplayVisitReady (compiledReplayLayout kw ki ko) cfg (g :: pending) old)
    (hstate : cfg.tapes.state = some ()) :
    let layout := compiledReplayLayout kw ki ko
    let registersW := replayWeightInput kw ki ko
    let queryW := replayWeightQuery kw ki ko
    let weight := advanceNativeReplayWeight weightTM queryW registersW (replayWeightOutput kw ki ko)
    let framingI := replayKindInput kw ki ko
    let queryI := replayKindQuery kw ki ko
    let decoder := replayKindOutput kw ki ko
    let inspect := inspectGateAnswer kindTM queryI framingI decoder
    let prelude := weight.seq inspect
    let check := packedOrCheck orTM (replayOrQuery kw ki ko) (replayOrInput kw ki ko)
    let tag := kind.map (fun _ => ())
    let cases := gateVisitCase layout.gate check
    let selection := dispatch cases (gateVisitKind layout.gate)
    let visit := gateVisit layout.gate prelude check
    let popStart := Sequential.left (rewindAuxWorkWord layout.gate.frame) cfg
    let visitStart := Sequential.left (prelude.seq selection) popStart
    let gate := finWord g
    let oldWord := encReplayWeightState old
    let newWord := encReplayWeightState next
    let clock := replayWeightPreparationSteps gate oldWord + clockW +
      replayWeightInstallationSteps gate oldWord newWord +
      (6 * gate.length + 15 + clockI + (30 * (encGateKind encBits kind).length + 80))
    let radiusW := replayWeightHeadBound gate oldWord newWord
      (spaceW + (replayWorkTapes kw ki ko - (kw + 1 + 1)))
    let radius := replayInspectionHeadBound gate kind radiusW
      (spaceI + (replayWorkTapes kw ki ko - (ki + 1 + 1)))
    let scratchWidth := (delimit (encPair encBits encBits (gate, oldWord))).length +
      newWord.length +
      (delimit gate).length + replayGateAnswerScratchWidth kind
    let config := (fun {State : Type} (_ : CountingAuxPDA _ Bool Bool State) =>
      AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool State input) prelude
    ∃ (popTrace preTrace : List ℕ) (inspected : config),
      let caseStart := Dispatch.start cases tag inspected
      popTrace.length ≤ 2 * count.size + 3 ∧ preTrace.length ≤ clock ∧
      gateVisitKind layout.gate inspected.tapes.inputSymbol inspected.tapes.workTapeSymbols
        inspected.topSym = tag ∧
      ReplayLiveRegisters layout inspected pending next ∧
      ReplayScratchWithin layout inspected.tapes scratchWidth ∧
      inspected.tapes.workTapes layout.gate.frame = tapeOfList gate ∧
      inspected.tapes.workTapePos layout.gate.left = 0 ∧
      inspected.tapes.workTapePos layout.gate.right = 0 ∧
      inspected.tapes.workTapes layout.gate.left = tapeOfList (gateAnswerWord (.inr true) kind) ∧
      inspected.tapes.workTapes layout.gate.right = tapeOfList (gateAnswerWord (.inr false) kind) ∧
      (∀ i, |inspected.tapes.workTapePos i| ≤ (radius : ℤ)) ∧
      (∃ guess : List Bool, guess.length = count.size ∧
        inspected.tapes.workTapes layout.gate.guess = tapeOfList guess ∧
        inspected.tapes.workTapePos layout.gate.guess = 0) ∧
      (∀ i, i ∉ Set.range registersW → i ∉ Set.range queryW → i ∉ Set.range framingI →
        i ∉ Set.range queryI → i ∉ Set.range decoder →
        inspected.tapes.workTapes i = cfg.tapes.workTapes i ∧
        inspected.tapes.workTapePos i = cfg.tapes.workTapePos i) ∧
      (∀ suffix out, (cases tag).runBranch caseStart suffix = some out →
        visit.runBranch visitStart (popTrace ++ preTrace ++ 0 :: suffix) =
          some (Sequential.right (Sequential.right (Dispatch.embed tag out)))) ∧
      ∀ fuel, let fuel' := popTrace.length + (preTrace.length + (fuel + 1))
        visit.branches fuel' visitStart =
          ((cases tag).branches fuel caseStart).image
            (fun suffix => popTrace ++ preTrace ++ 0 :: suffix) ∧
        ((cases tag).HaltsWithin fuel caseStart → visit.HaltsWithin fuel' visitStart) ∧
        ∀ {r : ℕ}, radius ≤ r →
          (∀ trace out, (cases tag).runBranch caseStart trace = some out →
            ∀ i, |out.tapes.workTapePos i| ≤ (r : ℤ)) →
          ∀ trace out, visit.runBranch visitStart trace = some out →
            ∀ i, |out.tapes.workTapePos i| ≤ (max (1 + popTrace.length) r : ℕ) := by
  intro layout registersW queryW weight framingI queryI decoder inspect prelude check tag
    cases selection visit popStart visitStart gate oldWord newWord clock radiusW radius
      scratchWidth config
  obtain ⟨hpopClock, popTrace, popped, weightTrace, weighted, hpop, hpopped, hweightClock, hw,
    hweighted, hweightPos, hlive, hweightScratch, hframe, hweightKeep⟩ :=
    compiledReplayVisit_weight_part weightTM g pending old next clockW spaceW hweight cfg ready
      hstate
  obtain ⟨hinspectClock, hinspectPos, inspectTrace, final, hi, hf, htag, hlp, hrp, hl, hr,
    hfinalLive, hfinalScratch, hfinalFrame, hinspectKeep⟩ :=
    compiledReplayVisit_inspection_part kindTM g pending old next kind clockI spaceI radiusW
      hkind cfg ready weighted hlive hframe hweightKeep (hweightPos weightTrace weighted hw)
      _ hweightScratch
  have hdWeight (c : AuxPDA.Cfg _ Bool Bool _ input) : (weight.actions c).length ≤ 1 :=
    seq_actions_length_le_one _ _
      (packedPrefixQuery_actions_length_le_one weightTM queryW registersW)
      (ofDeterministic_actions_length_le_one (commitReplayWeight (replayWeightOutput kw ki ko))) c
  have hdInspect (c : AuxPDA.Cfg _ Bool Bool _ input) : (inspect.actions c).length ≤ 1 := by
    change ((((ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic
      (frameWorkWord.extendTapes framingI))).seq (prefixQuery kindTM queryI)).seq
        (decodeGateAnswerAux decoder)).actions c).length ≤ 1
    exact seq_actions_length_le_one _ _ (seq_actions_length_le_one _ _
      (ofDeterministic_actions_length_le_one (frameWorkWord.extendTapes framingI))
      (prefixQuery_actions_length_le_one kindTM queryI))
      (ofDeterministic_actions_length_le_one _) c
  have hdPrelude := seq_actions_length_le_one weight inspect hdWeight hdInspect
  let inspected := (fun {S : Type} (_ : CountingAuxPDA _ Bool Bool S) =>
    Sequential.right (First := S) final) weight
  have hentry : Sequential.left inspect (Sequential.start weight popped) =
      Sequential.start prelude popped := by
    simp only [prelude, Sequential.left, Sequential.start, seq_q₀, Cfg.withState, Cfg.mapState,
      Option.elim_some]
  have hpre : prelude.runBranch (Sequential.start prelude popped) (weightTrace ++ inspectTrace) =
      some inspected := by
    rw [← hentry]
    exact Sequential.runBranch_append weight inspect hw hweighted hi
  have hinspected : inspected.Halted := Option.map_eq_none_iff.mpr hf
  have hprePos (trace out) (ht : prelude.runBranch (Sequential.start prelude popped) trace =
      some out) (i) : |out.tapes.workTapePos i| ≤ (radius : ℤ) := by
    suffices hall : ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ) from hall i
    rw [← hentry] at ht
    apply Sequential.runBranch_workTapePos weight inspect (Sequential.start weight popped)
      (P := fun pos => ∀ j, |pos j| ≤ (radius : ℤ)) _ _ ht
    · intro js mid hj j
      have hle : radiusW ≤ radius := by
        dsimp only [radius, replayInspectionHeadBound]
        omega
      exact (hweightPos js mid hj j).trans (Int.ofNat_le.mpr hle)
    · intro js mid hj hm suffix target ht
      have he := runBranch_unique_of_actions_length_le_one weight hdWeight hj hw hm hweighted
      rw [he, hw, Option.some.injEq] at hj
      subst mid
      exact hinspectPos suffix target ht
  have hinspectedLive : ReplayLiveRegisters layout inspected pending next :=
    ⟨hfinalLive.stack_eq, hfinalLive.success, hfinalLive.input_pos, hfinalLive.output_nil,
      hfinalLive.frame_word, hfinalLive.frame_pos, hfinalLive.weight_word, hfinalLive.weight_pos,
      hfinalLive.status_pos⟩
  have hkeep (i) (hrw : i ∉ Set.range registersW) (hqw : i ∉ Set.range queryW)
      (hfi : i ∉ Set.range framingI) (hqi : i ∉ Set.range queryI) (hdi : i ∉ Set.range decoder) :
      inspected.tapes.workTapes i = cfg.tapes.workTapes i ∧
        inspected.tapes.workTapePos i = cfg.tapes.workTapePos i := by
    obtain ⟨ht, hp⟩ := hweightKeep i hrw hqw
    obtain ⟨ht', hp'⟩ := hinspectKeep i hfi hqi hdi
    exact ⟨ht'.trans ht, hp'.trans hp⟩
  have hguess : ∃ guess : List Bool, guess.length = count.size ∧
      inspected.tapes.workTapes layout.gate.guess = tapeOfList guess ∧
      inspected.tapes.workTapePos layout.gate.guess = 0 := by
    obtain ⟨hrw, hqw, hfi, hqi, hdi⟩ := compiledReplayLayout_guess_separate kw ki ko
    obtain ⟨hw, hp⟩ := hkeep layout.gate.guess hrw hqw hfi hqi hdi
    obtain ⟨guess, hlen, hword⟩ := ready.guess_word
    exact ⟨guess, hlen, hw.trans hword, hp.trans ready.guess_pos⟩
  refine ⟨popTrace, weightTrace ++ inspectTrace, inspected, hpopClock.length_le hpop, ?_,
    htag, hinspectedLive, hfinalScratch, hfinalFrame, hlp, hrp, hl, hr, hprePos _ _ hpre,
    hguess, hkeep, ?_, ?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add (hweightClock.length_le hw) (hinspectClock.length_le hi)
  · intro suffix out hcase
    have hselect : selection.runBranch (Sequential.start selection inspected) (0 :: suffix) =
        some (Dispatch.embed (State := GateCaseState _) tag out) := by
      change selection.runBranch (Dispatch.entry (GateCaseState _) inspected) (0 :: suffix) = _
      rw [Dispatch.runBranch_entry, show Dispatch.selected (gateVisitKind layout.gate) inspected =
        tag from htag]
      exact congrArg (Option.map (Dispatch.embed tag)) hcase
    have hseq := Sequential.runBranch_append prelude selection hpre hinspected hselect
    have hp : Sequential.start (prelude.seq selection) popped =
        Sequential.left selection (Sequential.start prelude popped) := by
      simp only [Sequential.start, Sequential.left, seq_q₀, Cfg.withState, Cfg.mapState,
        Option.elim_some]
    rw [← hp] at hseq
    rw [List.append_assoc]
    exact Sequential.runBranch_append (popGateRegister layout.gate.frame) _ hpop hpopped hseq
  · intro fuel
    obtain ⟨hb, hc, hs⟩ := gateVisit_branches layout.gate prelude check hdPrelude hpop hpopped
      hpre hinspected htag fuel
    refine ⟨hb, hc, ?_⟩
    intro r hle hcase
    have hstart : ∀ i, |popStart.tapes.workTapePos i| ≤ (1 : ℤ) :=
      fun i => compiledReplayLayout_ready_head_bound (c := cfg) ready i
    exact hs hstart
      (fun trace out ht i => (hprePos trace out ht i).trans (Int.ofNat_le.mpr hle)) hcase

open MultiTapeTM in
/-- On the OR tag, decoding leaves the shared child buffer blank. The other OR tapes still
have their entry values, including the marked guess word and the blank, shifted prefix tape. -/
private theorem compiledReplayVisit_or_entry {kw ki ko count : ℕ} {S : Type}
    (cfg : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit input)
    (inspected : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool S input)
    (g : Fin count) (pending : List (Fin count)) (old next : ReplayWeightState)
    (ready : ReplayVisitReady (compiledReplayLayout kw ki ko) cfg (g :: pending) old)
    (live : ReplayLiveRegisters (compiledReplayLayout kw ki ko) inspected pending next)
    (hframe : inspected.tapes.workTapes (compiledReplayLayout kw ki ko).gate.frame =
      tapeOfList (finWord g))
    (hleft : inspected.tapes.workTapes (compiledReplayLayout kw ki ko).gate.left = fun _ => none)
    (hleftPos : inspected.tapes.workTapePos (compiledReplayLayout kw ki ko).gate.left = 0)
    (hkeep : ∀ i, i ∉ Set.range (replayWeightInput kw ki ko) →
      i ∉ Set.range (replayWeightQuery kw ki ko) → i ∉ Set.range (replayKindInput kw ki ko) →
      i ∉ Set.range (replayKindQuery kw ki ko) → i ∉ Set.range (replayKindOutput kw ki ko) →
      inspected.tapes.workTapes i = cfg.tapes.workTapes i ∧
      inspected.tapes.workTapePos i = cfg.tapes.workTapePos i) :
    let query := replayOrQuery kw ki ko
    let registers := replayOrInput kw ki ko
    (∀ i : Fin (ko + 1), inspected.tapes.workTapes (query i.castSucc) = fun _ => none) ∧
    (∀ i : Fin (ko + 1), inspected.tapes.workTapePos (query i.castSucc) = 0) ∧
    ∃ marks : List Bool, marks.length = count.size ∧
      let raw := FreezeInput.atPos (input := input) 0
        (tapesCfg [] ![[], finWord g, [], marks] ![1, 0, 0, 0] ![1, 0, 0, 0] [])
      embed registers raw inspected.tapes.workTapes inspected.tapes.workTapePos =
        inspected.tapes.withState (none : Option Unit) := by
  intro query registers
  let layout := compiledReplayLayout kw ki ko
  let start := 12 + (kw + 1 + 1) + (ki + 1 + 1)
  have hkeepOR (i : Fin (replayWorkTapes kw ki ko))
      (hi : i.val = 1 ∨ i.val = 6 ∨ start ≤ i.val)
      (hLeft : i ≠ layout.gate.left) :
      inspected.tapes.workTapes i = cfg.tapes.workTapes i ∧
        inspected.tapes.workTapePos i = cfg.tapes.workTapePos i := by
    apply hkeep i
    · rintro ⟨j, hj⟩
      simp only [start] at hi
      fin_cases j <;>
        simp [replayWeightInput, replayWeightQuery, replayRegister, Fin.ext_iff] at hj <;> omega
    · rintro ⟨j, hj⟩
      have hj' := congrArg Fin.val hj
      change 12 + j.val = i.val at hj'
      have := j.isLt
      dsimp only [start] at hi
      omega
    · rintro ⟨j, hj⟩
      simp only [start] at hi
      fin_cases j <;>
        simp [replayKindInput, replayKindQuery, replayRegister, Fin.ext_iff] at hj <;> omega
    · rintro ⟨j, hj⟩
      have hj' := congrArg Fin.val hj
      change 12 + (kw + 1 + 1) + j.val = i.val at hj'
      have := j.isLt
      dsimp only [start] at hi
      omega
    · rintro ⟨j, hj⟩
      dsimp only [start] at hi
      fin_cases j <;> first
        | exact hLeft hj.symm
        | (simp [replayKindOutput, replayRegister, replayKindQuery, replayOrQuery,
            Fin.ext_iff] at hj; omega)
  have hclean (i : Fin (ko + 1)) :
      inspected.tapes.workTapes (query i.castSucc) = (fun _ => none) ∧
      inspected.tapes.workTapePos (query i.castSucc) = 0 := by
    by_cases hi : query i.castSucc = layout.gate.left
    · rw [hi]
      exact ⟨hleft, hleftPos⟩
    obtain ⟨hm, hz⟩ := (compiledReplayLayout_query_scratch kw ki ko).2.2 i
    have hnum : start ≤ (query i.castSucc).val := by
      change start ≤ start + i.val
      omega
    obtain ⟨ht, hp⟩ := hkeepOR (query i.castSucc) (Or.inr (Or.inr hnum)) hi
    exact ⟨ht.trans (ready.scratch_blank _ hm), hp.trans ((ready.scratch_pos _ hm).trans hz)⟩
  have hPrefixClean : inspected.tapes.workTapes (registers 0) = (fun _ => none) ∧
      inspected.tapes.workTapePos (registers 0) = 1 := by
    let i := query (Fin.last (ko + 1))
    change inspected.tapes.workTapes i = _ ∧ inspected.tapes.workTapePos i = _
    have hne : i ≠ layout.gate.left := by
      intro h
      have h' := congrArg Fin.val h
      change start + (ko + 1) = start + ko at h'
      omega
    have hm : i ∈ layout.scratch := by
      simp [i, layout, query, compiledReplayLayout, replayOrQuery]
      omega
    obtain ⟨ht, hp⟩ := hkeepOR i (Or.inr (Or.inr (by change start ≤ start + (ko + 1); omega))) hne
    have hp' : layout.origin i = 1 := by simp [layout, compiledReplayLayout, i, query]
    exact ⟨ht.trans (ready.scratch_blank _ hm), hp.trans ((ready.scratch_pos _ hm).trans hp')⟩
  have hSweepClean : inspected.tapes.workTapes (registers 2) = (fun _ => none) ∧
      inspected.tapes.workTapePos (registers 2) = 0 := by
    let i := replayRegister kw ki ko 6
    change inspected.tapes.workTapes i = _ ∧ inspected.tapes.workTapePos i = _
    have hne : i ≠ layout.gate.left := by
      intro h
      have h' := congrArg Fin.val h
      change 6 = start + ko at h'
      dsimp only [start] at h'
      omega
    have hm : i ∈ layout.scratch := by simp [i, layout, compiledReplayLayout, replayRegister]
    obtain ⟨ht, hp⟩ := hkeepOR i (Or.inr (Or.inl rfl)) hne
    have hp' : layout.origin i = 0 := by
      simp [layout, compiledReplayLayout, i, replayRegister, replayWeightQuery, replayKindQuery,
        replayOrQuery, Fin.ext_iff]
      omega
    exact ⟨ht.trans (ready.scratch_blank _ hm), hp.trans ((ready.scratch_pos _ hm).trans hp')⟩
  obtain ⟨marks, hmarks, hguess⟩ := ready.guess_word
  have hguessNe : layout.gate.guess ≠ layout.gate.left := by
    intro h
    have h' := congrArg Fin.val h
    change 1 = start + ko at h'
    dsimp only [start] at h'
    omega
  obtain ⟨ht, hp⟩ := hkeepOR layout.gate.guess (Or.inl rfl) hguessNe
  let raw := FreezeInput.atPos (input := input) 0
    (tapesCfg [] ![[], finWord g, [], marks] ![1, 0, 0, 0] ![1, 0, 0, 0] [])
  refine ⟨fun i => (hclean i).1, fun i => (hclean i).2, marks, hmarks, ?_⟩
  change embed registers raw inspected.tapes.workTapes inspected.tapes.workTapePos = _
  have htapes (i : Fin 4) : inspected.tapes.workTapes (registers i) = raw.workTapes i := by
    funext z
    fin_cases i
    · change inspected.tapes.workTapes (registers 0) z = tapeOfList [] (z - 1)
      rw [hPrefixClean.1, tapeOfList_nil]
    · change inspected.tapes.workTapes layout.gate.frame z = tapeOfList (finWord g) (z - 0)
      rw [hframe, sub_zero]
    · change inspected.tapes.workTapes (registers 2) z = tapeOfList [] (z - 0)
      rw [hSweepClean.1, tapeOfList_nil]
    · change inspected.tapes.workTapes layout.gate.guess z = tapeOfList marks (z - 0)
      rw [ht, hguess, sub_zero]
  have hheads (i : Fin 4) : inspected.tapes.workTapePos (registers i) = raw.workTapePos i := by
    fin_cases i
    · exact hPrefixClean.2
    · exact live.frame_pos
    · exact hSweepClean.2
    · exact hp.trans ready.guess_pos
  rw [embed_eq_of_forall_embed registers raw htapes hheads]
  exact Cfg.ext rfl live.input_pos.symm rfl rfl live.output_nil.symm

/-- The OR prefix has length `6 * count.size + 3`, and its child answer has at most
`count.size + 1` bits. The incoming bound covers the other scratch tapes. -/
private def replayOrScratchWidth (count width : ℕ) : ℕ :=
  width + (6 * count.size + 3) + (count.size + 1)

open MultiTapeTM in
private theorem compiledReplayVisit_or_reply_scratch {kw ki ko count : ℕ} {Q S T : Type}
    (C : LayeredSemiUnboundedCircuit (Fin count)) [DecidableRel C.orChild]
    (g : Fin count) (guess : List Bool) (hguess : guess.length = count.size)
    (inspected : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool S input)
    (out : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool T input)
    (width : ℕ)
    (hScratch : ReplayScratchWithin (compiledReplayLayout kw ki ko) inspected.tapes width) :
    let layout := compiledReplayLayout kw ki ko
    let query := replayOrQuery kw ki ko
    let registers := replayOrInput kw ki ko
    let child := C.replayOrChild g guess
    let packed := packedPrefixQueryReady (input := input) registers (finWord g) guess
      inspected.tapes.workTapes inspected.tapes.workTapePos
    let pre := delimit (encPair encBits encBits (finWord g, guess))
    let answer := encOption encBits (C.replayOrFrame g guess)
    let work := Function.update (fun _ => []) (Fin.last ko) answer
    let reply := embed query (InputPrefix.config pre
      (wordsCfg (pre ++ input) (none : Option Q) work [])) packed.workTapes packed.workTapePos
    out.tapes.workTapePos = (if child.isSome then Function.update reply.workTapePos layout.gate.left
        (count.size + 1 : ℕ) else reply.workTapePos) →
    (∀ i, i ≠ layout.gate.status → out.tapes.workTapes i = reply.workTapes i) →
    ReplayScratchWithin layout out.tapes (replayOrScratchWidth count width) ∧
      out.tapes.workTapes layout.gate.guess =
        (fun z => tapeOfList (delimit (finWord g) ++ guess) (z + (delimit (finWord g)).length)) ∧
      out.tapes.workTapePos layout.gate.guess = -(delimit (finWord g)).length := by
  intro layout query registers child packed pre answer work reply hpositions hwords
  let cap := replayOrScratchWidth count width
  have hposKeep (i) (hi : i ≠ layout.gate.left) :
      out.tapes.workTapePos i = reply.workTapePos i := by
    rw [hpositions]
    split_ifs with h <;> simp [Function.update_of_ne hi]
  have hleft : layout.gate.left = query (Fin.last ko).castSucc := rfl
  have hpre : pre.length ≤ cap := by
    have he : pre.length = 6 * count.size + 3 := by
      dsimp only [pre]
      rw [length_delimit, length_encPair]
      simp only [encBits, Function.Embedding.refl_apply, length_finWord, hguess]
      omega
    dsimp only [cap, replayOrScratchWidth]
    omega
  have hanswer :
      answer.length = if child.isSome then count.size + 1 else 0 := by
    cases h : child with
    | none =>
      simp [answer, replayOrFrame, show C.replayOrChild g guess = none from h]
    | some _ =>
      simp [answer, replayOrFrame, show C.replayOrChild g guess = some _ from h, hguess]
  have ha : answer.length ≤ cap := by
    rw [hanswer]
    dsimp only [cap, replayOrScratchWidth]
    split <;> omega
  have hpack := packedPrefixQueryReady_registers (input := input)
    registers (finWord g) guess inspected.tapes.workTapes inspected.tapes.workTapePos
  have hblankOr (i) (hi : i ∈ layout.scratch) : i ≠ layout.gate.status := by
    intro he
    exact layout.scratch_separate _ (by simp) (he ▸ hi)
  constructor
  · intro i hi
    have hstatus := hblankOr i hi
    by_cases he : i = layout.gate.left
    · subst i
      have horigin : layout.origin layout.gate.left = 0 :=
        ((compiledReplayLayout_query_scratch kw ki ko).2.2 (Fin.last ko)).2
      have houtPos : out.tapes.workTapePos layout.gate.left = (answer.length : ℤ) := by
        rw [hpositions, hanswer]
        split_ifs with hs
        · rw [Function.update_self]
        · rw [hleft]
          exact replayQuery_outputHead (Q := Q) query pre (delimit_ne_nil _) _ _ _
      have houtWord : out.tapes.workTapes layout.gate.left = tapeOfList answer := by
        rw [hwords _ hstatus, hleft]
        dsimp only [reply]
        rw [embed_workTapes_embed, InputPrefix.config_wordsCfg pre (delimit_ne_nil _)]
        change Fin.lastCases (motive := fun _ : Fin (ko + 1 + 1) => ℤ → Option Bool)
          (fun z => tapeOfList pre (z - 1)) (fun j => tapeOfList (work j))
          (Fin.last ko).castSucc = tapeOfList answer
        rw [Fin.lastCases_castSucc]
        exact congrArg tapeOfList (Function.update_self _ _ _)
      rw [houtWord, houtPos, horigin]
      exact ⟨answer, answer.length, ha, le_rfl, by simp, by simp⟩
    rw [hwords i hstatus, hposKeep i he]
    by_cases hq : i ∈ Set.range query
    · obtain ⟨j, rfl⟩ := hq
      have hp : layout.origin (query (Fin.last (ko + 1))) = 1 := by
        simp [layout, compiledReplayLayout, query]
      exact replayQuery_scratchWord (Q := Q) query layout.origin hp
        (fun j => ((compiledReplayLayout_query_scratch kw ki ko).2.2 j).2)
        pre answer (delimit_ne_nil _) packed.workTapes packed.workTapePos cap hpre ha j
    rw [show reply.workTapes i = packed.workTapes i from
      embed_workTapes_of_notMem_range _ _ _ _ hq,
      show reply.workTapePos i = packed.workTapePos i from
        embed_workTapePos_of_notMem_range _ _ _ _ hq]
    by_cases hreg : i ∈ Set.range registers
    · obtain ⟨j, rfl⟩ := hreg
      have hj : j = 2 := by
        fin_cases j
        · exact (hq ⟨Fin.last (ko + 1), rfl⟩).elim
        · exact (layout.scratch_separate layout.gate.frame List.mem_cons_self hi).elim
        · rfl
        · exact (layout.scratch_separate layout.gate.guess
            (List.mem_cons_of_mem _ List.mem_cons_self) hi).elim
      subst j
      have ho : layout.origin (registers 2) = 0 := by
        change layout.origin (replayRegister kw ki ko 6) = 0
        simp [layout, compiledReplayLayout, replayRegister, replayWeightQuery, replayKindQuery,
          replayOrQuery, Fin.ext_iff]
        omega
      change ReplayScratchWord
        ((packedPrefixQueryReady (input := input) registers (finWord g) guess
          inspected.tapes.workTapes inspected.tapes.workTapePos).workTapes (registers 2))
        ((packedPrefixQueryReady (input := input) registers (finWord g) guess
          inspected.tapes.workTapes inspected.tapes.workTapePos).workTapePos (registers 2))
        (layout.origin (registers 2)) cap
      rw [hpack.2.2.1, hpack.2.2.2.1, ho, tapeOfList_nil]
      exact replayScratchWord_blank 0 cap
    · have hp := packedPrefixQueryReady_preserves (input := input) registers (finWord g) guess
        inspected.tapes.workTapes inspected.tapes.workTapePos hreg
      have ht : packed.workTapes i = inspected.tapes.workTapes i := hp.1
      have hh : packed.workTapePos i = inspected.tapes.workTapePos i := hp.2
      rw [ht, hh]
      apply (hScratch i hi).mono
      change width ≤ width + (6 * count.size + 3) + (count.size + 1)
      omega
  · have hq : layout.gate.guess ∉ Set.range query :=
      replayRegister_notMem_range_replayOrQuery _ (by change 1 < 12; decide)
    have hleftNe : layout.gate.guess ≠ layout.gate.left := fun e => hq ⟨_, hleft.symm.trans e.symm⟩
    have hstatusNe : layout.gate.guess ≠ layout.gate.status := by
      intro h
      have he := congrArg Fin.val h
      change 1 = 2 at he
      contradiction
    rw [hwords _ hstatusNe, hposKeep _ hleftNe]
    change (embed query _ packed.workTapes packed.workTapePos).workTapes layout.gate.guess = _ ∧
      (embed query _ packed.workTapes packed.workTapePos).workTapePos layout.gate.guess = _
    rw [embed_workTapes_of_notMem_range _ _ _ _ hq, embed_workTapePos_of_notMem_range _ _ _ _ hq]
    exact ⟨hpack.1, hpack.2.1⟩

open MultiTapeTM in
/-- The OR tag survives the transfer, so every completed case can reset its scratch.
A successful case restores the marked guess and the retained accumulator. -/
private theorem compiledReplayVisit_or_reset {kw ki ko count : ℕ} {Q S T : Type}
    (C : LayeredSemiUnboundedCircuit (Fin count)) [DecidableRel C.orChild]
    (g : Fin count) (guess : List Bool) (hguess : guess.length = count.size)
    (inspected : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool S input)
    (out : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool T input)
    (width : ℕ) (pending : List (Fin count)) (next : ReplayWeightState)
    (live : ReplayLiveRegisters (compiledReplayLayout kw ki ko) inspected pending next)
    (tagged : gateVisitKind (compiledReplayLayout kw ki ko).gate inspected.tapes.inputSymbol
      inspected.tapes.workTapeSymbols inspected.topSym = .or)
    (hscratch : ReplayScratchWithin (compiledReplayLayout kw ki ko) out.tapes
      (replayOrScratchWidth count width))
    (hguessWord : out.tapes.workTapes (compiledReplayLayout kw ki ko).gate.guess =
      (fun z => tapeOfList (delimit (finWord g) ++ guess) (z + (delimit (finWord g)).length)))
    (hguessHead : out.tapes.workTapePos (compiledReplayLayout kw ki ko).gate.guess =
      -(delimit (finWord g)).length) :
    let layout := compiledReplayLayout kw ki ko
    let query := replayOrQuery kw ki ko
    let registers := replayOrInput kw ki ko
    let child := C.replayOrChild g guess
    let packed := packedPrefixQueryReady (input := input) registers (finWord g) guess
      inspected.tapes.workTapes inspected.tapes.workTapePos
    let pre := delimit (encPair encBits encBits (finWord g, guess))
    let answer := encOption encBits (C.replayOrFrame g guess)
    let work := Function.update (fun _ => []) (Fin.last ko) answer
    let reply := embed query (InputPrefix.config pre
      (wordsCfg (pre ++ input) (none : Option Q) work [])) packed.workTapes packed.workTapePos
    out.tapes.workTapePos = (if child.isSome then Function.update reply.workTapePos layout.gate.left
        (count.size + 1 : ℕ) else reply.workTapePos) →
    (∀ i, i ≠ layout.gate.status → out.tapes.workTapes i = reply.workTapes i) →
    out.stack = pendingGateBits (child.toList ++ pending) →
    out.tapes.workTapeSymbols layout.gate.status = some child.isSome →
    out.tapes.inputPos = 0 → out.tapes.output = [] →
    let reset := replayVisitReset layout
    let resetClock := 2 * count.size + 1 +
      (layout.scratch.length * (4 * replayOrScratchWidth count width + 5) + 2)
    reset.HaltsWithin resetClock (Sequential.start reset out) ∧
      (∀ trace cleaned, reset.runBranch (Sequential.start reset out) trace = some cleaned →
        cleaned.Halted → cleaned.tapes.workTapeSymbols layout.gate.status = some child.isSome) ∧
      (child.isSome = true → ∃ trace cleaned,
        reset.runBranch (Sequential.start reset out) trace = some cleaned ∧ cleaned.Halted ∧
        ReplayVisitReady layout cleaned (child.toList ++ pending) next) := by
  intro layout query registers child packed pre answer work reply hpositions hwords
    hstack hflag hin hout reset resetClock
  let cap := replayOrScratchWidth count width
  have hposKeep (i) (hi : i ≠ layout.gate.left) :
      out.tapes.workTapePos i = reply.workTapePos i := by
    rw [hpositions]
    split_ifs with h <;> simp [Function.update_of_ne hi]
  have hleft : layout.gate.left = query (Fin.last ko).castSucc := rfl
  have hpack := packedPrefixQueryReady_registers (input := input)
    registers (finWord g) guess inspected.tapes.workTapes inspected.tapes.workTapePos
  have hretained (i : Fin (replayWorkTapes kw ki ko))
      (hi : i.val = 2 ∨ i.val = 3 ∨ (7 ≤ i.val ∧ i.val < 10)) :
      reply.workTapes i = inspected.tapes.workTapes i ∧
      out.tapes.workTapePos i = inspected.tapes.workTapePos i := by
    have hq : i ∉ Set.range query :=
      replayRegister_notMem_range_replayOrQuery i (by omega)
    have he : i ∉ Set.range registers := by
      rintro ⟨j, hj⟩
      fin_cases j <;>
        simp [registers, replayOrInput, replayRegister, replayOrQuery, Fin.ext_iff] at hj <;> omega
    have hl : i ≠ layout.gate.left := fun h => hq ⟨_, hleft.symm.trans h.symm⟩
    have hp := packedPrefixQueryReady_preserves (input := input) registers (finWord g) guess
      inspected.tapes.workTapes inspected.tapes.workTapePos he
    refine ⟨?_, ?_⟩
    · rw [show reply.workTapes i = packed.workTapes i from
          embed_workTapes_of_notMem_range _ _ _ _ hq]
      exact hp.1
    · rw [hposKeep i hl, show reply.workTapePos i = packed.workTapePos i from
          embed_workTapePos_of_notMem_range _ _ _ _ hq]
      exact hp.2
  have htags (i : Fin 3) :
      out.tapes.workTapeSymbols (layout.gate.tagBits i) =
        inspected.tapes.workTapeSymbols (layout.gate.tagBits i) := by
    have hval : (layout.gate.tagBits i).val = 7 + i.val := rfl
    have hne : layout.gate.tagBits i ≠ layout.gate.status := replayTag_ne_status i
    obtain ⟨ht, hp⟩ := hretained (layout.gate.tagBits i) (Or.inr (Or.inr (by omega)))
    change out.tapes.workTapes (layout.gate.tagBits i) (out.tapes.workTapePos _) = _
    rw [hwords _ hne, ht, hp]
    rfl
  have hmode : Dispatch.selected (replayVisitWasOr layout) out = true := by
    have htag :
        gateVisitKind layout.gate out.tapes.inputSymbol out.tapes.workTapeSymbols out.topSym =
          .or := by
      unfold gateVisitKind at tagged ⊢
      rw [htags 0, htags 1, htags 2]
      exact tagged
    change (match gateVisitKind layout.gate out.tapes.inputSymbol out.tapes.workTapeSymbols
        out.topSym with | .or => true | _ => false) = true
    rw [htag]
  obtain ⟨hreset, hstatus, hready⟩ := replayVisitReset_of_scratchWithin layout out
    (some (finWord g)) hmode guess hguess hguessWord hguessHead cap hscratch
  refine ⟨hreset.mono ?_, ?_, ?_⟩
  · change 2 * (finWord g).length + 1 + (layout.scratch.length * (4 * cap + 5) + 2) ≤ _
    rw [length_finWord]
  · exact fun trace cleaned hr hh => (hstatus trace cleaned hr hh).trans hflag
  intro hs
  apply hready (child.toList ++ pending) next
  have hframeQuery : layout.gate.frame ∉ Set.range query :=
    replayRegister_notMem_range_replayOrQuery _ (by change 0 < 12; decide)
  have hframeLeft : layout.gate.frame ≠ layout.gate.left :=
    fun h => hframeQuery ⟨_, hleft.symm.trans h.symm⟩
  have hframeStatus : layout.gate.frame ≠ layout.gate.status := by
    intro h
    have he := congrArg Fin.val h
    change 0 = 2 at he
    contradiction
  have hframeWord : out.tapes.workTapes layout.gate.frame = tapeOfList (finWord g) := by
    rw [hwords _ hframeStatus, show reply.workTapes layout.gate.frame =
      packed.workTapes layout.gate.frame from embed_workTapes_of_notMem_range _ _ _ _ hframeQuery]
    exact hpack.2.2.2.2.1
  have hframePos : out.tapes.workTapePos layout.gate.frame = 0 := by
    rw [hposKeep _ hframeLeft, show reply.workTapePos layout.gate.frame =
      packed.workTapePos layout.gate.frame from embed_workTapePos_of_notMem_range _ _ _ _
        hframeQuery]
    exact hpack.2.2.2.2.2
  have hweightStatus : layout.weight ≠ layout.gate.status := by
    intro h
    have he := congrArg Fin.val h
    change 3 = 2 at he
    contradiction
  obtain ⟨hwt, hwp⟩ := hretained layout.weight (Or.inr (Or.inl rfl))
  have hsp := (hretained layout.gate.status (Or.inl rfl)).2
  exact ⟨hstack, hflag.trans (congrArg some hs), hin, hout,
    ⟨finWord g, length_finWord g, hframeWord⟩, hframePos,
    (hwords _ hweightStatus).trans (hwt.trans live.weight_word), hwp.trans live.weight_pos,
    hsp.trans live.status_pos⟩

open MultiTapeTM MultiTapeCTM.GuessMachine in
/-- The compiled OR case runs from the configuration built by the dispatcher. Successful
occurrence traces correspond to actual children, while every rejected trace has a checked
guess and leaves the data needed by the scratch reset. -/
private theorem compiledReplayVisit_or_case {kw ki ko count : ℕ} {Q S : Type}
    (tm : MultiTapeTM (ko + 1) Bool Q)
    (C : LayeredSemiUnboundedCircuit (Fin count)) [DecidableRel C.orChild]
    (g : Fin count) (pending : List (Fin count)) (old next : ReplayWeightState)
    (clock space radius : ℕ)
    (hquery : ∀ guess : List Bool, guess.length = count.size →
      ReplayBufferedQuery tm input (encPair encBits encBits (finWord g, guess))
        (encOption encBits (C.replayOrFrame g guess)) clock space)
    (cfg : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit input)
    (inspected : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool S input)
    (ready : ReplayVisitReady (compiledReplayLayout kw ki ko) cfg (g :: pending) old)
    (live : ReplayLiveRegisters (compiledReplayLayout kw ki ko) inspected pending next)
    (hframe : inspected.tapes.workTapes (compiledReplayLayout kw ki ko).gate.frame =
      tapeOfList (finWord g))
    (hleft : inspected.tapes.workTapes (compiledReplayLayout kw ki ko).gate.left = fun _ => none)
    (hleftPos : inspected.tapes.workTapePos (compiledReplayLayout kw ki ko).gate.left = 0)
    (hkeep : ∀ i, i ∉ Set.range (replayWeightInput kw ki ko) →
      i ∉ Set.range (replayWeightQuery kw ki ko) → i ∉ Set.range (replayKindInput kw ki ko) →
      i ∉ Set.range (replayKindQuery kw ki ko) → i ∉ Set.range (replayKindOutput kw ki ko) →
      inspected.tapes.workTapes i = cfg.tapes.workTapes i ∧
      inspected.tapes.workTapePos i = cfg.tapes.workTapePos i)
    (hheads : ∀ i, |inspected.tapes.workTapePos i| ≤ (radius : ℤ))
    (width : ℕ) (hScratch : ReplayScratchWithin (compiledReplayLayout kw ki ko)
      inspected.tapes width)
    (tagged : gateVisitKind (compiledReplayLayout kw ki ko).gate inspected.tapes.inputSymbol
      inspected.tapes.workTapeSymbols inspected.topSym = .or) :
    let layout := compiledReplayLayout kw ki ko
    let tapes := layout.gate
    let query := replayOrQuery kw ki ko
    let registers := replayOrInput kw ki ko
    let check := packedOrCheck tm query registers
    let machine := gateVisitCase tapes check .or
    let entry := Dispatch.start (gateVisitCase tapes check) .or inspected
    let fuel := 31 * count.size + 47 + clock
    let rest (guess : List Bool) := packedPrefixQueryReady (input := input) registers
      (finWord g) guess inspected.tapes.workTapes inspected.tapes.workTapePos
    let reply (guess : List Bool) :=
      let pre := delimit (encPair encBits encBits (finWord g, guess))
      let words := Function.update (fun _ => []) (Fin.last ko)
        (encOption encBits (C.replayOrFrame g guess))
      embed query (InputPrefix.config pre (wordsCfg (pre ++ input) (none : Option Q) words []))
        (rest guess).workTapes (rest guess).workTapePos
    let queryRadius := max 1 (max radius (delimit (finWord g)).length) +
      (space + (replayWorkTapes kw ki ko - (ko + 1 + 1)))
    let bound := max (radius + (28 * count.size + 41)) queryRadius + (count.size + 3)
    let reset := replayVisitReset layout
    let resetClock := 2 * count.size + 1 +
      (layout.scratch.length * (4 * replayOrScratchWidth count width + 5) + 2)
    machine.HaltsWithin fuel entry ∧
      (∀ indices out, machine.runBranch entry indices = some out → out.Halted →
        ∃ guess suffix, guess.length = count.size ∧ indices = trace guess ++ suffix ∧
          let child := C.replayOrChild g guess
          out.stack = pendingGateBits (child.toList ++ pending) ∧
          out.tapes.workTapeSymbols tapes.status = some child.isSome ∧
          out.tapes.workTapePos =
            (if child.isSome then Function.update (reply guess).workTapePos tapes.left
              (count.size + 1 : ℕ) else (reply guess).workTapePos) ∧
          out.tapes.inputPos = 0 ∧ out.tapes.output = [] ∧
          (∀ i, i ≠ tapes.status → out.tapes.workTapes i = (reply guess).workTapes i) ∧
          ReplayScratchWithin (compiledReplayLayout kw ki ko) out.tapes
            (replayOrScratchWidth count width) ∧
          out.tapes.workTapes tapes.guess =
            (fun z => tapeOfList (delimit (finWord g) ++ guess)
              (z + (delimit (finWord g)).length)) ∧
          out.tapes.workTapePos tapes.guess = -(delimit (finWord g)).length ∧
          reset.HaltsWithin resetClock (Sequential.start reset out) ∧
          (∀ trace cleaned, reset.runBranch (Sequential.start reset out) trace = some cleaned →
            cleaned.Halted → cleaned.tapes.workTapeSymbols tapes.status = some child.isSome) ∧
          (child.isSome = true → ∃ trace cleaned,
            reset.runBranch (Sequential.start reset out) trace = some cleaned ∧ cleaned.Halted ∧
            ReplayVisitReady layout cleaned (child.toList ++ pending) next)) ∧
      (let successes := (machine.branches fuel entry).filter
        fun indices => (machine.runBranch entry indices).any
          (fun out => out.tapes.workTapeSymbols tapes.status == some true)
       ∃ branches : {child : Fin count // C.orChild g child} ≃ ↥successes,
        ∀ child, ∃ suffix out, (branches child).val = trace (finWord child.val) ++ suffix ∧
          machine.runBranch entry (branches child).val = some out ∧
          out.stack = pendingGateBits (child.val :: pending)) ∧
      ∀ trace out, machine.runBranch entry trace = some out → ∀ i,
        |out.tapes.workTapePos i| ≤ (bound : ℤ) := by
  intro layout tapes query registers check machine entry fuel rest reply queryRadius bound
    reset resetClock
  obtain ⟨hblank, hzero, marks, hmarks, hraw⟩ :=
    compiledReplayVisit_or_entry cfg inspected g pending old next ready live hframe hleft hleftPos
      hkeep
  have hstatus : tapes.left ≠ tapes.status := by
    intro he
    have h := congrArg Fin.val he
    change 12 + (kw + 1 + 1) + (ki + 1 + 1) + ko = 2 at h
    omega
  have hqueryTrace (guess : List Bool) (hlen : guess.length = count.size) :
      let pre := delimit (encPair encBits encBits (finWord g, guess))
      let init := InputPrefix.config pre (tm.initCfg (pre ++ input))
      let start : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool _ input :=
        ⟨embed query init (rest guess).workTapes (rest guess).workTapePos, pendingGateBits pending⟩
      ∃ trace, trace.length ≤ clock ∧
        (prefixQuery tm query).runBranch start trace =
          some ⟨reply guess, pendingGateBits pending⟩ := by
      dsimp only
      obtain ⟨_, hfuel, hc, _, trace, hr⟩ :=
        hquery guess hlen query (rest guess).workTapes (rest guess).workTapePos
          (pendingGateBits pending)
      exact ⟨trace, (hc.length_le hr).trans hfuel, hr⟩
  obtain ⟨hc, _, heffect, hbranches, hwork⟩ :=
    gateVisitCase_or_of_prefixQuery (input := input) tm query registers tapes rfl
      (replayOrQuery_separate kw ki ko) rfl rfl hstatus C g pending marks hmarks
      inspected.tapes.workTapes inspected.tapes.workTapePos hblank hzero clock hqueryTrace
  let raw := FreezeInput.atPos (input := input) 0
    (tapesCfg [] ![[], finWord g, [], marks] ![1, 0, 0, 0] ![1, 0, 0, 0] [])
  let start : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit input :=
    ⟨(embed registers raw inspected.tapes.workTapes inspected.tapes.workTapePos).withState
      (some ()), pendingGateBits pending⟩
  have hentry : Sequential.left (check.seq (transferOrAnswer tapes)) start = entry := by
    dsimp only [start]
    rw [← live.stack_eq, show embed registers raw _ _ = _ from hraw]
    simp only [Sequential.left, entry, Dispatch.start, gateVisitCase, seq_q₀,
      Cfg.mapState, Cfg.withState, Option.elim_some]
  change machine.HaltsWithin fuel (Sequential.left (check.seq (transferOrAnswer tapes)) start) at hc
  rw [hentry] at hc heffect hbranches hwork
  refine ⟨hc, ?_, hbranches, ?_⟩
  · intro indices out hr hh
    obtain ⟨guess, suffix, hlen, htrace, hstack, hflag, hpos, hinput, houtput, hwords⟩ :=
      heffect indices out hr hh
    obtain ⟨hscratch, hgWord, hgHead⟩ :=
      compiledReplayVisit_or_reply_scratch (Q := Q) C g guess hlen inspected out width hScratch
        hpos hwords
    have hreset := compiledReplayVisit_or_reset (Q := Q) C g guess hlen inspected out
      width pending next live tagged hscratch hgWord hgHead hpos hwords hstack hflag hinput houtput
    exact ⟨guess, suffix, hlen, htrace, hstack, hflag, hpos, hinput, houtput, hwords,
      hscratch, hgWord, hgHead, hreset⟩
  · have hs : ∀ i, |start.tapes.workTapePos i| ≤ (radius : ℤ) := by
      intro i
      change |(embed registers raw inspected.tapes.workTapes
        inspected.tapes.workTapePos).workTapePos i| ≤ _
      rw [show embed registers raw _ _ = _ from hraw]
      exact hheads i
    apply hwork (r := radius) (q := queryRadius) hs
    intro guess hlen indices out hr i
    let pre := delimit (encPair encBits encBits (finWord g, guess))
    obtain ⟨_, _, hclock, hspace, _, _⟩ :=
      hquery guess hlen query (rest guess).workTapes (rest guess).workTapePos
        (pendingGateBits pending)
    have hpacked := packedPrefixQueryReady_abs_workTapePos_le (input := input)
      registers (finWord g) guess inspected.tapes.workTapes inspected.tapes.workTapePos hheads
    have hpos := prefixQuery_initial_abs_workTapePos_le (input := input)
      tm pre (delimit_ne_nil _) query (rest guess).workTapes (rest guess).workTapePos hpacked
    exact prefixQuery_abs_workTapePos_le_of_space tm query hclock hspace hr i (hpos i)

private def replayNonOrHeads {G : Type} (tapes : GateVisitTapes k) (width : ℕ)
    (kind : GateKind G) (heads : Fin k → ℤ) : Fin k → ℤ :=
  match kind with
  | .and (.unary _) => Function.update heads tapes.left (width : ℤ)
  | .and (.binary _ _) =>
    Function.update (Function.update heads tapes.right (width : ℤ)) tapes.left (width : ℤ)
  | _ => heads

open MultiTapeTM in
/-- A leaf or AND case implements the deterministic online stack update. It changes
only the rejection flag and the head coordinates of the child frames it pushes. -/
private theorem gateVisitCase_nonOr_runBranch {Check S : Type} (tapes : GateVisitTapes k)
    (orCheck : CountingAuxPDA k Bool Bool Check)
    (cfg : AuxPDA.Cfg k Bool Bool S input) (kind : GateKind (Fin N)) (pending : List (Fin N))
    (hne : kind ≠ .or) (hstack : cfg.stack = pendingGateBits pending)
    (hflag : cfg.tapes.workTapeSymbols tapes.status = some true)
    (hsep : tapes.left ≠ tapes.right) (hsl : tapes.status ≠ tapes.left)
    (hsr : tapes.status ≠ tapes.right)
    (hlp : cfg.tapes.workTapePos tapes.left = 0) (hrp : cfg.tapes.workTapePos tapes.right = 0)
    (hl : cfg.tapes.workTapes tapes.left =
      tapeOfList (gateAnswerWord (.inr true) (kind.map fun c => (finWord c).reverse)))
    (hr : cfg.tapes.workTapes tapes.right =
      tapeOfList (gateAnswerWord (.inr false) (kind.map fun c => (finWord c).reverse))) :
    let tag := kind.map (fun _ => ())
    let machine := gateVisitCase tapes orCheck tag
    let entry := Dispatch.start (gateVisitCase tapes orCheck) tag cfg
    let result := replayGate kind (fun _ => false) none pending
    ∃ trace out, trace.length ≤ 2 * (N.size + 1) ∧
      machine.runBranch entry trace = some out ∧ out.Halted ∧
      out.stack = pendingGateBits (result.getD pending) ∧
      out.tapes.workTapeSymbols tapes.status = some result.isSome ∧
      out.tapes.inputPos = cfg.tapes.inputPos ∧ out.tapes.output = cfg.tapes.output ∧
      (∀ i, i ≠ tapes.status → out.tapes.workTapes i = cfg.tapes.workTapes i) ∧
      out.tapes.workTapePos = replayNonOrHeads tapes N.size kind cfg.tapes.workTapePos := by
  let base : AuxPDA.Cfg k Bool Bool Unit input := ⟨cfg.tapes.withState (some ()), cfg.stack⟩
  have hread (tape : Fin k) (child : Fin N) (hp : cfg.tapes.workTapePos tape = 0)
      (hw : cfg.tapes.workTapes tape = tapeOfList (finWord child).reverse) :
      ∀ j ≤ N.size, base.tapes.workTapes tape (base.tapes.workTapePos tape + (j : ℤ)) =
        (finWord child).reverse[j]? := by
    intro j _
    change cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (j : ℤ)) = _
    rw [hp, hw, zero_add, tapeOfList_ofNat]
  cases kind with
  | or => exact (hne rfl).elim
  | leaf b =>
    obtain ⟨out, hrun, hhalt, hs, hf, hp, hin, hout, hw⟩ :=
      finishGateLeaf_runBranch tapes base b rfl
    refine ⟨[0], out, by change 1 ≤ _; omega, hrun, hhalt, ?_, ?_, hin, hout,
      fun i hi => hw i (Or.inr hi), hp⟩
    · cases b <;> simpa [replayGate] using hs.trans hstack
    · cases b
      · change out.tapes.workTapeSymbols tapes.status = some false
        simpa using hf
      · change out.tapes.workTapeSymbols tapes.status = some true
        have hb : base.tapes.workTapeSymbols tapes.status = some true := hflag
        simpa [hb] using hf
  | and children =>
    cases children with
    | unary child =>
      have hleft : cfg.tapes.workTapes tapes.left = tapeOfList (finWord child).reverse := hl
      obtain ⟨out, hrun, hhalt, hs, hw, hp, hin, hout⟩ :=
        pushGateFrame_runBranch tapes.left base child pending rfl hstack
          (hread tapes.left child hlp hleft)
      have hpos : out.tapes.workTapePos =
          Function.update cfg.tapes.workTapePos tapes.left (N.size : ℤ) := by
        simpa only [base, Cfg.withState, hlp, zero_add] using hp
      have hflag' : out.tapes.workTapeSymbols tapes.status = some true := by
        change out.tapes.workTapes tapes.status (out.tapes.workTapePos tapes.status) = _
        rw [hw, hpos, Function.update_of_ne hsl]
        exact hflag
      exact ⟨_, out, by simp, hrun, hhalt, hs, hflag', hin, hout,
        fun i _ => congrFun hw i, hpos⟩
    | binary left right =>
      have hleft : cfg.tapes.workTapes tapes.left = tapeOfList (finWord left).reverse := hl
      have hright : cfg.tapes.workTapes tapes.right = tapeOfList (finWord right).reverse := hr
      obtain ⟨out, hrun, hhalt, hs, hw, hp, hin, hout⟩ :=
        gateVisitCase_binary_runBranch tapes orCheck base left right pending rfl hstack hsep
          (hread tapes.left left hlp hleft) (hread tapes.right right hrp hright)
      have hpos : out.tapes.workTapePos =
          Function.update (Function.update cfg.tapes.workTapePos tapes.right (N.size : ℤ))
            tapes.left (N.size : ℤ) := by
        simpa only [base, Cfg.withState, hlp, hrp, zero_add] using hp
      have hflag' : out.tapes.workTapeSymbols tapes.status = some true := by
        change out.tapes.workTapes tapes.status (out.tapes.workTapePos tapes.status) = _
        rw [hw, hpos, Function.update_of_ne hsl, Function.update_of_ne hsr]
        exact hflag
      let trace := List.replicate (N.size + 1) 0 ++ List.replicate (N.size + 1) 0
      refine ⟨trace, out, by simp [trace, Nat.two_mul], ?_, hhalt, hs, hflag', hin, hout,
        fun i _ => congrFun hw i, hpos⟩
      have hentry : Dispatch.start (gateVisitCase tapes orCheck) (.and (.binary () ())) cfg =
          Sequential.left (pushWorkWord tapes.left) base := by
        simp only [Dispatch.start, gateVisitCase, seq_q₀, Sequential.left, base, Cfg.withState,
          Cfg.mapState, Option.elim_some]
      change (gateVisitCase tapes orCheck (.and (.binary () ()))).runBranch
        (Dispatch.start (gateVisitCase tapes orCheck) (.and (.binary () ())) cfg) trace = some out
      rw [hentry]
      exact hrun

open MultiTapeTM in
/-- Pushing a word leaves the head at its right boundary, where the reset sweep can start. -/
private theorem ReplayScratchWithin.moveHeadToEnd {State : Type}
    {layout : ReplayVisitLayout k} {cfg : Cfg k Bool State input}
    {width : ℕ} (h : ReplayScratchWithin layout cfg width)
    (i : Fin k) (word : List Bool) (hlen : word.length ≤ width)
    (ht : cfg.workTapes i = (fun z => tapeOfList word (z - layout.origin i))) :
    ReplayScratchWithin layout
      { cfg with workTapePos := (Function.update cfg.workTapePos i
          ((word.length : ℤ) + layout.origin i)) } width := by
  intro j hj
  change ReplayScratchWord (cfg.workTapes j) (Function.update cfg.workTapePos i
    ((word.length : ℤ) + layout.origin i) j) (layout.origin j) width
  by_cases he : j = i
  · subst j
    rw [Function.update_self]
    exact ⟨word, word.length, hlen, le_rfl, ht, rfl⟩
  · rw [Function.update_of_ne he]
    exact h j hj

open MultiTapeTM in
private theorem compiledReplayVisit_nonOr_scratch {kw ki ko count : ℕ} {State S : Type}
    (kind : GateKind (Fin count))
    (cfg : Cfg (replayWorkTapes kw ki ko) Bool State input)
    (out : Cfg (replayWorkTapes kw ki ko) Bool S input) (width : ℕ)
    (hscratch : ReplayScratchWithin (compiledReplayLayout kw ki ko) cfg width) :
    let layout := compiledReplayLayout kw ki ko
    let tapes := layout.gate
    let words := kind.map (fun c => (finWord c).reverse)
    cfg.workTapes tapes.left = tapeOfList (gateAnswerWord (.inr true) words) →
    cfg.workTapes tapes.right = tapeOfList (gateAnswerWord (.inr false) words) →
    (∀ i, i ≠ tapes.status → out.workTapes i = cfg.workTapes i) →
    out.workTapePos = replayNonOrHeads tapes count.size kind cfg.workTapePos →
    ReplayScratchWithin layout out (max width count.size) := by
  intro layout tapes words hl hr hwork hpos
  let cap := max width count.size
  have hs : ReplayScratchWithin layout cfg cap :=
    fun i hi => (hscratch i hi).mono (le_max_left _ _)
  have hlOrigin : layout.origin tapes.left = 0 :=
    ((compiledReplayLayout_query_scratch kw ki ko).2.2 (Fin.last ko)).2
  have hrOrigin : layout.origin tapes.right = 0 := by
    change layout.origin (replayRegister kw ki ko 10) = 0
    simp [layout, compiledReplayLayout, replayRegister, replayWeightQuery, replayKindQuery,
      replayOrQuery, Fin.ext_iff]
    omega
  have moveChild (base : Cfg (replayWorkTapes kw ki ko) Bool State input)
      (hbase : ReplayScratchWithin layout base cap) (i : Fin (replayWorkTapes kw ki ko))
      (hOrigin : layout.origin i = 0) (c : Fin count)
      (ht : base.workTapes i = tapeOfList (finWord c).reverse) :
      ReplayScratchWithin layout
        { base with workTapePos := Function.update base.workTapePos i (count.size : ℤ) }
        cap := by
    have hw : base.workTapes i =
        (fun z => tapeOfList (finWord c).reverse (z - layout.origin i)) := by
      simpa only [hOrigin, sub_zero] using ht
    simpa only [List.length_reverse, length_finWord, hOrigin, add_zero] using
      hbase.moveHeadToEnd i (finWord c).reverse
        (by rw [List.length_reverse, length_finWord]; exact le_max_right _ _) hw
  have hheads : ReplayScratchWithin layout
      { cfg with workTapePos := replayNonOrHeads tapes count.size kind cfg.workTapePos } cap := by
    cases kind with
    | leaf _ => exact hs
    | or => exact hs
    | and children =>
      cases children with
      | unary c => exact moveChild cfg hs tapes.left hlOrigin c hl
      | binary l r =>
        let moved : Cfg (replayWorkTapes kw ki ko) Bool State input :=
          { cfg with workTapePos := Function.update cfg.workTapePos tapes.right (count.size : ℤ) }
        have hm : ReplayScratchWithin layout moved cap :=
          moveChild cfg hs tapes.right hrOrigin r hr
        simpa only [replayNonOrHeads, moved] using moveChild moved hm tapes.left hlOrigin l hl
  intro i hi
  have hstatus : i ≠ tapes.status := by
    intro h
    exact layout.scratch_separate _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (h ▸ hi)
  change ReplayScratchWord (out.workTapes i) (out.workTapePos i) (layout.origin i) cap
  rw [hwork i hstatus, hpos]
  exact hheads i hi

private theorem replayNonOrHeads_apply_of_ne {G : Type} (tapes : GateVisitTapes k) (width : ℕ)
    (kind : GateKind G) (heads : Fin k → ℤ) (i : Fin k)
    (hl : i ≠ tapes.left) (hr : i ≠ tapes.right) :
    replayNonOrHeads tapes width kind heads i = heads i := by
  cases kind with
  | leaf _ => rfl
  | or => rfl
  | and children =>
    cases children with
    | unary _ => exact Function.update_of_ne hl _ _
    | binary _ _ => simp only [replayNonOrHeads, Function.update_of_ne hl,
        Function.update_of_ne hr]

open MultiTapeTM in
/-- The deterministic cases push their children in the online replay order, preserve the
guess word, and clear their scratch with the same reset used after an OR case. -/
private theorem compiledReplayVisit_nonOr_case {kw ki ko count : ℕ} {Check S : Type}
    (check : CountingAuxPDA (replayWorkTapes kw ki ko) Bool Bool Check)
    (kind : GateKind (Fin count)) (hne : kind ≠ .or) (pending : List (Fin count))
    (inspected : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool S input)
    (next : ReplayWeightState) (live : ReplayLiveRegisters (compiledReplayLayout kw ki ko)
      inspected pending next)
    (tagged : gateVisitKind (compiledReplayLayout kw ki ko).gate inspected.tapes.inputSymbol
      inspected.tapes.workTapeSymbols inspected.topSym = kind.map (fun _ => ()))
    (hlp : inspected.tapes.workTapePos (compiledReplayLayout kw ki ko).gate.left = 0)
    (hrp : inspected.tapes.workTapePos (compiledReplayLayout kw ki ko).gate.right = 0)
    (hl : inspected.tapes.workTapes (compiledReplayLayout kw ki ko).gate.left =
      tapeOfList (gateAnswerWord (.inr true) (kind.map fun c => (finWord c).reverse)))
    (hr : inspected.tapes.workTapes (compiledReplayLayout kw ki ko).gate.right =
      tapeOfList (gateAnswerWord (.inr false) (kind.map fun c => (finWord c).reverse)))
    (guess : List Bool) (hglen : guess.length = count.size)
    (hguess : inspected.tapes.workTapes (compiledReplayLayout kw ki ko).gate.guess =
      tapeOfList guess)
    (hguessPos : inspected.tapes.workTapePos (compiledReplayLayout kw ki ko).gate.guess = 0)
    (width radius : ℕ)
    (hScratch : ReplayScratchWithin (compiledReplayLayout kw ki ko) inspected.tapes width)
    (hheads : ∀ i, |inspected.tapes.workTapePos i| ≤ (radius : ℤ)) :
    let layout := compiledReplayLayout kw ki ko
    let tapes := layout.gate
    let tag := kind.map (fun _ => ())
    let cases := gateVisitCase tapes check
    let machine := cases tag
    let entry := Dispatch.start cases tag inspected
    let result := replayGate kind (fun _ => false) none pending
    let fuel := 2 * (count.size + 1)
    let reset := replayVisitReset layout
    let resetClock := 1 + (layout.scratch.length * (4 * max width count.size + 5) + 2)
    machine.HaltsWithin fuel entry ∧
      (∀ trace out, machine.runBranch entry trace = some out → ∀ i,
        |out.tapes.workTapePos i| ≤ (radius + fuel : ℕ)) ∧
      ∃ trace out, machine.branches fuel entry = {trace} ∧
        machine.runBranch entry trace = some out ∧ out.Halted ∧
        out.stack = pendingGateBits (result.getD pending) ∧
        out.tapes.workTapeSymbols tapes.status = some result.isSome ∧
        reset.HaltsWithin resetClock (Sequential.start reset out) ∧
        (∀ indices cleaned, reset.runBranch (Sequential.start reset out) indices = some cleaned →
          cleaned.Halted → cleaned.tapes.workTapeSymbols tapes.status = some result.isSome) ∧
        ∀ carried, result = some carried →
          ∃ indices cleaned,
            reset.runBranch (Sequential.start reset out) indices = some cleaned ∧ cleaned.Halted ∧
            ReplayVisitReady layout cleaned carried next := by
  intro layout tapes tag cases machine entry result fuel reset resetClock
  have ho : 12 ≤ tapes.left.val := by
    change 12 ≤ 12 + (kw + 1 + 1) + (ki + 1 + 1) + ko
    omega
  have hor : tapes.right.val = 10 := rfl
  have hflag : tapes.status.val = 2 := rfl
  have hneChild (i : Fin (replayWorkTapes kw ki ko)) (hi : i.val < 10) :
      i ≠ tapes.left ∧ i ≠ tapes.right := by
    constructor <;> intro h <;> have ht := congrArg Fin.val h <;> omega
  have hsep : tapes.left ≠ tapes.right := by
    intro h
    have ht := congrArg Fin.val h
    omega
  obtain ⟨hsL, hsR⟩ := hneChild tapes.status (by omega)
  obtain ⟨trace, out, hlen, hrun, hh, hstack, hoflag, hp, hout, hwork, hpos⟩ :=
    gateVisitCase_nonOr_runBranch tapes check inspected kind pending hne live.stack_eq live.success
      hsep hsL hsR hlp hrp hl hr
  have hneTag : tag ≠ .or := by
    intro he
    cases kind with
    | leaf _ => contradiction
    | and _ => contradiction
    | or => exact hne rfl
  have hd := gateVisitCase_actions_length_le_one (input := input) tapes check tag hneTag
  have hc := (machine.haltsWithin_of_runBranch_of_actions_length_le_one hd hrun hh).mono hlen
  have hhead (i : Fin (replayWorkTapes kw ki ko)) (hi : i.val < 10) :
      out.tapes.workTapePos i = inspected.tapes.workTapePos i := by
    obtain ⟨hL, hR⟩ := hneChild i hi
    rw [hpos, replayNonOrHeads_apply_of_ne tapes count.size kind _ i hL hR]
  have ht (i : Fin 3) :
      out.tapes.workTapeSymbols (tapes.tagBits i) =
        inspected.tapes.workTapeSymbols (tapes.tagBits i) := by
    have hv : (tapes.tagBits i).val = 7 + i.val := rfl
    have hneFlag : tapes.tagBits i ≠ tapes.status := replayTag_ne_status i
    change out.tapes.workTapes (tapes.tagBits i) (out.tapes.workTapePos _) = _
    rw [hwork _ hneFlag, hhead _ (by omega)]
    rfl
  have hmode : Dispatch.selected (replayVisitWasOr layout) out = false := by
    have he : gateVisitKind tapes out.tapes.inputSymbol out.tapes.workTapeSymbols out.topSym =
        tag := by
      change gateVisitKind tapes inspected.tapes.inputSymbol inspected.tapes.workTapeSymbols
        inspected.topSym = tag at tagged
      unfold gateVisitKind at tagged ⊢
      rw [ht 0, ht 1, ht 2]
      exact tagged
    change (match gateVisitKind tapes out.tapes.inputSymbol out.tapes.workTapeSymbols
        out.topSym with | .or => true | _ => false) = false
    rw [he]
    cases htag : tag with
    | leaf _ => rfl
    | and _ => rfl
    | or => exact (hneTag htag).elim
  have hguessDone : out.tapes.workTapes tapes.guess = tapeOfList guess := by
    have he : tapes.guess ≠ tapes.status := by
      intro h
      have h' := congrArg Fin.val h
      change 1 = 2 at h'
      contradiction
    exact (hwork _ he).trans hguess
  have hguessDonePos : out.tapes.workTapePos tapes.guess = 0 :=
    (hhead _ (show (1 : ℕ) < 10 by decide)).trans hguessPos
  have houtScratch := compiledReplayVisit_nonOr_scratch kind inspected.tapes out.tapes width
    hScratch hl hr hwork hpos
  obtain ⟨hreset, hstatus, hready⟩ := replayVisitReset_of_scratchWithin layout out none
    hmode guess hglen hguessDone hguessDonePos (max width count.size) houtScratch
  refine ⟨hc, fun js target hrun' i =>
    abs_workTapePos_le_of_length_le hrun' hheads (hc.length_le hrun') i, trace, out, ?_,
    hrun, hh, hstack, hoflag, hreset, ?_, ?_⟩
  · exact machine.branches_eq_singleton_of_actions_length_le_one hd hrun hh hlen
  · exact fun indices cleaned ht hh' => (hstatus indices cleaned ht hh').trans hoflag
  · intro carried hcarried
    apply hready carried next
    have hframeNe : tapes.frame ≠ tapes.status := by
      intro h
      have he := congrArg Fin.val h
      change 0 = 2 at he
      contradiction
    have hweightNe : layout.weight ≠ tapes.status := by
      intro h
      have he := congrArg Fin.val h
      change 3 = 2 at he
      contradiction
    obtain ⟨word, hlenWord, hw⟩ := live.frame_word
    refine ⟨?_, ?_, hp.trans live.input_pos, hout.trans live.output_nil,
      ⟨word, hlenWord, (hwork _ hframeNe).trans hw⟩,
      (hhead _ (show (0 : ℕ) < 10 by decide)).trans live.frame_pos,
      (hwork _ hweightNe).trans live.weight_word,
      (hhead _ (show (3 : ℕ) < 10 by decide)).trans live.weight_pos,
      (hhead tapes.status (by omega)).trans live.status_pos⟩
    · change out.stack = pendingGateBits (result.getD pending) at hstack
      rw [hcarried] at hstack
      exact hstack
    · change out.tapes.workTapeSymbols tapes.status = some result.isSome at hoflag
      rw [hcarried] at hoflag
      exact hoflag

open MultiTapeTM in
/-- Popping, querying, dispatching, and resetting a deterministic gate gives one complete
native visit. The final flag agrees with the online step, and an accepted step is ready
to replay the new pending stack. -/
private theorem compiledReplayVisit_nonOr_runBranch {kw ki ko count : ℕ} {Qw Qi Qo : Type}
    (weightTM : MultiTapeTM (kw + 1) Bool Qw) (kindTM : MultiTapeTM (ki + 1) Bool Qi)
    (orTM : MultiTapeTM (ko + 1) Bool Qo) (g : Fin count) (pending : List (Fin count))
    (kind : GateKind (Fin count)) (hne : kind ≠ .or)
    (old next : ReplayWeightState) (clockW spaceW clockI spaceI : ℕ)
    (hweight : ReplayBufferedQuery weightTM input
      (encPair encBits encBits (finWord g, encReplayWeightState old))
      (encReplayWeightState next) clockW spaceW)
    (hkind : ReplayBufferedQuery kindTM input (finWord g)
      (encGateKind encBits (kind.map fun child => (finWord child).reverse)) clockI spaceI)
    (cfg : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit input)
    (ready : ReplayVisitReady (compiledReplayLayout kw ki ko) cfg (g :: pending) old)
    (hstate : cfg.tapes.state = some ()) :
    let layout := compiledReplayLayout kw ki ko
    let body := compiledReplayVisit weightTM kindTM orTM
    let entry := ⟨cfg.tapes.withState (some body.q₀), cfg.stack⟩
    let result := replayGate kind (fun _ => false) none pending
    let gate := finWord g
    let oldWord := encReplayWeightState old
    let newWord := encReplayWeightState next
    let answer := kind.map fun child => (finWord child).reverse
    let width := (delimit (encPair encBits encBits (gate, oldWord))).length + newWord.length +
      (delimit gate).length + replayGateAnswerScratchWidth answer
    let popClock := 2 * count.size + 3
    let preludeClock := replayWeightPreparationSteps gate oldWord + clockW +
      replayWeightInstallationSteps gate oldWord newWord +
      (6 * gate.length + 15 + clockI + (30 * (encGateKind encBits answer).length + 80))
    let caseClock := 2 * (count.size + 1)
    let resetClock := 1 + (layout.scratch.length * (4 * max width count.size + 5) + 2)
    let time := popClock + (preludeClock + (caseClock + 1)) + resetClock
    let radiusW := replayWeightHeadBound gate oldWord newWord
      (spaceW + (replayWorkTapes kw ki ko - (kw + 1 + 1)))
    let radiusI := replayInspectionHeadBound gate answer radiusW
      (spaceI + (replayWorkTapes kw ki ko - (ki + 1 + 1)))
    let radius := max (1 + popClock) (radiusI + caseClock) + resetClock
    body.HaltsWithin time entry ∧
      (∀ trace out, body.runBranch entry trace = some out → ∀ i,
        |out.tapes.workTapePos i| ≤ (radius : ℤ)) ∧
      ∃ trace out, body.branches time entry = {trace} ∧ body.runBranch entry trace = some out ∧
        out.Halted ∧ out.tapes.workTapeSymbols layout.gate.status = some result.isSome ∧
        ∀ carried, result = some carried → ReplayVisitReady layout out carried next := by
  intro layout body entry result gate oldWord newWord answer width popClock preludeClock caseClock
    resetClock time radiusW radiusI radius
  obtain ⟨popTrace, preTrace, inspected, hpopLen, hpreLen, htag, hlive, hScratch, _,
    hlp, hrp, hl, hr, hheads, ⟨guess, hguessLen, hguess, hguessPos⟩, _, happend, hcases⟩ :=
    compiledReplayVisit_dispatch weightTM kindTM orTM g pending old next answer clockW spaceW
      clockI spaceI hweight hkind cfg ready hstate
  have htagMap : answer.map (fun _ => ()) = kind.map (fun _ => ()) := by
    cases kind with
    | leaf _ => rfl
    | or => rfl
    | and c => cases c <;> rfl
  rw [htagMap] at htag happend hcases
  let weight := compiledReplayWeightAdvance ki ko weightTM
  let inspect := compiledReplayInspection kw ko kindTM
  let check := compiledReplayOrCheck kw ki orTM
  let reset := replayVisitReset layout
  let visit := gateVisit layout.gate (weight.seq inspect) check
  let visitStart := gateVisitEntry layout.gate (weight.seq inspect) check cfg
  obtain ⟨hcase, hcasePos, suffix, done, hsingle, hrun, hhalt, _, hflag, hreset,
    hresetFlag, hresetReady⟩ :=
    compiledReplayVisit_nonOr_case check kind hne pending inspected next hlive htag
      hlp hrp hl hr guess hguessLen hguess hguessPos width radiusI hScratch hheads
  obtain ⟨hbranches, hvisit, hvisitPos⟩ := hcases caseClock
  let fuel := popTrace.length + (preTrace.length + (caseClock + 1))
  let before := popTrace ++ preTrace ++ 0 :: suffix
  let mid := Sequential.right
    (First := Unit ⊕ RewindWorkState)
    (Sequential.right (First := (fun {State : Type} (_ : CountingAuxPDA _ Bool Bool State) =>
      State) (weight.seq inspect)) (Dispatch.embed (kind.map (fun _ => ())) done))
  have hmid : mid.Halted :=
    Option.map_eq_none_iff.mpr (Option.map_eq_none_iff.mpr (Option.map_eq_none_iff.mpr hhalt))
  have hrunVisit : visit.runBranch visitStart before = some mid := happend suffix done hrun
  have hvisitClock : visit.HaltsWithin fuel visitStart := hvisit hcase
  have hb : visit.branches fuel visitStart = {before} := by
    change visit.branches (popTrace.length + (preTrace.length + (caseClock + 1))) visitStart = _
    rw [hbranches, hsingle, Finset.image_singleton]
  have hvisitReset (js out) (hx : visit.runBranch visitStart js = some out)
      (ho : out.Halted) : reset.HaltsWithin resetClock (Sequential.start reset out) := by
    have hmem := (visit.mem_branches_iff visitStart fuel js).mpr
      ⟨hvisitClock.length_le hx, out, hx, ho⟩
    rw [hb, Finset.mem_singleton] at hmem
    rw [hmem, hrunVisit, Option.some.injEq] at hx
    subst out
    exact hreset
  obtain ⟨hclock, ⟨e, he⟩, hspace⟩ := nativeReplayVisit_branches layout weight inspect check
    visitStart hvisitClock hvisitReset
  have hentry : Sequential.left reset visitStart = entry := by
    simp only [visitStart, entry, body, compiledReplayVisit, nativeReplayVisit, gateVisit,
      popGateRegister, Sequential.left, seq_q₀, Cfg.withState, Cfg.mapState, hstate,
      Option.elim_some]
  let base : ↥(visit.branches fuel visitStart) := ⟨before, by rw [hb]; simp⟩
  obtain ⟨m, after, final, hm, hmh, ha, hf, hconcat⟩ := he base
  change visit.runBranch visitStart before = some m at hm
  rw [hrunVisit, Option.some.injEq] at hm
  subst m
  have hrunFull : body.runBranch entry (e base).val = some (Sequential.right final) := by
    rw [← hentry, hconcat]
    exact Sequential.runBranch_append visit reset hrunVisit hmid ha
  have hclockBound : fuel + resetClock ≤ time := by
    dsimp only [fuel, time]
    exact Nat.add_le_add_right
      (Nat.add_le_add hpopLen (Nat.add_le_add_right hpreLen _)) _
  have hbranchesFull : body.branches (fuel + resetClock) entry = {(e base).val} := by
    rw [← hentry]
    ext js
    simp only [Finset.mem_singleton]
    constructor
    · intro hj
      let b := e.symm ⟨js, hj⟩
      have hb' : b = base := by
        apply Subtype.ext
        have h := congrArg (fun set : Finset (List ℕ) => b.val ∈ set) hb
        exact Finset.mem_singleton.mp (h.mp b.property)
      exact congrArg Subtype.val ((e.apply_symm_apply ⟨js, hj⟩).symm.trans (congrArg e hb'))
    · rintro rfl
      exact (e base).property
  rw [hentry] at hclock hspace
  refine ⟨hclock.mono hclockBound, ?_, (e base).val, Sequential.right final,
    (hclock.branches_eq hclockBound).trans hbranchesFull, hrunFull,
    Option.map_eq_none_iff.mpr hf,
    hresetFlag after final ha hf, ?_⟩
  · intro trace out hrun i
    have hb := hspace (hvisitPos (Nat.le_add_right radiusI caseClock) hcasePos) trace out hrun i
    have hle := Nat.add_le_add_right
      (max_le_max (Nat.add_le_add_left hpopLen 1) (le_refl (radiusI + caseClock))) resetClock
    exact hb.trans (Int.ofNat_le.mpr hle)
  · intro carried hresult
    obtain ⟨indices, cleaned, hr, hh, hready⟩ := hresetReady carried hresult
    change reset.runBranch (Sequential.start reset mid) indices = some cleaned at hr
    have heq := runBranch_unique_of_actions_length_le_one reset
      (replayVisitReset_actions_length_le_one layout) hr ha hh hf
    rw [heq, ha, Option.some.injEq] at hr
    subst cleaned
    exact ⟨⟨hready.stack_eq, hready.success, hready.input_pos, hready.output_nil, hready.frame_word,
      hready.frame_pos, hready.weight_word, hready.weight_pos, hready.status_pos⟩,
      hready.guess_word, hready.guess_pos, hready.scratch_blank, hready.scratch_pos⟩

/-- The successful branches of a visit realize exactly the online stack update. For a legal
choice, the resulting pending stack identifies a unique native occurrence trace. -/
private structure ReplayVisitCorrect {State : Type} (layout : ReplayVisitLayout k)
    (body : CountingAuxPDA k Bool Bool State) (entry : AuxPDA.Cfg k Bool Bool State input)
    (C : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel C.orChild]
    (g : Fin N) (pending : List (Fin N)) (weight : ReplayWeightState) : Prop where
  sound : ∀ trace out, body.runBranch entry trace = some out → out.Halted →
    out.tapes.workTapeSymbols layout.gate.status = some true →
    ∃ choice next, replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending =
      some next ∧ ReplayVisitReady layout out next weight
  complete : ∀ choice next,
    replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending = some next →
    ∃! trace, ∃ out, body.runBranch entry trace = some out ∧ out.Halted ∧
      ReplayVisitReady layout out next weight

private theorem replayVisitCorrect_of_traceEquiv {State A : Type} (layout : ReplayVisitLayout k)
    (body : CountingAuxPDA k Bool Bool State) (entry : AuxPDA.Cfg k Bool Bool State input)
    (C : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel C.orChild]
    (g : Fin N) (pending : List (Fin N)) (weight : ReplayWeightState)
    {fuel : ℕ} (hclock : body.HaltsWithin fuel entry)
    (target : A → List (Fin N)) (hinj : Function.Injective target)
    (hlegal : ∀ a, ∃ choice, replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice
      pending = some (target a))
    (hcover : ∀ choice next, replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice
      pending = some next → ∃ a, target a = next) :
    let successes := (body.branches fuel entry).filter fun trace =>
      (body.runBranch entry trace).any (fun out =>
        out.tapes.workTapeSymbols layout.gate.status == some true)
    ∀ e : A ≃ ↥successes,
      (∀ a, ∃ out, body.runBranch entry (e a).val = some out ∧ out.Halted ∧
        ReplayVisitReady layout out (target a) weight) →
      ReplayVisitCorrect layout body entry C g pending weight := by
  intro successes e he
  have recover (trace out) (hr : body.runBranch entry trace = some out) (hh : out.Halted)
      (hf : out.tapes.workTapeSymbols layout.gate.status = some true) :
      ∃ a, (e a).val = trace ∧ ReplayVisitReady layout out (target a) weight := by
    have hm : trace ∈ successes := by
      apply Finset.mem_filter.mpr
      refine ⟨(body.mem_branches_iff entry fuel trace).mpr
        ⟨hclock.length_le hr, out, hr, hh⟩, ?_⟩
      simp [hr, hf]
    let a := e.symm ⟨trace, hm⟩
    have htrace : (e a).val = trace :=
      congrArg (fun b : ↥successes => b.val) (e.apply_symm_apply ⟨trace, hm⟩)
    obtain ⟨final, ht, _, hready⟩ := he a
    rw [htrace, hr, Option.some.injEq] at ht
    subst final
    exact ⟨a, htrace, hready⟩
  constructor
  · intro trace out hr hh hf
    obtain ⟨a, _, hrdy⟩ := recover trace out hr hh hf
    obtain ⟨c, hc⟩ := hlegal a
    exact ⟨c, target a, hc, hrdy⟩
  · intro choice next hstep
    obtain ⟨a, ha⟩ := hcover choice next hstep
    obtain ⟨out, hr, hh, hrdy⟩ := he a
    refine ⟨(e a).val, ⟨out, hr, hh, ha ▸ hrdy⟩, ?_⟩
    rintro other ⟨out', hr', hh', hrdy'⟩
    obtain ⟨b, hb, hready⟩ := recover other out' hr' hh' hrdy'.success
    have heq := pendingGateBits_injective (hready.stack_eq.symm.trans hrdy'.stack_eq)
    have hba : b = a := hinj (heq.trans ha.symm)
    simpa only [hba] using hb.symm

private theorem replayGate_nonOr_eq {G : Type} (kind : GateKind G) (hne : kind ≠ .or)
    (allow : G → Bool) (choice : Option G) (pending : List G) :
    replayGate kind allow choice pending =
      if choice.isSome then none else replayGate kind (fun _ => false) none pending := by
  cases kind with
  | or => exact (hne rfl).elim
  | leaf b => cases b <;> cases choice <;> rfl
  | and children => cases children <;> cases choice <;> rfl

private theorem replayVisitCorrect_of_singleTrace {State : Type} (layout : ReplayVisitLayout k)
    (body : CountingAuxPDA k Bool Bool State) (entry : AuxPDA.Cfg k Bool Bool State input)
    (C : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel C.orChild]
    (g : Fin N) (pending : List (Fin N)) (weight : ReplayWeightState)
    (hne : C.kind g ≠ .or) {fuel : ℕ} (hclock : body.HaltsWithin fuel entry) :
    let result := replayGate (C.kind g) (fun _ => false) none pending
    (∃ trace out, body.branches fuel entry = {trace} ∧ body.runBranch entry trace = some out ∧
      out.Halted ∧ out.tapes.workTapeSymbols layout.gate.status = some result.isSome ∧
      ∀ carried, result = some carried → ReplayVisitReady layout out carried weight) →
    ReplayVisitCorrect layout body entry C g pending weight := by
  intro result h
  obtain ⟨trace, out, hb, hr, hh, hf, hready⟩ := h
  have onlyTrace (other final) (hr' : body.runBranch entry other = some final)
      (hf' : final.Halted) : other = trace := by
    have hm := (body.mem_branches_iff entry fuel other).mpr
      ⟨hclock.length_le hr', final, hr', hf'⟩
    rwa [hb, Finset.mem_singleton] at hm
  constructor
  · intro other final ht hh' hflag
    obtain rfl := onlyTrace other final ht hh'
    rw [hr, Option.some.injEq] at ht
    subst final
    have hv : result.isSome = true := Option.some.inj (hf.symm.trans hflag)
    cases hsome : result with
    | none => simp [hsome] at hv
    | some next =>
      refine ⟨none, next, ?_, hready next hsome⟩
      rw [replayGate_nonOr_eq (C.kind g) hne]
      exact hsome
  · intro choice next hstep
    rw [replayGate_nonOr_eq (C.kind g) hne] at hstep
    have hsome : result = some next := by
      split at hstep
      · contradiction
      · exact hstep
    exact ⟨trace, ⟨out, hr, hh, hready next hsome⟩, fun other ⟨final, ht, hh', _⟩ =>
      onlyTrace other final ht hh'⟩

private noncomputable def replayFilterEquiv {α β : Type} {s : Finset α} {t : Finset β}
    (e : ↥s ≃ ↥t) (p : α → Bool) (q : β → Bool)
    (h : ∀ x : ↥s, p x.val = q (e x).val) :
    ↥(s.filter fun x => p x) ≃ ↥(t.filter fun y => q y) := by
  let source (x : ↥(s.filter fun x => p x)) : ↥s :=
    ⟨x.val, (Finset.mem_filter.mp x.property).1⟩
  refine Equiv.ofBijective (fun x => ⟨(e (source x)).val, Finset.mem_filter.mpr
    ⟨(e (source x)).property, (h (source x)) ▸ (Finset.mem_filter.mp x.property).2⟩⟩) ?_
  constructor
  · intro x y hxy
    have he : e (source x) = e (source y) :=
      Subtype.ext (congrArg (fun z : ↥(t.filter fun y => q y) => z.val) hxy)
    exact Subtype.ext (congrArg (fun z : ↥s => z.val) (e.injective he))
  · intro y
    let b : ↥t := ⟨y.val, (Finset.mem_filter.mp y.property).1⟩
    let a := e.symm b
    have hab : e a = b := e.apply_symm_apply b
    have hp : p a.val := by
      rw [h a, hab]
      exact (Finset.mem_filter.mp y.property).2
    refine ⟨⟨a.val, Finset.mem_filter.mpr ⟨a.property, hp⟩⟩, Subtype.ext ?_⟩
    exact congrArg (fun z : ↥t => z.val) hab

open MultiTapeTM in
/-- The full compiled OR visit has one successful occurrence trace per actual child.
Its prelude, dispatch, and cleanup retain the choice and restore readiness on that child. -/
private theorem compiledReplayVisit_or_runBranches {kw ki ko count : ℕ} {Qw Qi Qo : Type}
    (weightTM : MultiTapeTM (kw + 1) Bool Qw) (kindTM : MultiTapeTM (ki + 1) Bool Qi)
    (orTM : MultiTapeTM (ko + 1) Bool Qo)
    (C : LayeredSemiUnboundedCircuit (Fin count)) [DecidableRel C.orChild]
    (g : Fin count) (pending : List (Fin count)) (old next : ReplayWeightState)
    (clockW spaceW clockI spaceI clockO spaceO : ℕ)
    (hweight : ReplayBufferedQuery weightTM input
      (encPair encBits encBits (finWord g, encReplayWeightState old))
      (encReplayWeightState next) clockW spaceW)
    (hkind : ReplayBufferedQuery kindTM input (finWord g)
      (encGateKind encBits .or) clockI spaceI)
    (hor : ∀ guess : List Bool, guess.length = count.size →
      ReplayBufferedQuery orTM input (encPair encBits encBits (finWord g, guess))
        (encOption encBits (C.replayOrFrame g guess)) clockO spaceO)
    (cfg : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit input)
    (ready : ReplayVisitReady (compiledReplayLayout kw ki ko) cfg (g :: pending) old)
    (hstate : cfg.tapes.state = some ()) :
    let layout := compiledReplayLayout kw ki ko
    let body := compiledReplayVisit weightTM kindTM orTM
    let entry := ⟨cfg.tapes.withState (some body.q₀), cfg.stack⟩
    let gate := finWord g
    let oldWord := encReplayWeightState old
    let newWord := encReplayWeightState next
    let answer : GateKind (List Bool) := .or
    let width := (delimit (encPair encBits encBits (gate, oldWord))).length + newWord.length +
      (delimit gate).length + replayGateAnswerScratchWidth answer
    let popClock := 2 * count.size + 3
    let preludeClock := replayWeightPreparationSteps gate oldWord + clockW +
      replayWeightInstallationSteps gate oldWord newWord +
      (6 * gate.length + 15 + clockI + (30 * (encGateKind encBits answer).length + 80))
    let caseClock := 31 * count.size + 47 + clockO
    let resetClock := 2 * count.size + 1 +
      (layout.scratch.length * (4 * replayOrScratchWidth count width + 5) + 2)
    let time := popClock + (preludeClock + (caseClock + 1)) + resetClock
    let radiusW := replayWeightHeadBound gate oldWord newWord
      (spaceW + (replayWorkTapes kw ki ko - (kw + 1 + 1)))
    let radiusI := replayInspectionHeadBound gate answer radiusW
      (spaceI + (replayWorkTapes kw ki ko - (ki + 1 + 1)))
    let queryRadius := max 1 (max radiusI (delimit gate).length) +
      (spaceO + (replayWorkTapes kw ki ko - (ko + 1 + 1)))
    let radiusO := max (radiusI + (28 * count.size + 41)) queryRadius + (count.size + 3)
    let radius := max (1 + popClock) radiusO + resetClock
    let successes := (body.branches time entry).filter fun trace =>
      (body.runBranch entry trace).any (fun out =>
        out.tapes.workTapeSymbols layout.gate.status == some true)
    body.HaltsWithin time entry ∧
      (∀ trace out, body.runBranch entry trace = some out → ∀ i,
        |out.tapes.workTapePos i| ≤ (radius : ℤ)) ∧
      ∃ traces : {child : Fin count // C.orChild g child} ≃ ↥successes,
        ∀ child, ∃ out, body.runBranch entry (traces child).val = some out ∧
          out.Halted ∧ ReplayVisitReady layout out (child.val :: pending) next := by
  intro layout body entry gate oldWord newWord answer width popClock preludeClock caseClock
    resetClock time radiusW radiusI queryRadius radiusO radius successes
  obtain ⟨popTrace, preTrace, inspected, hpopLen, hpreLen, htag, hlive, hScratch, hframe,
    hlp, _, hl, _, hheads, _, hkeep, happend, hcases⟩ :=
    compiledReplayVisit_dispatch weightTM kindTM orTM g pending old next answer clockW spaceW
      clockI spaceI hweight hkind cfg ready hstate
  let weight := compiledReplayWeightAdvance ki ko weightTM
  let inspect := compiledReplayInspection kw ko kindTM
  let check := compiledReplayOrCheck kw ki orTM
  let reset := replayVisitReset layout
  let visitStart := gateVisitEntry layout.gate (weight.seq inspect) check cfg
  let visitEntry := Sequential.left reset visitStart
  let caseMachine := gateVisitCase layout.gate check .or
  let caseStart := Dispatch.start (gateVisitCase layout.gate check) .or inspected
  have hlBlank : inspected.tapes.workTapes layout.gate.left = fun _ => none := by
    simpa only [answer, gateAnswerWord, tapeOfList_nil] using hl
  obtain ⟨hcase, heffect, ⟨childrenToCase, hchildren⟩, hcasePos⟩ :=
    compiledReplayVisit_or_case orTM C g pending old next clockO spaceO radiusI hor cfg inspected
      ready hlive hframe hlBlank hlp hkeep hheads width hScratch htag
  obtain ⟨hbranches, hvisit, hvisitPos⟩ := hcases caseClock
  let fuel := popTrace.length + (preTrace.length + (caseClock + 1))
  let prefixTrace (suffix : List ℕ) := popTrace ++ preTrace ++ 0 :: suffix
  have hpref : Function.Injective prefixTrace := by
    intro a b h
    change (popTrace ++ preTrace) ++ 0 :: a = (popTrace ++ preTrace) ++ 0 :: b at h
    exact List.cons.inj (List.append_cancel_left h) |>.2
  let tagCase (done : (fun {S : Type}
      (_ : CountingAuxPDA (replayWorkTapes kw ki ko) Bool Bool S) =>
      AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool S input) caseMachine) :=
    Sequential.right (First := Unit ⊕ RewindWorkState)
      (Sequential.right (First := (fun {State : Type} (_ : CountingAuxPDA _ Bool Bool State) =>
        State) (weight.seq inspect)) (Dispatch.embed (State := GateCaseState _) .or done))
  have hvisitReset (js out) (hx : caseMachine.runBranch caseStart js = some out)
      (ho : out.Halted) :
      reset.HaltsWithin resetClock (Sequential.start reset (tagCase out)) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hreset, _, _⟩ := heffect js out hx ho
    exact hreset
  have hradius : radiusI ≤ radiusO := by
    dsimp only [radiusO]
    omega
  obtain ⟨hclock, hspace, traceEquiv, htrace⟩ := nativeReplayVisit_case_equiv
    layout weight inspect check visitStart caseMachine caseStart prefixTrace hpref tagCase
      (hvisit hcase) (hvisitPos hradius hcasePos) hbranches happend hvisitReset
  have hentry : visitEntry = entry := by
    simp only [visitEntry, visitStart, entry, body, compiledReplayVisit,
      nativeReplayVisit,
      gateVisit, popGateRegister, Sequential.left, seq_q₀, Cfg.withState, Cfg.mapState,
      hstate, Option.elim_some]
  have hclockBound : fuel + resetClock ≤ time := by
    dsimp only [fuel, time]
    exact Nat.add_le_add_right
      (Nat.add_le_add hpopLen (Nat.add_le_add_right hpreLen _)) _
  let acceptsCase (js : List ℕ) := (caseMachine.runBranch caseStart js).any
    (fun out => out.tapes.workTapeSymbols layout.gate.status == some true)
  let acceptsVisit (js : List ℕ) := (body.runBranch visitEntry js).any
    (fun out => out.tapes.workTapeSymbols layout.gate.status == some true)
  have hcorrespond (b : ↥(caseMachine.branches caseClock caseStart)) :
      acceptsCase b.val = acceptsVisit (traceEquiv b).val := by
    obtain ⟨_, out, hr, hh⟩ := (caseMachine.mem_branches_iff _ _ _).mp b.property
    obtain ⟨_, _, _, _, _, hflag, _, _, _, _, _, _, _, _, hresetFlag, _⟩ :=
      heffect b.val out hr hh
    obtain ⟨after, final, hclean, hfinal, _, hf⟩ := htrace b out hr hh
    change body.runBranch visitEntry (traceEquiv b).val = some (Sequential.right final) at hf
    dsimp only [acceptsCase, acceptsVisit]
    rw [hr, hf, Option.any_some, Option.any_some]
    change (out.tapes.workTapeSymbols layout.gate.status == some true) =
      (final.tapes.workTapeSymbols layout.gate.status == some true)
    rw [hflag, hresetFlag after final hclean hfinal]
  let lift := replayFilterEquiv traceEquiv acceptsCase acceptsVisit hcorrespond
  let childrenToVisit := childrenToCase.trans lift
  have haligned (child : {child : Fin count // C.orChild g child}) :
      ∃ out, body.runBranch visitEntry (childrenToVisit child).val = some out ∧ out.Halted ∧
        ReplayVisitReady layout out (child.val :: pending) next := by
    let b := childrenToCase child
    let source : ↥(caseMachine.branches caseClock caseStart) :=
      ⟨b.val, (Finset.mem_filter.mp b.property).1⟩
    obtain ⟨_, out, hr, hh⟩ := (caseMachine.mem_branches_iff _ _ _).mp source.property
    obtain ⟨_, caseOut, _, hc, hs⟩ := hchildren child
    change caseMachine.runBranch caseStart b.val = some caseOut at hc
    change caseMachine.runBranch caseStart b.val = some out at hr
    rw [hr, Option.some.injEq] at hc
    subst caseOut
    obtain ⟨guess, _, _, _, hstack, _, _, _, _, _, _, _, _, _, _, hready⟩ :=
      heffect b.val out hr hh
    have hchild : C.replayOrChild g guess = some child.val := by
      have he := pendingGateBits_injective (hstack.symm.trans hs)
      cases h : C.replayOrChild g guess with
      | none =>
        simp only [h, Option.toList_none, List.nil_append] at he
        have hv := congrArg List.length he
        simp at hv
      | some c => simpa only [h, Option.toList_some, List.singleton_append,
          List.cons.injEq, and_true, Option.some.injEq] using he
    obtain ⟨after, final, ha, hf, _, hfull⟩ := htrace source out hr hh
    obtain ⟨after', other, ha', hf', hready'⟩ := hready (by simp [hchild])
    change reset.runBranch (Sequential.start reset (tagCase out)) after' = some other at ha'
    have he := runBranch_unique_of_actions_length_le_one reset
      (replayVisitReset_actions_length_le_one layout) ha' ha hf' hf
    rw [he, ha, Option.some.injEq] at ha'
    subst other
    have hreadyFinal : ReplayVisitReady layout final (child.val :: pending) next := by
      simpa only [hchild, Option.toList_some, List.singleton_append] using hready'
    refine ⟨Sequential.right final, hfull, Option.map_eq_none_iff.mpr hf,
      ⟨⟨hreadyFinal.stack_eq, hreadyFinal.success, hreadyFinal.input_pos, hreadyFinal.output_nil,
        hreadyFinal.frame_word, hreadyFinal.frame_pos, hreadyFinal.weight_word,
        hreadyFinal.weight_pos, hreadyFinal.status_pos⟩, hreadyFinal.guess_word,
        hreadyFinal.guess_pos, hreadyFinal.scratch_blank, hreadyFinal.scratch_pos⟩⟩
  let Accepting (start : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool _ input)
      (branches : Finset (List ℕ)) : Prop :=
    ∃ traces : {child : Fin count // C.orChild g child} ≃ ↥(branches.filter fun trace =>
        (body.runBranch start trace).any (fun out =>
          out.tapes.workTapeSymbols layout.gate.status == some true)),
      ∀ child, ∃ out, body.runBranch start (traces child).val = some out ∧ out.Halted ∧
        ReplayVisitReady layout out (child.val :: pending) next
  have haccept : Accepting visitEntry (body.branches (fuel + resetClock) visitEntry) :=
    ⟨childrenToVisit, haligned⟩
  have hlarge : Accepting visitEntry (body.branches time visitEntry) :=
    (congrArg (Accepting visitEntry) (hclock.branches_eq hclockBound)).mpr haccept
  refine ⟨hentry ▸ hclock.mono hclockBound, ?_, ?_⟩
  · intro trace out hr i
    rw [← hentry] at hr
    have hle := Nat.add_le_add_right
      (max_le_max (Nat.add_le_add_left hpopLen 1) (le_refl radiusO)) resetClock
    exact (hspace trace out hr i).trans (Int.ofNat_le.mpr hle)
  · exact (congrArg (fun start => Accepting start (body.branches time start)) hentry).mp hlarge

private structure ReplayVisitBounds where
  scratchWidth : ℕ
  popClock : ℕ
  preludeClock : ℕ
  caseClock : ℕ
  resetClock : ℕ
  inspectionRadius : ℕ
  caseRadius : ℕ

private def ReplayVisitBounds.clock (b : ReplayVisitBounds) : ℕ :=
  b.popClock + (b.preludeClock + (b.caseClock + 1)) + b.resetClock

private def ReplayVisitBounds.radius (b : ReplayVisitBounds) : ℕ :=
  max (1 + b.popClock) b.caseRadius + b.resetClock

open MultiTapeTM in
private def compiledReplayVisitBounds (kw ki ko count : ℕ) (gate oldWord newWord : List Bool)
    (answer : GateKind (List Bool)) (clockW spaceW clockI spaceI clockO spaceO : ℕ) :
    ReplayVisitBounds :=
  let layout := compiledReplayLayout kw ki ko
  let width := (delimit (encPair encBits encBits (gate, oldWord))).length + newWord.length +
    (delimit gate).length + replayGateAnswerScratchWidth answer
  let popClock := 2 * count.size + 3
  let preludeClock := replayWeightPreparationSteps gate oldWord + clockW +
    replayWeightInstallationSteps gate oldWord newWord +
    (6 * gate.length + 15 + clockI + (30 * (encGateKind encBits answer).length + 80))
  let caseClock := 31 * count.size + 47 + clockO
  let resetClock := 2 * count.size + 1 +
    (layout.scratch.length * (4 * replayOrScratchWidth count width + 5) + 2)
  let radiusW := replayWeightHeadBound gate oldWord newWord
    (spaceW + (replayWorkTapes kw ki ko - (kw + 1 + 1)))
  let radiusI := replayInspectionHeadBound gate answer radiusW
    (spaceI + (replayWorkTapes kw ki ko - (ki + 1 + 1)))
  let queryRadius := max 1 (max radiusI (delimit gate).length) +
    (spaceO + (replayWorkTapes kw ki ko - (ko + 1 + 1)))
  let radiusO := max (radiusI + (28 * count.size + 41)) queryRadius + (count.size + 3)
  ⟨width, popClock, preludeClock, caseClock, resetClock, radiusI, radiusO⟩

private def replayVisitOverhead (kw ki ko count width : ℕ) : ℕ :=
  (350 + (compiledReplayLayout kw ki ko).scratch.length * 75 +
    replayWorkTapes kw ki ko * 3) * (count.size + width + 1)

open MultiTapeTM in
/-- Fixed-width identifiers and a common accumulator word width give one overhead bound
for all visits, independently of the visited gate and of the current total. -/
private theorem compiledReplayVisitBounds_le {kw ki ko count width : ℕ}
    (g : Fin count) (kind : GateKind (Fin count)) (oldWord newWord : List Bool)
    (hold : oldWord.length ≤ width) (hnew : newWord.length ≤ width)
    (clockW spaceW clockI spaceI clockO spaceO : ℕ) :
    let bounds := compiledReplayVisitBounds kw ki ko count (finWord g) oldWord newWord
      (kind.map fun child => (finWord child).reverse) clockW spaceW clockI spaceI clockO spaceO
    let overhead := replayVisitOverhead kw ki ko count width
    bounds.clock ≤ clockW + clockI + clockO + overhead ∧
      bounds.radius ≤ spaceW + spaceI + spaceO + overhead := by
  intro bounds overhead
  let gate := finWord g
  let answer := kind.map fun child => (finWord child).reverse
  let digits := count.size
  let tapes := replayWorkTapes kw ki ko
  let scratch := (compiledReplayLayout kw ki ko).scratch.length
  let span := digits + width + 1
  have he : overhead = 350 * span + scratch * (75 * span) + tapes * (3 * span) := by
    change (350 + scratch * 75 + tapes * 3) * span = _
    simp only [Nat.add_mul, Nat.mul_assoc]
  have hgate : gate.length = digits := length_finWord g
  have hframe : (delimit gate).length = 2 * digits + 1 := by rw [length_delimit, hgate]
  have hpair :
      (encPair encBits encBits (gate, oldWord)).length = 2 * digits + 1 + oldWord.length := by
    rw [length_encPair, encBits_apply, encBits_apply, hgate]
  have hanswer : (encGateKind encBits answer).length ≤ 3 * digits + 4 := by
    cases kind with
    | leaf b => change 2 ≤ _; omega
    | or => change 2 ≤ _; omega
    | and xs =>
      cases xs with
      | unary child =>
        change (finWord child).reverse.length + 1 + 1 + 1 ≤ _
        rw [List.length_reverse, length_finWord]
        omega
      | binary left right =>
        change (encPair encBits encBits ((finWord left).reverse, (finWord right).reverse)).length
          + 1 + 1 + 1 ≤ _
        simp only [length_encPair, encBits_apply, List.length_reverse, length_finWord]
        omega
  have hpart (left : Bool) : (gateAnswerWord (.inr left) answer).length ≤ digits := by
    cases kind with
    | leaf b => exact Nat.zero_le _
    | or => exact Nat.zero_le _
    | and xs =>
      cases xs <;> cases left <;>
        simp only [answer, GateKind.map, AndInputs.map, gateAnswerWord, Bool.false_eq_true,
          ite_false, ite_true, List.length_reverse, length_finWord, List.length_nil, Nat.zero_le,
          digits, le_refl]
  have hscratch : bounds.scratchWidth ≤ 11 * digits + 3 * width + 9 := by
    change (delimit (encPair encBits encBits (gate, oldWord))).length + newWord.length +
      (delimit gate).length + replayGateAnswerScratchWidth answer ≤ _
    rw [length_delimit, hpair, hframe]
    unfold replayGateAnswerScratchWidth
    have := hpart true
    have := hpart false
    omega
  have hreset : bounds.resetClock ≤ 2 * digits + 3 + scratch * (75 * span) := by
    have hw : 4 * replayOrScratchWidth count bounds.scratchWidth + 5 ≤ 75 * span := by
      change 4 * (bounds.scratchWidth + (6 * digits + 3) + (digits + 1)) + 5 ≤ _
      dsimp only [span]
      omega
    have hm := Nat.mul_le_mul_left scratch hw
    change 2 * digits + 1 + (scratch * (4 * replayOrScratchWidth count bounds.scratchWidth + 5)
      + 2) ≤ _
    omega
  have hprepare : replayWeightPreparationSteps gate oldWord ≤ 22 * digits + 6 * width + 41 := by
    unfold replayWeightPreparationSteps
    rw [hgate, hframe, hpair]
    omega
  have hinstall : replayWeightInstallationSteps gate oldWord newWord ≤
      2 * digits + 6 * width + 17 := by
    unfold replayWeightInstallationSteps
    rw [hgate]
    omega
  have hprelude : bounds.preludeClock ≤ clockW + clockI + 120 * digits + 12 * width + 273 := by
    change replayWeightPreparationSteps gate oldWord + clockW +
      replayWeightInstallationSteps gate oldWord newWord +
      (6 * gate.length + 15 + clockI + (30 * (encGateKind encBits answer).length + 80)) ≤ _
    rw [hgate]
    omega
  have hqueryW : spaceW + (tapes - (kw + 1 + 1)) ≤ spaceW + tapes :=
    Nat.add_le_add_left (Nat.sub_le _ _) _
  have hqueryI : spaceI + (tapes - (ki + 1 + 1)) ≤ spaceI + tapes :=
    Nat.add_le_add_left (Nat.sub_le _ _) _
  have hqueryO : spaceO + (tapes - (ko + 1 + 1)) ≤ spaceO + tapes :=
    Nat.add_le_add_left (Nat.sub_le _ _) _
  let radiusW := replayWeightHeadBound gate oldWord newWord (spaceW + (tapes - (kw + 1 + 1)))
  have hW : radiusW ≤ 24 * digits + 12 * width + 60 + spaceW + tapes := by
    unfold radiusW replayWeightHeadBound
    rw [hframe]
    omega
  have hI : bounds.inspectionRadius ≤ 120 * digits + 12 * width + 276 + spaceW + spaceI +
      2 * tapes := by
    change replayInspectionHeadBound gate answer radiusW (spaceI + (tapes - (ki + 1 + 1))) ≤ _
    unfold replayInspectionHeadBound
    rw [hgate]
    omega
  have hO : bounds.caseRadius ≤ 149 * digits + 12 * width + 320 + spaceW + spaceI +
      spaceO + 3 * tapes := by
    change max (bounds.inspectionRadius + (28 * digits + 41))
      (max 1 (max bounds.inspectionRadius (delimit gate).length) +
        (spaceO + (tapes - (ko + 1 + 1)))) + (digits + 3) ≤ _
    rw [hframe]
    omega
  have hpop : bounds.popClock = 2 * digits + 3 := rfl
  have hcase : bounds.caseClock = 31 * digits + 47 + clockO := rfl
  have htapes : 3 * tapes ≤ tapes * (3 * span) := by
    have hspan : 3 ≤ 3 * span := by dsimp only [span]; omega
    simpa only [Nat.mul_comm 3 tapes] using Nat.mul_le_mul_left tapes hspan
  rw [he]
  constructor
  · unfold ReplayVisitBounds.clock
    dsimp only [span] at *
    omega
  · unfold ReplayVisitBounds.radius
    dsimp only [span] at *
    omega

open MultiTapeTM in
/-- A compiled visit realizes the online stack step for the actual gate kind. One clock
and one head bound cover the deterministic and nondeterministic cases. -/
private theorem compiledReplayVisit_correct {kw ki ko count : ℕ} {Qw Qi Qo : Type}
    (weightTM : MultiTapeTM (kw + 1) Bool Qw) (kindTM : MultiTapeTM (ki + 1) Bool Qi)
    (orTM : MultiTapeTM (ko + 1) Bool Qo)
    (C : LayeredSemiUnboundedCircuit (Fin count)) [DecidableRel C.orChild]
    (g : Fin count) (pending : List (Fin count)) (old next : ReplayWeightState)
    (clockW spaceW clockI spaceI clockO spaceO : ℕ)
    (hweight : ReplayBufferedQuery weightTM input
      (encPair encBits encBits (finWord g, encReplayWeightState old))
      (encReplayWeightState next) clockW spaceW)
    (hkind : ReplayBufferedQuery kindTM input (finWord g)
      (encGateKind encBits ((C.kind g).map fun child => (finWord child).reverse)) clockI spaceI)
    (hor : ∀ guess : List Bool, guess.length = count.size →
      ReplayBufferedQuery orTM input (encPair encBits encBits (finWord g, guess))
        (encOption encBits (C.replayOrFrame g guess)) clockO spaceO)
    (cfg : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit input)
    (ready : ReplayVisitReady (compiledReplayLayout kw ki ko) cfg (g :: pending) old)
    (hstate : cfg.tapes.state = some ()) :
    let layout := compiledReplayLayout kw ki ko
    let body := compiledReplayVisit weightTM kindTM orTM
    let entry := ⟨cfg.tapes.withState (some body.q₀), cfg.stack⟩
    let gate := finWord g
    let oldWord := encReplayWeightState old
    let newWord := encReplayWeightState next
    let answer := (C.kind g).map fun child => (finWord child).reverse
    let bounds := compiledReplayVisitBounds kw ki ko count gate oldWord newWord answer
      clockW spaceW clockI spaceI clockO spaceO
    body.HaltsWithin bounds.clock entry ∧
      (∀ trace out, body.runBranch entry trace = some out → ∀ i,
        |out.tapes.workTapePos i| ≤ (bounds.radius : ℤ)) ∧
      ReplayVisitCorrect layout body entry C g pending next := by
  intro layout body entry gate oldWord newWord answer bounds
  by_cases hk : C.kind g = .or
  · have hkind' : ReplayBufferedQuery kindTM input (finWord g)
        (encGateKind encBits .or) clockI spaceI := by
      rw [hk] at hkind
      exact hkind
    obtain ⟨hc, hp, e, he⟩ := compiledReplayVisit_or_runBranches weightTM kindTM orTM C g pending
      old next clockW spaceW clockI spaceI clockO spaceO hweight hkind' hor cfg ready hstate
    refine ⟨?_, ?_, ?_⟩
    · simpa only [bounds, compiledReplayVisitBounds, ReplayVisitBounds.clock, answer, hk,
        GateKind.map] using hc
    · simpa only [bounds, compiledReplayVisitBounds, ReplayVisitBounds.radius, answer, hk,
        GateKind.map] using hp
    · let target (child : {child : Fin count // C.orChild g child}) := child.val :: pending
      refine replayVisitCorrect_of_traceEquiv layout body entry C g pending next hc target
        ?_ ?_ ?_ e he
      · intro a b h
        exact Subtype.ext (List.cons.inj h).1
      · intro child
        exact ⟨some child.val, by simp [hk, replayGate, child.property, target]⟩
      · intro choice carried hs
        rw [hk] at hs
        cases choice with
        | none => simp [replayGate] at hs
        | some child =>
          by_cases h : C.orChild g child
          · exact ⟨⟨child, h⟩, by simpa [replayGate, h, target] using hs⟩
          · simp [replayGate, h] at hs
  · obtain ⟨hc, hp, hsingle⟩ := compiledReplayVisit_nonOr_runBranch weightTM kindTM orTM g
      pending (C.kind g) hk old next clockW spaceW clockI spaceI hweight hkind cfg ready hstate
    let width := bounds.scratchWidth
    let detReset := 1 + (layout.scratch.length * (4 * max width count.size + 5) + 2)
    have hwidth : max width count.size ≤ replayOrScratchWidth count width := by
      unfold replayOrScratchWidth
      exact max_le (by omega) (by omega)
    have hreset : detReset ≤ bounds.resetClock := by
      have hu : 4 * max width count.size + 5 ≤ 4 * replayOrScratchWidth count width + 5 := by
        omega
      have hm := Nat.mul_le_mul_left layout.scratch.length hu
      change 1 + (layout.scratch.length * (4 * max width count.size + 5) + 2) ≤
        2 * count.size + 1 +
          (layout.scratch.length * (4 * replayOrScratchWidth count width + 5) + 2)
      omega
    have hfuel : 2 * (count.size + 1) ≤ bounds.caseClock := by
      change _ ≤ 31 * count.size + 47 + clockO
      omega
    have hspace : bounds.inspectionRadius + 2 * (count.size + 1) ≤ bounds.caseRadius := by
      change _ ≤ max (bounds.inspectionRadius + (28 * count.size + 41)) _ + (count.size + 3)
      omega
    have ht : bounds.popClock + (bounds.preludeClock + (2 * (count.size + 1) + 1)) +
        detReset ≤ bounds.clock :=
      Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add_left
        (Nat.add_le_add_right hfuel 1) bounds.preludeClock) bounds.popClock) hreset
    have hr : max (1 + bounds.popClock) (bounds.inspectionRadius + 2 * (count.size + 1)) +
        detReset ≤ bounds.radius :=
      Nat.add_le_add (max_le_max le_rfl hspace) hreset
    exact ⟨hc.mono ht, fun trace out h i =>
      (hp trace out h i).trans (Int.ofNat_le.mpr hr),
      replayVisitCorrect_of_singleTrace layout body entry C g pending next hk hc hsingle⟩

/-- Continue depth-first replay while the pending stack is nonempty and the status tape
still records success. Rejection stops the loop even when frames remain on the stack. -/
private def replayLoopGuard (tapes : GateVisitTapes k) (_ : Option Bool)
    (work : Fin k → Option Bool) (top : Option Bool) : Bool :=
  (work tapes.status == some true) && top.isSome

private theorem replayLoopGuard_test_eq_true {State : Type} (tapes : GateVisitTapes k)
    (cfg : AuxPDA.Cfg k Bool Bool State input) :
    Loop.test (replayLoopGuard tapes) cfg = true ↔
      cfg.tapes.workTapeSymbols tapes.status = some true ∧ cfg.stack ≠ [] := by
  unfold Loop.test replayLoopGuard
  cases h : cfg.stack <;> simp [AuxPDA.Cfg.topSym, h]

/-- A replay loop with a verified per-visit clock is bounded by the total unfolding bound of its
initial pending stack. A successful visit must implement the online stack update and restore
the ready invariant. A rejecting visit needs no further stack invariant. -/
private theorem replayLoop_haltsWithin {State : Type} (body : CountingAuxPDA k Bool Bool State)
    (tapes : GateVisitTapes k) (C : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel C.orChild]
    (ready : AuxPDA.Cfg k Bool Bool State input → List (Fin N) → Prop)
    (hready : ∀ cfg pending, ready cfg pending →
      cfg.stack = pendingGateBits pending ∧ cfg.tapes.workTapeSymbols tapes.status = some true)
    (visitClock : ℕ)
    (hbody : ∀ cfg g pending, ready cfg (g :: pending) →
      body.HaltsWithin visitClock (Loop.enter body cfg))
    (hvisit : ∀ cfg g pending, ready cfg (g :: pending) → ∀ indices out,
      body.runBranch (Loop.enter body cfg) indices = some out → out.Halted →
        out.tapes.workTapeSymbols tapes.status ≠ some true ∨
          ∃ choice next, replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending =
            some next ∧ ready out next)
    (cfg : AuxPDA.Cfg k Bool Bool State input) (pending : List (Fin N))
    (hcfg : ready cfg pending) :
    (body.repeatWhile (replayLoopGuard tapes)).HaltsWithin
      (C.pendingVisitBound pending * (visitClock + 1) + 1) (Loop.check cfg) := by
  classical
  let recover := Function.invFun (pendingGateBits (N := N))
  let valid (c : AuxPDA.Cfg k Bool Bool State input) :=
    c.tapes.workTapeSymbols tapes.status ≠ some true ∨ ready c (recover c.stack)
  let rank (c : AuxPDA.Cfg k Bool Bool State input) :=
    if c.tapes.workTapeSymbols tapes.status = some true then
      C.pendingVisitBound (recover c.stack) else 0
  have hrecover (c) (stack) (hr : ready c stack) : recover c.stack = stack := by
    rw [(hready c stack hr).1]
    exact Function.leftInverse_invFun pendingGateBits_injective stack
  have hrank (c) (stack) (hr : ready c stack) : rank c = C.pendingVisitBound stack := by
    simp only [rank, (hready c stack hr).2, ite_true, hrecover c stack hr]
  have hnonempty (c) (hv : valid c) (ht : Loop.test (replayLoopGuard tapes) c = true) :
      ∃ g rest, ready c (g :: rest) := by
    obtain ⟨hf, hs⟩ := (replayLoopGuard_test_eq_true tapes c).mp ht
    rcases hv with he | hv
    · exact (he hf).elim
    · cases h : recover c.stack with
      | nil =>
        rw [h] at hv
        exact (hs (hready c [] hv).1).elim
      | cons g rest =>
        exact ⟨g, rest, h ▸ hv⟩
  have hin : valid cfg := Or.inr ((hrecover cfg pending hcfg).symm ▸ hcfg)
  suffices (body.repeatWhile (replayLoopGuard tapes)).HaltsWithin
      (rank cfg * (visitClock + 1) + 1) (Loop.check cfg) by
    simpa only [hrank cfg pending hcfg] using this
  apply Loop.haltsWithin_of_rank body (replayLoopGuard tapes) valid rank visitClock _ _ cfg hin
  · intro c hc ht
    obtain ⟨g, rest, hr⟩ := hnonempty c hc ht
    exact hbody c g rest hr
  · intro c hc ht indices out hrun hout
    obtain ⟨g, rest, hr⟩ := hnonempty c hc ht
    rw [hrank c (g :: rest) hr]
    rcases hvisit c g rest hr indices out hrun hout with stop | ⟨choice, next, hstep, hn⟩
    · refine ⟨Or.inl stop, ?_⟩
      simpa only [rank, stop, ite_false] using C.pendingVisitBound_pos_cons g rest
    · refine ⟨Or.inr ((hrecover out next hn).symm ▸ hn), ?_⟩
      rw [hrank out next hn]
      exact C.pendingVisitBound_lt_of_replayGate hstep

/-- A common symmetric work-head bound for the visits bounds the space of the whole replay.
A rejecting exit can leave pending frames because the flag closes the loop. -/
private theorem replayLoop_space_le {State : Type} (body : CountingAuxPDA k Bool Bool State)
    (tapes : GateVisitTapes k) (ready : AuxPDA.Cfg k Bool Bool State input → List (Fin N) → Prop)
    (radius : ℕ)
    (hready : ∀ cfg pending, ready cfg pending →
      cfg.stack = pendingGateBits pending ∧ cfg.tapes.workTapeSymbols tapes.status = some true)
    (hentry : ∀ cfg pending, ready cfg pending →
      ∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ))
    (hprefix : ∀ cfg g pending, ready cfg (g :: pending) → ∀ indices out,
      body.runBranch (Loop.enter body cfg) indices = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ))
    (hnext : ∀ cfg g pending, ready cfg (g :: pending) → ∀ indices out,
      body.runBranch (Loop.enter body cfg) indices = some out → out.Halted →
        out.tapes.workTapeSymbols tapes.status ≠ some true ∨ ∃ next, ready out next)
    (cfg : AuxPDA.Cfg k Bool Bool State input) (pending : List (Fin N)) (hcfg : ready cfg pending)
    (p : (body.repeatWhile (replayLoopGuard tapes)).toAuxPDA.RunPath input)
    (hhead : p.head = Loop.check cfg) : p.space ≤ k * (2 * radius + 1) := by
  let cells : Fin k → Finset ℤ := fun _ => Finset.Icc (-(radius : ℤ)) (radius : ℤ)
  let valid (c : AuxPDA.Cfg k Bool Bool State input) :=
    (∃ pending, ready c pending) ∨
      (c.tapes.workTapeSymbols tapes.status ≠ some true ∧
        ∀ i, |c.tapes.workTapePos i| ≤ (radius : ℤ))
  have hbound (c) (hv : valid c) : ∀ i, c.tapes.workTapePos i ∈ cells i := by
    intro i
    rcases hv with ⟨pending, hr⟩ | ⟨_, hr⟩
    · exact Finset.mem_Icc.mpr (abs_le.mp (hentry c pending hr i))
    · exact Finset.mem_Icc.mpr (abs_le.mp (hr i))
  have hactive (c) (hv : valid c) (ht : Loop.test (replayLoopGuard tapes) c = true) :
      ∃ g pending, ready c (g :: pending) := by
    obtain ⟨hflag, hstack⟩ := (replayLoopGuard_test_eq_true tapes c).mp ht
    rcases hv with ⟨pending, hr⟩ | ⟨hreject, _⟩
    · cases pending with
      | nil => exact (hstack (hready c [] hr).1).elim
      | cons g rest => exact ⟨g, rest, hr⟩
    · exact (hreject hflag).elim
  have hs := Loop.space_le_of_invariant body (replayLoopGuard tapes) valid cells hbound
    (fun c hv ht indices out hr i => by
      obtain ⟨g, rest, hg⟩ := hactive c hv ht
      exact Finset.mem_Icc.mpr (abs_le.mp (hprefix c g rest hg indices out hr i)))
    (fun c hv ht indices out hr hh => by
      obtain ⟨g, rest, hg⟩ := hactive c hv ht
      rcases hnext c g rest hg indices out hr hh with hn | hh'
      · exact Or.inr ⟨hn, hprefix c g rest hg indices out hr⟩
      · exact Or.inl hh')
    cfg (Or.inl ⟨pending, hcfg⟩) p hhead
  have hcard : (Finset.Icc (-(radius : ℤ)) (radius : ℤ)).card = 2 * radius + 1 := by
    rw [Int.card_Icc]
    omega
  simpa [cells, hcard, Nat.mul_comm] using hs

open MultiTapeTM in
/-- Read the little-endian total from the accumulator after skipping its framed seed.
Only the first `width` cells of the allocated word can contribute to the readout. -/
def replayReadTotal {State : Type} (layout : ReplayVisitLayout k) (width : ℕ)
    (cfg : AuxPDA.Cfg k Bool Bool State input) : ℕ :=
  ofBits (dropDelimited ((List.range width).filterMap fun (i : ℕ) =>
    cfg.tapes.workTapes layout.weight (i : ℤ)))

open MultiTapeTM in
private theorem replayReadTotal_of_weightWord {State : Type}
    (layout : ReplayVisitLayout k) (width : ℕ) (cfg : AuxPDA.Cfg k Bool Bool State input)
    (weight : ReplayWeightState)
    (ht : cfg.tapes.workTapes layout.weight = tapeOfList (encReplayWeightState weight))
    (hw : (encReplayWeightState weight).length ≤ width) :
    replayReadTotal layout width cfg = weight.total := by
  let bits := encReplayWeightState weight
  have hword : ((List.range width).filterMap fun (i : ℕ) => tapeOfList bits (i : ℤ)) = bits := by
    have hcell : (fun i : ℕ => tapeOfList bits (i : ℤ)) = fun i => bits[i]? :=
      funext fun i => tapeOfList_ofNat bits i
    rw [hcell, show width = bits.length + (width - bits.length) from (Nat.add_sub_of_le hw).symm,
      List.range_add, List.filterMap_append, List.filterMap_range_getElem?]
    have hblank : (((List.range (width - bits.length)).map (bits.length + ·)).filterMap
        fun i => bits[i]?) = [] := by
      apply List.filterMap_eq_nil_iff.mpr
      intro i hi
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
      exact List.getElem?_eq_none_iff.mpr (Nat.le_add_right _ _)
    rw [hblank, List.append_nil]
  rw [replayReadTotal, ht, hword]
  change ofBits (dropDelimited (delimit weight.seed ++ encNat weight.total)) = weight.total
  rw [dropDelimited_delimit_append, ofBits_encNat]

/-- A completed occurrence trace reports the total at a successful replay exit. -/
@[expose] def replayReports {State : Type} (layout : ReplayVisitLayout k) (width : ℕ)
    (machine : CountingAuxPDA k Bool Bool State) (start : AuxPDA.Cfg k Bool Bool State input)
    (target : ℕ) (indices : List ℕ) : Prop :=
  ∃ out, machine.runBranch start indices = some out ∧ out.Halted ∧
    out.tapes.workTapeSymbols layout.gate.status = some true ∧
    replayReadTotal layout width out = target

section ReplayTrace

variable {State : Type} {body : CountingAuxPDA k Bool Bool State} {tapes : GateVisitTapes k}
  {C : LayeredSemiUnboundedCircuit (Fin N)} [DecidableRel C.orChild] {w : Fin N → ℕ}
  {ready : AuxPDA.Cfg k Bool Bool State input → List (Fin N) → ℕ → Prop}

-- Record the exact splitting of a successful native loop trace into the online visits.
private inductive NativeReplayTrace (body : CountingAuxPDA k Bool Bool State)
    (C : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel C.orChild] (w : Fin N → ℕ)
    (ready : AuxPDA.Cfg k Bool Bool State input → List (Fin N) → ℕ → Prop) :
    AuxPDA.Cfg k Bool Bool State input → List (Fin N) → ℕ → List (Option (Fin N)) → List ℕ →
      AuxPDA.Cfg k Bool Bool State input → ℕ → Prop
  | done {cfg weight} (h : ready cfg [] weight) :
      NativeReplayTrace body C w ready cfg [] weight [] [0] cfg weight
  | visit {cfg mid final g pending next weight total choice rest before after}
      (h : ready cfg (g :: pending) weight)
      (hstep : replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending = some next)
      (hrun : body.runBranch (Loop.enter body cfg) before = some mid) (hh : mid.Halted)
      (tail : NativeReplayTrace body C w ready mid next (weight + w g) rest after final total) :
      NativeReplayTrace body C w ready cfg (g :: pending) weight (choice :: rest)
        (0 :: (before ++ after)) final total

private theorem NativeReplayTrace.of_online
    (hvisit : ∀ cfg g pending weight choice next, ready cfg (g :: pending) weight →
      replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending = some next →
        ∃ indices out, body.runBranch (Loop.enter body cfg) indices = some out ∧
          out.Halted ∧ ready out next (weight + w g))
    {cfg pending visits fuel weight total} (hcfg : ready cfg pending weight)
    (htrace : C.replayOnlineFrom w fuel pending visits weight = some total) :
    ∃ indices final, NativeReplayTrace body C w ready cfg pending weight visits indices
      final total := by
  have hdone (budget c choices value) (hc : ready c [] value)
      (ht : C.replayOnlineFrom w budget [] choices value = some total) :
      ∃ indices final, NativeReplayTrace body C w ready c [] value choices indices final total := by
    cases choices with
    | nil =>
      have he : value = total := by cases budget <;> simpa [replayOnlineFrom] using ht
      subst total
      exact ⟨[0], c, .done hc⟩
    | cons choice rest => cases budget <;> simp [replayOnlineFrom] at ht
  induction fuel generalizing cfg pending visits weight with
  | zero =>
    cases pending with
    | nil => exact hdone 0 cfg visits weight hcfg htrace
    | cons g rest => cases visits <;> simp [replayOnlineFrom] at htrace
  | succ fuel ih =>
    cases pending with
    | nil => exact hdone _ cfg visits weight hcfg htrace
    | cons g pending =>
      obtain ⟨choice, rest, next, rfl, hstep, htail⟩ := replayOnlineFrom_cons_some w htrace
      obtain ⟨before, mid, hr, hh, hmid⟩ := hvisit cfg g pending weight choice next hcfg hstep
      obtain ⟨after, final, h⟩ := ih hmid htail
      exact ⟨0 :: (before ++ after), final, .visit hcfg hstep hr hh h⟩

private theorem NativeReplayTrace.runBranch
    (hready : ∀ cfg pending weight, ready cfg pending weight →
      cfg.stack = pendingGateBits pending ∧ cfg.tapes.workTapeSymbols tapes.status = some true)
    {cfg pending weight visits indices final total}
    (h : NativeReplayTrace body C w ready cfg pending weight visits indices final total) :
    (body.repeatWhile (replayLoopGuard tapes)).runBranch (Loop.check cfg) indices =
      some (Loop.finish final) ∧ ready final [] total := by
  induction h with
  | @done cfg weight h =>
    have hs : Loop.test (replayLoopGuard tapes) cfg = false := Bool.eq_false_iff.mpr fun ht =>
      ((replayLoopGuard_test_eq_true tapes cfg).mp ht).2 (hready cfg [] weight h).1
    exact ⟨Loop.runBranch_done body (replayLoopGuard tapes) cfg hs, h⟩
  | @visit cfg mid final g pending next weight total choice rest before after h _ hr hh _ ih =>
    obtain ⟨hs, hf⟩ := hready cfg (g :: pending) weight h
    have hg : Loop.test (replayLoopGuard tapes) cfg = true :=
      (replayLoopGuard_test_eq_true tapes cfg).mpr ⟨hf, by simp [hs]⟩
    exact ⟨(Loop.runBranch_iteration body (replayLoopGuard tapes) hg hr hh after).trans ih.1,
      ih.2⟩

private theorem NativeReplayTrace.of_success
    (hready : ∀ cfg pending weight, ready cfg pending weight →
      cfg.stack = pendingGateBits pending ∧ cfg.tapes.workTapeSymbols tapes.status = some true)
    (hsound : ∀ cfg g pending weight, ready cfg (g :: pending) weight → ∀ indices out,
      body.runBranch (Loop.enter body cfg) indices = some out → out.Halted →
      out.tapes.workTapeSymbols tapes.status = some true →
        ∃ choice next, replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending =
          some next ∧ ready out next (weight + w g))
    {cfg pending weight indices out} (hcfg : ready cfg pending weight)
    (hr : (body.repeatWhile (replayLoopGuard tapes)).runBranch (Loop.check cfg) indices = some out)
    (hh : out.Halted) (hflag : out.tapes.workTapeSymbols tapes.status = some true) :
    ∃ visits final total, NativeReplayTrace body C w ready cfg pending weight visits indices
      final total ∧ Loop.finish final = out := by
  generalize hn : indices.length = n
  induction n using Nat.strong_induction_on generalizing cfg pending weight indices with
  | ind n ih =>
    cases pending with
    | nil =>
      have hs : Loop.test (replayLoopGuard tapes) cfg = false := Bool.eq_false_iff.mpr fun ht =>
        ((replayLoopGuard_test_eq_true tapes cfg).mp ht).2 (hready cfg [] weight hcfg).1
      obtain ⟨rfl, hf⟩ := (Loop.runBranch_eq_some_iff_of_test_false body (replayLoopGuard tapes)
        cfg out hh indices hs).mp hr
      exact ⟨[], cfg, weight, .done hcfg, hf.symm⟩
    | cons g pending =>
      obtain ⟨hs, hf⟩ := hready cfg (g :: pending) weight hcfg
      have ht : Loop.test (replayLoopGuard tapes) cfg = true :=
        (replayLoopGuard_test_eq_true tapes cfg).mpr ⟨hf, by simp [hs]⟩
      obtain ⟨before, ⟨mid, after, rfl, hfirst, hhalt, hrest⟩, _⟩ :=
        (Loop.runBranch_eq_some_iff_of_test_true body (replayLoopGuard tapes)
          cfg out hh indices ht).mp hr
      have hm : mid.tapes.workTapeSymbols tapes.status = some true := by
        by_contra hbad
        have hf : Loop.test (replayLoopGuard tapes) mid = false := Bool.eq_false_iff.mpr fun ht =>
          hbad ((replayLoopGuard_test_eq_true tapes mid).mp ht).1
        obtain ⟨_, he⟩ := (Loop.runBranch_eq_some_iff_of_test_false body (replayLoopGuard tapes)
          mid out hh after hf).mp hrest
        rw [he] at hflag
        exact hbad hflag
      obtain ⟨choice, next, hstep, hnext⟩ := hsound cfg g pending weight hcfg before mid
        hfirst hhalt hm
      have hlt : after.length < n := by
        simp only [List.length_cons, List.length_append] at hn
        omega
      obtain ⟨visits, final, total, htail, he⟩ := ih after.length hlt hnext hrest rfl
      exact ⟨choice :: visits, final, total, .visit hcfg hstep hfirst hhalt htail, he⟩

private theorem NativeReplayTrace.online {cfg pending weight visits indices final total}
    (h : NativeReplayTrace body C w ready cfg pending weight visits indices final total)
    {fuel : ℕ} (hbound : C.pendingVisitBound pending ≤ fuel) :
    C.replayOnlineFrom w fuel pending visits weight = some total := by
  induction h generalizing fuel with
  | done => cases fuel <;> rfl
  | @visit cfg mid final g pending next weight total choice rest before after _ hstep _ _ _ ih =>
    cases fuel with
    | zero => exact ((C.pendingVisitBound_pos_cons g pending).not_ge hbound).elim
    | succ fuel =>
      simp only [replayOnlineFrom, hstep]
      exact ih (Nat.lt_succ_iff.mp ((C.pendingVisitBound_lt_of_replayGate hstep).trans_le hbound))

private theorem NativeReplayTrace.trace_eq
    (hunique : ∀ cfg g pending weight choice next, ready cfg (g :: pending) weight →
      replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending = some next →
      ∀ before other mid mid',
        body.runBranch (Loop.enter body cfg) before = some mid → mid.Halted →
        ready mid next (weight + w g) →
        body.runBranch (Loop.enter body cfg) other = some mid' → mid'.Halted →
        ready mid' next (weight + w g) → other = before)
    {cfg pending weight visits indices other final final' total total'}
    (h : NativeReplayTrace body C w ready cfg pending weight visits indices final total)
    (h' : NativeReplayTrace body C w ready cfg pending weight visits other final' total') :
    other = indices := by
  have beginReady {cfg pending weight visits indices final total}
      (h : NativeReplayTrace body C w ready cfg pending weight visits indices final total) :
      ready cfg pending weight := by cases h <;> assumption
  induction h generalizing other final' total' with
  | done => cases h'; rfl
  | @visit cfg mid final g pending next weight total choice rest before after hc hs hr hh tail ih =>
    cases h' with
    | @visit _ mid' _ _ _ next' _ _ _ _ before' after' _ hs' hr' hh' tail' =>
      have he := Option.some.inj (hs'.symm.trans hs)
      subst next'
      have ht := hunique cfg g pending weight choice next hc hs before before' mid mid'
        hr hh (beginReady tail) hr' hh' (beginReady tail')
      subst before'
      have hm := Option.some.inj (hr'.symm.trans hr)
      subst mid'
      rw [ih tail']

end ReplayTrace

/-- Lift a successful online proof-tree replay to a native loop trace. The per-visit certificate
accounts for the stack update and addition of the gate weight to the live total. -/
private theorem replayLoop_runBranch_of_online {State : Type}
    (body : CountingAuxPDA k Bool Bool State) (tapes : GateVisitTapes k)
    (C : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel C.orChild] (w : Fin N → ℕ)
    (ready : AuxPDA.Cfg k Bool Bool State input → List (Fin N) → ℕ → Prop)
    (hready : ∀ cfg pending weight, ready cfg pending weight →
      cfg.stack = pendingGateBits pending ∧ cfg.tapes.workTapeSymbols tapes.status = some true)
    (hvisit : ∀ cfg g pending weight choice next, ready cfg (g :: pending) weight →
      replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending = some next →
        ∃ indices out, body.runBranch (Loop.enter body cfg) indices = some out ∧
          out.Halted ∧ ready out next (weight + w g))
    {cfg : AuxPDA.Cfg k Bool Bool State input} {pending : List (Fin N)}
    {visits : List (Option (Fin N))} {fuel weight total : ℕ}
    (hcfg : ready cfg pending weight)
    (htrace : C.replayOnlineFrom w fuel pending visits weight = some total) :
    ∃ indices final, (body.repeatWhile (replayLoopGuard tapes)).runBranch
      (Loop.check cfg) indices = some (Loop.finish final) ∧ ready final [] total := by
  obtain ⟨indices, final, h⟩ := NativeReplayTrace.of_online hvisit hcfg htrace
  exact ⟨indices, final, h.runBranch hready⟩

/-- If a weight has just one online transcript, a replay loop with sound and complete
per-visit certificates has just one successful native trace returning that weight.
Each legal visit must have a unique native trace for its stack update, and the terminal
readout must agree with the accumulated weight in the ready invariant. -/
private theorem replayLoop_existsUnique_at_weight {State : Type}
    (body : CountingAuxPDA k Bool Bool State) (tapes : GateVisitTapes k)
    (C : LayeredSemiUnboundedCircuit (Fin N)) [DecidableRel C.orChild] (w : Fin N → ℕ)
    (ready : AuxPDA.Cfg k Bool Bool State input → List (Fin N) → ℕ → Prop)
    (readTotal : AuxPDA.Cfg k Bool Bool (Option State) input → ℕ)
    (hready : ∀ cfg pending weight, ready cfg pending weight →
      cfg.stack = pendingGateBits pending ∧ cfg.tapes.workTapeSymbols tapes.status = some true)
    (hread : ∀ cfg weight, ready cfg [] weight → readTotal (Loop.finish cfg) = weight)
    (hvisit : ∀ cfg g pending weight choice next, ready cfg (g :: pending) weight →
      replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending = some next →
        ∃ indices out, body.runBranch (Loop.enter body cfg) indices = some out ∧
          out.Halted ∧ ready out next (weight + w g))
    (hsound : ∀ cfg g pending weight, ready cfg (g :: pending) weight → ∀ indices out,
      body.runBranch (Loop.enter body cfg) indices = some out → out.Halted →
      out.tapes.workTapeSymbols tapes.status = some true →
        ∃ choice next, replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending =
          some next ∧ ready out next (weight + w g))
    (hunique : ∀ cfg g pending weight choice next, ready cfg (g :: pending) weight →
      replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice pending = some next →
      ∀ before other mid mid',
        body.runBranch (Loop.enter body cfg) before = some mid → mid.Halted →
        ready mid next (weight + w g) →
        body.runBranch (Loop.enter body cfg) other = some mid' → mid'.Halted →
        ready mid' next (weight + w g) → other = before)
    {cfg : AuxPDA.Cfg k Bool Bool State input} {pending : List (Fin N)} {weight target : ℕ}
    (hcfg : ready cfg pending weight)
    (hOnline : ∃! visits, C.replayOnlineFrom w (C.pendingVisitBound pending)
      pending visits weight = some target) :
    ∃! indices, ∃ out, (body.repeatWhile (replayLoopGuard tapes)).runBranch (Loop.check cfg)
        indices = some out ∧ out.Halted ∧ out.tapes.workTapeSymbols tapes.status = some true ∧
        readTotal out = target := by
  obtain ⟨visits, hv, huniqOnline⟩ := hOnline
  obtain ⟨indices, final, htrace⟩ := NativeReplayTrace.of_online hvisit hcfg hv
  obtain ⟨hr, hf⟩ := htrace.runBranch hready
  refine ⟨indices, ⟨Loop.finish final, hr, rfl, (hready final [] target hf).2,
    hread final target hf⟩, ?_⟩
  rintro other ⟨out, hrun, hh, hflag, htotal⟩
  obtain ⟨visits', final', total', htrace', he⟩ :=
    NativeReplayTrace.of_success hready hsound hcfg hrun hh hflag
  have hweight := hread final' total' (htrace'.runBranch hready).2
  rw [he, htotal] at hweight
  have honline := htrace'.online le_rfl
  rw [← hweight] at honline
  have hsame := huniqOnline visits' honline
  subst visits'
  exact htrace.trace_eq hunique htrace'

open MultiTapeTM in
/-- The native loop preserves the replay potential, runs within the common visit bounds,
and realizes the proof-tree weights from a single root. A unique minimum-weight tree
gives a unique successful native trace at its weight. -/
private theorem compiledReplayLoop_correct {kw ki ko count : ℕ} {Qw Qi Qo : Type}
    (weightTM : MultiTapeTM (kw + 1) Bool Qw) (kindTM : MultiTapeTM (ki + 1) Bool Qi)
    (orTM : MultiTapeTM (ko + 1) Bool Qo)
    (C : LayeredSemiUnboundedCircuit (Fin count)) [DecidableRel C.orChild]
    (seed : List Bool) (w : Fin count → ℕ) (weightBound potential width : ℕ)
    (hweightBound : ∀ g, w g ≤ weightBound)
    (hwidth : ∀ n ≤ potential, (encReplayWeightState ⟨seed, n⟩).length ≤ width)
    (clockW spaceW clockI spaceI clockO spaceO : ℕ)
    (hweight : ∀ g n, n ≤ potential → n + w g ≤ potential →
      ReplayBufferedQuery weightTM input
        (encPair encBits encBits (finWord g, encReplayWeightState ⟨seed, n⟩))
        (encReplayWeightState ⟨seed, n + w g⟩) clockW spaceW)
    (hkind : ∀ g, ReplayBufferedQuery kindTM input (finWord g)
      (encGateKind encBits ((C.kind g).map fun child => (finWord child).reverse)) clockI spaceI)
    (hor : ∀ g (guess : List Bool), guess.length = count.size →
      ReplayBufferedQuery orTM input (encPair encBits encBits (finWord g, guess))
        (encOption encBits (C.replayOrFrame g guess)) clockO spaceO)
    (cfg : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit input)
    (pending : List (Fin count)) (initialWeight : ℕ)
    (hcfg : ReplayVisitReady (compiledReplayLayout kw ki ko) cfg pending ⟨seed, initialWeight⟩)
    (hpotential : initialWeight + C.pendingVisitBound pending * weightBound ≤ potential) :
    let layout := compiledReplayLayout kw ki ko
    let body := compiledReplayVisit weightTM kindTM orTM
    let start := ⟨cfg.tapes.withState (some body.q₀), cfg.stack⟩
    let loop := body.repeatWhile (replayLoopGuard layout.gate)
    let overhead := replayVisitOverhead kw ki ko count width
    let visitClock := clockW + clockI + clockO + overhead
    let radius := spaceW + spaceI + spaceO + overhead + 1
    let clock := C.pendingVisitBound pending * (visitClock + 1) + 1
    let success := replayReports layout width loop (Loop.check start)
    loop.HaltsWithin clock (Loop.check start) ∧
      (∀ p : loop.toAuxPDA.RunPath input, p.head = Loop.check start →
        p.space ≤ replayWorkTapes kw ki ko * (2 * radius + 1)) ∧
      (∀ indices out, loop.runBranch (Loop.check start) indices = some out → out.Halted →
        out.tapes.workTapeSymbols layout.gate.status = some true →
        ReplayVisitReady layout out ([] : List (Fin count))
          ⟨seed, replayReadTotal layout width out⟩ ∧
          replayReadTotal layout width out ≤ potential) ∧
      (∀ root, pending = [root] → initialWeight = 0 → ∀ target,
        (∃ p : ProofTree C root, p.weight w = target) ↔ ∃ indices, success target indices) ∧
      (∀ root, pending = [root] → initialWeight = 0 → ∀ p : ProofTree C root,
        IsMinOn (ProofTree.weight w) Set.univ p →
        (∀ q : ProofTree C root, IsMinOn (ProofTree.weight w) Set.univ q → q = p) →
        ∃! indices, success (p.weight w) indices) := by
  intro layout body start loop overhead visitClock radius clock success
  let online (target : ℕ) (visits : List (Option (Fin count))) :=
    C.replayOnlineFrom w (C.pendingVisitBound pending) pending visits initialWeight = some target
  let ready := (fun {S : Type} (_ : CountingAuxPDA (replayWorkTapes kw ki ko) Bool Bool S) =>
    fun (c : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool S input) p n =>
      ReplayVisitReady layout c p ⟨seed, n⟩ ∧
        n + C.pendingVisitBound p * weightBound ≤ potential) body
  let stateReady c p := ∃ n, ready c p n
  have hstart : ready start pending initialWeight := ⟨hcfg.withState _, hpotential⟩
  have hradius : 1 ≤ radius := Nat.le_add_left 1 _
  have hready c p n (h : ready c p n) :=
    And.intro h.1.stack_eq h.1.success
  have hread c n (h : ready c [] n) : replayReadTotal layout width (Loop.finish c) = n :=
    replayReadTotal_of_weightWord layout width (Loop.finish c) ⟨seed, n⟩ h.1.weight_word
      (hwidth n (by have := h.2; omega))
  have hvisit c g p n (h : ready c (g :: p) n) :
      body.HaltsWithin visitClock (Loop.enter body c) ∧
      (∀ indices out, body.runBranch (Loop.enter body c) indices = some out → ∀ i,
        |out.tapes.workTapePos i| ≤ (radius : ℤ)) ∧
      ReplayVisitCorrect layout body (Loop.enter body c) C g p ⟨seed, n + w g⟩ := by
    let unit : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit input :=
      ⟨c.tapes.withState (some ()), c.stack⟩
    have hunit : ReplayVisitReady layout unit (g :: p) ⟨seed, n⟩ := h.1.withState _
    have hn : n ≤ potential := by have := h.2; omega
    have hw : n + w g ≤ potential := by
      have hpositive := C.pendingVisitBound_pos_cons g p
      have hcost := Nat.mul_le_mul_right weightBound (show 1 ≤ C.pendingVisitBound (g :: p)
        from hpositive)
      rw [Nat.one_mul] at hcost
      have := hweightBound g
      have := h.2
      omega
    obtain ⟨ht, hp, hc⟩ := compiledReplayVisit_correct weightTM kindTM orTM C g p
      ⟨seed, n⟩ ⟨seed, n + w g⟩ clockW spaceW clockI spaceI clockO spaceO
      (hweight g n hn hw) (hkind g) (hor g) unit hunit rfl
    obtain ⟨hclock, hspace⟩ := compiledReplayVisitBounds_le (kw := kw) (ki := ki) (ko := ko)
      g (C.kind g) _ _ (hwidth n hn) (hwidth (n + w g) hw)
      clockW spaceW clockI spaceI clockO spaceO
    exact ⟨ht.mono hclock, fun indices out hr i =>
      (hp indices out hr i).trans (Int.ofNat_le.mpr (hspace.trans (Nat.le_succ _))), hc⟩
  have hnext g p n (h : n + C.pendingVisitBound (g :: p) * weightBound ≤ potential)
      choice next
      (hstep : replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice p = some next) :
      n + w g + C.pendingVisitBound next * weightBound ≤ potential :=
    (C.replayWeightPotential_le_of_replayGate hstep n (w g) weightBound (hweightBound g)).trans h
  have hsound c g p n (h : ready c (g :: p) n) indices out
      (hr : body.runBranch (Loop.enter body c) indices = some out) (hh : out.Halted)
      (hf : out.tapes.workTapeSymbols layout.gate.status = some true) :
      ∃ choice next, replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice p =
        some next ∧ ready out next (n + w g) := by
    obtain ⟨choice, next, hs, hv⟩ := (hvisit c g p n h).2.2.sound indices out hr hh hf
    exact ⟨choice, next, hs, hv, hnext g p n h.2 choice next hs⟩
  have hcomplete c g p n choice next (h : ready c (g :: p) n)
      (hs : replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice p = some next) :
      ∃! indices, ∃ out, body.runBranch (Loop.enter body c) indices = some out ∧
        out.Halted ∧ ready out next (n + w g) := by
    obtain ⟨indices, ⟨out, hr, hh, hv⟩, hu⟩ := (hvisit c g p n h).2.2.complete choice next hs
    refine ⟨indices, ⟨out, hr, hh, hv, hnext g p n h.2 choice next hs⟩, ?_⟩
    rintro other ⟨endCfg, hrun, hhalt, hvalid⟩
    exact hu other ⟨endCfg, hrun, hhalt, hvalid.1⟩
  have hfull c g p n choice next (h : ready c (g :: p) n)
      (hs : replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice p = some next) :=
    (hcomplete c g p n choice next h hs).exists
  have huniq c g p n choice next (h : ready c (g :: p) n)
      (hs : replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice p = some next)
      before other mid mid'
      (hb : body.runBranch (Loop.enter body c) before = some mid) (hh : mid.Halted)
      (hm : ready mid next (n + w g))
      (ho : body.runBranch (Loop.enter body c) other = some mid') (hh' : mid'.Halted)
      (hm' : ready mid' next (n + w g)) :=
    (hcomplete c g p n choice next h hs).unique ⟨mid', ho, hh', hm'⟩ ⟨mid, hb, hh, hm⟩
  have hstate c p (h : stateReady c p) :
      c.stack = pendingGateBits p ∧ c.tapes.workTapeSymbols layout.gate.status = some true := by
    obtain ⟨n, hn⟩ := h
    exact hready c p n hn
  have hstateStep c g p (h : stateReady c (g :: p)) indices out
      (hr : body.runBranch (Loop.enter body c) indices = some out) (hh : out.Halted) :
      out.tapes.workTapeSymbols layout.gate.status ≠ some true ∨
        ∃ choice next, replayGate (C.kind g) (fun c => decide (C.orChild g c)) choice p =
          some next ∧ stateReady out next := by
    by_cases hf : out.tapes.workTapeSymbols layout.gate.status = some true
    · obtain ⟨n, hn⟩ := h
      obtain ⟨choice, next, hs, hv⟩ := hsound c g p n hn indices out hr hh hf
      exact Or.inr ⟨choice, next, hs, n + w g, hv⟩
    · exact Or.inl hf
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact replayLoop_haltsWithin body layout.gate C stateReady hstate visitClock
      (fun c g p ⟨n, hn⟩ => (hvisit c g p n hn).1) hstateStep start pending
      ⟨initialWeight, hstart⟩
  · intro path hhead
    apply replayLoop_space_le body layout.gate stateReady radius hstate _ _ _ start pending
      ⟨initialWeight, hstart⟩ path hhead
    · intro c p ⟨n, hn⟩ i
      exact (compiledReplayLayout_ready_head_bound hn.1 i).trans (Int.ofNat_le.mpr hradius)
    · intro c g p ⟨n, hn⟩ indices out hr i
      exact (hvisit c g p n hn).2.1 indices out hr i
    · intro c g p h indices out hr hh
      rcases hstateStep c g p h indices out hr hh with he | ⟨_, next, _, hv⟩
      · exact Or.inl he
      · exact Or.inr ⟨next, hv⟩
  · intro indices out hr hh hf
    obtain ⟨visits, final, total, htrace, he⟩ :=
      NativeReplayTrace.of_success hready hsound hstart hr hh hf
    have hfinal := (htrace.runBranch hready).2
    have htotal := hread final total hfinal
    rw [← he, htotal]
    exact ⟨hfinal.1.withState _, (Nat.le_add_right _ _).trans hfinal.2⟩
  · intro root hroot hzero target
    have hproof : (∃ visits, online target visits) ↔
        ∃ p : ProofTree C root, p.weight w = target := by
      simpa only [online, hroot, hzero] using C.exists_replayOnlineFrom_singleton_iff w root target
    refine hproof.symm.trans ?_
    constructor
    · rintro ⟨visits, hv⟩
      obtain ⟨indices, final, hr, hf⟩ := replayLoop_runBranch_of_online
        body layout.gate C w ready hready hfull hstart hv
      exact ⟨indices, Loop.finish final, hr, rfl, (hready final [] target hf).2,
        hread final target hf⟩
    · rintro ⟨indices, out, hr, hh, hf, ht⟩
      obtain ⟨visits, final, total, htrace, he⟩ :=
        NativeReplayTrace.of_success hready hsound hstart hr hh hf
      have htotal := hread final total (htrace.runBranch hready).2
      rw [he, ht] at htotal
      exact ⟨visits, htotal ▸ htrace.online le_rfl⟩
  · intro root hroot hzero p hp hu
    have hOnline : ∃! visits, online (p.weight w) visits := by
      simpa only [online, hroot, hzero] using p.existsUnique_online_min w hp hu
    exact replayLoop_existsUnique_at_weight body layout.gate C w ready
      (replayReadTotal layout width) hready hread hfull hsound huniq hstart hOnline

open MultiTapeTM in
/-- Push the root from its prepared word before replay. This deterministic prefix preserves
each successful trace of the loop and adds only the cost of pushing and rewinding the word. -/
private theorem startReplayStack_seq_correct {State : Type}
    (layout : ReplayVisitLayout k) (width : ℕ)
    (loop : CountingAuxPDA k Bool Bool State)
    (cfg : AuxPDA.Cfg k Bool Bool Unit input) (root : Fin N) (weight : ReplayWeightState)
    (ready : ReplayVisitReady layout cfg ([] : List (Fin N)) weight)
    (hstate : cfg.tapes.state = some ())
    (hframe : cfg.tapes.workTapes layout.gate.frame = tapeOfList (finWord root).reverse)
    (hentry : ∀ i, |cfg.tapes.workTapePos i| ≤ 1)
    (clock space potential : ℕ) :
    let prep := startReplayStack layout.gate.frame
    let first := Sequential.left (rewindAuxWorkWord layout.gate.frame) cfg
    let middle : AuxPDA.Cfg k Bool Bool (Unit ⊕ RewindWorkState) input :=
      ⟨cfg.tapes.withState none, pendingGateBits [root]⟩
    let loopEntry := Sequential.start loop middle
    let prepClock := 2 * N.size + 3
    let whole := prep.seq loop
    let start := Sequential.left loop first
    loop.HaltsWithin clock loopEntry →
    (∀ p : loop.toAuxPDA.RunPath input, p.head = loopEntry → p.space ≤ space) →
    (∀ indices out, loop.runBranch loopEntry indices = some out → out.Halted →
        out.tapes.workTapeSymbols layout.gate.status = some true →
        ReplayVisitReady layout out ([] : List (Fin N))
          ⟨weight.seed, replayReadTotal layout width out⟩ ∧
          replayReadTotal layout width out ≤ potential) →
    ∃ before, whole.HaltsWithin (prepClock + clock) start ∧
      (∀ p : whole.toAuxPDA.RunPath input, p.head = start →
        p.space ≤ k * (2 * max (1 + prepClock) (1 + space) + 1)) ∧
      (∀ indices out, whole.runBranch start indices = some out → out.Halted →
        out.tapes.workTapeSymbols layout.gate.status = some true →
        ReplayVisitReady layout out ([] : List (Fin N))
          ⟨weight.seed, replayReadTotal layout width out⟩ ∧
          replayReadTotal layout width out ≤ potential) ∧
      ∀ target indices, replayReports layout width whole start target indices ↔
        ∃ after, indices = before ++ after ∧ replayReports layout width loop loopEntry target after
    := by
  intro prep first middle loopEntry prepClock whole start hclock hspace hready
  obtain ⟨hc, ⟨before, hrun, hu⟩, _⟩ :=
    startReplayStack_runBranch layout cfg root weight ready hstate hframe
  change prep.runBranch first before = some middle at hrun
  change prep.HaltsWithin prepClock first at hc
  have hhalt : middle.Halted := rfl
  have hdet := startReplayStack_actions_length_le_one (input := input) layout.gate.frame
  have hprefix indices out (hr : prep.runBranch first indices = some out) (hh : out.Halted) :
      indices = before ∧ out = middle := by
    have he := runBranch_unique_of_actions_length_le_one prep hdet hr hrun hh hhalt
    exact ⟨he, Option.some.inj ((he ▸ hr).symm.trans hrun)⟩
  have hloopPos indices out (hr : loop.runBranch loopEntry indices = some out) (i : Fin k) :
      |out.tapes.workTapePos i| ≤ ((1 + space : ℕ) : ℤ) := by
    have hmove := loop.abs_workTapePos_sub_le_of_space_le hspace hr i
    have htriangle := abs_add_le (out.tapes.workTapePos i - loopEntry.tapes.workTapePos i)
      (loopEntry.tapes.workTapePos i)
    rw [sub_add_cancel] at htriangle
    have hstart : |loopEntry.tapes.workTapePos i| ≤ 1 := hentry i
    push_cast
    omega
  let radius := max (1 + prepClock) (1 + space)
  have hsplit indices out (hr : whole.runBranch start indices = some out) (hh : out.Halted) :
      ∃ after final, indices = before ++ after ∧ loop.runBranch loopEntry after = some final ∧
        final.Halted ∧ Sequential.right final = out := by
    let final : AuxPDA.Cfg k Bool Bool State input := ⟨out.tapes.withState none, out.stack⟩
    have he : Sequential.right (First := Unit ⊕ RewindWorkState) final = out := by
      have hs : out.tapes.state = none := hh
      exact AuxPDA.Cfg.ext (Cfg.ext hs.symm rfl rfl rfl rfl) rfl
    rw [← he] at hr
    obtain ⟨after, heq, hs⟩ :=
      (Sequential.runBranch_eq_some_iff_after_deterministic_first prep loop hdet
        hrun hhalt final rfl indices).mp hr
    exact ⟨after, final, heq, hs, rfl, he⟩
  refine ⟨before, ?_, ?_, ?_, ?_⟩
  · apply Sequential.haltsWithin_left prep loop hc
    intro indices out hr hh
    rw [(hprefix indices out hr hh).2]
    exact hclock
  · intro path hhead
    apply whole.space_le_of_runBranch_headRadius path (fun _ => 0) radius
    intro indices out hr i
    rw [hhead] at hr
    simpa only [sub_zero] using
      Sequential.abs_workTapePos_le_of_deterministic_first prep loop hdet hrun hhalt
        (hc.length_le hrun) hentry hloopPos hr i
  · intro indices out hr hh hf
    obtain ⟨after, final, _, hrun, hhalt, rfl⟩ := hsplit indices out hr hh
    have h := hready after final hrun hhalt hf
    exact ⟨h.1.withState _, h.2⟩
  · intro target indices
    constructor
    · rintro ⟨out, hr, hh, hflag, htotal⟩
      obtain ⟨after, final, heq, hrun, hhalt, rfl⟩ := hsplit indices out hr hh
      exact ⟨after, heq, final, hrun, hhalt, hflag, htotal⟩
    · rintro ⟨after, rfl, final, hr, hh, hf, ht⟩
      refine ⟨Sequential.right final, Sequential.runBranch_append prep loop hrun hhalt hr,
        ?_, hf, ht⟩
      change (Sequential.right (First := Unit ⊕ RewindWorkState) final).tapes.state = none
      simp only [Sequential.right, Cfg.mapState, show final.tapes.state = none from hh,
        Option.map_none]

open AuxPDA AuxPDACompiler MultiTapeTM MultiTapeTM.ComputableInSpace in
/-- Concrete callbacks for the controller that embeds and reuses the replay machinery. -/
private theorem exists_compiledReplayComponents {A : Type} {encA : A ↪ List Bool}
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (spaceWindow timeFactor timeDegree : ℕ) :
    let n (a : A) := (encA a).length
    let s (n : ℕ) := spaceWindow * (n.log2 + 1)
    let t (n : ℕ) := timeFactor * (n + 1) ^ timeDegree
    let count (n : ℕ) := compiledGateCount mStack mState k n (s n) (t n)
    let C (a : A) := compileAuxPDA M eStack eState (encA a) (s (n a)) (t (n a))
    let depth := depthConstant timeFactor timeDegree
    let visits (n : ℕ) := (2 * (count n + 1)) ^ (2 * depth + 2)
    let weightBound (n : ℕ) := generatedGateWeightBound (count n) (depth * ((count n).log2 + 1))
    let potential (n : ℕ) := visits n * weightBound n
    let width (n : ℕ) := replayWeightWordWidth (count n) (potential n)
    ∃ (kw ki ko : ℕ) (Qw Qi Qo : Type) (_ : Finite Qw) (_ : Finite Qi) (_ : Finite Qo)
      (weightTM : MultiTapeTM (kw + 1) Bool Qw) (kindTM : MultiTapeTM (ki + 1) Bool Qi)
      (orTM : MultiTapeTM (ko + 1) Bool Qo) (clock : ℕ → ℕ) (spaceFactor : ℕ),
      Cslib.PolynomiallyBounded clock ∧
      let layout := compiledReplayLayout kw ki ko
      let body := compiledReplayVisit weightTM kindTM orTM
      let loop := body.repeatWhile (replayLoopGuard layout.gate)
      let machine := (startReplayStack layout.gate.frame).seq loop
      ∀ a (root : Fin (count (n a)))
        (seed : Fin (Cslib.Code.JustesenFamily.codeLength (count (n a)) 0) → Bool)
        (cfg : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit (encA a)),
        ReplayVisitReady layout cfg ([] : List (Fin (count (n a)))) ⟨List.ofFn seed, 0⟩ →
        cfg.tapes.state = some () →
        cfg.tapes.workTapes layout.gate.frame = tapeOfList (finWord root).reverse →
        let first := Sequential.left (rewindAuxWorkWord layout.gate.frame) cfg
        let start := Sequential.left loop first
        let w := (C a).generatedGateWeight seed
        let success := replayReports layout (width (n a)) machine start
        machine.HaltsWithin (clock (n a)) start ∧
          (∀ path : machine.toAuxPDA.RunPath (encA a), path.head = start →
            path.space ≤ spaceFactor * ((n a).log2 + 1)) ∧
          (∀ indices out, machine.runBranch start indices = some out → out.Halted →
            out.tapes.workTapeSymbols layout.gate.status = some true →
            ReplayVisitReady layout out ([] : List (Fin (count (n a))))
              ⟨List.ofFn seed, replayReadTotal layout (width (n a)) out⟩ ∧
              replayReadTotal layout (width (n a)) out ≤ potential (n a)) ∧
          (∀ target, (∃ p : ProofTree (C a) root, p.weight w = target) ↔
            ∃ indices, success target indices) ∧
          (∀ p : ProofTree (C a) root, IsMinOn (ProofTree.weight w) Set.univ p →
            (∀ q : ProofTree (C a) root, IsMinOn (ProofTree.weight w) Set.univ q → q = p) →
            ∃! indices, success (p.weight w) indices) := by
  classical
  intro n s t count C depth visits weightBound potential width
  obtain ⟨hs, ht⟩ := compileAuxPDA_window_clock_inSpace encA spaceWindow timeFactor timeDegree
  have hradius : (fun a => s (n a)) ≼ (fun a => (n a).log2 + 1) :=
    .of_le_linear spaceWindow 0 fun _ => by simp [s]
  let const := Cslib.PolynomiallyBounded.const
  have hcount : Cslib.PolynomiallyBounded count :=
    compileAuxPDA_gateCount_polynomiallyBounded mStack mState k spaceWindow timeFactor timeDegree
  have hbase : Cslib.PolynomiallyBounded (fun n => 2 * (count n + 1)) :=
    (const 2).mul (hcount.add (const 1))
  have hV : Cslib.PolynomiallyBounded visits := hbase.pow _
  have hdepth (a : A) (g : Fin (count (n a))) :
      (C a).andLevel g ≤ depth * ((count (n a)).log2 + 1) :=
    compileAuxPDA_andLevel_le_log_gateCount M eStack eState (encA a) _ _ timeFactor timeDegree
      le_rfl g
  have hvisits (a : A) (g : Fin (count (n a))) : (C a).pendingVisitBound [g] ≤ visits (n a) :=
    (C a).pendingVisitBound_singleton_le_of_andLevel_le g (count (n a)) depth (hdepth a g)
  have hweight (a : A) (seed) (g : Fin (count (n a))) :
      (C a).generatedGateWeight seed g ≤ weightBound (n a) :=
    ((C a).generatedGateWeight_lt_bound seed g (hdepth a g)).le
  obtain ⟨D, hD⟩ := generatedGateWeightBound_le_poly depth
  have hWeightPoly : Cslib.PolynomiallyBounded weightBound :=
    (hbase.pow D).mono_of_le fun n => hD (count n) _
      (by rw [← Nat.log2_eq_log_two])
  have hPotentialPoly : Cslib.PolynomiallyBounded potential := hV.mul hWeightPoly
  obtain ⟨gateLog, hgateLog⟩ := hcount.exists_clog_le_mul_log
  obtain ⟨potentialLog, hpotentialLog⟩ := hPotentialPoly.exists_clog_le_mul_log
  have sizeBound (f : ℕ → ℕ) (d : ℕ) (hf : ∀ n, Nat.clog 2 (f n) ≤ d * (Nat.log 2 n + 1))
      (n : ℕ) : (f n).log2 + 1 ≤ (d + 1) * (n.log2 + 1) := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add ((Nat.log_le_clog 2 (f n)).trans (hf n)) (Nat.succ_pos _)
  let gateFactor := gateLog + 1
  let seedFactor := 268435456 * gateFactor
  let wordFactor := 2 * seedFactor + 1 + (potentialLog + 1)
  have hgate (a : A) : (count (n a)).size ≤ gateFactor * ((n a).log2 + 1) := by
    have h := Nat.size_le_log_two_add_one (count (n a))
    rw [← Nat.log2_eq_log_two] at h
    exact h.trans (sizeBound count gateLog hgateLog (n a))
  have hwidth (a : A) : width (n a) ≤ wordFactor * ((n a).log2 + 1) := by
    let L := (n a).log2 + 1
    let seedLength := Cslib.Code.JustesenFamily.codeLength (count (n a)) 0
    have hseedLength : seedLength ≤ 268435456 * ((count (n a)).log2 + 1) := by
      simpa only [seedLength, Nat.zero_add, Nat.mul_one, ← Nat.log2_eq_log_two] using
        (Cslib.Code.JustesenFamily.codeLength_bounds (count (n a)) 0).2
    have hseed : seedLength ≤ seedFactor * L := by
      simpa only [seedFactor, Nat.mul_assoc] using
        hseedLength.trans (Nat.mul_le_mul_left _ (sizeBound count gateLog hgateLog (n a)))
    have htotalWidth := Nat.size_le_log_two_add_one (potential (n a))
    rw [← Nat.log2_eq_log_two] at htotalWidth
    have htotal : (potential (n a)).size ≤ (potentialLog + 1) * L :=
      htotalWidth.trans (sizeBound potential potentialLog hpotentialLog (n a))
    change 2 * seedLength + 1 + (potential (n a)).size ≤ wordFactor * L
    simpa only [wordFactor, Nat.add_mul, Nat.one_mul, Nat.mul_assoc] using
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hseed) (Nat.succ_pos _)) htotal
  obtain ⟨kw, Qw, fQw, weightTM, Bw, dw, Ww, runW⟩ :=
    exists_compiledReplayWeightQuery M eStack eState (s ∘ n) (t ∘ n) hs ht hradius (potential ∘ n)
      gateFactor wordFactor hgate hwidth
  obtain ⟨ki, Qi, fQi, kindTM, Bi, di, Wi, runI⟩ :=
    exists_compiledReplayKindQuery M eStack eState (s ∘ n) (t ∘ n) hs ht hradius gateFactor hgate
  obtain ⟨ko, Qo, fQo, orTM, Bo, dO, Wo, runO⟩ :=
    exists_compiledReplayOrQuery M eStack eState (s ∘ n) (t ∘ n) hs ht hradius gateFactor hgate
  let cap := (350 + (compiledReplayLayout kw ki ko).scratch.length * 75 +
    replayWorkTapes kw ki ko * 3) * (gateFactor + wordFactor + 1)
  let clockW (n : ℕ) := Bw * (n + 1) ^ dw
  let clockI (n : ℕ) := Bi * (n + 1) ^ di
  let clockO (n : ℕ) := Bo * (n + 1) ^ dO
  let visitClock (n : ℕ) := clockW n + clockI n + clockO n + cap * (n.log2 + 1)
  let rootFactor := 2 * gateFactor + 3
  let loopClock (n : ℕ) := visits n * (visitClock n + 1) + 1
  let clock (n : ℕ) := rootFactor * (n.log2 + 1) + loopClock n
  let visitSpace := Ww + Wi + Wo + cap + 1
  let loopSpace := replayWorkTapes kw ki ko * (2 * visitSpace + 1)
  let rootRadius := 1 + max rootFactor loopSpace
  let spaceFactor := replayWorkTapes kw ki ko * (2 * rootRadius + 1)
  have hVisitClock : Cslib.PolynomiallyBounded visitClock :=
    (((const Bw).mul ((Cslib.PolynomiallyBounded.id.add (const 1)).pow dw)).add
      ((const Bi).mul ((Cslib.PolynomiallyBounded.id.add (const 1)).pow di))).add
      ((const Bo).mul ((Cslib.PolynomiallyBounded.id.add (const 1)).pow dO)) |>.add
        (Cslib.polynomiallyBounded_mul_log2_add_one cap)
  have hclock : Cslib.PolynomiallyBounded clock :=
    (Cslib.polynomiallyBounded_mul_log2_add_one rootFactor).add
      ((hV.mul (hVisitClock.add (const 1))).add (const 1))
  refine ⟨kw, ki, ko, Qw, Qi, Qo, fQw, fQi, fQo, weightTM, kindTM, orTM, clock, spaceFactor,
    hclock, ?_⟩
  intro layout body loop machine a root seed cfg hcfg hstate hframe first start w success
  let L := (n a).log2 + 1
  let overhead := replayVisitOverhead kw ki ko (count (n a)) (width (n a))
  have hOverhead : overhead ≤ cap * L := by
    rw [show cap * L = (350 + (compiledReplayLayout kw ki ko).scratch.length * 75 +
        replayWorkTapes kw ki ko * 3) * ((gateFactor + wordFactor + 1) * L) by
      simp only [cap, Nat.mul_assoc]]
    apply Nat.mul_le_mul_left
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    have hg := hgate a
    have hw := hwidth a
    have hL : 1 ≤ L := Nat.succ_pos _
    change (count (n a)).size ≤ gateFactor * L at hg
    change width (n a) ≤ wordFactor * L at hw
    omega
  have hPotential : 0 + (C a).pendingVisitBound [root] * weightBound (n a) ≤ potential (n a) :=
    (Nat.zero_add _).symm ▸ Nat.mul_le_mul_right (weightBound (n a)) (hvisits a root)
  let weight : ReplayWeightState := ⟨List.ofFn seed, 0⟩
  let middle : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool (Unit ⊕ RewindWorkState) (encA a) :=
    ⟨cfg.tapes.withState none, pendingGateBits [root]⟩
  let loopCfg : AuxPDA.Cfg (replayWorkTapes kw ki ko) Bool Bool Unit (encA a) :=
    ⟨middle.tapes.withState (some ()), middle.stack⟩
  have hmiddle : ReplayVisitReady layout middle [root] weight :=
    (startReplayStack_runBranch layout cfg root weight hcfg hstate hframe).2.2
  have hloopCfg : ReplayVisitReady layout loopCfg [root] weight := hmiddle.withState _
  let loopEntry := Sequential.start loop middle
  have hLoopEntry : loopEntry = Loop.check
      ⟨loopCfg.tapes.withState (some (compiledReplayVisit weightTM kindTM orTM).q₀),
        loopCfg.stack⟩ := by
    refine AuxPDA.Cfg.ext (Cfg.ext ?_ rfl rfl rfl rfl) rfl
    change some loop.q₀ = some none
    simp only [loop, repeatWhile_q₀]
  obtain ⟨halt, space, readyOut, reports, unique⟩ := compiledReplayLoop_correct weightTM kindTM orTM
    (C a) (List.ofFn seed) w (weightBound (n a)) (potential (n a)) (width (n a)) (hweight a seed)
    (fun _ h => length_encReplayWeightState_le seed h)
    (clockW (n a)) (Ww * L) (clockI (n a)) (Wi * L) (clockO (n a)) (Wo * L)
    (fun g total ht₀ _ => @runW a g seed total ht₀)
    (fun g => @runI a g) (fun g guess hlen => @runO a g guess hlen)
    loopCfg [root] 0 hloopCfg hPotential
  rw [← hLoopEntry] at halt space readyOut reports unique
  have hloopClock : loop.HaltsWithin (loopClock (n a)) loopEntry := by
    apply halt.mono
    have hle : clockW (n a) + clockI (n a) + clockO (n a) + overhead ≤ visitClock (n a) :=
      Nat.add_le_add_left hOverhead _
    exact Nat.add_le_add_right
      (Nat.mul_le_mul (hvisits a root) (Nat.add_le_add_right hle 1)) 1
  have hloopSpace (path : loop.toAuxPDA.RunPath (encA a)) (hhead : path.head = loopEntry) :
      path.space ≤ loopSpace * L := by
    apply (space path hhead).trans
    have hr : Ww * L + Wi * L + Wo * L + overhead + 1 ≤ visitSpace * L := by
      simp only [visitSpace, Nat.add_mul, Nat.one_mul]
      have hL : 1 ≤ L := Nat.succ_pos _
      omega
    change replayWorkTapes kw ki ko * (2 * (Ww * L + Wi * L + Wo * L + overhead + 1) + 1)
      ≤ loopSpace * L
    rw [show loopSpace * L = replayWorkTapes kw ki ko * ((2 * visitSpace + 1) * L) by
      simp only [loopSpace, Nat.mul_assoc]]
    apply Nat.mul_le_mul_left
    rw [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
    have hL : 1 ≤ L := Nat.succ_pos _
    omega
  obtain ⟨before, hwholeClock, hwholeSpace, hwholeReady, htrace⟩ := startReplayStack_seq_correct
    layout (width (n a)) loop cfg root weight hcfg hstate hframe
    (compiledReplayLayout_ready_head_bound hcfg) (loopClock (n a)) (loopSpace * L)
    (potential (n a)) hloopClock hloopSpace readyOut
  have hstartClock : 2 * (count (n a)).size + 3 ≤ rootFactor * L := by
    have hL : 1 ≤ L := Nat.succ_pos _
    have hg := hgate a
    change (count (n a)).size ≤ gateFactor * L at hg
    simp only [rootFactor, Nat.add_mul, Nat.mul_assoc]
    omega
  refine ⟨hwholeClock.mono (Nat.add_le_add_right hstartClock _), ?_, hwholeReady, ?_, ?_⟩
  · intro path hhead
    apply (hwholeSpace path hhead).trans
    have hr : max (1 + (2 * (count (n a)).size + 3)) (1 + loopSpace * L) ≤ rootRadius * L := by
      rw [Nat.add_mul, Nat.one_mul]
      have hL : 1 ≤ L := Nat.succ_pos _
      have hm := Nat.mul_le_mul_right L (le_max_left rootFactor loopSpace)
      have hm' := Nat.mul_le_mul_right L (le_max_right rootFactor loopSpace)
      omega
    change replayWorkTapes kw ki ko *
          (2 * max (1 + (2 * (count (n a)).size + 3)) (1 + loopSpace * L) + 1) ≤ spaceFactor * L
    rw [show spaceFactor * L = replayWorkTapes kw ki ko * ((2 * rootRadius + 1) * L) by
      simp only [spaceFactor, Nat.mul_assoc]]
    apply Nat.mul_le_mul_left
    rw [Nat.add_mul, Nat.mul_assoc 2 rootRadius, Nat.one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 hr) (Nat.succ_pos _)
  · intro target
    refine (reports root rfl rfl target).trans ⟨?_, ?_⟩
    · rintro ⟨indices, hi⟩
      exact ⟨before ++ indices, (htrace target _).mpr ⟨indices, rfl, hi⟩⟩
    · rintro ⟨indices, hi⟩
      obtain ⟨rest, _, hr⟩ := (htrace target indices).mp hi
      exact ⟨rest, hr⟩
  · intro p hp hu
    obtain ⟨indices, hi, huniq⟩ := unique root rfl rfl p hp hu
    let target := p.weight w
    refine ⟨before ++ indices, (htrace target _).mpr ⟨indices, rfl, hi⟩, ?_⟩
    intro other ho
    obtain ⟨rest, rfl, hr⟩ := (htrace target other).mp ho
    exact congrArg (before ++ ·) (huniq rest hr)

open AuxPDA AuxPDACompiler MultiTapeTM MultiTapeTM.ComputableInSpace in
/-- The compiler's logarithmic window and polynomial clock give one finite replay machine
for the family. The machine pushes the prepared root onto an empty stack. Its successful
traces give exactly the proof-tree weights, with one trace at a unique minimum. -/
theorem exists_compiledReplayRoot {A : Type} {encA : A ↪ List Bool}
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (spaceWindow timeFactor timeDegree : ℕ) :
    let n (a : A) := (encA a).length
    let s (n : ℕ) := spaceWindow * (n.log2 + 1)
    let t (n : ℕ) := timeFactor * (n + 1) ^ timeDegree
    let count (n : ℕ) := compiledGateCount mStack mState k n (s n) (t n)
    let C (a : A) := compileAuxPDA M eStack eState (encA a) (s (n a)) (t (n a))
    let depth := depthConstant timeFactor timeDegree
    let visits (n : ℕ) := (2 * (count n + 1)) ^ (2 * depth + 2)
    let weightBound (n : ℕ) := generatedGateWeightBound (count n) (depth * ((count n).log2 + 1))
    let potential (n : ℕ) := visits n * weightBound n
    let width (n : ℕ) := replayWeightWordWidth (count n) (potential n)
    ∃ (tapes : ℕ) (Q : Type) (_ : Finite Q) (layout : ReplayVisitLayout tapes)
      (machine : CountingAuxPDA tapes Bool Bool Q)
      (clock : ℕ → ℕ) (spaceFactor : ℕ),
      Cslib.PolynomiallyBounded clock ∧
      (∀ i, |layout.origin i| ≤ 1) ∧
      ∀ a (root : Fin (count (n a)))
        (seed : Fin (Cslib.Code.JustesenFamily.codeLength (count (n a)) 0) → Bool)
        (cfg : AuxPDA.Cfg tapes Bool Bool Unit (encA a)),
        ReplayVisitReady layout cfg ([] : List (Fin (count (n a)))) ⟨List.ofFn seed, 0⟩ →
        cfg.tapes.state = some () →
        cfg.tapes.workTapes layout.gate.frame = tapeOfList (finWord root).reverse →
        let start : AuxPDA.Cfg tapes Bool Bool Q (encA a) :=
          ⟨cfg.tapes.withState (some machine.q₀), cfg.stack⟩
        let w := (C a).generatedGateWeight seed
        let success := replayReports layout (width (n a)) machine start
        machine.HaltsWithin (clock (n a)) start ∧
          (∀ path : machine.toAuxPDA.RunPath (encA a), path.head = start →
            path.space ≤ spaceFactor * ((n a).log2 + 1)) ∧
          (∀ indices out, machine.runBranch start indices = some out → out.Halted →
            out.tapes.workTapeSymbols layout.gate.status = some true →
            ReplayVisitReady layout out ([] : List (Fin (count (n a))))
              ⟨List.ofFn seed, replayReadTotal layout (width (n a)) out⟩ ∧
              replayReadTotal layout (width (n a)) out ≤ potential (n a)) ∧
          (∀ target, (∃ p : ProofTree (C a) root, p.weight w = target) ↔
            ∃ indices, success target indices) ∧
          (∀ p : ProofTree (C a) root, IsMinOn (ProofTree.weight w) Set.univ p →
            (∀ q : ProofTree (C a) root, IsMinOn (ProofTree.weight w) Set.univ q → q = p) →
            ∃! indices, success (p.weight w) indices) := by
  intro n s t count C depth visits weightBound potential width
  obtain ⟨kw, ki, ko, Qw, Qi, Qo, fQw, fQi, fQo, weightTM, kindTM, orTM, clock, spaceFactor,
    hclock, hroot⟩ :=
    exists_compiledReplayComponents (encA := encA) M eStack eState
      spaceWindow timeFactor timeDegree
  let layout := compiledReplayLayout kw ki ko
  let body := compiledReplayVisit weightTM kindTM orTM
  let loop := body.repeatWhile (replayLoopGuard layout.gate)
  let machine := (startReplayStack layout.gate.frame).seq loop
  have : (fun {S : Type} (_ : CountingAuxPDA _ Bool Bool S) => Finite S) body :=
    compiledReplayVisit_finite weightTM kindTM orTM
  have finiteMachine : (fun {S : Type} (_ : CountingAuxPDA _ Bool Bool S) => Finite S) machine := by
    change Finite ((Unit ⊕ RewindWorkState) ⊕ Option _)
    infer_instance
  refine ⟨_, _, finiteMachine, layout, machine, clock, spaceFactor, hclock,
    compiledReplayLayout_origin_le kw ki ko, ?_⟩
  intro a root seed cfg hready hstate hframe
  have hentry : Sequential.left loop (Sequential.left (rewindAuxWorkWord layout.gate.frame) cfg) =
      (⟨cfg.tapes.withState (some machine.q₀), cfg.stack⟩ :
        AuxPDA.Cfg _ Bool Bool _ (encA a)) := by
    simp only [machine, startReplayStack, Sequential.left, seq_q₀, Cfg.mapState,
      Cfg.withState, hstate, Option.elim_some]
  dsimp only
  rw [← hentry]
  exact hroot a root seed cfg hready hstate hframe

end Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
