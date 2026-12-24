/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulProtocolWord.Ports
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwineConcrete
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Association-List Word State and Strict-PPT Certificate for `fMulOTWord`

Defines the word-state counterpart `fMulOTWord len` of the `MulOTSID`-indexed dynamic multi-session
fixed-length string-OT functionality `(fotFixedLen len).multiSession MulOTSID`, proves exact UC
execution equivalence (`eval_exec_fMulOTWord_eq`), and certifies both `IdealFunctionality.IsPPT`
(`fMulOTWord_isPPT`) and an explicit linear-in-request certificate behind `corruptRouter`
(`fMulOTWord_exists_linear_cert`) for `AuthGMWFromHComAnd.HComMulProtocolWord` (#1212).

## Lazy width normalization

`IdealFunctionality.PPTCertificate.preserve_onInput` bounds additive encoded-state growth by a
function of the request word alone (independent of `κ` and the stored state). Eagerly storing
`fitOTMessages msgLen msgs` on `OTInput.send ⟨[], []⟩` would grow the state by `2 * msgLen` bits.
Instead, the private word state stores `msgLen` in unary (`Decoder.unary`), records raw submitted
`OTMessages (List Bool)` in a prepend-only association list, and truncates / `false`-pads the
selected message to `msgLen` bits lazily on receiver `OTInput.query`. Because `OTState.status` and
`fotFixedLenBackdoor` inspect only `senderMsgs.isSome`, this is observationally identical to
`(fotFixedLen len).multiSession MulOTSID`, while keeping per-step state growth `O(|req|)` and
receiver reply length bounded by `|enc s| + O(1)`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.fMulOTWord`: association-list word-state counterpart of
  `(fotFixedLen len).multiSession MulOTSID`.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_fMulOTWord_eq`: exact UC execution equivalence between
  `fMulOTWord len` and `(fotFixedLen len).multiSession MulOTSID`.
* `Cslib.Crypto.Protocols.UC.fMulOTWord_isPPT`: uniform strict-PPT certificate for `fMulOTWord len`
  whenever `len` is computable in polynomial time from unary `κ` to unary `len κ`.
* `Cslib.Crypto.Protocols.UC.fMulOTWord_exists_linear_cert`: uniform strict-PPT certificate for
  `corruptRouter C ((fMulOTWord len).toProtocol κ C)` with explicit linear-in-request reply and
  encoded-state growth bounds (`16 * |req| + 64`).

## Scope and guarantees

All results live in this library's static-corruption, two-party, pull-based word-port UC model
(`UC.WordInterface`, `UC.PPT`). No equivalence with interactive Turing machine UC [Canetti2020] is
claimed.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.7
  (p. 1056): ideal 1-out-of-2 oblivious transfer (with explicit abort following `UC.fot`).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], §3.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-! ### Lazy width normalization and private association-list word state -/

private def fitBits (l : ℕ) (bs : List Bool) : List Bool :=
  (bs ++ List.replicate l false).take l

private theorem length_fitBits (l : ℕ) (bs : List Bool) : (fitBits l bs).length = l := by
  simp only [fitBits, List.length_take, List.length_append, List.length_replicate]
  omega

private theorem fitBits_eq_ofFn_ofList (l : ℕ) (bs : List Bool) :
    fitBits l bs = List.ofFn (BitString.ofList l bs) := by
  apply List.ext_getElem (by rw [length_fitBits, List.length_ofFn])
  intro i _ h2
  rw [List.length_ofFn] at h2
  simp only [fitBits, List.getElem_take, List.getElem_ofFn, BitString.ofList, List.getD]
  by_cases hi : i < bs.length
  · rw [List.getElem_append_left hi, List.getElem?_eq_getElem hi, Option.getD_some]
  · rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_replicate,
      List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]

private structure MulOTWordState : Type where
  msgLen : ℕ := 0
  senderMsgs : List (MulOTSID × OTMessages (List Bool)) := []
  receiverChoice : List (MulOTSID × Bool) := []
  delivered : List MulOTSID := []
  aborted : List MulOTSID := []
  deriving DecidableEq

private dec_structure encMulOTWordState mulOTWordStateDecoder : MulOTWordState where
  msgLen : Decoder.unary,
  senderMsgs : (Decoder.list (mulOTSIDDecoder.pair otBitsMsgsDecoder)),
  receiverChoice : (Decoder.list (mulOTSIDDecoder.pair Decoder.bool)),
  delivered : (Decoder.list mulOTSIDDecoder),
  aborted : (Decoder.list mulOTSIDDecoder)

private def MulOTWordState.toSession (s : MulOTWordState) (sid : MulOTSID) : FixedLenOTState where
  msgLen := s.msgLen
  ot :=
    { senderMsgs := (s.senderMsgs.lookup sid).map (fitOTMessages s.msgLen)
      receiverChoice := s.receiverChoice.lookup sid
      delivered := s.delivered.contains sid
      aborted := s.aborted.contains sid }

private def MulOTWordState.queryOut (s : MulOTWordState) (sid : MulOTSID) :
    Option (OTOutput (List Bool)) :=
  if s.aborted.contains sid then some .aborted
  else if s.delivered.contains sid then
    match s.senderMsgs.lookup sid, s.receiverChoice.lookup sid with
    | some msgs, some b => some (.delivered (fitBits s.msgLen (msgs.select b)))
    | _, _ => none
  else none

private def MulOTWordState.stepInput (s : MulOTWordState) (i : Fin 2)
    (req : SubSessionInput MulOTSID (OTInput (List Bool))) :
    Option (OTOutput (List Bool)) × MulOTWordState :=
  if i = 0 then
    match req.input with
    | .send msgs =>
      if (s.senderMsgs.lookup req.ssid).isNone then
        (none, { s with senderMsgs := (req.ssid, msgs) :: s.senderMsgs })
      else (none, s)
    | _ => (none, s)
  else
    match req.input with
    | .choose b =>
      if (s.receiverChoice.lookup req.ssid).isNone then
        (none, { s with receiverChoice := (req.ssid, b) :: s.receiverChoice })
      else (none, s)
    | .query => (s.queryOut req.ssid, s)
    | _ => (none, s)

private def MulOTWordState.stepBackdoor (s : MulOTWordState)
    (req : SubSessionBackdoor MulOTSID OTBackdoor) :
    OTBackdoorReply × MulOTWordState :=
  match req.query with
  | .query =>
    (.status ⟨(s.senderMsgs.lookup req.ssid).isSome,
      (s.receiverChoice.lookup req.ssid).isSome,
      s.delivered.contains req.ssid,
      s.aborted.contains req.ssid⟩, s)
  | .deliver =>
    if (s.senderMsgs.lookup req.ssid).isSome && (s.receiverChoice.lookup req.ssid).isSome &&
        !s.aborted.contains req.ssid then
      (.ack, { s with delivered := req.ssid :: s.delivered })
    else (.ack, s)
  | .abort =>
    if !s.delivered.contains req.ssid then
      (.ack, { s with aborted := req.ssid :: s.aborted })
    else (.ack, s)

/-- Association-list word-state counterpart of `(fotFixedLen len).multiSession MulOTSID`, storing
`msgLen := len κ` in unary and normalizing submitted sender messages lazily on receiver `query`. -/
def fMulOTWord (len : ℕ → ℕ) :
    IdealFunctionality 2 (SubSessionInput MulOTSID (OTInput (List Bool))) (OTOutput (List Bool))
      (SubSessionBackdoor MulOTSID OTBackdoor) OTBackdoorReply where
  State := MulOTWordState
  init κ _ := pure { msgLen := len κ }
  onInput i req s := pure (s.stepInput i req)
  onBackdoor req s := pure (s.stepBackdoor req)

/-! ### Exact UC execution equivalence with `(fotFixedLen len).multiSession MulOTSID` -/

private theorem queryOut_eq_receiverOutput (s : MulOTWordState) (sid : MulOTSID) :
    s.queryOut sid = (s.toSession sid).ot.receiverOutput := by
  dsimp only [MulOTWordState.queryOut, MulOTWordState.toSession, OTState.receiverOutput]
  split_ifs
  · rfl
  · cases s.senderMsgs.lookup sid with
    | none => rfl
    | some msgs =>
      cases s.receiverChoice.lookup sid with
      | none => rfl
      | some b =>
        simp only [Option.map_some, fitOTMessages_select, fitBits_eq_ofFn_ofList]
  · rfl

private theorem toSession_cons_sender (s : MulOTWordState) (sid : MulOTSID)
    (msgs : OTMessages (List Bool)) :
    ({ s with senderMsgs := (sid, msgs) :: s.senderMsgs } : MulOTWordState).toSession =
      Function.update s.toSession sid
        { s.toSession sid with
          ot := { (s.toSession sid).ot with
            senderMsgs := some (fitOTMessages s.msgLen msgs) } } := by
  funext k
  by_cases hk : k = sid
  · subst hk
    simp [MulOTWordState.toSession]
  · simp [MulOTWordState.toSession, List.lookup_cons, hk, beq_false_of_ne hk]

private theorem toSession_cons_choice (s : MulOTWordState) (sid : MulOTSID) (b : Bool) :
    ({ s with receiverChoice := (sid, b) :: s.receiverChoice } : MulOTWordState).toSession =
      Function.update s.toSession sid
        { s.toSession sid with
          ot := { (s.toSession sid).ot with receiverChoice := some b } } := by
  funext k
  by_cases hk : k = sid
  · subst hk
    simp [MulOTWordState.toSession]
  · simp [MulOTWordState.toSession, List.lookup_cons, hk, beq_false_of_ne hk]

private theorem toSession_cons_delivered (s : MulOTWordState) (sid : MulOTSID) :
    ({ s with delivered := sid :: s.delivered } : MulOTWordState).toSession =
      Function.update s.toSession sid
        { s.toSession sid with ot := { (s.toSession sid).ot with delivered := true } } := by
  funext k
  by_cases hk : k = sid <;> simp [MulOTWordState.toSession, hk]

private theorem toSession_cons_aborted (s : MulOTWordState) (sid : MulOTSID) :
    ({ s with aborted := sid :: s.aborted } : MulOTWordState).toSession =
      Function.update s.toSession sid
        { s.toSession sid with ot := { (s.toSession sid).ot with aborted := true } } := by
  funext k
  by_cases hk : k = sid <;> simp [MulOTWordState.toSession, hk]

private theorem stepInput_toSession (s : MulOTWordState) (i : Fin 2)
    (req : SubSessionInput MulOTSID (OTInput (List Bool))) :
    ((s.stepInput i req).1, (s.stepInput i req).2.toSession) =
      multiOTStepIn i req s.toSession := by
  rcases req with ⟨sid, inp⟩
  dsimp only [MulOTWordState.stepInput, multiOTStepIn, fotFixedLenInput]
  by_cases hi : i = 0
  · subst hi
    simp only [↓reduceIte]
    cases inp with
    | send msgs =>
      have hnone : ((s.toSession sid).ot.senderMsgs).isNone = (s.senderMsgs.lookup sid).isNone := by
        simp [MulOTWordState.toSession]
      rw [hnone]
      split_ifs
      · exact Prod.ext rfl (toSession_cons_sender s sid msgs)
      · exact Prod.ext rfl (Function.update_eq_self sid s.toSession).symm
    | choose _ | query => exact Prod.ext rfl (Function.update_eq_self sid s.toSession).symm
  · simp only [hi, ↓reduceIte]
    cases inp with
    | send _ => exact Prod.ext rfl (Function.update_eq_self sid s.toSession).symm
    | choose b =>
      dsimp only [MulOTWordState.toSession]
      by_cases hc : (s.receiverChoice.lookup sid).isNone = true
      · simp only [hc, ↓reduceIte]
        exact Prod.ext rfl (toSession_cons_choice s sid b)
      · simp only [hc]
        exact Prod.ext rfl (Function.update_eq_self sid s.toSession).symm
    | query =>
      exact Prod.ext (queryOut_eq_receiverOutput s sid)
        (Function.update_eq_self sid s.toSession).symm

private theorem stepBackdoor_toSession (s : MulOTWordState)
    (req : SubSessionBackdoor MulOTSID OTBackdoor) :
    ((s.stepBackdoor req).1, (s.stepBackdoor req).2.toSession) =
      multiOTStepBack req s.toSession := by
  rcases req with ⟨sid, q⟩
  have hsome : ((s.toSession sid).ot.senderMsgs).isSome = (s.senderMsgs.lookup sid).isSome := by
    simp [MulOTWordState.toSession]
  dsimp only [MulOTWordState.stepBackdoor, multiOTStepBack, fotFixedLenBackdoor]
  cases q with
  | query =>
    refine Prod.ext ?_ (Function.update_eq_self sid s.toSession).symm
    simp [OTState.status, MulOTWordState.toSession]
  | deliver =>
    rw [hsome]
    dsimp only [MulOTWordState.toSession]
    by_cases hc : ((s.senderMsgs.lookup sid).isSome && (s.receiverChoice.lookup sid).isSome &&
        !s.aborted.contains sid) = true
    · simp only [hc, ↓reduceIte]
      exact Prod.ext rfl (toSession_cons_delivered s sid)
    · simp only [hc]
      exact Prod.ext rfl (Function.update_eq_self sid s.toSession).symm
  | abort =>
    dsimp only [MulOTWordState.toSession]
    by_cases hc : (!s.delivered.contains sid) = true
    · simp only [hc, ↓reduceIte]
      exact Prod.ext rfl (toSession_cons_aborted s sid)
    · simp only [hc]
      exact Prod.ext rfl (Function.update_eq_self sid s.toSession).symm

private def eagerMulOT (len : ℕ → ℕ) :
    Protocol 2 (SubSessionInput MulOTSID (OTInput (List Bool))) (OTOutput (List Bool))
      (SubSessionBackdoor MulOTSID OTBackdoor) OTBackdoorReply :=
  fun κ _ =>
    { State := MulOTSID → FixedLenOTState
      init := pure fun _ => { msgLen := len κ }
      handle
        | .inl (i, req) => fun ot => pure (multiOTStepIn i req ot)
        | .inr req => fun ot => pure (multiOTStepBack req ot) }

private theorem eval_exec_fMulOTWord_eq_eager (len : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput MulOTSID (OTInput (List Bool))) (OTOutput (List Bool))
      (RoutedNetQ 2 (SubSessionInput MulOTSID (OTInput (List Bool)))
        (SubSessionBackdoor MulOTSID OTBackdoor))
      (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply))
    (κ : ℕ) (z : List Bool) :
    (exec (fMulOTWord len).toProtocol (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (eagerMulOT len) (dummyAdversary 2 _ _) C Z κ z).eval := by
  have hInd := kernel_ucDummy_exact_indistinguishableWithin
    (π₁ := (fMulOTWord len).toProtocol) (π₂ := eagerMulOT len)
    (fun _ _ _ => True) (fun _ _ s => PMF.pure s.toSession)
    (fun κ C => by
      simp only [IdealFunctionality.toProtocol, fMulOTWord, eagerMulOT, ProbComp.eval_pure,
        PMF.pure_bind]
      rfl)
    (fun _ _ _ _ => trivial)
    (fun κ C q s _ => by
      rcases q with ⟨i, req⟩ | req
      · simp only [IdealFunctionality.toProtocol, fMulOTWord, eagerMulOT, StateT.run,
          ProbOracleComp.sample_pure, Machine.closeEval_pure, PMF.pure_bind, PMF.pure_map]
        exact congrArg PMF.pure (stepInput_toSession s i req)
      · simp only [IdealFunctionality.toProtocol, fMulOTWord, eagerMulOT, StateT.run,
          ProbOracleComp.sample_pure, Machine.closeEval_pure, PMF.pure_bind, PMF.pure_map]
        exact congrArg PMF.pure (stepBackdoor_toSession s req))
    (fun _ _ _ _ _ _ _ => trivial)
    (fun _ (_ : Unit) _ => True)
  exact Game.advantage_eq_zero_iff.mp (nonpos_iff_eq_zero.mp (hInd κ () ⟨C, Z, z⟩ trivial))

private theorem eval_exec_multiSession_fotFixedLen_eq_eager (len : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput MulOTSID (OTInput (List Bool))) (OTOutput (List Bool))
      (RoutedNetQ 2 (SubSessionInput MulOTSID (OTInput (List Bool)))
        (SubSessionBackdoor MulOTSID OTBackdoor))
      (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply))
    (κ : ℕ) (z : List Bool) :
    (exec ((fotFixedLen len).multiSession MulOTSID).toProtocol
        (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (eagerMulOT len) (dummyAdversary 2 _ _) C Z κ z).eval := by
  have hInd := kernel_ucDummy_exact_indistinguishableWithin
    (π₁ := ((fotFixedLen len).multiSession MulOTSID).toProtocol) (π₂ := eagerMulOT len)
    (fun κ _ s => s.secParam = κ)
    (fun κ _ s => PMF.pure fun sid => (s.sessions sid).getD { msgLen := len κ })
    (fun κ C => by
      simp only [IdealFunctionality.toProtocol, IdealFunctionality.multiSession, eagerMulOT,
        ProbComp.eval_pure, PMF.pure_bind]
      rfl)
    (fun κ C s hs => by
      simp only [IdealFunctionality.toProtocol, IdealFunctionality.multiSession,
        ProbComp.eval_pure] at hs
      obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := s)).mp hs
      rfl)
    (fun κ C q s hs => by
      rcases q with ⟨i, req⟩ | req
      · simp only [IdealFunctionality.toProtocol, IdealFunctionality.multiSession, fotFixedLen,
          eagerMulOT, StateT.run, hs, lazySessionStep_pure rfl (fun _ => rfl),
          ProbOracleComp.sample_pure, Machine.closeEval_pure, PMF.pure_bind, PMF.pure_map,
          multiOTStepIn, fun_getD_update]
      · simp only [IdealFunctionality.toProtocol, IdealFunctionality.multiSession, fotFixedLen,
          eagerMulOT, StateT.run, hs, lazySessionStep_pure rfl (fun _ => rfl),
          ProbOracleComp.sample_pure, Machine.closeEval_pure, PMF.pure_bind, PMF.pure_map,
          multiOTStepBack, fun_getD_update])
    (fun κ C q s hs y hy => by
      rcases q with ⟨i, req⟩ | req
      · simp only [IdealFunctionality.toProtocol, IdealFunctionality.multiSession, fotFixedLen,
          StateT.run, lazySessionStep_pure rfl (fun _ => rfl), ProbOracleComp.sample_pure,
          Machine.closeEval_pure] at hy
        obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := y)).mp hy
        exact hs
      · simp only [IdealFunctionality.toProtocol, IdealFunctionality.multiSession, fotFixedLen,
          StateT.run, lazySessionStep_pure rfl (fun _ => rfl), ProbOracleComp.sample_pure,
          Machine.closeEval_pure] at hy
        obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := y)).mp hy
        exact hs)
    (fun _ (_ : Unit) _ => True)
  exact Game.advantage_eq_zero_iff.mp (nonpos_iff_eq_zero.mp (hInd κ () ⟨C, Z, z⟩ trivial))

/-- Exact UC execution equivalence between `fMulOTWord len` and
`(fotFixedLen len).multiSession MulOTSID` for every adversary, static corruption set, environment,
security parameter, and auxiliary input. -/
theorem eval_exec_fMulOTWord_eq (len : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SubSessionInput MulOTSID (OTInput (List Bool))) (OTOutput (List Bool))
      (SubSessionBackdoor MulOTSID OTBackdoor) OTBackdoorReply AdvQ AdvR)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput MulOTSID (OTInput (List Bool))) (OTOutput (List Bool))
      AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (fMulOTWord len).toProtocol A C Z κ z).eval =
      (exec ((fotFixedLen len).multiSession MulOTSID).toProtocol A C Z κ z).eval := by
  rw [exec_eq_exec_dummy (fMulOTWord len).toProtocol,
    exec_eq_exec_dummy ((fotFixedLen len).multiSession MulOTSID).toProtocol,
    eval_exec_fMulOTWord_eq_eager, ← eval_exec_multiSession_fotFixedLen_eq_eager]

/-! ### Polynomial-time step certificates -/

private structure MulOTInCtx : Type where
  party : Fin 2
  sid : MulOTSID
  inp : OTInput (List Bool)
  st : MulOTWordState

private dec_structure encMulOTInCtx mulOTInCtxDecoder : MulOTInCtx where
  party : (WordPort.finDecoder 2),
  sid : mulOTSIDDecoder,
  inp : otBitsInputDecoder,
  st : mulOTWordStateDecoder

private theorem computable_otInputBitsEquiv :
    ComputableInPolyTime otInputBitsEquiv encOTBitsInput
      (encSum encOTBitsMsgs (encSilentOption encBool)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private def otInputTag (x : OTInput (List Bool)) : Fin 3 :=
  Sum.elim (fun _ => 0) (fun o => if o.isSome then 1 else 2) (otInputBitsEquiv x)

private def otInputMsgs (x : OTInput (List Bool)) : OTMessages (List Bool) :=
  Sum.elim id (fun _ => ⟨[], []⟩) (otInputBitsEquiv x)

private def otInputChoice (x : OTInput (List Bool)) : Bool :=
  Sum.elim (fun _ => false) (fun o => o.getD false) (otInputBitsEquiv x)

@[local fun_prop] private theorem computable_otInputTag :
    ComputableInPolyTime otInputTag encOTBitsInput (encFinEnum (Fin 3)) := by
  have h : ComputableInPolyTime
      (Sum.elim (fun _ : OTMessages (List Bool) => (0 : Fin 3))
        (fun o : Option Bool => if o.isSome then (1 : Fin 3) else 2))
      (encSum encOTBitsMsgs (encSilentOption encBool)) (encFinEnum (Fin 3)) := by
    realize_ppt
  exact h.comp computable_otInputBitsEquiv

@[local fun_prop] private theorem computable_otInputMsgs :
    ComputableInPolyTime otInputMsgs encOTBitsInput encOTBitsMsgs := by
  have h : ComputableInPolyTime
      (Sum.elim (fun m : OTMessages (List Bool) => m)
        (fun _ : Option Bool => (⟨[], []⟩ : OTMessages (List Bool))))
      (encSum encOTBitsMsgs (encSilentOption encBool)) encOTBitsMsgs := by
    realize_ppt
  exact h.comp computable_otInputBitsEquiv

@[local fun_prop] private theorem computable_otInputChoice :
    ComputableInPolyTime otInputChoice encOTBitsInput encBool := by
  have h : ComputableInPolyTime
      (Sum.elim (fun _ : OTMessages (List Bool) => false)
        (fun o : Option Bool => o.getD false))
      (encSum encOTBitsMsgs (encSilentOption encBool)) encBool := by
    realize_ppt
  exact h.comp computable_otInputBitsEquiv

private theorem computable_fitBits_with {α : Type} {ea : α ↪ List Bool}
    {l : α → ℕ} {bs : α → List Bool}
    (hl : ComputableInPolyTime l ea encUnary) (hbs : ComputableInPolyTime bs ea encBits) :
    ComputableInPolyTime (fun a => fitBits (l a) (bs a)) ea encBits :=
  ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsAppend hbs ((ComputableInPolyTime.bitsReplicate false).comp hl)) hl

private theorem computable_mulOT_queryOut :
    ComputableInPolyTime (fun c : MulOTInCtx => c.st.queryOut c.sid)
      encMulOTInCtx (encSilentOption encOTBitsOutput) := by
  have hsel : ComputableInPolyTime (fun c : MulOTInCtx =>
      let m := (c.st.senderMsgs.lookup c.sid).getD ⟨[], []⟩
      let b := (c.st.receiverChoice.lookup c.sid).getD false
      if b then m.m₁ else m.m₀) encMulOTInCtx encBits := by
    realize_ppt
  have hfit := computable_fitBits_with (l := fun c : MulOTInCtx => c.st.msgLen)
    (by realize_ppt) hsel
  have hraw : ComputableInPolyTime (fun c : MulOTInCtx =>
      if c.st.aborted.contains c.sid then some (none : Option (List Bool))
      else if c.st.delivered.contains c.sid && (c.st.senderMsgs.lookup c.sid).isSome &&
          (c.st.receiverChoice.lookup c.sid).isSome then
        some (some (fitBits c.st.msgLen
          (let m := (c.st.senderMsgs.lookup c.sid).getD ⟨[], []⟩
           let b := (c.st.receiverChoice.lookup c.sid).getD false
           if b then m.m₁ else m.m₀)))
      else none)
      encMulOTInCtx (encSilentOption (encSilentOption encBits)) := by
    realize_ppt
  refine hraw.of_enc_eq fun c => ?_
  dsimp only [MulOTWordState.queryOut, OTMessages.select]
  cases c.st.aborted.contains c.sid <;> cases c.st.delivered.contains c.sid <;>
    cases c.st.senderMsgs.lookup c.sid <;> cases c.st.receiverChoice.lookup c.sid <;> rfl

private theorem computable_mulOTWord_stepInput_ctx :
    ComputableInPolyTime (fun c : MulOTInCtx => c.st.stepInput c.party ⟨c.sid, c.inp⟩)
      encMulOTInCtx (encProd mulOTPartyPort.reply encMulOTWordState) := by
  have hq := computable_mulOT_queryOut
  let branch : Fin 3 → MulOTInCtx → Option (OTOutput (List Bool)) × MulOTWordState
    | 0 => fun c =>
      if c.party == 0 && (c.st.senderMsgs.lookup c.sid).isNone then
        (none, { c.st with senderMsgs := (c.sid, otInputMsgs c.inp) :: c.st.senderMsgs })
      else (none, c.st)
    | 1 => fun c =>
      if !(c.party == 0) && (c.st.receiverChoice.lookup c.sid).isNone then
        (none, { c.st with receiverChoice := (c.sid, otInputChoice c.inp) :: c.st.receiverChoice })
      else (none, c.st)
    | 2 => fun c =>
      if !(c.party == 0) then (c.st.queryOut c.sid, c.st) else (none, c.st)
  refine (ComputableInPolyTime.finite_cases
    (output := encProd mulOTPartyPort.reply encMulOTWordState)
    (tagEncoding := encFinEnum (Fin 3))
    (tag := fun c : MulOTInCtx => otInputTag c.inp) (branch := branch)
    (by realize_ppt) fun t => ?_).of_enc_eq fun c => ?_
  · fin_cases t <;> dsimp only [branch]
    · realize_ppt
    · realize_ppt
    · realize_ppt
  · rcases c with ⟨i, sid, inp, s⟩
    congr 1
    cases inp <;> fin_cases i <;>
      simp [branch, otInputTag, otInputMsgs, otInputChoice, otInputBitsEquiv,
        MulOTWordState.stepInput] <;>
      rfl

private theorem computable_mulOTWord_stepInput :
    ComputableInPolyTime
      (fun p : (Fin 2 × SubSessionInput MulOTSID (OTInput (List Bool))) × MulOTWordState =>
        p.2.stepInput p.1.1 p.1.2)
      (encProd mulOTPartyPort.query encMulOTWordState)
      (encProd mulOTPartyPort.reply encMulOTWordState) := by
  have hprep : ComputableInPolyTime
      (fun p : (Fin 2 × SubSessionInput MulOTSID (OTInput (List Bool))) × MulOTWordState =>
        let q := p.1
        (⟨q.1, q.2.ssid, q.2.input, p.2⟩ : MulOTInCtx))
      (encProd mulOTPartyPort.query encMulOTWordState) encMulOTInCtx := by
    dsimp only [mulOTPartyPort, WordPort.party, subSessionInputPort, fotBitsIn, WordPort.ofDecoder]
    realize_ppt
  exact (computable_mulOTWord_stepInput_ctx.comp hprep).of_enc_eq fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ => rfl

private theorem computable_mulOTWord_stepBackdoor :
    ComputableInPolyTime
      (fun p : SubSessionBackdoor MulOTSID OTBackdoor × MulOTWordState =>
        p.2.stepBackdoor p.1)
      (encProd mulOTBackPort.query encMulOTWordState)
      (encProd mulOTBackPort.reply encMulOTWordState) := by
  have _ : Finite OTBackdoor := Finite.of_equiv _ otBackdoorEquiv.symm
  have _ : Finite OTStatus := Finite.of_equiv (Bool × Bool × Bool × Bool)
    { toFun := fun (a, b, c, d) => ⟨a, b, c, d⟩
      invFun := fun st => (st.senderReady, st.receiverReady, st.delivered, st.aborted)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  have hstat : ComputableInPolyTime OTBackdoorReply.status encOTStatus fotBoolBackPort.reply :=
    ComputableInPolyTime.of_finite _
  have htag : ComputableInPolyTime
      (fun p : SubSessionBackdoor MulOTSID OTBackdoor × MulOTWordState => p.1.query)
      (encProd mulOTBackPort.query encMulOTWordState) fotBoolBackPort.query := by
    dsimp only [mulOTBackPort, subSessionBackdoorPort]
    realize_ppt
  let branch : OTBackdoor → SubSessionBackdoor MulOTSID OTBackdoor × MulOTWordState →
      OTBackdoorReply × MulOTWordState := fun q p => p.2.stepBackdoor ⟨p.1.ssid, q⟩
  refine (ComputableInPolyTime.finite_cases (tagEncoding := fotBoolBackPort.query)
    (tag := fun p => p.1.query) (branch := branch) htag fun q => ?_).of_enc_eq
    fun ⟨⟨_, _⟩, _⟩ => rfl
  dsimp only [branch, mulOTBackPort, subSessionBackdoorPort, MulOTWordState.stepBackdoor]
  cases q with
  | query => realize_ppt
  | deliver => realize_ppt
  | abort => realize_ppt

/-! ### Encoded-state and reply growth bounds -/

private theorem length_mulOT_stepInput_le
    (q : Fin 2 × SubSessionInput MulOTSID (OTInput (List Bool))) (s : MulOTWordState) :
    (encMulOTWordState (s.stepInput q.1 q.2).2).length ≤
      (encMulOTWordState s).length + 16 * (mulOTPartyPort.query q).length + 64 := by
  rcases q with ⟨i, ⟨sid, inp⟩⟩
  dsimp only [MulOTWordState.stepInput]
  have hq : (encMulOTSID sid).length + (encOTBitsInput inp).length ≤
      (mulOTPartyPort.query (i, ⟨sid, inp⟩)).length := by
    change _ ≤ (encProd (encFinEnum (Fin 2))
      (encSubSessionInput MulOTSID (OTInput (List Bool)) encMulOTSID encOTBitsInput)
      (i, ⟨sid, inp⟩)).length
    enc_len [encSubSessionInput_apply]
  by_cases hi : i = 0
  · subst hi
    simp only [↓reduceIte]
    cases inp with
    | send msgs =>
      dsimp only
      split_ifs
      · have hm : (encOTBitsMsgs msgs).length ≤ (encOTBitsInput (.send msgs)).length := by
          change _ ≤ (encSum encOTBitsMsgs (encSilentOption encBool) (.inl msgs)).length
          enc_len
        dsimp only
        enc_len [encMulOTWordState_apply, hq, hm]
      · dsimp only; omega
    | choose _ | query => dsimp only; omega
  · simp only [hi, ↓reduceIte]
    cases inp with
    | choose b =>
      dsimp only
      split_ifs
      · dsimp only
        enc_len [encMulOTWordState_apply, hq]
      · dsimp only; omega
    | send _ | query => dsimp only; omega

private theorem length_mulOT_stepBackdoor_le
    (q : SubSessionBackdoor MulOTSID OTBackdoor) (s : MulOTWordState) :
    (encMulOTWordState (s.stepBackdoor q).2).length ≤
      (encMulOTWordState s).length + 16 * (mulOTBackPort.query q).length + 64 := by
  rcases q with ⟨sid, cmd⟩
  have hq : (encMulOTSID sid).length ≤ (mulOTBackPort.query ⟨sid, cmd⟩).length := by
    change _ ≤ (encSubSessionBackdoor MulOTSID OTBackdoor encMulOTSID fotBoolBackPort.query
      ⟨sid, cmd⟩).length
    enc_len [encSubSessionBackdoor_apply]
  dsimp only [MulOTWordState.stepBackdoor]
  cases cmd with
  | query => dsimp only; omega
  | deliver =>
    dsimp only
    split_ifs
    · dsimp only
      enc_len [encMulOTWordState_apply, hq]
    · dsimp only; omega
  | abort =>
    dsimp only
    split_ifs
    · dsimp only
      enc_len [encMulOTWordState_apply, hq]
    · dsimp only; omega

private theorem length_reply_mulOT_stepInput_le
    (q : Fin 2 × SubSessionInput MulOTSID (OTInput (List Bool))) (s : MulOTWordState) :
    (mulOTPartyPort.reply (s.stepInput q.1 q.2).1).length ≤
      (encMulOTWordState s).length + 16 := by
  have hlen : s.msgLen ≤ (encMulOTWordState s).length := by
    enc_len [encMulOTWordState_apply]
  rcases q with ⟨i, ⟨sid, inp⟩⟩
  dsimp only [MulOTWordState.stepInput]
  by_cases hi : i = 0
  · subst hi
    simp only [↓reduceIte]
    cases inp <;> dsimp only <;> (try split_ifs) <;> exact Nat.zero_le _
  · simp only [hi, ↓reduceIte]
    cases inp with
    | send _ => exact Nat.zero_le _
    | choose _ => dsimp only; split_ifs <;> exact Nat.zero_le _
    | query =>
      dsimp only [MulOTWordState.queryOut]
      split_ifs
      · change 1 ≤ _; omega
      · cases s.senderMsgs.lookup sid <;> cases s.receiverChoice.lookup sid
        all_goals try exact Nat.zero_le _
        change (true :: true :: fitBits s.msgLen _).length ≤ _
        simp only [List.length_cons, length_fitBits]
        omega
      · exact Nat.zero_le _

private theorem length_reply_mulOT_stepBackdoor_le
    (q : SubSessionBackdoor MulOTSID OTBackdoor) (s : MulOTWordState) :
    (mulOTBackPort.reply (s.stepBackdoor q).1).length ≤ 16 := by
  have hst : ∀ r : OTBackdoorReply, (fotBoolBackPort.reply r).length ≤ 16 := by
    rintro (⟨a, b, c, d⟩ | _)
    · cases a <;> cases b <;> cases c <;> cases d <;> decide
    · decide
  exact hst _

/-! ### Strict-PPT and linear-growth certificates -/

private noncomputable def fMulOTWordCert {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    (fMulOTWord len).PPTCertificate mulOTPartyPort mulOTBackPort :=
  have hinit : ComputableInPolyTime
      (fun p : ℕ × Finset (Fin 2) => ({ msgLen := len p.1 } : MulOTWordState))
      (encProd encUnary (encFinite (Finset (Fin 2)))) encMulOTWordState := by
    realize_ppt
  { stateCodec := WordCodec.ofDecoder mulOTWordStateDecoder
    init := (isPPTOn_iff_encoded.mp hinit.isPPTOn).congr fun _ => by
      dsimp only [fMulOTWord]
      simp only [map_pure]
      rfl
    onInput := IdealFunctionality.wordStep_isPPTOn mulOTWordStateDecoder
      (fun p : (Fin 2 × SubSessionInput MulOTSID (OTInput (List Bool))) × MulOTWordState =>
        p.2.stepInput p.1.1 p.1.2)
      (fun q => (fMulOTWord len).onInput q.1 q.2) (fun _ _ => rfl)
      computable_mulOTWord_stepInput
    onBackdoor := IdealFunctionality.wordStep_isPPTOn mulOTWordStateDecoder
      (fun p : SubSessionBackdoor MulOTSID OTBackdoor × MulOTWordState =>
        p.2.stepBackdoor p.1)
      (fMulOTWord len).onBackdoor (fun _ _ => rfl)
      computable_mulOTWord_stepBackdoor
    normalize := mulOTWordStateDecoder.computableInPolyTime.encoding_comp
    growth := fun req =>
      16 * ((mulOTPartyPort.query (mulOTPartyPort.queryDecoder.decode req)).length +
        (mulOTBackPort.query (mulOTBackPort.queryDecoder.decode req)).length) + 64
    growth_poly := ((PolyBounded.const 16).mul
      (mulOTPartyPort.queryDecoder.computableInPolyTime.polyBounded_length.add
        mulOTBackPort.queryDecoder.computableInPolyTime.polyBounded_length)).add (.const 64)
    preserve_onInput := fun req s result hres => by
      simp only [fMulOTWord, StateT.run, ProbComp.eval_pure] at hres
      obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := result)).mp hres
      exact (length_mulOT_stepInput_le _ s).trans (by dsimp only; omega)
    preserve_onBackdoor := fun req s result hres => by
      simp only [fMulOTWord, StateT.run, ProbComp.eval_pure] at hres
      obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := result)).mp hres
      exact (length_mulOT_stepBackdoor_le _ s).trans (by dsimp only; omega) }

/-- In the word-port UC model over `(mulOTPartyPort, mulOTBackPort)`, `fMulOTWord len` is uniform
strict PPT whenever `len` is computable in polynomial time from unary `κ` to unary `len κ`. -/
theorem fMulOTWord_isPPT {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    (fMulOTWord len).IsPPT mulOTPartyPort mulOTBackPort :=
  ⟨fMulOTWordCert hlen⟩

private theorem length_corruptRouter_fMulOTWord_party_le {len : ℕ → ℕ} (p : PPTParam 2)
    (i : Fin 2) (x : SubSessionInput MulOTSID (OTInput (List Bool))) (s : MulOTWordState)
    (r : Option (OTOutput (List Bool))) (s' : MulOTWordState)
    (hy : (r, s') ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
      (((UC.corruptRouter p.corrupted
        ((fMulOTWord len).toProtocol p.secParam p.corrupted)).handle (.inl (i, x))).run s))) :
    (mulOTPartyPort.reply r).length ≤
      (encMulOTWordState s).length + 16 * (mulOTPartyPort.query (i, x)).length + 64 ∧
    (encMulOTWordState s').length ≤
      (encMulOTWordState s).length + 16 * (mulOTPartyPort.query (i, x)).length + 64 := by
  by_cases hi : i ∈ p.corrupted
  · simp only [UC.corruptRouter, IdealFunctionality.toProtocol, fMulOTWord, hi,
      ↓reduceIte, StateT.run_pure, ProbOracleComp.lowerWith_pure] at hy
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hy)
    exact ⟨Nat.zero_le _, by omega⟩
  · dsimp only [UC.corruptRouter, UC.routeCorrupt, IdealFunctionality.toProtocol, fMulOTWord,
      StateT.run] at hy
    simp only [hi, ↓reduceIte, ProbOracleComp.sample_pure, ProbOracleComp.lowerWith_pure] at hy
    obtain ⟨hr, hs⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hy)
    have hrep := hr ▸ length_reply_mulOT_stepInput_le (i, x) s
    have hst := hs ▸ length_mulOT_stepInput_le (i, x) s
    exact ⟨by omega, by omega⟩

private theorem length_corruptRouter_fMulOTWord_net_le {len : ℕ → ℕ} (p : PPTParam 2)
    (nq : RoutedNetQ 2 (SubSessionInput MulOTSID (OTInput (List Bool)))
      (SubSessionBackdoor MulOTSID OTBackdoor))
    (s : MulOTWordState) (r : RoutedNetR (OTOutput (List Bool)) OTBackdoorReply)
    (s' : MulOTWordState)
    (hy : (r, s') ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
      (((UC.corruptRouter p.corrupted
        ((fMulOTWord len).toProtocol p.secParam p.corrupted)).handle (.inr nq)).run s))) :
    ((WordPort.sum mulOTPartyPort mulOTBackPort).reply r).length ≤
      (encMulOTWordState s).length +
        16 * ((WordPort.sum mulOTPartyPort mulOTBackPort).query nq).length + 64 ∧
    (encMulOTWordState s').length ≤
      (encMulOTWordState s).length +
        16 * ((WordPort.sum mulOTPartyPort mulOTBackPort).query nq).length + 64 := by
  rcases nq with ⟨i, x⟩ | bq
  · by_cases hi : i ∈ p.corrupted
    · dsimp only [UC.corruptRouter, UC.routeNet, IdealFunctionality.toProtocol, fMulOTWord] at hy
      simp only [hi, ↓reduceIte, StateT.run_map] at hy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hy)
      have hrep := length_reply_mulOT_stepInput_le (i, x) s
      have hst := length_mulOT_stepInput_le (i, x) s
      dsimp only at hrep hst
      simp only [WordPort.sum, encSum_inl, List.length_cons]
      exact ⟨by omega, by omega⟩
    · simp only [UC.corruptRouter, UC.routeNet, IdealFunctionality.toProtocol, fMulOTWord, hi,
        ↓reduceIte, StateT.run_pure, ProbOracleComp.lowerWith_pure] at hy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hy)
      have hnone : ((WordPort.sum mulOTPartyPort mulOTBackPort).reply (.inl none)).length = 1 := rfl
      exact ⟨by omega, by omega⟩
  · dsimp only [UC.corruptRouter, UC.routeNet, IdealFunctionality.toProtocol, fMulOTWord] at hy
    simp only [StateT.run_map] at hy
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hy)
    have hrep := length_reply_mulOT_stepBackdoor_le bq s
    have hst := length_mulOT_stepBackdoor_le bq s
    simp only [WordPort.sum, encSum_inr, List.length_cons]
    exact ⟨by omega, by omega⟩

/-- Uniform strict-PPT certificate for `corruptRouter C ((fMulOTWord len).toProtocol κ C)` with
explicit linear-in-request reply and encoded-state growth bounds for downstream
`PPTCertificate.isPPT_comp_of_steady` consumers. -/
theorem fMulOTWord_exists_linear_cert {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    ∃ cert : PPTCertificate
      (fun κ C => UC.corruptRouter C ((fMulOTWord len).toProtocol κ C))
      WordInterface.empty
      (WordInterface.protocol mulOTPartyPort (WordPort.sum mulOTPartyPort mulOTBackPort)),
      ∀ (p : PPTParam 2) q s
        (y : protocolSpec 2 (SubSessionInput MulOTSID (OTInput (List Bool))) (OTOutput (List Bool))
          (RoutedNetQ 2 (SubSessionInput MulOTSID (OTInput (List Bool)))
            (SubSessionBackdoor MulOTSID OTBackdoor))
          (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply) q ×
          ((fMulOTWord len).toProtocol p.secParam p.corrupted).State),
        y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
          (((UC.corruptRouter p.corrupted
            ((fMulOTWord len).toProtocol p.secParam p.corrupted)).handle q).run s)) →
        ((WordInterface.protocol mulOTPartyPort
            (WordPort.sum mulOTPartyPort mulOTBackPort)).reply q y.1).length ≤
          ((cert.codec p.secParam p.corrupted).enc s).length +
            16 * ((WordInterface.protocol mulOTPartyPort
              (WordPort.sum mulOTPartyPort mulOTBackPort)).request q).length + 64 ∧
        ((cert.codec p.secParam p.corrupted).enc y.2).length ≤
          ((cert.codec p.secParam p.corrupted).enc s).length +
            16 * ((WordInterface.protocol mulOTPartyPort
              (WordPort.sum mulOTPartyPort mulOTBackPort)).request q).length + 64 := by
  have hparty : ComputableInPolyTime (fun w => (mulOTPartyPort.queryDecoder.decode w).1)
      encBits (encFinite (Fin 2)) :=
    (ComputableInPolyTime.of_finite (fun i : Fin 2 => i)).comp
      ((ComputableInPolyTime.fst _ _).comp mulOTPartyPort.queryDecoder.computableInPolyTime)
  refine ⟨(fMulOTWordCert hlen).toProtocol.routeCorrupt hparty, fun p q s y hy => ?_⟩
  rcases y with ⟨r, s'⟩
  rcases q with ⟨i, x⟩ | nq
  · exact length_corruptRouter_fMulOTWord_party_le p i x s r s' hy
  · exact length_corruptRouter_fMulOTWord_net_le p nq s r s' hy

/-! ### Checked non-vacuity and boundary witnesses -/

/- Concrete lazy-normalization trace: truncation, `false`-padding, write-once send, explicit abort,
and disjoint-`MulOTSID` session isolation. -/
private example :
    let sid0 : MulOTSID := ⟨⟨0, 1, 2, 3⟩, 0, 0⟩
    let sid1 : MulOTSID := ⟨⟨0, 1, 2, 3⟩, 0, 1⟩
    let s0 : MulOTWordState := { msgLen := 3 }
    let s1 := (s0.stepInput 0 ⟨sid0, .send ⟨[true, false, true, true], [true]⟩⟩).2
    let s2 := (s1.stepInput 0 ⟨sid0, .send ⟨[false], [false]⟩⟩).2
    let s3 := (s2.stepInput 1 ⟨sid0, .choose true⟩).2
    let s4 := (s3.stepBackdoor ⟨sid0, .deliver⟩).2
    let s5 := (s4.stepBackdoor ⟨sid1, .abort⟩).2
    let sTrunc := ((s2.stepInput 1 ⟨sid0, .choose false⟩).2.stepBackdoor ⟨sid0, .deliver⟩).2
    (s5.stepInput 1 ⟨sid0, .query⟩).1 = some (.delivered [true, false, false]) ∧
      (sTrunc.stepInput 1 ⟨sid0, .query⟩).1 = some (.delivered [true, false, true]) ∧
      (s5.stepInput 1 ⟨sid1, .query⟩).1 = some .aborted :=
  ⟨rfl, rfl, rfl⟩

/- `fMulOTWord_isPPT` instantiates on both `mulOTLen` and the zero-length boundary `fun _ => 0`. -/
private example :
    (fMulOTWord mulOTLen).IsPPT mulOTPartyPort mulOTBackPort ∧
      (fMulOTWord (fun _ => 0)).IsPPT mulOTPartyPort mulOTBackPort := by
  refine ⟨fMulOTWord_isPPT ?_, fMulOTWord_isPPT (.const 0)⟩
  realize_ppt [mulOTLen, mulCheckReps]

end Cslib.Crypto.Protocols.UC

end
