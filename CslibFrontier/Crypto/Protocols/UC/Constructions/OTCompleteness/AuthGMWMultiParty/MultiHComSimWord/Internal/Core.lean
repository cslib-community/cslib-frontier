/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComSim
public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment.WordState2
import CslibFrontier.Foundations.Data.List.LookupUpdate

/-!
# Internal Word-State Representation and Simulation for `multiHComSimWord`

Internal module backing `multiHComSimWord` (#1212). Defines the list-backed and
`HCom2WordState`-backed state `MultiHComSimWordState n`, its computable transition functions
`handleOuterWord` and `handleSimWord`, and the exact step-level simulation theorems
`toSimState_init` and `handleSimWord_map_state` against `multiHComSim n cap`.

External callers should import `MultiHComSimWord` rather than this module.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.MultiHComSimWord.Internal

open Cslib.Probability
open Cslib.ForMathlib.List (contains_cons_eq_functionUpdate lookup_cons_eq_functionUpdate)

/-- Statically routed ideal-network query type of `fMultiHCom n cap`. -/
abbrev IdealQ (n : ℕ) := RoutedNetQ n (MultiHComInput n) (MultiHComBackdoor n)

/-- Statically routed ideal-network reply type of `fMultiHCom n cap`. -/
abbrev IdealR (n : ℕ) := RoutedNetR (MultiHComOutput n) (Option (MultiHComOutput n))

/-- Finite table of simulated pairwise `fHCom2` word states indexed by `Fin (pairCount n)`. -/
abbrev SimSubState (n : ℕ) := Fin (pairCount n) → HCom2WordState

/-- Finite-word-encodable counterpart of `MultiHComSimState n`, storing transcript and lifecycle
maps as prepend-only lists and simulated pairwise `fHCom2` sessions as `HCom2WordState` values. -/
structure MultiHComSimWordState (n : ℕ) : Type where
  /-- Recorded public mask acknowledgements (`pub.pubAckMask`). -/
  pubAckMask : List (VerKey n) := []
  /-- Recorded public challenge bits (`pub.challenge`), newest entry first. -/
  challenge : List (CheckKey n × Bool) := []
  /-- Recorded public response bits (`pub.response`), newest entry first. -/
  response : List (CheckKey n × Bool) := []
  /-- Recorded public check verifications (`pub.pubVer`). -/
  pubVer : List (VerKey n) := []
  /-- Honest `(sender, id)` data slots committed to all peers. -/
  dataCommitted : List (Fin n × ℕ) := []
  /-- Honest check keys whose mask slot was committed to all peers. -/
  maskCommitted : List (CheckKey n) := []
  /-- Honest `(sender, ids)` linear openings sent to all peers. -/
  openSent : List (Fin n × List ℕ) := []
  /-- Honest `(receiver, sender, id)` commitment deliveries. -/
  comDelivered : List (Fin n × Fin n × ℕ) := []
  /-- Honest `(receiver, sender, ids)` opening deliveries. -/
  openDelivered : List (Fin n × Fin n × List ℕ) := []
  /-- Senders whose bank has been aborted. -/
  aborted : List (Fin n) := []
  /-- Simulated pairwise `fHCom2` word-state table. -/
  hm : SimSubState n
  deriving DecidableEq

/-- Interpret a simulated pairwise word-state table as `MultiHComSubState n`. -/
def toSubState {n : ℕ} (hm : SimSubState n) : MultiHComSubState n :=
  fun e => (hm e).toHCom2State

/-- Interpret a `MultiHComSimWordState n` as the abstract `MultiHComSimState n`. -/
def MultiHComSimWordState.toSimState {n : ℕ} (s : MultiHComSimWordState n) :
    MultiHComSimState n where
  pub :=
    { pubAckMask := fun vk => s.pubAckMask.contains vk
      challenge := fun ck => s.challenge.lookup ck
      response := fun ck => s.response.lookup ck
      pubVer := fun vk => s.pubVer.contains vk }
  dataCommitted := fun p => s.dataCommitted.contains p
  maskCommitted := fun ck => s.maskCommitted.contains ck
  openSent := fun p => s.openSent.contains p
  comDelivered := fun p => s.comDelivered.contains p
  openDelivered := fun p => s.openDelivered.contains p
  aborted := fun i => s.aborted.contains i
  hm := toSubState s.hm

/-- Initial word state with empty transcript/lifecycle lists and every pairwise bank at capacity
`c`. -/
def MultiHComSimWordState.init (n c : ℕ) : MultiHComSimWordState n :=
  { hm := fun _ => HCom2WordState.init c }

/-- Total wrapper around `findPair`, returning `none` when `i = j`. -/
def findPair? {n : ℕ} (i j : Fin n) : Option (Fin (pairCount n)) :=
  if h : i ≠ j then some (findPair i j h) else none

/-- Word-state counterpart of `pairSubQueryReply`, returning `none` when `i = j`. -/
def pairSubQueryReplyWord {n : ℕ} (hm : SimSubState n) (i j : Fin n) (x : HComInput) :
    Option HComOutput :=
  match findPair? i j with
  | some e => ((hm e).stepInput (pairRoleOf i j) x).1
  | none => none

/-- Word-state counterpart of `(pairSubBit ...).getD false`, returning `false` when
`sender = r`. -/
def pairSubBitWord {n : ℕ} (hm : SimSubState n) (sender r : Fin n) (slot : ℕ) : Bool :=
  match findPair? sender r with
  | some e => (((hm e).bank (pairRoleOf sender r)).bits.lookup slot).getD false
  | none => false

/-- Word-state counterpart of `applySenderAllPeers`. -/
def applySenderAllPeersWord {n : ℕ} (sender : Fin n) (x : HComInput)
    (hm : SimSubState n) : SimSubState n :=
  fun e =>
    match pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) sender with
    | some role => ((hm e).stepInput role x).2
    | none => hm e

/-- Prepend `(ids, v)` to the `opened` list of `role`'s bank inside `st`. -/
def hcom2SetOpened (st : HCom2WordState) (role : Fin 2) (ids : List ℕ) (v : Bool) :
    HCom2WordState :=
  st.setBank role { st.bank role with opened := (ids, v) :: (st.bank role).opened }

/-- Word-state counterpart of `setOpenedAllPeers`. -/
def setOpenedAllPeersWord {n : ℕ} (sender : Fin n) (ids : List ℕ) (v : Bool)
    (hm : SimSubState n) : SimSubState n :=
  fun e =>
    match pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) sender with
    | some role => hcom2SetOpened (hm e) role ids v
    | none => hm e

/-- Word-state counterpart of `stepPairSubRouted`. -/
def stepPairSubRoutedWord {n : ℕ} (C : Finset (Fin n)) (e : Fin (pairCount n))
    (subQ : RoutedNetQ n HComInput HCom2Backdoor) (st : HCom2WordState) :
    RoutedNetR HComOutput (Option HComOutput) × HCom2WordState :=
  routedPure C
    (fun i x s =>
      match pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
      | some role => s.stepInput role x
      | none => (none, s))
    (fun bq s => s.stepBackdoor bq) subQ st

/-- Word-state counterpart of `allAckMask`. -/
def allAckMaskWord {n : ℕ} (s : MultiHComSimWordState n) (ck : CheckKey n) : Bool :=
  (List.finRange n).all fun j => if j = ck.sender then true else s.pubAckMask.contains ⟨j, ck⟩

/-- Word-state counterpart of `canDeliverCommit`. -/
def canDeliverCommitWord {n : ℕ} (κ : ℕ) (s : MultiHComSimWordState n)
    (sender : Fin n) (slot : ℕ) : Bool :=
  (List.finRange n).all fun j =>
    if j = sender then true
    else (List.finRange n).all fun k =>
      if k = sender then true
      else (List.range (κ + 1)).all fun t =>
        let vk : VerKey n := ⟨j, ⟨sender, slot, k, t⟩⟩
        s.pubAckMask.contains vk && s.pubVer.contains vk

/-- Guard determining whether `ackMask vk` records `vk` in `pubAckMask`. -/
def ackMaskReady {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (vk : VerKey n)
    (s : MultiHComSimWordState n) : Bool :=
  let ck := vk.check
  let ds := multiHComDataSlot n κ ck.id
  let ms := multiHComMaskSlot κ ck.id ck.challenger ck.round
  decide (vk.verifier ≠ ck.sender) && ck.valid κ c && !s.pubAckMask.contains vk &&
    (decide (vk.verifier ∈ C) ||
      (decide (pairSubQueryReplyWord s.hm vk.verifier ck.sender (.queryCommit ds) =
          some (.committed ds)) &&
        decide (pairSubQueryReplyWord s.hm vk.verifier ck.sender (.queryCommit ms) =
          some (.committed ms))))

/-- Guard determining whether `verifyCheck vk` records `vk` in `pubVer`. -/
def verifyCheckReady {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (vk : VerKey n)
    (s : MultiHComSimWordState n) : Bool :=
  let ck := vk.check
  let ch? := s.challenge.lookup ck
  let z? := s.response.lookup ck
  let ids := multiHComCheckIds κ ck.id ck.challenger ck.round (ch?.getD false)
  decide (vk.verifier ≠ ck.sender) && ck.valid κ c && !s.pubVer.contains vk &&
    ch?.isSome && z?.isSome &&
    (decide (vk.verifier ∈ C) ||
      decide (pairSubQueryReplyWord s.hm vk.verifier ck.sender (.queryOpen ids) =
        some (.openedLin ids (z?.getD false))))

/-- Extract the opened bit from a matching `.inr (some (.openedLin sender ids v))` ideal reply. -/
def extractOpenedReply {n : ℕ} (sender : Fin n) (ids : List ℕ) : IdealR n → Option Bool
  | .inr (some (.openedLin sender' ids' v)) =>
    if sender' = sender && ids' = ids then some v else none
  | _ => none

/-- Map a list of commitment indices to their pairwise data-slot indices. -/
def mapDataSlots (n κ : ℕ) (ids : List ℕ) : List ℕ :=
  ids.map (multiHComDataSlot n κ)

/-- Guard determining whether `deliverOpen r sender ids` forwards an opening delivery. -/
def deliverOpenReady {n : ℕ} (κ : ℕ) (C : Finset (Fin n)) (r sender : Fin n)
    (ids : List ℕ) (s : MultiHComSimWordState n) : Bool :=
  let mapped := mapDataSlots n κ ids
  decide (r ≠ sender) && decide (r ∉ C) && !s.aborted.contains sender &&
    !s.openDelivered.contains (r, sender, ids) &&
    ids.all (fun slot => s.comDelivered.contains (r, sender, slot)) &&
    (extractPairOpened mapped (pairSubQueryReplyWord s.hm r sender (.queryOpen mapped))).isSome

/-- Word-state handler for outer scheduling queries `MultiHComNetQ n`. -/
def handleOuterWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (q : MultiHComNetQ n)
    (s : MultiHComSimWordState n) :
    ProbOracleComp (netSpec (IdealQ n) (IdealR n)) (MultiHComNetR × MultiHComSimWordState n) :=
  match q with
  | .commitData sender slot =>
    if decide (sender ∉ C) && decide (slot < c) && !s.dataCommitted.contains (sender, slot) then do
      let res ← queryNet (NetR := IdealR n) (.inr (.queryCommit sender slot))
      pure (.ack,
        if res = .inr (some (.committed sender slot)) then
          { s with
            dataCommitted := (sender, slot) :: s.dataCommitted
            hm := applySenderAllPeersWord sender
              (.commit (multiHComDataSlot n κ slot) false) s.hm }
        else s)
    else pure (.ack, s)
  | .commitMask ck =>
    pure (.ack,
      if decide (ck.sender ∉ C) && ck.valid κ c && s.dataCommitted.contains (ck.sender, ck.id) &&
          !s.maskCommitted.contains ck then
        { s with
          maskCommitted := ck :: s.maskCommitted
          hm := applySenderAllPeersWord ck.sender
            (.commit (multiHComMaskSlot κ ck.id ck.challenger ck.round) false) s.hm }
      else s)
  | .ackMask vk =>
    pure (.ack, if ackMaskReady κ c C vk s then { s with pubAckMask := vk :: s.pubAckMask } else s)
  | .sampleChallenge ck cCorrupt =>
    if ck.valid κ c && (s.challenge.lookup ck).isNone && allAckMaskWord s ck then
      if ck.challenger ∈ C then
        pure (.pubBit (some cCorrupt), { s with challenge := (ck, cCorrupt) :: s.challenge })
      else do
        let ch ← ProbOracleComp.sample unifBool
        pure (.pubBit (some ch), { s with challenge := (ck, ch) :: s.challenge })
    else pure (.pubBit (s.challenge.lookup ck), s)
  | .respondCheck ck zCorrupt =>
    if ck.valid κ c && (s.response.lookup ck).isNone then
      let ch? := s.challenge.lookup ck
      if ch?.isSome then
        if ck.sender ∈ C then
          pure (.pubBit (some zCorrupt), { s with response := (ck, zCorrupt) :: s.response })
        else if s.dataCommitted.contains (ck.sender, ck.id) && s.maskCommitted.contains ck then do
          let z ← ProbOracleComp.sample unifBool
          pure (.pubBit (some z),
            { s with
              response := (ck, z) :: s.response
              hm := setOpenedAllPeersWord ck.sender
                (multiHComCheckIds κ ck.id ck.challenger ck.round (ch?.getD false)) z s.hm })
        else pure (.pubBit none, s)
      else pure (.pubBit none, s)
    else pure (.pubBit (s.response.lookup ck), s)
  | .verifyCheck vk =>
    pure (.ack, if verifyCheckReady κ c C vk s then { s with pubVer := vk :: s.pubVer } else s)
  | .deliverCommit r sender slot =>
    if decide (r ≠ sender) && decide (r ∉ C) && decide (slot < c) && !s.aborted.contains sender &&
        !s.comDelivered.contains (r, sender, slot) && canDeliverCommitWord κ s sender slot then
      let s' := { s with comDelivered := (r, sender, slot) :: s.comDelivered }
      if sender ∈ C then do
        let b := pairSubBitWord s.hm sender r (multiHComDataSlot n κ slot)
        let _ ← queryNet (NetR := IdealR n) (.inl (sender, .commit slot b))
        let _ ← queryNet (NetR := IdealR n) (.inr (.deliverCommit sender slot r))
        pure (.ack, s')
      else do
        let _ ← queryNet (NetR := IdealR n) (.inr (.deliverCommit sender slot r))
        pure (.ack, s')
    else pure (.ack, s)
  | .execOpen sender ids =>
    if decide (sender ∉ C) && !s.openSent.contains (sender, ids) &&
        ids.all (fun slot => s.dataCommitted.contains (sender, slot)) then do
      let res ← queryNet (NetR := IdealR n) (.inr (.queryOpen sender ids))
      let v? := extractOpenedReply sender ids res
      pure (.ack,
        if v?.isSome then
          { s with
            openSent := (sender, ids) :: s.openSent
            hm := setOpenedAllPeersWord sender (mapDataSlots n κ ids) (v?.getD false) s.hm }
        else s)
    else pure (.ack, s)
  | .deliverOpen r sender ids =>
    if deliverOpenReady κ C r sender ids s then
      let s' := { s with openDelivered := (r, sender, ids) :: s.openDelivered }
      if sender ∈ C then do
        let _ ← queryNet (NetR := IdealR n) (.inl (sender, .openLin ids))
        let _ ← queryNet (NetR := IdealR n) (.inr (.deliverOpen sender ids r))
        pure (.ack, s')
      else do
        let _ ← queryNet (NetR := IdealR n) (.inr (.deliverOpen sender ids r))
        pure (.ack, s')
    else pure (.ack, s)
  | .abort sender => do
    let _ ← queryNet (NetR := IdealR n) (.inr (.abort sender))
    pure (.ack, { s with aborted := sender :: s.aborted })

/-- Word-state handler for statically routed real-network queries `MultiHComRealQ n`. -/
def handleSimWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (q : MultiHComRealQ n)
    (s : MultiHComSimWordState n) :
    ProbOracleComp (netSpec (IdealQ n) (IdealR n)) (MultiHComRealR n × MultiHComSimWordState n) :=
  match q with
  | .inl _ => pure (.inl none, s)
  | .inr (.sub e subQ) =>
    let res := stepPairSubRoutedWord C e subQ (s.hm e)
    pure (.inr (.inr res.1), { s with hm := Function.update s.hm e res.2 })
  | .inr (.outer nq) => do
    let res ← handleOuterWord κ c C nq s
    pure (.inr (.inl res.1), res.2)

/-! ### Exact step-level simulation -/

/-- `MultiHComSimWordState.init` projects to the initial state of `multiHComSim`. -/
theorem toSimState_init (n c : ℕ) :
    (MultiHComSimWordState.init n c).toSimState = { hm := fun _ => HCom2State.init c } :=
  MultiHComSimState.ext rfl rfl rfl rfl rfl rfl rfl
    (funext fun _ => HCom2WordState.toHCom2State_init c)

private theorem pairSubQueryReplyWord_eq {n : ℕ} (hm : SimSubState n) {i j : Fin n} (hne : i ≠ j)
    (x : HComInput) :
    pairSubQueryReplyWord hm i j x = pairSubQueryReply (toSubState hm) i j hne x := by
  dsimp only [pairSubQueryReplyWord, findPair?, pairSubQueryReply, toSubState]
  rw [dite_eq_left hne]
  exact congrArg Prod.fst (HCom2WordState.stepInput_toHCom2State (pairRoleOf i j) x _)

private theorem pairSubBitWord_eq {n : ℕ} (hm : SimSubState n) {sender r : Fin n}
    (hne : sender ≠ r) (slot : ℕ) :
    pairSubBitWord hm sender r slot =
      (pairSubBit (toSubState hm) sender r hne slot).getD false := by
  dsimp only [pairSubBitWord, findPair?]
  rw [dite_eq_left hne]
  rfl

private theorem toSubState_applySenderAllPeersWord {n : ℕ} (sender : Fin n) (x : HComInput)
    (hm : SimSubState n) :
    toSubState (applySenderAllPeersWord sender x hm) =
      applySenderAllPeers sender x (toSubState hm) := by
  funext e
  dsimp only [toSubState, applySenderAllPeersWord, applySenderAllPeers]
  cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) sender with
  | none => rfl
  | some role => exact congrArg Prod.snd (HCom2WordState.stepInput_toHCom2State role x (hm e))

private theorem toHCom2State_setOpened (st : HCom2WordState) (role : Fin 2) (ids : List ℕ)
    (v : Bool) :
    (hcom2SetOpened st role ids v).toHCom2State =
      { bank := Function.update st.toHCom2State.bank role
          { st.toHCom2State.bank role with
            opened := Function.update (st.toHCom2State.bank role).opened ids (some v) } } := by
  refine congrArg HCom2State.mk (funext fun j => ?_)
  fin_cases role <;> fin_cases j <;>
    first
    | rfl
    | exact HComState.ext rfl rfl rfl (lookup_cons_eq_functionUpdate ids v _) rfl rfl

private theorem toSubState_setOpenedAllPeersWord {n : ℕ} (sender : Fin n) (ids : List ℕ) (v : Bool)
    (hm : SimSubState n) :
    toSubState (setOpenedAllPeersWord sender ids v hm) =
      setOpenedAllPeers sender ids v (toSubState hm) := by
  funext e
  dsimp only [toSubState, setOpenedAllPeersWord, setOpenedAllPeers]
  cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) sender with
  | none => rfl
  | some role => exact toHCom2State_setOpened (hm e) role ids v

private theorem stepPairSubRoutedWord_toHCom2State {n : ℕ} (C : Finset (Fin n))
    (e : Fin (pairCount n)) (subQ : RoutedNetQ n HComInput HCom2Backdoor) (st : HCom2WordState) :
    Prod.map id HCom2WordState.toHCom2State (stepPairSubRoutedWord C e subQ st) =
      stepPairSubRouted C e subQ st.toHCom2State := by
  rcases subQ with ⟨i, x⟩ | bq
  · simp only [stepPairSubRoutedWord, stepPairSubRouted, routedPure_inl]
    split_ifs
    · cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
      | none => rfl
      | some role =>
        dsimp only [Prod.map_apply, id_eq]
        have h := HCom2WordState.stepInput_toHCom2State role x st
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        exact Prod.ext (congrArg Sum.inl h1) h2
    · rfl
  · simp only [stepPairSubRoutedWord, stepPairSubRouted, routedPure_inr, Prod.map_apply, id_eq]
    have h := HCom2WordState.stepBackdoor_toHCom2State bq st
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (congrArg Sum.inr h1) h2

private theorem toSubState_update {n : ℕ} (hm : SimSubState n) (e : Fin (pairCount n))
    (st : HCom2WordState) :
    toSubState (Function.update hm e st) = Function.update (toSubState hm) e st.toHCom2State := by
  funext e'
  by_cases h : e' = e
  · subst h
    simp only [toSubState, Function.update_self]
  · simp only [toSubState, Function.update_of_ne h]

private theorem handleOuter_ackMask_map_state {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (s : MultiHComSimWordState n) (vk : VerKey n) :
    ((multiHComSim n cap κ C).handle (.inr (.outer (.ackMask vk)))).run s.toSimState =
      Prod.map id MultiHComSimWordState.toSimState <$>
        handleSimWord κ (cap κ) C (.inr (.outer (.ackMask vk))) s := by
  dsimp only [multiHComSim, handleSimWord, handleOuterWord, StateT.run, ackMaskReady]
  by_cases hne : vk.verifier ≠ vk.check.sender
  · simp only [dite_eq_left hne, decide_eq_true hne, Bool.true_and,
      pairSubQueryReplyWord_eq s.hm hne]
    dsimp only [MultiHComSimWordState.toSimState, MultiHComPubState.setAckMask]
    by_cases hv : (vk.check.valid κ (cap κ) && !s.pubAckMask.contains vk) = true
    · by_cases hC : vk.verifier ∈ C
      · simp only [hv, hC, decide_true, Bool.true_or, Bool.true_and, ↓reduceIte, pure_bind,
          map_pure, Prod.map_apply, id_eq, MultiHComSimWordState.toSimState,
          contains_cons_eq_functionUpdate]
      · simp only [hv, hC, decide_false, Bool.false_or, Bool.true_and, Bool.and_eq_true,
          decide_eq_true_eq, ↓reduceIte]
        by_cases hp :
            pairSubQueryReply (toSubState s.hm) vk.verifier vk.check.sender hne
                (.queryCommit (multiHComDataSlot n κ vk.check.id)) =
              some (.committed (multiHComDataSlot n κ vk.check.id)) ∧
            pairSubQueryReply (toSubState s.hm) vk.verifier vk.check.sender hne
                (.queryCommit (multiHComMaskSlot κ vk.check.id vk.check.challenger
                  vk.check.round)) =
              some (.committed (multiHComMaskSlot κ vk.check.id vk.check.challenger
                vk.check.round))
        · simp only [ite_eq_left hp, pure_bind, map_pure, Prod.map_apply, id_eq,
            MultiHComSimWordState.toSimState, contains_cons_eq_functionUpdate]
          rw [ite_eq_left ⟨decide_eq_true hp.1, decide_eq_true hp.2⟩, pure_bind]
        · simp only [ite_eq_right hp, pure_bind, map_pure, Prod.map_apply, id_eq,
            MultiHComSimWordState.toSimState]
          rw [ite_eq_right (fun h => hp ⟨decide_eq_true_eq.mp h.1, decide_eq_true_eq.mp h.2⟩),
            pure_bind]
    · simp only [hv, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind, map_pure,
        Prod.map_apply, id_eq, MultiHComSimWordState.toSimState]
  · simp only [dite_eq_right hne, decide_eq_false hne, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, pure_bind, map_pure, Prod.map_apply, id_eq]

private theorem handleOuter_verifyCheck_map_state {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (s : MultiHComSimWordState n) (vk : VerKey n) :
    ((multiHComSim n cap κ C).handle (.inr (.outer (.verifyCheck vk)))).run s.toSimState =
      Prod.map id MultiHComSimWordState.toSimState <$>
        handleSimWord κ (cap κ) C (.inr (.outer (.verifyCheck vk))) s := by
  dsimp only [multiHComSim, handleSimWord, handleOuterWord, StateT.run, verifyCheckReady]
  by_cases hne : vk.verifier ≠ vk.check.sender
  · simp only [dite_eq_left hne, decide_eq_true hne, Bool.true_and,
      pairSubQueryReplyWord_eq s.hm hne]
    dsimp only [MultiHComSimWordState.toSimState, MultiHComPubState.setVer]
    by_cases hv : (vk.check.valid κ (cap κ) && !s.pubVer.contains vk) = true
    · match hch : s.challenge.lookup vk.check, hz : s.response.lookup vk.check with
      | none, none =>
        simp only [hv, Option.isSome_none, Bool.and_false, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, pure_bind, map_pure, Prod.map_apply, id_eq,
          MultiHComSimWordState.toSimState]
      | none, some _ =>
        simp only [hv, Option.isSome_none, Bool.and_false, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, pure_bind, map_pure, Prod.map_apply, id_eq,
          MultiHComSimWordState.toSimState]
      | some _, none =>
        simp only [hv, Option.isSome_some, Option.isSome_none, Bool.and_false,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind, map_pure, Prod.map_apply,
          id_eq, MultiHComSimWordState.toSimState]
      | some ch, some z =>
        by_cases hC : vk.verifier ∈ C
        · simp only [hv, Option.isSome_some, hC, decide_true, Bool.true_or, Bool.true_and,
            ↓reduceIte, pure_bind, map_pure, Prod.map_apply, id_eq,
            MultiHComSimWordState.toSimState, contains_cons_eq_functionUpdate]
        · simp only [hv, Option.isSome_some, Option.getD_some, hC, decide_false,
            Bool.false_or, Bool.true_and, decide_eq_true_eq, ↓reduceIte]
          by_cases hp : pairSubQueryReply (toSubState s.hm) vk.verifier vk.check.sender hne
              (.queryOpen (multiHComCheckIds κ vk.check.id vk.check.challenger vk.check.round ch)) =
              some (.openedLin
                (multiHComCheckIds κ vk.check.id vk.check.challenger vk.check.round ch) z)
          · simp only [hp, ↓reduceIte, pure_bind, map_pure, Prod.map_apply, id_eq,
              MultiHComSimWordState.toSimState, contains_cons_eq_functionUpdate]
          · simp only [hp, ↓reduceIte, pure_bind, map_pure, Prod.map_apply, id_eq,
              MultiHComSimWordState.toSimState]
    · simp only [hv, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind, map_pure,
        Prod.map_apply, id_eq, MultiHComSimWordState.toSimState]
  · simp only [dite_eq_right hne, decide_eq_false hne, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, pure_bind, map_pure, Prod.map_apply, id_eq]

private theorem handleOuter_deliverCommit_map_state {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (s : MultiHComSimWordState n) (r sender : Fin n) (slot : ℕ) :
    ((multiHComSim n cap κ C).handle (.inr (.outer (.deliverCommit r sender slot)))).run
        s.toSimState =
      Prod.map id MultiHComSimWordState.toSimState <$>
        handleSimWord κ (cap κ) C (.inr (.outer (.deliverCommit r sender slot))) s := by
  dsimp only [multiHComSim, handleSimWord, handleOuterWord, StateT.run]
  by_cases hne : r ≠ sender
  · have hcd : canDeliverCommit κ s.toSimState.pub sender slot =
        canDeliverCommitWord κ s sender slot := rfl
    simp only [dite_eq_left hne, decide_eq_true hne, Bool.true_and,
      pairSubBitWord_eq s.hm hne.symm, hcd]
    dsimp only [MultiHComSimWordState.toSimState]
    by_cases hg : (decide (r ∉ C) && decide (slot < cap κ) && !s.aborted.contains sender &&
        !s.comDelivered.contains (r, sender, slot) && canDeliverCommitWord κ s sender slot) = true
    · by_cases hs : sender ∈ C <;>
        simp only [hg, hs, ↓reduceIte, bind_assoc, pure_bind, map_bind, map_pure, Prod.map_apply,
          id_eq, MultiHComSimWordState.toSimState, contains_cons_eq_functionUpdate]
    · simp only [hg, Bool.false_eq_true, ↓reduceIte, pure_bind, map_pure, Prod.map_apply, id_eq,
        MultiHComSimWordState.toSimState]
  · simp only [dite_eq_right hne, decide_eq_false hne, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, pure_bind, map_pure, Prod.map_apply, id_eq]

private theorem handleOuter_deliverOpen_map_state {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (s : MultiHComSimWordState n) (r sender : Fin n) (ids : List ℕ) :
    ((multiHComSim n cap κ C).handle (.inr (.outer (.deliverOpen r sender ids)))).run
        s.toSimState =
      Prod.map id MultiHComSimWordState.toSimState <$>
        handleSimWord κ (cap κ) C (.inr (.outer (.deliverOpen r sender ids))) s := by
  dsimp only [multiHComSim, handleSimWord, handleOuterWord, StateT.run, deliverOpenReady,
    mapDataSlots]
  by_cases hne : r ≠ sender
  · simp only [dite_eq_left hne, decide_eq_true hne, Bool.true_and,
      pairSubQueryReplyWord_eq s.hm hne]
    dsimp only [MultiHComSimWordState.toSimState]
    by_cases hg : (decide (r ∉ C) && !s.aborted.contains sender &&
        !s.openDelivered.contains (r, sender, ids) &&
        ids.all fun slot => s.comDelivered.contains (r, sender, slot)) = true
    · match hex : extractPairOpened (ids.map (multiHComDataSlot n κ))
          (pairSubQueryReply (toSubState s.hm) r sender hne
            (.queryOpen (ids.map (multiHComDataSlot n κ)))) with
      | none =>
        simp only [hg, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          pure_bind, map_pure, Prod.map_apply, id_eq, MultiHComSimWordState.toSimState]
      | some _ =>
        by_cases hs : sender ∈ C <;>
          simp only [hg, Option.isSome_some, Bool.and_true, hs, ↓reduceIte, bind_assoc,
            pure_bind, map_bind, map_pure, Prod.map_apply, id_eq,
            MultiHComSimWordState.toSimState, contains_cons_eq_functionUpdate]
    · simp only [hg, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind, map_pure,
        Prod.map_apply, id_eq, MultiHComSimWordState.toSimState]
  · simp only [dite_eq_right hne, decide_eq_false hne, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, pure_bind, map_pure, Prod.map_apply, id_eq]

private theorem handleOuter_respondCheck_map_state {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (s : MultiHComSimWordState n) (ck : CheckKey n) (zCorrupt : Bool) :
    ((multiHComSim n cap κ C).handle (.inr (.outer (.respondCheck ck zCorrupt)))).run
        s.toSimState =
      Prod.map id MultiHComSimWordState.toSimState <$>
        handleSimWord κ (cap κ) C (.inr (.outer (.respondCheck ck zCorrupt))) s := by
  dsimp only [multiHComSim, handleSimWord, handleOuterWord, StateT.run,
    MultiHComSimWordState.toSimState, MultiHComPubState.setResponse]
  cases hch : s.challenge.lookup ck with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;>
      simp only [pure_bind, map_pure, Prod.map_apply, id_eq, MultiHComSimWordState.toSimState]
  | some ch =>
    simp only [Option.isSome_some, Option.getD_some, ↓reduceIte]
    split_ifs <;>
      simp only [bind_assoc, pure_bind, map_bind, map_pure, Prod.map_apply, id_eq,
        MultiHComSimWordState.toSimState, lookup_cons_eq_functionUpdate,
        toSubState_setOpenedAllPeersWord]

private theorem handleOuter_execOpen_map_state {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (s : MultiHComSimWordState n) (sender : Fin n) (ids : List ℕ) :
    ((multiHComSim n cap κ C).handle (.inr (.outer (.execOpen sender ids)))).run s.toSimState =
      Prod.map id MultiHComSimWordState.toSimState <$>
        handleSimWord κ (cap κ) C (.inr (.outer (.execOpen sender ids))) s := by
  dsimp only [multiHComSim, handleSimWord, handleOuterWord, StateT.run, mapDataSlots,
    MultiHComSimWordState.toSimState]
  split_ifs
  · simp only [bind_assoc, pure_bind, map_bind, map_pure, Prod.map_apply, id_eq]
    refine bind_congr fun res => ?_
    rcases res with _ | (_ | (_ | ⟨sender', ids', v⟩ | _))
    · simp only [extractOpenedReply, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        pure_bind, MultiHComSimWordState.toSimState]
    · simp only [extractOpenedReply, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        pure_bind, MultiHComSimWordState.toSimState]
    · simp only [extractOpenedReply, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        pure_bind, MultiHComSimWordState.toSimState]
    · dsimp only [extractOpenedReply]
      by_cases heq : (decide (sender' = sender) && decide (ids' = ids)) = true
      · simp only [heq, ↓reduceIte, Option.isSome_some, Option.getD_some, pure_bind,
          MultiHComSimWordState.toSimState, contains_cons_eq_functionUpdate,
          toSubState_setOpenedAllPeersWord]
      · simp only [heq, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, pure_bind,
          MultiHComSimWordState.toSimState]
    · simp only [extractOpenedReply, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        pure_bind, MultiHComSimWordState.toSimState]
  · simp only [pure_bind, map_pure, Prod.map_apply, id_eq, MultiHComSimWordState.toSimState]

private theorem handleOuter_map_state {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (q : MultiHComNetQ n) (s : MultiHComSimWordState n) :
    ((multiHComSim n cap κ C).handle (.inr (.outer q))).run s.toSimState =
      Prod.map id MultiHComSimWordState.toSimState <$>
        handleSimWord κ (cap κ) C (.inr (.outer q)) s := by
  cases q with
  | ackMask vk => exact handleOuter_ackMask_map_state cap κ C s vk
  | verifyCheck vk => exact handleOuter_verifyCheck_map_state cap κ C s vk
  | deliverCommit r sender slot => exact handleOuter_deliverCommit_map_state cap κ C s r sender slot
  | deliverOpen r sender ids => exact handleOuter_deliverOpen_map_state cap κ C s r sender ids
  | respondCheck ck zCorrupt => exact handleOuter_respondCheck_map_state cap κ C s ck zCorrupt
  | execOpen sender ids => exact handleOuter_execOpen_map_state cap κ C s sender ids
  | commitData sender slot =>
    dsimp only [multiHComSim, handleSimWord, handleOuterWord, StateT.run,
      MultiHComSimWordState.toSimState]
    split_ifs
    · simp only [bind_assoc, pure_bind, map_bind, map_pure, Prod.map_apply, id_eq]
      refine bind_congr fun res => ?_
      split_ifs <;>
        simp only [pure_bind, MultiHComSimWordState.toSimState,
          contains_cons_eq_functionUpdate, toSubState_applySenderAllPeersWord]
    · simp only [pure_bind, map_pure, Prod.map_apply, id_eq, MultiHComSimWordState.toSimState]
  | commitMask ck =>
    dsimp only [multiHComSim, handleSimWord, handleOuterWord, StateT.run,
      MultiHComSimWordState.toSimState]
    split_ifs <;>
      simp only [pure_bind, map_pure, Prod.map_apply, id_eq, MultiHComSimWordState.toSimState,
        contains_cons_eq_functionUpdate, toSubState_applySenderAllPeersWord]
  | sampleChallenge ck cCorrupt =>
    dsimp only [multiHComSim, handleSimWord, handleOuterWord, StateT.run]
    have ha : allAckMask s.toSimState.pub ck = allAckMaskWord s ck := rfl
    simp only [ha]
    dsimp only [MultiHComSimWordState.toSimState, MultiHComPubState.setChallenge]
    by_cases hg : (ck.valid κ (cap κ) && (s.challenge.lookup ck).isNone &&
        allAckMaskWord s ck) = true
    · by_cases hC : ck.challenger ∈ C
      · simp only [hg, hC, ↓reduceIte, pure_bind, map_pure, Prod.map_apply, id_eq,
          MultiHComSimWordState.toSimState, lookup_cons_eq_functionUpdate]
      · simp only [hg, hC, ↓reduceIte, bind_assoc, pure_bind, map_bind, map_pure, Prod.map_apply,
          id_eq, MultiHComSimWordState.toSimState, lookup_cons_eq_functionUpdate]
    · simp only [hg, Bool.false_eq_true, ↓reduceIte, pure_bind, map_pure, Prod.map_apply, id_eq,
        MultiHComSimWordState.toSimState]
  | abort sender =>
    dsimp only [multiHComSim, handleSimWord, handleOuterWord, StateT.run,
      MultiHComSimWordState.toSimState]
    simp only [bind_assoc, pure_bind, map_bind, map_pure, Prod.map_apply, id_eq,
      MultiHComSimWordState.toSimState, contains_cons_eq_functionUpdate]

/-- Every activation of `handleSimWord` agrees with `multiHComSim` under `toSimState`, issuing the
exact same ideal-network queries and random-bit samples. -/
theorem handleSimWord_map_state {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (q : MultiHComRealQ n) (s : MultiHComSimWordState n) :
    ((multiHComSim n cap κ C).handle q).run s.toSimState =
      Prod.map id MultiHComSimWordState.toSimState <$>
        handleSimWord κ (cap κ) C q s := by
  rcases q with ⟨_, _⟩ | (nq | ⟨e, subQ⟩)
  · simp only [multiHComSim, handleSimWord, StateT.run, map_pure, Prod.map_apply, id_eq]
  · exact handleOuter_map_state cap κ C nq s
  · dsimp only [multiHComSim, handleSimWord, StateT.run]
    have hs := stepPairSubRoutedWord_toHCom2State C e subQ (s.hm e)
    simp only [map_pure, Prod.map_apply, id_eq]
    refine congrArg pure (Prod.ext ?_ ?_)
    · exact congrArg (fun r => Sum.inr (Sum.inr r)) (congrArg Prod.fst hs).symm
    · refine MultiHComSimState.ext rfl rfl rfl rfl rfl rfl rfl ?_
      change Function.update (toSubState s.hm) e _ = toSubState (Function.update s.hm e _)
      rw [toSubState_update]
      exact congrArg (Function.update (toSubState s.hm) e) (congrArg Prod.snd hs).symm

/- Executable word-state trace at `n = 3`: corrupt party `0` commits `true` at slot `0` on pairwise
session `0` (`(0, 1)`), and `pairSubBitWord` extracts `true` for peer `1` while returning `false`
for peer `2`. -/
private example :
    let s0 := MultiHComSimWordState.init 3 4
    let e0 : Fin (pairCount 3) := ⟨0, by decide⟩
    let res := stepPairSubRoutedWord ({0} : Finset (Fin 3)) e0 (.inl (0, .commit 0 true)) (s0.hm e0)
    let hm1 := Function.update s0.hm e0 res.2
    pairSubBitWord hm1 0 1 0 = true ∧ pairSubBitWord hm1 0 2 0 = false := by
  decide

end Cslib.Crypto.Protocols.UC.MultiHComSimWord.Internal

end
