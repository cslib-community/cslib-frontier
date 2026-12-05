/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.AllToAll
public import CslibFrontier.Crypto.Protocols.MPC.Broadcast
import Mathlib.Data.Fintype.Pi

/-!
# Concrete Delivery Integrity, View Non-Interference, and Tampering Breaks for All-to-All Channels

This module provides concrete `Game.SuccWithin` and `Game.IndistinguishableWithin` companions for
`CslibFrontier.Crypto.Protocols.MPC.AllToAll` (and its broadcast specialization
`CslibFrontier.Crypto.Protocols.MPC.Broadcast`):

1. **Concrete `0`-error delivery & output integrity (`Game.SuccWithin`):**
   - `allToAllDeliveryErrorGame`, `allToAll_delivery_succWithin`: lifts
     `evalWith_allToAllStepsWith` to `0`-error delivery integrity in any world `W` over arbitrary
     `{Within}`.
   - `allToAllOutputErrorGame`, `allToAll_output_succWithin`: lifts `evalWith_allToAllStepsWith`
     and `outputAt_allToAllStepsWith` to `0`-error output integrity over arbitrary `{Within}`.
   - `broadcastOutputErrorGame`, `broadcast_output_succWithin`: lifts `broadcastSteps`
     (`evalWith_broadcastSteps`, `outputAt_broadcastSteps`) to `0`-error broadcast output integrity.
2. **Concrete `0`-error coalition non-interference (`Game.IndistinguishableWithin`):**
   - `allToAllViewGame`, `allToAll_view_indistinguishableWithin_of_eq_on`: whenever two sending
     schedules `send₁, send₂` agree on all messages addressed to parties `i ∈ I`, the restricted
     coalition transcripts `I.restrict recv` are `(Within, 0)`-indistinguishable regardless of
     arbitrary differences on messages addressed outside `I`.
   - `allToAll_world_indistinguishableWithin`: because `allToAllStepsWith` makes no oracle queries,
     coalition views are `(Within, 0)`-indistinguishable across any two worlds `W₁, W₂`.
3. **Concrete corrupted-channel tampering refutations over arbitrary `{Within}`:**
   - `tamperedChannelSend`, `extractPairMsg`, `tamperedMsgDistinguisher`: models an adversary or
     corrupted relay replacing message `(s₀, r₀)` with `evilMsg` and explicitly reads round
     `(s₀, r₀)` from party `r₀`'s transcript.
   - `advantage_allToAllViewGame_tampered`, `not_allToAll_view_indistinguishableWithin_of_tamper`:
     exact `1`-advantage transcript break whenever `r₀ ∈ I` and `evilMsg ≠ send s₀ (st s₀) r₀`.
   - `corruptedChannelAllToAllErrorGame`, `alwaysTrueOutputCheck`,
     `not_allToAll_output_succWithin_of_tamper`: exact `1`-probability output integrity failure
     whenever replacing `(s₀, r₀)` changes `finish r₀`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.allToAllDeliveryErrorGame`,
  `Cslib.Crypto.Protocols.MPC.allToAllOutputErrorGame`,
  `Cslib.Crypto.Protocols.MPC.broadcastOutputErrorGame`: concrete integrity-failure games.
* `Cslib.Crypto.Protocols.MPC.allToAllViewGame`: concrete coalition received-transcript game.
* `Cslib.Crypto.Protocols.MPC.tamperedChannelSend`,
  `Cslib.Crypto.Protocols.MPC.extractPairMsg`,
  `Cslib.Crypto.Protocols.MPC.tamperedMsgDistinguisher`,
  `Cslib.Crypto.Protocols.MPC.corruptedChannelAllToAllErrorGame`: corrupted-channel witnesses.

## Main results

* `Cslib.Crypto.Protocols.MPC.allToAll_delivery_succWithin`,
  `Cslib.Crypto.Protocols.MPC.allToAll_output_succWithin`,
  `Cslib.Crypto.Protocols.MPC.broadcast_output_succWithin`: `0`-error integrity bounds.
* `Cslib.Crypto.Protocols.MPC.allToAll_view_indistinguishableWithin_of_eq_on`,
  `Cslib.Crypto.Protocols.MPC.allToAll_world_indistinguishableWithin`: `0`-error transcript
  non-interference and world independence.
* `Cslib.Crypto.Protocols.MPC.not_allToAll_view_indistinguishableWithin_of_tamper`,
  `Cslib.Crypto.Protocols.MPC.not_allToAll_output_succWithin_of_tamper`: arbitrary-`{Within}`
  channel-tampering refutations.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Probability Cslib.ProbComp Cslib.Crypto
open scoped ENNReal NNReal

section Helpers

/-- Extract the message sent by `s₀` to `r₀` in schedule `msgSchedule Msg L` from `r₀`'s received
transcript, returning `none` if `(s₀, r₀)` does not appear in `L`. -/
@[expose] def extractPairMsg {m : ℕ} {spec : MultiOracleSpec} {Msg : Type}
    (s₀ r₀ : Fin m) : (L : List (Fin m × Fin m)) →
    (msgSchedule (spec := spec) Msg L).Received r₀ → Option Msg
  | [], _ => none
  | (s, r) :: L, (hd, tl) =>
    if h : r₀ = r then
      if s = s₀ then some (hd h) else extractPairMsg s₀ r₀ L tl
    else extractPairMsg s₀ r₀ L tl

theorem mem_allPairs {m : ℕ} (s r : Fin m) : (s, r) ∈ allPairs m := by
  simp only [allPairs, List.mem_flatMap, List.mem_map]
  exact ⟨s, List.mem_finRange s, r, List.mem_finRange r, rfl⟩

/-- Extracting `(s₀, r₀)` from `receivedScheduleOfInbox r₀ inbox L` recovers `some (inbox s₀)`
whenever `(s₀, r₀) ∈ L`. -/
theorem extractPairMsg_receivedScheduleOfInbox {m : ℕ} {spec : MultiOracleSpec} {Msg : Type}
    (s₀ r₀ : Fin m) (inbox : Fin m → Msg) (L : List (Fin m × Fin m)) (hmem : (s₀, r₀) ∈ L) :
    extractPairMsg s₀ r₀ (spec := spec) L (receivedScheduleOfInbox r₀ inbox L) =
      some (inbox s₀) := by
  induction L with
  | nil => cases hmem
  | cons p L ih =>
    rcases p with ⟨s, r⟩
    simp only [receivedScheduleOfInbox, extractPairMsg]
    by_cases hrr : r₀ = r
    · subst hrr
      by_cases hss : s = s₀
      · subst hss
        simp [receivedMsgOfInbox]
      · have hmem' : (s₀, r₀) ∈ L := by
          rcases List.mem_cons.mp hmem with heq | htail
          · exact (hss (congrArg Prod.fst heq).symm).elim
          · exact htail
        simp [hss, ih hmem']
    · have hmem' : (s₀, r₀) ∈ L := by
        rcases List.mem_cons.mp hmem with heq | htail
        · exact (hrr (congrArg Prod.snd heq)).elim
        · exact htail
      simp [hrr, ih hmem']

private theorem receivedScheduleOfInbox_eq_of_eq_on {m : ℕ} {spec : MultiOracleSpec} {Msg : Type}
    {I : Finset (Fin m)} {inbox₁ inbox₂ : (i : Fin m) → Fin m → Msg}
    (heq : ∀ i ∈ I, ∀ s, inbox₁ i s = inbox₂ i s) (L : List (Fin m × Fin m)) :
    I.restrict (fun i => receivedScheduleOfInbox (spec := spec) i (inbox₁ i) L) =
      I.restrict (fun i => receivedScheduleOfInbox (spec := spec) i (inbox₂ i) L) := by
  funext ⟨i, hi⟩
  have hfun : inbox₁ i = inbox₂ i := funext (heq i hi)
  simp [Finset.restrict, hfun]

end Helpers

section Games

variable (m : ℕ) {spec : MultiOracleSpec} {Msg : Type} [AddCommMonoid Msg]
  {State Out : Fin m → Type}

/-- Shorthand for the coalition received-transcript tuple type of `allToAllSchedule m Msg`. -/
abbrev AllToAllViews (I : Finset (Fin m)) : Type :=
  (i : I) → (allToAllSchedule m (spec := spec) Msg).Received i.val

/-- Concrete delivery integrity failure game for `allToAllStepsWith`: outputs `true` iff any party's
received transcript disagrees with `receivedScheduleOfInbox i (fun s => send s (st s) i)` and
tester `A` accepts. -/
@[expose] noncomputable def allToAllDeliveryErrorGame
    (send : (i : Fin m) → State i → Fin m → Msg)
    (finish : (i : Fin m) → State i → (Fin m → Msg) → Out i)
    (W : MultiOracleWorld spec) (st : (i : Fin m) → State i)
    (A : ((i : Fin m) → (allToAllSchedule m (spec := spec) Msg).Received i) → ProbComp Bool)
    (_ : ℕ) : Game :=
  open Classical in
  ((allToAllStepsWith m send finish).evalWith W st).bind fun recv =>
    if recv = fun i => receivedScheduleOfInbox i (fun s => send s (st s) i) (allPairs m) then
      PMF.pure false
    else ProbComp.eval (A recv)

/-- Concrete output integrity failure game for `allToAllStepsWith`: outputs `true` iff any party
outputs something other than `finish i (st i) (fun s => send s (st s) i)` and tester `A` accepts. -/
@[expose] noncomputable def allToAllOutputErrorGame
    (send : (i : Fin m) → State i → Fin m → Msg)
    (finish : (i : Fin m) → State i → (Fin m → Msg) → Out i)
    (W : MultiOracleWorld spec) (st : (i : Fin m) → State i)
    (A : ((i : Fin m) → Out i) → ProbComp Bool) (_ : ℕ) : Game :=
  open Classical in
  ((allToAllStepsWith m send finish).evalWith W st).bind fun recv =>
    let out : (i : Fin m) → Out i := fun i =>
      (allToAllStepsWith m send finish).outputAt i (st i) (recv i)
    if out = fun i => finish i (st i) (fun s => send s (st s) i) then PMF.pure false
    else ProbComp.eval (A out)

/-- Concrete broadcast output integrity failure game for `broadcastSteps`. -/
@[expose] noncomputable def broadcastOutputErrorGame
    (payload : (i : Fin m) → State i → Msg)
    (finish : (i : Fin m) → State i → (Fin m → Msg) → Out i)
    (W : MultiOracleWorld spec) (st : (i : Fin m) → State i)
    (A : ((i : Fin m) → Out i) → ProbComp Bool) (_ : ℕ) : Game :=
  open Classical in
  ((broadcastSteps m payload finish).evalWith W st).bind fun recv =>
    let out : (i : Fin m) → Out i := fun i =>
      (broadcastSteps m payload finish).outputAt i (st i) (recv i)
    if out = fun i => finish i (st i) (fun s => payload s (st s)) then PMF.pure false
    else ProbComp.eval (A out)

/-- Concrete coalition view game for `allToAllStepsWith`: evaluates `allToAllStepsWith` in world `W`
on state `st` and gives coalition `I`'s received transcripts to distinguisher `D`. -/
@[expose] noncomputable def allToAllViewGame
    (send : (i : Fin m) → State i → Fin m → Msg)
    (finish : (i : Fin m) → State i → (Fin m → Msg) → Out i)
    (W : MultiOracleWorld spec) (st : (i : Fin m) → State i) (I : Finset (Fin m))
    (D : AllToAllViews m (spec := spec) (Msg := Msg) I → ProbComp Bool) (_ : ℕ) : Game :=
  (((allToAllStepsWith m send finish).evalWith W st).map I.restrict).bind fun v =>
    ProbComp.eval (D v)

end Games

/-! ### Concrete zero-error integrity and coalition non-interference -/

section Positive

variable (m : ℕ) {spec : MultiOracleSpec} {Msg : Type} [AddCommMonoid Msg]
  {State Out : Fin m → Type}

/-- **Concrete `0`-error all-to-all delivery integrity** over any world `W` and any `Within`. -/
theorem allToAll_delivery_succWithin {Resource : Type*}
    (send : (i : Fin m) → State i → Fin m → Msg)
    (finish : (i : Fin m) → State i → (Fin m → Msg) → Out i)
    (W : MultiOracleWorld spec) (st : (i : Fin m) → State i)
    (Within : ℕ → Resource →
      (((i : Fin m) → (allToAllSchedule m (spec := spec) Msg).Received i) → ProbComp Bool) →
        Prop) :
    Game.SuccWithin (allToAllDeliveryErrorGame m send finish W st) Within (fun _ _ => 0) := by
  intro _ _ A _
  classical
  simp only [allToAllDeliveryErrorGame, evalWith_allToAllStepsWith, PMF.pure_bind, ↓reduceIte]
  simp [Game.succProbability]

/-- **Concrete `0`-error all-to-all output integrity** over any world `W` and any `Within`. -/
theorem allToAll_output_succWithin {Resource : Type*}
    (send : (i : Fin m) → State i → Fin m → Msg)
    (finish : (i : Fin m) → State i → (Fin m → Msg) → Out i)
    (W : MultiOracleWorld spec) (st : (i : Fin m) → State i)
    (Within : ℕ → Resource → (((i : Fin m) → Out i) → ProbComp Bool) → Prop) :
    Game.SuccWithin (allToAllOutputErrorGame m send finish W st) Within (fun _ _ => 0) := by
  intro _ _ A _
  classical
  have hout : (fun i : Fin m => (allToAllStepsWith m (spec := spec) send finish).outputAt i
        (st i) (receivedScheduleOfInbox (spec := spec) i (fun s => send s (st s) i) (allPairs m))) =
      fun i : Fin m => finish i (st i) (fun s => send s (st s) i) :=
    funext fun i => outputAt_allToAllStepsWith m send finish i (st i) (fun s => send s (st s) i)
  simp only [allToAllOutputErrorGame, evalWith_allToAllStepsWith, PMF.pure_bind, hout, ↓reduceIte]
  simp [Game.succProbability]

/-- **Concrete `0`-error broadcast output integrity** over any world `W` and any `Within`. -/
theorem broadcast_output_succWithin {Resource : Type*}
    (payload : (i : Fin m) → State i → Msg)
    (finish : (i : Fin m) → State i → (Fin m → Msg) → Out i)
    (W : MultiOracleWorld spec) (st : (i : Fin m) → State i)
    (Within : ℕ → Resource → (((i : Fin m) → Out i) → ProbComp Bool) → Prop) :
    Game.SuccWithin (broadcastOutputErrorGame m payload finish W st) Within (fun _ _ => 0) := by
  intro _ _ A _
  classical
  have hout : (fun i : Fin m => (broadcastSteps m (spec := spec) payload finish).outputAt i
        (st i)
        (receivedScheduleOfInbox (spec := spec) i (fun s => payload s (st s)) (allPairs m))) =
      fun i : Fin m => finish i (st i) (fun s => payload s (st s)) :=
    funext fun i => outputAt_broadcastSteps m payload finish i (st i) (fun s => payload s (st s))
  simp only [broadcastOutputErrorGame, evalWith_broadcastSteps, PMF.pure_bind, hout, ↓reduceIte]
  simp [Game.succProbability]

/-- **Concrete `0`-error coalition transcript non-interference**: changing messages addressed to
parties outside `I` leaves `allToAllViewGame` `(Within, 0)`-indistinguishable over any `Within`. -/
theorem allToAll_view_indistinguishableWithin_of_eq_on {Resource : Type*}
    (send₁ send₂ : (i : Fin m) → State i → Fin m → Msg)
    (finish : (i : Fin m) → State i → (Fin m → Msg) → Out i)
    (W : MultiOracleWorld spec) (st : (i : Fin m) → State i) (I : Finset (Fin m))
    (heq : ∀ i ∈ I, ∀ s, send₁ s (st s) i = send₂ s (st s) i)
    (Within : ℕ → Resource →
      (AllToAllViews m (spec := spec) (Msg := Msg) I → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (allToAllViewGame m send₁ finish W st I)
      (allToAllViewGame m send₂ finish W st I) Within (fun _ _ => 0) := by
  intro _ _ D _
  have hres : I.restrict (fun i => receivedScheduleOfInbox (spec := spec) i
        (fun s => send₁ s (st s) i) (allPairs m)) =
      I.restrict (fun i => receivedScheduleOfInbox (spec := spec) i
        (fun s => send₂ s (st s) i) (allPairs m)) :=
    receivedScheduleOfInbox_eq_of_eq_on heq (allPairs m)
  simp only [allToAllViewGame, evalWith_allToAllStepsWith, PMF.pure_map, hres,
    Game.advantage_self, le_refl]

/-- **Concrete `0`-error oracle-world independence**: `allToAllViewGame` produces identical
distributions in any two worlds `W₁, W₂`. -/
theorem allToAll_world_indistinguishableWithin {Resource : Type*}
    (send : (i : Fin m) → State i → Fin m → Msg)
    (finish : (i : Fin m) → State i → (Fin m → Msg) → Out i)
    (W₁ W₂ : MultiOracleWorld spec) (st : (i : Fin m) → State i) (I : Finset (Fin m))
    (Within : ℕ → Resource →
      (AllToAllViews m (spec := spec) (Msg := Msg) I → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (allToAllViewGame m send finish W₁ st I)
      (allToAllViewGame m send finish W₂ st I) Within (fun _ _ => 0) := by
  intro _ _ D _
  simp only [allToAllViewGame, evalWith_allToAllStepsWith, Game.advantage_self, le_refl]

end Positive

/-! ### Corrupted-channel tampering breaks -/

section Attacks

variable (m : ℕ) {spec : MultiOracleSpec} {Msg : Type} [AddCommMonoid Msg]
  {State Out : Fin m → Type}

/-- Corrupted-channel message map that overrides round `(s₀, r₀)` with `evilMsg` while
forwarding all other messages from `send` unchanged. -/
@[expose] def tamperedChannelSend (send : (i : Fin m) → State i → Fin m → Msg)
    (s₀ r₀ : Fin m) (evilMsg : Msg) : (i : Fin m) → State i → Fin m → Msg :=
  open Classical in
  fun s st_s r => if s = s₀ ∧ r = r₀ then evilMsg else send s st_s r

/-- Explicit transcript distinguisher reading the message received in round `(s₀, r₀)` at party
`r₀ ∈ I` and checking equality with `targetMsg`. -/
@[expose] def tamperedMsgDistinguisher [DecidableEq Msg] {I : Finset (Fin m)} (s₀ r₀ : Fin m)
    (hr₀ : r₀ ∈ I) (targetMsg : Msg) :
    AllToAllViews m (spec := spec) (Msg := Msg) I → ProbComp Bool :=
  fun v => pure (decide (extractPairMsg s₀ r₀ (allPairs m) (v ⟨r₀, hr₀⟩) = some targetMsg))

/-- Corrupted-channel output integrity game running `tamperedSend` against the expected honest
output under `send`. -/
@[expose] noncomputable def corruptedChannelAllToAllErrorGame
    (send tamperedSend : (i : Fin m) → State i → Fin m → Msg)
    (finish : (i : Fin m) → State i → (Fin m → Msg) → Out i)
    (W : MultiOracleWorld spec) (st : (i : Fin m) → State i)
    (A : ((i : Fin m) → Out i) → ProbComp Bool) (_ : ℕ) : Game :=
  open Classical in
  ((allToAllStepsWith m tamperedSend finish).evalWith W st).bind fun recv =>
    let out : (i : Fin m) → Out i := fun i =>
      (allToAllStepsWith m tamperedSend finish).outputAt i (st i) (recv i)
    if out = fun i => finish i (st i) (fun s => send s (st s) i) then PMF.pure false
    else ProbComp.eval (A out)

/-- Constant `true` output-error check for channel tampering games. -/
@[expose] def alwaysTrueOutputCheck : ((i : Fin m) → Out i) → ProbComp Bool :=
  fun _ => pure true

/-- Substituting `evilMsg ≠ send s₀ (st s₀) r₀` on channel `(s₀, r₀)` to a coalition receiver
`r₀ ∈ I` yields exact distinguishing advantage `1` for `tamperedMsgDistinguisher`. -/
theorem advantage_allToAllViewGame_tampered [DecidableEq Msg]
    (send : (i : Fin m) → State i → Fin m → Msg)
    (finish : (i : Fin m) → State i → (Fin m → Msg) → Out i) (W : MultiOracleWorld spec)
    (st : (i : Fin m) → State i) {I : Finset (Fin m)} (s₀ r₀ : Fin m) (hr₀ : r₀ ∈ I)
    {evilMsg : Msg} (hne : evilMsg ≠ send s₀ (st s₀) r₀) (r : ℕ) :
    Game.advantage
      (allToAllViewGame m send finish W st I
        (tamperedMsgDistinguisher m s₀ r₀ hr₀ (send s₀ (st s₀) r₀)) r)
      (allToAllViewGame m (tamperedChannelSend m send s₀ r₀ evilMsg) finish W st I
        (tamperedMsgDistinguisher m s₀ r₀ hr₀ (send s₀ (st s₀) r₀)) r) = 1 := by
  have hhon : allToAllViewGame m send finish W st I
        (tamperedMsgDistinguisher m s₀ r₀ hr₀ (send s₀ (st s₀) r₀)) r = PMF.pure true := by
    simp [allToAllViewGame, evalWith_allToAllStepsWith, tamperedMsgDistinguisher,
      ProbComp.eval_pure, Finset.restrict,
      extractPairMsg_receivedScheduleOfInbox s₀ r₀ _ (allPairs m) (mem_allPairs s₀ r₀)]
  have htam : allToAllViewGame m (tamperedChannelSend m send s₀ r₀ evilMsg) finish W st I
        (tamperedMsgDistinguisher m s₀ r₀ hr₀ (send s₀ (st s₀) r₀)) r = PMF.pure false := by
    simp [allToAllViewGame, evalWith_allToAllStepsWith, tamperedMsgDistinguisher,
      ProbComp.eval_pure, Finset.restrict,
      extractPairMsg_receivedScheduleOfInbox s₀ r₀ _ (allPairs m) (mem_allPairs s₀ r₀),
      tamperedChannelSend, hne]
  rw [hhon, htam]
  simp [Game.advantage, Game.succProbability]

/-- **Concrete channel-tampering view refutation** over arbitrary `{Within}`: whenever
`evilMsg ≠ send s₀ (st s₀) r₀` for `r₀ ∈ I` and `Within` admits `tamperedMsgDistinguisher`,
no bound `ε κ r < 1` can hold. -/
theorem not_allToAll_view_indistinguishableWithin_of_tamper [DecidableEq Msg] {Resource : Type*}
    (send : (i : Fin m) → State i → Fin m → Msg)
    (finish : (i : Fin m) → State i → (Fin m → Msg) → Out i) (W : MultiOracleWorld spec)
    (st : (i : Fin m) → State i) {I : Finset (Fin m)} (s₀ r₀ : Fin m) (hr₀ : r₀ ∈ I)
    {evilMsg : Msg} (hne : evilMsg ≠ send s₀ (st s₀) r₀)
    {Within : ℕ → Resource →
      (AllToAllViews m (spec := spec) (Msg := Msg) I → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource}
    (hD : Within κ r (tamperedMsgDistinguisher m s₀ r₀ hr₀ (send s₀ (st s₀) r₀)))
    (hlt : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin (allToAllViewGame m send finish W st I)
        (allToAllViewGame m (tamperedChannelSend m send s₀ r₀ evilMsg) finish W st I)
        Within ε := by
  intro h
  have hadv := h κ r (tamperedMsgDistinguisher m s₀ r₀ hr₀ (send s₀ (st s₀) r₀)) hD
  rw [advantage_allToAllViewGame_tampered m send finish W st s₀ r₀ hr₀ hne κ] at hadv
  exact (hlt.trans_le hadv).false

/-- **Concrete corrupted-channel output integrity refutation** over arbitrary `{Within}`: whenever
channel tampering changes `finish r₀`, `corruptedChannelAllToAllErrorGame` succeeds with probability
`1` on `alwaysTrueOutputCheck`, refuting any bound `ε κ r < 1`. -/
theorem not_allToAll_output_succWithin_of_tamper {Resource : Type*}
    (send : (i : Fin m) → State i → Fin m → Msg)
    (finish : (i : Fin m) → State i → (Fin m → Msg) → Out i)
    (W : MultiOracleWorld spec) (st : (i : Fin m) → State i) (s₀ r₀ : Fin m) (evilMsg : Msg)
    (hne : finish r₀ (st r₀) (fun s => tamperedChannelSend m send s₀ r₀ evilMsg s (st s) r₀) ≠
      finish r₀ (st r₀) (fun s => send s (st s) r₀))
    {Within : ℕ → Resource → (((i : Fin m) → Out i) → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource}
    (hA : Within κ r (alwaysTrueOutputCheck m)) (hlt : ε κ r < 1) :
    ¬ Game.SuccWithin
        (corruptedChannelAllToAllErrorGame m send
          (tamperedChannelSend m send s₀ r₀ evilMsg) finish W st) Within ε := by
  classical
  have hgame : corruptedChannelAllToAllErrorGame m send
      (tamperedChannelSend m send s₀ r₀ evilMsg) finish W st (alwaysTrueOutputCheck m) κ =
      PMF.pure true := by
    have hout : (fun i : Fin m => (allToAllStepsWith m (spec := spec)
          (tamperedChannelSend m send s₀ r₀ evilMsg) finish).outputAt i (st i)
          (receivedScheduleOfInbox (spec := spec) i
            (fun s => tamperedChannelSend m send s₀ r₀ evilMsg s (st s) i) (allPairs m))) =
        fun i : Fin m => finish i (st i)
          (fun s => tamperedChannelSend m send s₀ r₀ evilMsg s (st s) i) :=
      funext fun i => outputAt_allToAllStepsWith m _ finish i (st i) _
    have hneq : (fun i => finish i (st i)
          (fun s => tamperedChannelSend m send s₀ r₀ evilMsg s (st s) i)) ≠
        fun i => finish i (st i) (fun s => send s (st s) i) := fun heq =>
      hne (congrFun heq r₀)
    simp only [corruptedChannelAllToAllErrorGame, evalWith_allToAllStepsWith, PMF.pure_bind,
      hout, hneq, ↓reduceIte, alwaysTrueOutputCheck, ProbComp.eval_pure]
  intro hsucc
  have hle := hsucc κ r (alwaysTrueOutputCheck m) hA
  rw [hgame] at hle
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hle
  exact (hlt.trans_le hle).false

end Attacks

end Cslib.Crypto.Protocols.MPC
