/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC.AgreedBit

/-!
# Agreed Broadcast Bits and Per-Party View Agreement for `authGMWHybridWordOfBC`

For each message key `AuthGMWBCKey n` of `authGMWHybridWordOfBC`, this module reads off, from the
state of `fMultiBCWord`, the single bit that every party polling the key's session can receive
(`AuthGMWBroadcast.agreedBit`), and packages the per-party local-view invariant
`AuthGMWBroadcast.ViewsAgree` together with its single-step preservation and view-isolation lemmas
(#1212).

The key-independent session invariants `MultiHComBroadcast.SessionInv`,
`MultiHComBroadcast.BroadcastInv`, and `MultiHComBroadcast.sessionPayload` (along with
`MultiHComBroadcast.BroadcastInv.init`, `MultiHComBroadcast.BroadcastInv.onInput`, and
`MultiHComBroadcast.BroadcastInv.onBackdoor`) are reused directly from
`MultiHComWordOfBC.AgreedBit`, and payload monotonicity is derived from
`broadcastStepRel_onInput` and `broadcastStepRel_onBackdoor`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWBroadcast.agreedBit`: the bit agreed on in a key's
  `fMultiBCWord` session.
* `Cslib.Crypto.Protocols.UC.AuthGMWBroadcast.ViewsAgree`: every entry in an honest party's local
  view is valid, causally ready, and equal to `agreedBit`.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWBroadcast.agreedBit_init`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBroadcast.agreedBit_onInput_of_some`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBroadcast.agreedBit_onBackdoor_of_some`: initial emptiness and
  write-once persistence of agreed bits.
* `Cslib.Crypto.Protocols.UC.AuthGMWBroadcast.agreedBit_onInput_of_ne_sender`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBroadcast.agreedBit_onBackdoor_of_honest`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBroadcast.agreedBit_poll`: non-interference under inputs of
  parties other than an honest sender, backdoor queries, and polls.
* `Cslib.Crypto.Protocols.UC.AuthGMWBroadcast.agreedBit_of_poll`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBroadcast.agreedBit_send_self`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBroadcast.agreedBit_send`: every delivered bit is the agreed
  bit, and an honest send fixes its own session without altering other in-bounds keys.
* `Cslib.Crypto.Protocols.UC.AuthGMWBroadcast.ViewsAgree.init`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBroadcast.ViewsAgree.agree`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBroadcast.ViewsAgree.onInput`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBroadcast.ViewsAgree.onBackdoor`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBroadcast.ViewsAgree.recordAt_of_agreed`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBroadcast.ViewsAgree.recordAt_poll`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBroadcast.ViewsAgree.recordAt_send`: initialization,
  cross-party agreement, and single-step preservation of `ViewsAgree`.
* `Cslib.Crypto.Protocols.UC.AuthGMWBroadcast.view_step_of_ne`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBroadcast.view_recv_of_ne`: `authGMWBCNetHandle` never modifies
  another party's local view.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMWBroadcast

open MultiHComBroadcast (BroadcastInv sessionPayload)

/-! ### Agreed bits of `AuthGMWBCKey` sessions -/

/-- The bit agreed on in the `fMultiBCWord` session of `key`, if the agreed payload carries exactly
one bit. -/
@[expose] def agreedBit {n : ℕ} (C : Finset (Fin n)) (κ : ℕ) (s : MultiBCState n)
    (key : AuthGMWBCKey n) : Option Bool :=
  multiHComBCReadBit
    (some (.delivered (sessionPayload (decide (key.sender ∈ C)) (s.getSession (key.bcSid κ)))))

private theorem readBit_eq_some {m : Option (List Bool)} {b : Bool} :
    multiHComBCReadBit (some (.delivered m)) = some b ↔ m = some [b] := by
  rcases m with _ | (_ | ⟨a, _ | _⟩) <;> simp [multiHComBCReadBit]

private theorem payload_of_stepRel {n : ℕ} {corrupt : Bool} {s₁ s₂ : BroadcastState n (List Bool)}
    (hrel : BroadcastStepRel s₁ s₂) {m : List Bool}
    (h : sessionPayload corrupt s₁ = some m) : sessionPayload corrupt s₂ = some m := by
  cases corrupt with
  | false =>
    simp only [sessionPayload, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact hrel.submitted_mono m h
  | true =>
    simp only [sessionPayload, ↓reduceIte, Option.join_eq_some_iff] at h ⊢
    exact hrel.outcome_mono (some m) h

/-- No bit is agreed on in the initial `fMultiBCWord` state. -/
theorem agreedBit_init {n : ℕ} (C : Finset (Fin n)) (κ c : ℕ) (key : AuthGMWBCKey n) :
    agreedBit C κ (MultiBCState.init c 1 C) key = none := by
  dsimp only [agreedBit, sessionPayload]
  split_ifs <;> rfl

/-- An agreed bit persists under every party input. -/
theorem agreedBit_onInput_of_some {n κ : ℕ} {C : Finset (Fin n)} {s : MultiBCState n} (i : Fin n)
    (q : MultiBCInput n) {key : AuthGMWBCKey n} {b : Bool} (h : agreedBit C κ s key = some b) :
    agreedBit C κ (s.onInput i q).2 key = some b := by
  rw [agreedBit, readBit_eq_some] at h ⊢
  rw [MultiBCState.getSession_onInput i q.1 _ q.2 s]
  split_ifs with hk
  · rw [hk.2.2] at h
    exact payload_of_stepRel (broadcastStepRel_onInput _ i q.2 _) h
  · exact h

/-- An agreed bit persists under every backdoor query. -/
theorem agreedBit_onBackdoor_of_some {n κ : ℕ} {C : Finset (Fin n)} {s : MultiBCState n}
    (q : MultiBCBackQ n) {key : AuthGMWBCKey n} {b : Bool} (h : agreedBit C κ s key = some b) :
    agreedBit C κ (s.onBackdoor q).2 key = some b := by
  rw [agreedBit, readBit_eq_some] at h ⊢
  rw [MultiBCState.getSession_onBackdoor q.1 _ q.2 s]
  split_ifs with hk
  · rw [hk.2.2] at h
    exact payload_of_stepRel (broadcastStepRel_onBackdoor q.2 _) h
  · exact h

/-- Inputs of any party other than an honest sender do not change the session's agreed bit. -/
theorem agreedBit_onInput_of_ne_sender {n κ : ℕ} {C : Finset (Fin n)} (s : MultiBCState n)
    {key : AuthGMWBCKey n} {i : Fin n} (hi : key.sender ∉ C → i ≠ key.sender)
    (q : MultiBCInput n) : agreedBit C κ (s.onInput i q).2 key = agreedBit C κ s key := by
  dsimp only [agreedBit]
  rw [MultiBCState.getSession_onInput i q.1 _ q.2 s]
  split_ifs with hk
  · by_cases hkey : key.sender ∈ C
    · simp only [sessionPayload, hkey, decide_true, ↓reduceIte,
        BroadcastState.onInput_outcome_eq, hk.2.2]
    · have hne : i ≠ q.1.sender := fun he =>
        hi hkey (he.trans (congrArg MultiBCSid.sender hk.2.2.symm))
      simp only [sessionPayload, hkey, decide_false, Bool.false_eq_true, ↓reduceIte,
        BroadcastState.onInput_submitted_of_ne hne, hk.2.2]
  · rfl

/-- Backdoor queries do not change the agreed bit of an honest sender. -/
theorem agreedBit_onBackdoor_of_honest {n κ : ℕ} {C : Finset (Fin n)} (s : MultiBCState n)
    (q : MultiBCBackQ n) {key : AuthGMWBCKey n} (hkey : key.sender ∉ C) :
    agreedBit C κ (s.onBackdoor q).2 key = agreedBit C κ s key := by
  dsimp only [agreedBit]
  rw [MultiBCState.getSession_onBackdoor q.1 _ q.2 s]
  split_ifs with hk
  · simp only [sessionPayload, hkey, decide_false, Bool.false_eq_true, ↓reduceIte,
      BroadcastState.onBackdoor_submitted_eq, hk.2.2]
  · rfl

/-- Polling changes no agreed bit. -/
theorem agreedBit_poll {n κ : ℕ} {C : Finset (Fin n)} (s : MultiBCState n) (i : Fin n)
    (k : MultiBCSid n) (key : AuthGMWBCKey n) :
    agreedBit C κ (s.onInput i (k, .poll)).2 key = agreedBit C κ s key := by
  dsimp only [agreedBit]
  rw [MultiBCState.getSession_onInput i k _ .poll s]
  split_ifs with hk
  · have hp : ((s.getSession k).onInput k.sender i .poll).2 = s.getSession k := by
      dsimp only [BroadcastState.onInput]; split_ifs <;> rfl
    rw [hp, hk.2.2]
  · rfl

/-- A bit delivered to any poll of the session of `key` is the agreed bit. -/
theorem agreedBit_of_poll {n κ bcCap : ℕ} {C : Finset (Fin n)} {s : MultiBCState n}
    (hs : BroadcastInv C bcCap s) {i : Fin n} {key : AuthGMWBCKey n} {b : Bool}
    (h : multiHComBCReadBit (s.onInput i (key.bcSid κ, .poll)).1 = some b) :
    agreedBit C κ s key = some b := by
  dsimp only [MultiBCState.onInput] at h
  split_ifs at h with hk
  · dsimp only [BroadcastState.onInput] at h
    split_ifs at h with hi
    · cases ho : (s.getSession (key.bcSid κ)).outcome with
      | none => rw [ho] at h; cases h
      | some o =>
        rw [ho] at h
        obtain rfl : o = some [b] := readBit_eq_some.mp h
        rw [agreedBit, readBit_eq_some, sessionPayload]
        split_ifs with hc
        · rw [ho]; rfl
        · exact ((hs.session (key.bcSid κ)).outcome (Bool.eq_false_of_not_eq_true hc) _ ho).2
    · cases h
  · cases h

/-- An honest send in an in-cap session fixes its own agreed bit, unless one was already agreed on.
Does not require `key.inBounds κ`. -/
theorem agreedBit_send_self {n κ bcCap : ℕ} {C : Finset (Fin n)} {s : MultiBCState n}
    (hs : BroadcastInv C bcCap s) {key : AuthGMWBCKey n} (hkey : key.sender ∉ C)
    (hcap : key.index κ < bcCap) (b : Bool) :
    agreedBit C κ (s.onInput key.sender (key.bcSid κ, .broadcast [b])).2 key =
      some ((agreedBit C κ s key).getD b) := by
  cases ha : agreedBit C κ s key with
  | some b' => exact agreedBit_onInput_of_some _ _ ha
  | none =>
    have hsub : (s.getSession (key.bcSid κ)).submitted = none := by
      cases hm : (s.getSession (key.bcSid κ)).submitted with
      | none => rfl
      | some m =>
        obtain ⟨b', rfl⟩ := (hs.session (key.bcSid κ)).oneBit (decide_eq_false hkey) m hm
        simp [agreedBit, sessionPayload, hkey, hm, multiHComBCReadBit] at ha
    have hout : (s.getSession (key.bcSid κ)).outcome = none := by
      cases ho : (s.getSession (key.bcSid κ)).outcome with
      | none => rfl
      | some o =>
        obtain ⟨h1, h2⟩ := (hs.session (key.bcSid κ)).outcome (decide_eq_false hkey) o ho
        rw [← h2, hsub] at h1
        cases h1
    rw [Option.getD_none, agreedBit, readBit_eq_some,
      MultiBCState.getSession_onInput _ (key.bcSid κ) _ _ s]
    rw [ite_eq_left ⟨hs.cap_eq ▸ hcap, by simp [bcInputFits, hs.msgCap_eq], rfl⟩]
    simp only [sessionPayload, hkey, decide_false, Bool.false_eq_true, ↓reduceIte,
      BroadcastState.onInput]
    rw [ite_eq_left ⟨rfl, by rw [hsub]; rfl, by rw [hout]; rfl⟩]

/-- An honest send in the session of an in-bounds, in-cap key fixes its agreed bit (unless one was
agreed on before) and leaves the agreed bits of all other in-bounds keys unchanged. -/
theorem agreedBit_send {n κ bcCap : ℕ} {C : Finset (Fin n)} {s : MultiBCState n}
    (hs : BroadcastInv C bcCap s) {key : AuthGMWBCKey n} (hkey : key.sender ∉ C)
    (hb : key.inBounds κ) (hcap : key.index κ < bcCap) (b : Bool) {key' : AuthGMWBCKey n}
    (hb' : key'.inBounds κ) :
    agreedBit C κ (s.onInput key.sender (key.bcSid κ, .broadcast [b])).2 key' =
      if key' = key then some ((agreedBit C κ s key).getD b) else agreedBit C κ s key' := by
  by_cases he : key' = key
  · subst he
    rw [ite_eq_left rfl]
    exact agreedBit_send_self hs hkey hcap b
  · have hne : key'.bcSid κ ≠ key.bcSid κ := fun h => he (AuthGMWBCKey.bcSid_injOn hb' hb h)
    simp only [agreedBit, MultiBCState.getSession_onInput, hne, and_false, ↓reduceIte, he]

/-! ### Per-party view agreement and write isolation -/

/-- Agreement invariant between the per-party local views and the `fMultiBCWord` state `s`: every
entry recorded in an honest party's view is valid, causally ready in that view, and equal to the
session's `agreedBit`. -/
structure ViewsAgree {n : ℕ} (C : Finset (Fin n)) (κ c : ℕ)
    (view : Fin n → AuthGMWWordState.PubState n) (s : MultiBCState n) : Prop where
  /-- Validity, causal readiness, and broadcast agreement of every honest-view entry. -/
  entry : ∀ i ∉ C, ∀ key b, (view i).get key = some b →
    key.valid κ c = true ∧ (view i).ready key = true ∧ agreedBit C κ s key = some b

namespace ViewsAgree

/-- Empty local views agree with every `fMultiBCWord` state. -/
theorem init {n : ℕ} (C : Finset (Fin n)) (κ c : ℕ) (s : MultiBCState n) :
    ViewsAgree C κ c (fun _ => {}) s :=
  ⟨fun _ _ key _ h => by cases key <;> cases h⟩

/-- Two honest parties that both record a bit for `key` record the exact same bit. -/
theorem agree {n κ c : ℕ} {C : Finset (Fin n)} {view : Fin n → AuthGMWWordState.PubState n}
    {s : MultiBCState n} (hv : ViewsAgree C κ c view s) {i j : Fin n} (hi : i ∉ C) (hj : j ∉ C)
    {key : AuthGMWBCKey n} {b₁ b₂ : Bool} (h₁ : (view i).get key = some b₁)
    (h₂ : (view j).get key = some b₂) : b₁ = b₂ :=
  Option.some.inj ((hv.entry i hi key b₁ h₁).2.2.symm.trans (hv.entry j hj key b₂ h₂).2.2)

/-- Any party input to `fMultiBCWord` preserves `ViewsAgree` because agreed bits are write-once. -/
theorem onInput {n κ c : ℕ} {C : Finset (Fin n)} {view : Fin n → AuthGMWWordState.PubState n}
    {s : MultiBCState n} (hv : ViewsAgree C κ c view s) (i : Fin n) (q : MultiBCInput n) :
    ViewsAgree C κ c view (s.onInput i q).2 :=
  ⟨fun j hj key b h =>
    let ⟨hval, hrd, hag⟩ := hv.entry j hj key b h
    ⟨hval, hrd, agreedBit_onInput_of_some i q hag⟩⟩

/-- Any backdoor query to `fMultiBCWord` preserves `ViewsAgree`. -/
theorem onBackdoor {n κ c : ℕ} {C : Finset (Fin n)} {view : Fin n → AuthGMWWordState.PubState n}
    {s : MultiBCState n} (hv : ViewsAgree C κ c view s) (q : MultiBCBackQ n) :
    ViewsAgree C κ c view (s.onBackdoor q).2 :=
  ⟨fun j hj key b h =>
    let ⟨hval, hrd, hag⟩ := hv.entry j hj key b h
    ⟨hval, hrd, agreedBit_onBackdoor_of_some q hag⟩⟩

/-- Recording an already-agreed bit in party `i`'s view preserves `ViewsAgree`. -/
theorem recordAt_of_agreed {n κ c : ℕ} {C : Finset (Fin n)} {st : AuthGMWBCWordState n}
    {s : MultiBCState n} (hv : ViewsAgree C κ c st.view s) (i : Fin n) {key : AuthGMWBCKey n}
    {b : Bool} (hag : agreedBit C κ s key = some b) :
    ViewsAgree C κ c (st.recordAt κ c i key b).view s := by
  refine ⟨fun j hj key' b' h => ?_⟩
  dsimp only [AuthGMWBCWordState.recordAt] at h ⊢
  by_cases hji : j = i
  · subst hji
    rw [Function.update_self] at h ⊢
    rcases AuthGMWWordState.PubState.get_record_cases h with hold | ⟨rfl, rfl, hval, hrd, _⟩
    · obtain ⟨hval, hrd, hag'⟩ := hv.entry j hj key' b' hold
      exact ⟨hval, AuthGMWWordState.PubState.ready_record hrd, hag'⟩
    · exact ⟨hval, AuthGMWWordState.PubState.ready_record hrd, hag⟩
  · rw [Function.update_of_ne hji] at h ⊢
    exact hv.entry j hj key' b' h

/-- Recording a bit delivered by polling `fMultiBCWord` preserves `ViewsAgree`. -/
theorem recordAt_poll {n κ c bcCap : ℕ} {C : Finset (Fin n)} {st : AuthGMWBCWordState n}
    {s : MultiBCState n} (hv : ViewsAgree C κ c st.view s) (hs : BroadcastInv C bcCap s)
    {i : Fin n} {key : AuthGMWBCKey n} {b : Bool}
    (hp : multiHComBCReadBit (s.onInput i (key.bcSid κ, .poll)).1 = some b) :
    ViewsAgree C κ c (st.recordAt κ c i key b).view (s.onInput i (key.bcSid κ, .poll)).2 :=
  (hv.onInput i (key.bcSid κ, .poll)).recordAt_of_agreed i
    ((agreedBit_poll s i (key.bcSid κ) key).trans (agreedBit_of_poll hs hp))

/-- An honest send followed by recording the sent bit in the sender's own view preserves
`ViewsAgree`, provided any previously agreed bit in that session equals `b`. -/
theorem recordAt_send {n κ c bcCap : ℕ} {C : Finset (Fin n)} {st : AuthGMWBCWordState n}
    {s : MultiBCState n} (hv : ViewsAgree C κ c st.view s) (hs : BroadcastInv C bcCap s)
    {key : AuthGMWBCKey n} (hkey : key.sender ∉ C) (hcap : key.index κ < bcCap) {b : Bool}
    (hprev : ∀ b', agreedBit C κ s key = some b' → b' = b) :
    ViewsAgree C κ c (st.recordAt κ c key.sender key b).view
      (s.onInput key.sender (key.bcSid κ, .broadcast [b])).2 := by
  refine (hv.onInput key.sender (key.bcSid κ, .broadcast [b])).recordAt_of_agreed key.sender ?_
  rw [agreedBit_send_self hs hkey hcap b]
  cases ha : agreedBit C κ s key with
  | none => rfl
  | some b' => exact congrArg some (hprev b' ha)

end ViewsAgree

/-- A `.step q` activation of `authGMWBCNetHandle` leaves `st.view j` unchanged for every party `j`
other than the broadcaster of `q.bcKey` (and for every party when `q.bcKey = none`). -/
theorem view_step_of_ne {n κ c : ℕ} {C : Finset (Fin n)} {q : AuthGMWNetQ n}
    {st : AuthGMWBCWordState n} {j : Fin n}
    (hj : ∀ key, q.bcKey = some key → j ≠ key.sender)
    {y : AuthGMWNetR × AuthGMWBCWordState n}
    (hy : y ∈ OracleComp.support (authGMWBCNetHandle κ c C (.step q) st)) :
    y.2.view j = st.view j := by
  dsimp only [authGMWBCNetHandle] at hy
  cases hq : q.bcKey with
  | none =>
    rw [hq] at hy
    obtain ⟨_, _, hy⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    rfl
  | some key =>
    rw [hq] at hy
    dsimp only at hy
    split_ifs at hy
    · obtain ⟨out, _, hy⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
      cases hg : out.2.pub.get key with
      | none =>
        rw [hg] at hy
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
        rfl
      | some b =>
        rw [hg] at hy
        obtain ⟨_, _, hy⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
        exact Function.update_of_ne (hj key hq) _ _
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      rfl

/-- A `.recv i key` activation of `authGMWBCNetHandle` leaves `st.view j` unchanged for every
`j ≠ i`. -/
theorem view_recv_of_ne {n κ c : ℕ} {C : Finset (Fin n)} {i j : Fin n} {key : AuthGMWBCKey n}
    {st : AuthGMWBCWordState n} (hj : j ≠ i) {y : AuthGMWNetR × AuthGMWBCWordState n}
    (hy : y ∈ OracleComp.support (authGMWBCNetHandle κ c C (.recv i key) st)) :
    y.2.view j = st.view j := by
  dsimp only [authGMWBCNetHandle] at hy
  split_ifs at hy
  · obtain ⟨r, _, hy⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
    cases hr : multiHComBCReadBit r with
    | none =>
      rw [hr] at hy
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      rfl
    | some b =>
      rw [hr] at hy
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      exact Function.update_of_ne hj _ _
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    rfl

end Cslib.Crypto.Protocols.UC.AuthGMWBroadcast

end
