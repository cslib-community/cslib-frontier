/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimStable

/-!
# Reusable Frame and Compositional Lifting Lemmas for `authGMWProtocol` Simulation

Provides concise frame lemmas for single-party `AuthGMWHybridState.updParty` transitions,
`mkRealParty` field projections, `PartyWF` contrapositives, per-edge write-once monotonicity
`HMEdgeMono`, `applyPairPeers` / `updPair` helpers (including `hmCommit_bank_of_ne` and
`applyPairPeers_commit_props`), `simRun` / `step_net_noop` shortcuts, and
compositional reconstruction lifters `liftMH` and `liftEdge` that commute past `mhCommit`,
`mhSetOpened`, `mhCommitCrossAll`, `hmStep (.commit / .reqMul)`, `hmSetOpened`, and
`hmSimProveAnd`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWSim.HMEdgeMono`: per-edge write-once extension relation.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.liftMH`, `liftEdge`: fixed-state reconstruction maps
  commuting past primitive `fMultiHCom` and `fHComMul` updates.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWSim.IdealWF.of_updParty`, `HonestOcc.of_updParty`,
  `NonPivotBits.of_updParty`,
  `syncSac_and_budget_of_updParty`: single-party invariant-preservation frame lemmas.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.PivotStable.liftMH_base`,
  `PivotStable.liftEdge_base`: anchor `liftMH` and `liftEdge` back to `mkRealMH` / `mkRealHMEdge`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.3.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMWSim

open Cslib.Probability

/-! ### `updParty`, `simRun`, and `step_net_noop` shortcuts -/

section Basic

variable {n : ℕ}

/-- `updParty` evaluated at the updated party `i`. -/
theorem updParty_self (st : AuthGMWHybridState n) (i : Fin n) (p' : AuthGMWPartyState n) :
    (st.updParty i p').party i = p' := by
  simp [AuthGMWHybridState.updParty]

/-- `updParty` evaluated at any party `j ≠ i`. -/
theorem updParty_of_ne (st : AuthGMWHybridState n) {i j : Fin n} (h : j ≠ i)
    (p' : AuthGMWPartyState n) : (st.updParty i p').party j = st.party j := by
  simp [AuthGMWHybridState.updParty, h]

/-- `updParty` leaves `pub` unchanged. -/
theorem updParty_pub (st : AuthGMWHybridState n) (i : Fin n) (p' : AuthGMWPartyState n) :
    (st.updParty i p').pub = st.pub := rfl

/-- Any projection preserved on `i` is preserved everywhere by `updParty`. -/
theorem updParty_proj {α : Type} (st : AuthGMWHybridState n) (i : Fin n)
    (p' : AuthGMWPartyState n) (f : AuthGMWPartyState n → α)
    (hf : f p' = f (st.party i)) (j : Fin n) :
    f ((st.updParty i p').party j) = f (st.party j) := by
  by_cases h : j = i
  · subst h
    rw [updParty_self, hf]
  · rw [updParty_of_ne st h]

/-- `simRun` of `sample p >>= fun a => pure (f a)`. -/
theorem simRun_sample_pure (cap : ℕ → ℕ) (C : Finset (Fin n)) {α β : Type}
    (p : ProbComp α) (f : α → β) (sF : AuthGMWState n) :
    simRun cap C (ProbOracleComp.sample p >>= fun a => pure (f a)) sF =
      p.eval.map fun a => (f a, sF) := by
  rw [simRun_bind, simRun_sample, PMF.bind_map]
  simp only [Function.comp_def, simRun_pure]
  rfl

/-- `simRun` of `g <$> pure a`. -/
theorem simRun_map_pure (cap : ℕ → ℕ) (C : Finset (Fin n)) {α β : Type}
    (g : α → β) (a : α) (sF : AuthGMWState n) :
    simRun cap C (g <$> pure a) sF = PMF.pure (g a, sF) := by
  rw [simRun_map, simRun_pure, PMF.pure_map]

/-- `simRun` of `g <$> (sample p >>= fun a => pure (f a))`. -/
theorem simRun_map_sample_pure (cap : ℕ → ℕ) (C : Finset (Fin n)) {α β γ : Type}
    (g : β → γ) (p : ProbComp α) (f : α → β) (sF : AuthGMWState n) :
    simRun cap C (g <$> (ProbOracleComp.sample p >>= fun a => pure (f a))) sF =
      p.eval.map fun a => (g (f a), sF) := by
  rw [simRun_map, simRun_sample_pure, PMF.map_comp]
  rfl

/-- No-op outer-network `StepOK` wrapper. -/
theorem step_net_noop {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)}
    {hH : (Finset.univ \ C).Nonempty} {q : AuthGMWNetQ n}
    {s : AuthGMWSimState n} {sF : AuthGMWState n} {rep : AuthGMWNetR}
    (hI : Inv κ (cap κ) C hH s sF)
    (hreal : ∀ ω, realNetStep κ (cap κ) C q (mkRealSnap κ (cap κ) C (pivot C hH) s sF ω) =
      PMF.pure (rep, mkRealSnap κ (cap κ) C (pivot C hH) s sF ω))
    (hideal : simRun cap C (simNet κ (cap κ) C q s) sF = PMF.pure ((rep, s), sF)) :
    StepOK cap κ C hH (.inr (.inr (.outer q))) s sF :=
  step_net_det hreal hideal hI le_rfl

/-- `mkRealParty` preserves every control flag and ideal-input view for any honest party `i ∉ C`. -/
structure RealPartyFlags (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s : AuthGMWSimState n) (sF : AuthGMWState n) (ω : Coins n κ c) (i : Fin n) : Prop where
  aborted : (mkRealParty κ c C h₀ s sF ω i).aborted = (s.st.party i).aborted
  zeroCommitted : (mkRealParty κ c C h₀ s sF ω i).zeroCommitted = (s.st.party i).zeroCommitted
  started : (mkRealParty κ c C h₀ s sF ω i).started = (s.st.party i).started
  shareCommitted : (mkRealParty κ c C h₀ s sF ω i).shareCommitted = (s.st.party i).shareCommitted
  ready : (mkRealParty κ c C h₀ s sF ω i).ready = (s.st.party i).ready
  sacStarted : (mkRealParty κ c C h₀ s sF ω i).sacStarted = (s.st.party i).sacStarted
  sacProdCommitted :
    (mkRealParty κ c C h₀ s sF ω i).sacProdCommitted = (s.st.party i).sacProdCommitted
  sacCoinCommitted :
    (mkRealParty κ c C h₀ s sF ω i).sacCoinCommitted = (s.st.party i).sacCoinCommitted
  sacCoinOpened : (mkRealParty κ c C h₀ s sF ω i).sacCoinOpened = (s.st.party i).sacCoinOpened
  sacDOpened : (mkRealParty κ c C h₀ s sF ω i).sacDOpened = (s.st.party i).sacDOpened
  sacVOpened : (mkRealParty κ c C h₀ s sF ω i).sacVOpened = (s.st.party i).sacVOpened
  sacVerified : (mkRealParty κ c C h₀ s sF ω i).sacVerified = (s.st.party i).sacVerified
  sacCoinVal : (mkRealParty κ c C h₀ s sF ω i).sacCoinVal = (s.st.party i).sacCoinVal
  sacDVal : (mkRealParty κ c C h₀ s sF ω i).sacDVal = (s.st.party i).sacDVal
  syncMaskCommitted :
    (mkRealParty κ c C h₀ s sF ω i).syncMaskCommitted = (s.st.party i).syncMaskCommitted
  syncVerified : (mkRealParty κ c C h₀ s sF ω i).syncVerified = (s.st.party i).syncVerified
  openStarted : (mkRealParty κ c C h₀ s sF ω i).openStarted = (s.st.party i).openStarted
  openSent : (mkRealParty κ c C h₀ s sF ω i).openSent = (s.st.party i).openSent
  wireCmd : (mkRealParty κ c C h₀ s sF ω i).wireCmd = fun w => sF.wireCmd w i
  inputVal : (mkRealParty κ c C h₀ s sF ω i).inputVal = fun w => sF.inputVal w i
  openVote : (mkRealParty κ c C h₀ s sF ω i).openVote = fun wr => sF.openVote wr.1 wr.2 i
  opened : (mkRealParty κ c C h₀ s sF ω i).opened =
    fun w => if sF.opened w i then sF.wires w else none

/-- Construct `RealPartyFlags` for any honest party `i ∉ C`. -/
theorem mkRealParty_flags (κ c : ℕ) {C : Finset (Fin n)} (h₀ : Fin n)
    (s : AuthGMWSimState n) (sF : AuthGMWState n) (ω : Coins n κ c) {i : Fin n} (hi : i ∉ C) :
    RealPartyFlags κ c C h₀ s sF ω i := by
  by_cases h0 : i = h₀
  · subst h0
    constructor <;> simp [mkRealParty, hi]
  · constructor <;> simp [mkRealParty, hi, h0]

/-- On a started wire, `mkRealParty`'s `wireCmd` equals `s.st.party i`'s `wireCmd`. -/
theorem Inv.mkRealParty_wireCmd_of_started {κ c : ℕ} {C : Finset (Fin n)}
    {hH : (Finset.univ \ C).Nonempty} {s : AuthGMWSimState n} {sF : AuthGMWState n}
    (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C) (ω : Coins n κ c) {w : ℕ}
    (hst : (s.st.party i).started w = true) :
    (mkRealParty κ c C (pivot C hH) s sF ω i).wireCmd w = (s.st.party i).wireCmd w := by
  rw [(mkRealParty_flags κ c (pivot C hH) s sF ω hi).wireCmd]
  exact (hI.ideal.wireCmdStarted i hi w hst).1.symm

/-- `mkRealParty`'s `opened w` has the same `isNone` as `(s.st.party i).opened w`. -/
theorem Inv.mkRealParty_opened_isNone {κ c : ℕ} {C : Finset (Fin n)}
    {hH : (Finset.univ \ C).Nonempty} {s : AuthGMWSimState n} {sF : AuthGMWState n}
    (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C) (ω : Coins n κ c) (w : ℕ) :
    ((mkRealParty κ c C (pivot C hH) s sF ω i).opened w).isNone =
      ((s.st.party i).opened w).isNone := by
  rw [(mkRealParty_flags κ c (pivot C hH) s sF ω hi).opened]
  have hs : (if sF.opened w i then sF.wires w else none).isSome =
      ((s.st.party i).opened w).isSome := by
    rw [hI.ideal.openedEq i hi w]
    cases ho : sF.opened w i
    · rfl
    · simpa using hI.ideal.openedWire w i ho
  rw [← Option.not_isSome, ← Option.not_isSome, hs]

/-- `realPeerPairBit` is the identity on every in-bounds slot other than `.inShare` and `.pad 1`. -/
theorem realPeerPairBit_of_ne (κ c : ℕ) (h₀ : Fin n) (s : AuthGMWSimState n) (sF : AuthGMWState n)
    (ω : Coins n κ c) (h : Fin n) (w : ℕ) {sl : AuthGMWPairSlot} (hib : sl.inBounds κ)
    (hni : sl ≠ .inShare) (hnp : sl ≠ .pad 1) (b : Bool) :
    realPeerPairBit κ c h₀ s sF ω h (mpGMWPairSlot κ w sl) b = b := by
  dsimp only [realPeerPairBit]
  rw [decodePairSlot_encode hib]
  cases sl with
  | inShare => exact absurd rfl hni
  | pad r =>
    have hr : r ≠ 1 := fun he => hnp (by rw [he])
    simp [hr]
  | _ => rfl

/-- `Bool` XOR cancellation `a ^^ b ^^ b = a`. -/
theorem bool_xor_cancel_right (a b : Bool) : (a ^^ b ^^ b) = a := by
  cases a <;> cases b <;> rfl

/-- `authGMWSyncSlotReady` is monotone under monotone `started`, `shareCommitted`, `sacStarted`,
and `wireCmd`. -/
theorem syncSlotReady_mono {p p' : AuthGMWPartyState n}
    (hst : ∀ w, p.started w = true → p'.started w = true)
    (hsc : ∀ w, p.shareCommitted w = true → p'.shareCommitted w = true)
    (hss : ∀ w t, p.sacStarted (w, t) = true → p'.sacStarted (w, t) = true)
    (hwc : ∀ w op, p.wireCmd w = some op → p'.wireCmd w = some op)
    {w : ℕ} {k : AuthGMWSyncKind} (hr : authGMWSyncSlotReady p w k = true) :
    authGMWSyncSlotReady p' w k = true := by
  cases k with
  | share => exact hsc w hr
  | locAnd =>
    dsimp only [authGMWSyncSlotReady] at hr ⊢
    split at hr
    · rename_i _ _ hw
      rw [hwc w _ hw]
      exact hst w hr
    · cases hr
  | cross =>
    dsimp only [authGMWSyncSlotReady] at hr ⊢
    split at hr
    · rename_i _ _ hw
      rw [hwc w _ hw]
      exact hsc w hr
    · cases hr
  | sacMask t =>
    dsimp only [authGMWSyncSlotReady] at hr ⊢
    split at hr
    · rename_i _ _ hw
      rw [hwc w _ hw]
      exact hss w t hr
    · cases hr

end Basic

/-! ### `PartyWF` contrapositives and frame helpers -/

section PartyWFFrame

variable {n κ c : ℕ} {i : Fin n} {p : AuthGMWPartyState n}

/-- Uncommitted share implies not ready. -/
theorem PartyWF.not_ready_of_not_sc (hp : PartyWF κ c i p) {w : ℕ}
    (h : p.shareCommitted w = false) : p.ready w = false :=
  Bool.eq_false_iff.mpr fun hr => by simp [hp.readyShareCom w hr] at h

/-- Unstarted wire implies uncommitted share. -/
theorem PartyWF.not_sc_of_not_started (hp : PartyWF κ c i p) {w : ℕ}
    (h : p.started w = false) : p.shareCommitted w = false :=
  Bool.eq_false_iff.mpr fun hs => by simp [hp.shareComStarted w hs] at h

/-- Unstarted sacrifice round implies `sacDOpened = false`. -/
theorem PartyWF.not_sacDOpen_of_not_ss (hp : PartyWF κ c i p) {w t : ℕ}
    (h : p.sacStarted (w, t) = false) : p.sacDOpened (w, t) = false :=
  Bool.eq_false_iff.mpr fun hd => by
    have hs :=
      hp.sacProdWF w t (hp.sacCoinComWF w t (hp.sacCoinOpenWF w t (hp.sacDOpenWF w t hd))).2
    simp [hs] at h

/-- Uncommitted sacrifice coin implies `sacCoinOpened = false`. -/
theorem PartyWF.not_sacCoinOpen_of_not_cc (hp : PartyWF κ c i p) {w t : ℕ}
    (h : p.sacCoinCommitted (w, t) = false) : p.sacCoinOpened (w, t) = false :=
  Bool.eq_false_iff.mpr fun ho => by simp [hp.sacCoinOpenWF w t ho] at h

/-- Unverified sacrifice round on an AND wire implies `ready w = false`. -/
theorem PartyWF.not_ready_of_not_sacVer (hp : PartyWF κ c i p) {w w₁ w₂ t : ℕ}
    (ht : t < κ + 1) (hwc : p.wireCmd w = some (.gate (.and w₁ w₂)))
    (h : p.sacVerified (w, t) = false) : p.ready w = false :=
  Bool.eq_false_iff.mpr fun hr => by simp [hp.readySacVer w w₁ w₂ hr hwc t ht] at h

/-- `PartyWF` depends only on the 14 lifecycle fields. -/
theorem PartyWF.of_same_flags {p' : AuthGMWPartyState n} (hp : PartyWF κ c i p)
    (h1 : p'.started = p.started) (h2 : p'.wireCmd = p.wireCmd)
    (h3 : p'.shareCommitted = p.shareCommitted) (h4 : p'.ready = p.ready)
    (h5 : p'.sacStarted = p.sacStarted) (h6 : p'.sacProdCommitted = p.sacProdCommitted)
    (h7 : p'.sacCoinCommitted = p.sacCoinCommitted) (h8 : p'.sacCoinOpened = p.sacCoinOpened)
    (h9 : p'.sacDOpened = p.sacDOpened) (h10 : p'.sacVOpened = p.sacVOpened)
    (h11 : p'.sacVerified = p.sacVerified) (h12 : p'.syncMaskCommitted = p.syncMaskCommitted)
    (h13 : p'.openStarted = p.openStarted) (h14 : p'.openSent = p.openSent) :
    PartyWF κ c i p' where
  startedLt := h1.symm ▸ hp.startedLt
  startedDeps := h1.symm ▸ h2.symm ▸ h4.symm ▸ hp.startedDeps
  shareComStarted := h3.symm ▸ h1.symm ▸ hp.shareComStarted
  readyShareCom := h4.symm ▸ h3.symm ▸ hp.readyShareCom
  readySacVer := h4.symm ▸ h2.symm ▸ h11.symm ▸ hp.readySacVer
  sacStartedWF := h5.symm ▸ h1.symm ▸ h2.symm ▸ hp.sacStartedWF
  sacProdWF := h6.symm ▸ h5.symm ▸ hp.sacProdWF
  sacCoinComWF := h7.symm ▸ h3.symm ▸ h6.symm ▸ hp.sacCoinComWF
  sacCoinOpenWF := h8.symm ▸ h7.symm ▸ hp.sacCoinOpenWF
  sacDOpenWF := h9.symm ▸ h8.symm ▸ hp.sacDOpenWF
  sacVOpenWF := h10.symm ▸ h9.symm ▸ hp.sacVOpenWF
  sacVerWF := h11.symm ▸ h10.symm ▸ hp.sacVerWF
  syncMaskWF sk hm := by
    rw [h12] at hm
    obtain ⟨a, b, hr⟩ := hp.syncMaskWF sk hm
    exact ⟨a, b, syncSlotReady_mono (fun _ h => h1.symm ▸ h)
      (fun _ h => h3.symm ▸ h) (fun _ _ h => h5.symm ▸ h)
      (fun _ _ h => h2.symm ▸ h) hr⟩
  openStartedWF := h13.symm ▸ h4.symm ▸ hp.openStartedWF
  openSentWF := h14.symm ▸ h13.symm ▸ hp.openSentWF

/-- Update `∀ j ∉ C, PartyWF` after `updParty i p'`. -/
theorem pwf_updParty {C : Finset (Fin n)} {st : AuthGMWHybridState n} {p' : AuthGMWPartyState n}
    (hall : ∀ j ∉ C, PartyWF κ c j (st.party j)) (hp' : PartyWF κ c i p') :
    ∀ j ∉ C, PartyWF κ c j ((st.updParty i p').party j) := fun j hj => by
  by_cases h : j = i
  · subst h
    rwa [updParty_self]
  · rw [updParty_of_ne st h]
    exact hall j hj

end PartyWFFrame

/-! ### `applyPairPeers`, `updPair`, and `HMEdgeMono` -/

section EdgeMono

variable {n : ℕ}

/-- Evaluate `applyPairPeers` on an edge where `edgeParty e role = i`. -/
theorem applyPairPeers_of_edgeParty {i : Fin n} {e : Fin (pairCount n)} {role : Fin 2}
    (hr : edgeParty e role = i) (g : Fin 2 → Fin n → HComMulState → HComMulState)
    (hm : PairMap n) :
    applyPairPeers i g hm e = g role (edgeParty e (1 - role)) (hm e) := by
  dsimp only [applyPairPeers]
  rw [← hr, pairIndex_edgeParty]

/-- Case-split `applyPairPeers i g hm e` into incident vs non-incident. -/
theorem applyPairPeers_cases (i : Fin n) (g : Fin 2 → Fin n → HComMulState → HComMulState)
    (hm : PairMap n) (e : Fin (pairCount n)) :
    (∃ role, edgeParty e role = i ∧
      applyPairPeers i g hm e = g role (edgeParty e (1 - role)) (hm e)) ∨
    ((∀ r, edgeParty e r ≠ i) ∧ applyPairPeers i g hm e = hm e) := by
  dsimp only [applyPairPeers]
  cases hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
  | some role => exact .inl ⟨role, pairEmb_of_pairIndex_eq_some hpi, rfl⟩
  | none =>
    refine .inr ⟨fun r hr => ?_, rfl⟩
    rw [← hr, pairIndex_edgeParty] at hpi
    cases hpi

/-- Compose two `applyPairPeers` calls for the same party `i`. -/
theorem applyPairPeers_comp (i : Fin n)
    (g₁ g₂ : Fin 2 → Fin n → HComMulState → HComMulState) (hm : PairMap n) :
    applyPairPeers i g₂ (applyPairPeers i g₁ hm) =
      applyPairPeers i (fun role peer h => g₂ role peer (g₁ role peer h)) hm := by
  funext e
  dsimp only [applyPairPeers]
  cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i <;> rfl

/-- Per-edge write-once monotonicity of `HComMulState`. -/
structure HMEdgeMono (hs hs' : HComMulState) : Prop where
  bits : ∀ r id b, (hs.hcomAnd.hcom.bank r).bits id = some b →
    (hs'.hcomAnd.hcom.bank r).bits id = some b
  req : ∀ mId r sp, (hs.mulSlots mId).req r = some sp → (hs'.mulSlots mId).req r = some sp
  shares : ∀ mId uv, (hs.mulSlots mId).shares = some uv → (hs'.mulSlots mId).shares = some uv
  deliv : ∀ mId r, (hs.mulSlots mId).delivered r = true → (hs'.mulSlots mId).delivered r = true

/-- `HMEdgeMono` is reflexive. -/
theorem HMEdgeMono.refl (hs : HComMulState) : HMEdgeMono hs hs :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

/-- `HMEdgeMono` is transitive. -/
theorem HMEdgeMono.trans {a b d : HComMulState} (h1 : HMEdgeMono a b) (h2 : HMEdgeMono b d) :
    HMEdgeMono a d :=
  ⟨fun r id v h => h2.bits r id v (h1.bits r id v h),
   fun m r sp h => h2.req m r sp (h1.req m r sp h),
   fun m uv h => h2.shares m uv (h1.shares m uv h),
   fun m r h => h2.deliv m r (h1.deliv m r h)⟩

/-- `hmStep role (.commit id b)` is a no-op when `id` is out of bounds or already committed. -/
theorem hmCommit_eq_self {hs : HComMulState} {role : Fin 2} {id : ℕ} (b : Bool)
    (h : ¬ (id < (hs.hcomAnd.hcom.bank role).cap ∧
      (hs.hcomAnd.hcom.bank role).bits id = none)) :
    hmStep role (.commit id b) hs = hs := by
  dsimp only [hmStep, HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
    HCom2State.stepInput, HComState.stepSender]
  have hf : (decide (id < (hs.hcomAnd.hcom.bank role).cap) &&
      ((hs.hcomAnd.hcom.bank role).bits id).isNone) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Option.isNone_eq_false_iff,
      Option.isSome_iff_ne_none]
    tauto
  simp [hf]

/-- `hmStep role (.commit id b)` is `HMEdgeMono`. -/
theorem HMEdgeMono.commit (hs : HComMulState) (role : Fin 2) (id : ℕ) (b : Bool) :
    HMEdgeMono hs (hmStep role (.commit id b) hs) := by
  by_cases hg : id < (hs.hcomAnd.hcom.bank role).cap ∧ (hs.hcomAnd.hcom.bank role).bits id = none
  · rw [hmStep, HComMulState.stepInput_commit_eq hg.1 hg.2]
    exact ⟨fun _ _ _ h => HComMulState.setBankBit_bits_mono hg.2 h, fun _ _ _ h => h,
      fun _ _ h => h, fun _ _ h => h⟩
  · rw [hmCommit_eq_self b hg]
    exact .refl hs

/-- `hmSetOpened` preserves `bits` on every bank. -/
theorem hmSetOpened_bits (hs : HComMulState) (role : Fin 2) (ids : List ℕ) (v : Bool) (r : Fin 2) :
    ((hmSetOpened hs role ids v).hcomAnd.hcom.bank r).bits = (hs.hcomAnd.hcom.bank r).bits := by
  by_cases h : r = role <;> simp [hmSetOpened, h]

/-- `hmSetOpened` is `HMEdgeMono`. -/
theorem HMEdgeMono.setOpened (hs : HComMulState) (role : Fin 2) (ids : List ℕ) (v : Bool) :
    HMEdgeMono hs (hmSetOpened hs role ids v) :=
  ⟨fun r _ _ h => by rwa [hmSetOpened_bits], fun _ _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

/-- `hmSimProveAnd` leaves `hcom` and `mulSlots` and `corrupt` unchanged. -/
theorem hmSimProveAnd_hcom_mul (role : Fin 2) (a b d : ℕ) (hs : HComMulState) :
    (hmSimProveAnd role a b d hs).hcomAnd.hcom = hs.hcomAnd.hcom ∧
      (hmSimProveAnd role a b d hs).mulSlots = hs.mulSlots ∧
      (hmSimProveAnd role a b d hs).corrupt = hs.corrupt ∧
      (hmSimProveAnd role a b d hs).cap = hs.cap := by
  dsimp only [hmSimProveAnd, HComAndState.setAnd, HComMulState.cap]
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- `hmSimProveAnd` is `HMEdgeMono`. -/
theorem HMEdgeMono.simProveAnd (hs : HComMulState) (role : Fin 2) (a b d : ℕ) :
    HMEdgeMono hs (hmSimProveAnd role a b d hs) := by
  obtain ⟨hh, hm, _, _⟩ := hmSimProveAnd_hcom_mul role a b d hs
  exact ⟨fun _ _ _ h => by rwa [hh], fun _ _ _ h => by rwa [hm],
    fun _ _ h => by rwa [hm], fun _ _ h => by rwa [hm]⟩

/-- `hmStep role (.reqMul mId sp)` is `HMEdgeMono`. -/
theorem HMEdgeMono.reqMul (hs : HComMulState) (role : Fin 2) (mId : ℕ) (sp : MulSpec) :
    HMEdgeMono hs (hmStep role (.reqMul mId sp) hs) := by
  dsimp only [hmStep, HComMulState.stepInput]
  split_ifs with hg
  · have hn := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp hg).2
    refine ⟨fun _ _ _ h => h, fun m r sp' h => ?_, fun m uv h => ?_, fun m r h => ?_⟩
    · by_cases hm : m = mId
      · subst hm
        simp only [HComMulState.setMul, Function.update_self]
        exact update_option_mono hn h
      · simpa [HComMulState.setMul, Function.update_of_ne hm] using h
    · by_cases hm : m = mId <;> simpa [HComMulState.setMul, hm] using h
    · by_cases hm : m = mId <;> simpa [HComMulState.setMul, hm] using h
  · exact .refl hs

/-- Build `SubMono` from `mh` bit-monotonicity and pointwise `HMEdgeMono`. -/
theorem SubMono.of_edge {s s' : AuthGMWSimState n}
    (hmh : ∀ k id b, (s.mh.bank k).bits id = some b → (s'.mh.bank k).bits id = some b)
    (hhm : ∀ e, HMEdgeMono (s.hm e) (s'.hm e)) : SubMono s s' :=
  ⟨hmh, fun e => (hhm e).bits, fun e => (hhm e).req, fun e => (hhm e).shares,
    fun e => (hhm e).deliv⟩

/-- `applyPairPeers` is pointwise `HMEdgeMono` when `g` is. -/
theorem hmEdgeMono_applyPairPeers (i : Fin n)
    (g : Fin 2 → Fin n → HComMulState → HComMulState) (hm : PairMap n)
    (hg : ∀ role peer hs, HMEdgeMono hs (g role peer hs)) (e : Fin (pairCount n)) :
    HMEdgeMono (hm e) (applyPairPeers i g hm e) := by
  dsimp only [applyPairPeers]
  cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
  | none => exact .refl _
  | some role => exact hg role _ _

/-- `updPair` is pointwise `HMEdgeMono` when `g` is. -/
theorem hmEdgeMono_updPair {i j : Fin n} (hne : i ≠ j)
    (g : Fin 2 → HComMulState → HComMulState) (hm : PairMap n)
    (hg : ∀ role hs, HMEdgeMono hs (g role hs)) (e : Fin (pairCount n)) :
    HMEdgeMono (hm e) (updPair i j hne g hm e) := by
  dsimp only [updPair]
  by_cases he : e = findPair i j hne
  · subst he
    rw [Function.update_self]
    exact hg _ _
  · rw [Function.update_of_ne he]
    exact .refl _

/-- `mhCommitCrossAll` is write-once on `bits`. -/
theorem mhCommitCrossAll_bits_mono (κ w : ℕ) (i : Fin n) (cross : Fin n → Bool)
    (mh : MultiHComState n) {k : Fin n} {id : ℕ} {v : Bool}
    (hv : (mh.bank k).bits id = some v) :
    ((mhCommitCrossAll κ w i cross mh).bank k).bits id = some v := by
  have haux : ∀ (l : List (Fin n)) (m : MultiHComState n), (m.bank k).bits id = some v →
      ((l.foldl (fun acc j =>
        if i ≠ j then mhCommit acc i (mpGMWMultiSlot n κ w (.cross j)) (cross j)
        else acc) m).bank k).bits id = some v := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons j rest ih =>
      intro m hm
      simp only [List.foldl_cons]
      by_cases hij : i ≠ j
      · rw [ite_eq_left hij]
        exact ih _ (mhCommit_bits_mono m i _ _ hm)
      · rw [ite_eq_right hij]
        exact ih _ hm
  exact haux (List.finRange n) mh hv

/-- `mhCommit` preserves `opened` on every bank. -/
theorem mhCommit_opened (mh : MultiHComState n) (i : Fin n) (id : ℕ) (b : Bool) (k : Fin n) :
    ((mhCommit mh i id b).bank k).opened = (mh.bank k).opened := by
  dsimp only [mhCommit, MultiHComState.stepInput]
  split_ifs
  · by_cases h : k = i <;> simp [h]
  · rfl

/-- `mhCommit` preserves banks of all `k ≠ i`. -/
theorem mhCommit_bank_of_ne (mh : MultiHComState n) {i k : Fin n} (hk : k ≠ i)
    (id : ℕ) (b : Bool) : (mhCommit mh i id b).bank k = mh.bank k := by
  dsimp only [mhCommit, MultiHComState.stepInput]
  split_ifs
  · exact Function.update_of_ne hk _ _
  · rfl

/-- `mhSetOpened` preserves banks of all `k ≠ i`. -/
theorem mhSetOpened_bank_of_ne (mh : MultiHComState n) {i k : Fin n} (hk : k ≠ i)
    (ids : List ℕ) (v : Bool) : (mhSetOpened mh i ids v).bank k = mh.bank k :=
  Function.update_of_ne hk _ _

/-- `setBankBit` preserves `opened`, `cap`, and `mulSlots` on all roles, and other roles' banks. -/
theorem setBankBit_opened (hs : HComMulState) (role : Fin 2) (id : ℕ) (b : Bool) (r : Fin 2) :
    ((hs.setBankBit role id b).hcomAnd.hcom.bank r).opened =
      (hs.hcomAnd.hcom.bank r).opened := by
  by_cases h : r = role <;> simp [HComMulState.setBankBit, h]

/-- `setBankBit` preserves `HComMulState.cap`. -/
theorem setBankBit_cap (hs : HComMulState) (role : Fin 2) (id : ℕ) (b : Bool) :
    (hs.setBankBit role id b).cap = hs.cap := by
  dsimp only [HComMulState.cap, HComMulState.setBankBit]
  by_cases h : (0 : Fin 2) = role <;> simp [h]

/-- `setBankBit` preserves `bank r`'s `cap`. -/
theorem setBankBit_bank_cap (hs : HComMulState) (role : Fin 2) (id : ℕ) (b : Bool) (r : Fin 2) :
    ((hs.setBankBit role id b).hcomAnd.hcom.bank r).cap = (hs.hcomAnd.hcom.bank r).cap := by
  by_cases h : r = role <;> simp [HComMulState.setBankBit, h]

/-- `hmSetOpened` preserves `bank r`'s `cap`. -/
theorem hmSetOpened_bank_cap (hs : HComMulState) (role : Fin 2) (ids : List ℕ) (v : Bool)
    (r : Fin 2) :
    ((hmSetOpened hs role ids v).hcomAnd.hcom.bank r).cap = (hs.hcomAnd.hcom.bank r).cap := by
  by_cases h : r = role <;> simp [hmSetOpened, h]

/-- `setBankBit` preserves `bits` on other roles `r ≠ role`. -/
theorem setBankBit_bank_of_ne (hs : HComMulState) {role r : Fin 2} (hr : r ≠ role)
    (id : ℕ) (b : Bool) :
    (hs.setBankBit role id b).hcomAnd.hcom.bank r = hs.hcomAnd.hcom.bank r :=
  Function.update_of_ne hr _ _

/-- `hmSetOpened` preserves `bank r` on other roles `r ≠ role`. -/
theorem hmSetOpened_bank_of_ne (hs : HComMulState) {role r : Fin 2} (hr : r ≠ role)
    (ids : List ℕ) (v : Bool) :
    (hmSetOpened hs role ids v).hcomAnd.hcom.bank r = hs.hcomAnd.hcom.bank r :=
  Function.update_of_ne hr _ _

/-- `hmStep role (.commit id b)` preserves `opened` on every role. -/
theorem hmCommit_opened (hs : HComMulState) (role : Fin 2) (id : ℕ) (b : Bool) (r : Fin 2) :
    ((hmStep role (.commit id b) hs).hcomAnd.hcom.bank r).opened =
      (hs.hcomAnd.hcom.bank r).opened := by
  by_cases hg : id < (hs.hcomAnd.hcom.bank role).cap ∧ (hs.hcomAnd.hcom.bank role).bits id = none
  · rw [hmStep, HComMulState.stepInput_commit_eq hg.1 hg.2, setBankBit_opened]
  · rw [hmCommit_eq_self b hg]

/-- `hmStep role (.commit id b)` preserves `mulSlots`. -/
theorem hmCommit_mulSlots (hs : HComMulState) (role : Fin 2) (id : ℕ) (b : Bool) :
    (hmStep role (.commit id b) hs).mulSlots = hs.mulSlots := by
  by_cases hg : id < (hs.hcomAnd.hcom.bank role).cap ∧ (hs.hcomAnd.hcom.bank role).bits id = none
  · rw [hmStep, HComMulState.stepInput_commit_eq hg.1 hg.2]
    rfl
  · rw [hmCommit_eq_self b hg]

/-- `hmStep role (.commit id b)` leaves the opposite role's bank `r ≠ role` unchanged. -/
theorem hmCommit_bank_of_ne (hs : HComMulState) {role r : Fin 2} (hr : r ≠ role)
    (id : ℕ) (b : Bool) :
    (hmStep role (.commit id b) hs).hcomAnd.hcom.bank r = hs.hcomAnd.hcom.bank r := by
  by_cases h : id < (hs.hcomAnd.hcom.bank role).cap ∧ (hs.hcomAnd.hcom.bank role).bits id = none
  · rw [hmStep, HComMulState.stepInput_commit_eq h.1 h.2, setBankBit_bank_of_ne _ hr]
  · rw [hmCommit_eq_self b h]

/-- Structural frame properties of `applyPairPeers` committing `id` across all peers of `i`:
per-edge `HMEdgeMono`, unchanged `mulSlots`, unchanged `opened`, and unchanged `bits` on
non-incident roles. -/
theorem applyPairPeers_commit_props (i : Fin n) (hm : PairMap n) (id : ℕ) (b : Fin n → Bool) :
    let g : Fin 2 → Fin n → HComMulState → HComMulState :=
      fun rl j h => hmStep rl (.commit id (b j)) h
    (∀ e, HMEdgeMono (hm e) (applyPairPeers i g hm e)) ∧
    (∀ e, (applyPairPeers i g hm e).mulSlots = (hm e).mulSlots) ∧
    (∀ e rl, ((applyPairPeers i g hm e).hcomAnd.hcom.bank rl).opened =
      ((hm e).hcomAnd.hcom.bank rl).opened) ∧
    (∀ e rl, edgeParty e rl ≠ i →
      ((applyPairPeers i g hm e).hcomAnd.hcom.bank rl).bits =
        ((hm e).hcomAnd.hcom.bank rl).bits) := by
  intro g
  refine ⟨hmEdgeMono_applyPairPeers i g hm fun rl _ hs => HMEdgeMono.commit hs rl _ _,
    fun e => ?_, fun e rl => ?_, fun e rl hrl => ?_⟩
  · rcases applyPairPeers_cases i g hm e with ⟨_, _, he⟩ | ⟨_, he⟩
    · exact he ▸ hmCommit_mulSlots _ _ _ _
    · exact congrArg HComMulState.mulSlots he
  · rcases applyPairPeers_cases i g hm e with ⟨_, _, he⟩ | ⟨_, he⟩
    · exact he ▸ hmCommit_opened _ _ _ _ rl
    · exact congrArg (fun x => (x.hcomAnd.hcom.bank rl).opened) he
  · rcases applyPairPeers_cases i g hm e with ⟨role, hrole, he⟩ | ⟨_, he⟩
    · rw [he, hmCommit_bank_of_ne (role := role) (r := rl) _ fun h => hrl (h ▸ hrole)]
    · rw [he]

/-- `hmStep role (.reqMul mId sp)` preserves `hcomAnd`. -/
theorem hmReqMul_hcomAnd (hs : HComMulState) (role : Fin 2) (mId : ℕ) (sp : MulSpec) :
    (hmStep role (.reqMul mId sp) hs).hcomAnd = hs.hcomAnd := by
  dsimp only [hmStep, HComMulState.stepInput]
  split_ifs <;> rfl

/-- `hmStep role (.reqMul mId sp)` preserves `outCommitted` and `shares` and `delivered`. -/
theorem hmReqMul_mulMeta (hs : HComMulState) (role : Fin 2) (mId : ℕ) (sp : MulSpec) (m : ℕ) :
    ((hmStep role (.reqMul mId sp) hs).mulSlots m).shares = (hs.mulSlots m).shares ∧
    ((hmStep role (.reqMul mId sp) hs).mulSlots m).outCommitted = (hs.mulSlots m).outCommitted ∧
    ((hmStep role (.reqMul mId sp) hs).mulSlots m).delivered = (hs.mulSlots m).delivered := by
  dsimp only [hmStep, HComMulState.stepInput]
  split_ifs
  · by_cases hm : m = mId <;> simp [HComMulState.setMul, hm]
  · exact ⟨rfl, rfl, rfl⟩

/-- `HMEdgeSound` implies `shares = none` whenever either `req role = none`. -/
theorem HMEdgeSound.shares_none_of_req_none {κ c : ℕ} {C : Finset (Fin n)} {h₀ : Fin n}
    {e : Fin (pairCount n)} {hs : HComMulState} (h : HMEdgeSound κ c C h₀ e hs)
    {mId : ℕ} {role : Fin 2} (hq : (hs.mulSlots mId).req role = none) :
    (hs.mulSlots mId).shares = none := by
  cases huv : (hs.mulSlots mId).shares with
  | none => rfl
  | some uv =>
    obtain ⟨sp, _, _, h0, h1, _⟩ := h.sharesSound mId uv huv
    fin_cases role
    · simp [h0] at hq
    · simp [h1] at hq

/-- `HMSound.cap` specialized to `HComMulState.cap`. -/
theorem HMSound.edgeCap {κ c : ℕ} {C : Finset (Fin n)} {h₀ : Fin n} {hm : PairMap n}
    (h : HMSound κ c C h₀ hm) (e : Fin (pairCount n)) :
    (hm e).cap = 1 + mpGMWPairStride κ * c :=
  h.cap e 0

/-- `applyPairPeers` preserves `opened` on every corrupt role when `i ∉ C` and `g` only alters
`role`'s `opened`. -/
theorem applyPairPeers_opened_of_ne {i : Fin n}
    {g : Fin 2 → Fin n → HComMulState → HComMulState} {hm : PairMap n}
    (hg : ∀ role peer hs r, r ≠ role →
      ((g role peer hs).hcomAnd.hcom.bank r).opened = (hs.hcomAnd.hcom.bank r).opened)
    {e : Fin (pairCount n)} {r : Fin 2} (hr : edgeParty e r ≠ i) :
    ((applyPairPeers i g hm e).hcomAnd.hcom.bank r).opened =
      ((hm e).hcomAnd.hcom.bank r).opened := by
  rcases applyPairPeers_cases i g hm e with ⟨role, hri, heq⟩ | ⟨_, heq⟩
  · rw [heq]
    exact hg role _ _ r (fun h => hr (h ▸ hri))
  · rw [heq]

/-- `updPair` preserves `opened` on every role not belonging to `i` when `g` only alters `role`. -/
theorem updPair_opened_of_ne {i j : Fin n} (hne : i ≠ j)
    {g : Fin 2 → HComMulState → HComMulState} {hm : PairMap n}
    (hg : ∀ role hs r, r ≠ role →
      ((g role hs).hcomAnd.hcom.bank r).opened = (hs.hcomAnd.hcom.bank r).opened)
    {e : Fin (pairCount n)} {r : Fin 2} (hr : edgeParty e r ≠ i) :
    ((updPair i j hne g hm e).hcomAnd.hcom.bank r).opened =
      ((hm e).hcomAnd.hcom.bank r).opened := by
  dsimp only [updPair]
  by_cases he : e = findPair i j hne
  · subst he
    rw [Function.update_self]
    exact hg _ _ r (fun h => hr (h ▸ edgeParty_findPair_self hne))
  · rw [Function.update_of_ne he]

end EdgeMono

/-! ### Single-party `updParty` invariant frame lemmas -/

section InvFrame

variable {n κ c : ℕ} {C : Finset (Fin n)} {hH : (Finset.univ \ C).Nonempty}
  {s s' : AuthGMWSimState n} {sF : AuthGMWState n}

/-- `IdealWF` frame lemma for `s'.st = s.st.updParty i p'` with unchanged `sF`. -/
theorem IdealWF.of_updParty (h : IdealWF c C s sF) {i : Fin n} {p' : AuthGMWPartyState n}
    (hst : s'.st = s.st.updParty i p')
    (hrd : p'.ready = (s.st.party i).ready)
    (hab : p'.aborted = (s.st.party i).aborted)
    (hop : p'.opened = (s.st.party i).opened)
    (hws : ∀ w, p'.started w = true → p'.wireCmd w = sF.wireCmd w i ∧ (p'.wireCmd w).isSome = true)
    (hwn : ∀ w, p'.started w = false → p'.wireCmd w = none)
    (hos : ∀ w r, p'.openStarted (w, r) = true → sF.openVote w r i = true) :
    IdealWF c C s' sF where
  capF := h.capF
  cmdInBounds := h.cmdInBounds
  cmdInputVal := h.cmdInputVal
  cmdNoneInputNone := h.cmdNoneInputNone
  openedWire := h.openedWire
  corruptCmdNone := h.corruptCmdNone
  readyEq j hj w := by
    rw [hst, updParty_proj s.st i p' AuthGMWPartyState.ready hrd j]
    exact h.readyEq j hj w
  abortedEq j hj := by
    rw [hst, updParty_proj s.st i p' AuthGMWPartyState.aborted hab j]
    exact h.abortedEq j hj
  openedEq j hj w := by
    rw [hst, updParty_proj s.st i p' AuthGMWPartyState.opened hop j]
    exact h.openedEq j hj w
  wireCmdStarted j hj w hs := by
    rcases eq_or_ne j i with rfl | hji
    · rw [hst, updParty_self] at hs ⊢
      exact hws w hs
    · rw [hst, updParty_of_ne _ hji] at hs ⊢
      exact h.wireCmdStarted j hj w hs
  wireCmdNotStarted j hj w hs := by
    rcases eq_or_ne j i with rfl | hji
    · rw [hst, updParty_self] at hs ⊢
      exact hwn w hs
    · rw [hst, updParty_of_ne _ hji] at hs ⊢
      exact h.wireCmdNotStarted j hj w hs
  openStartedVote j hj w r ho := by
    rcases eq_or_ne j i with rfl | hji
    · rw [hst, updParty_self] at ho
      exact hos w r ho
    · rw [hst, updParty_of_ne _ hji] at ho
      exact h.openStartedVote j hj w r ho

/-- `IdealWF` shortcut when `updParty i p'` leaves all six `IdealWF`-tracked fields unchanged. -/
theorem IdealWF.of_updParty_same (h : IdealWF c C s sF) {i : Fin n} (hi : i ∉ C)
    {p' : AuthGMWPartyState n} (hst : s'.st = s.st.updParty i p')
    (hrd : p'.ready = (s.st.party i).ready) (hab : p'.aborted = (s.st.party i).aborted)
    (hop : p'.opened = (s.st.party i).opened) (hs : p'.started = (s.st.party i).started)
    (hwc : p'.wireCmd = (s.st.party i).wireCmd)
    (hos : p'.openStarted = (s.st.party i).openStarted) :
    IdealWF c C s' sF :=
  h.of_updParty hst hrd hab hop
    (fun w hw => hwc.symm ▸ h.wireCmdStarted i hi w (hs ▸ hw))
    (fun w hw => hwc.symm ▸ h.wireCmdNotStarted i hi w (hs ▸ hw))
    (fun w r ho => h.openStartedVote i hi w r (hos ▸ ho))

/-- `HonestOcc` frame lemma for `s'.st = s.st.updParty i p'` under `SubMono s s'`. -/
theorem HonestOcc.of_updParty {h₀ : Fin n} (ho : HonestOcc κ C h₀ s) (hm : SubMono s s')
    {i : Fin n} {p' : AuthGMWPartyState n} (hst : s'.st = s.st.updParty i p')
    (hmhOther : ∀ j, j ≠ i → (s'.mh.bank j).bits = (s.mh.bank j).bits)
    (hmhSelf : ∀ w sl, sl.inBounds κ →
      ((s'.mh.bank i).bits (mpGMWMultiSlot n κ w sl)).isSome = honMHOcc i p' w sl)
    (hpzOther : ∀ e r, edgeParty e r ≠ i →
      ((s'.hm e).hcomAnd.hcom.bank r).bits = ((s.hm e).hcomAnd.hcom.bank r).bits)
    (hpzSelf : ∀ e r, edgeParty e r = i →
      (((s'.hm e).hcomAnd.hcom.bank r).bits mpGMWPairZero).isSome = p'.zeroCommitted)
    (hocOther : ∀ e r, edgeParty e r ≠ i → ∀ mId,
      ((s'.hm e).mulSlots mId).outCommitted r = ((s.hm e).mulSlots mId).outCommitted r)
    (hpSelf : ∀ e r, edgeParty e r = i → ∀ w sl, sl.inBounds κ →
      (((s'.hm e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w sl)).isSome =
        honPairOcc κ i (edgeParty e (1 - r)) p' (s'.hm e) r w sl)
    (hmrOther : ∀ e r, edgeParty e r ≠ i → ∀ mId,
      ((s'.hm e).mulSlots mId).req r = ((s.hm e).mulSlots mId).req r)
    (hmrSelf : ∀ e r, edgeParty e r = i → ∀ w mid, mid.inBounds κ →
      ((s'.hm e).mulSlots (mpGMWMulId κ w mid)).req r =
        honMulReq κ i (edgeParty e (1 - r)) r p' w mid)
    (hinOwn : ∀ w, p'.shareCommitted w = true → p'.wireCmd w = some (.input i) →
      ∀ j (hne : i ≠ j),
        ((s'.hm (findPair i j hne)).mulSlots (mpGMWMulId κ w .input)).delivered
          (pairRoleOf i j) = true)
    (hinOth : ∀ w owner, p'.shareCommitted w = true → p'.wireCmd w = some (.input owner) →
      ∀ hne : i ≠ owner,
        ((s'.hm (findPair i owner hne)).mulSlots (mpGMWMulId κ w .input)).delivered
          (pairRoleOf i owner) = true)
    (handD : ∀ w w₁ w₂, p'.shareCommitted w = true → p'.wireCmd w = some (.gate (.and w₁ w₂)) →
      ∀ j (hne : i ≠ j),
        ((s'.hm (findPair i j hne)).mulSlots (mpGMWMulId κ w .ab)).delivered
          (pairRoleOf i j) = true ∧
        ((s'.hm (findPair i j hne)).mulSlots (mpGMWMulId κ w .ba)).delivered
          (pairRoleOf i j) = true)
    (hsacD : ∀ w t, p'.sacProdCommitted (w, t) = true → ∀ j (hne : i ≠ j),
      ((s'.hm (findPair i j hne)).mulSlots (mpGMWMulId κ w (.sacAY t))).delivered
        (pairRoleOf i j) = true ∧
      ((s'.hm (findPair i j hne)).mulSlots (mpGMWMulId κ w (.sacYA t))).delivered
        (pairRoleOf i j) = true)
    (hosD : ∀ w r (hne : i ≠ r), p'.openSent (w, r) = true →
      ((s'.hm (findPair i r hne)).mulSlots (mpGMWMulId κ w (.pad (pairRoleOf r i)))).delivered
        (pairRoleOf i r) = true)
    (hlin : ∀ e r, edgeParty e r ∉ C → ∀ w rRole d,
      ((s'.hm e).hcomAnd.hcom.bank r).opened (mpGMWPairLinOpen κ w rRole) = some d →
        rRole = 1 - r ∧ (s'.st.party (edgeParty e r)).openSent (w, edgeParty e (1 - r)) = true ∧
          (edgeParty e r = h₀ → edgeParty e (1 - r) ∉ C →
            d = s'.pivotOpenD (w, edgeParty e (1 - r))))
    (hsmMono : ∀ sk, (s.st.party i).syncMaskCommitted sk = true →
      p'.syncMaskCommitted sk = true) :
    HonestOcc κ C h₀ s' where
  mhOcc j hj w sl hib := by
    rcases eq_or_ne j i with rfl | hji
    · rw [hst, updParty_self]
      exact hmhSelf w sl hib
    · rw [hst, updParty_of_ne _ hji, hmhOther j hji]
      exact ho.mhOcc j hj w sl hib
  pairZeroOcc e r hr := by
    by_cases hri : edgeParty e r = i
    · rw [hst, hri, updParty_self]
      exact hpzSelf e r hri
    · rw [hst, updParty_of_ne _ hri, hpzOther e r hri]
      exact ho.pairZeroOcc e r hr
  pairOcc e r hr w sl hib := by
    by_cases hri : edgeParty e r = i
    · rw [hst, hri, updParty_self]
      exact hpSelf e r hri w sl hib
    · rw [hst, updParty_of_ne _ hri, hpzOther e r hri, ho.pairOcc e r hr w sl hib]
      cases sl <;> simp [honPairOcc, hocOther e r hri]
  mulReq e r hr w mid hib := by
    by_cases hri : edgeParty e r = i
    · rw [hst, hri, updParty_self]
      exact hmrSelf e r hri w mid hib
    · rw [hst, updParty_of_ne _ hri, hmrOther e r hri]
      exact ho.mulReq e r hr w mid hib
  inOwnerDeliv j hj w hsc hwc k hne := by
    rcases eq_or_ne j i with rfl | hji
    · rw [hst, updParty_self] at hsc hwc
      exact hinOwn w hsc hwc k hne
    · rw [hst, updParty_of_ne _ hji] at hsc hwc
      exact hm.hmDeliv _ _ _ (ho.inOwnerDeliv j hj w hsc hwc k hne)
  inOtherDeliv j hj w ow hsc hwc hne := by
    rcases eq_or_ne j i with rfl | hji
    · rw [hst, updParty_self] at hsc hwc
      exact hinOth w ow hsc hwc hne
    · rw [hst, updParty_of_ne _ hji] at hsc hwc
      exact hm.hmDeliv _ _ _ (ho.inOtherDeliv j hj w ow hsc hwc hne)
  andDeliv j hj w w₁ w₂ hsc hwc k hne := by
    rcases eq_or_ne j i with rfl | hji
    · rw [hst, updParty_self] at hsc hwc
      exact handD w w₁ w₂ hsc hwc k hne
    · rw [hst, updParty_of_ne _ hji] at hsc hwc
      exact (ho.andDeliv j hj w w₁ w₂ hsc hwc k hne).imp (hm.hmDeliv _ _ _) (hm.hmDeliv _ _ _)
  sacProdDeliv j hj w t hsp k hne := by
    rcases eq_or_ne j i with rfl | hji
    · exact hsacD w t (by rwa [hst, updParty_self] at hsp) k hne
    · rw [hst, updParty_of_ne _ hji] at hsp
      exact (ho.sacProdDeliv j hj w t hsp k hne).imp (hm.hmDeliv _ _ _) (hm.hmDeliv _ _ _)
  openSentDeliv j hj w r hne hos := by
    rcases eq_or_ne j i with rfl | hji
    · exact hosD w r hne (by rwa [hst, updParty_self] at hos)
    · rw [hst, updParty_of_ne _ hji] at hos
      exact hm.hmDeliv _ _ _ (ho.openSentDeliv j hj w r hne hos)
  linOpenInv := hlin
  respHon sk z hs hr := by
    rw [hst] at hr ⊢
    refine (ho.respHon sk z hs hr).imp id fun hsm => ?_
    by_cases hsi : sk.sender = i
    · rw [hsi, updParty_self]
      exact hsmMono sk (hsi ▸ hsm)
    · rwa [updParty_of_ne _ hsi]

/-- `linOpenInv` preservation when `mpGMWPairLinOpen` entries, `openSent`, and `pivotOpenD` are
unchanged. -/
theorem HonestOcc.linOpenInv_of_same {h₀ : Fin n} (ho : HonestOcc κ C h₀ s)
    {i : Fin n} {p' : AuthGMWPartyState n} (hst : s'.st = s.st.updParty i p')
    (hos : p'.openSent = (s.st.party i).openSent)
    (hpO : s'.pivotOpenD = s.pivotOpenD)
    (hop : ∀ e r, edgeParty e r ∉ C → ∀ w rRole,
      ((s'.hm e).hcomAnd.hcom.bank r).opened (mpGMWPairLinOpen κ w rRole) =
        ((s.hm e).hcomAnd.hcom.bank r).opened (mpGMWPairLinOpen κ w rRole)) :
    ∀ e r, edgeParty e r ∉ C → ∀ w rRole d,
      ((s'.hm e).hcomAnd.hcom.bank r).opened (mpGMWPairLinOpen κ w rRole) = some d →
        rRole = 1 - r ∧ (s'.st.party (edgeParty e r)).openSent (w, edgeParty e (1 - r)) = true ∧
          (edgeParty e r = h₀ → edgeParty e (1 - r) ∉ C →
            d = s'.pivotOpenD (w, edgeParty e (1 - r))) := fun e r hr w rRole d hd => by
  rw [hop e r hr w rRole] at hd
  rw [hst, updParty_proj s.st i p' AuthGMWPartyState.openSent hos, hpO]
  exact ho.linOpenInv e r hr w rRole d hd

/-- `HonestOcc` shortcut when `updParty i p'` preserves `mh.bits`, `hm`, `pivotOpenD`, and all
occupancy/delivery flags. -/
theorem HonestOcc.of_updParty_same_occ {h₀ : Fin n} (ho : HonestOcc κ C h₀ s)
    {i : Fin n} (hi : i ∉ C) {p' : AuthGMWPartyState n} (hst : s'.st = s.st.updParty i p')
    (hmh : ∀ k, (s'.mh.bank k).bits = (s.mh.bank k).bits) (hhm : s'.hm = s.hm)
    (hpO : s'.pivotOpenD = s.pivotOpenD)
    (hz : p'.zeroCommitted = (s.st.party i).zeroCommitted)
    (hs : p'.started = (s.st.party i).started)
    (hwc : p'.wireCmd = (s.st.party i).wireCmd)
    (hsc : p'.shareCommitted = (s.st.party i).shareCommitted)
    (hss : p'.sacStarted = (s.st.party i).sacStarted)
    (hsp : p'.sacProdCommitted = (s.st.party i).sacProdCommitted)
    (hcc : p'.sacCoinCommitted = (s.st.party i).sacCoinCommitted)
    (hsm : p'.syncMaskCommitted = (s.st.party i).syncMaskCommitted)
    (hos : p'.openStarted = (s.st.party i).openStarted)
    (hsn : p'.openSent = (s.st.party i).openSent) :
    HonestOcc κ C h₀ s' :=
  have hm : SubMono s s' :=
    ⟨fun k _ _ h => by rwa [hmh k], fun _ _ _ _ h => by rwa [hhm],
     fun _ _ _ _ h => by rwa [hhm], fun _ _ _ h => by rwa [hhm], fun _ _ _ h => by rwa [hhm]⟩
  ho.of_updParty hm hst (fun j _ => hmh j)
    (fun w sl hib => by
      rw [hmh i, ho.mhOcc i hi w sl hib]
      cases sl <;> simp [honMHOcc, hs, hwc, hsc, hss, hsp, hcc, hsm])
    (fun _ _ _ => by rw [hhm])
    (fun e r hr => by rw [hhm, hz, ← hr]; exact ho.pairZeroOcc e r (hr.symm ▸ hi))
    (fun _ _ _ _ => by rw [hhm])
    (fun e r hr w sl hib => by
      rw [hhm, ho.pairOcc e r (hr.symm ▸ hi) w sl hib, hr]
      cases sl <;> simp [honPairOcc, hs, hwc, hsc, hss, hsm])
    (fun _ _ _ _ => by rw [hhm])
    (fun e r hr w mid hib => by
      rw [hhm, ho.mulReq e r (hr.symm ▸ hi) w mid hib, hr]
      cases mid <;> simp [honMulReq, hs, hwc, hss, hos])
    (fun w a b j hne => by rw [hhm]; exact ho.inOwnerDeliv i hi w (hsc ▸ a) (hwc ▸ b) j hne)
    (fun w ow a b hne => by rw [hhm]; exact ho.inOtherDeliv i hi w ow (hsc ▸ a) (hwc ▸ b) hne)
    (fun w w₁ w₂ a b j hne => by rw [hhm]; exact ho.andDeliv i hi w w₁ w₂ (hsc ▸ a) (hwc ▸ b) j hne)
    (fun w t a j hne => by rw [hhm]; exact ho.sacProdDeliv i hi w t (hsp ▸ a) j hne)
    (fun w r hne a => by rw [hhm]; exact ho.openSentDeliv i hi w r hne (hsn ▸ a))
    (ho.linOpenInv_of_same hst hsn hpO fun _ _ _ _ _ => by rw [hhm])
    (fun _ h => hsm.symm ▸ h)

/-- Helper: `SubMono` preserves `pairMulShare` on any delivered session. -/
theorem SubMono.pairMulShare_eq_of_deliv (hm : SubMono s s') (hI : Inv κ c C hH s sF)
    {i j : Fin n} (hne : i ≠ j) {mId : ℕ}
    (hd : ((s.hm (findPair i j hne)).mulSlots mId).delivered (pairRoleOf i j) = true) :
    pairMulShare s'.hm i j hne mId = pairMulShare s.hm i j hne mId := by
  obtain ⟨_, uv, _, huv, _⟩ := hI.hm.delivSound _ _ _ hd
  exact hm.pairMulShare_eq hne (by simp [huv])

/-- `NonPivotBits` frame lemma for `s'.st = s.st.updParty i p'` under `SubMono s s'`. -/
theorem NonPivotBits.of_updParty (hI : Inv κ c C hH s sF) (hm : SubMono s s')
    {i : Fin n} {p' : AuthGMWPartyState n} (hst : s'.st = s.st.updParty i p')
    (hmhOther : ∀ j, j ≠ i → (s'.mh.bank j).bits = (s.mh.bank j).bits)
    (hhmOther : ∀ e r, edgeParty e r ≠ i →
      ((s'.hm e).hcomAnd.hcom.bank r).bits = ((s.hm e).hcomAnd.hcom.bank r).bits)
    (hpzSelf : ∀ e r, edgeParty e r = i → p'.zeroCommitted = true →
      ((s'.hm e).hcomAnd.hcom.bank r).bits mpGMWPairZero = some false)
    (hmhSelf : i ≠ pivot C hH → ∀ w sl, sl.inBounds κ →
      ((s'.mh.bank i).bits (mpGMWMultiSlot n κ w sl)).isSome = true →
        (s'.mh.bank i).bits (mpGMWMultiSlot n κ w sl) = some (honMHVal i p' w sl))
    (hpvSelf : i ≠ pivot C hH → ∀ e r, edgeParty e r = i → ∀ w sl, sl.inBounds κ → ∀ b,
      honPairDirectVal i (edgeParty e (1 - r)) p' w sl = some b →
      (((s'.hm e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w sl)).isSome = true →
        ((s'.hm e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w sl) = some b)
    (hinOwn : i ≠ pivot C hH → ∀ w, p'.shareCommitted w = true → p'.wireCmd w = some (.input i) →
      p'.share w = xorPeers i fun j =>
        if h : i ≠ j then pairMulShare s'.hm i j h (mpGMWMulId κ w .input) else false)
    (hloc : i ≠ pivot C hH → ∀ w w₁ w₂, p'.started w = true →
      p'.wireCmd w = some (.gate (.and w₁ w₂)) → p'.locAnd w = (p'.share w₁ && p'.share w₂))
    (hand : i ≠ pivot C hH → ∀ w w₁ w₂, p'.shareCommitted w = true →
      p'.wireCmd w = some (.gate (.and w₁ w₂)) →
      p'.share w = ((p'.share w₁ && p'.share w₂) ^^ xorPeers i fun j =>
        if h : i ≠ j then
          pairMulShare s'.hm i j h (mpGMWMulId κ w .ab) ^^
            pairMulShare s'.hm i j h (mpGMWMulId κ w .ba)
        else false))
    (hsac : i ≠ pivot C hH → ∀ w w₁ w₂ t, p'.sacProdCommitted (w, t) = true →
      p'.wireCmd w = some (.gate (.and w₁ w₂)) →
      p'.sacProd (w, t) = ((p'.sacMask (w, t) && p'.share w₂) ^^ xorPeers i fun j =>
        if h : i ≠ j then
          pairMulShare s'.hm i j h (mpGMWMulId κ w (.sacAY t)) ^^
            pairMulShare s'.hm i j h (mpGMWMulId κ w (.sacYA t))
        else false)) :
    NonPivotBits κ C (pivot C hH) s' where
  mhVal j hj hj0 w sl hib hs := by
    rcases eq_or_ne j i with rfl | hji
    · rw [hst, updParty_self]
      exact hmhSelf hj0 w sl hib hs
    · rw [hst, updParty_of_ne _ hji, hmhOther j hji]
      exact hI.np.mhVal j hj hj0 w sl hib (by rwa [← hmhOther j hji])
  pairZeroVal e r hr hz := by
    by_cases hri : edgeParty e r = i
    · rw [hst, hri, updParty_self] at hz
      exact hpzSelf e r hri hz
    · rw [hst, updParty_of_ne _ hri] at hz
      rw [hhmOther e r hri]
      exact hI.np.pairZeroVal e r hr hz
  pairVal e r hr hr0 w sl hib b hdv hs := by
    by_cases hri : edgeParty e r = i
    · rw [hst, hri, updParty_self] at hdv
      exact hpvSelf (hri ▸ hr0) e r hri w sl hib b hdv hs
    · rw [hst, updParty_of_ne _ hri] at hdv
      rw [hhmOther e r hri]
      exact hI.np.pairVal e r hr hr0 w sl hib b hdv (by rwa [← hhmOther e r hri])
  inOwnerShare j hj hj0 w hsc hwc := by
    rcases eq_or_ne j i with rfl | hji
    · rw [hst, updParty_self] at hsc hwc ⊢
      exact hinOwn hj0 w hsc hwc
    · rw [hst, updParty_of_ne _ hji] at hsc hwc ⊢
      rw [hI.np.inOwnerShare j hj hj0 w hsc hwc]
      refine xorPeers_congr fun k hk => ?_
      simp only [dite_eq_left hk.symm]
      exact (hm.pairMulShare_eq_of_deliv hI hk.symm
        (hI.occ.inOwnerDeliv j hj w hsc hwc k hk.symm)).symm
  locAndEq j hj hj0 w w₁ w₂ hs hwc := by
    rcases eq_or_ne j i with rfl | hji
    · rw [hst, updParty_self] at hs hwc ⊢
      exact hloc hj0 w w₁ w₂ hs hwc
    · rw [hst, updParty_of_ne _ hji] at hs hwc ⊢
      exact hI.np.locAndEq j hj hj0 w w₁ w₂ hs hwc
  andShare j hj hj0 w w₁ w₂ hsc hwc := by
    rcases eq_or_ne j i with rfl | hji
    · rw [hst, updParty_self] at hsc hwc ⊢
      exact hand hj0 w w₁ w₂ hsc hwc
    · rw [hst, updParty_of_ne _ hji] at hsc hwc ⊢
      rw [hI.np.andShare j hj hj0 w w₁ w₂ hsc hwc]
      congr 1
      refine xorPeers_congr fun k hk => ?_
      obtain ⟨d1, d2⟩ := hI.occ.andDeliv j hj w w₁ w₂ hsc hwc k hk.symm
      simp only [dite_eq_left hk.symm, hm.pairMulShare_eq_of_deliv hI hk.symm d1,
        hm.pairMulShare_eq_of_deliv hI hk.symm d2]
  sacProdEq j hj hj0 w w₁ w₂ t hsp hwc := by
    rcases eq_or_ne j i with rfl | hji
    · rw [hst, updParty_self] at hsp hwc ⊢
      exact hsac hj0 w w₁ w₂ t hsp hwc
    · rw [hst, updParty_of_ne _ hji] at hsp hwc ⊢
      rw [hI.np.sacProdEq j hj hj0 w w₁ w₂ t hsp hwc]
      congr 1
      refine xorPeers_congr fun k hk => ?_
      obtain ⟨d1, d2⟩ := hI.occ.sacProdDeliv j hj w t hsp k hk.symm
      simp only [dite_eq_left hk.symm, hm.pairMulShare_eq_of_deliv hI hk.symm d1,
        hm.pairMulShare_eq_of_deliv hI hk.symm d2]

/-- `NonPivotBits` shortcut when `mh.bits`, `hm.bits`, `hm.shares`, and all value/share fields are
unchanged (for either pivot or non-pivot `i`). -/
theorem NonPivotBits.of_updParty_same_vals (hI : Inv κ c C hH s sF) (hm : SubMono s s')
    {i : Fin n} (hi : i ∉ C) {p' : AuthGMWPartyState n} (hst : s'.st = s.st.updParty i p')
    (hmh : ∀ k, (s'.mh.bank k).bits = (s.mh.bank k).bits)
    (hhm : ∀ e r, ((s'.hm e).hcomAnd.hcom.bank r).bits = ((s.hm e).hcomAnd.hcom.bank r).bits)
    (hz : p'.zeroCommitted = (s.st.party i).zeroCommitted)
    (hs : p'.started = (s.st.party i).started)
    (hwc : p'.wireCmd = (s.st.party i).wireCmd)
    (hsc : p'.shareCommitted = (s.st.party i).shareCommitted)
    (hsp : p'.sacProdCommitted = (s.st.party i).sacProdCommitted)
    (hsh : p'.share = (s.st.party i).share) (hla : p'.locAnd = (s.st.party i).locAnd)
    (hcr : p'.crossShare = (s.st.party i).crossShare)
    (hsmk : p'.sacMask = (s.st.party i).sacMask) (hspr : p'.sacProd = (s.st.party i).sacProd)
    (hscb : i ≠ pivot C hH → p'.sacCoinBit = (s.st.party i).sacCoinBit)
    (hsmb : p'.syncMaskBit = (s.st.party i).syncMaskBit) :
    NonPivotBits κ C (pivot C hH) s' :=
  NonPivotBits.of_updParty hI hm hst (fun j _ => hmh j) (fun e r _ => hhm e r)
    (fun e r hr hzt => by
      rw [hhm]; exact hI.np.pairZeroVal e r (hr.symm ▸ hi) (by rw [hr, ← hz]; exact hzt))
    (fun hi0 w sl hib hso => by
      rw [hmh i, hI.np.mhVal i hi hi0 w sl hib (by rwa [← hmh i])]
      cases sl <;> simp [honMHVal, hsh, hla, hcr, hsmk, hspr, hscb hi0, hsmb])
    (fun hi0 e r hr w sl hib b hdv hso => by
      rw [hhm e r]
      refine hI.np.pairVal e r (hr.symm ▸ hi) (hr.symm ▸ hi0) w sl hib b ?_ (by rwa [← hhm e r])
      rw [hr]
      cases sl with
      | share | locAnd | cross | sacMask _ | mask _ _ =>
        simpa [honPairDirectVal, hsh, hla, hcr, hsmk, hsmb] using hdv
      | _ => cases hdv)
    (fun hi0 w a b => by
      rw [hsh, hI.np.inOwnerShare i hi hi0 w (hsc ▸ a) (hwc ▸ b)]
      refine xorPeers_congr fun k hk => ?_
      simp only [dite_eq_left hk.symm]
      exact (hm.pairMulShare_eq_of_deliv hI hk.symm
        (hI.occ.inOwnerDeliv i hi w (hsc ▸ a) (hwc ▸ b) k hk.symm)).symm)
    (fun hi0 w w₁ w₂ a b => by
      rw [hla, hsh]; exact hI.np.locAndEq i hi hi0 w w₁ w₂ (hs ▸ a) (hwc ▸ b))
    (fun hi0 w w₁ w₂ a b => by
      rw [hsh, hI.np.andShare i hi hi0 w w₁ w₂ (hsc ▸ a) (hwc ▸ b)]
      congr 1
      refine xorPeers_congr fun k hk => ?_
      obtain ⟨d1, d2⟩ := hI.occ.andDeliv i hi w w₁ w₂ (hsc ▸ a) (hwc ▸ b) k hk.symm
      simp only [dite_eq_left hk.symm, hm.pairMulShare_eq_of_deliv hI hk.symm d1,
        hm.pairMulShare_eq_of_deliv hI hk.symm d2])
    (fun hi0 w w₁ w₂ t a b => by
      rw [hspr, hsmk, hsh, hI.np.sacProdEq i hi hi0 w w₁ w₂ t (hsp ▸ a) (hwc ▸ b)]
      congr 1
      refine xorPeers_congr fun k hk => ?_
      obtain ⟨d1, d2⟩ := hI.occ.sacProdDeliv i hi w t (hsp ▸ a) k hk.symm
      simp only [dite_eq_left hk.symm, hm.pairMulShare_eq_of_deliv hI hk.symm d1,
        hm.pairMulShare_eq_of_deliv hI hk.symm d2])

/-- `syncSac_and_budget_of_mono` specialized to `s'.st = s.st.updParty i p'` with unchanged
`pivotSacD`, `pivotSacV`, and corrupt openings. -/
theorem syncSac_and_budget_of_updParty {sF' : AuthGMWState n}
    (hI : Inv κ c C hH s sF) (hm : SubMono s s')
    {i : Fin n} {p' : AuthGMWPartyState n} (hst : s'.st = s.st.updParty i p')
    (hmhOp : ∀ k ∈ C, (s'.mh.bank k).opened = (s.mh.bank k).opened)
    (hhmOp : ∀ e r, edgeParty e r ∈ C →
      ((s'.hm e).hcomAnd.hcom.bank r).opened = ((s.hm e).hcomAnd.hcom.bank r).opened)
    (hsv : p'.syncVerified = (s.st.party i).syncVerified)
    (hrd : p'.ready = (s.st.party i).ready)
    (hscc : p'.sacCoinCommitted = (s.st.party i).sacCoinCommitted)
    (hwc : ∀ w op, (s.st.party i).wireCmd w = some op → p'.wireCmd w = some op)
    (hco : p'.sacCoinOpened = (s.st.party i).sacCoinOpened)
    (hdo : p'.sacDOpened = (s.st.party i).sacDOpened)
    (hvo : p'.sacVOpened = (s.st.party i).sacVOpened)
    (hvr : p'.sacVerified = (s.st.party i).sacVerified)
    (hcb : p'.sacCoinBit = (s.st.party i).sacCoinBit)
    (hcv : p'.sacCoinVal = (s.st.party i).sacCoinVal)
    (hdv : p'.sacDVal = (s.st.party i).sacDVal)
    (hpD : s'.pivotSacD = s.pivotSacD) (hpV : s'.pivotSacV = s.pivotSacV) :
    SyncSacWF κ c C (pivot C hH) s' ∧
      totalBudget κ c C (pivot C hH) (s', sF') ≤ totalBudget κ c C (pivot C hH) (s, sF) :=
  syncSac_and_budget_of_mono hI hm
    (fun k hk _ _ h => by rwa [hmhOp k hk])
    (fun e r hr _ _ h => by rwa [hhmOp e r hr])
    (fun _ _ _ => by rw [hst]; rfl) (fun _ _ _ h => by rw [hst]; exact h)
    (fun v _ sk => by rw [hst, updParty_proj s.st i p' AuthGMWPartyState.syncVerified hsv v])
    (fun w => by rw [hst, updParty_proj s.st i p' AuthGMWPartyState.ready hrd])
    (fun j _ w t => by rw [hst, updParty_proj s.st i p' AuthGMWPartyState.sacCoinCommitted hscc j])
    (fun w op h => by
      rw [hst]
      by_cases h0 : pivot C hH = i
      · rw [h0, updParty_self]; exact hwc w op (h0 ▸ h)
      · rwa [updParty_of_ne _ h0])
    (fun w t => by rw [hst, updParty_proj s.st i p' AuthGMWPartyState.sacCoinOpened hco])
    (fun w t => by rw [hst, updParty_proj s.st i p' AuthGMWPartyState.sacDOpened hdo])
    (fun w t => by rw [hst, updParty_proj s.st i p' AuthGMWPartyState.sacVOpened hvo])
    (fun w t => by rw [hst, updParty_proj s.st i p' AuthGMWPartyState.sacVerified hvr])
    (fun w t _ => by rw [hst, updParty_proj s.st i p' AuthGMWPartyState.sacCoinBit hcb])
    (fun w t _ => ⟨by rw [hst, updParty_proj s.st i p' AuthGMWPartyState.sacCoinVal hcv],
      by rw [hpD]⟩)
    (fun w t _ => ⟨by rw [hst, updParty_proj s.st i p' AuthGMWPartyState.sacDVal hdv],
      by rw [hpV]⟩)

/-- `inShift` is unchanged on `updParty i p'` when `wireCmd` is monotone and `sF` is unchanged
(since any `shares.isSome` on `.input` forces `h` to have already started `w`). -/
theorem inShift_eq_of_updParty_wcMono (hI : Inv κ c C hH s sF)
    {i : Fin n} {p' : AuthGMWPartyState n} (hst : s'.st = s.st.updParty i p')
    (hwc : ∀ w op, (s.st.party i).wireCmd w = some op → p'.wireCmd w = some op)
    (w : ℕ) (h : Fin n) (hh : h ∉ C) (hne : pivot C hH ≠ h)
    (hsh : ((s.hm (findPair (pivot C hH) h hne)).mulSlots (mpGMWMulId κ w .input)).shares.isSome =
      true) : inShift s' sF w h = inShift s sF w h := by
  dsimp only [inShift]
  rw [hst]
  by_cases hhi : h = i
  · subst hhi
    rw [updParty_self]
    obtain ⟨uv, huv⟩ := Option.isSome_iff_exists.mp hsh
    obtain ⟨sp, _, _, hq0, hq1, _⟩ := hI.hm.sharesSound _ _ uv huv
    have hrh : ((s.hm (findPair (pivot C hH) h hne)).mulSlots (mpGMWMulId κ w .input)).req
        (1 - pairRoleOf (pivot C hH) h) = some sp := by
      cases 1 - pairRoleOf (pivot C hH) h using Fin.cases with
      | zero => exact hq0
      | succ r => fin_cases r; exact hq1
    have heh : edgeParty (findPair (pivot C hH) h hne) (1 - pairRoleOf (pivot C hH) h) = h :=
      edgeParty_findPair_other hne
    rw [hI.occ.mulReq _ _ (heh.symm ▸ hh) w .input trivial, heh] at hrh
    dsimp only [honMulReq] at hrh
    split_ifs at hrh with hg
    have hsth : (s.st.party h).started w = true := (Bool.and_eq_true_iff.mp hg).1
    obtain ⟨op, hop⟩ := Option.isSome_iff_exists.mp (hI.ideal.wireCmdStarted h hh w hsth).2
    rw [hop, hwc w op hop]
  · rw [updParty_of_ne _ hhi]

/-- Build `PivotStable` for `s'.st = s.st.updParty i p'` when `sF`, `ω`, `pivotSacD`, `pivotOpenD`,
`ready`, `sacDOpened`, `sacCoinVal`, `openSent`, `sacCoinOpened`, and `sacCoinBit` (on active
entries) are unchanged. -/
theorem PivotStable.of_updParty_no_reveal (hI : Inv κ c C hH s sF) (hm : SubMono s s')
    {i : Fin n} {p' : AuthGMWPartyState n} (hst : s'.st = s.st.updParty i p')
    (hpD : s'.pivotSacD = s.pivotSacD) (hpO : s'.pivotOpenD = s.pivotOpenD)
    (hwc : ∀ w op, (s.st.party i).wireCmd w = some op → p'.wireCmd w = some op)
    (hs : ∀ w, (s.st.party i).started w = true → p'.started w = true)
    (hsc : ∀ w, (s.st.party i).shareCommitted w = true → p'.shareCommitted w = true)
    (hrd : p'.ready = (s.st.party i).ready)
    (hss : ∀ w t, (s.st.party i).sacStarted (w, t) = true → p'.sacStarted (w, t) = true)
    (hsp : ∀ w t, (s.st.party i).sacProdCommitted (w, t) = true →
      p'.sacProdCommitted (w, t) = true)
    (hcc : ∀ w t, (s.st.party i).sacCoinCommitted (w, t) = true →
      p'.sacCoinCommitted (w, t) = true)
    (hco : p'.sacCoinOpened = (s.st.party i).sacCoinOpened)
    (hcb : p'.sacCoinBit = (s.st.party i).sacCoinBit)
    (hdo : p'.sacDOpened = (s.st.party i).sacDOpened)
    (hcv : p'.sacCoinVal = (s.st.party i).sacCoinVal)
    (hsn : p'.openSent = (s.st.party i).openSent)
    (hsm : ∀ sk, (s.st.party i).syncMaskCommitted sk = true → p'.syncMaskCommitted sk = true)
    (ω : Coins n κ c) :
    PivotStable κ c C (pivot C hH) s s' sF sF ω ω := by
  have his := inShift_eq_of_updParty_wcMono hI hst hwc
  by_cases hi0 : i = pivot C hH
  · subst hi0
    have hp0 : s'.st.party (pivot C hH) = p' := by rw [hst, updParty_self]
    refine {
      sub := hm, wiresMono := fun _ _ h => h, inVal0Mono := fun _ _ _ => rfl, inShiftEq := his
      wc0Mono := fun w op h => by rw [hp0]; exact hwc w op h
      started0Mono := fun w h => by rw [hp0]; exact hs w h
      sc0Mono := fun w h => by rw [hp0]; exact hsc w h
      ready0Mono := fun w h => by rw [hp0, hrd]; exact h
      ready0Jump := fun w h0 h1 => by rw [hp0, hrd, h0] at h1; cases h1
      sacProd0Mono := fun w t h => by rw [hp0]; exact hsp w t h
      sacMaskEq := fun w t hss0 => by
        simp only [realSacMask0, hp0, hpD, hdo, hcv]
        by_cases hd : (s.st.party (pivot C hH)).sacDOpened (w, t) = true
        · rw [ite_eq_left hd, ite_eq_left hd]
          obtain ⟨hst0, _, w₁, w₂, hw⟩ := hI.pwf0.sacStartedWF w t hss0
          have hr1 := hI.pwf0.startedDeps w _ hst0 hw w₁ (by simp [AuthGMWWireOp.deps])
          rw [hw, hwc w _ hw]
          dsimp only
          rw [realReadyShare0_eq_of_mono hI hm (fun _ _ h => h) hr1]
        · rw [ite_eq_right hd, ite_eq_right hd]
          simp only [hss0, hss w t hss0, true_and]
      padEq := fun w h _ _ _ => by
        dsimp only [realPad0]
        rw [hp0, hpO, hsn]
        by_cases hos : (s.st.party (pivot C hH)).openSent (w, h) = true
        · rw [ite_eq_left hos, ite_eq_left hos]
          have hr := hI.pwf0.openStartedWF w h (hI.pwf0.openSentWF w h hos).1
          rw [realReadyShare0_eq_of_mono hI hm (fun _ _ h => h) hr]
        · rw [ite_eq_right hos, ite_eq_right hos]
      sacCoinEq := fun w t hcc0 => by
        simp only [realSacCoin0, hp0, hco, hcb, hcc0, hcc w t hcc0, true_and]
      syncMaskMatch := fun sk hsm0 hloc => by
        have hpub : s'.st.pub = s.st.pub := by rw [hst, updParty_pub]
        simp only [realSyncMask0, hp0, hpub, hloc, hsm0, hsm sk hsm0, true_and] }
  · exact PivotStable.of_same_pivot hI hm (by rw [hst, updParty_of_ne _ (Ne.symm hi0)])
      (by rw [hst]; rfl) hpD hpO (fun _ _ h => h) (fun _ _ _ => rfl) his ω

/-- `realShare0` is globally equal when `shareCommitted` and `ready` are unchanged on `h₀`. -/
theorem PivotStable.share0_fun_eq {sF' : AuthGMWState n} {ω ω' : Coins n κ c}
    (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω') (hI : Inv κ c C hH s sF)
    (hsc : (s'.st.party (pivot C hH)).shareCommitted = (s.st.party (pivot C hH)).shareCommitted)
    (hrd : (s'.st.party (pivot C hH)).ready = (s.st.party (pivot C hH)).ready) :
    realShare0 κ c C (pivot C hH) s' sF' ω' = realShare0 κ c C (pivot C hH) s sF ω :=
  funext fun u => by
    cases h : (s.st.party (pivot C hH)).shareCommitted u
    · simp [realShare0, hsc, hrd, h, hI.pwf0.not_ready_of_not_sc h]
    · exact hS.share0_eq hI h

/-- `realLocAnd0` is globally equal when `started` is unchanged on `h₀`. -/
theorem PivotStable.locAnd0_fun_eq {sF' : AuthGMWState n} {ω ω' : Coins n κ c}
    (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω') (hI : Inv κ c C hH s sF)
    (hst : (s'.st.party (pivot C hH)).started = (s.st.party (pivot C hH)).started) :
    realLocAnd0 κ (pivot C hH) s' sF' = realLocAnd0 κ (pivot C hH) s sF :=
  funext fun u => by
    cases h : (s.st.party (pivot C hH)).started u
    · simp [realLocAnd0, hst, h]
    · exact hS.locAnd0_eq hI h

/-- `realCross0` is globally equal when `shareCommitted` is unchanged on `h₀`. -/
theorem PivotStable.cross0_fun_eq {sF' : AuthGMWState n} {ω ω' : Coins n κ c}
    (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω') (hI : Inv κ c C hH s sF)
    (hsc : (s'.st.party (pivot C hH)).shareCommitted = (s.st.party (pivot C hH)).shareCommitted) :
    (fun wk : ℕ × Fin n => realCross0 κ c C (pivot C hH) s' sF' ω' wk.1 wk.2) =
      (fun wk => realCross0 κ c C (pivot C hH) s sF ω wk.1 wk.2) :=
  funext fun ⟨u, k⟩ => by
    cases h : (s.st.party (pivot C hH)).shareCommitted u
    · simp [realCross0, hsc, h]
    · exact hS.cross0_eq hI h k

/-- `realSyncMask0` is globally equal when `syncMaskCommitted` is unchanged on `h₀`. -/
theorem PivotStable.syncMask0_fun_eq {sF' : AuthGMWState n} {ω ω' : Coins n κ c}
    (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω') (hI : Inv κ c C hH s sF)
    (hsm : (s'.st.party (pivot C hH)).syncMaskCommitted =
      (s.st.party (pivot C hH)).syncMaskCommitted) :
    realSyncMask0 κ c C (pivot C hH) s' sF' ω' = realSyncMask0 κ c C (pivot C hH) s sF ω :=
  funext fun sk => by
    cases h : (s.st.party (pivot C hH)).syncMaskCommitted sk
    · simp [realSyncMask0, hsm, h]
    · exact hS.syncMask0_eq hI h

/-- `realSacMask0` is globally equal when `sacStarted` and `sacDOpened` are unchanged on `h₀`. -/
theorem PivotStable.sacMask0_fun_eq {sF' : AuthGMWState n} {ω ω' : Coins n κ c}
    (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω') (hI : Inv κ c C hH s sF)
    (hss : (s'.st.party (pivot C hH)).sacStarted = (s.st.party (pivot C hH)).sacStarted)
    (hdo : (s'.st.party (pivot C hH)).sacDOpened = (s.st.party (pivot C hH)).sacDOpened) :
    (fun wt : ℕ × ℕ => realSacMask0 κ c (pivot C hH) s' sF' ω' wt.1 wt.2) =
      (fun wt => realSacMask0 κ c (pivot C hH) s sF ω wt.1 wt.2) :=
  funext fun ⟨u, t⟩ => by
    cases h : (s.st.party (pivot C hH)).sacStarted (u, t)
    · simp [realSacMask0, hss, hdo, h, hI.pwf0.not_sacDOpen_of_not_ss h]
    · exact hS.sacMaskEq u t h

/-- `realSacProd0` is globally equal when `sacProdCommitted` is unchanged on `h₀`. -/
theorem PivotStable.sacProd0_fun_eq {sF' : AuthGMWState n} {ω ω' : Coins n κ c}
    (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω') (hI : Inv κ c C hH s sF)
    (hsp : (s'.st.party (pivot C hH)).sacProdCommitted =
      (s.st.party (pivot C hH)).sacProdCommitted) :
    (fun wt : ℕ × ℕ => realSacProd0 κ c C (pivot C hH) s' sF' ω' wt.1 wt.2) =
      (fun wt => realSacProd0 κ c C (pivot C hH) s sF ω wt.1 wt.2) :=
  funext fun ⟨u, t⟩ => by
    cases h : (s.st.party (pivot C hH)).sacProdCommitted (u, t)
    · simp [realSacProd0, hsp, h]
    · exact hS.sacProd0_eq hI h

/-- `realSacCoin0` is globally equal when `sacCoinCommitted` and `sacCoinOpened` are unchanged on
`h₀`. -/
theorem PivotStable.sacCoin0_fun_eq {sF' : AuthGMWState n} {ω ω' : Coins n κ c}
    (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω') (hI : Inv κ c C hH s sF)
    (hcc : (s'.st.party (pivot C hH)).sacCoinCommitted =
      (s.st.party (pivot C hH)).sacCoinCommitted)
    (hco : (s'.st.party (pivot C hH)).sacCoinOpened = (s.st.party (pivot C hH)).sacCoinOpened) :
    (fun wt : ℕ × ℕ => realSacCoin0 κ c (pivot C hH) s' ω' wt.1 wt.2) =
      (fun wt => realSacCoin0 κ c (pivot C hH) s ω wt.1 wt.2) :=
  funext fun ⟨u, t⟩ => by
    cases h : (s.st.party (pivot C hH)).sacCoinCommitted (u, t)
    · simp [realSacCoin0, hcc, hco, h, hI.pwf0.not_sacCoinOpen_of_not_cc h]
    · exact hS.sacCoinEq u t h

/-- `mkRealSnap.st` after `updParty i p'` on a non-pivot honest party `i ≠ h₀` (same `sF`). -/
theorem PivotStable.mkRealSt_updParty_other {ω ω' : Coins n κ c}
    (hS : PivotStable κ c C (pivot C hH) s s' sF sF ω ω') (hI : Inv κ c C hH s sF)
    {i : Fin n} (hi : i ∉ C) (hi0 : i ≠ pivot C hH) {p' pR : AuthGMWPartyState n}
    (hst : s'.st = s.st.updParty i p')
    (hpR : { p' with
        wireCmd := fun w => sF.wireCmd w i
        inputVal := fun w => sF.inputVal w i
        openVote := fun wr => sF.openVote wr.1 wr.2 i
        opened := fun w => if sF.opened w i then sF.wires w else none } = pR) :
    (mkRealSnap κ c C (pivot C hH) s' sF ω').st =
      (mkRealSnap κ c C (pivot C hH) s sF ω).st.updParty i pR := by
  refine AuthGMWHybridState.ext (funext fun j => ?_) (by simp [mkRealSnap, hst, updParty_pub])
  dsimp only [mkRealSnap]
  by_cases hji : j = i
  · subst hji
    rw [updParty_self]
    simpa only [mkRealParty, hi, hi0, ↓reduceIte, hst, updParty_self] using hpR
  · rw [updParty_of_ne _ hji]
    by_cases hj0 : j = pivot C hH
    · subst hj0
      exact hS.mkRealParty_pivot_eq hI (by rw [hst, updParty_of_ne _ hji])
        (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    · by_cases hjC : j ∈ C
      · simp [mkRealParty, hjC]
      · simp [mkRealParty, hjC, hj0, hst, updParty_of_ne _ hji]

/-- `mkRealSnap.st` after `updParty h₀ p'` on the pivot (same `sF`). -/
theorem PivotStable.mkRealSt_updParty_pivot {ω ω' : Coins n κ c}
    {p' pR : AuthGMWPartyState n} (hst : s'.st = s.st.updParty (pivot C hH) p')
    (hpR : mkRealParty κ c C (pivot C hH) s' sF ω' (pivot C hH) = pR) :
    (mkRealSnap κ c C (pivot C hH) s' sF ω').st =
      (mkRealSnap κ c C (pivot C hH) s sF ω).st.updParty (pivot C hH) pR := by
  refine AuthGMWHybridState.ext (funext fun j => ?_) (by simp [mkRealSnap, hst, updParty_pub])
  dsimp only [mkRealSnap]
  by_cases hj0 : j = pivot C hH
  · subst hj0
    rw [updParty_self]
    exact hpR
  · rw [updParty_of_ne _ hj0]
    by_cases hjC : j ∈ C
    · simp [mkRealParty, hjC]
    · simp [mkRealParty, hjC, hj0, hst, updParty_of_ne _ hj0]

end InvFrame

/-! ### Compositional reconstruction lifters `liftMH` and `liftEdge` -/

section Lift

variable {n : ℕ}

/-- Fixed-state `fMultiHCom` reconstruction map parameterized by an arbitrary `mh`. -/
@[expose] def liftMH (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s' : AuthGMWSimState n) (sF' : AuthGMWState n) (ω' : Coins n κ c)
    (mh : MultiHComState n) : MultiHComState n :=
  let bk0 := mh.bank h₀
  { bank := Function.update mh.bank h₀
      { bk0 with bits := fun id => (bk0.bits id).map fun _ => realMHBit0 κ c C h₀ s' sF' ω' id } }

/-- `mkRealMH` is `liftMH` applied to `s'.mh`. -/
theorem mkRealMH_eq_liftMH (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s' : AuthGMWSimState n) (sF' : AuthGMWState n) (ω' : Coins n κ c) :
    mkRealMH κ c C h₀ s' sF' ω' = liftMH κ c C h₀ s' sF' ω' s'.mh := rfl

/-- `liftMH` commutes with `mhCommit`. -/
theorem liftMH_commit (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s' : AuthGMWSimState n) (sF' : AuthGMWState n) (ω' : Coins n κ c)
    (mh : MultiHComState n) (i : Fin n) (id : ℕ) (bSim bReal : Bool)
    (h0 : i = h₀ → realMHBit0 κ c C h₀ s' sF' ω' id = bReal)
    (hne : i ≠ h₀ → bSim = bReal) :
    liftMH κ c C h₀ s' sF' ω' (mhCommit mh i id bSim) =
      mhCommit (liftMH κ c C h₀ s' sF' ω' mh) i id bReal := by
  have hcap : ((liftMH κ c C h₀ s' sF' ω' mh).bank i).cap = (mh.bank i).cap := by
    by_cases h : i = h₀ <;> simp [liftMH, h]
  have hnone : (((liftMH κ c C h₀ s' sF' ω' mh).bank i).bits id).isNone =
      ((mh.bank i).bits id).isNone := by
    by_cases h : i = h₀ <;> simp [liftMH, h]
  dsimp only [mhCommit, MultiHComState.stepInput]
  rw [hcap, hnone]
  by_cases hg : (decide (id < (mh.bank i).cap) && ((mh.bank i).bits id).isNone) = true
  · rw [ite_eq_left hg, ite_eq_left hg]
    refine MultiHComState.ext (funext fun k => ?_)
    by_cases hi0 : i = h₀
    · subst hi0
      by_cases hk : k = i
      · subst hk
        simp only [liftMH, Function.update_self]
        refine MultiHComBank.ext rfl (funext fun id' => ?_) rfl rfl rfl rfl
        by_cases hid : id' = id
        · subst hid; simp [h0 rfl]
        · simp [Function.update_of_ne hid]
      · simp [liftMH, Function.update_of_ne hk]
    · rw [hne hi0]
      by_cases hk0 : k = h₀ <;> by_cases hki : k = i <;> simp_all [liftMH]
  · rw [ite_eq_right hg, ite_eq_right hg]

/-- `liftMH` commutes with `mhSetOpened`. -/
theorem liftMH_setOpened (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s' : AuthGMWSimState n) (sF' : AuthGMWState n) (ω' : Coins n κ c)
    (mh : MultiHComState n) (i : Fin n) (ids : List ℕ) (v : Bool) :
    liftMH κ c C h₀ s' sF' ω' (mhSetOpened mh i ids v) =
      mhSetOpened (liftMH κ c C h₀ s' sF' ω' mh) i ids v := by
  refine MultiHComState.ext (funext fun k => ?_)
  by_cases hi0 : i = h₀
  · subst hi0
    by_cases hk : k = i <;> simp [liftMH, mhSetOpened, hk]
  · by_cases hk0 : k = h₀ <;> by_cases hki : k = i <;> simp_all [liftMH, mhSetOpened]

/-- `liftMH` commutes with `mhCommitCrossAll`. -/
theorem liftMH_commitCrossAll (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s' : AuthGMWSimState n) (sF' : AuthGMWState n) (ω' : Coins n κ c)
    (w : ℕ) (i : Fin n) (crS crR : Fin n → Bool) (mh : MultiHComState n)
    (h0 : i = h₀ → ∀ j, i ≠ j →
      realMHBit0 κ c C h₀ s' sF' ω' (mpGMWMultiSlot n κ w (.cross j)) = crR j)
    (hne : i ≠ h₀ → ∀ j, i ≠ j → crS j = crR j) :
    liftMH κ c C h₀ s' sF' ω' (mhCommitCrossAll κ w i crS mh) =
      mhCommitCrossAll κ w i crR (liftMH κ c C h₀ s' sF' ω' mh) := by
  have haux : ∀ (l : List (Fin n)) (m : MultiHComState n),
      liftMH κ c C h₀ s' sF' ω' (l.foldl (fun acc j =>
        if i ≠ j then mhCommit acc i (mpGMWMultiSlot n κ w (.cross j)) (crS j) else acc) m) =
      l.foldl (fun acc j =>
        if i ≠ j then mhCommit acc i (mpGMWMultiSlot n κ w (.cross j)) (crR j) else acc)
        (liftMH κ c C h₀ s' sF' ω' m) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons j rest ih =>
      intro m
      simp only [List.foldl_cons]
      by_cases hij : i ≠ j
      · rw [ite_eq_left hij, ite_eq_left hij, ih,
          liftMH_commit κ c C h₀ s' sF' ω' m i _ (crS j) (crR j)
            (fun h => h0 h j hij) (fun h => hne h j hij)]
      · rw [ite_eq_right hij, ite_eq_right hij, ih]
  exact haux (List.finRange n) mh

/-- Under `PivotStable`, `liftMH` at `(s', sF', ω')` applied to `s.mh` equals `mkRealMH` at `s`. -/
theorem PivotStable.liftMH_base {κ c : ℕ} {C : Finset (Fin n)}
    {hH : (Finset.univ \ C).Nonempty} {s s' : AuthGMWSimState n} {sF sF' : AuthGMWState n}
    {ω ω' : Coins n κ c} (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF) :
    liftMH κ c C (pivot C hH) s' sF' ω' s.mh = mkRealMH κ c C (pivot C hH) s sF ω := by
  refine MultiHComState.ext (funext fun k => ?_)
  by_cases hk : k = pivot C hH
  · subst hk
    simp only [liftMH, mkRealMH, Function.update_self]
    refine MultiHComBank.ext rfl (funext fun id => ?_) rfl rfl rfl rfl
    dsimp only
    cases hb : (s.mh.bank (pivot C hH)).bits id with
    | none => rfl
    | some _ => simp [hS.mhBit0_eq hI (Option.isSome_iff_exists.mpr ⟨_, hb⟩)]
  · simp [liftMH, mkRealMH, Function.update_of_ne hk]

/-- Fixed-state pairwise `fHComMul` reconstruction map parameterized by an arbitrary `hs`. -/
@[expose] def liftEdge (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s' : AuthGMWSimState n) (sF' : AuthGMWState n) (ω' : Coins n κ c)
    (e : Fin (pairCount n)) (hs : HComMulState) : HComMulState :=
  match pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) h₀ with
  | none => hs
  | some r0 =>
    let peer := edgeParty e (1 - r0)
    let bank' : Fin 2 → HComState := fun role =>
      let bk := hs.hcomAnd.hcom.bank role
      if role = r0 then
        { bk with bits := fun id => (bk.bits id).map fun _ =>
            realPairBit0 κ c C h₀ s' sF' ω' e r0 id }
      else if peer ∈ C then bk
      else
        { bk with bits := fun id => (bk.bits id).map (realPeerPairBit κ c h₀ s' sF' ω' peer id) }
    let mul' : ℕ → MulSlot := fun mId =>
      let slot := hs.mulSlots mId
      { slot with shares := slot.shares.map (realMulShares κ c C h₀ s' sF' ω' e r0 mId slot) }
    { hs with
      hcomAnd := { hs.hcomAnd with hcom := { bank := bank' } }
      mulSlots := mul' }

/-- `mkRealHMEdge` is `liftEdge` applied to `s'.hm e`. -/
private theorem mkRealHMEdge_eq_liftEdge (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s' : AuthGMWSimState n) (sF' : AuthGMWState n) (ω' : Coins n κ c) (e : Fin (pairCount n)) :
    mkRealHMEdge κ c C h₀ s' sF' ω' e = liftEdge κ c C h₀ s' sF' ω' e (s'.hm e) := rfl

private theorem liftEdge_cap_bits (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s' : AuthGMWSimState n) (sF' : AuthGMWState n) (ω' : Coins n κ c)
    (e : Fin (pairCount n)) (hs : HComMulState) :
    (liftEdge κ c C h₀ s' sF' ω' e hs).cap = hs.cap ∧
    ∀ r, ((liftEdge κ c C h₀ s' sF' ω' e hs).hcomAnd.hcom.bank r).cap =
        (hs.hcomAnd.hcom.bank r).cap ∧
      ∀ id, (((liftEdge κ c C h₀ s' sF' ω' e hs).hcomAnd.hcom.bank r).bits id).isNone =
        ((hs.hcomAnd.hcom.bank r).bits id).isNone := by
  dsimp only [liftEdge, HComMulState.cap]
  cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) h₀ with
  | none => exact ⟨rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩
  | some r0 =>
    refine ⟨by dsimp only; split_ifs <;> rfl, fun r => ?_⟩
    dsimp only
    split_ifs <;> exact ⟨rfl, fun _ => by simp⟩

/-- `liftEdge` commutes with `hmStep role (.commit id _)`. -/
theorem liftEdge_commit (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s' : AuthGMWSimState n) (sF' : AuthGMWState n) (ω' : Coins n κ c)
    (e : Fin (pairCount n)) (hs : HComMulState) (role : Fin 2) (id : ℕ) (bSim bReal : Bool)
    (h0 : edgeParty e role = h₀ → realPairBit0 κ c C h₀ s' sF' ω' e role id = bReal)
    (hne : edgeParty e role ≠ h₀ → bSim = bReal ∧
      (edgeParty e role ∉ C →
        realPeerPairBit κ c h₀ s' sF' ω' (edgeParty e role) id bSim = bSim)) :
    liftEdge κ c C h₀ s' sF' ω' e (hmStep role (.commit id bSim) hs) =
      hmStep role (.commit id bReal) (liftEdge κ c C h₀ s' sF' ω' e hs) := by
  obtain ⟨hcap, hnone⟩ := (liftEdge_cap_bits κ c C h₀ s' sF' ω' e hs).2 role
  have hnoneIff : ((liftEdge κ c C h₀ s' sF' ω' e hs).hcomAnd.hcom.bank role).bits id = none ↔
      (hs.hcomAnd.hcom.bank role).bits id = none := by
    rw [← Option.isNone_iff_eq_none, ← Option.isNone_iff_eq_none, hnone id]
  by_cases hg : id < (hs.hcomAnd.hcom.bank role).cap ∧ (hs.hcomAnd.hcom.bank role).bits id = none
  · rw [hmStep, HComMulState.stepInput_commit_eq hg.1 hg.2,
      hmStep, HComMulState.stepInput_commit_eq (hcap ▸ hg.1) (hnoneIff.mpr hg.2)]
    dsimp only [liftEdge]
    cases hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) h₀ with
    | none =>
      have hne' : edgeParty e role ≠ h₀ := fun h => by
        rw [← h, pairIndex_edgeParty] at hpi; cases hpi
      rw [(hne hne').1]
    | some r0 =>
      have hr0 : edgeParty e r0 = h₀ := pairEmb_of_pairIndex_eq_some hpi
      refine HComMulState.ext rfl
        (congrArg₂ HComAndState.mk (congrArg HCom2State.mk (funext fun r => ?_)) rfl) rfl
      dsimp only [HComMulState.setBankBit]
      by_cases hrr : r = role
      · subst hrr
        simp only [Function.update_self]
        by_cases h0r : r = r0
        · subst h0r
          simp only [↓reduceIte]
          refine HComState.ext rfl (funext fun id' => ?_) rfl rfl rfl rfl
          by_cases hid : id' = id
          · subst hid; simp [h0 hr0]
          · simp [Function.update_of_ne hid]
        · have hro : 1 - r0 = r := by fin_cases r <;> fin_cases r0 <;> simp_all
          have hne' : edgeParty e r ≠ h₀ := fun h => h0r (edgeParty_inj e (h.trans hr0.symm))
          obtain ⟨hbeq, hpeer⟩ := hne hne'
          by_cases hkC : edgeParty e (1 - r0) ∈ C
          · simp [h0r, hkC, hbeq]
          · simp only [h0r, hkC, ↓reduceIte]
            refine HComState.ext rfl (funext fun id' => ?_) rfl rfl rfl rfl
            by_cases hid : id' = id
            · subst hid
              dsimp only
              rw [Function.update_self, Function.update_self, Option.map_some, hro,
                hpeer (hro ▸ hkC), hbeq]
            · simp [Function.update_of_ne hid]
      · simp only [Function.update_of_ne hrr]
  · rw [hmCommit_eq_self bSim hg, hmCommit_eq_self bReal (by rwa [hcap, hnoneIff])]

/-- `liftEdge` commutes with `hmSetOpened`. -/
theorem liftEdge_setOpened (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s' : AuthGMWSimState n) (sF' : AuthGMWState n) (ω' : Coins n κ c)
    (e : Fin (pairCount n)) (hs : HComMulState) (role : Fin 2) (ids : List ℕ) (v : Bool) :
    liftEdge κ c C h₀ s' sF' ω' e (hmSetOpened hs role ids v) =
      hmSetOpened (liftEdge κ c C h₀ s' sF' ω' e hs) role ids v := by
  dsimp only [liftEdge]
  cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) h₀ with
  | none => rfl
  | some r0 =>
    refine HComMulState.ext rfl
      (congrArg₂ HComAndState.mk (congrArg HCom2State.mk (funext fun r => ?_)) rfl) rfl
    dsimp only [hmSetOpened]
    by_cases hrr : r = role
    · subst hrr
      simp only [Function.update_self]
      split_ifs <;> rfl
    · simp only [Function.update_of_ne hrr]

/-- `liftEdge` commutes with `hmSimProveAnd`. -/
theorem liftEdge_simProveAnd (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s' : AuthGMWSimState n) (sF' : AuthGMWState n) (ω' : Coins n κ c)
    (e : Fin (pairCount n)) (hs : HComMulState) (role : Fin 2) (a b d : ℕ) :
    liftEdge κ c C h₀ s' sF' ω' e (hmSimProveAnd role a b d hs) =
      hmSimProveAnd role a b d (liftEdge κ c C h₀ s' sF' ω' e hs) := by
  dsimp only [liftEdge]
  cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) h₀ with
  | none => rfl
  | some r0 =>
    dsimp only [hmSimProveAnd]
    by_cases hid : hs.hcomAnd.andSlots role d = .idle
    · rw [ite_eq_left hid, ite_eq_left hid]
      rfl
    · rw [ite_eq_right hid, ite_eq_right hid]

/-- `liftEdge` commutes with `hmStep role (.reqMul mId sp)` whenever an unrequested slot is
uncomputed. -/
theorem liftEdge_reqMul (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s' : AuthGMWSimState n) (sF' : AuthGMWState n) (ω' : Coins n κ c)
    (e : Fin (pairCount n)) (hs : HComMulState) (role : Fin 2) (mId : ℕ) (sp : MulSpec)
    (hsh : (hs.mulSlots mId).req role = none → (hs.mulSlots mId).shares = none) :
    liftEdge κ c C h₀ s' sF' ω' e (hmStep role (.reqMul mId sp) hs) =
      hmStep role (.reqMul mId sp) (liftEdge κ c C h₀ s' sF' ω' e hs) := by
  have hcap := (liftEdge_cap_bits κ c C h₀ s' sF' ω' e hs).1
  have hreq : ((liftEdge κ c C h₀ s' sF' ω' e hs).mulSlots mId).req = (hs.mulSlots mId).req := by
    dsimp only [liftEdge]
    cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) h₀ <;> rfl
  dsimp only [hmStep, HComMulState.stepInput]
  rw [hcap, hreq]
  by_cases hg : (decide (mId < hs.cap) && sp.inBounds hs.cap &&
      ((hs.mulSlots mId).req role).isNone) = true
  · rw [ite_eq_left hg, ite_eq_left hg]
    have hsn := hsh (Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp hg).2)
    dsimp only [liftEdge]
    cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) h₀ with
    | none => rfl
    | some r0 =>
      refine HComMulState.ext rfl rfl (funext fun m => ?_)
      dsimp only [HComMulState.setMul]
      by_cases hm : m = mId
      · subst hm
        simp [Function.update_self, hsn]
      · simp [Function.update_of_ne hm]
  · rw [ite_eq_right hg, ite_eq_right hg]

/-- Under `PivotStable`, `liftEdge` at `(s', sF', ω')` applied to `s.hm e` equals `mkRealHMEdge`
at `s`. -/
theorem PivotStable.liftEdge_base {κ c : ℕ} {C : Finset (Fin n)}
    {hH : (Finset.univ \ C).Nonempty} {s s' : AuthGMWSimState n} {sF sF' : AuthGMWState n}
    {ω ω' : Coins n κ c} (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF) (e : Fin (pairCount n)) :
    liftEdge κ c C (pivot C hH) s' sF' ω' e (s.hm e) =
      mkRealHMEdge κ c C (pivot C hH) s sF ω e := by
  dsimp only [liftEdge, mkRealHMEdge]
  cases hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) (pivot C hH) with
  | none => rfl
  | some r0 =>
    have hr0 : edgeParty e r0 = pivot C hH := pairEmb_of_pairIndex_eq_some hpi
    refine HComMulState.ext rfl
      (congrArg₂ HComAndState.mk (congrArg HCom2State.mk (funext fun r => ?_)) rfl)
      (funext fun mId => ?_)
    · by_cases hrr : r = r0
      · subst hrr
        simp only [↓reduceIte]
        refine HComState.ext rfl (funext fun id => ?_) rfl rfl rfl rfl
        dsimp only
        cases hb : ((s.hm e).hcomAnd.hcom.bank r).bits id with
        | none => rfl
        | some _ => simp [hS.pairBit0_eq hI hr0 (Option.isSome_iff_exists.mpr ⟨_, hb⟩)]
      · have hro : r = 1 - r0 := by fin_cases r <;> fin_cases r0 <;> simp_all
        subst hro
        by_cases hkC : edgeParty e (1 - r0) ∈ C
        · simp [hrr, hkC]
        · simp only [hrr, hkC, ↓reduceIte]
          refine HComState.ext rfl (funext fun id => ?_) rfl rfl rfl rfl
          dsimp only
          cases hb : ((s.hm e).hcomAnd.hcom.bank (1 - r0)).bits id with
          | none => rfl
          | some b => simp [hS.peerPairBit_eq hI hr0 hkC b (Option.isSome_iff_exists.mpr ⟨_, hb⟩)]
    · dsimp only
      refine MulSlot.ext rfl ?_ rfl rfl rfl
      cases huv : ((s.hm e).mulSlots mId).shares with
      | none => rfl
      | some uv =>
        obtain ⟨sp, _, _, hq0, hq1, _⟩ := hI.hm.sharesSound e mId uv huv
        have hreq : ((s.hm e).mulSlots mId).req r0 = some sp := by fin_cases r0 <;> assumption
        have hreq' := hS.sub.hmReq e mId r0 sp hreq
        have hms : realMulShares κ c C (pivot C hH) s' sF' ω' e r0 mId ((s.hm e).mulSlots mId) uv =
            realMulShares κ c C (pivot C hH) s' sF' ω' e r0 mId ((s'.hm e).mulSlots mId) uv := by
          dsimp only [realMulShares]
          rw [hreq, hreq']
        simp only [Option.map_some, hms, hS.mulShares_eq hI hr0 huv]

/-- `mkRealHMEdge` after `applyPairPeers` via `liftEdge`. -/
theorem PivotStable.mkRealHM_applyPairPeers {κ c : ℕ} {C : Finset (Fin n)}
    {hH : (Finset.univ \ C).Nonempty} {s s' : AuthGMWSimState n} {sF sF' : AuthGMWState n}
    {ω ω' : Coins n κ c} (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF) {i : Fin n}
    {gS gR : Fin 2 → Fin n → HComMulState → HComMulState}
    (hhm : s'.hm = applyPairPeers i gS s.hm)
    (hg : ∀ e role, edgeParty e role = i →
      liftEdge κ c C (pivot C hH) s' sF' ω' e (gS role (edgeParty e (1 - role)) (s.hm e)) =
        gR role (edgeParty e (1 - role)) (mkRealHMEdge κ c C (pivot C hH) s sF ω e)) :
    mkRealHMEdge κ c C (pivot C hH) s' sF' ω' =
      applyPairPeers i gR (mkRealHMEdge κ c C (pivot C hH) s sF ω) := by
  funext e
  rw [mkRealHMEdge_eq_liftEdge, hhm]
  dsimp only [applyPairPeers]
  cases hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
  | none => exact hS.liftEdge_base hI e
  | some role => exact hg e role (pairEmb_of_pairIndex_eq_some hpi)

/-- `mkRealHMEdge` after `updPair` via `liftEdge`. -/
theorem PivotStable.mkRealHM_updPair {κ c : ℕ} {C : Finset (Fin n)}
    {hH : (Finset.univ \ C).Nonempty} {s s' : AuthGMWSimState n} {sF sF' : AuthGMWState n}
    {ω ω' : Coins n κ c} (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF) {i j : Fin n} (hne : i ≠ j)
    {gS gR : Fin 2 → HComMulState → HComMulState}
    (hhm : s'.hm = updPair i j hne gS s.hm)
    (hg : liftEdge κ c C (pivot C hH) s' sF' ω' (findPair i j hne)
        (gS (pairRoleOf i j) (s.hm (findPair i j hne))) =
      gR (pairRoleOf i j) (mkRealHMEdge κ c C (pivot C hH) s sF ω (findPair i j hne))) :
    mkRealHMEdge κ c C (pivot C hH) s' sF' ω' =
      updPair i j hne gR (mkRealHMEdge κ c C (pivot C hH) s sF ω) := by
  funext e
  rw [mkRealHMEdge_eq_liftEdge, hhm]
  dsimp only [updPair]
  by_cases he : e = findPair i j hne
  · subst he
    rw [Function.update_self, Function.update_self]
    exact hg
  · rw [Function.update_of_ne he, Function.update_of_ne he]
    exact hS.liftEdge_base hI e

end Lift

section Witnesses

/-- Concrete `n = 2`, `C = {1}` witness instantiating `HMEdgeMono`, `hmCommit_bank_of_ne`,
`applyPairPeers_commit_props`, `RealPartyFlags`, `liftMH_commit`, and `liftEdge_commit`. -/
private example :
    let C : Finset (Fin 2) := {1}
    let hH : (Finset.univ \ C).Nonempty := ⟨0, by decide⟩
    let s := initState 2 0 1 C
    let sF : AuthGMWState 2 := { cap := 1 }
    let ω : Coins 2 0 1 := fun _ => false
    let e : Fin (pairCount 2) := ⟨0, by decide⟩
    let hs := s.hm e
    let hm' := applyPairPeers (0 : Fin 2)
      (fun rl j => hmStep rl (.commit 0 (![true, false] j))) s.hm
    HMEdgeMono hs (hmStep 0 (.commit 0 true) hs) ∧
    (hmStep 0 (.commit 0 true) hs).hcomAnd.hcom.bank 1 = hs.hcomAnd.hcom.bank 1 ∧
    ((hmStep 0 (.commit 0 true) hs).hcomAnd.hcom.bank 0).bits 0 = some true ∧
    HMEdgeMono (s.hm e) (hm' e) ∧
    (hm' e).mulSlots = (s.hm e).mulSlots ∧
    (mkRealParty 0 1 C (pivot C hH) s sF ω 0).wireCmd = (fun w => sF.wireCmd w 0) ∧
    ((mkRealParty 0 1 C (pivot C hH) s sF ω 0).opened 0).isNone = true ∧
    liftMH 0 1 C 0 s sF ω (mhCommit s.mh 0 0 true) =
      mhCommit (liftMH 0 1 C 0 s sF ω s.mh) 0 0 (realMHBit0 0 1 C 0 s sF ω 0) ∧
    liftEdge 0 1 C 0 s sF ω e (hmStep 0 (.commit 0 true) hs) =
      hmStep 0 (.commit 0 (realPairBit0 0 1 C 0 s sF ω e 0 0)) (liftEdge 0 1 C 0 s sF ω e hs) := by
  intro C hH s sF ω e hs hm'
  have hI := Inv.init (n := 2) 0 1 C hH
  have hcap : 0 < (hs.hcomAnd.hcom.bank 0).cap :=
    (hI.hm.cap e 0).symm ▸ Nat.add_pos_left Nat.zero_lt_one _
  have hnone : (hs.hcomAnd.hcom.bank 0).bits 0 = none := rfl
  have hstep : hmStep 0 (.commit 0 true) hs = hs.setBankBit 0 0 true := by
    rw [hmStep, HComMulState.stepInput_commit_eq hcap hnone]
  have hflags := mkRealParty_flags 0 1 (pivot C hH) s sF ω (show (0 : Fin 2) ∉ C by decide)
  have hprops := applyPairPeers_commit_props (0 : Fin 2) s.hm 0 ![true, false]
  refine ⟨HMEdgeMono.commit hs 0 0 true, hmCommit_bank_of_ne hs (by decide) 0 true, ?_,
    hprops.1 e, hprops.2.1 e, hflags.wireCmd, ?_, ?_, ?_⟩
  · simp [hstep, HComMulState.setBankBit]
  · rw [hI.mkRealParty_opened_isNone (by decide) ω 0]
    rfl
  · exact liftMH_commit 0 1 C 0 s sF ω s.mh 0 0 true _ (fun _ => rfl) fun h => absurd rfl h
  · refine liftEdge_commit 0 1 C 0 s sF ω e hs 0 0 true _ (fun _ => rfl) fun h =>
      absurd (by decide) h

/-- Empty-corruption (`C = ∅`), zero-edge (`n = 1`, `pairCount 1 = 0`), and `n = 0` boundary
witness for `IdealWF.of_updParty_same`, `RealPartyFlags`, `applyPairPeers_commit_props`, and
`HMEdgeMono.refl`. -/
private example :
    let hH : (Finset.univ \ (∅ : Finset (Fin 1))).Nonempty := ⟨0, by decide⟩
    let s := initState 1 0 1 ∅
    let sF : AuthGMWState 1 := { cap := 1 }
    let ω : Coins 1 0 1 := fun _ => false
    let p' : AuthGMWPartyState 1 := { s.st.party 0 with zeroCommitted := true }
    let s' := { s with st := s.st.updParty 0 p' }
    let hm1 := applyPairPeers (0 : Fin 1) (fun rl j => hmStep rl (.commit 0 ((fun _ => true) j)))
      s.hm
    IdealWF 1 ∅ s' sF ∧
    (mkRealParty 0 1 ∅ (pivot ∅ hH) s sF ω 0).started = (s.st.party 0).started ∧
    (∀ e, HMEdgeMono (s.hm e) (hm1 e)) ∧
    (∀ i : Fin 0, ∀ (hm : PairMap 0) e, HMEdgeMono (hm e)
      (applyPairPeers i (fun rl j => hmStep rl (.commit 0 ((fun _ => false) j))) hm e)) ∧
    HMEdgeMono (HComMulState.init 1 ∅) (HComMulState.init 1 ∅) := by
  intro hH s sF ω p' s' hm1
  have hI := Inv.init (n := 1) 0 1 ∅ hH
  have hflags := mkRealParty_flags 0 1 (pivot ∅ hH) s sF ω (i := 0) (Finset.notMem_empty 0)
  refine ⟨hI.ideal.of_updParty_same (Finset.notMem_empty 0) rfl rfl rfl rfl rfl rfl rfl,
    hflags.started, (applyPairPeers_commit_props (0 : Fin 1) s.hm 0 (fun _ => true)).1,
    fun i hm => (applyPairPeers_commit_props i hm 0 (fun _ => false)).1, HMEdgeMono.refl _⟩

end Witnesses

end Cslib.Crypto.Protocols.UC.AuthGMWSim

end
