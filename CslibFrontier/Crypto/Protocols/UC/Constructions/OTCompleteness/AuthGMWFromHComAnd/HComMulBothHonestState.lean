/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulKernel
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimProps

/-!
# Both-Honest Kernel, Invariant, and Non-Outer Steps for `hComMulProtocol`

Instantiates the universal `mkRealState` / `mkKernel` machinery of `HComMulKernel` for the
both-honest case (`0 ∉ C ∧ 1 ∉ C`).

## Main definitions

* `MulSessCoins`, `BHCoinSpace`: fixed finite coin space for the both-honest kernel.
* `bhEff`, `bhKernel`: effective secret-bit bundle and Markov kernel.
* `BHInv`: modular invariant combining `SplitHComInv`, `BHOTInv`, per-session `BHSessInv`,
  universal non-user opening soundness `BHOpenSound`, and Beaver opening tags `BHOpenTag`.

## Main results

* Frame/monotonicity lemmas (`BHOTInv.send_honest`, `BHOTInv.choose_honest`, `BHSessInv.frame`),
  active-coin congruence `bh_mkReal_congr`, and shared outer-step `BHStepOk` drivers
  (`bhStepOk_bind`, `bhStepOk_unifBool`, `bh_outer_noop`, `bh_outer_pure_noop`, `bh_outer_det`,
  `bh_outer_abort`, `bhStepOk_commitOut`, `bhStepOk_finish`).
* Non-outer step proofs (`bh_step_inl`, `bh_step_inr_inl`, `bh_step_sub0`, `bh_step_sub1`) and
  `BHInv.init`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.BitString Cslib.Probability

/-! ### Fixed coin space and lawful coordinate lenses -/

/-- Per-session random coins for the both-honest (`0 ∉ C ∧ 1 ∉ C`) simulation kernel. -/
structure MulSessCoins (κ : ℕ) : Type where
  /-- Party `0`'s random mask bit `R`. -/
  rBit : Bool
  /-- Party `1`'s OT choice bits `c^{(j)}`. -/
  choice : Fin (mulCheckReps κ) → Bool
  /-- Party `0`'s base OT mask bits `u_0^{(j)}`. -/
  u0 : Fin (mulCheckReps κ) → Bool
  /-- Party `0`'s Sub-check 1 `r`-mask bits. -/
  r1 : Fin (mulCheckReps κ) → Fin (mulCheckReps κ) → Bool
  /-- Party `0`'s Sub-check 2 `r`-mask bits. -/
  r2 : Fin (mulCheckReps κ) → Fin (mulCheckReps κ) → Bool
  /-- Party `0`'s Sub-check 1 `u`-mask bits. -/
  u1 : Fin (mulCheckReps κ) → Fin (mulCheckReps κ) → Bool
  /-- Party `0`'s Sub-check 2 `u`-mask bits. -/
  u2 : Fin (mulCheckReps κ) → Fin (mulCheckReps κ) → Bool
  deriving DecidableEq

/-- `Fintype` instance for `MulSessCoins κ`. -/
instance instFintypeMulSessCoins (κ : ℕ) : Fintype (MulSessCoins κ) :=
  let F1 := Fin (mulCheckReps κ) → Bool
  let F2 := Fin (mulCheckReps κ) → Fin (mulCheckReps κ) → Bool
  Fintype.ofEquiv (Bool × F1 × F1 × F2 × F2 × F2 × F2)
    { toFun := fun (r, ch, u0, r1, r2, u1, u2) => ⟨r, ch, u0, r1, r2, u1, u2⟩
      invFun := fun s => (s.rBit, s.choice, s.u0, s.r1, s.r2, s.u1, s.u2)
      left_inv := fun (_, _, _, _, _, _, _) => rfl
      right_inv := fun s => by
        cases s
        rfl }

/-- `Nonempty` instance for `MulSessCoins κ`. -/
instance instNonemptyMulSessCoins (κ : ℕ) : Nonempty (MulSessCoins κ) :=
  ⟨⟨false, fun _ => false, fun _ => false, fun _ _ => false, fun _ _ => false,
    fun _ _ => false, fun _ _ => false⟩⟩

/-- Global fixed coin space across all `c` multiplication sessions. -/
abbrev BHCoinSpace (c κ : ℕ) : Type := Fin c → MulSessCoins κ

/-- Canonical index `0 : Fin (mulCheckReps κ)` (`mulCheckReps κ = κ + 1 ≥ 1`). -/
@[expose] def bhIdx0 (κ : ℕ) : Fin (mulCheckReps κ) := ⟨0, Nat.succ_pos κ⟩

/-- Lawful lens onto `u0 j` of session `m` (private to `State` for `computeMul` exposure). -/
private def bhLensU0 {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ)) :
    StateLens (BHCoinSpace c κ) Bool :=
  ((StateLens.funUpdate m).comp
    { get := MulSessCoins.u0, set := fun s f => { s with u0 := f }
      set_get := fun _ => rfl, get_set := fun _ _ => rfl, set_set := fun _ _ _ => rfl }).comp
    (StateLens.funUpdate j)

private theorem bhLensU0_set_other {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ))
    (ω : BHCoinSpace c κ) (b : Bool) (m' : Fin c) :
    (((bhLensU0 m j).set ω b) m').rBit = (ω m').rBit ∧
    (((bhLensU0 m j).set ω b) m').choice = (ω m').choice ∧
    (((bhLensU0 m j).set ω b) m').r1 = (ω m').r1 ∧
    (((bhLensU0 m j).set ω b) m').r2 = (ω m').r2 ∧
    (((bhLensU0 m j).set ω b) m').u1 = (ω m').u1 ∧
    (((bhLensU0 m j).set ω b) m').u2 = (ω m').u2 := by
  dsimp only [bhLensU0, StateLens.comp, StateLens.funUpdate]
  by_cases h : m' = m <;> simp [h]

private theorem bhLensU0_set_u0 {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ))
    (ω : BHCoinSpace c κ) (b : Bool) (m' : Fin c) :
    (((bhLensU0 m j).set ω b) m').u0 =
      if m' = m then Function.update (ω m).u0 j b else (ω m').u0 := by
  dsimp only [bhLensU0, StateLens.comp, StateLens.funUpdate]
  by_cases h : m' = m <;> simp [h]

/-! ### Effective coins `bhEff` and Markov kernel `bhKernel` -/

/-- Effective `R` bit for session `m`: `a ⊕ d` once `openD` reveals `d`, else `ω.rBit`. -/
@[expose] def bhEffR {c κ : ℕ} (sS : HComMulSimState) (sF : HComMulState) (ω : BHCoinSpace c κ)
    (m : ℕ) : Bool :=
  if hm : m < c then match sS.hyb.p0.beaverD m, sS.hyb.p0.req m with
    | some d, some sp => ((sF.hcomAnd.hcom.bank 0).bits sp.idA).getD false ^^ d
    | _, _ => (ω ⟨m, hm⟩).rBit
  else false

/-- Effective choice bit `c^{(j)}`: at `j = 0`, adjusted to satisfy `b ⊕ C = e` after `openE`. -/
@[expose] def bhEffC {c κ : ℕ} (sS : HComMulSimState) (sF : HComMulState) (ω : BHCoinSpace c κ)
    (m j : ℕ) : Bool :=
  if hm : m < c then if hj : j < mulCheckReps κ then
    if j = 0 then match sS.hyb.p1.beaverE m, sS.hyb.p1.req m with
      | some e, some sp => (e ^^ ((sF.hcomAnd.hcom.bank 1).bits sp.idB).getD false) ^^
          xorOther (bhIdx0 κ) (ω ⟨m, hm⟩).choice
      | _, _ => (ω ⟨m, hm⟩).choice ⟨j, hj⟩
    else (ω ⟨m, hm⟩).choice ⟨j, hj⟩
  else false else false

/-- Effective base mask `u_0^{(j)}`: at `j = 0`, adjusted to match ideal share `uI` once
`computeMul` has populated `shares = some (uI, _)`. -/
@[expose] def bhEffU0 {c κ : ℕ} (sS : HComMulSimState) (sF : HComMulState) (ω : BHCoinSpace c κ)
    (m j : ℕ) : Bool :=
  if hm : m < c then if hj : j < mulCheckReps κ then
    if j = 0 then match (sF.mulSlots m).shares with
      | some (uI, _) => (((uI ^^ ((sS.hyb.p0.beaverD m).getD false &&
          (sS.hyb.p1.beaverE m).getD false)) ^^
          ((sS.hyb.p1.beaverE m).getD false && bhEffR sS sF ω m)) ^^
          xorOther (bhIdx0 κ) (ω ⟨m, hm⟩).u0)
      | none => (ω ⟨m, hm⟩).u0 ⟨j, hj⟩
    else (ω ⟨m, hm⟩).u0 ⟨j, hj⟩
  else false else false

/-- Effective `r_t^{(j)}` mask for `t < 2K`, derived from `chal1Data` / `chal2Data` when set. -/
@[expose] def bhEffMaskR {c κ : ℕ} (sS : HComMulSimState) (sF : HComMulState) (ω : BHCoinSpace c κ)
    (m j t : ℕ) : Bool :=
  let K := mulCheckReps κ
  if hm : m < c then if hj : j < K then
    if ht1 : t < K then match sS.chal1Data m j with
      | some (es, ys, _) => ys.getD t false ^^ (es.getD t false && bhEffR sS sF ω m)
      | none => (ω ⟨m, hm⟩).r1 ⟨j, hj⟩ ⟨t, ht1⟩
    else if ht2 : t - K < K then match sS.chal2Data m j with
      | some (es, ys, _) => ys.getD (t - K) false ^^ (es.getD (t - K) false && bhEffR sS sF ω m)
      | none => (ω ⟨m, hm⟩).r2 ⟨j, hj⟩ ⟨t - K, ht2⟩
    else false
  else false else false

/-- Effective `u_t^{(j)}` mask for `t < 2K + 1`, derived from `chal1Data` / `chal2Data` when set. -/
@[expose] def bhEffMaskU {c κ : ℕ} (sS : HComMulSimState) (sF : HComMulState) (ω : BHCoinSpace c κ)
    (m j t : ℕ) : Bool :=
  let K := mulCheckReps κ
  if hm : m < c then if hj : j < K then
    if t = 0 then bhEffU0 sS sF ω m j
    else if ht1 : t - 1 < K then match sS.chal1Data m j with
      | some (es, _, as) => as.getD (t - 1) false ^^ (es.getD (t - 1) false && bhEffU0 sS sF ω m j)
      | none => (ω ⟨m, hm⟩).u1 ⟨j, hj⟩ ⟨t - 1, ht1⟩
    else if ht2 : t - K - 1 < K then match sS.chal2Data m j with
      | some (es, _, as) =>
        as.getD (t - K - 1) false ^^ (es.getD (t - K - 1) false && bhEffU0 sS sF ω m j)
      | none => (ω ⟨m, hm⟩).u2 ⟨j, hj⟩ ⟨t - K - 1, ht2⟩
    else false
  else false else false

/-- Effective OT output `v_t^{(j)} = u_t^{(j)} ⊕ (c^{(j)} ∧ R_t^{(j)})`. -/
@[expose] def bhEffRecvV {c κ : ℕ} (sS : HComMulSimState) (sF : HComMulState) (ω : BHCoinSpace c κ)
    (m j t : ℕ) : Bool :=
  if t = 0 then bhEffU0 sS sF ω m j ^^ (bhEffC sS sF ω m j && bhEffR sS sF ω m)
  else bhEffMaskU sS sF ω m j t ^^ (bhEffC sS sF ω m j && bhEffMaskR sS sF ω m j (t - 1))

/-- Bundled effective secret bits for the both-honest kernel. -/
@[expose] def bhEff {c κ : ℕ} (sS : HComMulSimState) (sF : HComMulState)
    (ω : BHCoinSpace c κ) : MulEff where
  r := bhEffR sS sF ω
  mR := bhEffMaskR sS sF ω
  mU := bhEffMaskU sS sF ω
  c := bhEffC sS sF ω
  rV := bhEffRecvV sS sF ω

/-- Both-honest simulation kernel `mkKernel c κ C bhEff`. -/
@[expose] noncomputable def bhKernel (c κ : ℕ) (C : Finset (Fin 2)) :
    HComMulSimState × HComMulState → PMF HComMulRealState :=
  mkKernel c κ C (bhEff (c := c) (κ := κ))

/-- Helper: `bhEff` equality follows from equality of `r`, `c`, `u0`, `chal1Data`, `chal2Data`,
and the raw `r1, r2, u1, u2` coins. -/
theorem bhEff_eq_of_base {c κ : ℕ} {sS sS' : HComMulSimState} {sF sF' : HComMulState}
    {ω ω' : BHCoinSpace c κ}
    (hr : bhEffR sS sF ω = bhEffR sS' sF' ω')
    (hc : bhEffC sS sF ω = bhEffC sS' sF' ω')
    (hu0 : bhEffU0 sS sF ω = bhEffU0 sS' sF' ω')
    (hcd1 : sS.chal1Data = sS'.chal1Data) (hcd2 : sS.chal2Data = sS'.chal2Data)
    (hr1 : ∀ m, (ω m).r1 = (ω' m).r1) (hr2 : ∀ m, (ω m).r2 = (ω' m).r2)
    (hu1 : ∀ m, (ω m).u1 = (ω' m).u1) (hu2 : ∀ m, (ω m).u2 = (ω' m).u2) :
    bhEff sS sF ω = bhEff sS' sF' ω' := by
  have hmR : bhEffMaskR sS sF ω = bhEffMaskR sS' sF' ω' := by
    funext m j t
    simp only [bhEffMaskR, hcd1, hcd2, hr, hr1, hr2]
  have hmU : bhEffMaskU sS sF ω = bhEffMaskU sS' sF' ω' := by
    funext m j t
    simp only [bhEffMaskU, hcd1, hcd2, hu0, hu1, hu2]
  have hrV : bhEffRecvV sS sF ω = bhEffRecvV sS' sF' ω' := by
    funext m j t
    simp only [bhEffRecvV, hr, hc, hu0, hmR, hmU]
  exact MulEff.ext hr hmR hmU hc hrV

private theorem bhEff_eq_of_same_fields {c κ : ℕ} {sS sS' : HComMulSimState} {sF sF' : HComMulState}
    (hreq0 : sS'.hyb.p0.req = sS.hyb.p0.req) (hreq1 : sS'.hyb.p1.req = sS.hyb.p1.req)
    (hbd : sS'.hyb.p0.beaverD = sS.hyb.p0.beaverD) (hbe : sS'.hyb.p1.beaverE = sS.hyb.p1.beaverE)
    (hcd1 : sS'.chal1Data = sS.chal1Data) (hcd2 : sS'.chal2Data = sS.chal2Data)
    (hb0 : (sF'.hcomAnd.hcom.bank 0).bits = (sF.hcomAnd.hcom.bank 0).bits)
    (hb1 : (sF'.hcomAnd.hcom.bank 1).bits = (sF.hcomAnd.hcom.bank 1).bits)
    (hsh : ∀ m, (sF'.mulSlots m).shares = (sF.mulSlots m).shares)
    (ω : BHCoinSpace c κ) :
    bhEff sS' sF' ω = bhEff sS sF ω := by
  have hr : bhEffR sS' sF' ω = bhEffR sS sF ω := by
    funext m
    simp only [bhEffR, hreq0, hbd, hb0]
  have hc : bhEffC sS' sF' ω = bhEffC sS sF ω := by
    funext m j
    simp only [bhEffC, hreq1, hbe, hb1]
  have hu0 : bhEffU0 sS' sF' ω = bhEffU0 sS sF ω := by
    funext m j
    simp only [bhEffU0, hsh, hbd, hbe, hr]
  exact bhEff_eq_of_base hr hc hu0 hcd1 hcd2 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl)

theorem bhEff_mU_zero {c κ : ℕ} (sS : HComMulSimState) (sF : HComMulState)
    (ω : BHCoinSpace c κ) {m j : ℕ} (hm : m < c) (hj : j < mulCheckReps κ) :
    bhEffMaskU sS sF ω m j 0 = bhEffU0 sS sF ω m j := by
  simp [bhEffMaskU, hm, hj]

/-- `bhEffU0` agrees across coin vectors that preserve `u0` whenever `bhEffR` agrees and
any modified `beaverD` / `beaverE` sits on a session with `shares = none`. -/
theorem bhEffU0_eq_of_eq_r {c κ mId : ℕ} {sS sS' : HComMulSimState} {sF : HComMulState}
    {ω ω' : BHCoinSpace c κ} (hsh : (sF.mulSlots mId).shares = none)
    (hr : bhEffR sS' sF ω = bhEffR sS sF ω')
    (hbd : ∀ m ≠ mId, sS'.hyb.p0.beaverD m = sS.hyb.p0.beaverD m)
    (hbe : ∀ m ≠ mId, sS'.hyb.p1.beaverE m = sS.hyb.p1.beaverE m)
    (hu0 : ∀ m' : Fin c, (ω' m').u0 = (ω m').u0) :
    bhEffU0 sS' sF ω = bhEffU0 sS sF ω' := by
  funext m' j'
  dsimp only [bhEffU0]
  rw [congrFun hr m']
  split_ifs with hm' hj' hj0 <;> try rfl
  · by_cases hme : m' = mId
    · subst hme
      simp [hsh, hu0 ⟨m', hm'⟩]
    · simp [hbd m' hme, hbe m' hme, hu0 ⟨m', hm'⟩]
  · simp [hu0 ⟨m', hm'⟩]

/-! ### Modular both-honest invariant `BHInv` -/

/-- Invariant on the simulated multi-session OT state `sS.ot` when both parties are honest. -/
structure BHOTInv (c κ : ℕ) (sS : HComMulSimState) : Prop where
  /-- Every OT session carries message length `mulOTLen κ`. -/
  len : ∀ sid, (sS.ot sid).msgLen = mulOTLen κ
  /-- Stored dummy sender messages have length `mulOTLen κ`. -/
  msgLen : ∀ sid msgs, (sS.ot sid).ot.senderMsgs = some msgs →
    msgs.m₀.length = mulOTLen κ ∧ msgs.m₁.length = mulOTLen κ
  /-- Sender messages exist only for active honest party-`0` sessions with matching `req`. -/
  send : ∀ sp m j, (sS.ot ⟨sp, m, j⟩).ot.senderMsgs.isSome = true →
    m < c ∧ j < mulCheckReps κ ∧ sS.hyb.p0.req m = some sp ∧
      (sS.hyb.p0.otData m j).isSome = true
  /-- Receiver choices exist only for active honest party-`1` sessions with matching `req`. -/
  recv : ∀ sp m j, (sS.ot ⟨sp, m, j⟩).ot.receiverChoice.isSome = true →
    m < c ∧ j < mulCheckReps κ ∧ sS.hyb.p1.req m = some sp ∧
      (sS.hyb.p1.choice m j).isSome = true
  /-- A delivered OT session has both sender messages and receiver choice recorded. -/
  deliv : ∀ sid, (sS.ot sid).ot.delivered = true →
    (sS.ot sid).ot.senderMsgs.isSome = true ∧ (sS.ot sid).ot.receiverChoice.isSome = true

/-- Per-session state/slot invariant for session `m` in the both-honest execution. -/
structure BHSessInv (c κ : ℕ) (sS : HComMulSimState) (sF : HComMulState) (m : ℕ) : Prop where
  /-- Ideal multiplication requests are in bounds. -/
  reqInB : ∀ i sp, (sF.mulSlots m).req i = some sp → m < c ∧ sp.inBounds c = true
  /-- Simulated party-`0` request agrees with the ideal slot. -/
  p0ReqSub : ∀ sp, sS.hyb.p0.req m = some sp → (sF.mulSlots m).req 0 = some sp
  /-- Simulated party-`1` request agrees with the ideal slot. -/
  p1ReqSub : ∀ sp, sS.hyb.p1.req m = some sp → (sF.mulSlots m).req 1 = some sp
  /-- `rBit` implies `p0.req` is recorded. -/
  rBitReq : (sS.hyb.p0.rBit m).isSome = true → (sS.hyb.p0.req m).isSome = true
  /-- Auxiliary slot `slotR` tracks `p0.rBit`. -/
  rBitSlot : m < c →
    ((sS.hcom.hcom.bank 0).bits (slotR c κ m)).isSome = (sS.hyb.p0.rBit m).isSome
  /-- `otData` implies `j < K` and `rBit` is set. -/
  otDataImp : ∀ j, (sS.hyb.p0.otData m j).isSome = true →
    j < mulCheckReps κ ∧ (sS.hyb.p0.rBit m).isSome = true
  /-- Auxiliary slots `slotMaskR` track `p0.otData`. -/
  otDataSlotR : m < c → ∀ j < mulCheckReps κ, ∀ t < 2 * mulCheckReps κ,
    ((sS.hcom.hcom.bank 0).bits (slotMaskR c κ m j t)).isSome = (sS.hyb.p0.otData m j).isSome
  /-- Auxiliary slots `slotMaskU` track `p0.otData`. -/
  otDataSlotU : m < c → ∀ j < mulCheckReps κ, ∀ t < mulOTLen κ,
    ((sS.hcom.hcom.bank 0).bits (slotMaskU c κ m j t)).isSome = (sS.hyb.p0.otData m j).isSome
  /-- `choice` implies `j < K` and `p1.req` is set. -/
  choiceImp : ∀ j, (sS.hyb.p1.choice m j).isSome = true →
    j < mulCheckReps κ ∧ (sS.hyb.p1.req m).isSome = true
  /-- `recvV` implies matching `req` on both parties plus `choice` and `otData`. -/
  recvVImp : ∀ j, (sS.hyb.p1.recvV m j).isSome = true →
    (sS.hyb.p1.choice m j).isSome = true ∧ (sS.hyb.p0.otData m j).isSome = true ∧
      ∃ sp, sS.hyb.p0.req m = some sp ∧ sS.hyb.p1.req m = some sp
  /-- Auxiliary slot `slotChoiceC` tracks `p1.recvV`. -/
  recvVSlotC : m < c → ∀ j < mulCheckReps κ,
    ((sS.hcom.hcom.bank 1).bits (slotChoiceC c κ m j)).isSome = (sS.hyb.p1.recvV m j).isSome
  /-- Auxiliary slots `slotRecvV` track `p1.recvV`. -/
  recvVSlotV : m < c → ∀ j < mulCheckReps κ, ∀ t < mulOTLen κ,
    ((sS.hcom.hcom.bank 1).bits (slotRecvV c κ m j t)).isSome = (sS.hyb.p1.recvV m j).isSome
  /-- `chal1Data` presence equals `p0.chal1Done`. -/
  chal1Iff : ∀ j, (sS.chal1Data m j).isSome = sS.hyb.p0.chal1Done m j
  /-- `chal1Data` implies `otData` is set and all three lists have length `K`. -/
  chal1Imp : ∀ j es ys as, sS.chal1Data m j = some (es, ys, as) →
    (sS.hyb.p0.otData m j).isSome = true ∧
      es.length = mulCheckReps κ ∧ ys.length = mulCheckReps κ ∧ as.length = mulCheckReps κ
  /-- `p0.chal2` equals the first component of `chal2Data`. -/
  chal2Eq : ∀ j, sS.hyb.p0.chal2 m j = (sS.chal2Data m j).map Prod.fst
  /-- `chal2Data` implies `otData` and `recvV` are set and all three lists have length `K`. -/
  chal2Imp : ∀ j es ys as, sS.chal2Data m j = some (es, ys, as) →
    (sS.hyb.p0.otData m j).isSome = true ∧ (sS.hyb.p1.recvV m j).isSome = true ∧
      es.length = mulCheckReps κ ∧ ys.length = mulCheckReps κ ∧ as.length = mulCheckReps κ
  /-- `sessOk = some true` implies `recvV` is set. -/
  sessOkImp : ∀ j, sS.hyb.p0.sessOk m j = some true → (sS.hyb.p1.recvV m j).isSome = true
  /-- `check2Ok = some true` implies `recvV` is set. -/
  check2OkImp : ∀ j, sS.hyb.p1.check2Ok m j = some true → (sS.hyb.p1.recvV m j).isSome = true
  /-- `beaverD = some d` implies all `K` sessions received OT and `sp.idA` is committed. -/
  beaverDImp : ∀ d, sS.hyb.p0.beaverD m = some d →
    (sS.hyb.p0.rBit m).isSome = true ∧
      (∀ j < mulCheckReps κ, (sS.hyb.p1.recvV m j).isSome = true) ∧
      ∃ sp, sS.hyb.p0.req m = some sp ∧ sS.hyb.p1.req m = some sp ∧
        ((sF.hcomAnd.hcom.bank 0).bits sp.idA).isSome = true
  /-- `beaverE = some e` implies all `K` sessions received OT and `sp.idB` is committed. -/
  beaverEImp : ∀ e, sS.hyb.p1.beaverE m = some e →
    (∀ j < mulCheckReps κ, (sS.hyb.p1.recvV m j).isSome = true) ∧
      ∃ sp, sS.hyb.p0.req m = some sp ∧ sS.hyb.p1.req m = some sp ∧
        ((sF.hcomAnd.hcom.bank 1).bits sp.idB).isSome = true
  /-- Ideal `shares = some (u, v)` implies both `beaverD` and `beaverE` are set and `v = u ⊕ ab`. -/
  sharesImp : ∀ u v, (sF.mulSlots m).shares = some (u, v) →
    ∃ sp a b d e, sS.hyb.p0.req m = some sp ∧ sS.hyb.p1.req m = some sp ∧
      (sF.hcomAnd.hcom.bank 0).bits sp.idA = some a ∧
      (sF.hcomAnd.hcom.bank 1).bits sp.idB = some b ∧
      sS.hyb.p0.beaverD m = some d ∧ sS.hyb.p1.beaverE m = some e ∧
      v = (u ^^ (a && b))
  /-- `beaverU` implies `shares = some (u, v)`, `sp.idU` holds `u`, and `outCommitted 0 = true`. -/
  beaverUImp : (sS.hyb.p0.beaverU m).isSome = true →
    ∃ sp u v, sS.hyb.p0.req m = some sp ∧ (sF.mulSlots m).shares = some (u, v) ∧
      (sF.hcomAnd.hcom.bank 0).bits sp.idU = some u ∧ (sF.mulSlots m).outCommitted 0 = true
  /-- `beaverV` implies `shares = some (u, v)`, `sp.idV` holds `v`, and `outCommitted 1 = true`. -/
  beaverVImp : (sS.hyb.p1.beaverV m).isSome = true →
    ∃ sp u v, sS.hyb.p1.req m = some sp ∧ (sF.mulSlots m).shares = some (u, v) ∧
      (sF.hcomAnd.hcom.bank 1).bits sp.idV = some v ∧ (sF.mulSlots m).outCommitted 1 = true
  /-- Party `0` output-share presence tracks ideal `delivered 0`. -/
  out0 : (sS.hyb.p0.outShare m).isSome = (sF.mulSlots m).delivered 0 ∧
    ((sS.hyb.p0.outShare m).isSome = true → (sF.mulSlots m).shares.isSome = true)
  /-- Party `1` output-share presence tracks ideal `delivered 1`. -/
  out1 : (sS.hyb.p1.outShare m).isSome = (sF.mulSlots m).delivered 1 ∧
    ((sS.hyb.p1.outShare m).isSome = true → (sF.mulSlots m).shares.isSome = true)
  /-- Party `0` abort flag matches ideal `aborted 0` before delivery. -/
  ab0 : m < c → (sS.hyb.p0.outShare m).isNone = true →
    sS.hyb.p0.aborted m = (sF.mulSlots m).aborted 0
  /-- Party `1` abort flag matches ideal `aborted 1` before delivery. -/
  ab1 : m < c → (sS.hyb.p1.outShare m).isNone = true →
    sS.hyb.p1.aborted m = (sF.mulSlots m).aborted 1

/-- Universal soundness of all non-user linear openings recorded in `hS` with respect to the
reconstructed `splitHCom` bank under every coin vector `ω`. -/
@[expose] def BHOpenSound (c κ : ℕ) (C : Finset (Fin 2)) (hS hF : HComAndState)
    (eff : BHCoinSpace c κ → MulEff) : Prop :=
  ∀ (i : Fin 2) (ids : List ℕ) (v : Bool),
    (ids.all fun x => decide (x < c)) = false →
    (hS.hcom.bank i).opened ids = some v →
    ∀ ω,
      let b := (splitHCom c (c + c * mulSlotStride κ) C hS hF ((eff ω).aux c κ)).hcom.bank i
      b.allCommitted ids = true ∧ xorBits b.bits ids = v

/-- Provenance tags for the four Beaver-phase openings (`linD`, `linE`, `linCheckU`,
`linCheckV`). -/
structure BHOpenTag (c κ : ℕ) (sS : HComMulSimState) : Prop where
  /-- An opened `linD` records `p0.beaverD`. -/
  openD : ∀ m idA d, m < c → idA < c →
    (sS.hcom.hcom.bank 0).opened (linD c κ m idA) = some d → sS.hyb.p0.beaverD m = some d
  /-- An opened `linE` records `p1.beaverE`. -/
  openE : ∀ m idB e, m < c → idB < c →
    (sS.hcom.hcom.bank 1).opened (linE c κ m idB) = some e → sS.hyb.p1.beaverE m = some e
  /-- An opened `linCheckU` witnesses `p0.beaverU.isSome`. -/
  openCheckU : ∀ m idU e w, m < c → idU < c →
    (sS.hcom.hcom.bank 0).opened (linCheckU c κ m idU e) = some w →
    (sS.hyb.p0.beaverU m).isSome = true
  /-- An opened `linCheckV` witnesses `p1.beaverV.isSome`. -/
  openCheckV : ∀ m idV d w, m < c → idV < c →
    (sS.hcom.hcom.bank 1).opened (linCheckV c κ m idV d) = some w →
    (sS.hyb.p1.beaverV m).isSome = true

/-- Complete reachable invariant for the both-honest (`0 ∉ C ∧ 1 ∉ C`) simulation kernel. -/
structure BHInv (c κ : ℕ) (C : Finset (Fin 2)) (sS : HComMulSimState)
    (sF : HComMulState) : Prop where
  /-- Ideal corruption set equals `C`. -/
  corrupt : sF.corrupt = C
  /-- Split commitment-and-AND invariant between `sS.hcom` and `sF.hcomAnd`. -/
  hcom : SplitHComInv c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd
  /-- Simulated OT invariant. -/
  ot : BHOTInv c κ sS
  /-- Per-session invariant for every `m : ℕ`. -/
  sess : ∀ m, BHSessInv c κ sS sF m
  /-- Every non-user opening in `sS.hcom` matches the reconstructed XOR for all coins `ω`. -/
  openSound : BHOpenSound c κ C sS.hcom sF.hcomAnd (bhEff sS sF)
  /-- Beaver-phase opening provenance tags. -/
  openTag : BHOpenTag c κ sS

theorem BHInv.init (c κ : ℕ) (C : Finset (Fin 2)) :
    BHInv c κ C (HComMulSimState.init c κ) (HComMulState.init c C) := by
  refine ⟨rfl, SplitHComInv.init (Nat.le_add_right _ _) C, ?_, fun m => ?_, ?_, ?_⟩
  · refine ⟨fun _ => rfl, ?_, ?_, ?_, ?_⟩ <;>
      intro <;> simp [HComMulSimState.init] at *
  · refine ⟨?_, ?_, ?_, ?_, fun _ => rfl, ?_, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
      ?_, ?_, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ => rfl, ?_, fun _ => rfl,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, fun _ _ => rfl, fun _ _ => rfl⟩ <;>
      intro <;> simp [HComMulSimState.init, HComMulState.init] at *
  · intro i _ _ _ h
    fin_cases i <;> simp [HComMulSimState.init, HComAndState.init, HCom2State.init] at h
  · refine ⟨fun _ _ _ _ _ h => ?_, fun _ _ _ _ _ h => ?_,
      fun _ _ _ _ _ _ h => ?_, fun _ _ _ _ _ _ h => ?_⟩ <;>
      simp [HComMulSimState.init, HComAndState.init, HCom2State.init] at h

private theorem BHInv.toMulOutAgree {c κ : ℕ} {C : Finset (Fin 2)} {sS : HComMulSimState}
    {sF : HComMulState} (h : BHInv c κ C sS sF) : MulOutAgree c C sS sF where
  out0 _ m := ⟨(h.sess m).out0.1, (h.sess m).out0.2, (h.sess m).ab0⟩
  out1 _ m := ⟨(h.sess m).out1.1, (h.sess m).out1.2, (h.sess m).ab1⟩
theorem BHInv.capF_eq {c κ : ℕ} {C : Finset (Fin 2)} {sS : HComMulSimState}
    {sF : HComMulState} (h : BHInv c κ C sS sF) : sF.cap = c := h.hcom.capF 0
theorem bh_notMem {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) :
    ∀ i : Fin 2, i ∉ C := fun i => by fin_cases i <;> assumption
private theorem bh_corrupt_empty {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (h1 : (1 : Fin 2) ∉ C) : C = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (bh_notMem h0 h1)

/-! ### `BHOpenSound` and `BHOpenTag` preservation helpers -/

private theorem splitHCom_bits_optExt_honest {c extCap : ℕ} {C : Finset (Fin 2)}
    {hS hS' hF hF' : HComAndState} {aux : Fin 2 → ℕ → Bool} {i : Fin 2} (hi : i ∉ C)
    (hbF : OptExt (hF.hcom.bank i).bits (hF'.hcom.bank i).bits)
    (hbS : OptExt (hS.hcom.bank i).bits (hS'.hcom.bank i).bits) :
    OptExt ((splitHCom c extCap C hS hF aux).hcom.bank i).bits
      ((splitHCom c extCap C hS' hF' aux).hcom.bank i).bits := fun id v hv => by
  simp only [splitHCom, hi, ↓reduceIte, splitBank] at hv ⊢
  by_cases hid : id < c
  · simp only [hid, ↓reduceIte] at hv ⊢
    exact hbF id v hv
  · simp only [hid, ↓reduceIte] at hv ⊢
    rcases hs : (hS.hcom.bank i).bits id with _ | w
    · simp [hs] at hv
    · simp only [hs, Option.map_some, Option.some.injEq] at hv
      simp [hbS id w hs, hv]

theorem BHOpenSound.mono {c κ : ℕ} {C : Finset (Fin 2)} {hS hS' hF hF' : HComAndState}
    {eff eff' : BHCoinSpace c κ → MulEff}
    (h : BHOpenSound c κ C hS hF eff)
    (hno : ∀ i : Fin 2, i ∉ C)
    (hopen : ∀ i, (hS'.hcom.bank i).opened = (hS.hcom.bank i).opened)
    (hbF : ∀ i, OptExt (hF.hcom.bank i).bits (hF'.hcom.bank i).bits)
    (hbS : ∀ i, OptExt (hS.hcom.bank i).bits (hS'.hcom.bank i).bits)
    (heff : ∀ ω, ∃ ω₀, eff' ω = eff ω₀) :
    BHOpenSound c κ C hS' hF' eff' := fun i ids v hnu ho ω => by
  rw [hopen i] at ho
  obtain ⟨ω₀, hω⟩ := heff ω
  have hprev := h i ids v hnu ho ω₀
  dsimp only at hprev ⊢
  rw [hω]
  exact openSound_of_optExt (splitHCom_bits_optExt_honest (hno i) (hbF i) (hbS i)) hprev.1 hprev.2

theorem bh_setOpened_bits (h : HComAndState) (sender : Fin 2) (ids : List ℕ) (v : Bool)
    (q : Fin 2) : ((h.setOpened sender ids v).hcom.bank q).bits = (h.hcom.bank q).bits := by
  by_cases hq : q = sender <;> simp [HComAndState.setOpened, hq]

theorem bh_setOpened_opened_of_ne {h : HComAndState} {sender i : Fin 2} {ids₀ ids : List ℕ}
    {v : Bool} (hne : i = sender → ids ≠ ids₀) :
    ((h.setOpened sender ids₀ v).hcom.bank i).opened ids = (h.hcom.bank i).opened ids := by
  by_cases hi : i = sender
  · subst hi
    simp [HComAndState.setOpened, Function.update_of_ne (hne rfl)]
  · simp [HComAndState.setOpened, Function.update_of_ne hi]

private theorem bh_openTag_setOpened_aux {h h' : HComAndState} {sender i : Fin 2}
    {ids₀ ids : List ℕ} {v₀ v : Bool} {P : Prop}
    (hh : h' = h.setOpened sender ids₀ v₀)
    (ho : (h'.hcom.bank i).opened ids = some v)
    (hnew : sender = i → ids = ids₀ → v = v₀ → P)
    (hold : (h.hcom.bank i).opened ids = some v → P) : P := by
  rw [hh] at ho
  by_cases hhit : sender = i ∧ ids = ids₀
  · rcases hhit with ⟨rfl, rfl⟩
    simp only [HComAndState.setOpened, Function.update_self, Option.some.injEq] at ho
    exact hnew rfl rfl ho.symm
  · rw [bh_setOpened_opened_of_ne (fun hi he => hhit ⟨hi.symm, he⟩)] at ho
    exact hold ho

theorem BHOpenSound.setOpened {c κ : ℕ} {C : Finset (Fin 2)} {hS hF : HComAndState}
    {eff : BHCoinSpace c κ → MulEff} (h : BHOpenSound c κ C hS hF eff)
    (hno : ∀ i : Fin 2, i ∉ C) (sender : Fin 2) (ids₀ : List ℕ) (v₀ : Bool)
    (hnew : ∀ ω,
      let b := (splitHCom c (c + c * mulSlotStride κ) C hS hF ((eff ω).aux c κ)).hcom.bank sender
      b.allCommitted ids₀ = true ∧ xorBits b.bits ids₀ = v₀) :
    BHOpenSound c κ C (hS.setOpened sender ids₀ v₀) hF eff := fun i ids v hnu ho ω => by
  have hsbits : ((splitHCom c (c + c * mulSlotStride κ) C (hS.setOpened sender ids₀ v₀) hF
      ((eff ω).aux c κ)).hcom.bank i).bits =
      ((splitHCom c (c + c * mulSlotStride κ) C hS hF ((eff ω).aux c κ)).hcom.bank i).bits := by
    simp [splitHCom, hno i, splitBank, bh_setOpened_bits]
  have hb := bh_openTag_setOpened_aux rfl ho (fun hi he hv => hi ▸ he ▸ hv ▸ hnew ω)
    (fun ho' => h i ids v hnu ho' ω)
  exact openSound_of_optExt (fun _ _ hw => hsbits.symm ▸ hw) hb.1 hb.2

private theorem ne_of_mem_lt_of_all_ge {c x : ℕ} {l₁ l₂ : List ℕ} (hx : x ∈ l₁) (hlt : x < c)
    (hge : ∀ y ∈ l₂, c ≤ y) : l₁ ≠ l₂ := fun heq =>
  Nat.not_le_of_lt hlt (hge x (heq ▸ hx))

theorem BHOpenTag.of_same {c κ : ℕ} {sS sS' : HComMulSimState} (h : BHOpenTag c κ sS)
    (ho0 : (sS'.hcom.hcom.bank 0).opened = (sS.hcom.hcom.bank 0).opened)
    (ho1 : (sS'.hcom.hcom.bank 1).opened = (sS.hcom.hcom.bank 1).opened)
    (hbd : sS'.hyb.p0.beaverD = sS.hyb.p0.beaverD)
    (hbe : sS'.hyb.p1.beaverE = sS.hyb.p1.beaverE)
    (hbu : sS'.hyb.p0.beaverU = sS.hyb.p0.beaverU)
    (hbv : sS'.hyb.p1.beaverV = sS.hyb.p1.beaverV) : BHOpenTag c κ sS' where
  openD m idA d hm hi ho := hbd ▸ h.openD m idA d hm hi (ho0 ▸ ho)
  openE m idB e hm hi ho := hbe ▸ h.openE m idB e hm hi (ho1 ▸ ho)
  openCheckU m idU e w hm hi ho := hbu ▸ h.openCheckU m idU e w hm hi (ho0 ▸ ho)
  openCheckV m idV d w hm hi ho := hbv ▸ h.openCheckV m idV d w hm hi (ho1 ▸ ho)

theorem setOpenedPairLoop_opened_of_has_user {c : ℕ} {linY linA : ℕ → Bool → List ℕ}
    {es ys as : List Bool} {ids : List ℕ} {x : ℕ} (hx : x ∈ ids) (hlt : x < c)
    (hY : ∀ t e y, y ∈ linY t e → c ≤ y) (hA : ∀ t e y, y ∈ linA t e → c ≤ y) :
    ∀ n h i, ((setOpenedPairLoop linY linA es ys as n h).hcom.bank i).opened ids =
      (h.hcom.bank i).opened ids
  | 0, _, _ => rfl
  | k + 1, h, i => by
    dsimp only [setOpenedPairLoop]
    rw [bh_setOpened_opened_of_ne fun _ => ne_of_mem_lt_of_all_ge hx hlt (hA k _),
      bh_setOpened_opened_of_ne fun _ => ne_of_mem_lt_of_all_ge hx hlt (hY k _)]
    exact setOpenedPairLoop_opened_of_has_user hx hlt hY hA k h i

theorem BHOpenTag.of_opened_has_user {c κ : ℕ} {sS sS' : HComMulSimState} (h : BHOpenTag c κ sS)
    (hopen : ∀ i ids x, x ∈ ids → x < c →
      (sS'.hcom.hcom.bank i).opened ids = (sS.hcom.hcom.bank i).opened ids)
    (hbd : sS'.hyb.p0.beaverD = sS.hyb.p0.beaverD)
    (hbe : sS'.hyb.p1.beaverE = sS.hyb.p1.beaverE)
    (hbu : sS'.hyb.p0.beaverU = sS.hyb.p0.beaverU)
    (hbv : sS'.hyb.p1.beaverV = sS.hyb.p1.beaverV) :
    BHOpenTag c κ sS' where
  openD m idA d hm hi ho :=
    hbd ▸ h.openD m idA d hm hi (hopen 0 (linD c κ m idA) idA (by simp [linD]) hi ▸ ho)
  openE m idB e hm hi ho :=
    hbe ▸ h.openE m idB e hm hi (hopen 1 (linE c κ m idB) idB (by simp [linE]) hi ▸ ho)
  openCheckU m idU e w hm hi ho :=
    hbu ▸ h.openCheckU m idU e w hm hi
      (hopen 0 (linCheckU c κ m idU e) idU (by simp [linCheckU]) hi ▸ ho)
  openCheckV m idV d w hm hi ho :=
    hbv ▸ h.openCheckV m idV d w hm hi
      (hopen 1 (linCheckV c κ m idV d) idV (by simp [linCheckV]) hi ▸ ho)

theorem linD_head (c κ m idA : ℕ) : (linD c κ m idA).head? = some (slotR c κ m) := rfl
theorem linCheckU_head (c κ m idU : ℕ) (e : Bool) :
    (linCheckU c κ m idU e).head? = some (slotMaskU c κ m 0 0) := by
  simp [linCheckU, mulCheckReps, List.range_succ_eq_map]
theorem linE_head (c κ m idB : ℕ) : (linE c κ m idB).head? = some (slotChoiceC c κ m 0) := by
  simp [linE, mulCheckReps, List.range_succ_eq_map]
theorem linCheckV_head (c κ m idV : ℕ) (d : Bool) :
    (linCheckV c κ m idV d).head? = some (slotRecvV c κ m 0 0) := by
  simp [linCheckV, mulCheckReps, List.range_succ_eq_map]

/-- Preserves `BHOpenTag` across `sS.hcom.setOpened sender ids₀ v₀` given new-tag and old-tag
obligations. -/
theorem BHOpenTag.of_setOpened {c κ : ℕ} {sS sS' : HComMulSimState} (h : BHOpenTag c κ sS)
    (sender : Fin 2) (ids₀ : List ℕ) (v₀ : Bool)
    (hhcom : sS'.hcom = sS.hcom.setOpened sender ids₀ v₀)
    (hDnew : ∀ m idA, m < c → idA < c → sender = 0 → linD c κ m idA = ids₀ →
      sS'.hyb.p0.beaverD m = some v₀)
    (hDold : ∀ m d, sS.hyb.p0.beaverD m = some d → sS'.hyb.p0.beaverD m = some d)
    (hEnew : ∀ m idB, m < c → idB < c → sender = 1 → linE c κ m idB = ids₀ →
      sS'.hyb.p1.beaverE m = some v₀)
    (hEold : ∀ m e, sS.hyb.p1.beaverE m = some e → sS'.hyb.p1.beaverE m = some e)
    (hUnew : ∀ m idU e, m < c → idU < c → sender = 0 → linCheckU c κ m idU e = ids₀ →
      (sS'.hyb.p0.beaverU m).isSome = true)
    (hUold : ∀ m, (sS.hyb.p0.beaverU m).isSome = true → (sS'.hyb.p0.beaverU m).isSome = true)
    (hVnew : ∀ m idV d, m < c → idV < c → sender = 1 → linCheckV c κ m idV d = ids₀ →
      (sS'.hyb.p1.beaverV m).isSome = true)
    (hVold : ∀ m, (sS.hyb.p1.beaverV m).isSome = true → (sS'.hyb.p1.beaverV m).isSome = true) :
    BHOpenTag c κ sS' where
  openD m idA d hm hi ho := bh_openTag_setOpened_aux hhcom ho
    (fun h0 he hv => hv ▸ hDnew m idA hm hi h0 he)
    (fun ho' => hDold m d (h.openD m idA d hm hi ho'))
  openE m idB e hm hi ho := bh_openTag_setOpened_aux hhcom ho
    (fun h1 he hv => hv ▸ hEnew m idB hm hi h1 he)
    (fun ho' => hEold m e (h.openE m idB e hm hi ho'))
  openCheckU m idU e w hm hi ho := bh_openTag_setOpened_aux hhcom ho
    (fun h0 he _ => hUnew m idU e hm hi h0 he)
    (fun ho' => hUold m (h.openCheckU m idU e w hm hi ho'))
  openCheckV m idV d w hm hi ho := bh_openTag_setOpened_aux hhcom ho
    (fun h1 he _ => hVnew m idV d hm hi h1 he)
    (fun ho' => hVold m (h.openCheckV m idV d w hm hi ho'))

/-! ### `BHSessInv` frame and `bhEff` monotonicity -/

/-- Session-`m` frame condition for `BHSessInv.frame`. -/
structure BHSessSame (c κ : ℕ) (sS sS' : HComMulSimState) (sF sF' : HComMulState)
    (m : ℕ) : Prop where
  /-- `p0.req m` unchanged. -/
  req0 : sS'.hyb.p0.req m = sS.hyb.p0.req m := by rfl
  /-- `p1.req m` unchanged. -/
  req1 : sS'.hyb.p1.req m = sS.hyb.p1.req m := by rfl
  /-- `p0.rBit m` unchanged. -/
  rBit : sS'.hyb.p0.rBit m = sS.hyb.p0.rBit m := by rfl
  /-- `p0.otData m` unchanged. -/
  otData : sS'.hyb.p0.otData m = sS.hyb.p0.otData m := by rfl
  /-- `p0.chal1Done m` unchanged. -/
  c1Done : sS'.hyb.p0.chal1Done m = sS.hyb.p0.chal1Done m := by rfl
  /-- `p0.chal2 m` unchanged. -/
  chal2 : sS'.hyb.p0.chal2 m = sS.hyb.p0.chal2 m := by rfl
  /-- `p0.sessOk m` unchanged. -/
  sessOk : sS'.hyb.p0.sessOk m = sS.hyb.p0.sessOk m := by rfl
  /-- `p0.beaverD m` unchanged. -/
  bd : sS'.hyb.p0.beaverD m = sS.hyb.p0.beaverD m := by rfl
  /-- `p0.beaverU m` unchanged. -/
  bu : sS'.hyb.p0.beaverU m = sS.hyb.p0.beaverU m := by rfl
  /-- `p0.outShare m` unchanged. -/
  os0 : sS'.hyb.p0.outShare m = sS.hyb.p0.outShare m := by rfl
  /-- `p0.aborted m` unchanged. -/
  ab0 : sS'.hyb.p0.aborted m = sS.hyb.p0.aborted m := by rfl
  /-- `p1.choice m` unchanged. -/
  choice : sS'.hyb.p1.choice m = sS.hyb.p1.choice m := by rfl
  /-- `p1.recvV m` unchanged. -/
  recvV : sS'.hyb.p1.recvV m = sS.hyb.p1.recvV m := by rfl
  /-- `p1.check2Ok m` unchanged. -/
  c2Ok : sS'.hyb.p1.check2Ok m = sS.hyb.p1.check2Ok m := by rfl
  /-- `p1.beaverE m` unchanged. -/
  be : sS'.hyb.p1.beaverE m = sS.hyb.p1.beaverE m := by rfl
  /-- `p1.beaverV m` unchanged. -/
  bv : sS'.hyb.p1.beaverV m = sS.hyb.p1.beaverV m := by rfl
  /-- `p1.outShare m` unchanged. -/
  os1 : sS'.hyb.p1.outShare m = sS.hyb.p1.outShare m := by rfl
  /-- `p1.aborted m` unchanged. -/
  ab1 : sS'.hyb.p1.aborted m = sS.hyb.p1.aborted m := by rfl
  /-- `chal1Data m` unchanged. -/
  cd1 : sS'.chal1Data m = sS.chal1Data m := by rfl
  /-- `chal2Data m` unchanged. -/
  cd2 : sS'.chal2Data m = sS.chal2Data m := by rfl
  /-- Ideal `mulSlots m` unchanged. -/
  slot : sF'.mulSlots m = sF.mulSlots m := by rfl
  /-- Ideal user bits grow monotonically. -/
  bitsF : ∀ i, OptExt (sF.hcomAnd.hcom.bank i).bits (sF'.hcomAnd.hcom.bank i).bits := by
    exact fun _ => OptExt.refl _
  /-- Bank-`0` auxiliary slots of session `m` keep the same `isSome` status. -/
  slot0 : m < c →
    ((sS'.hcom.hcom.bank 0).bits (slotR c κ m)).isSome =
      ((sS.hcom.hcom.bank 0).bits (slotR c κ m)).isSome ∧
    (∀ j < mulCheckReps κ, ∀ t < 2 * mulCheckReps κ,
      ((sS'.hcom.hcom.bank 0).bits (slotMaskR c κ m j t)).isSome =
        ((sS.hcom.hcom.bank 0).bits (slotMaskR c κ m j t)).isSome) ∧
    (∀ j < mulCheckReps κ, ∀ t < mulOTLen κ,
      ((sS'.hcom.hcom.bank 0).bits (slotMaskU c κ m j t)).isSome =
        ((sS.hcom.hcom.bank 0).bits (slotMaskU c κ m j t)).isSome)
  /-- Bank-`1` auxiliary slots of session `m` keep the same `isSome` status. -/
  slot1 : m < c →
    (∀ j < mulCheckReps κ,
      ((sS'.hcom.hcom.bank 1).bits (slotChoiceC c κ m j)).isSome =
        ((sS.hcom.hcom.bank 1).bits (slotChoiceC c κ m j)).isSome) ∧
    (∀ j < mulCheckReps κ, ∀ t < mulOTLen κ,
      ((sS'.hcom.hcom.bank 1).bits (slotRecvV c κ m j t)).isSome =
        ((sS.hcom.hcom.bank 1).bits (slotRecvV c κ m j t)).isSome)

private theorem BHSessInv.of_core {c κ m : ℕ} {sS sS' : HComMulSimState} {sF sF' : HComMulState}
    (hs : BHSessInv c κ sS sF m) (hreq0 : sS'.hyb.p0.req m = sS.hyb.p0.req m)
    (hreq1 : sS'.hyb.p1.req m = sS.hyb.p1.req m) (hrb : sS'.hyb.p0.rBit m = sS.hyb.p0.rBit m)
    (hod : sS'.hyb.p0.otData m = sS.hyb.p0.otData m)
    (hc1d : sS'.hyb.p0.chal1Done m = sS.hyb.p0.chal1Done m)
    (hch2 : sS'.hyb.p0.chal2 m = sS.hyb.p0.chal2 m)
    (hbd : sS'.hyb.p0.beaverD m = sS.hyb.p0.beaverD m)
    (hbu : sS'.hyb.p0.beaverU m = sS.hyb.p0.beaverU m)
    (hch : sS'.hyb.p1.choice m = sS.hyb.p1.choice m) (hrv : sS'.hyb.p1.recvV m = sS.hyb.p1.recvV m)
    (hbe : sS'.hyb.p1.beaverE m = sS.hyb.p1.beaverE m)
    (hbv : sS'.hyb.p1.beaverV m = sS.hyb.p1.beaverV m) (hcd1 : sS'.chal1Data m = sS.chal1Data m)
    (hcd2 : sS'.chal2Data m = sS.chal2Data m) (hreqF : (sF'.mulSlots m).req = (sF.mulSlots m).req)
    (hshF : (sF'.mulSlots m).shares = (sF.mulSlots m).shares)
    (hocF : (sF'.mulSlots m).outCommitted = (sF.mulSlots m).outCommitted)
    (hbF : ∀ i, OptExt (sF.hcomAnd.hcom.bank i).bits (sF'.hcomAnd.hcom.bank i).bits)
    (hslot0 : m < c → ((sS'.hcom.hcom.bank 0).bits (slotR c κ m)).isSome =
        ((sS.hcom.hcom.bank 0).bits (slotR c κ m)).isSome ∧
      (∀ j < mulCheckReps κ, ∀ t < 2 * mulCheckReps κ,
        ((sS'.hcom.hcom.bank 0).bits (slotMaskR c κ m j t)).isSome =
          ((sS.hcom.hcom.bank 0).bits (slotMaskR c κ m j t)).isSome) ∧
      (∀ j < mulCheckReps κ, ∀ t < mulOTLen κ,
        ((sS'.hcom.hcom.bank 0).bits (slotMaskU c κ m j t)).isSome =
          ((sS.hcom.hcom.bank 0).bits (slotMaskU c κ m j t)).isSome))
    (hslot1 : m < c → (∀ j < mulCheckReps κ,
        ((sS'.hcom.hcom.bank 1).bits (slotChoiceC c κ m j)).isSome =
          ((sS.hcom.hcom.bank 1).bits (slotChoiceC c κ m j)).isSome) ∧
      (∀ j < mulCheckReps κ, ∀ t < mulOTLen κ,
        ((sS'.hcom.hcom.bank 1).bits (slotRecvV c κ m j t)).isSome =
          ((sS.hcom.hcom.bank 1).bits (slotRecvV c κ m j t)).isSome))
    (hsok : ∀ j, sS'.hyb.p0.sessOk m j = some true → (sS'.hyb.p1.recvV m j).isSome = true)
    (hc2ok : ∀ j, sS'.hyb.p1.check2Ok m j = some true → (sS'.hyb.p1.recvV m j).isSome = true)
    (hout0 : (sS'.hyb.p0.outShare m).isSome = (sF'.mulSlots m).delivered 0 ∧
      ((sS'.hyb.p0.outShare m).isSome = true → (sF'.mulSlots m).shares.isSome = true))
    (hout1 : (sS'.hyb.p1.outShare m).isSome = (sF'.mulSlots m).delivered 1 ∧
      ((sS'.hyb.p1.outShare m).isSome = true → (sF'.mulSlots m).shares.isSome = true))
    (hab0 : m < c → (sS'.hyb.p0.outShare m).isNone = true →
      sS'.hyb.p0.aborted m = (sF'.mulSlots m).aborted 0)
    (hab1 : m < c → (sS'.hyb.p1.outShare m).isNone = true →
      sS'.hyb.p1.aborted m = (sF'.mulSlots m).aborted 1) : BHSessInv c κ sS' sF' m where
  reqInB i sp h := hs.reqInB i sp (hreqF ▸ h)
  p0ReqSub sp h := hreqF ▸ hs.p0ReqSub sp (hreq0 ▸ h)
  p1ReqSub sp h := hreqF ▸ hs.p1ReqSub sp (hreq1 ▸ h)
  rBitReq h := hreq0 ▸ hs.rBitReq (hrb ▸ h)
  rBitSlot hm := (hslot0 hm).1.trans ((hs.rBitSlot hm).trans (congrArg Option.isSome hrb.symm))
  otDataImp j h := hrb ▸ hs.otDataImp j (hod ▸ h)
  otDataSlotR hm j hj t ht := ((hslot0 hm).2.1 j hj t ht).trans
    ((hs.otDataSlotR hm j hj t ht).trans (congrArg Option.isSome (congrFun hod.symm j)))
  otDataSlotU hm j hj t ht := ((hslot0 hm).2.2 j hj t ht).trans
    ((hs.otDataSlotU hm j hj t ht).trans (congrArg Option.isSome (congrFun hod.symm j)))
  choiceImp j h := hreq1 ▸ hs.choiceImp j (hch ▸ h)
  recvVImp j h := hch ▸ hod ▸ hreq0 ▸ hreq1 ▸ hs.recvVImp j (hrv ▸ h)
  recvVSlotC hm j hj := ((hslot1 hm).1 j hj).trans
    ((hs.recvVSlotC hm j hj).trans (congrArg Option.isSome (congrFun hrv.symm j)))
  recvVSlotV hm j hj t ht := ((hslot1 hm).2 j hj t ht).trans
    ((hs.recvVSlotV hm j hj t ht).trans (congrArg Option.isSome (congrFun hrv.symm j)))
  chal1Iff j := hcd1 ▸ hc1d ▸ hs.chal1Iff j
  chal1Imp j es ys as h := hod ▸ hs.chal1Imp j es ys as (hcd1 ▸ h)
  chal2Eq j := hch2 ▸ hcd2 ▸ hs.chal2Eq j
  chal2Imp j es ys as h := hod ▸ hrv ▸ hs.chal2Imp j es ys as (hcd2 ▸ h)
  sessOkImp := hsok
  check2OkImp := hc2ok
  beaverDImp d h := let ⟨hr, hrv', sp, hq0, hq1, ha⟩ := hs.beaverDImp d (hbd ▸ h)
    ⟨hrb ▸ hr, hrv ▸ hrv', sp, hreq0 ▸ hq0, hreq1 ▸ hq1, (hbF 0).isSome ha⟩
  beaverEImp e h := let ⟨hrv', sp, hq0, hq1, hb⟩ := hs.beaverEImp e (hbe ▸ h)
    ⟨hrv ▸ hrv', sp, hreq0 ▸ hq0, hreq1 ▸ hq1, (hbF 1).isSome hb⟩
  sharesImp u v h :=
    let ⟨sp, a, b, d, e, hq0, hq1, ha, hb, hd, he, hv⟩ := hs.sharesImp u v (hshF ▸ h)
    ⟨sp, a, b, d, e, hreq0 ▸ hq0, hreq1 ▸ hq1, hbF 0 _ _ ha, hbF 1 _ _ hb,
      hbd ▸ hd, hbe ▸ he, hv⟩
  beaverUImp h := let ⟨sp, u, v, hq0, hsh, hu, hoc⟩ := hs.beaverUImp (hbu ▸ h)
    ⟨sp, u, v, hreq0 ▸ hq0, hshF ▸ hsh, hbF 0 _ _ hu, hocF ▸ hoc⟩
  beaverVImp h := let ⟨sp, u, v, hq1, hsh, hv, hoc⟩ := hs.beaverVImp (hbv ▸ h)
    ⟨sp, u, v, hreq1 ▸ hq1, hshF ▸ hsh, hbF 1 _ _ hv, hocF ▸ hoc⟩
  out0 := hout0
  out1 := hout1
  ab0 := hab0
  ab1 := hab1

theorem BHSessInv.frame {c κ m : ℕ} {sS sS' : HComMulSimState} {sF sF' : HComMulState}
    (hs : BHSessInv c κ sS sF m) (hf : BHSessSame c κ sS sS' sF sF' m) :
    BHSessInv c κ sS' sF' m :=
  hs.of_core hf.req0 hf.req1 hf.rBit hf.otData hf.c1Done hf.chal2 hf.bd hf.bu hf.choice hf.recvV
    hf.be hf.bv hf.cd1 hf.cd2 (congrArg (·.req) hf.slot)
    (congrArg (·.shares) hf.slot) (congrArg (·.outCommitted) hf.slot) hf.bitsF
    hf.slot0 hf.slot1 (fun j h => hf.recvV ▸ hs.sessOkImp j (hf.sessOk ▸ h))
    (fun j h => hf.recvV ▸ hs.check2OkImp j (hf.c2Ok ▸ h))
    (hf.os0 ▸ hf.slot ▸ hs.out0) (hf.os1 ▸ hf.slot ▸ hs.out1)
    (fun hm h => hf.ab0 ▸ hf.slot ▸ hs.ab0 hm (hf.os0 ▸ h))
    (fun hm h => hf.ab1 ▸ hf.slot ▸ hs.ab1 hm (hf.os1 ▸ h))

theorem BHSessInv.of_same_bits {c κ m : ℕ} {sS sS' : HComMulSimState} {sF sF' : HComMulState}
    (hs : BHSessInv c κ sS sF m)
    (hhyb : sS'.hyb = sS.hyb) (hcd1 : sS'.chal1Data = sS.chal1Data)
    (hcd2 : sS'.chal2Data = sS.chal2Data) (hslot : sF'.mulSlots m = sF.mulSlots m)
    (hbS : ∀ i, (sS'.hcom.hcom.bank i).bits = (sS.hcom.hcom.bank i).bits)
    (hbF : ∀ i, OptExt (sF.hcomAnd.hcom.bank i).bits (sF'.hcomAnd.hcom.bank i).bits) :
    BHSessInv c κ sS' sF' m :=
  hs.frame
    { req0 := by rw [hhyb], req1 := by rw [hhyb], rBit := by rw [hhyb], otData := by rw [hhyb]
      c1Done := by rw [hhyb], chal2 := by rw [hhyb], sessOk := by rw [hhyb], bd := by rw [hhyb]
      bu := by rw [hhyb], os0 := by rw [hhyb], ab0 := by rw [hhyb], choice := by rw [hhyb]
      recvV := by rw [hhyb], c2Ok := by rw [hhyb], be := by rw [hhyb], bv := by rw [hhyb]
      os1 := by rw [hhyb], ab1 := by rw [hhyb], cd1 := by rw [hcd1], cd2 := by rw [hcd2]
      slot := hslot, bitsF := hbF
      slot0 := fun _ => by simp [hbS 0]
      slot1 := fun _ => by simp [hbS 1] }

/-- `bhEff` is unchanged when `sF`'s committed user bits grow monotonically and `shares` stay
fixed (because `bhEff` only reads `sp.idA` / `sp.idB` when already committed). -/
theorem BHInv.eff_eq_of_bitsExt {c κ : ℕ} {C : Finset (Fin 2)} {sS : HComMulSimState}
    {sF sF' : HComMulState} (h : BHInv c κ C sS sF)
    (hbF : ∀ i, OptExt (sF.hcomAnd.hcom.bank i).bits (sF'.hcomAnd.hcom.bank i).bits)
    (hsh : ∀ m, (sF'.mulSlots m).shares = (sF.mulSlots m).shares)
    (ω : BHCoinSpace c κ) : bhEff sS sF' ω = bhEff sS sF ω := by
  have hr : bhEffR sS sF' ω = bhEffR sS sF ω := by
    funext m
    dsimp only [bhEffR]
    split_ifs with hm <;> try rfl
    cases hd : sS.hyb.p0.beaverD m with
    | none => rfl
    | some d =>
      obtain ⟨_, _, sp, hq0, _, ha⟩ := (h.sess m).beaverDImp d hd
      simp only [hq0, (hbF 0).getD_eq ha]
  have hc : bhEffC sS sF' ω = bhEffC sS sF ω := by
    funext m j
    dsimp only [bhEffC]
    split_ifs with hm hj hj0 <;> try rfl
    cases he : sS.hyb.p1.beaverE m with
    | none => rfl
    | some e =>
      obtain ⟨_, sp, _, hq1, hb⟩ := (h.sess m).beaverEImp e he
      simp only [hq1, (hbF 1).getD_eq hb]
  have hu0 : bhEffU0 sS sF' ω = bhEffU0 sS sF ω := by
    funext m j
    simp only [bhEffU0, hsh, hr]
  exact bhEff_eq_of_base hr hc hu0 rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl)

/-! ### Active-coin congruence for `mkRealState` -/

/-- Shared stride decomposition for auxiliary slot indices `id ≥ c` (used by both bank-`0` and
bank-`1` congruence proofs). -/
private theorem bh_decodeAux_slot_bounds {c κ id : ℕ} (hid : c ≤ id)
    (hr0 : (id - c) % mulSlotStride κ ≠ 0) :
    let m := (id - c) / mulSlotStride κ
    let r := (id - c) % mulSlotStride κ - 1
    let j := r / (2 * mulOTLen κ)
    let off := r % (2 * mulOTLen κ)
    j < mulCheckReps κ ∧
      id = c + m * mulSlotStride κ + 1 + j * (2 * mulOTLen κ) + off := by
  have hSpos : 0 < mulSlotStride κ := by
    dsimp [mulSlotStride]
    omega
  have hWpos : 0 < 2 * mulOTLen κ := by
    dsimp [mulOTLen]
    omega
  have hdiv := Nat.div_add_mod (id - c) (mulSlotStride κ)
  have hremLt : (id - c) % mulSlotStride κ < 1 + mulCheckReps κ * (2 * mulOTLen κ) :=
    Nat.mod_lt (id - c) hSpos
  have hdiv2 := Nat.div_add_mod ((id - c) % mulSlotStride κ - 1) (2 * mulOTLen κ)
  refine ⟨(Nat.div_lt_iff_lt_mul hWpos).mpr (by omega), ?_⟩
  rw [Nat.mul_comm _ (mulSlotStride κ), Nat.mul_comm _ (2 * mulOTLen κ)]
  omega

private theorem bh_aux0_congr {c κ : ℕ} {C : Finset (Fin 2)} {sS : HComMulSimState}
    {sF : HComMulState} (hInv : BHInv c κ C sS sF) {ω₁ ω₂ : BHCoinSpace c κ}
    (hR : ∀ m, (sS.hyb.p0.rBit m).isSome = true → bhEffR sS sF ω₁ m = bhEffR sS sF ω₂ m)
    (hMR : ∀ m j t, (sS.hyb.p0.otData m j).isSome = true → t < 2 * mulCheckReps κ →
      bhEffMaskR sS sF ω₁ m j t = bhEffMaskR sS sF ω₂ m j t)
    (hMU : ∀ m j t, (sS.hyb.p0.otData m j).isSome = true → t < mulOTLen κ →
      bhEffMaskU sS sF ω₁ m j t = bhEffMaskU sS sF ω₂ m j t)
    (id : ℕ) (hid : c ≤ id) (hsome : ((sS.hcom.hcom.bank 0).bits id).isSome = true) :
    (bhEff sS sF ω₁).aux c κ 0 id = (bhEff sS sF ω₂).aux c κ 0 id := by
  dsimp only [MulEff.aux, decodeAuxBit0]
  set m := (id - c) / mulSlotStride κ
  set j := ((id - c) % mulSlotStride κ - 1) / (2 * mulOTLen κ)
  set off := ((id - c) % mulSlotStride κ - 1) % (2 * mulOTLen κ)
  by_cases hm : m < c
  · by_cases hr0 : (id - c) % mulSlotStride κ = 0
    · have hidEq : id = slotR c κ m := by
        have := Nat.div_add_mod (id - c) (mulSlotStride κ)
        dsimp only [m]
        rw [slotR, Nat.mul_comm _ (mulSlotStride κ)]
        omega
      simpa [hr0, bhEff] using hR m ((hInv.sess m).rBitSlot hm ▸ hidEq ▸ hsome)
    · obtain ⟨hj, hidDecomp⟩ := bh_decodeAux_slot_bounds (c := c) (κ := κ) hid hr0
      by_cases hof : off < 2 * mulCheckReps κ
      · have hidEq : id = slotMaskR c κ m j off := by
          dsimp [slotMaskR, slotR, m, j, off]
          omega
        simpa [hr0, hof, bhEff] using
          hMR m j off ((hInv.sess m).otDataSlotR hm j hj off hof ▸ hidEq ▸ hsome) hof
      · by_cases ht : off - 2 * mulCheckReps κ < mulOTLen κ
        · have hidEq : id = slotMaskU c κ m j (off - 2 * mulCheckReps κ) := by
            dsimp [slotMaskU, slotR, m, j, off]
            omega
          simpa [hr0, hof, bhEff] using
            hMU m j _ ((hInv.sess m).otDataSlotU hm j hj _ ht ▸ hidEq ▸ hsome) ht
        · generalize off - 2 * mulCheckReps κ = t at ht ⊢
          dsimp [mulOTLen] at ht
          simp [hr0, hof, bhEff, bhEffMaskU, show t ≠ 0 by omega,
            show ¬(t - 1 < mulCheckReps κ) by omega,
            show ¬(t - mulCheckReps κ - 1 < mulCheckReps κ) by omega]
  · split_ifs <;> simp [bhEff, bhEffR, bhEffMaskR, bhEffMaskU, hm]

private theorem bh_aux1_congr {c κ : ℕ} {C : Finset (Fin 2)} {sS : HComMulSimState}
    {sF : HComMulState} (hInv : BHInv c κ C sS sF) {ω₁ ω₂ : BHCoinSpace c κ}
    (hC : ∀ m j, (sS.hyb.p1.choice m j).isSome = true → bhEffC sS sF ω₁ m j = bhEffC sS sF ω₂ m j)
    (hV : ∀ m j t, (sS.hyb.p1.recvV m j).isSome = true → t < mulOTLen κ →
      bhEffRecvV sS sF ω₁ m j t = bhEffRecvV sS sF ω₂ m j t)
    (id : ℕ) (hid : c ≤ id) (hsome : ((sS.hcom.hcom.bank 1).bits id).isSome = true) :
    (bhEff sS sF ω₁).aux c κ 1 id = (bhEff sS sF ω₂).aux c κ 1 id := by
  dsimp only [MulEff.aux, decodeAuxBit1]
  set m := (id - c) / mulSlotStride κ
  set j := ((id - c) % mulSlotStride κ - 1) / (2 * mulOTLen κ)
  set off := ((id - c) % mulSlotStride κ - 1) % (2 * mulOTLen κ)
  by_cases hm : m < c
  · by_cases hr0 : (id - c) % mulSlotStride κ = 0
    · simp [hr0]
    · obtain ⟨hj, hidDecomp⟩ := bh_decodeAux_slot_bounds (c := c) (κ := κ) hid hr0
      by_cases hof : off = 0
      · have hidEq : id = slotChoiceC c κ m j := by
          dsimp [slotChoiceC, slotR, m, j, off]
          omega
        simpa [hr0, hof, bhEff] using
          hC m j ((hInv.sess m).recvVImp j ((hInv.sess m).recvVSlotC hm j hj ▸ hidEq ▸ hsome)).1
      · by_cases ht : off - 1 < mulOTLen κ
        · have hidEq : id = slotRecvV c κ m j (off - 1) := by
            dsimp [slotRecvV, slotR, m, j, off]
            omega
          simpa [hr0, hof, bhEff] using
            hV m j _ ((hInv.sess m).recvVSlotV hm j hj _ ht ▸ hidEq ▸ hsome) ht
        · generalize off - 1 = t at ht ⊢
          dsimp [mulOTLen] at ht
          simp [hr0, hof, bhEff, bhEffRecvV, bhEffMaskU, bhEffMaskR, show t ≠ 0 by omega,
            show ¬(t - 1 < mulCheckReps κ) by omega,
            show ¬(t - 1 - mulCheckReps κ < mulCheckReps κ) by omega,
            show ¬(t - mulCheckReps κ - 1 < mulCheckReps κ) by omega]
  · split_ifs <;> simp [bhEff, bhEffC, bhEffRecvV, bhEffU0, bhEffMaskU, bhEffMaskR, hm]

/-- `mkRealState` depends on `bhEff sS sF ω` only through currently active (`isSome`) `rBit`,
`otData`, and `choice` entries. -/
theorem bh_mkReal_congr {c κ : ℕ} {C : Finset (Fin 2)} {sS : HComMulSimState} {sF : HComMulState}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (hInv : BHInv c κ C sS sF)
    {ω₁ ω₂ : BHCoinSpace c κ}
    (hR : ∀ m < c, (sS.hyb.p0.rBit m).isSome = true → bhEffR sS sF ω₁ m = bhEffR sS sF ω₂ m)
    (hMR : ∀ m < c, ∀ j < mulCheckReps κ, (sS.hyb.p0.otData m j).isSome = true →
      ∀ t < 2 * mulCheckReps κ, bhEffMaskR sS sF ω₁ m j t = bhEffMaskR sS sF ω₂ m j t)
    (hMU : ∀ m < c, ∀ j < mulCheckReps κ, (sS.hyb.p0.otData m j).isSome = true →
      ∀ t < mulOTLen κ, bhEffMaskU sS sF ω₁ m j t = bhEffMaskU sS sF ω₂ m j t)
    (hC : ∀ m < c, ∀ j < mulCheckReps κ, (sS.hyb.p1.choice m j).isSome = true →
      bhEffC sS sF ω₁ m j = bhEffC sS sF ω₂ m j) :
    mkRealState c κ C sS sF (bhEff sS sF ω₁) = mkRealState c κ C sS sF (bhEff sS sF ω₂) := by
  have hR' m (hs : (sS.hyb.p0.rBit m).isSome = true) :=
    if hm : m < c then hR m hm hs else by simp [bhEffR, hm]
  have hMR' m j t (hs : (sS.hyb.p0.otData m j).isSome = true) (ht : t < 2 * mulCheckReps κ) :=
    if hm : m < c then hMR m hm j ((hInv.sess m).otDataImp j hs).1 hs t ht
    else by simp [bhEffMaskR, hm]
  have hMU' m j t (hs : (sS.hyb.p0.otData m j).isSome = true) (ht : t < mulOTLen κ) :=
    if hm : m < c then hMU m hm j ((hInv.sess m).otDataImp j hs).1 hs t ht
    else by simp [bhEffMaskU, hm]
  have hC' m j (hs : (sS.hyb.p1.choice m j).isSome = true) :=
    if hm : m < c then hC m hm j ((hInv.sess m).choiceImp j hs).1 hs else by simp [bhEffC, hm]
  have hV' m j t (hs : (sS.hyb.p1.recvV m j).isSome = true) (ht : t < mulOTLen κ) :
      bhEffRecvV sS sF ω₁ m j t = bhEffRecvV sS sF ω₂ m j t := by
    obtain ⟨hch, hod, _⟩ := (hInv.sess m).recvVImp j hs
    obtain ⟨hj, hrb⟩ := (hInv.sess m).otDataImp j hod
    by_cases hm : m < c
    · rcases t with _ | k
      · have hu0 := hMU m hm j hj hod 0 (Nat.succ_pos _)
        rw [bhEff_mU_zero _ _ _ hm hj, bhEff_mU_zero _ _ _ hm hj] at hu0
        simp [bhEffRecvV, hu0, hC m hm j hj hch, hR m hm hrb]
      · simp [bhEffRecvV, hMU m hm j hj hod _ ht, hC m hm j hj hch,
          hMR m hm j hj hod k (Nat.lt_of_succ_lt_succ ht)]
    · simp [bhEffRecvV, bhEffU0, bhEffC, bhEffR, bhEffMaskU, bhEffMaskR, hm]
  have hRL m j hs : (bhEff sS sF ω₁).rList κ m j = (bhEff sS sF ω₂).rList κ m j :=
    congrArg List.ofFn (funext fun t => hMR' m j t.val hs t.isLt)
  have hUL m j hs : (bhEff sS sF ω₁).uList κ m j = (bhEff sS sF ω₂).uList κ m j :=
    congrArg List.ofFn (funext fun t => hMU' m j t.val hs t.isLt)
  simp only [mkRealState, h0, h1, ↓reduceIte]
  refine Prod.ext (congrArg₂ HComMulHybridState.mk ?_ ?_) (Prod.ext ?_ ?_)
  · simp only [mkP0, MulP0State.mk.injEq, true_and, and_true]
    refine ⟨funext fun m => ?_, funext fun m => funext fun j => ?_⟩
    · cases hx : sS.hyb.p0.rBit m <;> first | rfl | exact congrArg some (hR' m (by simp [hx]))
    · cases hx : sS.hyb.p0.otData m j <;> first | rfl |
        exact congrArg some (Prod.ext (hRL m j (by simp [hx])) (hUL m j (by simp [hx])))
  · simp only [mkP1, MulP1State.mk.injEq, true_and, and_true]
    refine ⟨funext fun m => funext fun j => ?_, funext fun m => funext fun j => ?_⟩
    · cases hx : sS.hyb.p1.choice m j <;> first | rfl | exact congrArg some (hC' m j (by simp [hx]))
    · cases hx : sS.hyb.p1.recvV m j <;> first | rfl | exact congrArg some (congrArg List.ofFn
        (funext fun t => hV' m j t.val (by simp [hx]) t.isLt))
  · refine splitHCom_congr_aux fun i _ id hid hs => ?_
    fin_cases i
    · exact bh_aux0_congr hInv hR' hMR' hMU' id hid hs
    · exact bh_aux1_congr hInv hC' hV' id hid hs
  · funext ⟨sp, m, j⟩
    simp only [splitOT, h0, h1, ↓reduceIte, FixedLenOTState.mk.injEq, OTState.mk.injEq,
      true_and, and_true]
    refine ⟨?_, ?_⟩
    · cases hx : (sS.ot ⟨sp, m, j⟩).ot.senderMsgs
      · rfl
      · have hod := (hInv.ot.send sp m j (by simp [hx])).2.2.2
        have hrEq : (bhEff sS sF ω₁).r m = (bhEff sS sF ω₂).r m :=
          hR' m ((hInv.sess m).otDataImp j hod).2
        simp [MulEff.m1List, hUL m j hod, hRL m j hod, hrEq]
    · cases hx : (sS.ot ⟨sp, m, j⟩).ot.receiverChoice <;> first | rfl |
        exact congrArg some (hC' m j (hInv.ot.recv sp m j (by simp [hx])).2.2.2)

/-! ### Combined step-and-invariant predicate `BHStepOk` and abort helpers -/

/-- Combined exact kernel intertwining and `BHInv` preservation for a single activation `q`. -/
@[expose] def BHStepOk (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (q : HComMulExecQ)
    (sS : HComMulSimState) (sF : HComMulState) : Prop :=
  KernelStepEq cap κ C (bhKernel (cap κ) κ C) q (sS, sF) ∧
    ∀ y ∈ (Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run
        (sS, sF))).support,
      let (_, sS', sF') := y
      BHInv (cap κ) κ C sS' sF'

private theorem bhStepOk_det {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : HComMulExecQ}
    {sS sS' : HComMulSimState} {sF sF' : HComMulState} {r : HComMulExecSpec q}
    (hsim : Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run (sS, sF)) =
        PMF.pure (r, (sS', sF')))
    (hreal : ∀ ω : BHCoinSpace (cap κ) κ,
      Machine.closeEval (((hComMulRealEager cap κ C).handle q).run
        (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω))) =
          PMF.pure (r, mkRealState (cap κ) κ C sS' sF' (bhEff sS' sF' ω)))
    (hInv' : BHInv (cap κ) κ C sS' sF') :
    BHStepOk cap κ C q sS sF := by
  refine ⟨mkKernel_step_det hsim hreal, fun y hy => ?_⟩
  have hy' : y = (r, (sS', sF')) := (PMF.mem_support_pure_iff _ _).mp (hsim ▸ hy)
  subst hy'
  exact hInv'

private theorem bhKernel_rhs_bind {α : Type} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {q : HComMulExecQ} (p : PMF α) (r : α → HComMulExecSpec q)
    (sS' : α → HComMulSimState) (sF' : α → HComMulState) :
    (p.bind fun a => PMF.pure (r a, (sS' a, sF' a))).bind
        (fun x => (bhKernel (cap κ) κ C x.2).map fun t => (x.1, t)) =
      p.bind fun a => (PMF.uniformOfFintype (BHCoinSpace (cap κ) κ)).bind fun ω =>
        PMF.pure (r a, mkRealState (cap κ) κ C (sS' a) (sF' a) (bhEff (sS' a) (sF' a) ω)) := by
  rw [PMF.bind_bind]
  refine congrArg (PMF.bind p) (funext fun a => ?_)
  rw [PMF.pure_bind, bhKernel, mkKernel, PMF.map_comp]
  rfl

/-- Shared `BHStepOk` driver for sampling steps whose simulator and real-world distributions match
across an auxiliary `PMF α`. -/
theorem bhStepOk_bind {α : Type} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : HComMulExecQ}
    {sS : HComMulSimState} {sF : HComMulState} (p : PMF α)
    (r : α → HComMulExecSpec q) (sS' : α → HComMulSimState) (sF' : α → HComMulState)
    (hsim : Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run (sS, sF)) =
      p.bind fun a => PMF.pure (r a, (sS' a, sF' a)))
    (hmatch : (PMF.uniformOfFintype (BHCoinSpace (cap κ) κ)).bind (fun ω => Machine.closeEval
        (((hComMulRealEager cap κ C).handle q).run
          (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)))) =
      p.bind fun a => (PMF.uniformOfFintype (BHCoinSpace (cap κ) κ)).bind fun ω =>
        PMF.pure (r a, mkRealState (cap κ) κ C (sS' a) (sF' a) (bhEff (sS' a) (sF' a) ω)))
    (hInv' : ∀ a ∈ p.support, BHInv (cap κ) κ C (sS' a) (sF' a)) :
    BHStepOk cap κ C q sS sF := by
  refine ⟨?_, fun y hy => ?_⟩
  · refine (PMF.bind_map _ _ _).trans (hmatch.trans ?_)
    refine (bhKernel_rhs_bind p r sS' sF').symm.trans ?_
    exact congrArg (fun (m : PMF (HComMulExecSpec q × HComMulSimState × HComMulState)) =>
      m.bind fun x => (bhKernel (cap κ) κ C x.2).map fun t => (x.1, t)) hsim.symm
  · obtain ⟨a, ha, hy'⟩ := (PMF.mem_support_bind_iff _ _ _).mp (hsim ▸ hy)
    have hya : y = (r a, (sS' a, sF' a)) := (PMF.mem_support_pure_iff _ _).mp hy'
    subst hya
    exact hInv' a ha

/-- Shared `BHStepOk` driver for outer steps that sample a single uniform bit and mask one coin
coordinate via `uniform_expose_xor_unifBool` (used by `bh_step_openD` and `bh_step_openE`). -/
theorem bhStepOk_unifBool {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : MulNetQ}
    {r : MulNetR} {sS : HComMulSimState} {sF : HComMulState}
    (L : StateLens (BHCoinSpace (cap κ) κ) Bool)
    (mask : BHCoinSpace (cap κ) κ → Bool) (hmask : ∀ ω z, mask (L.set ω z) = mask ω)
    (sS' : Bool → HComMulSimState)
    (hsim : Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
        (.inr (.inr (.outer q)))).run (sS, sF)) =
      unifBool.eval.bind fun b => PMF.pure (.inr (.inl r), (sS' b, sF)))
    (hreal : ∀ ω : BHCoinSpace (cap κ) κ,
      Machine.closeEval (((hComMulRealEager cap κ C).handle
        (.inr (.inr (.outer q)))).run (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω))) =
        PMF.pure (.inr (.inl r),
          mkRealState (cap κ) κ C (sS' (L.get ω ^^ mask ω)) sF
            (bhEff (sS' (L.get ω ^^ mask ω)) sF ω)))
    (heff_lens : ∀ b ω z, bhEff (sS' b) sF (L.set ω z) = bhEff (sS' b) sF ω)
    (hInv' : ∀ b, BHInv (cap κ) κ C (sS' b) sF) :
    BHStepOk cap κ C (.inr (.inr (.outer q))) sS sF :=
  bhStepOk_bind unifBool.eval (fun _ => .inr (.inl r)) sS' (fun _ => sF) hsim
    (by
      simp only [hreal]
      exact uniform_expose_xor_unifBool L mask hmask
        (fun b ω => (PMF.pure ((.inr (.inl r) : HComMulExecSpec (.inr (.inr (.outer q)))),
          mkRealState (cap κ) κ C (sS' b) sF (bhEff (sS' b) sF ω))))
        (fun b ω z => by simp only [heff_lens]))
    (fun b _ => hInv' b)

theorem BHOTInv.of_same {c κ : ℕ} {sS sS' : HComMulSimState} (h : BHOTInv c κ sS)
    (hot : sS'.ot = sS.ot) (hq0 : sS'.hyb.p0.req = sS.hyb.p0.req)
    (hq1 : sS'.hyb.p1.req = sS.hyb.p1.req) (hod : sS'.hyb.p0.otData = sS.hyb.p0.otData)
    (hch : sS'.hyb.p1.choice = sS.hyb.p1.choice) : BHOTInv c κ sS' where
  len s := hot ▸ h.len s
  msgLen s ms hm := h.msgLen s ms (hot ▸ hm)
  send sp m j hm := hq0 ▸ hod ▸ h.send sp m j (hot ▸ hm)
  recv sp m j hm := hq1 ▸ hch ▸ h.recv sp m j (hot ▸ hm)
  deliv s hd := hot ▸ h.deliv s (hot ▸ hd)

private theorem BHOTInv.of_update {c κ mId j : ℕ} {sp : MulSpec} {sS sS' : HComMulSimState}
    (h : BHOTInv c κ sS) (st : FixedLenOTState)
    (hotEq : sS'.ot = Function.update sS.ot ⟨sp, mId, j⟩ st) (hlen : st.msgLen = mulOTLen κ)
    (hmsg : ∀ ms, st.ot.senderMsgs = some ms →
      ms.m₀.length = mulOTLen κ ∧ ms.m₁.length = mulOTLen κ)
    (hsendAt : st.ot.senderMsgs.isSome = true →
      mId < c ∧ j < mulCheckReps κ ∧ sS'.hyb.p0.req mId = some sp ∧
        (sS'.hyb.p0.otData mId j).isSome = true)
    (hsendOther : ∀ s m' j', (⟨s, m', j'⟩ : MulOTSID) ≠ ⟨sp, mId, j⟩ →
      (sS.ot ⟨s, m', j'⟩).ot.senderMsgs.isSome = true →
      m' < c ∧ j' < mulCheckReps κ ∧ sS'.hyb.p0.req m' = some s ∧
        (sS'.hyb.p0.otData m' j').isSome = true)
    (hrecvAt : st.ot.receiverChoice.isSome = true →
      mId < c ∧ j < mulCheckReps κ ∧ sS'.hyb.p1.req mId = some sp ∧
        (sS'.hyb.p1.choice mId j).isSome = true)
    (hrecvOther : ∀ s m' j', (⟨s, m', j'⟩ : MulOTSID) ≠ ⟨sp, mId, j⟩ →
      (sS.ot ⟨s, m', j'⟩).ot.receiverChoice.isSome = true →
      m' < c ∧ j' < mulCheckReps κ ∧ sS'.hyb.p1.req m' = some s ∧
        (sS'.hyb.p1.choice m' j').isSome = true)
    (hdelivAt : st.ot.delivered = true →
      st.ot.senderMsgs.isSome = true ∧ st.ot.receiverChoice.isSome = true) :
    BHOTInv c κ sS' where
  len s := by
    rw [hotEq]
    by_cases hs : s = ⟨sp, mId, j⟩ <;> simp [hs, hlen, h.len]
  msgLen s ms hms := by
    rw [hotEq] at hms
    by_cases hs : s = ⟨sp, mId, j⟩
    · subst hs
      exact hmsg ms (by simpa using hms)
    · exact h.msgLen s ms (by rwa [Function.update_of_ne hs] at hms)
  send s m' j' hms := by
    rw [hotEq] at hms
    by_cases hs : (⟨s, m', j'⟩ : MulOTSID) = ⟨sp, mId, j⟩
    · cases hs
      exact hsendAt (by simpa using hms)
    · exact hsendOther s m' j' hs (by rwa [Function.update_of_ne hs] at hms)
  recv s m' j' hrc := by
    rw [hotEq] at hrc
    by_cases hs : (⟨s, m', j'⟩ : MulOTSID) = ⟨sp, mId, j⟩
    · cases hs
      exact hrecvAt (by simpa using hrc)
    · exact hrecvOther s m' j' hs (by rwa [Function.update_of_ne hs] at hrc)
  deliv s hd := by
    rw [hotEq] at hd ⊢
    by_cases hs : s = ⟨sp, mId, j⟩
    · subst hs
      simpa using hdelivAt (by simpa using hd)
    · simpa [Function.update_of_ne hs] using h.deliv s (by rwa [Function.update_of_ne hs] at hd)

/-- Preserves `BHOTInv` when honest party `0` registers `mulOTLen κ`-bit sender messages at
`(sp, mId, j)` while extending `p0.otData`. -/
theorem BHOTInv.send_honest {c κ mId j : ℕ} {sp : MulSpec} {sS sS' : HComMulSimState}
    (h : BHOTInv c κ sS) (hm : mId < c) (hj : j < mulCheckReps κ)
    {ms₀ : OTMessages (List Bool)}
    (hlen : ms₀.m₀.length = mulOTLen κ ∧ ms₀.m₁.length = mulOTLen κ)
    (hnone : (sS.ot ⟨sp, mId, j⟩).ot.senderMsgs = none)
    (hot : sS'.ot = (multiOTStepIn 0 ⟨⟨sp, mId, j⟩, .send ms₀⟩ sS.ot).2)
    (hq0 : sS'.hyb.p0.req = sS.hyb.p0.req) (hq1 : sS'.hyb.p1.req = sS.hyb.p1.req)
    (hch : sS'.hyb.p1.choice = sS.hyb.p1.choice)
    (hreqAt : sS.hyb.p0.req mId = some sp)
    (hodAt : (sS'.hyb.p0.otData mId j).isSome = true)
    (hodExt : ∀ m' j', (sS.hyb.p0.otData m' j').isSome = true →
      (sS'.hyb.p0.otData m' j').isSome = true) : BHOTInv c κ sS' := by
  have hfit : fitOTMessages (sS.ot ⟨sp, mId, j⟩).msgLen ms₀ = ms₀ :=
    h.len _ ▸ fitOTMessages_eq hlen.1 hlen.2
  have hotEq : sS'.ot = Function.update sS.ot ⟨sp, mId, j⟩
      { sS.ot ⟨sp, mId, j⟩ with
        ot := { (sS.ot ⟨sp, mId, j⟩).ot with senderMsgs := some ms₀ } } := by
    rw [hot]
    simp [multiOTStepIn, fotFixedLenInput, hnone, hfit]
  refine h.of_update _ hotEq (h.len _)
    (fun ms hms => Option.some.inj hms ▸ hlen) (fun _ => ⟨hm, hj, hq0 ▸ hreqAt, hodAt⟩)
    (fun s m' j' _ hms =>
      let ⟨a, b, c', d⟩ := h.send s m' j' hms
      ⟨a, b, hq0 ▸ c', hodExt m' j' d⟩)
    (fun hrc => hq1 ▸ hch ▸ h.recv sp mId j hrc)
    (fun s m' j' _ hrc => hq1 ▸ hch ▸ h.recv s m' j' hrc)
    (fun hd => ⟨rfl, (h.deliv _ hd).2⟩)

/-- Preserves `BHOTInv` when honest party `1` registers receiver choice `b` at `(sp, mId, j)`
while extending `p1.req` and `p1.choice`. -/
theorem BHOTInv.choose_honest {c κ mId j : ℕ} {sp : MulSpec} {sS sS' : HComMulSimState}
    (h : BHOTInv c κ sS) (hm : mId < c) (hj : j < mulCheckReps κ) (b : Bool)
    (hnone : (sS.ot ⟨sp, mId, j⟩).ot.receiverChoice = none)
    (hot : sS'.ot = (multiOTStepIn 1 ⟨⟨sp, mId, j⟩, .choose b⟩ sS.ot).2)
    (hq0 : sS'.hyb.p0.req = sS.hyb.p0.req) (hod : sS'.hyb.p0.otData = sS.hyb.p0.otData)
    (hq1Ext : OptExt sS.hyb.p1.req sS'.hyb.p1.req)
    (hq1At : sS'.hyb.p1.req mId = some sp)
    (hchAt : (sS'.hyb.p1.choice mId j).isSome = true)
    (hchExt : ∀ m' j', (sS.hyb.p1.choice m' j').isSome = true →
      (sS'.hyb.p1.choice m' j').isSome = true) : BHOTInv c κ sS' := by
  have hotEq : sS'.ot = Function.update sS.ot ⟨sp, mId, j⟩
      { sS.ot ⟨sp, mId, j⟩ with ot := { (sS.ot ⟨sp, mId, j⟩).ot with
          receiverChoice := some b } } := by
    rw [hot]
    simp [multiOTStepIn, fotFixedLenInput, hnone]
  exact h.of_update _ hotEq (h.len _)
    (fun ms hms => h.msgLen _ ms hms) (fun hms => hq0 ▸ hod ▸ h.send sp mId j hms)
    (fun s m' j' _ hms => hq0 ▸ hod ▸ h.send s m' j' hms) (fun _ => ⟨hm, hj, hq1At, hchAt⟩)
    (fun s m' j' _ hrc =>
      let ⟨a, b', c', d⟩ := h.recv s m' j' hrc
      ⟨a, b', hq1Ext m' s c', hchExt m' j' d⟩)
    (fun hd => ⟨(h.deliv _ hd).1, rfl⟩)

theorem BHSessInv.shares_eq_none_of_beaverD_none {c κ m : ℕ} {sS : HComMulSimState}
    {sF : HComMulState} (hs : BHSessInv c κ sS sF m) (hbd : sS.hyb.p0.beaverD m = none) :
    (sF.mulSlots m).shares = none :=
  Option.eq_none_iff_forall_ne_some.mpr fun ⟨u, v⟩ hx => by
    obtain ⟨_, _, _, _, _, _, _, _, _, hd, _⟩ := hs.sharesImp u v hx
    simp [hbd] at hd

theorem BHSessInv.shares_eq_none_of_beaverE_none {c κ m : ℕ} {sS : HComMulSimState}
    {sF : HComMulState} (hs : BHSessInv c κ sS sF m) (hbe : sS.hyb.p1.beaverE m = none) :
    (sF.mulSlots m).shares = none :=
  Option.eq_none_iff_forall_ne_some.mpr fun ⟨u, v⟩ hx => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, he, _⟩ := hs.sharesImp u v hx
    simp [hbe] at he

/-- Pure ideal state after `abortMul mId i` when `mId < sF.cap`. -/
@[expose] def bhAbortF (sF : HComMulState) (mId : ℕ) (i : Fin 2) : HComMulState :=
  if !(sF.mulSlots mId).delivered i then sF.markAbort mId i else sF
private theorem bh_stepBackdoor_abortMul {sF : HComMulState} {mId : ℕ} (hm : mId < sF.cap)
    (i : Fin 2) : sF.stepBackdoor (.abortMul mId i) = pure (.ack, bhAbortF sF mId i) := by
  dsimp only [HComMulState.stepBackdoor, bhAbortF, HComMulState.markAbort]
  simp only [hm, ↓reduceIte]
  split_ifs <;> rfl
private theorem bhAbortF_fields (sF : HComMulState) (mId : ℕ) (i : Fin 2) :
    (bhAbortF sF mId i).corrupt = sF.corrupt ∧ (bhAbortF sF mId i).hcomAnd = sF.hcomAnd ∧
    (∀ m, ((bhAbortF sF mId i).mulSlots m).req = (sF.mulSlots m).req) ∧
    (∀ m, ((bhAbortF sF mId i).mulSlots m).shares = (sF.mulSlots m).shares) ∧
    (∀ m, ((bhAbortF sF mId i).mulSlots m).outCommitted = (sF.mulSlots m).outCommitted) ∧
    (∀ m, ((bhAbortF sF mId i).mulSlots m).delivered = (sF.mulSlots m).delivered) := by
  dsimp only [bhAbortF, HComMulState.markAbort, HComMulState.setMul]
  split_ifs
  · refine ⟨rfl, rfl, fun m => ?_, fun m => ?_, fun m => ?_, fun m => ?_⟩ <;>
      (by_cases h : m = mId <;> simp [h])
  · exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

private theorem bhAbortF_aborted_eq {sF : HComMulState} {mId m : ℕ} {i j : Fin 2}
    (hdel : j = i → m = mId → (sF.mulSlots m).delivered i = false) :
    ((bhAbortF sF mId i).mulSlots m).aborted j =
      if j = i ∧ m = mId then true else (sF.mulSlots m).aborted j := by
  dsimp only [bhAbortF, HComMulState.markAbort, HComMulState.setMul]
  by_cases hji : j = i
  · subst hji
    by_cases hme : m = mId
    · subst hme
      simp [hdel rfl rfl]
    · by_cases hd : (sF.mulSlots mId).delivered j <;> simp [hd, hme]
  · by_cases hd : (sF.mulSlots mId).delivered i
    · simp [hd, hji]
    · by_cases hme : m = mId <;> simp [hd, hme, hji]

/-- Simulator state after honest party `i` aborts session `mId` with updated check flags. -/
@[expose] def bhAbortS (sS : HComMulSimState) (mId : ℕ) (i : Fin 2)
    (ok' c1' c2' : ℕ → ℕ → Option Bool) : HComMulSimState :=
  { sS with hyb := (HComMulHybridState.mk
      { sS.hyb.p0 with sessOk := ok', aborted :=
          if i = 0 then Function.update sS.hyb.p0.aborted mId true else sS.hyb.p0.aborted }
      { sS.hyb.p1 with check1Ok := c1', check2Ok := c2', aborted :=
          if i = 1 then Function.update sS.hyb.p1.aborted mId true else sS.hyb.p1.aborted }) }

private theorem BHInv.of_abort {c κ : ℕ} {C : Finset (Fin 2)} {sS : HComMulSimState}
    {sF : HComMulState} (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (h : BHInv c κ C sS sF)
    (mId : ℕ) (i : Fin 2) (ok' c1' c2' : ℕ → ℕ → Option Bool)
    (hok : ∀ m j, ok' m j = some true → sS.hyb.p0.sessOk m j = some true)
    (hc2 : ∀ m j, c2' m j = some true → sS.hyb.p1.check2Ok m j = some true) :
    BHInv c κ C (bhAbortS sS mId i ok' c1' c2') (bhAbortF sF mId i) := by
  have ⟨hcor, hhcom, hreq, hsh, hoc, hdel⟩ := bhAbortF_fields sF mId i
  have heff : ∀ ω : BHCoinSpace c κ,
      bhEff (bhAbortS sS mId i ok' c1' c2') (bhAbortF sF mId i) ω = bhEff sS sF ω :=
    bhEff_eq_of_same_fields rfl rfl rfl rfl rfl rfl (by rw [hhcom]) (by rw [hhcom]) hsh
  refine ⟨hcor.trans h.corrupt, hhcom ▸ h.hcom, h.ot.of_same rfl rfl rfl rfl rfl, fun m => ?_,
    h.openSound.mono (bh_notMem h0 h1) (fun _ => rfl) (fun _ => hhcom ▸ OptExt.refl _)
      (fun _ => OptExt.refl _) (fun ω => ⟨ω, heff ω⟩),
    h.openTag.of_same rfl rfl rfl rfl rfl rfl⟩
  refine (h.sess m).of_core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (hreq m)
    (hsh m) (hoc m) (fun _ => hhcom ▸ OptExt.refl _) (fun _ => ⟨rfl, fun _ _ _ _ => rfl,
      fun _ _ _ _ => rfl⟩) (fun _ => ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩)
    (fun j hj => (h.sess m).sessOkImp j (hok m j hj))
    (fun j hj => (h.sess m).check2OkImp j (hc2 m j hj))
    (hdel m ▸ hsh m ▸ (h.sess m).out0) (hdel m ▸ hsh m ▸ (h.sess m).out1)
    (fun hm hnone => ?_) (fun hm hnone => ?_)
  · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · rw [bhAbortF_aborted_eq fun _ hme => by
        subst hme
        rw [← (h.sess m).out0.1]
        cases hx : sS.hyb.p0.outShare m <;> simp_all [bhAbortS]]
      by_cases hme : m = mId <;> simp [bhAbortS, hme, (h.sess m).ab0 hm hnone]
    · rw [bhAbortF_aborted_eq (fun h01 _ => absurd h01 (by decide))]
      simp [bhAbortS, (by decide : (0 : Fin 2) ≠ 1), (h.sess m).ab0 hm hnone]
  · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · rw [bhAbortF_aborted_eq (fun h10 _ => absurd h10 (by decide))]
      simp [bhAbortS, (by decide : (1 : Fin 2) ≠ 0), (h.sess m).ab1 hm hnone]
    · rw [bhAbortF_aborted_eq fun _ hme => by
        subst hme
        rw [← (h.sess m).out1.1]
        cases hx : sS.hyb.p1.outShare m <;> simp_all [bhAbortS]]
      by_cases hme : m = mId <;> simp [bhAbortS, hme, (h.sess m).ab1 hm hnone]

/-- Shared deterministic outer-step wrapper for any party-`0`/`1` outer query. -/
theorem bh_outer_det {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : MulNetQ}
    {sS sS' : HComMulSimState} {sF sF' : HComMulState} {r : MulNetR}
    {net : ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimState)}
    (hq : ((hComMulSim cap κ C).handle (.inr (.outer q))).run sS = simOutTag <$> net)
    (hsim : simEval cap κ C simOutTag net sF = PMF.pure (.inr (.inl r), (sS', sF')))
    (hreal : ∀ ω : BHCoinSpace (cap κ) κ, realOuterEval cap κ C (hComMulNetHandle (cap κ) κ C q
        (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).1)
        (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).2 =
        PMF.pure (.inr (.inl r), mkRealState (cap κ) κ C sS' sF' (bhEff sS' sF' ω)))
    (hInv' : BHInv (cap κ) κ C sS' sF') : BHStepOk cap κ C (.inr (.inr (.outer q))) sS sF :=
  bhStepOk_det ((closeEval_sim_outer _ _ _ _ _ _ hq).trans hsim)
    (fun ω => (closeEval_real_outer ..).trans (hreal ω)) hInv'

/-- Shared outer-step no-op wrapper for any party-`0`/`1` outer query. -/
theorem bh_outer_noop {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : MulNetQ}
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) (r : MulNetR)
    {net : ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimState)}
    (hq : ((hComMulSim cap κ C).handle (.inr (.outer q))).run sS = simOutTag <$> net)
    (hsim : simEval cap κ C simOutTag net sF = PMF.pure (.inr (.inl r), (sS, sF)))
    (hreal : ∀ ω : BHCoinSpace (cap κ) κ, realOuterEval cap κ C (hComMulNetHandle (cap κ) κ C q
        (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).1)
        (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).2 =
        PMF.pure (.inr (.inl r), mkRealState (cap κ) κ C sS sF (bhEff sS sF ω))) :
    BHStepOk cap κ C (.inr (.inr (.outer q))) sS sF := bh_outer_det hq hsim hreal hInv

/-- Shared pure no-op wrapper for any party-`0`/`1` outer query. -/
theorem bh_outer_pure_noop {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : MulNetQ}
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) (r : MulNetR)
    {net : ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimState)}
    (hq : ((hComMulSim cap κ C).handle (.inr (.outer q))).run sS = simOutTag <$> net)
    (hsim : net = pure (r, sS))
    (hreal : ∀ ω : BHCoinSpace (cap κ) κ,
      hComMulNetHandle (cap κ) κ C q (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).1 =
        pure (r, (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).1)) :
    BHStepOk cap κ C (.inr (.inr (.outer q))) sS sF :=
  bh_outer_noop hInv r hq (hsim ▸ simEval_pure _ _ _)
    (fun ω => hreal ω ▸ realOuterEval_pure _ _ _)

/-- Shared party-`0`/`1` outer abort step wrapper (supporting optional check-flag updates). -/
theorem bh_outer_abort {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : MulNetQ}
    (i : Fin 2) (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) {mId : ℕ}
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF)
    (ok' c1' c2' : ℕ → ℕ → Option Bool)
    (hok : ∀ m j, ok' m j = some true → sS.hyb.p0.sessOk m j = some true)
    (hc2 : ∀ m j, c2' m j = some true → sS.hyb.p1.check2Ok m j = some true)
    {net : ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimState)}
    (hq : ((hComMulSim cap κ C).handle (.inr (.outer q))).run sS = simOutTag <$> net)
    (hsim : simEval cap κ C simOutTag net sF =
      PMF.pure (.inr (.inl .ack), (bhAbortS sS mId i ok' c1' c2', bhAbortF sF mId i)))
    (hreal : ∀ ω : BHCoinSpace (cap κ) κ, realOuterEval cap κ C (hComMulNetHandle (cap κ) κ C q
        (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).1)
        (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).2 =
        PMF.pure (.inr (.inl .ack),
          mkRealState (cap κ) κ C (bhAbortS sS mId i ok' c1' c2') sF (bhEff sS sF ω))) :
    BHStepOk cap κ C (.inr (.inr (.outer q))) sS sF :=
  bh_outer_det hq hsim (fun ω => by
    have ⟨_, hhcom, hreq, hsh, _⟩ := bhAbortF_fields sF mId i
    have heff := bhEff_eq_of_same_fields (sS := sS) (sS' := bhAbortS sS mId i ok' c1' c2')
      (sF := sF) (sF' := bhAbortF sF mId i) rfl rfl rfl rfl rfl rfl
      (by rw [hhcom]) (by rw [hhcom]) hsh ω
    rw [hreal ω, heff]
    simp only [bhAbortS, mkRealState, h0, h1, ↓reduceIte, mkP0, mkP1, hhcom, hreq, hsh])
    (hInv.of_abort h0 h1 mId i ok' c1' c2' hok hc2)

/-! ### Non-outer steps: `inl`, `inr.inl`, `sub 0`, and `sub 1` -/

theorem bh_step_inl {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (i : Fin 2) (x : HComMulInput)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inl (i, x)) sS sF := by
  have hno := bh_notMem h0 h1
  have hi := hno i
  have ⟨hhcom', hfr, _⟩ := inl_step_inv hInv.hcom hi x
  have hstep := mkKernel_step_inl (eff := bhEff) i x hInv.hcom hInv.toMulOutAgree
    (fun sF' hf ω => hInv.eff_eq_of_bitsExt hf.bitsExtF hf.sharesEq ω)
  refine ⟨hstep, fun y hy => ?_⟩
  rw [closeEval_sim_inl, ite_eq_right hi] at hy
  cases (PMF.mem_support_pure_iff _ _).mp hy
  refine ⟨hfr.corruptEq.trans hInv.corrupt, hhcom', hInv.ot, fun m => ?_, ?_, hInv.openTag⟩
  · have hs := hInv.sess m
    exact { hs with
      reqInB := fun q sp hq =>
        (hfr.reqOther m q sp hq).elim (hs.reqInB q sp) (fun hb => hInv.capF_eq ▸ hb)
      p0ReqSub := fun sp hq => hfr.reqExt m 0 sp (hs.p0ReqSub sp hq)
      p1ReqSub := fun sp hq => hfr.reqExt m 1 sp (hs.p1ReqSub sp hq)
      beaverDImp := fun d hd =>
        let ⟨hr, hrv, sp, hq0, hq1, ha⟩ := hs.beaverDImp d hd
        ⟨hr, hrv, sp, hq0, hq1, (hfr.bitsExtF 0).isSome ha⟩
      beaverEImp := fun e he =>
        let ⟨hrv, sp, hq0, hq1, hb⟩ := hs.beaverEImp e he
        ⟨hrv, sp, hq0, hq1, (hfr.bitsExtF 1).isSome hb⟩
      sharesImp := fun u v hv =>
        let ⟨sp, a, b, d, e, hq0, hq1, ha, hb, hd, he, hve⟩ :=
          hs.sharesImp u v (hfr.sharesEq m ▸ hv)
        ⟨sp, a, b, d, e, hq0, hq1, hfr.bitsExtF 0 _ _ ha, hfr.bitsExtF 1 _ _ hb, hd, he, hve⟩
      beaverUImp := fun hu =>
        let ⟨sp, u, v, hq0, hsh, hb, hoc⟩ := hs.beaverUImp hu
        ⟨sp, u, v, hq0, (hfr.sharesEq m).symm ▸ hsh, hfr.bitsExtF 0 _ _ hb,
          (hfr.outComEq m).symm ▸ hoc⟩
      beaverVImp := fun hv =>
        let ⟨sp, u, v, hq1, hsh, hb, hoc⟩ := hs.beaverVImp hv
        ⟨sp, u, v, hq1, (hfr.sharesEq m).symm ▸ hsh, hfr.bitsExtF 1 _ _ hb,
          (hfr.outComEq m).symm ▸ hoc⟩
      out0 := hfr.delivEq m ▸ hfr.sharesEq m ▸ hs.out0
      out1 := hfr.delivEq m ▸ hfr.sharesEq m ▸ hs.out1
      ab0 := fun hm hn => (hfr.abortEq m).symm ▸ hs.ab0 hm hn
      ab1 := fun hm hn => (hfr.abortEq m).symm ▸ hs.ab1 hm hn }
  · exact hInv.openSound.mono hno (fun _ => rfl) hfr.bitsExtF (fun _ => OptExt.refl _)
      (fun ω => ⟨ω, hInv.eff_eq_of_bitsExt hfr.bitsExtF hfr.sharesEq ω⟩)

theorem bh_step_inr_inl {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (i : Fin 2) (x : HComMulInput) {sS : HComMulSimState} {sF : HComMulState}
    (hInv : BHInv (cap κ) κ C sS sF) : BHStepOk cap κ C (.inr (.inl (i, x))) sS sF :=
  let ⟨hstep, hsim⟩ := mkKernel_step_inr_inl cap κ C (bhEff (c := cap κ) (κ := κ)) i x sS sF
  ⟨hstep, fun _ hy => (PMF.mem_support_pure_iff _ _).mp (hsim ▸ hy) ▸ hInv⟩

theorem bh_step_sub0 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    (subQ : RoutedNetQ 2 HComAndInput HComAndBackdoor)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.sub 0 subQ))) sS sF := by
  have hno := bh_notMem h0 h1
  have hsub := splitHCom_sub0_inv hInv.hcom subQ
  have hsim := closeEval_sim_sub0 cap κ C subQ sS sF hInv.capF_eq
  have hstep := mkKernel_step_sub0 (eff := bhEff (c := cap κ) (κ := κ)) subQ hInv.hcom
    fun hS' hF' hf ω =>
      bhEff_eq_of_same_fields (sS := sS) (sS' := { sS with hcom := hS' })
        (sF := sF) (sF' := { sF with hcomAnd := hF' })
        rfl rfl rfl rfl rfl rfl (hf.honestBitsF 0 h0) (hf.honestBitsF 1 h1) (fun _ => rfl) ω
  refine ⟨hstep, fun y hy => ?_⟩
  cases hr : simSub0Pure (cap κ) C subQ sS.hcom sF.hcomAnd with
  | mk resp st =>
    cases st with
    | mk hS' hF' =>
      rw [hr] at hsub hsim
      obtain ⟨hhcom', hfr⟩ := hsub
      cases (PMF.mem_support_pure_iff _ _).mp (hsim ▸ hy)
      exact ⟨hInv.corrupt, hhcom', hInv.ot.of_same rfl rfl rfl rfl rfl,
        fun m => (hInv.sess m).of_same_bits rfl rfl rfl rfl (fun i => hfr.honestBitsS i (hno i))
          hfr.bitsExtF,
        hInv.openSound.mono hno (fun i => hfr.honestOpenS i (hno i)) hfr.bitsExtF hfr.bitsExtS
          (fun ω => ⟨ω, bhEff_eq_of_same_fields (sS := sS) (sS' := { sS with hcom := _ })
            (sF := sF) (sF' := { sF with hcomAnd := _ })
            rfl rfl rfl rfl rfl rfl (hfr.honestBitsF 0 h0) (hfr.honestBitsF 1 h1)
            (fun _ => rfl) ω⟩),
        hInv.openTag.of_same (hfr.honestOpenS 0 h0) (hfr.honestOpenS 1 h1) rfl rfl rfl rfl⟩

private theorem bhOTInv_back {c κ : ℕ} {sS : HComMulSimState} (hot : BHOTInv c κ sS)
    (bq : SubSessionBackdoor MulOTSID OTBackdoor) :
    BHOTInv c κ { sS with ot := (multiOTStepBack bq sS.ot).2 } := by
  rcases bq with ⟨sid, cmd⟩
  have hsame s : ((multiOTStepBack ⟨sid, cmd⟩ sS.ot).2 s).msgLen = (sS.ot s).msgLen ∧
      ((multiOTStepBack ⟨sid, cmd⟩ sS.ot).2 s).ot.senderMsgs = (sS.ot s).ot.senderMsgs ∧
      ((multiOTStepBack ⟨sid, cmd⟩ sS.ot).2 s).ot.receiverChoice = (sS.ot s).ot.receiverChoice := by
    dsimp only [multiOTStepBack, fotFixedLenBackdoor]
    cases cmd <;> dsimp only <;> (try split_ifs) <;> by_cases hs : s = sid <;> simp [hs]
  refine ⟨fun s => (hsame s).1.trans (hot.len s),
    fun s ms hm => hot.msgLen s ms ((hsame s).2.1 ▸ hm),
    fun sp m j hm => hot.send sp m j ((hsame ⟨sp, m, j⟩).2.1 ▸ hm),
    fun sp m j hm => hot.recv sp m j ((hsame ⟨sp, m, j⟩).2.2 ▸ hm), fun s hd => ?_⟩
  rw [(hsame s).2.1, (hsame s).2.2]
  dsimp only [multiOTStepBack, fotFixedLenBackdoor] at hd
  cases cmd with
  | query => by_cases hs : s = sid <;> simp_all [hot.deliv]
  | deliver =>
    dsimp only at hd
    split_ifs at hd with hc
    · by_cases hs : s = sid
      · subst hs
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        exact ⟨hc.1.1, hc.1.2⟩
      · exact hot.deliv s (by rwa [Function.update_of_ne hs] at hd)
    · exact hot.deliv s (by rwa [Function.update_eq_self] at hd)
  | abort =>
    dsimp only at hd
    split_ifs at hd <;> by_cases hs : s = sid <;> simp_all [hot.deliv]

theorem bh_step_sub1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    (subQ : RoutedNetQ 2 (SubSessionInput MulOTSID (OTInput (List Bool)))
      (SubSessionBackdoor MulOTSID OTBackdoor))
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF) :
    BHStepOk cap κ C (.inr (.inr (.sub 1 subQ))) sS sF := by
  rcases subQ with ⟨i, x⟩ | bq
  · have hi := bh_notMem h0 h1 i
    refine bhStepOk_det (r := .inr (.inr ⟨1, .inl none⟩)) (sS' := sS) (sF' := sF) ?_
      (fun ω => ?_) hInv
    · rw [closeEval_sim_sub1 cap κ C (.inl (i, x))]
      simp only [hComMulSimSub1, hi, ↓reduceIte]
      exact simEval_pure _ _ _
    · rw [hComMulReal_handle_sub1 cap κ C (.inl (i, x))]
      dsimp only [mkRealState, routedPure, routeNet]
      simp only [hi, ↓reduceIte]
      exact Machine.closeEval_pure _
  · let res := multiOTStepBack bq sS.ot
    refine bhStepOk_det (r := .inr (.inr ⟨1, .inr res.1⟩))
      (sS' := { sS with ot := res.2 }) (sF' := sF) ?_ (fun ω => ?_)
      ⟨hInv.corrupt, hInv.hcom, bhOTInv_back hInv.ot bq,
        fun m => (hInv.sess m).of_same_bits rfl rfl rfl rfl (fun _ => rfl) (fun _ => OptExt.refl _),
        hInv.openSound, hInv.openTag.of_same rfl rfl rfl rfl rfl rfl⟩
    · rw [closeEval_sim_sub1 cap κ C (.inr bq)]
      rcases bq with ⟨⟨sp, m, j⟩, _ | _ | _⟩
      · exact simEval_pure _ _ _
      · dsimp only [hComMulSimSub1]
        simp only [h1, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact simEval_pure _ _ _
      · exact simEval_pure _ _ _
    · rw [hComMulReal_handle_sub1 cap κ C (.inr bq)]
      dsimp only [mkRealState]
      rw [splitOT_backdoor]
      exact Machine.closeEval_pure _

/-! ### Shared `computeMul` and Beaver-share algebraic helpers (used by `commitU` and `commitV`) -/

/-- Ideal state after setting `shares := some (u, v)` at session `mId`. -/
private def bhSetShares (sF : HComMulState) (mId : ℕ) (u v : Bool) : HComMulState :=
  sF.setMul mId { sF.mulSlots mId with shares := some (u, v) }

private theorem bh_xorRange_of_zero {κ : ℕ} (g : ℕ → Bool) (raw : Fin (mulCheckReps κ) → Bool)
    (target : Bool) (h0 : g 0 = (target ^^ xorOther (bhIdx0 κ) raw))
    (hne : ∀ k (hk : k < mulCheckReps κ), k ≠ 0 → g k = raw ⟨k, hk⟩) :
    xorRange g (mulCheckReps κ) = target := by
  let f : Fin (mulCheckReps κ) → Bool := fun j => g j.val
  have hcongr : xorRange g (mulCheckReps κ) =
      xorRange (fun k => if hk : k < mulCheckReps κ then f ⟨k, hk⟩ else false) (mulCheckReps κ) :=
    xorRange_congr fun k hk => by simp [f, hk]
  have hf0 : f (bhIdx0 κ) = (target ^^ xorOther (bhIdx0 κ) raw) := h0
  have hoth : xorOther (bhIdx0 κ) f = xorOther (bhIdx0 κ) raw :=
    xorRange_congr fun k _ => by split_ifs with h <;> first | rfl | exact hne k h.1 h.2
  rw [hcongr, xorRange_eq_xor_xorOther (bhIdx0 κ) f, hf0, hoth]
  cases target <;> cases xorOther (bhIdx0 κ) raw <;> rfl

theorem bh_xor_u0_of_shares {c κ mId : ℕ} (hm : mId < c) {sS : HComMulSimState}
    {sF : HComMulState} {uI vI d e : Bool}
    (hsh : (sF.mulSlots mId).shares = some (uI, vI))
    (hd : sS.hyb.p0.beaverD mId = some d) (he : sS.hyb.p1.beaverE mId = some e)
    (ω : BHCoinSpace c κ) :
    xorRange (bhEffU0 sS sF ω mId) (mulCheckReps κ) =
      ((uI ^^ (d && e)) ^^ (e && bhEffR sS sF ω mId)) :=
  bh_xorRange_of_zero _ (ω ⟨mId, hm⟩).u0 _
    (by simp [bhEffU0, hm, hsh, hd, he, Nat.succ_pos κ, mulCheckReps])
    (fun k hk hne => by simp [bhEffU0, hm, hk, hne])

theorem bh_xor_c_of_beaverE {c κ mId : ℕ} (hm : mId < c) {sS : HComMulSimState}
    {sF : HComMulState} {sp : MulSpec} {b e : Bool}
    (hq1 : sS.hyb.p1.req mId = some sp) (he : sS.hyb.p1.beaverE mId = some e)
    (hb : (sF.hcomAnd.hcom.bank 1).bits sp.idB = some b) (ω : BHCoinSpace c κ) :
    xorRange (bhEffC sS sF ω mId) (mulCheckReps κ) = (e ^^ b) :=
  bh_xorRange_of_zero _ (ω ⟨mId, hm⟩).choice _
    (by simp [bhEffC, hm, hq1, he, hb, Nat.succ_pos κ, mulCheckReps])
    (fun k hk hne => by simp [bhEffC, hm, hk, hne])

private theorem bh_eff_setShares_eq_set_u0 {c κ mId : ℕ} (hm : mId < c) {sS : HComMulSimState}
    {sF : HComMulState} {d e uI vI : Bool}
    (hnone : (sF.mulSlots mId).shares = none)
    (hd : sS.hyb.p0.beaverD mId = some d) (he : sS.hyb.p1.beaverE mId = some e)
    (ω : BHCoinSpace c κ) :
    bhEff sS (bhSetShares sF mId uI vI) ω =
      bhEff sS sF ((bhLensU0 ⟨mId, hm⟩ (bhIdx0 κ)).set ω
        (((uI ^^ (d && e)) ^^ (e && bhEffR sS sF ω mId)) ^^
          xorOther (bhIdx0 κ) (ω ⟨mId, hm⟩).u0)) := by
  set x := ((uI ^^ (d && e)) ^^ (e && bhEffR sS sF ω mId)) ^^
    xorOther (bhIdx0 κ) (ω ⟨mId, hm⟩).u0
  set ω' := (bhLensU0 ⟨mId, hm⟩ (bhIdx0 κ)).set ω x
  have hf := bhLensU0_set_other ⟨mId, hm⟩ (bhIdx0 κ) ω x
  have hr : bhEffR sS (bhSetShares sF mId uI vI) ω = bhEffR sS sF ω' := by
    funext m'
    by_cases hm' : m' < c
    · simp [bhEffR, bhSetShares, HComMulState.setMul, hm', ω', (hf ⟨m', hm'⟩).1]
    · simp [bhEffR, hm']
  have hc : bhEffC sS (bhSetShares sF mId uI vI) ω = bhEffC sS sF ω' := by
    funext m' j'
    by_cases hm' : m' < c
    · simp [bhEffC, bhSetShares, HComMulState.setMul, hm', ω', (hf ⟨m', hm'⟩).2.1]
    · simp [bhEffC, hm']
  have hu0 : bhEffU0 sS (bhSetShares sF mId uI vI) ω = bhEffU0 sS sF ω' := by
    funext m' j'
    dsimp only [bhEffU0]
    split_ifs with hm' hj' hj0 <;> try rfl
    · have hR' : bhEffR sS sF ω' m' = bhEffR sS sF ω m' := by
        simp [bhEffR, hm', ω', (hf ⟨m', hm'⟩).1]
      rw [congrFun hr m', hR']
      by_cases hme : m' = mId
      · subst hme
        subst hj0
        simp [bhSetShares, HComMulState.setMul, hd, he, hnone, ω', bhLensU0_set_u0, bhIdx0, x]
      · simp [bhSetShares, HComMulState.setMul, hme, ω', bhLensU0_set_u0,
          show (⟨m', hm'⟩ : Fin c) ≠ ⟨mId, hm⟩ from fun h => hme (congrArg Fin.val h)]
    · by_cases hme : m' = mId
      · simp [hme, ω', bhLensU0_set_u0,
          show (⟨j', hj'⟩ : Fin (mulCheckReps κ)) ≠ bhIdx0 κ from fun h => hj0 (congrArg Fin.val h)]
      · simp [ω', bhLensU0_set_u0,
          show (⟨m', hm'⟩ : Fin c) ≠ ⟨mId, hm⟩ from fun h => hme (congrArg Fin.val h)]
  exact bhEff_eq_of_base hr hc hu0 rfl rfl (fun m' => (hf m').2.2.1.symm)
    (fun m' => (hf m').2.2.2.1.symm) (fun m' => (hf m').2.2.2.2.1.symm)
    (fun m' => (hf m').2.2.2.2.2.symm)

/-- Exposing `u0[0]` when `computeMul` samples a fresh uniform share `uI` (shared by `commitU` and
`commitV`). -/
private theorem bh_computeMul_expose {c κ mId : ℕ} {β : Type} (hm : mId < c)
    {sS : HComMulSimState} {sF : HComMulState} {a b d e : Bool}
    (hnone : (sF.mulSlots mId).shares = none)
    (hd : sS.hyb.p0.beaverD mId = some d) (he : sS.hyb.p1.beaverE mId = some e)
    (g : Bool → MulEff → PMF β) :
    (PMF.uniformOfFintype (BHCoinSpace c κ)).bind (fun ω =>
        g ((xorRange (bhEffU0 sS sF ω mId) (mulCheckReps κ) ^^ (e && bhEffR sS sF ω mId)) ^^
            (d && e))
          (bhEff sS sF ω)) =
      unifBool.eval.bind (fun uI =>
        (PMF.uniformOfFintype (BHCoinSpace c κ)).bind fun ω =>
          g uI (bhEff sS (bhSetShares sF mId uI (uI ^^ (a && b))) ω)) := by
  let L := bhLensU0 (c := c) (κ := κ) ⟨mId, hm⟩ (bhIdx0 κ)
  let mask : BHCoinSpace c κ → Bool := fun ω =>
    (xorOther (bhIdx0 κ) (ω ⟨mId, hm⟩).u0 ^^ (e && bhEffR sS sF ω mId)) ^^ (d && e)
  refine (congrArg (PMF.bind _) (funext fun ω => ?_)).trans
    (uniform_expose_xor_unifBool L mask (fun ω z => by
        simp [mask, L, bhEffR, hm, (bhLensU0_set_other ..).1, bhLensU0_set_u0,
          xorOther_update_self])
      (fun uI ω => g uI (bhEff sS (bhSetShares sF mId uI (uI ^^ (a && b))) ω)) (fun uI ω z => by
        rw [bh_eff_setShares_eq_set_u0 hm hnone hd he (L.set ω z),
          bh_eff_setShares_eq_set_u0 hm hnone hd he ω]
        congr 1
        simp [bhEffR, hm, L, (bhLensU0_set_other ..).1, bhLensU0_set_u0, xorOther_update_self]))
  have hx : xorRange (bhEffU0 sS sF ω mId) (mulCheckReps κ) =
      (L.get ω ^^ xorOther (bhIdx0 κ) (ω ⟨mId, hm⟩).u0) :=
    (xorRange_congr fun k hk => by simp [bhEffU0, hm, hk, hnone]).trans
      (xorRange_eq_xor_xorOther (bhIdx0 κ) (ω ⟨mId, hm⟩).u0)
  rw [hx, bh_eff_setShares_eq_set_u0 hm hnone hd he ω]
  congr 1
  · dsimp only [mask]
    cases L.get ω <;> cases xorOther (bhIdx0 κ) (ω ⟨mId, hm⟩).u0 <;>
      cases (e && bhEffR sS sF ω mId) <;> cases (d && e) <;> rfl
  · convert rfl using 2
    rw [show ((((L.get ω ^^ mask ω) ^^ (d && e)) ^^ (e && bhEffR sS sF ω mId)) ^^
        xorOther (bhIdx0 κ) (ω ⟨mId, hm⟩).u0) = L.get ω by
      dsimp only [mask]
      cases L.get ω <;> cases xorOther (bhIdx0 κ) (ω ⟨mId, hm⟩).u0 <;>
        cases (e && bhEffR sS sF ω mId) <;> cases (d && e) <;> rfl, L.set_get ω]

private theorem BHInv.setShares {c κ mId : ℕ} {C : Finset (Fin 2)} {sS : HComMulSimState}
    {sF : HComMulState} (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    (h : BHInv c κ C sS sF) (hm : mId < c) {sp : MulSpec} {a b d e : Bool}
    (hnone : (sF.mulSlots mId).shares = none)
    (hq0 : sS.hyb.p0.req mId = some sp) (hq1 : sS.hyb.p1.req mId = some sp)
    (ha : (sF.hcomAnd.hcom.bank 0).bits sp.idA = some a)
    (hb : (sF.hcomAnd.hcom.bank 1).bits sp.idB = some b)
    (hd : sS.hyb.p0.beaverD mId = some d) (he : sS.hyb.p1.beaverE mId = some e)
    (uI : Bool) : BHInv c κ C sS (bhSetShares sF mId uI (uI ^^ (a && b))) := by
  refine ⟨h.corrupt, h.hcom, h.ot, fun m => ?_,
    h.openSound.mono (bh_notMem h0 h1) (fun _ => rfl) (fun _ => OptExt.refl _)
      (fun _ => OptExt.refl _) (fun ω => ⟨_, bh_eff_setShares_eq_set_u0 hm hnone hd he ω⟩),
    h.openTag⟩
  by_cases hme : m = mId
  · subst hme
    have hs := h.sess m
    exact { hs with
      reqInB := fun i s' hq => hs.reqInB i s' (by simpa [bhSetShares, HComMulState.setMul] using hq)
      p0ReqSub := fun s' hq => by simpa [bhSetShares, HComMulState.setMul] using hs.p0ReqSub s' hq
      p1ReqSub := fun s' hq => by simpa [bhSetShares, HComMulState.setMul] using hs.p1ReqSub s' hq
      sharesImp := fun u v hv => by
        simp only [bhSetShares, HComMulState.setMul, Function.update_self,
          Option.some.injEq, Prod.mk.injEq] at hv
        rcases hv with ⟨rfl, rfl⟩
        exact ⟨sp, a, b, d, e, hq0, hq1, ha, hb, hd, he, rfl⟩
      beaverUImp := fun hu =>
        let ⟨_, _, _, _, hsh, _⟩ := hs.beaverUImp hu
        absurd (hsh.symm.trans hnone) (by simp)
      beaverVImp := fun hv =>
        let ⟨_, _, _, _, hsh, _⟩ := hs.beaverVImp hv
        absurd (hsh.symm.trans hnone) (by simp)
      out0 := by simp [bhSetShares, HComMulState.setMul, hs.out0.1]
      out1 := by simp [bhSetShares, HComMulState.setMul, hs.out1.1]
      ab0 := fun hm' hn => by simpa [bhSetShares, HComMulState.setMul] using hs.ab0 hm' hn
      ab1 := fun hm' hn => by simpa [bhSetShares, HComMulState.setMul] using hs.ab1 hm' hn }
  · exact (h.sess m).of_same_bits rfl rfl rfl
      (by simp [bhSetShares, HComMulState.setMul, hme]) (fun _ => rfl) (fun _ => OptExt.refl _)

/-- Pure ideal state after a successful `commitMulOut mId i` writing `b` to `idOut`. -/
@[expose] def bhCommitOutF (sF : HComMulState) (mId : ℕ) (i : Fin 2) (idOut : ℕ) (b : Bool) :
    HComMulState :=
  (sF.setMul mId { sF.mulSlots mId with
    outCommitted := Function.update (sF.mulSlots mId).outCommitted i true }).setBankBit i idOut b

theorem bhCommitOutF_shares (sF : HComMulState) (mId : ℕ) (i : Fin 2) (idOut : ℕ) (b : Bool)
    (m : ℕ) : ((bhCommitOutF sF mId i idOut b).mulSlots m).shares = (sF.mulSlots m).shares := by
  by_cases h : m = mId <;> simp [bhCommitOutF, HComMulState.setBankBit, HComMulState.setMul, h]
theorem bhCommitOutF_req (sF : HComMulState) (mId : ℕ) (i : Fin 2) (idOut : ℕ) (b : Bool)
    (m : ℕ) : ((bhCommitOutF sF mId i idOut b).mulSlots m).req = (sF.mulSlots m).req := by
  by_cases h : m = mId <;> simp [bhCommitOutF, HComMulState.setBankBit, HComMulState.setMul, h]
theorem bhCommitOutF_hcom (sF : HComMulState) (mId : ℕ) (i : Fin 2) (idOut : ℕ) (b : Bool) :
    (bhCommitOutF sF mId i idOut b).hcomAnd = sF.hcomAnd.setBit i idOut b := rfl

private theorem bh_mkP_setShares {c κ mId : ℕ} {sS : HComMulSimState} {sF : HComMulState}
    (hs : BHSessInv c κ sS sF mId) (hsh : (sF.mulSlots mId).shares = none)
    (u v : Bool) (ef : MulEff) :
    mkP0 κ sS.hyb.p0 (bhSetShares sF mId u v) ef = mkP0 κ sS.hyb.p0 sF ef ∧
    mkP1 κ sS.hyb.p1 (bhSetShares sF mId u v) ef = mkP1 κ sS.hyb.p1 sF ef := by
  have hbu := Option.not_isSome_iff_eq_none.mp fun h => by
    obtain ⟨_, _, _, _, hs', _⟩ := hs.beaverUImp h
    exact Option.some_ne_none _ (hs'.symm.trans hsh)
  have hbv := Option.not_isSome_iff_eq_none.mp fun h => by
    obtain ⟨_, _, _, _, hs', _⟩ := hs.beaverVImp h
    exact Option.some_ne_none _ (hs'.symm.trans hsh)
  have hos0 := Option.not_isSome_iff_eq_none.mp fun h => by simpa [hsh] using hs.out0.2 h
  have hos1 := Option.not_isSome_iff_eq_none.mp fun h => by simpa [hsh] using hs.out1.2 h
  refine ⟨?_, ?_⟩ <;>
    · simp only [mkP0, mkP1, bhSetShares, HComMulState.setMul, MulP0State.mk.injEq,
        MulP1State.mk.injEq, true_and, and_true]
      refine ⟨funext fun m => ?_, funext fun m => ?_, funext fun m => ?_⟩ <;>
        (by_cases h : m = mId <;> simp [h, hbu, hbv, hos0, hos1])

theorem bh_setBit_optExt {h : HComAndState} {i : Fin 2} {id : ℕ} (b : Bool)
    (hnone : (h.hcom.bank i).bits id = none) (q : Fin 2) :
    OptExt (h.hcom.bank q).bits ((h.setBit i id b).hcom.bank q).bits := by
  by_cases hq : q = i
  · subst hq
    simpa [HComAndState.setBit] using OptExt.update_of_none hnone b
  · simpa [HComAndState.setBit, hq] using OptExt.refl _

theorem bh_commit_optExt (h : HComAndState) (i : Fin 2) (id : ℕ) (b : Bool) (q : Fin 2) :
    OptExt (h.hcom.bank q).bits ((h.stepInput i (.commit id b)).2.hcom.bank q).bits := by
  rw [stepInput_commit_eq]
  split_ifs with hc
  · exact bh_setBit_optExt b (Option.isNone_iff_eq_none.mp (Bool.and_eq_true .. |>.mp hc).2) q
  · exact OptExt.refl _
theorem bh_commit_opened (h : HComAndState) (i : Fin 2) (id : ℕ) (b : Bool) (q : Fin 2) :
    ((h.stepInput i (.commit id b)).2.hcom.bank q).opened = (h.hcom.bank q).opened := by
  rw [stepInput_commit_eq]
  split_ifs
  · by_cases hq : q = i <;> simp [HComAndState.setBit, hq]
  · rfl
theorem bh_commitList_optExt (i : Fin 2) (slotFn : ℕ → ℕ) (bs : List Bool) :
    ∀ (n : ℕ) (h : HComAndState) (q : Fin 2),
      OptExt (h.hcom.bank q).bits ((commitListPure i slotFn bs n h).hcom.bank q).bits
  | 0, _, _ => OptExt.refl _
  | n + 1, h, q =>
    (bh_commitList_optExt i slotFn bs n h q).trans (bh_commit_optExt _ i _ _ q)

theorem bh_simEval_abort {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {sF : HComMulState}
    {mId : ℕ} (hm : mId < sF.cap) (i : Fin 2) (sS' : HComMulSimState) :
    simEval cap κ C simOutTag (qIdealBack (.abortMul mId i) >>= fun _ => pure (.ack, sS')) sF =
      PMF.pure (.inr (.inl .ack), (sS', bhAbortF sF mId i)) := by
  rw [simEval_qIdealBack_bind, bh_stepBackdoor_abortMul hm i, ProbComp.eval_pure, PMF.pure_bind,
    simEval_pure]
theorem bh_simEval_queryCommit {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} (i : Fin 2) (id : ℕ)
    (sF : HComMulState)
    (k : Option HComAndOutput → ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimState)) :
    simEval cap κ C simOutTag (qIdealHComBack (.hcom ⟨i, .queryCommit id⟩) >>= k) sF =
      simEval cap κ C simOutTag
        (k (sF.hcomAnd.stepBackdoor (.hcom ⟨i, .queryCommit id⟩)).1) sF := by
  rw [simEval_qIdealHComBack_bind, (hcomAnd_stepBackdoor_snd_query sF.hcomAnd).1 i id]
theorem bh_mulSpec_bounds {c : ℕ} {sp : MulSpec} (h : sp.inBounds c = true) :
    sp.idA < c ∧ sp.idB < c ∧ sp.idU < c ∧ sp.idV < c := by
  simp only [MulSpec.inBounds, decide_eq_true_eq] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem BHSessInv.of_commitOut {c κ m : ℕ} {sS : HComMulSimState} {sF : HComMulState}
    (hs : BHSessInv c κ sS sF m) (i : Fin 2) (idOut : ℕ) (b : Bool)
    (hnone : (sF.hcomAnd.hcom.bank i).bits idOut = none) :
    BHSessInv c κ sS (bhCommitOutF sF m i idOut b) m := by
  have h1 := hs.of_same_bits (sF' := sF.setBankBit i idOut b)
    rfl rfl rfl rfl (fun _ => rfl) (bh_setBit_optExt b hnone)
  have hoc : ∀ q : Fin 2, (sF.mulSlots m).outCommitted q = true →
      ((bhCommitOutF sF m i idOut b).mulSlots m).outCommitted q = true := fun q hq => by
    by_cases h : q = i <;> simp [bhCommitOutF, HComMulState.setBankBit, HComMulState.setMul, h, hq]
  have hreq := bhCommitOutF_req sF m i idOut b m
  have hsh := bhCommitOutF_shares sF m i idOut b m
  have hda : ((bhCommitOutF sF m i idOut b).mulSlots m).delivered = (sF.mulSlots m).delivered ∧
      ((bhCommitOutF sF m i idOut b).mulSlots m).aborted = (sF.mulSlots m).aborted := by
    simp [bhCommitOutF, HComMulState.setBankBit, HComMulState.setMul]
  exact { h1 with
    reqInB := fun q s' h => h1.reqInB q s' (hreq ▸ h)
    p0ReqSub := fun s' h => hreq.symm ▸ h1.p0ReqSub s' h
    p1ReqSub := fun s' h => hreq.symm ▸ h1.p1ReqSub s' h
    sharesImp := fun u v h => h1.sharesImp u v (hsh ▸ h)
    beaverUImp := fun h =>
      let ⟨sp, u, v, hq, hs', hb, ho⟩ := h1.beaverUImp h
      ⟨sp, u, v, hq, hsh.symm ▸ hs', hb, hoc 0 ho⟩
    beaverVImp := fun h =>
      let ⟨sp, u, v, hq, hs', hb, ho⟩ := h1.beaverVImp h
      ⟨sp, u, v, hq, hsh.symm ▸ hs', hb, hoc 1 ho⟩
    out0 := hda.1.symm ▸ hsh.symm ▸ h1.out0
    out1 := hda.1.symm ▸ hsh.symm ▸ h1.out1
    ab0 := fun hm' hn => hda.2.symm ▸ h1.ab0 hm' hn
    ab1 := fun hm' hn => hda.2.symm ▸ h1.ab1 hm' hn }

theorem bh_queryOpen_cases (h : HComAndState) (i : Fin 2) (ids : List ℕ) :
    (h.stepInput i (.queryOpen ids)).1 = none ∨ (h.stepInput i (.queryOpen ids)).1 = some .aborted ∨
    ∃ v, (h.stepInput i (.queryOpen ids)).1 = some (.openedLin ids v) := by
  dsimp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver]
  split_ifs
  · cases (h.hcom.bank (1 - i)).opened ids with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr ⟨v, rfl⟩)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
theorem bh_realOuter_queryOpen_aux {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {hS hF : HComAndState} {i : Fin 2} (hi : i ∉ C)
    (hInvH : SplitHComInv (cap κ) (cap κ + cap κ * mulSlotStride κ) C hS hF)
    {ids : List ℕ} (hnu : ids.all (· < cap κ) = false) (aux : Fin 2 → ℕ → Bool)
    (ot : MulOTSID → FixedLenOTState)
    (k : Option HComAndOutput → ProbOracleComp MulPartySpec (MulNetR × HComMulHybridState)) :
    realOuterEval cap κ C (qHComAnd i (.queryOpen ids) >>= k)
        (splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C hS hF aux, ot) =
      realOuterEval cap κ C (k (hS.stepInput i (.queryOpen ids)).1)
        (splitHCom (cap κ) (cap κ + cap κ * mulSlotStride κ) C hS hF aux, ot) := by
  rw [realOuterEval_bind_of_pure (runFrom_eager_qHComAnd hi _ _)]
  dsimp only
  rw [(hcomAnd_stepInput_snd_query i _).2.1, splitHCom_queryOpen_aux hInvH aux i hnu]

/-- Shared `computeMul` + `commitMulOut` step driver for `bh_step_commitU` and `bh_step_commitV`,
handling both already-sampled (`some`) and freshly-exposed (`none`) ideal shares. -/
theorem bhStepOk_commitOut {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : MulNetQ}
    {sS sS' : HComMulSimState} {sF : HComMulState} {mId : ℕ} {sp : MulSpec} {a b d e : Bool}
    (i : Fin 2) (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (hInv : BHInv (cap κ) κ C sS sF)
    (hm : mId < cap κ) (hq0 : sS.hyb.p0.req mId = some sp) (hq1 : sS.hyb.p1.req mId = some sp)
    (ha : (sF.hcomAnd.hcom.bank 0).bits sp.idA = some a)
    (hb : (sF.hcomAnd.hcom.bank 1).bits sp.idB = some b)
    (hbd : sS.hyb.p0.beaverD mId = some d) (hbe : sS.hyb.p1.beaverE mId = some e)
    (hnone : (sF.hcomAnd.hcom.bank i).bits (if i = 0 then sp.idU else sp.idV) = none)
    {net : ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimState)}
    (hq : ((hComMulSim cap κ C).handle (.inr (.outer q))).run sS = simOutTag <$> net)
    (hsim : simEval cap κ C simOutTag net sF = simEval cap κ C simOutTag
      (do let _ ← qIdealBack (.computeMul mId false)
          let _ ← qIdealBack (.commitMulOut mId i)
          pure (.ack, sS')) sF)
    (g : Bool → MulEff → PMF (RoutedNetR HComMulOutput HComMulCompNetR × HComMulRealState))
    (hreal : ∀ ω : BHCoinSpace (cap κ) κ,
      realOuterEval cap κ C (hComMulNetHandle (cap κ) κ C q
        (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).1)
        (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).2 =
        g ((xorRange (bhEffU0 sS sF ω mId) (mulCheckReps κ) ^^
            (e && bhEffR sS sF ω mId)) ^^ (d && e)) (bhEff sS sF ω))
    (hstep : ∀ (sF1 : HComMulState) (uI vI : Bool),
      BHInv (cap κ) κ C sS sF1 → sF1.hcomAnd = sF.hcomAnd →
      (sF1.mulSlots mId).shares = some (uI, vI) → vI = (uI ^^ (a && b)) →
      (∀ ef, mkP0 κ sS.hyb.p0 sF1 ef = mkP0 κ sS.hyb.p0 sF ef ∧
        mkP1 κ sS.hyb.p1 sF1 ef = mkP1 κ sS.hyb.p1 sF ef) →
      let sF' := bhCommitOutF sF1 mId i (if i = 0 then sp.idU else sp.idV)
        (if i = 0 then uI else vI)
      (∀ ω : BHCoinSpace (cap κ) κ, g uI (bhEff sS sF1 ω) =
        PMF.pure (.inr (.inl .ack), mkRealState (cap κ) κ C sS' sF' (bhEff sS' sF' ω))) ∧
      BHInv (cap κ) κ C sS' sF') :
    BHStepOk cap κ C (.inr (.inr (.outer q))) sS sF := by
  have hmF : mId < sF.cap := hInv.capF_eq.symm ▸ hm
  have hqF0 := (hInv.sess mId).p0ReqSub sp hq0
  have hqF1 := (hInv.sess mId).p1ReqSub sp hq1
  cases hsh : (sF.mulSlots mId).shares with
  | some uv =>
    rcases uv with ⟨uI, vI⟩
    obtain ⟨_, _, _, _, _, hq02, _, ha2, hb2, _, _, hvRel⟩ := (hInv.sess mId).sharesImp uI vI hsh
    cases Option.some.inj (hq02.symm.trans hq0)
    cases Option.some.inj (ha2.symm.trans ha)
    cases Option.some.inj (hb2.symm.trans hb)
    have ⟨hgEq, hInv'⟩ := hstep sF uI vI hInv rfl hsh hvRel (fun _ => ⟨rfl, rfl⟩)
    refine bh_outer_det (r := .ack) hq ?_ (fun ω => ?_) hInv'
    · rw [hsim, simEval_qIdealBack_bind]
      simp only [HComMulState.stepBackdoor, hmF, hsh, Option.isNone_some, Bool.false_eq_true,
        ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind, simEval_qIdealBack_bind, hqF0, hnone,
        simEval_pure, bhCommitOutF]
    · rw [hreal ω, bh_xor_u0_of_shares hm hsh hbd hbe ω, show ((((uI ^^ (d && e)) ^^
        (e && bhEffR sS sF ω mId)) ^^ (e && bhEffR sS sF ω mId)) ^^ (d && e)) = uI by
          cases uI <;> cases d <;> cases e <;> cases bhEffR sS sF ω mId <;> rfl]
      exact hgEq ω
  | none =>
    have hCemp : sF.corrupt = ∅ := hInv.corrupt.trans (bh_corrupt_empty h0 h1)
    have hU := fun uI => hstep (bhSetShares sF mId uI (uI ^^ (a && b))) uI (uI ^^ (a && b))
      (hInv.setShares h0 h1 hm hsh hq0 hq1 ha hb hbd hbe uI) rfl
      (by simp [bhSetShares, HComMulState.setMul]) rfl
      (bh_mkP_setShares (hInv.sess mId) hsh uI (uI ^^ (a && b)))
    refine bhStepOk_bind unifBool.eval (fun _ => .inr (.inl .ack)) (fun _ => sS')
      (fun uI => bhCommitOutF (bhSetShares sF mId uI (uI ^^ (a && b)))
        mId i (if i = 0 then sp.idU else sp.idV) (if i = 0 then uI else uI ^^ (a && b)))
      ?_ ?_ (fun uI _ => (hU uI).2)
    · rw [closeEval_sim_outer _ _ _ _ _ _ hq, hsim, simEval_qIdealBack_bind]
      simp only [HComMulState.stepBackdoor, hmF, hsh, Option.isNone_none, hqF0, hqF1, ha, hb,
        hCemp, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
      refine congrArg (PMF.bind unifBool.eval) (funext fun uI => ?_)
      have hmF' : mId < (sF.hcomAnd.hcom.bank 0).cap := hmF
      simp only [simEval_qIdealBack_bind, HComMulState.stepBackdoor, HComMulState.setMul,
        HComMulState.cap, hmF', Function.update_self, hqF0, hnone, ↓reduceIte, ProbComp.eval_pure,
        PMF.pure_bind, simEval_pure, bhCommitOutF, bhSetShares]
    · rw [show (fun ω => Machine.closeEval (((hComMulRealEager cap κ C).handle
            (.inr (.inr (.outer q)))).run (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)))) =
          fun ω => g ((xorRange (bhEffU0 sS sF ω mId) (mulCheckReps κ) ^^
            (e && bhEffR sS sF ω mId)) ^^ (d && e)) (bhEff sS sF ω) from
        funext fun ω => (closeEval_real_outer ..).trans (hreal ω)]
      refine (bh_computeMul_expose (κ := κ) (a := a) (b := b) hm hsh hbd hbe g).trans ?_
      exact congrArg (PMF.bind unifBool.eval) (funext fun uI =>
        congrArg (PMF.bind (PMF.uniformOfFintype _)) (funext fun ω => (hU uI).1 ω))

/-- Ideal state after `deliverMul mId i` succeeds. -/
@[expose] def bhDeliverF (sF : HComMulState) (mId : ℕ) (i : Fin 2) : HComMulState :=
  sF.setMul mId { sF.mulSlots mId with
    delivered := Function.update (sF.mulSlots mId).delivered i true }
/-- Simulator state after honest party `i` records its delivered output share at `mId`. -/
@[expose] def bhDeliverS (sS : HComMulSimState) (mId : ℕ) (i : Fin 2) (outVal : Bool) :
    HComMulSimState :=
  { sS with
    hyb :=
      { p0 := { sS.hyb.p0 with
          outShare := if i = 0 then Function.update sS.hyb.p0.outShare mId (some outVal)
            else sS.hyb.p0.outShare }
        p1 := { sS.hyb.p1 with
          outShare := if i = 1 then Function.update sS.hyb.p1.outShare mId (some outVal)
            else sS.hyb.p1.outShare } } }

/-- `mkP0` and `mkP1` agree before and after `bhDeliverF`, updating only the delivered party's
`outShare` at `mId`. -/
theorem bh_mkP_deliverF {κ mId : ℕ} {sS : HComMulSimState} {sF : HComMulState}
    {uI vI : Bool} (i : Fin 2) (hsh : (sF.mulSlots mId).shares = some (uI, vI))
    (outVal : Bool) (ef : MulEff) :
    (HComMulHybridState.mk
      (if i = 0 then { mkP0 κ sS.hyb.p0 sF ef with
        outShare := Function.update (mkP0 κ sS.hyb.p0 sF ef).outShare mId (some uI) }
        else mkP0 κ sS.hyb.p0 sF ef)
      (if i = 0 then mkP1 κ sS.hyb.p1 sF ef
        else { mkP1 κ sS.hyb.p1 sF ef with
          outShare := Function.update (mkP1 κ sS.hyb.p1 sF ef).outShare mId (some vI) })) =
    HComMulHybridState.mk
      (mkP0 κ (bhDeliverS sS mId i outVal).hyb.p0 (bhDeliverF sF mId i) ef)
      (mkP1 κ (bhDeliverS sS mId i outVal).hyb.p1 (bhDeliverF sF mId i) ef) := by
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
    · simp only [bhDeliverS, bhDeliverF, HComMulState.setMul, mkP0, mkP1,
        HComMulHybridState.mk.injEq, MulP0State.mk.injEq, MulP1State.mk.injEq,
        Fin.reduceEq, ↓reduceIte, true_and, and_true]
      refine ⟨⟨funext fun m => ?_, funext fun m => ?_, funext fun m => ?_⟩,
        ⟨funext fun m => ?_, funext fun m => ?_, funext fun m => ?_⟩⟩ <;>
        (by_cases h : m = mId <;> simp [h, hsh])

private theorem bh_deliver_eff {c κ mId : ℕ} {sS : HComMulSimState} {sF : HComMulState}
    (i : Fin 2) (outVal : Bool) (ω : BHCoinSpace c κ) :
    bhEff (bhDeliverS sS mId i outVal) (bhDeliverF sF mId i) ω = bhEff sS sF ω :=
  bhEff_eq_of_same_fields (sF := sF) (sF' := bhDeliverF sF mId i)
    rfl rfl rfl rfl rfl rfl rfl rfl
    (fun m => by by_cases h : m = mId <;> simp [bhDeliverF, HComMulState.setMul, h]) ω

/-- Shared `finish0` / `finish1` step driver preserving `bhEff`, `BHInv`, and `KernelStepEq`. -/
theorem bhStepOk_finish {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : MulNetQ}
    (i : Fin 2) (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (mId : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : BHInv (cap κ) κ C sS sF)
    {uI vI : Bool} (hsh : (sF.mulSlots mId).shares = some (uI, vI)) (outVal : Bool)
    {net : ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimState)}
    (hq : ((hComMulSim cap κ C).handle (.inr (.outer q))).run sS = simOutTag <$> net)
    (hsim : simEval cap κ C simOutTag net sF =
      PMF.pure (.inr (.inl .ack), (bhDeliverS sS mId i outVal, bhDeliverF sF mId i)))
    (hreal : ∀ ω : BHCoinSpace (cap κ) κ,
      realOuterEval cap κ C (hComMulNetHandle (cap κ) κ C q
        (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).1)
        (mkRealState (cap κ) κ C sS sF (bhEff sS sF ω)).2 =
        PMF.pure (.inr (.inl .ack),
          mkRealState (cap κ) κ C (bhDeliverS sS mId i outVal) (bhDeliverF sF mId i)
            (bhEff sS sF ω))) :
    BHStepOk cap κ C (.inr (.inr (.outer q))) sS sF := by
  have hshF : ∀ m, ((bhDeliverF sF mId i).mulSlots m).shares = (sF.mulSlots m).shares :=
    fun m => by by_cases h : m = mId <;> simp [bhDeliverF, HComMulState.setMul, h]
  have heff := bh_deliver_eff (c := cap κ) (κ := κ) (sS := sS) (sF := sF) (mId := mId) i outVal
  refine bh_outer_det hq hsim (fun ω => by rw [hreal ω, heff ω])
    ⟨hInv.corrupt, hInv.hcom, hInv.ot.of_same rfl rfl rfl rfl rfl, fun m => ?_,
      hInv.openSound.mono (bh_notMem h0 h1) (fun _ => rfl) (fun _ => OptExt.refl _)
        (fun _ => OptExt.refl _) (fun ω => ⟨ω, heff ω⟩),
      hInv.openTag.of_same rfl rfl rfl rfl rfl rfl⟩
  refine (hInv.sess m).of_core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by by_cases hme : m = mId <;> simp [bhDeliverF, HComMulState.setMul, hme]) (hshF m)
    (by by_cases hme : m = mId <;> simp [bhDeliverF, HComMulState.setMul, hme])
    (fun _ => OptExt.refl _) (fun _ => ⟨rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩)
    (fun _ => ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩)
    (hInv.sess m).sessOkImp (hInv.sess m).check2OkImp ?_ ?_ ?_ ?_
  · by_cases hi : i = 0
    · subst hi
      by_cases hme : m = mId
      · subst hme
        exact ⟨by simp [bhDeliverS, bhDeliverF, HComMulState.setMul],
          fun _ => by simp [bhDeliverF, HComMulState.setMul, hsh]⟩
      · simpa [bhDeliverS, bhDeliverF, HComMulState.setMul, hme] using (hInv.sess m).out0
    · by_cases hme : m = mId <;>
        simpa [bhDeliverS, bhDeliverF, HComMulState.setMul, hi, Ne.symm hi, hme] using
          (hInv.sess m).out0
  · by_cases hi : i = 1
    · subst hi
      by_cases hme : m = mId
      · subst hme
        exact ⟨by simp [bhDeliverS, bhDeliverF, HComMulState.setMul],
          fun _ => by simp [bhDeliverF, HComMulState.setMul, hsh]⟩
      · simpa [bhDeliverS, bhDeliverF, HComMulState.setMul, hme] using (hInv.sess m).out1
    · by_cases hme : m = mId <;>
        simpa [bhDeliverS, bhDeliverF, HComMulState.setMul, hi, Ne.symm hi, hme] using
          (hInv.sess m).out1
  · intro hm' hn
    by_cases hi : i = 0
    · subst hi
      by_cases hme : m = mId
      · exact absurd (hme ▸ hn) (by simp [bhDeliverS])
      · simpa [bhDeliverS, bhDeliverF, HComMulState.setMul, hme] using
          (hInv.sess m).ab0 hm' (by simpa [bhDeliverS, hme] using hn)
    · by_cases hme : m = mId <;>
        simpa [bhDeliverS, bhDeliverF, HComMulState.setMul, hi, hme] using
          (hInv.sess m).ab0 hm' (by simpa [bhDeliverS, hi] using hn)
  · intro hm' hn
    by_cases hi : i = 1
    · subst hi
      by_cases hme : m = mId
      · exact absurd (hme ▸ hn) (by simp [bhDeliverS])
      · simpa [bhDeliverS, bhDeliverF, HComMulState.setMul, hme] using
          (hInv.sess m).ab1 hm' (by simpa [bhDeliverS, hme] using hn)
    · by_cases hme : m = mId <;>
        simpa [bhDeliverS, bhDeliverF, HComMulState.setMul, hi, hme] using
          (hInv.sess m).ab1 hm' (by simpa [bhDeliverS, hi] using hn)

end Cslib.Crypto.Protocols.UC
