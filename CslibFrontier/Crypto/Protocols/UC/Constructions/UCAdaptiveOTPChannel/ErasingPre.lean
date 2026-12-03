/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingFlags
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Beaver–Haber erasing adaptive DH-OTP channel: pre-sampling kernel

Internal helper module for `UCAdaptiveOTPChannel.ErasingDDH`. Defines the pre-sampled machine
`bhPreMachine` and state kernel `μPre` intertwining `bhPreMachine` with `bhMidMachine` under
invariant `BHMidInv` (`bhMidInv_keep`, `μPre_step`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.BHPreState`, `Cslib.Crypto.Protocols.UC.bhPreFinish`,
  `Cslib.Crypto.Protocols.UC.bhPreHandle`, `Cslib.Crypto.Protocols.UC.bhPreMachine`: pre-sampled
  hybrid machine.
* `Cslib.Crypto.Protocols.UC.BHMidInv`, `Cslib.Crypto.Protocols.UC.μPre`: structural invariant and
  pre-sampling state kernel.

## Main results

* `Cslib.Crypto.Protocols.UC.bhMidInv_keep`: `bhMidHandle` preserves `BHMidInv`.
* `Cslib.Crypto.Protocols.UC.μPre_step`: one-step kernel intertwining between `bhPreMachine` and
  `bhMidMachine`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Probability
open Machine (closeEval closeEval_pure closeEval_bind closeEval_sample
  mem_support_closeEval_pure)

/-! ### Pre-sampled machine (`C₀ = ∅`) and kernel `μPre` -/

/-- State of `bhPreMachine`: pre-sampled exponents `(a, b, z)` paired with `BHMidState`. -/
structure BHPreState (q : ℕ) : Type where
  /-- Pre-sampled sender exponent (zeroed once consumed or on early corruption). -/
  a : ZMod q
  /-- Pre-sampled receiver exponent (zeroed once consumed or on early corruption). -/
  b : ZMod q
  /-- Pre-sampled random-key exponent (zeroed once consumed or on early corruption). -/
  z : ZMod q
  /-- Underlying `BHMidState`. -/
  mid : BHMidState
  deriving DecidableEq

/-- Sender finishing step of `bhPreMachine`. -/
@[expose] def bhPreFinish (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (useRand : Bool)
    (st : BHPreState (F.order desc)) : BHPreState (F.order desc) :=
  let s := st.mid.inner
  if !s.senderSent then
    match s.senderExp, s.pendingMsg, s.deliveredB with
    | some a', some wM, some wB =>
      match F.decode desc wM, F.decode desc wB with
      | some m, some bElem =>
        if (0 : Fin 2) ∉ s.corrupted ∧ (1 : Fin 2) ∉ s.corrupted then
          let kElem : F.Carrier desc :=
            if useRand then st.z • F.generator desc else (a' : ZMod (F.order desc)) • bElem
          let rk := if useRand then some (F.encode desc kElem) else s.recvKey
          { st with
            z := 0
            mid := { st.mid with
              inner := { s with senderExp := none, pendingMsg := none,
                                senderSent := true, pubC := some (F.encode desc (m + kElem)),
                                recvKey := rk }
              bothHonestAtSend := true } }
        else { st with mid := { st.mid with inner := bhFinishSender F desc s } }
      | _, _ => st
    | _, _, _ => st
  else st

/-- One activation of `bhPreMachine`. -/
@[expose] def bhPreHandle (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (useRand : Bool) :
    (q : AdaptivePartyQ 2 SmtInput ⊕ AdaptiveNetQ 2 SmtInput BHNetQ) →
      StateT (BHPreState (F.order desc)) (ProbOracleComp OracleSpec.empty) (BHDummySpec q)
  | q, st =>
    if st.mid.earlyCorrupt then do
      let p ← bhMidHandle F desc useRand q st.mid
      pure (p.1, { st with mid := p.2 })
    else match q with
    | .inl (.party i x) =>
      if i ∈ st.mid.inner.corrupted then pure (none, st)
      else if i = 0 then
        match x with
        | .send w =>
          if st.mid.inner.pendingMsg.isNone && !st.mid.inner.senderSent && F.isElem (desc, w) then
            let wA := F.encode desc (st.a • F.generator desc)
            let s₁ : BHState :=
              { st.mid.inner with pubA := some wA, senderExp := some st.a.val,
                                  pendingMsg := some w, honestSubmitted := true }
            pure (none, bhPreFinish F desc useRand
              { st with a := 0, mid := { st.mid with inner := s₁ } })
          else pure (none, bhPreFinish F desc useRand st)
        | .recv => pure (none, bhPreFinish F desc useRand st)
      else
        let s₁ := { st.mid.inner with recvActive := true }
        if s₁.pubB.isNone then
          match s₁.deliveredA.bind (F.decode desc) with
          | some aElem =>
            let wB := F.encode desc (st.b • F.generator desc)
            let wK := F.encode desc (st.b • aElem)
            pure (s₁.delivered,
              { st with b := 0,
                        mid := { st.mid with inner := { s₁ with pubB := some wB,
                                                                recvKey := some wK } } })
          | none => pure (s₁.delivered, { st with mid := { st.mid with inner := s₁ } })
        else pure (s₁.delivered, { st with mid := { st.mid with inner := s₁ } })
    | .inl .status => pure (st.mid.inner.corrupted, st)
    | .inr (.party i x) =>
      if i ∈ st.mid.inner.corrupted then do
        let p ← if i = 0 then bhSenderStep F desc x st.mid.inner
                else bhRecvStep F desc st.mid.inner
        pure (.party p.1, { st with mid := { st.mid with inner := p.2 } })
      else pure (.party none, st)
    | .inr (.corrupt i) =>
      let inner' := if i ∈ st.mid.inner.corrupted then st.mid.inner
        else { st.mid.inner with corrupted := insert i st.mid.inner.corrupted }
      if !st.mid.bothHonestAtSend then
        pure (.corrupt (some { current := bhViewOf i inner', history := none }),
          { a := 0, b := 0, z := 0,
            mid := { st.mid with inner := inner', earlyCorrupt := true } })
      else
        pure (.corrupt (some { current := bhViewOf i inner', history := none }),
          { st with mid := { st.mid with inner := inner' } })
    | .inr (.net nq) =>
      match nq with
      | .deliverA w =>
        let s := st.mid.inner
        if s.deliveredA.isNone &&
            (decide (s.pubA = some w) || (s.pubA.isNone && decide ((0 : Fin 2) ∈ s.corrupted))) then
          match F.decode desc w with
          | some aElem =>
            let s₁ := { s with deliveredA := some w }
            if s₁.recvActive && decide ((1 : Fin 2) ∉ s₁.corrupted) && s₁.pubB.isNone then
              let wB := F.encode desc (st.b • F.generator desc)
              let wK := F.encode desc (st.b • aElem)
              pure (.net .ack,
                { st with b := 0,
                          mid := { st.mid with inner := { s₁ with pubB := some wB,
                                                                  recvKey := some wK } } })
            else pure (.net .ack, { st with mid := { st.mid with inner := s₁ } })
          | none => pure (.net .ack, st)
        else pure (.net .ack, st)
      | _ => do
        let p ← bhNetStep F desc nq st.mid.inner
        pure (.net p.1, { st with mid := { st.mid with inner := p.2 } })

/-- Closed machine pre-sampling `(a, b, z)` at initialization before running `bhMidMachine`. -/
@[expose] def bhPreMachine (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (useRand : Bool) :
    Machine OracleSpec.empty BHDummySpec where
  State := BHPreState (F.order desc)
  init := do
    let a ← Fin.val <$> ProbComp.unifFin (F.order desc - 1)
    let b ← Fin.val <$> ProbComp.unifFin (F.order desc - 1)
    let z ← Fin.val <$> ProbComp.unifFin (F.order desc - 1)
    pure ⟨a, b, z, bhMidInit ∅⟩
  handle := bhPreHandle F desc useRand

/-- Structural invariant on `BHMidState` when `C₀ = ∅`, tracking which exponents remain unconsumed.
-/
@[expose] def BHMidInv (st : BHMidState) : Prop :=
  st.earlyCorrupt = false →
    (st.bothHonestAtSend = false → st.inner.corrupted = ∅ ∧ st.inner.senderSent = false) ∧
    (st.inner.pubA.isNone = true →
      st.inner.pendingMsg = none ∧ st.inner.deliveredA = none ∧
      st.inner.pubB = none ∧ st.inner.deliveredB = none ∧ st.bothHonestAtSend = false) ∧
    (st.inner.pubA.isSome = true → st.inner.senderSent = false →
      st.inner.pendingMsg.isSome = true) ∧
    (st.inner.pubB.isNone = true → st.inner.deliveredB = none ∧ st.bothHonestAtSend = false) ∧
    (st.bothHonestAtSend = true → st.inner.senderSent = true ∧ st.inner.pubA.isSome = true ∧
      st.inner.pubB.isSome = true)

/-- State kernel drawing uniform exponents in `ZMod q` for the slots not yet consumed. -/
@[expose] noncomputable def μPre (q : ℕ) [NeZero q] (st : BHMidState) : PMF (BHPreState q) :=
  let uA := if !st.earlyCorrupt && st.inner.pubA.isNone then PMF.uniformOfFintype (ZMod q)
            else PMF.pure 0
  let uB := if !st.earlyCorrupt && st.inner.pubB.isNone then PMF.uniformOfFintype (ZMod q)
            else PMF.pure 0
  let uZ := if !st.earlyCorrupt && !st.bothHonestAtSend then PMF.uniformOfFintype (ZMod q)
            else PMF.pure 0
  uA.bind fun a => uB.bind fun b => uZ.bind fun z => PMF.pure ⟨a, b, z, st⟩

private theorem μPre_bind_mid {q : ℕ} [NeZero q] {α : Type} (st : BHMidState)
    (f g : BHPreState q → PMF α) (h : ∀ a b z : ZMod q, f ⟨a, b, z, st⟩ = g ⟨a, b, z, st⟩) :
    (μPre q st).bind f = (μPre q st).bind g := by
  refine PMF.bind_congr_on_support _ _ _ fun ps hps => ?_
  dsimp only [μPre] at hps; simp only [PMF.mem_support_bind_iff] at hps
  obtain ⟨a, _, b, _, z, _, hp⟩ := hps
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp hp
  exact h a b z

private theorem μPre_pure_step (q : ℕ) [NeZero q] {α : Type} (s s' : BHMidState) (r : α)
    (he : s'.earlyCorrupt = s.earlyCorrupt) (hA : s'.inner.pubA.isNone = s.inner.pubA.isNone)
    (hB : s'.inner.pubB.isNone = s.inner.pubB.isNone)
    (hZ : s'.bothHonestAtSend = s.bothHonestAtSend) :
    (μPre q s).bind (fun ps => PMF.pure (r, { ps with mid := s' })) =
      (μPre q s').map fun ps => (r, ps) := by
  dsimp only [μPre, PMF.map]
  simp only [he, hA, hB, hZ, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]

private theorem bhMidInv_finish_sent {st : BHMidState} {wM wB : List Bool}
    (hI : BHMidInv st) (hest : st.earlyCorrupt = false)
    (hM : st.inner.pendingMsg = some wM) (hB : st.inner.deliveredB = some wB)
    {wC : List Bool} {rk : Option (List Bool)} :
    BHMidInv { st with
      inner := { st.inner with
        deliveredB := some wB, senderExp := none, pendingMsg := none,
        senderSent := true, pubC := some wC, recvKey := rk }
      bothHonestAtSend := true } := by
  intro _
  obtain ⟨_, hA0, _, hB0, _⟩ := hI hest
  have hAs : st.inner.pubA.isSome = true := by
    cases hp : st.inner.pubA <;> [exact absurd (hA0 (by simp [hp])).1 (by simp [hM]); rfl]
  have hBs : st.inner.pubB.isSome = true := by
    cases hp : st.inner.pubB <;> [exact absurd (hB0 (by simp [hp])).1 (by simp [hB]); rfl]
  have hAn : st.inner.pubA.isNone = false := by cases h : st.inner.pubA <;> simp [h] at hAs ⊢
  have hBn : st.inner.pubB.isNone = false := by cases h : st.inner.pubB <;> simp [h] at hBs ⊢
  exact ⟨(fun h => by cases h), (fun h => by simp [hAn] at h),
    (fun _ h => by cases h), (fun h => by simp [hBn] at h), fun _ => ⟨rfl, hAs, hBs⟩⟩

private theorem bhMidInv_finish (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (useRand : Bool) (st : BHMidState) (hI : BHMidInv st) (y : BHMidState)
    (hy : y ∈ (closeEval (bhMidFinishSender F desc useRand st)).support) : BHMidInv y := by
  intro he
  have hest : st.earlyCorrupt = false :=
    (bhMidFinish_flags_keep F desc useRand st y hy).1.symm.trans he
  dsimp only [bhMidFinishSender] at hy
  by_cases hss : (!st.inner.senderSent) = true
  · simp only [hss, ↓reduceIte] at hy
    cases hE : st.inner.senderExp with
    | none => simp only [hE] at hy; obtain rfl := mem_support_closeEval_pure.mp hy; exact hI hest
    | some _ => cases hM : st.inner.pendingMsg with
      | none =>
        simp only [hE, hM] at hy; obtain rfl := mem_support_closeEval_pure.mp hy; exact hI hest
      | some wM => cases hB : st.inner.deliveredB with
        | none =>
          simp only [hE, hM, hB] at hy
          obtain rfl := mem_support_closeEval_pure.mp hy; exact hI hest
        | some wB => cases hdm : F.decode desc wM with
          | none =>
            simp only [hE, hM, hB, hdm] at hy
            obtain rfl := mem_support_closeEval_pure.mp hy; exact hI hest
          | some _ => cases hdb : F.decode desc wB with
            | none =>
              simp only [hE, hM, hB, hdm, hdb] at hy
              obtain rfl := mem_support_closeEval_pure.mp hy; exact hI hest
            | some _ =>
              simp only [hE, hM, hB, hdm, hdb] at hy
              by_cases hc : (0 : Fin 2) ∉ st.inner.corrupted ∧ (1 : Fin 2) ∉ st.inner.corrupted
              · cases useRand with
                | true =>
                  simp only [hc, and_self, not_false_eq_true, ↓reduceIte, closeEval_bind,
                    PMF.mem_support_bind_iff] at hy
                  obtain ⟨_, _, hy'⟩ := hy; obtain rfl := mem_support_closeEval_pure.mp hy'
                  exact bhMidInv_finish_sent hI hest hM hB he
                | false =>
                  simp only [hc, and_self, not_false_eq_true, ↓reduceIte, Bool.false_eq_true] at hy
                  obtain rfl := mem_support_closeEval_pure.mp hy
                  exact bhMidInv_finish_sent hI hest hM hB he
              · simp only [hc, ↓reduceIte] at hy; obtain rfl := mem_support_closeEval_pure.mp hy
                obtain ⟨h0, _, _, _, hZ⟩ := hI hest
                cases hbh : st.bothHonestAtSend with
                | false => exact absurd ⟨(h0 hbh).1 ▸ Finset.notMem_empty 0,
                    (h0 hbh).1 ▸ Finset.notMem_empty 1⟩ hc
                | true => simp [(hZ hbh).1] at hss
  · simp only [hss, Bool.false_eq_true, ↓reduceIte] at hy
    obtain rfl := mem_support_closeEval_pure.mp hy; exact hI he

private theorem bhMidInv_keep_net (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (nq : BHNetQ) (st : BHMidState) (hef : st.earlyCorrupt = false) (hI : BHMidInv st)
    (p : BHNetR × BHState) (hp : p ∈ (closeEval (bhNetStep F desc nq st.inner)).support) :
    BHMidInv { st with inner := p.2 } := by
  obtain ⟨hbh0, hA0, hAs, hB0, hbh1⟩ := hI hef
  cases nq with
  | leakA | leakB | leakC => obtain rfl := mem_support_closeEval_pure.mp hp; exact hI
  | deliverB w =>
    obtain rfl := mem_support_closeEval_pure.mp hp
    dsimp only [bhDeliverB]; split_ifs with hc
    · have hBp : st.inner.pubB.isSome = true := by
        cases h : st.inner.pubB <;> [simp [h, (hbh0 (hB0 (by simp [h])).2).1] at hc; rfl]
      have hAp : st.inner.pubA.isSome = true := by
        cases h : st.inner.pubA <;> [simp [(hA0 (by simp [h])).2.2.1] at hBp; rfl]
      exact fun _ => ⟨hbh0, fun h => by cases hp : st.inner.pubA <;> simp [hp] at hAp h, hAs,
        fun h => by cases hp : st.inner.pubB <;> simp [hp] at hBp h,
        fun h => ⟨(hbh1 h).1, hAp, hBp⟩⟩
    · exact hI
  | deliverC w =>
    obtain rfl := mem_support_closeEval_pure.mp hp
    dsimp only [bhDeliverC]; split_ifs <;> try exact hI
    cases st.inner.recvKey.bind (F.decode desc) <;> try exact hI
    cases F.decode desc w <;> exact fun _ => hI hef
  | deliverA w =>
    dsimp only [bhNetStep, bhDeliverA] at hp
    by_cases hc : (st.inner.deliveredA.isNone && (decide (st.inner.pubA = some w) ||
        (st.inner.pubA.isNone && decide ((0 : Fin 2) ∈ st.inner.corrupted)))) = true
    · simp only [hc, ↓reduceIte] at hp
      have hAp : st.inner.pubA.isSome = true := by
        cases h : st.inner.pubA <;> [simp [h, (hbh0 (hA0 (by simp [h])).2.2.2.2).1] at hc; rfl]
      cases hdw : F.decode desc w <;> simp only [hdw] at hp
      · obtain rfl := mem_support_closeEval_pure.mp hp; exact hI
      · by_cases hact : (st.inner.recvActive && decide ((1 : Fin 2) ∉ st.inner.corrupted) &&
            st.inner.pubB.isNone) = true
        · simp only [hact, ↓reduceIte, closeEval_bind, PMF.mem_support_bind_iff] at hp
          obtain ⟨s₂, hs₂, hp'⟩ := hp; obtain rfl := mem_support_closeEval_pure.mp hp'
          dsimp only [bhRecvDerive] at hs₂; rw [closeEval_bind, PMF.mem_support_bind_iff] at hs₂
          obtain ⟨_, _, hs₂'⟩ := hs₂; obtain rfl := mem_support_closeEval_pure.mp hs₂'
          exact fun _ => ⟨hbh0, fun h => by cases hp : st.inner.pubA <;> simp [hp] at hAp h, hAs,
            fun h => by simp at h, fun h => ⟨(hbh1 h).1, hAp, rfl⟩⟩
        · simp only [hact, Bool.false_eq_true, ↓reduceIte] at hp
          obtain rfl := mem_support_closeEval_pure.mp hp
          exact fun _ => ⟨hbh0, fun h => by cases hp : st.inner.pubA <;> simp [hp] at hAp h, hAs,
            hB0, fun h => ⟨(hbh1 h).1, hAp, (hbh1 h).2.2⟩⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hp
      obtain rfl := mem_support_closeEval_pure.mp hp; exact hI

private theorem bhMidInv_keep_inl (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (useRand : Bool) (i : Fin 2) (u : SmtInput) (st : BHMidState) (hef : st.earlyCorrupt = false)
    (hI : BHMidInv st) (x : BHDummySpec (.inl (.party i u)) × BHMidState)
    (hx : x ∈ (closeEval (bhMidHandle F desc useRand (.inl (.party i u)) st)).support) :
    BHMidInv x.2 := by
  obtain ⟨hbh0, hA0, hAs, hB0, hbh1⟩ := hI hef
  dsimp only [bhMidHandle] at hx
  by_cases hi : i ∈ st.inner.corrupted
  · simp only [hi, ↓reduceIte] at hx; obtain rfl := mem_support_closeEval_pure.mp hx; exact hI
  · by_cases hi0 : i = 0
    · subst hi0
      rcases (mem_support_bhMidHandle_inl_p0 F desc useRand u st hi x hx).2 with hy |
          ⟨_, _, _, _, hy⟩
      · exact bhMidInv_finish F desc useRand st hI x.2 hy
      · refine bhMidInv_finish F desc useRand _ ?_ x.2 hy
        exact fun _ => ⟨hbh0, (fun h => by simp at h), (fun _ _ => rfl), hB0,
          fun h => ⟨(hbh1 h).1, rfl, (hbh1 h).2.2⟩⟩
    · simp only [hi, hi0, ↓reduceIte, closeEval_bind, PMF.mem_support_bind_iff] at hx
      obtain ⟨p, hp, hx'⟩ := hx; obtain rfl := mem_support_closeEval_pure.mp hx'
      dsimp only [bhRecvStep] at hp; by_cases hpb : st.inner.pubB.isNone = true
      · simp only [hpb, ↓reduceIte] at hp
        cases hda : st.inner.deliveredA.bind (F.decode desc) <;> simp only [hda] at hp
        · obtain rfl := mem_support_closeEval_pure.mp hp; exact fun _ => hI hef
        · rw [closeEval_bind, PMF.mem_support_bind_iff] at hp
          obtain ⟨s₂, hs₂, hp'⟩ := hp; obtain rfl := mem_support_closeEval_pure.mp hp'
          dsimp only [bhRecvDerive] at hs₂; rw [closeEval_bind, PMF.mem_support_bind_iff] at hs₂
          obtain ⟨_, _, hs₂'⟩ := hs₂; obtain rfl := mem_support_closeEval_pure.mp hs₂'
          have hAp : st.inner.pubA.isSome = true := by
            cases ha : st.inner.pubA <;> [simp [(hA0 (by simp [ha])).2.1] at hda; rfl]
          exact fun _ => ⟨hbh0, fun h => by cases hp : st.inner.pubA <;> simp [hp] at hAp h, hAs,
            fun h => by simp at h, fun h => ⟨(hbh1 h).1, hAp, rfl⟩⟩
      · simp only [hpb, Bool.false_eq_true, ↓reduceIte] at hp
        obtain rfl := mem_support_closeEval_pure.mp hp; exact fun _ => hI hef

/-- `BHMidInv` is preserved by every activation of `bhMidHandle`. -/
theorem bhMidInv_keep (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (useRand : Bool) (q : AdaptivePartyQ 2 SmtInput ⊕ AdaptiveNetQ 2 SmtInput BHNetQ)
    (st : BHMidState) (hI : BHMidInv st) (x : BHDummySpec q × BHMidState)
    (hx : x ∈ (closeEval (bhMidHandle F desc useRand q st)).support) : BHMidInv x.2 := by
  by_cases he : st.earlyCorrupt = true
  · intro h; exact absurd ((bhMid_flags_keep F desc useRand q st x hx).1 he) (by simp [h])
  have hef : st.earlyCorrupt = false := Bool.eq_false_iff.mpr he
  obtain ⟨hbh0, _, _, _, hbh1⟩ := hI hef
  rcases q with (⟨i, u⟩ | _) | (⟨i, u⟩ | i | nq)
  · exact bhMidInv_keep_inl F desc useRand i u st hef hI x hx
  · dsimp only [bhMidHandle] at hx; obtain rfl := mem_support_closeEval_pure.mp hx; exact hI
  · dsimp only [bhMidHandle] at hx
    by_cases hi : i ∈ st.inner.corrupted
    · have hbt : st.bothHonestAtSend = true := by
        cases h : st.bothHonestAtSend <;>
          [exact absurd ((hbh0 h).1 ▸ hi) (Finset.notMem_empty _); rfl]
      obtain ⟨hss, _, hBp⟩ := hbh1 hbt
      simp only [hi, ↓reduceIte] at hx
      by_cases hi0 : i = 0 <;>
        simp only [hi0, ↓reduceIte, closeEval_bind, PMF.mem_support_bind_iff] at hx <;>
        (obtain ⟨p, hp, hx'⟩ := hx; obtain rfl := mem_support_closeEval_pure.mp hx')
      · cases u <;> simp only [bhSenderStep, bhFinishSender, hss, Bool.not_true, Bool.and_false,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hp <;>
          (obtain rfl := mem_support_closeEval_pure.mp hp; exact fun _ => hI hef)
      · have hp' : p = (st.inner.delivered, { st.inner with recvActive := true }) := by
          cases h : st.inner.pubB with
          | none => simp [h] at hBp
          | some wB =>
            have hrb : bhRecvStep F desc st.inner =
                pure (st.inner.delivered, { st.inner with recvActive := true }) := by
              simp [bhRecvStep, h]
            rw [hrb] at hp; exact mem_support_closeEval_pure.mp hp
        rw [hp']; exact fun _ => hI hef
    · simp only [hi, ↓reduceIte] at hx; obtain rfl := mem_support_closeEval_pure.mp hx; exact hI
  · dsimp only [bhMidHandle] at hx; obtain rfl := mem_support_closeEval_pure.mp hx; intro h'
    have hbt : st.bothHonestAtSend = true := by
      simp only [hef, Bool.false_or, Bool.not_eq_false'] at h'; exact h'
    obtain ⟨hss, hAp, hBp⟩ := hbh1 hbt
    have hAn : st.inner.pubA.isNone = false := by cases h : st.inner.pubA <;> simp [h] at hAp ⊢
    have hBn : st.inner.pubB.isNone = false := by cases h : st.inner.pubB <;> simp [h] at hBp ⊢
    refine ⟨fun h => by simp [hbt] at h, fun h => by split_ifs at h <;> simp [hAn] at h,
      fun _ h => by split_ifs at h <;> simp [hss] at h,
      fun h => by split_ifs at h <;> simp [hBn] at h,
      fun _ => by split_ifs <;> exact ⟨hss, hAp, hBp⟩⟩
  · rw [bhMidHandle, closeEval_bind, PMF.mem_support_bind_iff] at hx
    obtain ⟨p, hp, hx'⟩ := hx; obtain rfl := mem_support_closeEval_pure.mp hx'
    exact bhMidInv_keep_net F desc nq st hef hI p hp

private theorem μPre_finish_step (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (useRand : Bool) (st : BHMidState) (hef : st.earlyCorrupt = false) (hI : BHMidInv st) :
    (μPre (F.order desc) st).bind
        (fun ps => PMF.pure ((none : Option (List Bool)), bhPreFinish F desc useRand ps)) =
      (closeEval (bhMidFinishSender F desc useRand st)).bind fun st₂ =>
        (μPre (F.order desc) st₂).map fun ps => ((none : Option (List Bool)), ps) := by
  obtain ⟨_, hA0, _, hB0, hbh1⟩ := hI hef
  have same (h : ∀ a b z : ZMod (F.order desc), bhPreFinish F desc useRand ⟨a, b, z, st⟩ =
      ⟨a, b, z, st⟩) (hm : bhMidFinishSender F desc useRand st = pure st) :
      (μPre (F.order desc) st).bind
          (fun ps => PMF.pure ((none : Option (List Bool)), bhPreFinish F desc useRand ps)) =
        (closeEval (bhMidFinishSender F desc useRand st)).bind fun st₂ =>
          (μPre (F.order desc) st₂).map fun ps => ((none : Option (List Bool)), ps) := by
    rw [hm, closeEval_pure, PMF.pure_bind]
    exact (μPre_bind_mid st _ (fun ps => PMF.pure (none, ps)) fun a b z => by rw [h a b z]).trans
      rfl
  by_cases hss : (!st.inner.senderSent) = true
  · cases hE : st.inner.senderExp with
    | none =>
      exact same (fun _ _ _ => by simp [bhPreFinish, hss, hE])
        (by simp [bhMidFinishSender, hss, hE])
    | some a' => cases hM : st.inner.pendingMsg with
      | none =>
        exact same (fun _ _ _ => by simp [bhPreFinish, hss, hE, hM])
          (by simp [bhMidFinishSender, hss, hE, hM])
      | some wM => cases hB : st.inner.deliveredB with
        | none =>
          exact same (fun _ _ _ => by simp [bhPreFinish, hss, hE, hM, hB])
            (by simp [bhMidFinishSender, hss, hE, hM, hB])
        | some wB => cases hdm : F.decode desc wM with
          | none =>
            exact same (fun _ _ _ => by simp [bhPreFinish, hss, hE, hM, hB, hdm])
              (by simp [bhMidFinishSender, hss, hE, hM, hB, hdm])
          | some m => cases hdb : F.decode desc wB with
            | none =>
              exact same (fun _ _ _ => by simp [bhPreFinish, hss, hE, hM, hB, hdm, hdb])
                (by simp [bhMidFinishSender, hss, hE, hM, hB, hdm, hdb])
            | some bElem =>
              have hAn : st.inner.pubA.isNone = false := by
                cases h : st.inner.pubA <;> [exact absurd (hA0 (by simp [h])).1 (by simp [hM]); rfl]
              have hBn : st.inner.pubB.isNone = false := by
                cases h : st.inner.pubB <;> [exact absurd (hB0 (by simp [h])).1 (by simp [hB]); rfl]
              have hZn : st.bothHonestAtSend = false := by
                cases h : st.bothHonestAtSend <;> [rfl; simp [(hbh1 h).1] at hss]
              by_cases hc : (0 : Fin 2) ∉ st.inner.corrupted ∧ (1 : Fin 2) ∉ st.inner.corrupted
              · dsimp only [μPre, bhMidFinishSender, PMF.map]
                cases useRand <;>
                  simp only [hss, hE, hM, hB, hdm, hdb, hc, and_self, not_false_eq_true, ↓reduceIte,
                    Bool.false_eq_true, closeEval_bind, closeEval_sample, closeEval_pure,
                    eval_map_unifFinVal, PMF.bind_map, hef, hAn, hBn, hZn, Bool.not_false,
                    Bool.not_true, Bool.and_false, Bool.and_true, PMF.bind_bind, PMF.pure_bind,
                    bhPreFinish, Function.comp_apply, ZMod.natCast_zmod_val, PMF.bind_const]
              · have hm : bhMidFinishSender F desc useRand st =
                    pure { st with inner := bhFinishSender F desc st.inner } := by
                  simp [bhMidFinishSender, hss, hE, hM, hB, hdm, hdb, hc]
                rw [hm, closeEval_pure, PMF.pure_bind]
                refine (μPre_bind_mid st _ (fun ps => PMF.pure ((none : Option (List Bool)),
                  { ps with mid := { st with inner := bhFinishSender F desc st.inner } }))
                  fun a b z => by simp [bhPreFinish, hss, hE, hM, hB, hdm, hdb, hc]).trans ?_
                exact μPre_pure_step (F.order desc) st _ (none : Option (List Bool)) rfl
                  (by simp [bhFinishSender, hss, hE, hM, hB, hdm, hdb])
                  (by simp [bhFinishSender, hss, hE, hM, hB, hdm, hdb]) rfl
  · exact same (fun _ _ _ => by simp [bhPreFinish, hss]) (by simp [bhMidFinishSender, hss])

private theorem μPre_recvDerive_step {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (st : BHMidState) (s₁ : BHState) (aElem : F.Carrier desc) (r : α)
    (hef : st.earlyCorrupt = false) (hAn : st.inner.pubA.isNone = false)
    (hAn1 : s₁.pubA.isNone = false) (hBn : st.inner.pubB.isNone = true) :
    (μPre (F.order desc) st).bind (fun ps => PMF.pure (r, { ps with
      b := 0
      mid := { st with inner := { s₁ with
        pubB := some (F.encode desc (ps.b • F.generator desc)),
        recvKey := some (F.encode desc (ps.b • aElem)) } } })) =
      (closeEval (bhRecvDerive F desc aElem s₁)).bind fun s₂ =>
        (μPre (F.order desc) { st with inner := s₂ }).map fun ps => (r, ps) := by
  dsimp only [μPre, bhRecvDerive, PMF.map]
  simp only [hef, hAn, hAn1, hBn, Bool.not_false, Bool.and_false, Bool.and_true, Bool.true_and,
    Bool.false_eq_true, ↓reduceIte, Option.isNone_some, closeEval_bind, closeEval_sample,
    closeEval_pure, eval_map_unifFinVal, PMF.bind_map, PMF.bind_bind, PMF.pure_bind,
    Function.comp_apply, ZMod.natCast_zmod_val]

private theorem μPre_step_inl_p0 (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (useRand : Bool) (u : SmtInput) (st : BHMidState) (hef : st.earlyCorrupt = false)
    (hi : (0 : Fin 2) ∉ st.inner.corrupted) (hI : BHMidInv st) :
    (μPre (F.order desc) st).bind
        (fun ps => closeEval (bhPreHandle F desc useRand (.inl (.party 0 u)) ps)) =
      (closeEval (bhMidHandle F desc useRand (.inl (.party 0 u)) st)).bind fun y =>
        (μPre (F.order desc) y.2).map fun ps => (y.1, ps) := by
  obtain ⟨_, hA0, hAs, _, _⟩ := hI hef
  cases u with
  | recv =>
    refine (μPre_bind_mid st _ (fun ps => PMF.pure ((none : Option (List Bool)),
      bhPreFinish F desc useRand ps))
      fun _ _ _ => by simp [bhPreHandle, hef, hi, closeEval_pure]; rfl).trans ?_
    simp only [bhMidHandle, hi, ↓reduceIte, closeEval_bind, closeEval_pure, PMF.bind_bind,
      PMF.pure_bind]
    exact μPre_finish_step F desc useRand st hef hI
  | send w =>
    by_cases hc : (st.inner.pendingMsg.isNone && !st.inner.senderSent && F.isElem (desc, w)) = true
    · have hAn : st.inner.pubA.isNone = true := by
        cases h : st.inner.pubA with
        | none => rfl
        | some _ =>
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
          have hpm := hAs (by simp [h]) hc.1.2
          cases hm : st.inner.pendingMsg <;> simp [hm] at hpm hc
      obtain ⟨hpmN, _, hBn', hdB, hZn⟩ := hA0 hAn
      have hvw : F.isElem (desc, w) = true := (Bool.and_eq_true _ _).mp hc |>.2
      have hss : (!st.inner.senderSent) = true := (Bool.and_eq_true _ _ |>.mp
        (Bool.and_eq_true _ _ |>.mp hc).1).2
      dsimp only [μPre, PMF.map]
      rcases st with ⟨sIn, ec, bh⟩
      dsimp only at hef hAn hpmN hBn' hdB hZn hss hi hc hvw ⊢; subst hef; subst hZn
      simp only [hAn, hBn', Option.isNone_none, Bool.not_false, Bool.and_true, ↓reduceIte,
        bhPreHandle, bhMidHandle, hi, hpmN, hss, hvw, Bool.false_eq_true, bhPreFinish,
        bhMidFinishSender, hdB, Option.isNone_some, Bool.and_false, closeEval_bind,
        closeEval_sample, closeEval_pure, eval_map_unifFinVal, PMF.bind_map, PMF.bind_bind,
        PMF.pure_bind, Function.comp_apply, ZMod.natCast_zmod_val]
    · refine (μPre_bind_mid st _ (fun ps => PMF.pure ((none : Option (List Bool)),
        bhPreFinish F desc useRand ps))
        fun _ _ _ => by simp [bhPreHandle, hef, hi, hc, closeEval_pure]; rfl).trans ?_
      simp only [bhMidHandle, hi, hc, Bool.false_eq_true, ↓reduceIte, closeEval_bind,
        closeEval_pure, PMF.bind_bind, PMF.pure_bind]
      exact μPre_finish_step F desc useRand st hef hI

private theorem μPre_step_inl_party (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (useRand : Bool) (i : Fin 2) (u : SmtInput) (st : BHMidState)
    (hef : st.earlyCorrupt = false) (hI : BHMidInv st) :
    (μPre (F.order desc) st).bind
        (fun ps => closeEval (bhPreHandle F desc useRand (.inl (.party i u)) ps)) =
      (closeEval (bhMidHandle F desc useRand (.inl (.party i u)) st)).bind fun y =>
        (μPre (F.order desc) y.2).map fun ps => (y.1, ps) := by
  obtain ⟨_, hA0, _, _, _⟩ := hI hef
  by_cases hi : i ∈ st.inner.corrupted
  · refine (μPre_bind_mid st _ (fun ps => PMF.pure ((none : Option (List Bool)), ps))
      fun _ _ _ => by simp [bhPreHandle, hef, hi, closeEval_pure]; rfl).trans ?_
    simp [bhMidHandle, hi, closeEval_pure]; rfl
  · by_cases hi0 : i = 0
    · subst hi0; exact μPre_step_inl_p0 F desc useRand u st hef hi hI
    · simp only [bhMidHandle, hi, hi0, ↓reduceIte, bhRecvStep]
      by_cases hpb : st.inner.pubB.isNone = true
      · simp only [hpb, ↓reduceIte]
        cases hda : st.inner.deliveredA.bind (F.decode desc) with
        | none =>
          simp only [closeEval_bind, closeEval_pure, PMF.pure_bind]
          refine (μPre_bind_mid st _ (fun ps => PMF.pure (st.inner.delivered,
            { ps with mid := { st with inner := { st.inner with recvActive := true } } }))
            fun _ _ _ => by
              simp [bhPreHandle, hef, hi, hi0, hpb, hda, closeEval_pure]; rfl).trans ?_
          exact μPre_pure_step (F.order desc) st _ _ rfl rfl rfl rfl
        | some aElem =>
          have hAn : st.inner.pubA.isNone = false := by
            cases h : st.inner.pubA <;> [simp [(hA0 (by simp [h])).2.1] at hda; rfl]
          simp only [closeEval_bind, closeEval_pure, PMF.bind_bind, PMF.pure_bind]
          refine (Eq.trans ?_ (μPre_recvDerive_step F desc st { st.inner with recvActive := true }
            aElem st.inner.delivered hef hAn hAn hpb)).trans ?_
          · exact μPre_bind_mid st _ _ fun _ _ _ => by
              dsimp only [bhPreHandle]
              simp only [hef, hi, hi0, hpb, hda, Bool.false_eq_true, ↓reduceIte, closeEval_pure]
              cases st; dsimp only at hef; subst hef; rfl
          · refine PMF.bind_congr_on_support _ _ _ fun s₂ hs₂ => ?_
            dsimp only [bhRecvDerive] at hs₂
            rw [closeEval_bind, PMF.mem_support_bind_iff] at hs₂
            obtain ⟨_, _, h'⟩ := hs₂; obtain rfl := mem_support_closeEval_pure.mp h'; rfl
      · simp only [hpb, Bool.false_eq_true, ↓reduceIte, closeEval_bind, closeEval_pure,
          PMF.pure_bind]
        refine (μPre_bind_mid st _ (fun ps => PMF.pure (st.inner.delivered,
          { ps with mid := { st with inner := { st.inner with recvActive := true } } }))
          fun _ _ _ => by simp [bhPreHandle, hef, hi, hi0, hpb, closeEval_pure]; rfl).trans ?_
        exact μPre_pure_step (F.order desc) st _ _ rfl rfl rfl rfl

private theorem μPre_step_net (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (useRand : Bool) (nq : BHNetQ) (st : BHMidState) (hef : st.earlyCorrupt = false)
    (hI : BHMidInv st) :
    (μPre (F.order desc) st).bind
        (fun ps => closeEval (bhPreHandle F desc useRand (.inr (.net nq)) ps)) =
      (closeEval (bhMidHandle F desc useRand (.inr (.net nq)) st)).bind fun y =>
        (μPre (F.order desc) y.2).map fun ps => (y.1, ps) := by
  obtain ⟨hbh0, hA0, _, _, _⟩ := hI hef
  cases nq with
  | leakA | leakB | leakC =>
    simp only [bhMidHandle, bhNetStep, closeEval_bind, closeEval_pure, PMF.pure_bind]
    exact (μPre_bind_mid st _ (fun ps => PMF.pure (_, ps)) fun _ _ _ => by
      dsimp only [bhPreHandle, bhNetStep]
      simp only [hef, Bool.false_eq_true, ↓reduceIte, pure_bind, closeEval_pure]
      cases st; dsimp only at hef; subst hef; rfl).trans rfl
  | deliverB w =>
    simp only [bhMidHandle, bhNetStep, closeEval_bind, closeEval_pure, PMF.pure_bind]
    refine (μPre_bind_mid st _ (fun ps => PMF.pure (.net .ack,
      { ps with mid := { st with inner := bhDeliverB F desc w st.inner } }))
      fun _ _ _ => by simp [bhPreHandle, bhNetStep, hef, closeEval_pure]).trans ?_
    exact μPre_pure_step (F.order desc) st _ _ rfl (by dsimp [bhDeliverB]; split_ifs <;> rfl)
      (by dsimp [bhDeliverB]; split_ifs <;> rfl) rfl
  | deliverC w =>
    simp only [bhMidHandle, bhNetStep, closeEval_bind, closeEval_pure, PMF.pure_bind]
    refine (μPre_bind_mid st _ (fun ps => PMF.pure (.net .ack,
      { ps with mid := { st with inner := bhDeliverC F desc w st.inner } }))
      fun _ _ _ => by simp [bhPreHandle, bhNetStep, hef, closeEval_pure]).trans ?_
    refine μPre_pure_step (F.order desc) st _ _ rfl ?_ ?_ rfl <;>
      (dsimp [bhDeliverC]; split_ifs <;> try rfl
       cases st.inner.recvKey.bind (F.decode desc) <;> try rfl
       cases F.decode desc w <;> rfl)
  | deliverA w =>
    simp only [bhMidHandle, bhNetStep, bhDeliverA]
    by_cases hc : (st.inner.deliveredA.isNone && (decide (st.inner.pubA = some w) ||
        (st.inner.pubA.isNone && decide ((0 : Fin 2) ∈ st.inner.corrupted)))) = true
    · simp only [hc, ↓reduceIte]
      have hAn : st.inner.pubA.isNone = false := by
        cases h : st.inner.pubA <;> [simp [h, (hbh0 (hA0 (by simp [h])).2.2.2.2).1] at hc; rfl]
      cases hdw : F.decode desc w with
      | none =>
        simp only [closeEval_bind, closeEval_pure, PMF.pure_bind]
        exact (μPre_bind_mid st _ (fun ps => PMF.pure (.net .ack, ps))
          fun _ _ _ => by simp [bhPreHandle, hef, hc, hdw, closeEval_pure]).trans rfl
      | some aElem =>
        by_cases hact : (st.inner.recvActive && decide ((1 : Fin 2) ∉ st.inner.corrupted) &&
            st.inner.pubB.isNone) = true
        · have hBn : st.inner.pubB.isNone = true := (Bool.and_eq_true _ _ |>.mp hact).2
          simp only [hact, ↓reduceIte, closeEval_bind, closeEval_pure, PMF.bind_bind, PMF.pure_bind]
          refine Eq.trans ?_ (μPre_recvDerive_step F desc st { st.inner with deliveredA := some w }
            aElem (AdaptiveNetR.net BHNetR.ack) hef hAn hAn hBn)
          exact μPre_bind_mid st _ _ fun _ _ _ => by
            dsimp only [bhPreHandle]
            simp only [hef, hc, hdw, hact, Bool.false_eq_true, ↓reduceIte, closeEval_pure]
        · simp only [hact, Bool.false_eq_true, ↓reduceIte, closeEval_bind, closeEval_pure,
            PMF.pure_bind]
          refine (μPre_bind_mid st _ (fun ps => PMF.pure (.net .ack,
            { ps with mid := { st with inner := { st.inner with deliveredA := some w } } }))
            fun _ _ _ => by
              dsimp only [bhPreHandle]
              simp only [hef, hc, hdw, hact, Bool.false_eq_true, ↓reduceIte,
                closeEval_pure]).trans ?_
          exact μPre_pure_step (F.order desc) st _ _ rfl rfl rfl rfl
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, closeEval_bind, closeEval_pure, PMF.pure_bind]
      exact (μPre_bind_mid st _ (fun ps => PMF.pure (.net .ack, ps))
        fun _ _ _ => by simp [bhPreHandle, hef, hc, closeEval_pure]).trans rfl

private theorem μPre_step_corrupt (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (useRand : Bool) (i : Fin 2) (st : BHMidState) (hef : st.earlyCorrupt = false) :
    (μPre (F.order desc) st).bind
        (fun ps => closeEval (bhPreHandle F desc useRand (.inr (.corrupt i)) ps)) =
      (closeEval (bhMidHandle F desc useRand (.inr (.corrupt i)) st)).bind fun y =>
        (μPre (F.order desc) y.2).map fun ps => (y.1, ps) := by
  cases hbt : st.bothHonestAtSend with
  | false =>
    dsimp only [μPre, PMF.map]
    simp only [bhPreHandle, bhMidHandle, hef, hbt, Bool.not_false, Bool.not_true, Bool.false_or,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, closeEval_pure, PMF.bind_bind,
      PMF.pure_bind, Function.comp_apply, PMF.bind_const]
  | true =>
    rcases st with ⟨sIn, ec, bh⟩; dsimp only at hef hbt ⊢; subst hef; subst hbt
    let inner' := if i ∈ sIn.corrupted then sIn
      else { sIn with corrupted := insert i sIn.corrupted }
    simp only [bhMidHandle, Bool.not_true, Bool.false_or, closeEval_pure, PMF.pure_bind]
    refine (μPre_bind_mid ⟨sIn, false, true⟩ _ (fun ps => PMF.pure
      (AdaptiveNetR.corrupt (some { current := bhViewOf i inner', history := none }),
        { ps with mid := ⟨inner', false, true⟩ })) fun _ _ _ => by
      dsimp only [bhPreHandle, inner']
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, closeEval_pure]).trans ?_
    exact μPre_pure_step (F.order desc) ⟨sIn, false, true⟩ ⟨inner', false, true⟩
      (AdaptiveNetR.corrupt (some { current := bhViewOf i inner', history := none })) rfl
      (by dsimp [inner']; split_ifs <;> rfl) (by dsimp [inner']; split_ifs <;> rfl) rfl

/-- Single-activation kernel intertwining between `bhPreMachine` and `bhMidMachine`. -/
theorem μPre_step (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (useRand : Bool)
    (q : AdaptivePartyQ 2 SmtInput ⊕ AdaptiveNetQ 2 SmtInput BHNetQ)
    (st : BHMidState) (hI : BHMidInv st) :
    (μPre (F.order desc) st).bind (fun ps => closeEval (bhPreHandle F desc useRand q ps)) =
      (closeEval (bhMidHandle F desc useRand q st)).bind fun y =>
        (μPre (F.order desc) y.2).map fun ps => (y.1, ps) := by
  by_cases he : st.earlyCorrupt = true
  · dsimp only [μPre, PMF.map]
    simp only [he, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind,
      bhPreHandle, closeEval_bind]
    refine PMF.bind_congr_on_support _ _ _ fun y hy => ?_
    have he' := (bhMid_flags_keep F desc useRand q st y hy).1 he
    simp only [he', Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind,
      closeEval_pure, Function.comp_apply]
  have hef : st.earlyCorrupt = false := Bool.eq_false_iff.mpr he
  obtain ⟨hbh0, _, _, _, hbh1⟩ := hI hef
  rcases q with (⟨i, u⟩ | _) | (⟨i, u⟩ | i | nq)
  · exact μPre_step_inl_party F desc useRand i u st hef hI
  · simp only [bhMidHandle, closeEval_pure, PMF.pure_bind]
    exact (μPre_bind_mid st _ (fun ps => PMF.pure (st.inner.corrupted, ps))
      fun _ _ _ => by simp [bhPreHandle, hef, closeEval_pure]; rfl).trans rfl
  · by_cases hi : i ∈ st.inner.corrupted
    · have hbt : st.bothHonestAtSend = true := by
        cases h : st.bothHonestAtSend <;>
          [exact absurd ((hbh0 h).1 ▸ hi) (Finset.notMem_empty _); rfl]
      obtain ⟨_, hAp, hBp⟩ := hbh1 hbt
      have hAn : st.inner.pubA.isNone = false := by cases h : st.inner.pubA <;> simp [h] at hAp ⊢
      have hBn : st.inner.pubB.isNone = false := by cases h : st.inner.pubB <;> simp [h] at hBp ⊢
      dsimp only [μPre, PMF.map]
      simp only [hef, hAn, hBn, hbt, Bool.not_false, Bool.not_true, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, bhPreHandle, bhMidHandle, hi]
      by_cases hi0 : i = 0 <;> simp only [hi0, ↓reduceIte, closeEval_bind, PMF.bind_bind] <;>
        refine PMF.bind_congr_on_support _ _ _ fun p hp => ?_
      all_goals
        have hsub := bhMidInv_keep F desc useRand (.inr (.party i u)) st hI
          (.party p.1, { st with inner := p.2 }) (by
            dsimp only [bhMidHandle]; simp only [hi, ↓reduceIte]
            simp only [hi0, ↓reduceIte, closeEval_bind, PMF.mem_support_bind_iff]
            exact ⟨p, hp, by simp⟩) hef
        obtain ⟨_, hAp', hBp'⟩ := hsub.2.2.2.2 hbt
        have hAn' : p.2.pubA.isNone = false := by cases h : p.2.pubA <;> simp [h] at hAp' ⊢
        have hBn' : p.2.pubB.isNone = false := by cases h : p.2.pubB <;> simp [h] at hBp' ⊢
        simp only [hAn', hBn', Bool.not_true, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte, closeEval_pure, PMF.pure_bind, Function.comp_apply]
    · simp only [bhMidHandle, hi, ↓reduceIte, closeEval_pure, PMF.pure_bind]
      exact (μPre_bind_mid st _ (fun ps => PMF.pure (.party none, ps))
        fun _ _ _ => by simp [bhPreHandle, hef, hi, closeEval_pure]).trans rfl
  · exact μPre_step_corrupt F desc useRand i st hef
  · exact μPre_step_net F desc useRand nq st hef hI

end Cslib.Crypto.Protocols.UC
