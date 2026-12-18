/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComSteps

/-!
# Outer-Network Scheduling Step Discharges (Part 1) for `multiHComProtocol`

This module discharges the first six outer `MultiHComNetQ` scheduling activations for
`Machine.closeTo_eval_run_of_kernel`: `commitData`, `commitMask` (uniform mask-coin update),
`ackMask`, `verifyCheck`, `respondCheck` (uniform mask-coin XOR relabeling), and `abort`.
The remaining four activations (`deliverCommit`, `execOpen`, `deliverOpen`, `sampleChallenge`)
and top-level dispatch are separated into the follow-up delivery/security modules.

## Main results

* `Cslib.Crypto.Protocols.UC.closeTo_step_outer_of_det`: deterministic outer-step combinator.
* `Cslib.Crypto.Protocols.UC.closeTo_step_multiHCom_outer_commitData`,
  `closeTo_step_multiHCom_outer_commitMask`, `closeTo_step_multiHCom_outer_ackMask`,
  `closeTo_step_multiHCom_outer_verifyCheck`, `closeTo_step_multiHCom_outer_respondCheck`,
  `closeTo_step_multiHCom_outer_abort`: step discharges for the first six outer actions.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped ENNReal

private abbrev MaskIdx (n κ c : ℕ) : Type :=
  Fin n × Fin c × Fin n × Fin (κ + 1)

/-! ### Outer-step combinators and honest-sender bank helpers -/

/-- Discharge a deterministic outer-network step directly from `multiHComRealNetStep` and
`multiHComIdealNetStep`. -/
theorem closeTo_step_outer_of_det {n : ℕ} {β : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (q : MultiHComNetQ n)
    {s s' : MultiHComSimState n} {sF sF' : MultiHComState n} {r : MultiHComNetR}
    {k₁ : MultiHComRealR n × MultiHComRealState n → PMF β}
    {k₂ : MultiHComRealR n × MultiHComIdealState n → PMF β}
    (hreal : ∀ ω,
      multiHComRealNetStep κ (cap κ) C q
          (mkRealMultiHCom κ (cap κ) C ω (s, sF)).1
          (mkRealMultiHCom κ (cap κ) C ω (s, sF)).2 =
        PMF.pure (r, mkRealMultiHCom κ (cap κ) C ω (s', sF')))
    (hideal : multiHComIdealNetStep κ (cap κ) C q s sF = PMF.pure (r, (s', sF')))
    (hInv' : MultiHComInv κ (cap κ) C s' sF')
    (hbud : multiHComTotalBudget κ (cap κ) C (s', sF') ≤
      multiHComTotalBudget κ (cap κ) C (s, sF))
    (hk : ∀ r₀ st'', MultiHComInv κ (cap κ) C st''.1 st''.2 →
      CloseTo ((multiHComKernel κ (cap κ) C st'').bind fun t => k₁ (r₀, t)) (k₂ (r₀, st''))
        (multiHComTotalBudget κ (cap κ) C st'')) :
    CloseTo ((multiHComKernel κ (cap κ) C (s, sF)).bind fun t =>
        (Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
          (.inr (.inr (.outer q)))).run t)).bind k₁)
      ((Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol
          (multiHComSim n cap) κ C).handle (.inr (.inr (.outer q)))).run (s, sF))).bind k₂)
      (multiHComTotalBudget κ (cap κ) C (s, sF)) :=
  closeTo_step_of_det (r := .inr (.inl r)) (s' := s') (sF' := sF')
    (fun ω => by
      dsimp only [mkRealMultiHCom]
      erw [closeEval_multiHComReal_net]
      dsimp only [mkRealMultiHCom] at hreal
      rw [hreal ω, PMF.pure_map])
    (by
      erw [closeEval_multiHComIdeal_net]
      rw [hideal, PMF.pure_map])
    hInv' hbud hk

theorem applySenderAllPeers_bank_of_ne {n : ℕ} (sender : Fin n) (x : HComInput)
    (hm : MultiHComSubState n) (e : Fin (pairCount n)) (role : Fin 2)
    (hne : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role ≠ sender) :
    ((applySenderAllPeers sender x hm) e).bank role = (hm e).bank role := by
  dsimp only [applySenderAllPeers]
  cases hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) sender with
  | none => rfl
  | some r0 =>
    have hrr : role ≠ r0 := fun h => hne (h ▸ pairEmb_of_pairIndex_eq_some hpi)
    cases x <;> simp [HCom2State.stepInput, hrr]

theorem applySenderAllPeers_bank_of_eq {n : ℕ} (sender : Fin n) (x : HComInput)
    (hm : MultiHComSubState n) (e : Fin (pairCount n)) (role : Fin 2)
    (heq : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = sender)
    (hx : (∃ sl b, x = .commit sl b) ∨ (∃ ids, x = .openLin ids)) :
    ((applySenderAllPeers sender x hm) e).bank role = (((hm e).bank role).stepSender x).2 := by
  have hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) sender = some role := by
    rw [← heq]
    exact pairIndex_pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role
  dsimp only [applySenderAllPeers]
  rw [hpi]
  rcases hx with ⟨sl, b, rfl⟩ | ⟨ids, rfl⟩ <;> simp [HCom2State.stepInput]

theorem setOpenedAllPeers_bank_of_ne {n : ℕ} (sender : Fin n) (ids : List ℕ) (v : Bool)
    (hm : MultiHComSubState n) (e : Fin (pairCount n)) (role : Fin 2)
    (hne : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role ≠ sender) :
    ((setOpenedAllPeers sender ids v hm) e).bank role = (hm e).bank role := by
  dsimp only [setOpenedAllPeers]
  cases hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) sender with
  | none => rfl
  | some r0 =>
    have hrr : role ≠ r0 := fun h => hne (h ▸ pairEmb_of_pairIndex_eq_some hpi)
    simp [hrr]

theorem setOpenedAllPeers_bank_of_eq {n : ℕ} (sender : Fin n) (ids : List ℕ) (v : Bool)
    (hm : MultiHComSubState n) (e : Fin (pairCount n)) (role : Fin 2)
    (heq : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = sender) :
    ((setOpenedAllPeers sender ids v hm) e).bank role =
      { (hm e).bank role with
        opened := Function.update ((hm e).bank role).opened ids (some v) } := by
  have hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) sender = some role := by
    rw [← heq]
    exact pairIndex_pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role
  dsimp only [setOpenedAllPeers]
  rw [hpi]
  simp

theorem pairSubBit_of_corrupt_eq {n : ℕ} {C : Finset (Fin n)} {hm₁ hm₂ : MultiHComSubState n}
    (hcor : ∀ e role, pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role ∈ C →
      (hm₁ e).bank role = (hm₂ e).bank role)
    {sender : Fin n} (hs : sender ∈ C) (j : Fin n) (hne : sender ≠ j) (slot : ℕ) :
    pairSubBit hm₁ sender j hne slot = pairSubBit hm₂ sender j hne slot := by
  have hmem : pairEmb (pair0 (findPair sender j hne)) (pair1 (findPair sender j hne))
      (pair0_ne_pair1 _) (pairRoleOf sender j) ∈ C := by
    simpa only [pairEmb_findPair_self hne] using hs
  dsimp only [pairSubBit]
  rw [hcor _ _ hmem]

theorem totalBudget_congr_corrupt {n : ℕ} {κ c : ℕ} {C : Finset (Fin n)}
    {s₁ s₂ : MultiHComSimState n} {sF₁ sF₂ : MultiHComState n}
    (hchal : s₁.pub.challenge = s₂.pub.challenge)
    (hcor : ∀ e role, pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role ∈ C →
      (s₁.hm e).bank role = (s₂.hm e).bank role) :
    multiHComTotalBudget κ c C (s₁, sF₁) = multiHComTotalBudget κ c C (s₂, sF₂) := by
  by_cases hcard : (Finset.univ \ C).card ≤ 1
  · simp only [multiHComTotalBudget, hcard, ↓reduceIte]
  · simp only [multiHComTotalBudget, hcard, ↓reduceIte]
    refine Finset.sum_congr rfl fun sender hs => Finset.sum_congr rfl fun id _ => ?_
    have heq : equivocating κ C s₁.hm sender id ↔ equivocating κ C s₂.hm sender id := by
      simp only [equivocating, pairSubBit_of_corrupt_eq hcor hs]
    have hal : alive κ C s₁ sender id ↔ alive κ C s₂ sender id := by
      simp only [alive, hchal, pairSubBit_of_corrupt_eq hcor hs]
    have hkr : kRem κ C s₁ sender id = kRem κ C s₂ sender id := by
      simp only [kRem, hchal]
    dsimp only [slotBudget]
    by_cases ha : alive κ C s₁ sender id
    · have ha2 : alive κ C s₂ sender id := hal.mp ha
      simp only [ha, ha2, not_true_eq_false, ↓reduceIte]
      by_cases he : equivocating κ C s₁.hm sender id
      · have he2 : equivocating κ C s₂.hm sender id := heq.mp he
        simp only [he, he2, ↓reduceIte, hkr]
      · have he2 : ¬ equivocating κ C s₂.hm sender id := fun h => he (heq.mpr h)
        simp only [he, he2, ↓reduceIte]
    · have ha2 : ¬ alive κ C s₂ sender id := fun h => ha (hal.mpr h)
      simp only [ha, ha2, not_false_eq_true, ↓reduceIte]

theorem noBadEquiv_congr_corrupt {n : ℕ} {κ c : ℕ} {C : Finset (Fin n)}
    {s₁ s₂ : MultiHComSimState n}
    (hchal : s₁.pub.challenge = s₂.pub.challenge)
    (hcor : ∀ e role, pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role ∈ C →
      (s₁.hm e).bank role = (s₂.hm e).bank role)
    (hno : ∀ sender ∈ C, ∀ id < c,
      equivocating κ C s₁.hm sender id → alive κ C s₁ sender id → 0 < kRem κ C s₁ sender id) :
    ∀ sender ∈ C, ∀ id < c,
      equivocating κ C s₂.hm sender id → alive κ C s₂ sender id → 0 < kRem κ C s₂ sender id := by
  intro sender hs id hid heq ha
  have heq1 : equivocating κ C s₁.hm sender id := by
    simpa only [equivocating, pairSubBit_of_corrupt_eq hcor hs] using heq
  have ha1 : alive κ C s₁ sender id := by
    simpa only [alive, hchal, pairSubBit_of_corrupt_eq hcor hs] using ha
  have hkr : kRem κ C s₁ sender id = kRem κ C s₂ sender id := by simp only [kRem, hchal]
  exact hkr ▸ hno sender hs id hid heq1 ha1

/-! ### Honest-sender commitment and mask steps (`commitData`, `commitMask`) -/

private theorem realBits_update_dataCommitted {n : ℕ} (κ c : ℕ) (s : MultiHComSimState n)
    (sF : MultiHComState n) (ω : MaskCoins n κ c) (sender : Fin n) (id : ℕ) (b : Bool)
    (hb : (sF.bank sender).bits id = some b) (owner : Fin n) (slot : ℕ) :
    let s' := { s with dataCommitted := Function.update s.dataCommitted (sender, id) true }
    realBits κ c s' sF ω owner slot =
      if owner = sender then
        Function.update (realBits κ c s sF ω owner) (multiHComDataSlot n κ id) (some b) slot
      else realBits κ c s sF ω owner slot := by
  intro s'
  by_cases ho : owner = sender
  · subst ho
    simp only [↓reduceIte]
    by_cases hsl : slot = multiHComDataSlot n κ id
    · subst hsl
      rw [realBits_dataSlot, Function.update_self]
      simp [s', hb]
    · rw [Function.update_of_ne hsl]
      dsimp only [realBits]
      by_cases hrem : slot % (n * (κ + 1) + 1) = 0
      · have hdiv : slot / (n * (κ + 1) + 1) ≠ id := fun hd => by
          apply hsl
          unfold multiHComDataSlot
          have hdm := Nat.div_add_mod slot (n * (κ + 1) + 1)
          rw [hd, hrem, add_zero, Nat.mul_comm] at hdm
          exact hdm.symm
        simp only [hrem, ↓reduceIte, s', Function.update_of_ne (show (owner, _) ≠ (owner, id) from
          fun h => hdiv (Prod.mk.inj h).2)]
      · simp only [hrem, ↓reduceIte]
        rfl
  · simp only [ho, ↓reduceIte]
    dsimp only [realBits]
    by_cases hrem : slot % (n * (κ + 1) + 1) = 0
    · have hne : (owner, slot / (n * (κ + 1) + 1)) ≠ (sender, id) := fun h =>
        ho (Prod.mk.inj h).1
      simp only [hrem, ↓reduceIte, s', Function.update_of_ne hne]
    · simp only [hrem, ↓reduceIte]
      rfl

private theorem realBits_update_maskCommitted {n : ℕ} (κ c : ℕ) (s : MultiHComSimState n)
    (sF : MultiHComState n) (ω : MaskCoins n κ c) (ck : CheckKey n)
    (hid : ck.id < c) (ht : ck.round < κ + 1) (hresp : s.pub.response ck = none) (r : Bool)
    (owner : Fin n) (slot : ℕ) :
    let idx : MaskIdx n κ c := (ck.sender, ⟨ck.id, hid⟩, ck.challenger, ⟨ck.round, ht⟩)
    let s' := { s with maskCommitted := Function.update s.maskCommitted ck true }
    realBits κ c s' sF (Function.update ω idx r) owner slot =
      if owner = ck.sender then
        Function.update (realBits κ c s sF ω owner)
          (multiHComMaskSlot κ ck.id ck.challenger ck.round) (some r) slot
      else realBits κ c s sF ω owner slot := by
  intro idx s'
  have hmbEq : ∀ ck', ck' ≠ ck →
      realMaskBit κ c s' sF (Function.update ω idx r) ck' = realMaskBit κ c s sF ω ck' := by
    intro ck' hne
    dsimp only [realMaskBit]
    have hmc : s'.maskCommitted ck' = s.maskCommitted ck' := by
      simp [s', Function.update_of_ne hne]
    simp only [hmc]
    split_ifs with h
    · cases s.pub.challenge ck' <;> cases s.pub.response ck' <;> try rfl
      · have hidx : (ck'.sender, ⟨ck'.id, h.1⟩, ck'.challenger, ⟨ck'.round, h.2.1⟩) ≠ idx := by
          intro he
          apply hne
          rcases ck' with ⟨s1, i1, k1, t1⟩
          rcases ck with ⟨s2, i2, k2, t2⟩
          simp only [idx, Prod.mk.injEq, Fin.mk.injEq] at he
          rcases he with ⟨rfl, rfl, rfl, rfl⟩
          rfl
        exact Function.update_of_ne hidx r ω
      · have hidx : (ck'.sender, ⟨ck'.id, h.1⟩, ck'.challenger, ⟨ck'.round, h.2.1⟩) ≠ idx := by
          intro he
          apply hne
          rcases ck' with ⟨s1, i1, k1, t1⟩
          rcases ck with ⟨s2, i2, k2, t2⟩
          simp only [idx, Prod.mk.injEq, Fin.mk.injEq] at he
          rcases he with ⟨rfl, rfl, rfl, rfl⟩
          rfl
        exact Function.update_of_ne hidx r ω
      · have hidx : (ck'.sender, ⟨ck'.id, h.1⟩, ck'.challenger, ⟨ck'.round, h.2.1⟩) ≠ idx := by
          intro he
          apply hne
          rcases ck' with ⟨s1, i1, k1, t1⟩
          rcases ck with ⟨s2, i2, k2, t2⟩
          simp only [idx, Prod.mk.injEq, Fin.mk.injEq] at he
          rcases he with ⟨rfl, rfl, rfl, rfl⟩
          rfl
        exact Function.update_of_ne hidx r ω
    · rfl
  have hmbSelf : realMaskBit κ c s' sF (Function.update ω idx r) ck = r := by
    dsimp only [realMaskBit]
    have hc : ck.id < c ∧ ck.round < κ + 1 ∧ s'.maskCommitted ck = true := ⟨hid, ht, by simp [s']⟩
    rw [dite_eq_left hc]
    cases s.pub.challenge ck <;> simp [s', hresp, idx]
  by_cases ho : owner = ck.sender
  · subst ho
    simp only [↓reduceIte]
    by_cases hsl : slot = multiHComMaskSlot κ ck.id ck.challenger ck.round
    · subst hsl
      rw [realBits_maskSlot _ _ _ _ _ _ _ _ ht, Function.update_self]
      simp [s', hmbSelf]
    · rw [Function.update_of_ne hsl]
      dsimp only [realBits]
      by_cases hrem : slot % (n * (κ + 1) + 1) = 0
      · simp only [hrem, ↓reduceIte]
        rfl
      · simp only [hrem, ↓reduceIte]
        by_cases hk : (slot % (n * (κ + 1) + 1) - 1) / (κ + 1) < n
        · rw [dite_eq_left hk, dite_eq_left hk]
          let ck' : CheckKey n := ⟨ck.sender, slot / (n * (κ + 1) + 1),
            ⟨(slot % (n * (κ + 1) + 1) - 1) / (κ + 1), hk⟩,
            (slot % (n * (κ + 1) + 1) - 1) % (κ + 1)⟩
          have hneCk : ck' ≠ ck := by
            intro he
            apply hsl
            have hidEq : slot / (n * (κ + 1) + 1) = ck.id := congrArg CheckKey.id he
            have hkEq : (slot % (n * (κ + 1) + 1) - 1) / (κ + 1) = ck.challenger.val :=
              congrArg (Fin.val ∘ CheckKey.challenger) he
            have htEq : (slot % (n * (κ + 1) + 1) - 1) % (κ + 1) = ck.round :=
              congrArg CheckKey.round he
            have hdm1 := Nat.div_add_mod slot (n * (κ + 1) + 1)
            have hdm2 := Nat.div_add_mod (slot % (n * (κ + 1) + 1) - 1) (κ + 1)
            have hpos : 1 ≤ slot % (n * (κ + 1) + 1) := Nat.pos_of_ne_zero hrem
            have hremEq : slot % (n * (κ + 1) + 1) =
                (κ + 1) * ck.challenger.val + ck.round + 1 := by
              rw [← hkEq, ← htEq, hdm2, Nat.sub_add_cancel hpos]
            unfold multiHComMaskSlot
            rw [← hdm1, hidEq, hremEq]
            ring
          change (if s'.maskCommitted ck' = true then
              some (realMaskBit κ c s' sF (Function.update ω idx r) ck') else none) =
            (if s.maskCommitted ck' = true then some (realMaskBit κ c s sF ω ck') else none)
          simp only [s', Function.update_of_ne hneCk]
          split_ifs
          · exact congrArg some (hmbEq ck' hneCk)
          · rfl
        · rw [dite_eq_right hk, dite_eq_right hk]
  · simp only [ho, ↓reduceIte]
    dsimp only [realBits]
    by_cases hrem : slot % (n * (κ + 1) + 1) = 0
    · simp only [hrem, ↓reduceIte]
      rfl
    · simp only [hrem, ↓reduceIte]
      by_cases hk : (slot % (n * (κ + 1) + 1) - 1) / (κ + 1) < n
      · rw [dite_eq_left hk, dite_eq_left hk]
        let ck' : CheckKey n := ⟨owner, slot / (n * (κ + 1) + 1),
          ⟨(slot % (n * (κ + 1) + 1) - 1) / (κ + 1), hk⟩,
          (slot % (n * (κ + 1) + 1) - 1) % (κ + 1)⟩
        have hneCk : ck' ≠ ck := fun he => ho (congrArg CheckKey.sender he)
        change (if s'.maskCommitted ck' = true then
            some (realMaskBit κ c s' sF (Function.update ω idx r) ck') else none) =
          (if s.maskCommitted ck' = true then some (realMaskBit κ c s sF ω ck') else none)
        simp only [s', Function.update_of_ne hneCk]
        split_ifs
        · exact congrArg some (hmbEq ck' hneCk)
        · rfl
      · rw [dite_eq_right hk, dite_eq_right hk]

/-- Step discharge for `.outer (.commitData sender id)`. -/
theorem closeTo_step_multiHCom_outer_commitData {n : ℕ} {β : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (sender : Fin n) (id : ℕ)
    (s : MultiHComSimState n) (sF : MultiHComState n) (hInv : MultiHComInv κ (cap κ) C s sF)
    (k₁ : MultiHComRealR n × MultiHComRealState n → PMF β)
    (k₂ : MultiHComRealR n × MultiHComIdealState n → PMF β)
    (hk : ∀ r st'', MultiHComInv κ (cap κ) C st''.1 st''.2 →
      CloseTo ((multiHComKernel κ (cap κ) C st'').bind fun t => k₁ (r, t)) (k₂ (r, st''))
        (multiHComTotalBudget κ (cap κ) C st'')) :
    CloseTo ((multiHComKernel κ (cap κ) C (s, sF)).bind fun t =>
        (Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
          (.inr (.inr (.outer (.commitData sender id))))).run t)).bind k₁)
      ((Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol
          (multiHComSim n cap) κ C).handle
          (.inr (.inr (.outer (.commitData sender id))))).run (s, sF))).bind k₂)
      (multiHComTotalBudget κ (cap κ) C (s, sF)) := by
  by_cases hcond : (sender ∉ C && id < cap κ && !s.dataCommitted (sender, id)) = true
  · have hparts : sender ∉ C ∧ id < cap κ ∧ s.dataCommitted (sender, id) = false := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
      exact ⟨hcond.1.1, hcond.1.2, hcond.2⟩
    cases hb : (sF.bank sender).bits id with
    | none =>
      refine closeTo_step_outer_of_det cap κ C (.commitData sender id)
        (r := .ack) (s' := s) (sF' := sF) (fun ω => ?_) ?_ hInv le_rfl hk
      · dsimp only [multiHComRealNetStep, mkRealMultiHCom, mkRealParty]
        simp [hparts.1, hparts.2.1, hparts.2.2, hb]
      · dsimp only [multiHComIdealNetStep, MultiHComState.stepBackdoor]
        rw [ite_eq_left hcond]
        simp [hb]
    | some b =>
      let hm' := applySenderAllPeers sender (.commit (multiHComDataSlot n κ id) false) s.hm
      let s' : MultiHComSimState n :=
        { s with dataCommitted := Function.update s.dataCommitted (sender, id) true, hm := hm' }
      have hcor : ∀ e role, pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role ∈ C →
          (s'.hm e).bank role = (s.hm e).bank role := fun e role hrole =>
        applySenderAllPeers_bank_of_ne sender _ s.hm e role (fun h => hparts.1 (h ▸ hrole))
      have hbitsMono : ∀ e role sl b0,
          ((s.hm e).bank role).bits sl = some b0 → ((s'.hm e).bank role).bits sl = some b0 := by
        intro e role sl b0 hb0
        by_cases ho : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = sender
        · rw [show (s'.hm e).bank role = (((s.hm e).bank role).stepSender
              (.commit (multiHComDataSlot n κ id) false)).2 from
            applySenderAllPeers_bank_of_eq sender _ s.hm e role ho (Or.inl ⟨_, _, rfl⟩)]
          dsimp only [HComState.stepSender]
          split_ifs with hc
          · have hne : sl ≠ multiHComDataSlot n κ id := fun h => by
              subst h
              simp [hb0] at hc
            simpa [hne] using hb0
          · exact hb0
        · rw [applySenderAllPeers_bank_of_ne sender _ s.hm e role ho]
          exact hb0
      have hInv' : MultiHComInv κ (cap κ) C s' sF :=
        { hInv with
          capHm := fun e role => by
            by_cases ho : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = sender
            · rw [show (s'.hm e).bank role = (((s.hm e).bank role).stepSender _).2 from
                applySenderAllPeers_bank_of_eq sender _ s.hm e role ho (Or.inl ⟨_, _, rfl⟩)]
              dsimp only [HComState.stepSender]
              split_ifs <;> exact hInv.capHm e role
            · rw [applySenderAllPeers_bank_of_ne sender _ s.hm e role ho]
              exact hInv.capHm e role
          hmCorruptOpen := fun e role hrole slots v hv => by
            rw [hcor e role hrole] at hv ⊢
            exact hInv.hmCorruptOpen e role hrole slots v hv
          hmComDel := fun e role sl hc => by
            by_cases ho : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = sender
            · have hcd : ((s.hm e).bank role).comDelivered sl = true := by
                rw [show (s'.hm e).bank role = (((s.hm e).bank role).stepSender _).2 from
                  applySenderAllPeers_bank_of_eq sender _ s.hm e role ho
                    (Or.inl ⟨_, _, rfl⟩)] at hc
                dsimp only [HComState.stepSender] at hc
                split_ifs at hc <;> exact hc
              obtain ⟨b0, hb0⟩ := Option.isSome_iff_exists.mp (hInv.hmComDel e role sl hcd)
              rw [hbitsMono e role sl b0 hb0]
              rfl
            · rw [applySenderAllPeers_bank_of_ne sender _ s.hm e role ho] at hc ⊢
              exact hInv.hmComDel e role sl hc
          hmOpenDel := fun e role ids ho => by
            by_cases hown : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = sender
            · rw [show (s'.hm e).bank role = (((s.hm e).bank role).stepSender _).2 from
                applySenderAllPeers_bank_of_eq sender _ s.hm e role hown
                  (Or.inl ⟨_, _, rfl⟩)] at ho ⊢
              dsimp only [HComState.stepSender] at ho ⊢
              split_ifs at ho ⊢ <;> exact hInv.hmOpenDel e role ids ho
            · rw [applySenderAllPeers_bank_of_ne sender _ s.hm e role hown] at ho ⊢
              exact hInv.hmOpenDel e role ids ho
          dataCom := fun sender' id' hs' hdc => by
            by_cases he : (sender', id') = (sender, id)
            · rcases Prod.mk.inj he with ⟨rfl, rfl⟩
              exact ⟨hparts.2.1, by simp [hb]⟩
            · exact hInv.dataCom sender' id' hs' (by simpa [s', he] using hdc)
          maskCom := fun ck hs' hmc => by
            have h0 := hInv.maskCom ck hs' hmc
            by_cases he : (ck.sender, ck.id) = (sender, id)
            · exact ⟨h0.1, by simp [s', he]⟩
            · exact ⟨h0.1, by simpa [s', he] using h0.2⟩
          respHon := fun ck z hs' hr => by
            have h0 := hInv.respHon ck z hs' hr
            by_cases he : (ck.sender, ck.id) = (sender, id)
            · exact ⟨h0.1, h0.2.1, by simp [s', he], h0.2.2.2⟩
            · exact ⟨h0.1, h0.2.1, by simpa [s', he] using h0.2.2.1, h0.2.2.2⟩
          openSent := fun sender' ids hs' hos => by
            have h0 := hInv.openSent sender' ids hs' hos
            refine ⟨h0.1, List.all_eq_true.mpr fun j hj => ?_⟩
            have hj0 := List.all_eq_true.mp h0.2 j hj
            by_cases he : (sender', j) = (sender, id)
            · simp [s', he]
            · simpa [s', he] using hj0
          honBits := fun e role hrole slot => by
            have hrbEq : realBits κ (cap κ) s' sF (fun _ => false)
                (pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role) slot =
              realBits κ (cap κ)
                { s with dataCommitted := Function.update s.dataCommitted (sender, id) true }
                sF (fun _ => false)
                (pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role) slot := rfl
            rw [hrbEq, realBits_update_dataCommitted κ (cap κ) s sF _ sender id b hb]
            by_cases ho : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = sender
            · simp only [ho, ↓reduceIte]
              rw [show (s'.hm e).bank role = (((s.hm e).bank role).stepSender
                    (.commit (multiHComDataSlot n κ id) false)).2 from
                applySenderAllPeers_bank_of_eq sender _ s.hm e role ho (Or.inl ⟨_, _, rfl⟩)]
              have hlt : multiHComDataSlot n κ id < ((s.hm e).bank role).cap := by
                rw [hInv.capHm e role]
                exact multiHComDataSlot_lt hparts.2.1
              have hnone : (((s.hm e).bank role).bits
                  (multiHComDataSlot n κ id)).isNone = true := by
                have his := hInv.honBits e role hrole (multiHComDataSlot n κ id)
                rw [ho, realBits_dataSlot, hparts.2.2] at his
                cases hbit : ((s.hm e).bank role).bits (multiHComDataSlot n κ id) <;>
                  simp [hbit] at his ⊢
              simp only [HComState.stepSender, hlt, hnone, decide_true, Bool.and_self, ↓reduceIte]
              by_cases hsl : slot = multiHComDataSlot n κ id
              · subst hsl
                simp
              · simp only [Function.update_of_ne hsl]
                simpa only [ho] using hInv.honBits e role hrole slot
            · simp only [ho, ↓reduceIte]
              rw [applySenderAllPeers_bank_of_ne sender _ s.hm e role ho]
              exact hInv.honBits e role hrole slot
          honOpened := fun e role hrole slots v hv => by
            by_cases ho : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = sender
            · rw [show (s'.hm e).bank role = (((s.hm e).bank role).stepSender _).2 from
                applySenderAllPeers_bank_of_eq sender _ s.hm e role ho (Or.inl ⟨_, _, rfl⟩)] at hv
              dsimp only [HComState.stepSender] at hv
              split_ifs at hv <;> exact hInv.honOpened e role hrole slots v hv
            · rw [applySenderAllPeers_bank_of_ne sender _ s.hm e role ho] at hv
              exact hInv.honOpened e role hrole slots v hv
          ackMaskInv := fun vk hv hne ha => by
            obtain ⟨hval, hne', h1, h2⟩ := hInv.ackMaskInv vk hv hne ha
            obtain ⟨b1, hb1⟩ := Option.isSome_iff_exists.mp h1
            obtain ⟨b2, hb2⟩ := Option.isSome_iff_exists.mp h2
            refine ⟨hval, hne', ?_, ?_⟩
            · dsimp only [pairSubBit] at hb1 ⊢
              rw [hbitsMono _ _ _ _ hb1]
              rfl
            · dsimp only [pairSubBit] at hb2 ⊢
              rw [hbitsMono _ _ _ _ hb2]
              rfl
          verCheckInv := fun vk hv hne hve => by
            obtain ⟨hval, ch, z, hch, hz, hne', hop⟩ := hInv.verCheckInv vk hv hne hve
            refine ⟨hval, ch, z, hch, hz, hne', ?_⟩
            by_cases ho : pairEmb (pair0 (findPair vk.check.sender vk.verifier hne'))
                (pair1 (findPair vk.check.sender vk.verifier hne')) (pair0_ne_pair1 _)
                (pairRoleOf vk.check.sender vk.verifier) = sender
            · rw [show (s'.hm _).bank _ = (((s.hm _).bank _).stepSender _).2 from
                applySenderAllPeers_bank_of_eq sender _ s.hm _ _ ho (Or.inl ⟨_, _, rfl⟩)]
              dsimp only [HComState.stepSender]
              split_ifs <;> exact hop
            · rw [applySenderAllPeers_bank_of_ne sender _ s.hm _ _ ho]
              exact hop
          corruptBitWitness := fun sender' hs' id' b' hb' => by
            obtain ⟨r0, hr0, hne, hbit⟩ := hInv.corruptBitWitness sender' hs' id' b' hb'
            exact ⟨r0, hr0, hne, (pairSubBit_of_corrupt_eq hcor hs' r0 hne _).trans hbit⟩
          corruptComMatch := fun sender' hs' id' r hr hc => by
            obtain ⟨hid', hne, hbit⟩ := hInv.corruptComMatch sender' hs' id' r hr hc
            exact ⟨hid', hne, hbit.trans (pairSubBit_of_corrupt_eq hcor hs' r hne _).symm⟩
          noBadEquiv := noBadEquiv_congr_corrupt (s₁ := s) (s₂ := s') (c := cap κ) rfl
            (fun e r h => (hcor e r h).symm) hInv.noBadEquiv }
      have hbud : multiHComTotalBudget κ (cap κ) C (s', sF) ≤
          multiHComTotalBudget κ (cap κ) C (s, sF) :=
        le_of_eq (totalBudget_congr_corrupt rfl hcor)
      refine closeTo_step_outer_of_det cap κ C (.commitData sender id)
        (r := .ack) (s' := s') (sF' := sF) (fun ω => ?_) ?_ hInv' hbud hk
      · dsimp only [multiHComRealNetStep, mkRealMultiHCom]
        have hcR : (sender ∉ C && id < cap κ &&
            !(mkRealParty κ (cap κ) C s sF ω sender).dataCommitted id) = true := by
          simpa [mkRealParty, hparts.1] using hcond
        have hbR : (mkRealParty κ (cap κ) C s sF ω sender).localBit id = some b := by
          simpa [mkRealParty, hparts.1] using hb
        simp only [hcR, ↓reduceIte, hbR]
        refine congrArg PMF.pure (Prod.ext rfl (Prod.ext ?_ ?_))
        · refine MultiHComHybridState.ext (funext fun j => ?_) rfl
          by_cases hj : j = sender
          · subst hj
            refine MultiHComPartyState.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · funext x
              simp [MultiHComHybridState.updParty, mkRealParty, hparts.1]
            · funext x
              simp [MultiHComHybridState.updParty, mkRealParty, hparts.1]
            · funext x
              by_cases hx : x = id <;> simp [MultiHComHybridState.updParty, mkRealParty,
                hparts.1, s', hx]
            · funext x
              simp [MultiHComHybridState.updParty, mkRealParty, hparts.1, s']
            · funext x
              simp [MultiHComHybridState.updParty, mkRealParty, hparts.1, s', realMaskBit]
            · funext x
              simp [MultiHComHybridState.updParty, mkRealParty, hparts.1, s']
            · funext x
              simp [MultiHComHybridState.updParty, mkRealParty, hparts.1]
            · funext x
              simp [MultiHComHybridState.updParty, mkRealParty, hparts.1]
            · funext x
              simp [MultiHComHybridState.updParty, mkRealParty, hparts.1]
          · by_cases hjC : j ∈ C
            · simp [MultiHComHybridState.updParty, Function.update_of_ne hj, mkRealParty, hjC]
            · refine MultiHComPartyState.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
              · funext x
                simp [MultiHComHybridState.updParty, Function.update_of_ne hj, mkRealParty, hjC]
              · funext x
                simp [MultiHComHybridState.updParty, Function.update_of_ne hj, mkRealParty, hjC]
              · funext x
                have hne : (j, x) ≠ (sender, id) := fun h => hj (Prod.mk.inj h).1
                simp [MultiHComHybridState.updParty, Function.update_of_ne hj, mkRealParty, hjC,
                  s', hne]
              · funext x
                simp [MultiHComHybridState.updParty, Function.update_of_ne hj, mkRealParty, hjC, s']
              · funext x
                simp [MultiHComHybridState.updParty, Function.update_of_ne hj, mkRealParty, hjC,
                  s', realMaskBit]
              · funext x
                simp [MultiHComHybridState.updParty, Function.update_of_ne hj, mkRealParty, hjC, s']
              · funext x
                simp [MultiHComHybridState.updParty, Function.update_of_ne hj, mkRealParty, hjC]
              · funext x
                simp [MultiHComHybridState.updParty, Function.update_of_ne hj, mkRealParty, hjC]
              · funext x
                simp [MultiHComHybridState.updParty, Function.update_of_ne hj, mkRealParty, hjC]
        · funext e
          refine congrArg HCom2State.mk (funext fun role => ?_)
          by_cases ho : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = sender
          · erw [applySenderAllPeers_bank_of_eq sender _ _ e role ho (Or.inl ⟨_, _, rfl⟩)]
            dsimp only [mkRealHm, mkRealBank]
            rw [ite_eq_right (ho ▸ hparts.1), ite_eq_right (ho ▸ hparts.1)]
            have hlt : multiHComDataSlot n κ id < ((s.hm e).bank role).cap := by
              rw [hInv.capHm e role]
              exact multiHComDataSlot_lt hparts.2.1
            have hnone : (realBits κ (cap κ) s sF ω sender (multiHComDataSlot n κ id)).isNone =
                true := by simp [realBits_dataSlot, hparts.2.2]
            have hnoneS : (((s.hm e).bank role).bits (multiHComDataSlot n κ id)).isNone = true := by
              have his := hInv.honBits e role (ho ▸ hparts.1) (multiHComDataSlot n κ id)
              rw [ho, realBits_dataSlot, hparts.2.2] at his
              cases hbit : ((s.hm e).bank role).bits (multiHComDataSlot n κ id) <;>
                simp [hbit] at his ⊢
            rw [applySenderAllPeers_bank_of_eq sender _ s.hm e role ho (Or.inl ⟨_, _, rfl⟩)]
            simp only [ho, HComState.stepSender, hlt, hnone, hnoneS, decide_true, Bool.and_self,
              ↓reduceIte]
            congr 1
            funext slot
            exact ((realBits_update_dataCommitted κ (cap κ) s sF ω sender id b hb sender slot).trans
              (by simp)).symm
          · erw [applySenderAllPeers_bank_of_ne sender _ _ e role ho]
            dsimp only [mkRealHm, mkRealBank]
            rw [applySenderAllPeers_bank_of_ne sender _ s.hm e role ho]
            split_ifs
            · rfl
            · congr 1
              funext slot
              exact ((realBits_update_dataCommitted κ (cap κ) s sF ω sender id b hb _ slot).trans
                (by simp [ho])).symm
      · dsimp only [multiHComIdealNetStep, MultiHComState.stepBackdoor]
        simp only [hcond, ↓reduceIte, hb, Option.isSome_some]
        rfl
  · refine closeTo_step_outer_of_det cap κ C (.commitData sender id)
      (r := .ack) (s' := s) (sF' := sF) (fun ω => ?_) ?_ hInv le_rfl hk
    · dsimp only [multiHComRealNetStep, mkRealMultiHCom]
      have hcR : (sender ∉ C && id < cap κ &&
          !(mkRealParty κ (cap κ) C s sF ω sender).dataCommitted id) ≠ true := by
        by_cases hs : sender ∈ C
        · simp [hs]
        · simpa [mkRealParty, hs] using hcond
      rw [ite_eq_right hcR]
    · dsimp only [multiHComIdealNetStep]
      rw [ite_eq_right hcond]

private theorem realMaskBit_update_maskCommitted_ne {n : ℕ} (κ c : ℕ) (s : MultiHComSimState n)
    (sF : MultiHComState n) (ω : MaskCoins n κ c) (ck : CheckKey n)
    (hid : ck.id < c) (ht : ck.round < κ + 1) (r : Bool) {ck' : CheckKey n} (hne : ck' ≠ ck) :
    let idx : MaskIdx n κ c := (ck.sender, ⟨ck.id, hid⟩, ck.challenger, ⟨ck.round, ht⟩)
    let s' := { s with maskCommitted := Function.update s.maskCommitted ck true }
    realMaskBit κ c s' sF (Function.update ω idx r) ck' = realMaskBit κ c s sF ω ck' := by
  intro idx s'
  dsimp only [realMaskBit]
  have hmc : s'.maskCommitted ck' = s.maskCommitted ck' := by simp [s', Function.update_of_ne hne]
  simp only [hmc]
  split_ifs with h
  · have hidx : (ck'.sender, ⟨ck'.id, h.1⟩, ck'.challenger, ⟨ck'.round, h.2.1⟩) ≠ idx := by
      intro he
      apply hne
      rcases ck' with ⟨s1, i1, k1, t1⟩
      rcases ck with ⟨s2, i2, k2, t2⟩
      simp only [idx, Prod.mk.injEq, Fin.mk.injEq] at he
      rcases he with ⟨rfl, rfl, rfl, rfl⟩
      rfl
    cases s.pub.challenge ck' <;> cases s.pub.response ck' <;>
      first | rfl | exact Function.update_of_ne hidx r ω
  · rfl

private theorem inv_outer_commitMask {n : ℕ} {κ c : ℕ} {C : Finset (Fin n)}
    {s : MultiHComSimState n} {sF : MultiHComState n} (hInv : MultiHComInv κ c C s sF)
    (ck : CheckKey n) (hs : ck.sender ∉ C) (hval : ck.valid κ c = true)
    (hdc : s.dataCommitted (ck.sender, ck.id) = true) (hmc0 : s.maskCommitted ck = false) :
    let hm' := applySenderAllPeers ck.sender
      (.commit (multiHComMaskSlot κ ck.id ck.challenger ck.round) false) s.hm
    let s' : MultiHComSimState n :=
      { s with maskCommitted := Function.update s.maskCommitted ck true, hm := hm' }
    MultiHComInv κ c C s' sF := by
  intro hm' s'
  have hid : ck.id < c := by
    simp only [CheckKey.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
    exact hval.1.1
  have ht : ck.round < κ + 1 := by
    simp only [CheckKey.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
    exact hval.2
  have hcor : ∀ e role, pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role ∈ C →
      (s'.hm e).bank role = (s.hm e).bank role := fun e role hrole =>
    applySenderAllPeers_bank_of_ne ck.sender _ s.hm e role (fun h => hs (h ▸ hrole))
  have hresp : s.pub.response ck = none := by
    cases hr : s.pub.response ck with
    | none => rfl
    | some z =>
      have hm1 := (hInv.respHon ck z hs hr).2.2.2
      rw [hmc0] at hm1
      cases hm1
  have hbitsMono : ∀ e role sl b0,
      ((s.hm e).bank role).bits sl = some b0 → ((s'.hm e).bank role).bits sl = some b0 := by
    intro e role sl b0 hb0
    by_cases ho : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = ck.sender
    · rw [show (s'.hm e).bank role = (((s.hm e).bank role).stepSender _).2 from
        applySenderAllPeers_bank_of_eq ck.sender _ s.hm e role ho (Or.inl ⟨_, _, rfl⟩)]
      dsimp only [HComState.stepSender]
      split_ifs with hc
      · have hne : sl ≠ multiHComMaskSlot κ ck.id ck.challenger ck.round := fun h => by
          subst h
          simp [hb0] at hc
        simpa [hne] using hb0
      · exact hb0
    · rw [applySenderAllPeers_bank_of_ne ck.sender _ s.hm e role ho]
      exact hb0
  refine { hInv with
    capHm := fun e role => by
      by_cases ho : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = ck.sender
      · rw [show (s'.hm e).bank role = (((s.hm e).bank role).stepSender _).2 from
          applySenderAllPeers_bank_of_eq ck.sender _ s.hm e role ho (Or.inl ⟨_, _, rfl⟩)]
        dsimp only [HComState.stepSender]
        split_ifs <;> exact hInv.capHm e role
      · rw [applySenderAllPeers_bank_of_ne ck.sender _ s.hm e role ho]
        exact hInv.capHm e role
    hmCorruptOpen := fun e role hrole slots v hv => by
      rw [hcor e role hrole] at hv ⊢
      exact hInv.hmCorruptOpen e role hrole slots v hv
    hmComDel := fun e role sl hc => by
      by_cases ho : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = ck.sender
      · have hcd : ((s.hm e).bank role).comDelivered sl = true := by
          rw [show (s'.hm e).bank role = (((s.hm e).bank role).stepSender _).2 from
            applySenderAllPeers_bank_of_eq ck.sender _ s.hm e role ho (Or.inl ⟨_, _, rfl⟩)] at hc
          dsimp only [HComState.stepSender] at hc
          split_ifs at hc <;> exact hc
        obtain ⟨b0, hb0⟩ := Option.isSome_iff_exists.mp (hInv.hmComDel e role sl hcd)
        rw [hbitsMono e role sl b0 hb0]
        rfl
      · rw [applySenderAllPeers_bank_of_ne ck.sender _ s.hm e role ho] at hc ⊢
        exact hInv.hmComDel e role sl hc
    hmOpenDel := fun e role ids ho => by
      by_cases hown : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = ck.sender
      · rw [show (s'.hm e).bank role = (((s.hm e).bank role).stepSender _).2 from
          applySenderAllPeers_bank_of_eq ck.sender _ s.hm e role hown (Or.inl ⟨_, _, rfl⟩)] at ho ⊢
        dsimp only [HComState.stepSender] at ho ⊢
        split_ifs at ho ⊢ <;> exact hInv.hmOpenDel e role ids ho
      · rw [applySenderAllPeers_bank_of_ne ck.sender _ s.hm e role hown] at ho ⊢
        exact hInv.hmOpenDel e role ids ho
    maskCom := fun ck' hs' hmc => by
      by_cases he : ck' = ck
      · subst he
        exact ⟨hval, hdc⟩
      · exact hInv.maskCom ck' hs' (by simpa [s', he] using hmc)
    respHon := fun ck' z hs' hr => by
      have h0 := hInv.respHon ck' z hs' hr
      by_cases he : ck' = ck
      · exact ⟨h0.1, h0.2.1, h0.2.2.1, by simp [s', he]⟩
      · exact ⟨h0.1, h0.2.1, h0.2.2.1, by simpa [s', he] using h0.2.2.2⟩
    honBits := fun e role hrole slot => by
      let idx : MaskIdx n κ c := (ck.sender, ⟨ck.id, hid⟩, ck.challenger, ⟨ck.round, ht⟩)
      have hrb := realBits_update_maskCommitted κ c s sF (fun _ => false) ck hid ht hresp false
        (pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role) slot
      have hisEq : (realBits κ c s' sF (fun _ => false)
            (pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role) slot).isSome =
          (realBits κ c { s with maskCommitted := Function.update s.maskCommitted ck true } sF
            (Function.update (fun _ => false) idx false)
            (pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role) slot).isSome := by
        have h1 : realBits κ c s' sF (fun _ => false)
            (pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role) slot =
          realBits κ c { s with maskCommitted := Function.update s.maskCommitted ck true } sF
            (Function.update (fun _ => false) idx false)
            (pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role) slot := by
          have hupd : Function.update (fun _ : MaskIdx n κ c => false) idx false =
              fun _ => false := Function.update_eq_self _ _
          rw [hupd]
          rfl
        rw [h1]
      rw [hisEq, hrb]
      by_cases ho : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = ck.sender
      · simp only [ho, ↓reduceIte]
        rw [show (s'.hm e).bank role = (((s.hm e).bank role).stepSender _).2 from
          applySenderAllPeers_bank_of_eq ck.sender _ s.hm e role ho (Or.inl ⟨_, _, rfl⟩)]
        have hlt : multiHComMaskSlot κ ck.id ck.challenger ck.round < ((s.hm e).bank role).cap := by
          rw [hInv.capHm e role]
          exact multiHComMaskSlot_lt hid ck.challenger ht
        have hnone : (((s.hm e).bank role).bits
            (multiHComMaskSlot κ ck.id ck.challenger ck.round)).isNone = true := by
          have his := hInv.honBits e role hrole (multiHComMaskSlot κ ck.id ck.challenger ck.round)
          rw [ho, realBits_maskSlot _ _ _ _ _ _ _ _ ht, hmc0] at his
          cases hbit : ((s.hm e).bank role).bits
              (multiHComMaskSlot κ ck.id ck.challenger ck.round) <;> simp [hbit] at his ⊢
        simp only [HComState.stepSender, hlt, hnone, decide_true, Bool.and_self, ↓reduceIte]
        by_cases hsl : slot = multiHComMaskSlot κ ck.id ck.challenger ck.round
        · subst hsl
          simp
        · simp only [Function.update_of_ne hsl]
          simpa only [ho] using hInv.honBits e role hrole slot
      · simp only [ho, ↓reduceIte]
        rw [applySenderAllPeers_bank_of_ne ck.sender _ s.hm e role ho]
        exact hInv.honBits e role hrole slot
    honOpened := fun e role hrole slots v hv => by
      by_cases ho : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = ck.sender
      · rw [show (s'.hm e).bank role = (((s.hm e).bank role).stepSender _).2 from
          applySenderAllPeers_bank_of_eq ck.sender _ s.hm e role ho (Or.inl ⟨_, _, rfl⟩)] at hv
        dsimp only [HComState.stepSender] at hv
        split_ifs at hv <;> exact hInv.honOpened e role hrole slots v hv
      · rw [applySenderAllPeers_bank_of_ne ck.sender _ s.hm e role ho] at hv
        exact hInv.honOpened e role hrole slots v hv
    ackMaskInv := fun vk hv hne ha => by
      obtain ⟨hval, hne', h1, h2⟩ := hInv.ackMaskInv vk hv hne ha
      obtain ⟨b1, hb1⟩ := Option.isSome_iff_exists.mp h1
      obtain ⟨b2, hb2⟩ := Option.isSome_iff_exists.mp h2
      refine ⟨hval, hne', ?_, ?_⟩
      · dsimp only [pairSubBit] at hb1 ⊢
        rw [hbitsMono _ _ _ _ hb1]
        rfl
      · dsimp only [pairSubBit] at hb2 ⊢
        rw [hbitsMono _ _ _ _ hb2]
        rfl
    verCheckInv := fun vk hv hne hve => by
      obtain ⟨hval, ch, z, hch, hz, hne', hop⟩ := hInv.verCheckInv vk hv hne hve
      refine ⟨hval, ch, z, hch, hz, hne', ?_⟩
      by_cases ho : pairEmb (pair0 (findPair vk.check.sender vk.verifier hne'))
          (pair1 (findPair vk.check.sender vk.verifier hne')) (pair0_ne_pair1 _)
          (pairRoleOf vk.check.sender vk.verifier) = ck.sender
      · rw [show (s'.hm _).bank _ = (((s.hm _).bank _).stepSender _).2 from
          applySenderAllPeers_bank_of_eq ck.sender _ s.hm _ _ ho (Or.inl ⟨_, _, rfl⟩)]
        dsimp only [HComState.stepSender]
        split_ifs <;> exact hop
      · rw [applySenderAllPeers_bank_of_ne ck.sender _ s.hm _ _ ho]
        exact hop
    corruptBitWitness := fun sender' hs' id' b' hb' => by
      obtain ⟨r0, hr0, hne, hbit⟩ := hInv.corruptBitWitness sender' hs' id' b' hb'
      exact ⟨r0, hr0, hne, (pairSubBit_of_corrupt_eq hcor hs' r0 hne _).trans hbit⟩
    corruptComMatch := fun sender' hs' id' r hr hc => by
      obtain ⟨hid', hne, hbit⟩ := hInv.corruptComMatch sender' hs' id' r hr hc
      exact ⟨hid', hne, hbit.trans (pairSubBit_of_corrupt_eq hcor hs' r hne _).symm⟩
    noBadEquiv := noBadEquiv_congr_corrupt (s₁ := s) (s₂ := s') (c := c) rfl
      (fun e r h => (hcor e r h).symm) hInv.noBadEquiv }

/-- Step discharge for `.outer (.commitMask ck)` using uniform mask-coin update invariance. -/
theorem closeTo_step_multiHCom_outer_commitMask {n : ℕ} {β : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (ck : CheckKey n)
    (s : MultiHComSimState n) (sF : MultiHComState n) (hInv : MultiHComInv κ (cap κ) C s sF)
    (k₁ : MultiHComRealR n × MultiHComRealState n → PMF β)
    (k₂ : MultiHComRealR n × MultiHComIdealState n → PMF β)
    (hk : ∀ r st'', MultiHComInv κ (cap κ) C st''.1 st''.2 →
      CloseTo ((multiHComKernel κ (cap κ) C st'').bind fun t => k₁ (r, t)) (k₂ (r, st''))
        (multiHComTotalBudget κ (cap κ) C st'')) :
    CloseTo ((multiHComKernel κ (cap κ) C (s, sF)).bind fun t =>
        (Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
          (.inr (.inr (.outer (.commitMask ck))))).run t)).bind k₁)
      ((Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol
          (multiHComSim n cap) κ C).handle
          (.inr (.inr (.outer (.commitMask ck))))).run (s, sF))).bind k₂)
      (multiHComTotalBudget κ (cap κ) C (s, sF)) := by
  by_cases hcond : (ck.sender ∉ C && ck.valid κ (cap κ) &&
      s.dataCommitted (ck.sender, ck.id) && !s.maskCommitted ck) = true
  · have hval : ck.valid κ (cap κ) = true := by
      simp only [Bool.and_eq_true] at hcond
      exact hcond.1.1.2
    have hparts : ck.sender ∉ C ∧ ck.id < cap κ ∧ ck.round < κ + 1 ∧
        s.dataCommitted (ck.sender, ck.id) = true ∧ s.maskCommitted ck = false := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, CheckKey.valid, Bool.not_eq_true'] at hcond
      exact ⟨hcond.1.1.1, hcond.1.1.2.1.1, hcond.1.1.2.2, hcond.1.2, hcond.2⟩
    have hresp : s.pub.response ck = none := by
      cases hr : s.pub.response ck with
      | none => rfl
      | some z =>
        have hm1 := (hInv.respHon ck z hparts.1 hr).2.2.2
        rw [hparts.2.2.2.2] at hm1
        cases hm1
    let idx : MaskIdx n κ (cap κ) :=
      (ck.sender, ⟨ck.id, hparts.2.1⟩, ck.challenger, ⟨ck.round, hparts.2.2.1⟩)
    let hm' := applySenderAllPeers ck.sender
      (.commit (multiHComMaskSlot κ ck.id ck.challenger ck.round) false) s.hm
    let s' : MultiHComSimState n :=
      { s with maskCommitted := Function.update s.maskCommitted ck true, hm := hm' }
    have hInv' : MultiHComInv κ (cap κ) C s' sF :=
      inv_outer_commitMask hInv ck hparts.1 hval hparts.2.2.2.1 hparts.2.2.2.2
    have hcor : ∀ e role, pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role ∈ C →
        (s'.hm e).bank role = (s.hm e).bank role := fun e role hrole =>
      applySenderAllPeers_bank_of_ne ck.sender _ s.hm e role (fun h => hparts.1 (h ▸ hrole))
    have hbud : multiHComTotalBudget κ (cap κ) C (s', sF) =
        multiHComTotalBudget κ (cap κ) C (s, sF) :=
      totalBudget_congr_corrupt rfl hcor
    have hreal : ∀ ω r,
        (st_upd : MultiHComRealState n) →
        st_upd = (({ party := mkRealParty κ (cap κ) C s sF ω, pub := s.pub } :
            MultiHComHybridState n).updParty ck.sender
          { (mkRealParty κ (cap κ) C s sF ω ck.sender) with
            maskCommitted := Function.update
              (mkRealParty κ (cap κ) C s sF ω ck.sender).maskCommitted
              (ck.id, ck.challenger, ck.round) true
            maskBit := Function.update
              (mkRealParty κ (cap κ) C s sF ω ck.sender).maskBit
              (ck.id, ck.challenger, ck.round) r },
          applySenderAllPeers ck.sender
            (.commit (multiHComMaskSlot κ ck.id ck.challenger ck.round) r)
            (mkRealHm κ (cap κ) C s sF ω)) →
        st_upd = mkRealMultiHCom κ (cap κ) C (Function.update ω idx r) (s', sF) := by
      intro ω r _ rfl
      have hmbSelf : realMaskBit κ (cap κ) s' sF (Function.update ω idx r) ck = r := by
        dsimp only [realMaskBit]
        have hc : ck.id < cap κ ∧ ck.round < κ + 1 ∧ s'.maskCommitted ck = true :=
          ⟨hparts.2.1, hparts.2.2.1, by simp [s']⟩
        rw [dite_eq_left hc]
        cases s.pub.challenge ck <;> simp [s', hresp, idx]
      dsimp only [mkRealMultiHCom]
      refine Prod.ext ?_ ?_
      · refine MultiHComHybridState.ext (funext fun j => ?_) rfl
        by_cases hj : j = ck.sender
        · subst hj
          refine MultiHComPartyState.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · funext x
            simp [MultiHComHybridState.updParty, mkRealParty, hparts.1, s']
          · funext x
            simp [MultiHComHybridState.updParty, mkRealParty, hparts.1, s']
          · funext x
            simp [MultiHComHybridState.updParty, mkRealParty, hparts.1, s']
          · funext x
            by_cases hx : x = (ck.id, ck.challenger, ck.round)
            · simp [MultiHComHybridState.updParty, mkRealParty, hparts.1, s', hx]
            · have hckne : CheckKey.mk ck.sender x.1 x.2.1 x.2.2 ≠ ck := by
                intro he
                apply hx
                rcases ck with ⟨cs, ci, ck0, ct⟩
                cases he
                rfl
              simp [MultiHComHybridState.updParty, mkRealParty, hparts.1, s', hx, hckne]
          · funext x
            by_cases hx : x = (ck.id, ck.challenger, ck.round)
            · simp [MultiHComHybridState.updParty, mkRealParty, hparts.1, hx, hmbSelf]
            · have hckne : CheckKey.mk ck.sender x.1 x.2.1 x.2.2 ≠ ck := by
                intro he
                apply hx
                rcases ck with ⟨cs, ci, ck0, ct⟩
                cases he
                rfl
              have hmbNe : realMaskBit κ (cap κ) s' sF (Function.update ω idx r)
                  (CheckKey.mk ck.sender x.1 x.2.1 x.2.2) =
                realMaskBit κ (cap κ) s sF ω (CheckKey.mk ck.sender x.1 x.2.1 x.2.2) :=
                realMaskBit_update_maskCommitted_ne κ (cap κ) s sF ω ck
                  hparts.2.1 hparts.2.2.1 r hckne
              simpa [MultiHComHybridState.updParty, mkRealParty, hparts.1, hx]
                using hmbNe.symm
          · funext x
            simp [MultiHComHybridState.updParty, mkRealParty, hparts.1, s']
          · funext x
            simp [MultiHComHybridState.updParty, mkRealParty, hparts.1, s']
          · funext x
            simp [MultiHComHybridState.updParty, mkRealParty, hparts.1, s']
          · funext x
            simp [MultiHComHybridState.updParty, mkRealParty, hparts.1, s']
        · by_cases hjC : j ∈ C
          · simp [MultiHComHybridState.updParty, Function.update_of_ne hj, mkRealParty, hjC]
          · refine MultiHComPartyState.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · funext x
              simp [MultiHComHybridState.updParty, Function.update_of_ne hj, mkRealParty, hjC, s']
            · funext x
              simp [MultiHComHybridState.updParty, Function.update_of_ne hj, mkRealParty, hjC, s']
            · funext x
              simp [MultiHComHybridState.updParty, Function.update_of_ne hj, mkRealParty, hjC, s']
            · funext x
              have hckne : CheckKey.mk j x.1 x.2.1 x.2.2 ≠ ck :=
                fun he => hj (congrArg CheckKey.sender he)
              simp [MultiHComHybridState.updParty, Function.update_of_ne hj, mkRealParty, hjC,
                s', hckne]
            · funext x
              have hckne : CheckKey.mk j x.1 x.2.1 x.2.2 ≠ ck :=
                fun he => hj (congrArg CheckKey.sender he)
              have hmbNe : realMaskBit κ (cap κ) s' sF (Function.update ω idx r)
                  (CheckKey.mk j x.1 x.2.1 x.2.2) =
                realMaskBit κ (cap κ) s sF ω (CheckKey.mk j x.1 x.2.1 x.2.2) :=
                realMaskBit_update_maskCommitted_ne κ (cap κ) s sF ω ck
                  hparts.2.1 hparts.2.2.1 r hckne
              simpa [MultiHComHybridState.updParty, Function.update_of_ne hj, mkRealParty, hjC]
                using hmbNe.symm
            · funext x
              simp [MultiHComHybridState.updParty, Function.update_of_ne hj, mkRealParty, hjC, s']
            · funext x
              simp [MultiHComHybridState.updParty, Function.update_of_ne hj, mkRealParty, hjC, s']
            · funext x
              simp [MultiHComHybridState.updParty, Function.update_of_ne hj, mkRealParty, hjC, s']
            · funext x
              simp [MultiHComHybridState.updParty, Function.update_of_ne hj, mkRealParty, hjC, s']
      · funext e
        refine congrArg HCom2State.mk (funext fun role => ?_)
        by_cases ho : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = ck.sender
        · erw [applySenderAllPeers_bank_of_eq ck.sender _ _ e role ho (Or.inl ⟨_, _, rfl⟩)]
          dsimp only [mkRealHm, mkRealBank]
          rw [ite_eq_right (ho ▸ hparts.1), ite_eq_right (ho ▸ hparts.1)]
          have hlt : multiHComMaskSlot κ ck.id ck.challenger ck.round <
              ((s.hm e).bank role).cap := by
            rw [hInv.capHm e role]
            exact multiHComMaskSlot_lt hparts.2.1 ck.challenger hparts.2.2.1
          have hnone : (realBits κ (cap κ) s sF ω ck.sender
              (multiHComMaskSlot κ ck.id ck.challenger ck.round)).isNone = true := by
            simp [realBits_maskSlot _ _ _ _ _ _ _ _ hparts.2.2.1, hparts.2.2.2.2]
          have hnoneS : (((s.hm e).bank role).bits
              (multiHComMaskSlot κ ck.id ck.challenger ck.round)).isNone = true := by
            have his := hInv.honBits e role (ho ▸ hparts.1)
              (multiHComMaskSlot κ ck.id ck.challenger ck.round)
            rw [ho, realBits_maskSlot _ _ _ _ _ _ _ _ hparts.2.2.1, hparts.2.2.2.2] at his
            cases hbit : ((s.hm e).bank role).bits
                (multiHComMaskSlot κ ck.id ck.challenger ck.round) <;> simp [hbit] at his ⊢
          rw [applySenderAllPeers_bank_of_eq ck.sender _ s.hm e role ho (Or.inl ⟨_, _, rfl⟩)]
          simp only [ho, HComState.stepSender, hlt, hnone, hnoneS, decide_true, Bool.and_self,
            ↓reduceIte]
          congr 1
          funext slot
          exact ((realBits_update_maskCommitted κ (cap κ) s sF ω ck hparts.2.1 hparts.2.2.1 hresp
            r ck.sender slot).trans (by simp)).symm
        · erw [applySenderAllPeers_bank_of_ne ck.sender _ _ e role ho]
          dsimp only [mkRealHm, mkRealBank]
          rw [applySenderAllPeers_bank_of_ne ck.sender _ s.hm e role ho]
          split_ifs
          · rfl
          · congr 1
            funext slot
            exact ((realBits_update_maskCommitted κ (cap κ) s sF ω ck hparts.2.1 hparts.2.2.1 hresp
              r _ slot).trans (by simp [ho])).symm
    have hlhs :
        (multiHComKernel κ (cap κ) C (s, sF)).bind (fun t =>
          (Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
            (.inr (.inr (.outer (.commitMask ck))))).run t)).bind k₁) =
        (multiHComKernel κ (cap κ) C (s', sF)).bind (fun t => k₁ (.inr (.inl .ack), t)) := by
      dsimp only [multiHComKernel]
      rw [PMF.bind_map, PMF.bind_map]
      have hstep : ∀ ω,
          (Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
            (.inr (.inr (.outer (.commitMask ck))))).run
            (mkRealMultiHCom κ (cap κ) C ω (s, sF)))).bind k₁ =
          unifBool.eval.bind fun r =>
            k₁ (.inr (.inl .ack), mkRealMultiHCom κ (cap κ) C (Function.update ω idx r) (s', sF)) :=
        fun ω => by
          dsimp only [mkRealMultiHCom]
          erw [closeEval_multiHComReal_net]
          dsimp only [multiHComRealNetStep]
          have hcR : (ck.sender ∉ C && ck.valid κ (cap κ) &&
              (mkRealParty κ (cap κ) C s sF ω ck.sender).dataCommitted ck.id &&
              !(mkRealParty κ (cap κ) C s sF ω ck.sender).maskCommitted
                (ck.id, ck.challenger, ck.round)) = true := by
            simpa [mkRealParty, hparts.1] using hcond
          simp only [hcR, ↓reduceIte, PMF.map_comp]
          erw [PMF.bind_map]
          congr 1
          funext r
          dsimp only [Function.comp_def]
          exact congrArg (fun x => k₁ (.inr (.inl .ack), x)) (hreal ω r _ rfl)
      trans (PMF.uniformOfFintype (MaskCoins n κ (cap κ))).bind fun ω =>
          unifBool.eval.bind fun r =>
            k₁ (.inr (.inl .ack), mkRealMultiHCom κ (cap κ) C (Function.update ω idx r) (s', sF))
      · congr 1
        funext ω
        exact hstep ω
      · have hupd := congrArg (fun p => p.bind fun ω => k₁ (.inr (.inl .ack),
          mkRealMultiHCom κ (cap κ) C ω (s', sF))) (uniformOfFintype_bind_update idx)
        simpa only [PMF.bind_bind, PMF.bind_map, Function.comp_def] using hupd
    have hrhs :
        (Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol
            (multiHComSim n cap) κ C).handle
            (.inr (.inr (.outer (.commitMask ck))))).run (s, sF))).bind k₂ =
          k₂ (.inr (.inl .ack), (s', sF)) := by
      erw [closeEval_multiHComIdeal_net]
      dsimp only [multiHComIdealNetStep]
      rw [ite_eq_left hcond, PMF.pure_map]
      erw [PMF.pure_bind]
    rw [hlhs, hrhs, ← hbud]
    exact hk (.inr (.inl .ack)) (s', sF) hInv'
  · refine closeTo_step_outer_of_det cap κ C (.commitMask ck)
      (r := .ack) (s' := s) (sF' := sF) (fun ω => ?_) ?_ hInv le_rfl hk
    · dsimp only [multiHComRealNetStep, mkRealMultiHCom]
      have hcR : (ck.sender ∉ C && ck.valid κ (cap κ) &&
          (mkRealParty κ (cap κ) C s sF ω ck.sender).dataCommitted ck.id &&
          !(mkRealParty κ (cap κ) C s sF ω ck.sender).maskCommitted
            (ck.id, ck.challenger, ck.round)) ≠ true := by
        by_cases hs : ck.sender ∈ C
        · simp [hs]
        · simpa [mkRealParty, hs] using hcond
      rw [ite_eq_right hcR]
    · dsimp only [multiHComIdealNetStep]
      rw [ite_eq_right hcond]

/-! ### Public transcript steps (`ackMask`, `verifyCheck`, `respondCheck`, `abort`) -/

private theorem pairSubQueryReply_queryCommit_isSome {n : ℕ} {κ c : ℕ} {C : Finset (Fin n)}
    {s : MultiHComSimState n} {sF : MultiHComState n} (hInv : MultiHComInv κ c C s sF)
    {v sender : Fin n} (hne : v ≠ sender) {slot : ℕ}
    (hq : pairSubQueryReply s.hm v sender hne (.queryCommit slot) = some (.committed slot)) :
    (pairSubBit s.hm sender v hne.symm slot).isSome = true := by
  dsimp only [pairSubQueryReply, HCom2State.stepInput, HComState.stepReceiver] at hq
  have hcd : ((s.hm (findPair v sender hne)).bank (1 - pairRoleOf v sender)).comDelivered slot =
      true := by
    split_ifs at hq with hc
    · exact hc
    · cases hq
  have hbit := hInv.hmComDel (findPair v sender hne) (1 - pairRoleOf v sender) slot hcd
  dsimp only [pairSubBit]
  rw [findPair_comm hne, pairRoleOf_comm hne]
  exact hbit

private theorem pairSubQueryReply_queryOpen_eq {n : ℕ} {hm : MultiHComSubState n}
    {v sender : Fin n} (hne : v ≠ sender) {ids : List ℕ} {z : Bool}
    (hq : pairSubQueryReply hm v sender hne (.queryOpen ids) = some (.openedLin ids z)) :
    ((hm (findPair sender v hne.symm)).bank (pairRoleOf sender v)).opened ids = some z := by
  dsimp only [pairSubQueryReply, HCom2State.stepInput, HComState.stepReceiver] at hq
  have hop : ((hm (findPair v sender hne)).bank (1 - pairRoleOf v sender)).opened ids = some z := by
    split_ifs at hq with hc
    · cases h : ((hm (findPair v sender hne)).bank (1 - pairRoleOf v sender)).opened ids with
      | none =>
        rw [h] at hq
        cases hq
      | some w =>
        rw [h] at hq
        cases hq
        rfl
    · cases hq
  rw [findPair_comm hne, pairRoleOf_comm hne]
  exact hop

/-- Step discharge for `.outer (.ackMask vk)`. -/
theorem closeTo_step_multiHCom_outer_ackMask {n : ℕ} {β : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (vk : VerKey n)
    (s : MultiHComSimState n) (sF : MultiHComState n) (hInv : MultiHComInv κ (cap κ) C s sF)
    (k₁ : MultiHComRealR n × MultiHComRealState n → PMF β)
    (k₂ : MultiHComRealR n × MultiHComIdealState n → PMF β)
    (hk : ∀ r st'', MultiHComInv κ (cap κ) C st''.1 st''.2 →
      CloseTo ((multiHComKernel κ (cap κ) C st'').bind fun t => k₁ (r, t)) (k₂ (r, st''))
        (multiHComTotalBudget κ (cap κ) C st'')) :
    CloseTo ((multiHComKernel κ (cap κ) C (s, sF)).bind fun t =>
        (Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
          (.inr (.inr (.outer (.ackMask vk))))).run t)).bind k₁)
      ((Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol
          (multiHComSim n cap) κ C).handle
          (.inr (.inr (.outer (.ackMask vk))))).run (s, sF))).bind k₂)
      (multiHComTotalBudget κ (cap κ) C (s, sF)) := by
  by_cases hne : vk.verifier ≠ vk.check.sender
  · by_cases hcond : (vk.check.valid κ (cap κ) && !s.pub.pubAckMask vk) = true
    · have hval : vk.check.valid κ (cap κ) = true := (Bool.and_eq_true _ _).mp hcond |>.1
      let s' : MultiHComSimState n := { s with pub := s.pub.setAckMask vk }
      by_cases hv : vk.verifier ∈ C
      · have hInv' : MultiHComInv κ (cap κ) C s' sF :=
          { hInv with
            ackMaskInv := fun vk' hv' hne' ha => by
              have hneVk : vk' ≠ vk := fun h => hv' (h ▸ hv)
              exact hInv.ackMaskInv vk' hv' hne' (by simpa [s', MultiHComPubState.setAckMask,
                hneVk] using ha)
            chalAck := fun ck' hch => by
              have h0 := hInv.chalAck ck' hch
              refine ⟨h0.1, ?_⟩
              rw [allAckMask_eq_true_iff] at h0 ⊢
              intro j hj
              by_cases he : (⟨j, ck'⟩ : VerKey n) = vk
              · simp [s', MultiHComPubState.setAckMask, he]
              · simpa [s', MultiHComPubState.setAckMask, he] using h0.2 j hj }
        refine closeTo_step_outer_of_det cap κ C (.ackMask vk) (r := .ack) (s' := s') (sF' := sF)
          (fun ω => by
            dsimp only [multiHComRealNetStep, mkRealMultiHCom]
            rw [dite_eq_left hne, ite_eq_left hcond, ite_eq_left hv]
            rfl)
          (by
            dsimp only [multiHComIdealNetStep]
            rw [dite_eq_left hne, ite_eq_left hcond, ite_eq_left hv])
          hInv' le_rfl hk
      · let ds := multiHComDataSlot n κ vk.check.id
        let ms := multiHComMaskSlot κ vk.check.id vk.check.challenger vk.check.round
        by_cases hq : (pairSubQueryReply s.hm vk.verifier vk.check.sender hne (.queryCommit ds) =
              some (.committed ds) &&
            pairSubQueryReply s.hm vk.verifier vk.check.sender hne (.queryCommit ms) =
              some (.committed ms)) = true
        · have hq1 : pairSubQueryReply s.hm vk.verifier vk.check.sender hne (.queryCommit ds) =
              some (.committed ds) := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
            exact hq.1
          have hq2 : pairSubQueryReply s.hm vk.verifier vk.check.sender hne (.queryCommit ms) =
              some (.committed ms) := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
            exact hq.2
          have hInv' : MultiHComInv κ (cap κ) C s' sF :=
            { hInv with
              ackMaskInv := fun vk' hv' hne' ha => by
                by_cases he : vk' = vk
                · subst he
                  exact ⟨hval, hne.symm,
                    pairSubQueryReply_queryCommit_isSome hInv hne hq1,
                    pairSubQueryReply_queryCommit_isSome hInv hne hq2⟩
                · exact hInv.ackMaskInv vk' hv' hne' (by
                    simpa [s', MultiHComPubState.setAckMask, he] using ha)
              chalAck := fun ck' hch => by
                have h0 := hInv.chalAck ck' hch
                refine ⟨h0.1, ?_⟩
                rw [allAckMask_eq_true_iff] at h0 ⊢
                intro j hj
                by_cases he : (⟨j, ck'⟩ : VerKey n) = vk
                · simp [s', MultiHComPubState.setAckMask, he]
                · simpa [s', MultiHComPubState.setAckMask, he] using h0.2 j hj }
          refine closeTo_step_outer_of_det cap κ C (.ackMask vk) (r := .ack) (s' := s') (sF' := sF)
            (fun ω => by
              dsimp only [multiHComRealNetStep, mkRealMultiHCom]
              rw [dite_eq_left hne, ite_eq_left hcond, ite_eq_right hv,
                pairSubQueryReply_mkRealHm κ (cap κ) C s sF ω hne _ (Or.inl ⟨_, rfl⟩),
                pairSubQueryReply_mkRealHm κ (cap κ) C s sF ω hne _ (Or.inl ⟨_, rfl⟩),
                ite_eq_left hq]
              rfl)
            (by
              dsimp only [multiHComIdealNetStep]
              rw [dite_eq_left hne, ite_eq_left hcond, ite_eq_right hv, ite_eq_left hq])
            hInv' le_rfl hk
        · refine closeTo_step_outer_of_det cap κ C (.ackMask vk) (r := .ack) (s' := s) (sF' := sF)
            (fun ω => by
              dsimp only [multiHComRealNetStep, mkRealMultiHCom]
              rw [dite_eq_left hne, ite_eq_left hcond, ite_eq_right hv,
                pairSubQueryReply_mkRealHm κ (cap κ) C s sF ω hne _ (Or.inl ⟨_, rfl⟩),
                pairSubQueryReply_mkRealHm κ (cap κ) C s sF ω hne _ (Or.inl ⟨_, rfl⟩),
                ite_eq_right hq])
            (by
              dsimp only [multiHComIdealNetStep]
              rw [dite_eq_left hne, ite_eq_left hcond, ite_eq_right hv, ite_eq_right hq])
            hInv le_rfl hk
    · refine closeTo_step_outer_of_det cap κ C (.ackMask vk) (r := .ack) (s' := s) (sF' := sF)
        (fun ω => by
          dsimp only [multiHComRealNetStep, mkRealMultiHCom]
          rw [dite_eq_left hne, ite_eq_right hcond])
        (by
          dsimp only [multiHComIdealNetStep]
          rw [dite_eq_left hne, ite_eq_right hcond])
        hInv le_rfl hk
  · refine closeTo_step_outer_of_det cap κ C (.ackMask vk) (r := .ack) (s' := s) (sF' := sF)
      (fun ω => by
        dsimp only [multiHComRealNetStep, mkRealMultiHCom]
        rw [dite_eq_right hne])
      (by
        dsimp only [multiHComIdealNetStep]
        rw [dite_eq_right hne])
      hInv le_rfl hk

/-- Step discharge for `.outer (.verifyCheck vk)`. -/
theorem closeTo_step_multiHCom_outer_verifyCheck {n : ℕ} {β : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (vk : VerKey n)
    (s : MultiHComSimState n) (sF : MultiHComState n) (hInv : MultiHComInv κ (cap κ) C s sF)
    (k₁ : MultiHComRealR n × MultiHComRealState n → PMF β)
    (k₂ : MultiHComRealR n × MultiHComIdealState n → PMF β)
    (hk : ∀ r st'', MultiHComInv κ (cap κ) C st''.1 st''.2 →
      CloseTo ((multiHComKernel κ (cap κ) C st'').bind fun t => k₁ (r, t)) (k₂ (r, st''))
        (multiHComTotalBudget κ (cap κ) C st'')) :
    CloseTo ((multiHComKernel κ (cap κ) C (s, sF)).bind fun t =>
        (Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
          (.inr (.inr (.outer (.verifyCheck vk))))).run t)).bind k₁)
      ((Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol
          (multiHComSim n cap) κ C).handle
          (.inr (.inr (.outer (.verifyCheck vk))))).run (s, sF))).bind k₂)
      (multiHComTotalBudget κ (cap κ) C (s, sF)) := by
  by_cases hne : vk.verifier ≠ vk.check.sender
  · by_cases hcond : (vk.check.valid κ (cap κ) && !s.pub.pubVer vk) = true
    · have hval : vk.check.valid κ (cap κ) = true := (Bool.and_eq_true _ _).mp hcond |>.1
      cases hch : s.pub.challenge vk.check with
      | none =>
        refine closeTo_step_outer_of_det cap κ C (.verifyCheck vk) (r := .ack) (s' := s) (sF' := sF)
          (fun ω => by
            dsimp only [multiHComRealNetStep, mkRealMultiHCom]
            simp [hne, hcond, hch])
          (by
            dsimp only [multiHComIdealNetStep]
            simp [hne, hcond, hch])
          hInv le_rfl hk
      | some ch =>
        cases hresp : s.pub.response vk.check with
        | none =>
          refine closeTo_step_outer_of_det cap κ C (.verifyCheck vk)
            (r := .ack) (s' := s) (sF' := sF)
            (fun ω => by
              dsimp only [multiHComRealNetStep, mkRealMultiHCom]
              simp [hne, hcond, hch, hresp])
            (by
              dsimp only [multiHComIdealNetStep]
              simp [hne, hcond, hch, hresp])
            hInv le_rfl hk
        | some z =>
          let s' : MultiHComSimState n := { s with pub := s.pub.setVer vk }
          by_cases hv : vk.verifier ∈ C
          · have hInv' : MultiHComInv κ (cap κ) C s' sF :=
              { hInv with
                verCheckInv := fun vk' hv' hne' hve => by
                  have hneVk : vk' ≠ vk := fun h => hv' (h ▸ hv)
                  exact hInv.verCheckInv vk' hv' hne' (by
                    simpa [s', MultiHComPubState.setVer, hneVk] using hve) }
            refine closeTo_step_outer_of_det cap κ C (.verifyCheck vk)
              (r := .ack) (s' := s') (sF' := sF)
              (fun ω => by
                dsimp only [multiHComRealNetStep, mkRealMultiHCom]
                rw [dite_eq_left hne, ite_eq_left hcond]
                simp only [hch, hresp]
                rw [ite_eq_left hv]
                rfl)
              (by
                dsimp only [multiHComIdealNetStep]
                rw [dite_eq_left hne, ite_eq_left hcond]
                simp only [hch, hresp]
                rw [ite_eq_left hv])
              hInv' le_rfl hk
          · let ids := multiHComCheckIds κ vk.check.id vk.check.challenger vk.check.round ch
            by_cases hq : pairSubQueryReply s.hm vk.verifier vk.check.sender hne (.queryOpen ids) =
                some (.openedLin ids z)
            · have hInv' : MultiHComInv κ (cap κ) C s' sF :=
                { hInv with
                  verCheckInv := fun vk' hv' hne' hve => by
                    by_cases he : vk' = vk
                    · subst he
                      exact ⟨hval, ch, z, hch, hresp, hne.symm,
                        pairSubQueryReply_queryOpen_eq hne hq⟩
                    · exact hInv.verCheckInv vk' hv' hne' (by
                        simpa [s', MultiHComPubState.setVer, he] using hve) }
              refine closeTo_step_outer_of_det cap κ C (.verifyCheck vk)
                (r := .ack) (s' := s') (sF' := sF)
                (fun ω => by
                  dsimp only [multiHComRealNetStep, mkRealMultiHCom]
                  rw [dite_eq_left hne, ite_eq_left hcond]
                  simp only [hch, hresp]
                  rw [ite_eq_right hv,
                    pairSubQueryReply_mkRealHm κ (cap κ) C s sF ω hne _ (Or.inr ⟨_, rfl⟩),
                    ite_eq_left hq]
                  rfl)
                (by
                  dsimp only [multiHComIdealNetStep]
                  rw [dite_eq_left hne, ite_eq_left hcond]
                  simp only [hch, hresp]
                  rw [ite_eq_right hv, ite_eq_left hq])
                hInv' le_rfl hk
            · refine closeTo_step_outer_of_det cap κ C (.verifyCheck vk)
                (r := .ack) (s' := s) (sF' := sF)
                (fun ω => by
                  dsimp only [multiHComRealNetStep, mkRealMultiHCom]
                  rw [dite_eq_left hne, ite_eq_left hcond]
                  simp only [hch, hresp]
                  rw [ite_eq_right hv,
                    pairSubQueryReply_mkRealHm κ (cap κ) C s sF ω hne _ (Or.inr ⟨_, rfl⟩),
                    ite_eq_right hq])
                (by
                  dsimp only [multiHComIdealNetStep]
                  rw [dite_eq_left hne, ite_eq_left hcond]
                  simp only [hch, hresp]
                  rw [ite_eq_right hv, ite_eq_right hq])
                hInv le_rfl hk
    · refine closeTo_step_outer_of_det cap κ C (.verifyCheck vk) (r := .ack) (s' := s) (sF' := sF)
        (fun ω => by
          dsimp only [multiHComRealNetStep, mkRealMultiHCom]
          rw [dite_eq_left hne, ite_eq_right hcond])
        (by
          dsimp only [multiHComIdealNetStep]
          rw [dite_eq_left hne, ite_eq_right hcond])
        hInv le_rfl hk
  · refine closeTo_step_outer_of_det cap κ C (.verifyCheck vk) (r := .ack) (s' := s) (sF' := sF)
      (fun ω => by
        dsimp only [multiHComRealNetStep, mkRealMultiHCom]
        rw [dite_eq_right hne])
      (by
        dsimp only [multiHComIdealNetStep]
        rw [dite_eq_right hne])
      hInv le_rfl hk

private theorem realMaskBit_setResponse_indep {n : ℕ} (κ c : ℕ) (s : MultiHComSimState n)
    (sF : MultiHComState n) (ck : CheckKey n) (hid : ck.id < c) (ht : ck.round < κ + 1)
    (ch z : Bool) (hch : s.pub.challenge ck = some ch) (ω : MaskCoins n κ c) (r : Bool)
    (ck' : CheckKey n) :
    let idx : MaskIdx n κ c := (ck.sender, ⟨ck.id, hid⟩, ck.challenger, ⟨ck.round, ht⟩)
    let s' := { s with pub := s.pub.setResponse ck z }
    realMaskBit κ c s' sF (Function.update ω idx r) ck' = realMaskBit κ c s' sF ω ck' := by
  intro idx s'
  dsimp only [realMaskBit]
  split_ifs with h
  · by_cases he : ck' = ck
    · subst he
      simp [s', MultiHComPubState.setResponse, hch]
    · have hidx : (ck'.sender, ⟨ck'.id, h.1⟩, ck'.challenger, ⟨ck'.round, h.2.1⟩) ≠ idx := by
        intro heq
        apply he
        rcases ck' with ⟨s1, i1, k1, t1⟩
        rcases ck with ⟨s2, i2, k2, t2⟩
        simp only [idx, Prod.mk.injEq, Fin.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl, rfl⟩
        rfl
      cases s'.pub.challenge ck' <;> cases s'.pub.response ck' <;>
        first | rfl | exact Function.update_of_ne hidx r ω
  · rfl

private theorem realBits_setResponse_indep {n : ℕ} (κ c : ℕ) (s : MultiHComSimState n)
    (sF : MultiHComState n) (ck : CheckKey n) (hid : ck.id < c) (ht : ck.round < κ + 1)
    (ch z : Bool) (hch : s.pub.challenge ck = some ch) (ω : MaskCoins n κ c) (r : Bool)
    (owner : Fin n) (slot : ℕ) :
    let idx : MaskIdx n κ c := (ck.sender, ⟨ck.id, hid⟩, ck.challenger, ⟨ck.round, ht⟩)
    let s' := { s with pub := s.pub.setResponse ck z }
    realBits κ c s' sF (Function.update ω idx r) owner slot =
      realBits κ c s' sF ω owner slot := by
  intro idx s'
  dsimp only [realBits]
  split_ifs <;> first
    | rfl
    | exact congrArg some (realMaskBit_setResponse_indep κ c s sF ck hid ht ch z hch ω r _)

private theorem realMaskBit_setResponse_of_xor {n : ℕ} (κ c : ℕ) (s : MultiHComSimState n)
    (sF : MultiHComState n) (ck : CheckKey n) (hid : ck.id < c) (ht : ck.round < κ + 1)
    (ch b : Bool) (hch : s.pub.challenge ck = some ch) (hresp : s.pub.response ck = none)
    (hmc : s.maskCommitted ck = true) (hb : (sF.bank ck.sender).bits ck.id = some b)
    (ω : MaskCoins n κ c) (ck' : CheckKey n) :
    let idx : MaskIdx n κ c := (ck.sender, ⟨ck.id, hid⟩, ck.challenger, ⟨ck.round, ht⟩)
    let z := ω idx ^^ (ch && b)
    let s' := { s with pub := s.pub.setResponse ck z }
    realMaskBit κ c s' sF ω ck' = realMaskBit κ c s sF ω ck' := by
  intro idx z s'
  dsimp only [realMaskBit]
  split_ifs with h
  · by_cases he : ck' = ck
    · subst he
      simp [s', MultiHComPubState.setResponse, hch, hresp, hb, z, idx]
    · simp [s', MultiHComPubState.setResponse, he]
  · rfl

private theorem inv_outer_respondCheck_hon {n : ℕ} {κ c : ℕ} {C : Finset (Fin n)}
    {s : MultiHComSimState n} {sF : MultiHComState n} (hInv : MultiHComInv κ c C s sF)
    (ck : CheckKey n) (hs : ck.sender ∉ C) (hval : ck.valid κ c = true)
    (ch z : Bool) (hch : s.pub.challenge ck = some ch) (hresp : s.pub.response ck = none)
    (hdc : s.dataCommitted (ck.sender, ck.id) = true) (hmc : s.maskCommitted ck = true) :
    let ids := multiHComCheckIds κ ck.id ck.challenger ck.round ch
    let s' : MultiHComSimState n :=
      { s with pub := s.pub.setResponse ck z, hm := setOpenedAllPeers ck.sender ids z s.hm }
    MultiHComInv κ c C s' sF := by
  intro ids s'
  have hcor : ∀ e role, pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role ∈ C →
      (s'.hm e).bank role = (s.hm e).bank role := fun e role hrole =>
    setOpenedAllPeers_bank_of_ne ck.sender ids z s.hm e role (fun h => hs (h ▸ hrole))
  have hbitsEq : ∀ e role, ((s'.hm e).bank role).bits = ((s.hm e).bank role).bits :=
    fun e role => by
    by_cases ho : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = ck.sender
    · rw [setOpenedAllPeers_bank_of_eq ck.sender ids z s.hm e role ho]
    · rw [setOpenedAllPeers_bank_of_ne ck.sender ids z s.hm e role ho]
  refine { hInv with
    capHm := fun e role => by
      by_cases ho : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = ck.sender
      · rw [setOpenedAllPeers_bank_of_eq ck.sender ids z s.hm e role ho]
        exact hInv.capHm e role
      · rw [setOpenedAllPeers_bank_of_ne ck.sender ids z s.hm e role ho]
        exact hInv.capHm e role
    hmCorruptOpen := fun e role hrole slots v hv => by
      rw [hcor e role hrole] at hv ⊢
      exact hInv.hmCorruptOpen e role hrole slots v hv
    hmComDel := fun e role sl hc => by
      rw [hbitsEq]
      by_cases ho : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = ck.sender
      · rw [setOpenedAllPeers_bank_of_eq ck.sender ids z s.hm e role ho] at hc
        exact hInv.hmComDel e role sl hc
      · rw [setOpenedAllPeers_bank_of_ne ck.sender ids z s.hm e role ho] at hc
        exact hInv.hmComDel e role sl hc
    hmOpenDel := fun e role slots ho => by
      by_cases hown : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = ck.sender
      · rw [setOpenedAllPeers_bank_of_eq ck.sender ids z s.hm e role hown] at ho ⊢
        by_cases hsEq : slots = ids
        · simp [hsEq]
        · simpa [hsEq] using hInv.hmOpenDel e role slots ho
      · rw [setOpenedAllPeers_bank_of_ne ck.sender ids z s.hm e role hown] at ho ⊢
        exact hInv.hmOpenDel e role slots ho
    respHon := fun ck' z' hs' hr => by
      by_cases he : ck' = ck
      · subst he
        exact ⟨hval, by simp [s', MultiHComPubState.setResponse, hch], hdc, hmc⟩
      · exact hInv.respHon ck' z' hs' (by simpa [s', MultiHComPubState.setResponse, he] using hr)
    honBits := fun e role hrole slot => by
      rw [hbitsEq]
      have hrb : (realBits κ c s' sF (fun _ => false)
          (pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role) slot).isSome =
        (realBits κ c s sF (fun _ => false)
          (pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role) slot).isSome := by
        dsimp only [realBits]
        split_ifs <;> rfl
      rw [hrb]
      exact hInv.honBits e role hrole slot
    honOpened := fun e role hrole slots v hv => by
      by_cases ho : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = ck.sender
      · rw [setOpenedAllPeers_bank_of_eq ck.sender ids z s.hm e role ho] at hv
        by_cases hsEq : slots = ids
        · subst hsEq
          simp only [Function.update_self, Option.some.injEq] at hv
          subst hv
          exact Or.inl ⟨ck, ch, ho.symm, hval, hch, by simp [s', MultiHComPubState.setResponse],
            rfl⟩
        · simp only [Function.update_of_ne hsEq] at hv
          rcases hInv.honOpened e role hrole slots v hv with
            ⟨ck0, ch0, hs0, hv0, hch0, hr0, hi0⟩ | h2
          · have hne0 : ck0 ≠ ck := fun he => by
              subst he
              rw [hresp] at hr0
              cases hr0
            exact Or.inl ⟨ck0, ch0, hs0, hv0, hch0, by
              simpa [s', MultiHComPubState.setResponse, hne0] using hr0, hi0⟩
          · exact Or.inr h2
      · rw [setOpenedAllPeers_bank_of_ne ck.sender ids z s.hm e role ho] at hv
        rcases hInv.honOpened e role hrole slots v hv with
          ⟨ck0, ch0, hs0, hv0, hch0, hr0, hi0⟩ | h2
        · have hne0 : ck0 ≠ ck := fun he => by
            subst he
            rw [hresp] at hr0
            cases hr0
          exact Or.inl ⟨ck0, ch0, hs0, hv0, hch0, by
            simpa [s', MultiHComPubState.setResponse, hne0] using hr0, hi0⟩
        · exact Or.inr h2
    ackMaskInv := fun vk hv hne ha => by
      obtain ⟨hval, hne', h1, h2⟩ := hInv.ackMaskInv vk hv hne ha
      exact ⟨hval, hne', by simpa [pairSubBit, hbitsEq] using h1,
        by simpa [pairSubBit, hbitsEq] using h2⟩
    verCheckInv := fun vk hv hne hve => by
      obtain ⟨hval', ch0, z0, hch0, hz0, hne', hop⟩ := hInv.verCheckInv vk hv hne hve
      have hneCk : vk.check ≠ ck := fun he => by
        subst he
        rw [hresp] at hz0
        cases hz0
      refine ⟨hval', ch0, z0, hch0, by simpa [s', MultiHComPubState.setResponse, hneCk] using hz0,
        hne', ?_⟩
      by_cases ho : pairEmb (pair0 (findPair vk.check.sender vk.verifier hne'))
          (pair1 (findPair vk.check.sender vk.verifier hne')) (pair0_ne_pair1 _)
          (pairRoleOf vk.check.sender vk.verifier) = ck.sender
      · rw [setOpenedAllPeers_bank_of_eq ck.sender ids z s.hm _ _ ho]
        have hneIds : multiHComCheckIds κ vk.check.id vk.check.challenger vk.check.round ch0 ≠
            ids := fun h => by
          have hsEq : vk.check.sender = ck.sender := by
            simpa only [pairEmb_findPair_self hne'] using ho
          have ht1 : vk.check.round < κ + 1 := by
            simp only [CheckKey.valid, Bool.and_eq_true, decide_eq_true_eq] at hval'
            exact hval'.2
          have ht2 : ck.round < κ + 1 := by
            simp only [CheckKey.valid, Bool.and_eq_true, decide_eq_true_eq] at hval
            exact hval.2
          have hinv := multiHComCheckIds_inj ht1 ht2 h
          apply hneCk
          rcases vk with ⟨v0, ⟨s1, i1, k1, t1⟩⟩
          rcases ck with ⟨s2, i2, k2, t2⟩
          dsimp only at hsEq hinv
          rcases hinv with ⟨rfl, rfl, rfl, _⟩
          subst hsEq
          rfl
        simpa [hneIds] using hop
      · rw [setOpenedAllPeers_bank_of_ne ck.sender ids z s.hm _ _ ho]
        exact hop
    corruptBitWitness := fun sender' hs' id' b' hb' => by
      obtain ⟨r0, hr0, hne, hbit⟩ := hInv.corruptBitWitness sender' hs' id' b' hb'
      exact ⟨r0, hr0, hne, (pairSubBit_of_corrupt_eq hcor hs' r0 hne _).trans hbit⟩
    corruptComMatch := fun sender' hs' id' r hr hc => by
      obtain ⟨hid', hne, hbit⟩ := hInv.corruptComMatch sender' hs' id' r hr hc
      exact ⟨hid', hne, hbit.trans (pairSubBit_of_corrupt_eq hcor hs' r hne _).symm⟩
    noBadEquiv := noBadEquiv_congr_corrupt (s₁ := s) (s₂ := s') (c := c) rfl
      (fun e r h => (hcor e r h).symm) hInv.noBadEquiv }

/-- Step discharge for `.outer (.respondCheck ck zCorrupt)`. -/
theorem closeTo_step_multiHCom_outer_respondCheck {n : ℕ} {β : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (ck : CheckKey n) (zCorrupt : Bool)
    (s : MultiHComSimState n) (sF : MultiHComState n) (hInv : MultiHComInv κ (cap κ) C s sF)
    (k₁ : MultiHComRealR n × MultiHComRealState n → PMF β)
    (k₂ : MultiHComRealR n × MultiHComIdealState n → PMF β)
    (hk : ∀ r st'', MultiHComInv κ (cap κ) C st''.1 st''.2 →
      CloseTo ((multiHComKernel κ (cap κ) C st'').bind fun t => k₁ (r, t)) (k₂ (r, st''))
        (multiHComTotalBudget κ (cap κ) C st'')) :
    CloseTo ((multiHComKernel κ (cap κ) C (s, sF)).bind fun t =>
        (Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
          (.inr (.inr (.outer (.respondCheck ck zCorrupt))))).run t)).bind k₁)
      ((Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol
          (multiHComSim n cap) κ C).handle
          (.inr (.inr (.outer (.respondCheck ck zCorrupt))))).run (s, sF))).bind k₂)
      (multiHComTotalBudget κ (cap κ) C (s, sF)) := by
  by_cases hcond : (ck.valid κ (cap κ) && (s.pub.response ck).isNone) = true
  · have hval : ck.valid κ (cap κ) = true := (Bool.and_eq_true _ _).mp hcond |>.1
    have hparts : ck.id < cap κ ∧ ck.round < κ + 1 ∧ s.pub.response ck = none := by
      simp only [Bool.and_eq_true, CheckKey.valid, decide_eq_true_eq, Option.isNone_iff_eq_none]
        at hcond
      exact ⟨hcond.1.1.1, hcond.1.2, hcond.2⟩
    cases hch : s.pub.challenge ck with
    | none =>
      refine closeTo_step_outer_of_det cap κ C (.respondCheck ck zCorrupt)
        (r := .pubBit none) (s' := s) (sF' := sF)
        (fun ω => by
          dsimp only [multiHComRealNetStep, mkRealMultiHCom]
          simp [hcond, hch])
        (by
          dsimp only [multiHComIdealNetStep]
          simp [hcond, hch])
        hInv le_rfl hk
    | some ch =>
      by_cases hs : ck.sender ∈ C
      · let s' : MultiHComSimState n := { s with pub := s.pub.setResponse ck zCorrupt }
        have hmb : ∀ ω ck', ck'.sender ∉ C →
            realMaskBit κ (cap κ) s' sF ω ck' = realMaskBit κ (cap κ) s sF ω ck' := by
          intro ω ck' hs'
          have hne : ck' ≠ ck := fun h => hs' (h ▸ hs)
          have hrEq : s'.pub.response ck' = s.pub.response ck' := by
            simp [s', MultiHComPubState.setResponse, hne]
          dsimp only [realMaskBit]
          split_ifs
          · simp only [hrEq]
            rfl
          · rfl
        have hrb : ∀ ω owner, owner ∉ C → ∀ slot,
            realBits κ (cap κ) s' sF ω owner slot = realBits κ (cap κ) s sF ω owner slot := by
          intro ω owner ho slot
          dsimp only [realBits]
          split_ifs <;> first | rfl | exact congrArg some (hmb ω _ ho)
        have hInv' : MultiHComInv κ (cap κ) C s' sF :=
          { hInv with
            respHon := fun ck' z' hs' hr => by
              have hne : ck' ≠ ck := fun h => hs' (h ▸ hs)
              exact hInv.respHon ck' z' hs'
                (by simpa [s', MultiHComPubState.setResponse, hne] using hr)
            honBits := fun e role hrole slot => by
              rw [hrb _ _ hrole slot]
              exact hInv.honBits e role hrole slot
            honOpened := fun e role hrole slots v hv => by
              rcases hInv.honOpened e role hrole slots v hv with
                ⟨ck0, ch0, hs0, hv0, hch0, hr0, hi0⟩ | h2
              · have hne0 : ck0 ≠ ck := fun h => hrole (hs0 ▸ h ▸ hs)
                exact Or.inl ⟨ck0, ch0, hs0, hv0, hch0, by
                  simpa [s', MultiHComPubState.setResponse, hne0] using hr0, hi0⟩
              · exact Or.inr h2
            verCheckInv := fun vk hv hne hve => by
              obtain ⟨hval, ch0, z0, hch0, hz0, hne', hop⟩ := hInv.verCheckInv vk hv hne hve
              have hne0 : vk.check ≠ ck := fun h => by
                subst h
                rw [hparts.2.2] at hz0
                cases hz0
              exact ⟨hval, ch0, z0, hch0,
                by simpa [s', MultiHComPubState.setResponse, hne0] using hz0, hne', hop⟩ }
        refine closeTo_step_outer_of_det cap κ C (.respondCheck ck zCorrupt)
          (r := .pubBit (some zCorrupt)) (s' := s') (sF' := sF)
          (fun ω => by
            dsimp only [multiHComRealNetStep, mkRealMultiHCom]
            rw [ite_eq_left hcond]
            simp only [hch]
            rw [ite_eq_left hs]
            refine congrArg PMF.pure (Prod.ext rfl (Prod.ext ?_ ?_))
            · refine MultiHComHybridState.ext (funext fun j => ?_) rfl
              by_cases hj : j ∈ C
              · simp [mkRealParty, hj]
              · dsimp only [mkRealParty]
                simp only [hj, ↓reduceIte]
                refine MultiHComPartyState.ext rfl rfl rfl rfl (funext fun x => ?_) rfl rfl rfl rfl
                exact (hmb ω _ hj).symm
            · funext e
              refine congrArg HCom2State.mk (funext fun role => ?_)
              dsimp only [mkRealHm, mkRealBank]
              split_ifs with hrC
              · rfl
              · congr 1
                funext slot
                exact (hrb ω _ hrC slot).symm)
          (by
            dsimp only [multiHComIdealNetStep]
            rw [ite_eq_left hcond]
            simp only [hch]
            rw [ite_eq_left hs])
          hInv' le_rfl hk
      · by_cases hready : (s.dataCommitted (ck.sender, ck.id) && s.maskCommitted ck) = true
        · have hdc : s.dataCommitted (ck.sender, ck.id) = true :=
            ((Bool.and_eq_true _ _).mp hready).1
          have hmc : s.maskCommitted ck = true := (Bool.and_eq_true _ _).mp hready |>.2
          obtain ⟨_, hbSome⟩ := hInv.dataCom ck.sender ck.id hs hdc
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hbSome
          let idx : MaskIdx n κ (cap κ) :=
            (ck.sender, ⟨ck.id, hparts.1⟩, ck.challenger, ⟨ck.round, hparts.2.1⟩)
          let ids := multiHComCheckIds κ ck.id ck.challenger ck.round ch
          let shift := ch && b
          let sNext : Bool → MultiHComSimState n := fun z =>
            { s with pub := s.pub.setResponse ck z, hm := setOpenedAllPeers ck.sender ids z s.hm }
          have hIndep : ∀ z ω r,
              mkRealMultiHCom κ (cap κ) C (Function.update ω idx r) (sNext z, sF) =
                mkRealMultiHCom κ (cap κ) C ω (sNext z, sF) := by
            intro z ω r
            dsimp only [mkRealMultiHCom]
            refine Prod.ext ?_ ?_
            · refine MultiHComHybridState.ext (funext fun j => ?_) rfl
              by_cases hj : j ∈ C
              · simp [mkRealParty, hj]
              · dsimp only [mkRealParty]
                simp only [hj, ↓reduceIte]
                refine MultiHComPartyState.ext rfl rfl rfl rfl (funext fun x => ?_) rfl rfl rfl rfl
                exact realMaskBit_setResponse_indep κ (cap κ) s sF ck hparts.1 hparts.2.1 ch z hch
                  ω r _
            · funext e
              refine congrArg HCom2State.mk (funext fun role => ?_)
              dsimp only [mkRealHm, mkRealBank]
              split_ifs
              · rfl
              · congr 1
                funext slot
                exact realBits_setResponse_indep κ (cap κ) s sF ck hparts.1 hparts.2.1 ch z hch
                  ω r _ slot
          have hrealEq : ∀ ω,
              multiHComRealNetStep κ (cap κ) C (.respondCheck ck zCorrupt)
                (mkRealMultiHCom κ (cap κ) C ω (s, sF)).1
                (mkRealMultiHCom κ (cap κ) C ω (s, sF)).2 =
              PMF.pure (.pubBit (some (ω idx ^^ shift)),
                mkRealMultiHCom κ (cap κ) C ω (sNext (ω idx ^^ shift), sF)) := by
            intro ω
            let z := ω idx ^^ shift
            dsimp only [multiHComRealNetStep, mkRealMultiHCom]
            have hreadyR : ((mkRealParty κ (cap κ) C s sF ω ck.sender).dataCommitted ck.id &&
                (mkRealParty κ (cap κ) C s sF ω ck.sender).maskCommitted
                  (ck.id, ck.challenger, ck.round)) = true := by
              simpa [mkRealParty, hs] using hready
            rw [ite_eq_left hcond]
            simp only [hch]
            rw [ite_eq_right hs, ite_eq_left hreadyR]
            have hmb0 : realMaskBit κ (cap κ) s sF ω ck = ω idx := by
              dsimp only [realMaskBit]
              have hc : ck.id < cap κ ∧ ck.round < κ + 1 ∧ s.maskCommitted ck = true :=
                ⟨hparts.1, hparts.2.1, hmc⟩
              rw [dite_eq_left hc, hch, hparts.2.2]
            have hzEq : ((mkRealParty κ (cap κ) C s sF ω ck.sender).maskBit
                  (ck.id, ck.challenger, ck.round) ^^
                (ch && ((mkRealParty κ (cap κ) C s sF ω ck.sender).localBit ck.id).getD false)) =
                z := by
              simp only [mkRealParty, hs, ↓reduceIte, hb, Option.getD_some]
              change (realMaskBit κ (cap κ) s sF ω ck ^^ shift) = z
              rw [hmb0]
            rw [hzEq]
            refine congrArg PMF.pure (Prod.ext rfl (Prod.ext ?_ ?_))
            · refine MultiHComHybridState.ext (funext fun j => ?_) rfl
              by_cases hj : j ∈ C
              · simp [mkRealParty, hj]
              · dsimp only [mkRealParty]
                simp only [hj, ↓reduceIte]
                refine MultiHComPartyState.ext rfl rfl rfl rfl (funext fun x => ?_) rfl rfl rfl rfl
                exact (realMaskBit_setResponse_of_xor κ (cap κ) s sF ck hparts.1 hparts.2.1 ch b hch
                  hparts.2.2 hmc hb ω _).symm
            · funext e
              refine congrArg HCom2State.mk (funext fun role => ?_)
              have hrbEq : ∀ owner slot,
                  realBits κ (cap κ) (sNext z) sF ω owner slot =
                    realBits κ (cap κ) s sF ω owner slot := fun owner slot => by
                dsimp only [realBits]
                split_ifs <;> first
                  | rfl
                  | exact congrArg some (realMaskBit_setResponse_of_xor κ (cap κ) s sF ck
                      hparts.1 hparts.2.1 ch b hch hparts.2.2 hmc hb ω _)
              by_cases ho : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = ck.sender
              · erw [applySenderAllPeers_bank_of_eq ck.sender _ _ e role ho (Or.inr ⟨_, rfl⟩)]
                dsimp only [mkRealHm, mkRealBank]
                rw [ite_eq_right (ho ▸ hs), ite_eq_right (ho ▸ hs),
                  setOpenedAllPeers_bank_of_eq ck.sender ids z s.hm e role ho]
                have hAll : ({ (s.hm e).bank role with
                    bits := realBits κ (cap κ) s sF ω ck.sender } : HComState).allCommitted ids =
                    true := by
                  cases ch <;> simp [ids, multiHComCheckIds, HComState.allCommitted,
                    realBits_maskSlot _ _ _ _ _ _ _ _ hparts.2.1, realBits_dataSlot, hdc, hmc, hb]
                have hXor : xorBits (realBits κ (cap κ) s sF ω ck.sender) ids = z := by
                  cases ch <;> simp [ids, multiHComCheckIds, xorBits,
                    realBits_maskSlot _ _ _ _ _ _ _ _ hparts.2.1, realBits_dataSlot,
                    hdc, hmc, hb, hmb0, z, shift]
                simp only [ho, HComState.stepSender]
                change (if ({ (s.hm e).bank role with
                    bits := realBits κ (cap κ) s sF ω ck.sender } : HComState).allCommitted ids =
                    true then
                  (none, { (s.hm e).bank role with
                    bits := realBits κ (cap κ) s sF ω ck.sender
                    opened := Function.update ((s.hm e).bank role).opened ids
                      (some (xorBits (realBits κ (cap κ) s sF ω ck.sender) ids)) })
                else (none, { (s.hm e).bank role with
                    bits := realBits κ (cap κ) s sF ω ck.sender })).2 = _
                rw [hAll, ite_eq_left rfl, hXor]
                dsimp only
                congr 1
                funext slot
                exact (hrbEq ck.sender slot).symm
              · erw [applySenderAllPeers_bank_of_ne ck.sender _ _ e role ho]
                dsimp only [mkRealHm, mkRealBank]
                rw [setOpenedAllPeers_bank_of_ne ck.sender ids z s.hm e role ho]
                split_ifs
                · rfl
                · congr 1
                  funext slot
                  exact (hrbEq _ slot).symm
          have hlhs :
              (multiHComKernel κ (cap κ) C (s, sF)).bind (fun t =>
                (Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
                  (.inr (.inr (.outer (.respondCheck ck zCorrupt))))).run t)).bind k₁) =
              unifBool.eval.bind fun z =>
                (multiHComKernel κ (cap κ) C (sNext z, sF)).bind fun t =>
                  k₁ (.inr (.inl (.pubBit (some z))), t) := by
            dsimp only [multiHComKernel]
            rw [PMF.bind_map]
            have h1 : ∀ ω,
                (Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
                  (.inr (.inr (.outer (.respondCheck ck zCorrupt))))).run
                  (mkRealMultiHCom κ (cap κ) C ω (s, sF)))).bind k₁ =
                k₁ (.inr (.inl (.pubBit (some (ω idx ^^ shift)))),
                  mkRealMultiHCom κ (cap κ) C ω (sNext (ω idx ^^ shift), sF)) := fun ω => by
              dsimp only [mkRealMultiHCom]
              erw [closeEval_multiHComReal_net]
              dsimp only [mkRealMultiHCom] at hrealEq
              rw [hrealEq ω, PMF.pure_map]
              erw [PMF.pure_bind]
            trans (PMF.uniformOfFintype (MaskCoins n κ (cap κ))).bind fun ω =>
                k₁ (.inr (.inl (.pubBit (some (ω idx ^^ shift)))),
                  mkRealMultiHCom κ (cap κ) C ω (sNext (ω idx ^^ shift), sF))
            · congr 1
              funext ω
              exact h1 ω
            · have hxor := congrArg (fun p => p.bind k₁) (uniformOfFintype_map_xor idx shift
                (fun z ω => ((.inr (.inl (.pubBit (some z))) : MultiHComRealR n),
                  mkRealMultiHCom κ (cap κ) C ω (sNext z, sF)))
                (fun z ω r => Prod.ext rfl (hIndep z ω r)))
              simpa only [PMF.bind_map, PMF.bind_bind, Function.comp_def] using hxor
          have hrhs :
              (Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol
                  (multiHComSim n cap) κ C).handle
                  (.inr (.inr (.outer (.respondCheck ck zCorrupt))))).run (s, sF))).bind k₂ =
              unifBool.eval.bind fun z => k₂ (.inr (.inl (.pubBit (some z))), (sNext z, sF)) := by
            erw [closeEval_multiHComIdeal_net]
            dsimp only [multiHComIdealNetStep]
            rw [ite_eq_left hcond]
            simp only [hch]
            rw [ite_eq_right hs, ite_eq_left hready, PMF.map_comp]
            erw [PMF.bind_map]
            rfl
          rw [hlhs, hrhs]
          refine CloseTo.bind_right unifBool.eval fun z _ => ?_
          have hcor : ∀ e role, pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role ∈ C →
              ((sNext z).hm e).bank role = (s.hm e).bank role := fun e role hrole =>
            setOpenedAllPeers_bank_of_ne ck.sender ids z s.hm e role (fun h => hs (h ▸ hrole))
          rw [totalBudget_congr_corrupt (s₁ := s) (s₂ := sNext z) rfl
            (fun e r h => (hcor e r h).symm)]
          exact hk (.inr (.inl (.pubBit (some z)))) (sNext z, sF)
            (inv_outer_respondCheck_hon hInv ck hs hval ch z hch hparts.2.2 hdc hmc)
        · refine closeTo_step_outer_of_det cap κ C (.respondCheck ck zCorrupt)
            (r := .pubBit none) (s' := s) (sF' := sF)
            (fun ω => by
              dsimp only [multiHComRealNetStep, mkRealMultiHCom]
              have hreadyR : ((mkRealParty κ (cap κ) C s sF ω ck.sender).dataCommitted ck.id &&
                  (mkRealParty κ (cap κ) C s sF ω ck.sender).maskCommitted
                    (ck.id, ck.challenger, ck.round)) ≠ true := by
                simpa [mkRealParty, hs] using hready
              rw [ite_eq_left hcond]
              simp only [hch]
              rw [ite_eq_right hs, ite_eq_right hreadyR])
            (by
              dsimp only [multiHComIdealNetStep]
              rw [ite_eq_left hcond]
              simp only [hch]
              rw [ite_eq_right hs, ite_eq_right hready])
            hInv le_rfl hk
  · refine closeTo_step_outer_of_det cap κ C (.respondCheck ck zCorrupt)
      (r := .pubBit (s.pub.response ck)) (s' := s) (sF' := sF)
      (fun ω => by
        dsimp only [multiHComRealNetStep, mkRealMultiHCom]
        rw [ite_eq_right hcond])
      (by
        dsimp only [multiHComIdealNetStep]
        rw [ite_eq_right hcond])
      hInv le_rfl hk

/-- Step discharge for `.outer (.abort sender)`. -/
theorem closeTo_step_multiHCom_outer_abort {n : ℕ} {β : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (sender : Fin n)
    (s : MultiHComSimState n) (sF : MultiHComState n) (hInv : MultiHComInv κ (cap κ) C s sF)
    (k₁ : MultiHComRealR n × MultiHComRealState n → PMF β)
    (k₂ : MultiHComRealR n × MultiHComIdealState n → PMF β)
    (hk : ∀ r st'', MultiHComInv κ (cap κ) C st''.1 st''.2 →
      CloseTo ((multiHComKernel κ (cap κ) C st'').bind fun t => k₁ (r, t)) (k₂ (r, st''))
        (multiHComTotalBudget κ (cap κ) C st'')) :
    CloseTo ((multiHComKernel κ (cap κ) C (s, sF)).bind fun t =>
        (Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
          (.inr (.inr (.outer (.abort sender))))).run t)).bind k₁)
      ((Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol
          (multiHComSim n cap) κ C).handle
          (.inr (.inr (.outer (.abort sender))))).run (s, sF))).bind k₂)
      (multiHComTotalBudget κ (cap κ) C (s, sF)) := by
  let s' : MultiHComSimState n := { s with aborted := Function.update s.aborted sender true }
  let sF' : MultiHComState n := (sF.stepBackdoor (.abort sender)).2
  have hbits : ∀ j, (sF'.bank j).bits = (sF.bank j).bits := fun j => by
    by_cases hj : j = sender <;> simp [sF', MultiHComState.stepBackdoor, hj]
  have hInv' : MultiHComInv κ (cap κ) C s' sF' :=
    { hInv with
      capF := fun j => by
        by_cases hj : j = sender
        · subst hj
          simpa [sF', MultiHComState.stepBackdoor] using hInv.capF j
        · simpa [sF', MultiHComState.stepBackdoor, hj] using hInv.capF j
      idealComDel := fun j r id hc => by
        rw [hbits]
        have hc0 : (sF.bank j).comDelivered (id, r) = true := by
          by_cases hj : j = sender <;> simpa [sF', MultiHComState.stepBackdoor, hj] using hc
        exact hInv.idealComDel j r id hc0
      idealOpen := fun j ids v hv => by
        rw [hbits]
        have hv0 : (sF.bank j).opened ids = some v := by
          by_cases hj : j = sender <;> simpa [sF', MultiHComState.stepBackdoor, hj] using hv
        have h0 := hInv.idealOpen j ids v hv0
        exact ⟨by simpa [MultiHComBank.allCommitted, hbits] using h0.1, h0.2⟩
      idealOpenDel := fun j r ids ho => by
        by_cases hj : j = sender <;>
          simpa [sF', MultiHComState.stepBackdoor, hj] using hInv.idealOpenDel j r ids
            (by
              by_cases hj' : j = sender <;>
                simpa [sF', MultiHComState.stepBackdoor, hj'] using ho)
      dataCom := fun j id hj hdc => by
        rw [hbits]
        exact hInv.dataCom j id hj hdc
      openSent := fun j ids hj hos => by
        have h0 := hInv.openSent j ids hj hos
        refine ⟨?_, h0.2⟩
        by_cases hjs : j = sender <;> simpa [sF', MultiHComState.stepBackdoor, hjs] using h0.1
      comDelSync := fun r j id hr => by
        by_cases hjs : j = sender <;>
          simpa [s', sF', MultiHComState.stepBackdoor, hjs] using hInv.comDelSync r j id hr
      openDelSync := fun r j ids hr => by
        by_cases hjs : j = sender <;>
          simpa [s', sF', MultiHComState.stepBackdoor, hjs] using hInv.openDelSync r j ids hr
      abortedSync := fun j => by
        by_cases hjs : j = sender
        · subst hjs
          simp [s', sF', MultiHComState.stepBackdoor]
        · simpa [s', sF', MultiHComState.stepBackdoor, hjs] using hInv.abortedSync j
      honBits := fun e role hrole slot => by
        change (((s.hm e).bank role).bits slot).isSome =
          (realBits κ (cap κ) s sF' (fun _ => false)
            (pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role) slot).isSome
        rw [realBits_congr_f_meta κ (cap κ) s hbits]
        exact hInv.honBits e role hrole slot
      honOpened := fun e role hrole slots v hv => by
        rcases hInv.honOpened e role hrole slots v hv with h1 | ⟨ids, hos, hop, hmap⟩
        · exact Or.inl h1
        · refine Or.inr ⟨ids, hos, ?_, hmap⟩
          by_cases hjs : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = sender <;>
            simpa [sF', MultiHComState.stepBackdoor, hjs] using hop
      corruptBitWitness := fun j hj id b hb => by
        rw [hbits] at hb
        exact hInv.corruptBitWitness j hj id b hb
      corruptComMatch := fun j hj id r hr hc => by
        have hc0 : (sF.bank j).comDelivered (id, r) = true := by
          by_cases hjs : j = sender <;> simpa [sF', MultiHComState.stepBackdoor, hjs] using hc
        rw [hbits]
        exact hInv.corruptComMatch j hj id r hr hc0 }
  refine closeTo_step_outer_of_det cap κ C (.abort sender)
    (r := .ack) (s' := s') (sF' := sF') (fun ω => ?_) (by rfl) hInv' le_rfl hk
  dsimp only [multiHComRealNetStep, mkRealMultiHCom]
  refine congrArg PMF.pure (Prod.ext rfl (Prod.ext ?_ ?_))
  · refine MultiHComHybridState.ext (funext fun j => ?_) rfl
    by_cases hj : j ∈ C
    · simp [setAbortAll, mkRealParty, hj]
    · refine MultiHComPartyState.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · funext x
        simpa [setAbortAll, mkRealParty, hj] using (hbits j).symm ▸ rfl
      · funext x
        dsimp only [setAbortAll, mkRealParty]
        simp only [hj, ↓reduceIte]
        by_cases hjs : j = sender <;> simp [sF', MultiHComState.stepBackdoor, hjs]
      · funext x
        simp [setAbortAll, mkRealParty, hj, s']
      · funext x
        simp [setAbortAll, mkRealParty, hj, s']
      · funext x
        dsimp only [setAbortAll, mkRealParty]
        simp only [hj, ↓reduceIte]
        exact (realMaskBit_congr_f_meta κ (cap κ) s hbits ω _).symm
      · funext x
        simp [setAbortAll, mkRealParty, hj, s']
      · funext x
        by_cases hx : x.1 = sender <;> simp [setAbortAll, mkRealParty, hj, s', sF',
          MultiHComState.stepBackdoor, hx]
      · funext x
        by_cases hx : x.1 = sender <;> simp [setAbortAll, mkRealParty, hj, s', sF',
          MultiHComState.stepBackdoor, hx]
      · funext x
        by_cases hx : x = sender <;> simp [setAbortAll, mkRealParty, hj, s', sF',
          MultiHComState.stepBackdoor, hx]
  · funext e
    refine congrArg HCom2State.mk (funext fun role => ?_)
    dsimp only [mkRealHm, mkRealBank]
    split_ifs
    · rfl
    · congr 1
      funext slot
      exact (realBits_congr_f_meta κ (cap κ) s hbits ω _ slot).symm

end Cslib.Crypto.Protocols.UC

end
