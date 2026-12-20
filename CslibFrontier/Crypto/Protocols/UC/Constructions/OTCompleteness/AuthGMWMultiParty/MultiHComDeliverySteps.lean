/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComNetSteps
import CslibFrontier.Tactic.UpdateSimp

/-!
# Outer-Network Delivery and Opening Steps for `multiHComProtocol`

This module discharges the deterministic outer `MultiHComNetQ` delivery and honest opening steps
for `Machine.closeTo_eval_run_of_kernel` (`deliverCommit`, `execOpen`, and `deliverOpen`). The
adaptive Markov halving step (`sampleChallenge`) and top-level dispatch sit in
`MultiHComChallengeSteps`.

## Main results

* `Cslib.Crypto.Protocols.UC.closeTo_step_multiHCom_outer_deliverCommit`: commitment delivery step
  discharge.
* `Cslib.Crypto.Protocols.UC.closeTo_step_multiHCom_outer_execOpen`: honest opening step
  discharge.
* `Cslib.Crypto.Protocols.UC.closeTo_step_multiHCom_outer_deliverOpen`: opening delivery step
  discharge.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.3: simulation-based UC
  security adapted to this library's call-bounded static-corruption port model.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped ENNReal

/-! ### Private shared state-congruence and ideal-update helpers -/

private theorem realMaskBit_congr_owner {n : ℕ} (κ c : ℕ) {s₁ s₂ : MultiHComSimState n}
    {sF₁ sF₂ : MultiHComState n} {ω : MaskCoins n κ c} {ck : CheckKey n}
    (hmc : s₁.maskCommitted ck = s₂.maskCommitted ck)
    (hch : s₁.pub.challenge ck = s₂.pub.challenge ck)
    (hre : s₁.pub.response ck = s₂.pub.response ck)
    (hbits : (sF₁.bank ck.sender).bits ck.id = (sF₂.bank ck.sender).bits ck.id) :
    realMaskBit κ c s₁ sF₁ ω ck = realMaskBit κ c s₂ sF₂ ω ck := by
  dsimp only [realMaskBit]
  simp only [hmc, hch, hre]
  split_ifs <;> simp [hbits]

private theorem realBits_congr_owner {n : ℕ} (κ c : ℕ) {s₁ s₂ : MultiHComSimState n}
    {sF₁ sF₂ : MultiHComState n} {ω : MaskCoins n κ c} {owner : Fin n}
    (hdc : ∀ id, s₁.dataCommitted (owner, id) = s₂.dataCommitted (owner, id))
    (hmc : ∀ id k t, s₁.maskCommitted ⟨owner, id, k, t⟩ = s₂.maskCommitted ⟨owner, id, k, t⟩)
    (hch : ∀ id k t, s₁.pub.challenge ⟨owner, id, k, t⟩ = s₂.pub.challenge ⟨owner, id, k, t⟩)
    (hre : ∀ id k t, s₁.pub.response ⟨owner, id, k, t⟩ = s₂.pub.response ⟨owner, id, k, t⟩)
    (hbits : (sF₁.bank owner).bits = (sF₂.bank owner).bits) (slot : ℕ) :
    realBits κ c s₁ sF₁ ω owner slot = realBits κ c s₂ sF₂ ω owner slot := by
  dsimp only [realBits]
  by_cases hrem : slot % (n * (κ + 1) + 1) = 0
  · simp only [hrem, ↓reduceIte, hdc, hbits]
  · simp only [hrem, ↓reduceIte]
    split_ifs with hk
    · next h1 h2 =>
      exact congrArg some (realMaskBit_congr_owner κ c (hmc _ _ _) (hch _ _ _) (hre _ _ _)
        (congrFun hbits _))
    · next h1 h2 =>
      rw [hmc _ _ _] at h1
      exact absurd h1 h2
    · next h1 h2 =>
      rw [← hmc _ _ _] at h2
      exact absurd h2 h1
    · rfl
    · rfl

private theorem bank_update_congr_eq {n : ℕ} {sF sF' : MultiHComState n} {sender : Fin n}
    {b : MultiHComBank n} (hF : ∀ j, sF'.bank j = if j = sender then b else sF.bank j)
    {α : Type*} (f : MultiHComBank n → α) (hf : f b = f (sF.bank sender)) (j : Fin n) :
    f (sF'.bank j) = f (sF.bank j) := by
  rw [hF j]
  split_ifs with hjs
  · subst hjs
    exact hf
  · rfl

private theorem bank_update_field_eq {n : ℕ} {sF sF' : MultiHComState n} {sender : Fin n}
    {b : MultiHComBank n} (hF : ∀ j, sF'.bank j = if j = sender then b else sF.bank j)
    {α : Type*} (f : MultiHComBank n → α) (j : Fin n) :
    f (sF'.bank j) = if j = sender then f b else f (sF.bank j) := by
  rw [hF j]
  split_ifs <;> rfl

private theorem triple_pair_sync {n : ℕ} {α : Type} [DecidableEq α]
    {r sender r' j : Fin n} {x x' : α}
    (sim : Fin n × Fin n × α → Bool) (bank : Fin n → α × Fin n → Bool)
    (hsync : sim (r', j, x') = bank j (x', r')) :
    Function.update sim (r, sender, x) true (r', j, x') =
      (if j = sender then Function.update (bank sender) (x, r) true else bank j) (x', r') := by
  by_cases hjs : j = sender
  · subst hjs
    by_cases hp : (r', x') = (r, x)
    · cases hp
      update_simp
    · have hp1 : (r', j, x') ≠ (r, j, x) :=
        fun h => hp (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2)
      have hp2 : (x', r') ≠ (x, r) := fun h => hp (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      simp only [↓reduceIte]
      update_simp
      exact hsync
  · have hp1 : (r', j, x') ≠ (r, sender, x) := fun h => hjs (Prod.mk.inj (Prod.mk.inj h).2).1
    simp only [hjs, ↓reduceIte]
    update_simp
    exact hsync

private theorem mkRealParty_notMem_ext {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    (s s' : MultiHComSimState n) (sF sF' : MultiHComState n) (ω : MaskCoins n κ c)
    {j : Fin n} (hj : j ∉ C) (hpub : s'.pub = s.pub) (hdc : s'.dataCommitted = s.dataCommitted)
    (hmc : s'.maskCommitted = s.maskCommitted) (hopenReq : (sF'.bank j).opened = (sF.bank j).opened)
    (hbits : (sF'.bank j).bits = (sF.bank j).bits)
    (hab : ∀ j', (sF'.bank j').aborted = (sF.bank j').aborted)
    {p : MultiHComPartyState n}
    (hos : ∀ ids', p.openSent ids' = s'.openSent (j, ids'))
    (hcd : ∀ j' id', p.comDelivered (j', id') = (sF'.bank j').comDelivered (id', j))
    (hop : ∀ j' ids', p.opened (j', ids') =
      if (sF'.bank j').openDelivered (ids', j) then (sF'.bank j').opened ids' else none)
    (hlb : p.localBit = (mkRealParty κ c C s sF ω j).localBit := by rfl)
    (hor : p.openReq = (mkRealParty κ c C s sF ω j).openReq := by rfl)
    (hdc' : p.dataCommitted = (mkRealParty κ c C s sF ω j).dataCommitted := by rfl)
    (hmc' : p.maskCommitted = (mkRealParty κ c C s sF ω j).maskCommitted := by rfl)
    (hmb' : p.maskBit = (mkRealParty κ c C s sF ω j).maskBit := by rfl)
    (hab' : p.aborted = (mkRealParty κ c C s sF ω j).aborted := by rfl) :
    p = mkRealParty κ c C s' sF' ω j := by
  dsimp only [mkRealParty] at hlb hor hdc' hmc' hmb' hab' ⊢
  rw [ite_eq_right hj] at hlb hor hdc' hmc' hmb' hab' ⊢
  refine MultiHComPartyState.ext (hlb.trans hbits.symm)
    (hor.trans (funext fun ids => by rw [hopenReq]))
    (hdc'.trans (funext fun id' => by rw [hdc]))
    (hmc'.trans (funext fun ⟨id', k', t'⟩ => by rw [hmc]))
    (hmb'.trans (funext fun ⟨id', k', t'⟩ =>
      realMaskBit_congr_owner κ c (by rw [hmc]) (by rw [hpub]) (by rw [hpub])
        (congrFun hbits.symm _)))
    (funext hos) (funext fun ⟨j', id'⟩ => hcd j' id') (funext fun ⟨j', ids'⟩ => hop j' ids')
    (hab'.trans (funext fun j' => (hab j').symm))

private theorem mkRealParty_updParty_eq {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    {s s' : MultiHComSimState n} {sF sF' : MultiHComState n} (ω : MaskCoins n κ c)
    {u : Fin n} (hu : u ∉ C) (p' : MultiHComPartyState n)
    (hpub : s'.pub = s.pub) (hdc : s'.dataCommitted = s.dataCommitted)
    (hmc : s'.maskCommitted = s.maskCommitted)
    (hopen : ∀ j ∉ C, (sF'.bank j).opened = (sF.bank j).opened)
    (hbits : ∀ j ∉ C, (sF'.bank j).bits = (sF.bank j).bits)
    (hab : ∀ j', (sF'.bank j').aborted = (sF.bank j').aborted)
    (hosSelf : ∀ ids', p'.openSent ids' = s'.openSent (u, ids'))
    (hcdSelf : ∀ j' id', p'.comDelivered (j', id') = (sF'.bank j').comDelivered (id', u))
    (hopSelf : ∀ j' ids', p'.opened (j', ids') =
      if (sF'.bank j').openDelivered (ids', u) then (sF'.bank j').opened ids' else none)
    (hos : ∀ j ∉ C, j ≠ u → ∀ ids', s.openSent (j, ids') = s'.openSent (j, ids'))
    (hcd : ∀ j ∉ C, j ≠ u → ∀ j' id',
      (sF.bank j').comDelivered (id', j) = (sF'.bank j').comDelivered (id', j))
    (hop : ∀ j ∉ C, j ≠ u → ∀ j' ids',
      (if (sF.bank j').openDelivered (ids', j) then (sF.bank j').opened ids' else none) =
      (if (sF'.bank j').openDelivered (ids', j) then (sF'.bank j').opened ids' else none))
    (hlb : p'.localBit = (mkRealParty κ c C s sF ω u).localBit := by rfl)
    (hor : p'.openReq = (mkRealParty κ c C s sF ω u).openReq := by rfl)
    (hdc' : p'.dataCommitted = (mkRealParty κ c C s sF ω u).dataCommitted := by rfl)
    (hmc' : p'.maskCommitted = (mkRealParty κ c C s sF ω u).maskCommitted := by rfl)
    (hmb' : p'.maskBit = (mkRealParty κ c C s sF ω u).maskBit := by rfl)
    (hab' : p'.aborted = (mkRealParty κ c C s sF ω u).aborted := by rfl) :
    ({ party := mkRealParty κ c C s sF ω, pub := s.pub } : MultiHComHybridState n).updParty u p' =
      { party := mkRealParty κ c C s' sF' ω, pub := s'.pub } := by
  refine MultiHComHybridState.ext (funext fun j => ?_) hpub.symm
  by_cases hj : j ∈ C
  · have hju : j ≠ u := fun h => hu (h ▸ hj)
    simp [MultiHComHybridState.updParty, Function.update_of_ne hju, mkRealParty, hj]
  · by_cases hju : j = u
    · subst hju
      simp only [MultiHComHybridState.updParty, Function.update_self]
      exact mkRealParty_notMem_ext κ c C s s' sF sF' ω hj hpub hdc hmc (hopen j hj) (hbits j hj)
        hab hosSelf hcdSelf hopSelf hlb hor hdc' hmc' hmb' hab'
    · simp only [MultiHComHybridState.updParty, Function.update_of_ne hju]
      exact mkRealParty_notMem_ext κ c C s s' sF sF' ω hj hpub hdc hmc (hopen j hj) (hbits j hj)
        hab (fun ids' => by simp only [mkRealParty, hj, ↓reduceIte, hos j hj hju ids'])
        (fun j' id' => by simp only [mkRealParty, hj, ↓reduceIte, hcd j hj hju j' id'])
        (fun j' ids' => by simp only [mkRealParty, hj, ↓reduceIte, hop j hj hju j' ids'])

private theorem mkRealHm_congr_of_bank_bits {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    {s s' : MultiHComSimState n} {sF sF' : MultiHComState n}
    (hdc : s'.dataCommitted = s.dataCommitted) (hmc : s'.maskCommitted = s.maskCommitted)
    (hpub : s'.pub = s.pub) (hhm : s'.hm = s.hm)
    (hbo : ∀ owner ∉ C, (sF'.bank owner).bits = (sF.bank owner).bits) (ω : MaskCoins n κ c) :
    mkRealHm κ c C s' sF' ω = mkRealHm κ c C s sF ω := by
  funext e
  dsimp only [mkRealHm]
  refine congrArg HCom2State.mk (funext fun role => ?_)
  dsimp only [mkRealBank]
  rw [hhm]
  split_ifs with ho
  · rfl
  · congr 1
    funext slot
    exact realBits_congr_owner κ c (fun id => by rw [hdc]) (fun id k t => by rw [hmc])
      (fun id k t => by rw [hpub]) (fun id k t => by rw [hpub]) (hbo _ ho) slot

private theorem mkRealMultiHCom_updReceiver_bank {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    {s s' : MultiHComSimState n} {sF sF' : MultiHComState n} (ω : MaskCoins n κ c)
    {r sender : Fin n} (hr : r ∉ C) (p' : MultiHComPartyState n) {b : MultiHComBank n}
    (hpub : s'.pub = s.pub) (hdc : s'.dataCommitted = s.dataCommitted)
    (hmc : s'.maskCommitted = s.maskCommitted) (hos : s'.openSent = s.openSent)
    (hhm : s'.hm = s.hm)
    (hbank : ∀ j, sF'.bank j = if j = sender then b else sF.bank j)
    (hbits : b.bits = (sF.bank sender).bits) (hopen : b.opened = (sF.bank sender).opened)
    (hab : b.aborted = (sF.bank sender).aborted)
    (hcdSelf : ∀ j' id', p'.comDelivered (j', id') = (sF'.bank j').comDelivered (id', r))
    (hopSelf : ∀ j' ids', p'.opened (j', ids') =
      if (sF'.bank j').openDelivered (ids', r) then (sF'.bank j').opened ids' else none)
    (hcd : ∀ j ∉ C, j ≠ r → ∀ j' id',
      (sF.bank j').comDelivered (id', j) = (sF'.bank j').comDelivered (id', j))
    (hop : ∀ j ∉ C, j ≠ r → ∀ j' ids',
      (if (sF.bank j').openDelivered (ids', j) then (sF.bank j').opened ids' else none) =
      (if (sF'.bank j').openDelivered (ids', j) then (sF'.bank j').opened ids' else none))
    (hlb : p'.localBit = (mkRealParty κ c C s sF ω r).localBit := by rfl)
    (hor : p'.openReq = (mkRealParty κ c C s sF ω r).openReq := by rfl)
    (hdc' : p'.dataCommitted = (mkRealParty κ c C s sF ω r).dataCommitted := by rfl)
    (hmc' : p'.maskCommitted = (mkRealParty κ c C s sF ω r).maskCommitted := by rfl)
    (hmb' : p'.maskBit = (mkRealParty κ c C s sF ω r).maskBit := by rfl)
    (hos' : p'.openSent = (mkRealParty κ c C s sF ω r).openSent := by rfl)
    (hab' : p'.aborted = (mkRealParty κ c C s sF ω r).aborted := by rfl) :
    PMF.pure (MultiHComNetR.ack,
        ({ party := mkRealParty κ c C s sF ω, pub := s.pub } : MultiHComHybridState n).updParty r
          p', mkRealHm κ c C s sF ω) =
      PMF.pure (MultiHComNetR.ack, mkRealMultiHCom κ c C ω (s', sF')) :=
  congrArg PMF.pure (Prod.ext rfl (Prod.ext (mkRealParty_updParty_eq κ c C ω hr p'
    hpub hdc hmc (fun j _ => bank_update_congr_eq hbank MultiHComBank.opened hopen j)
    (fun j _ => bank_update_congr_eq hbank MultiHComBank.bits hbits j)
    (bank_update_congr_eq hbank MultiHComBank.aborted hab)
    (fun ids' => by
      rw [hos']
      simp only [mkRealParty, hr, ↓reduceIte, hos])
    hcdSelf hopSelf (fun _ _ _ _ => by rw [hos]) hcd hop hlb hor hdc' hmc' hmb' hab')
    (mkRealHm_congr_of_bank_bits κ c C hdc hmc hpub hhm
      (fun o _ => bank_update_congr_eq hbank MultiHComBank.bits hbits o) ω).symm))

private theorem mkRealMultiHCom_corrupt_bank_eq {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    {s : MultiHComSimState n} {sF sF' : MultiHComState n} {sender : Fin n} (hs : sender ∈ C)
    {b : MultiHComBank n} (hbank : ∀ j, sF'.bank j = if j = sender then b else sF.bank j)
    (hcd : b.comDelivered = (sF.bank sender).comDelivered)
    (hod : b.openDelivered = (sF.bank sender).openDelivered)
    (hab : b.aborted = (sF.bank sender).aborted)
    (hop : ∀ ids j, (sF.bank sender).openDelivered (ids, j) = true →
      b.opened ids = (sF.bank sender).opened ids)
    (ω : MaskCoins n κ c) :
    mkRealMultiHCom κ c C ω (s, sF') = mkRealMultiHCom κ c C ω (s, sF) := by
  have hne : ∀ j, j ≠ sender → sF'.bank j = sF.bank j := fun j hj => by
    rw [hbank j, ite_eq_right hj]
  have hbo : ∀ o ∉ C, (sF'.bank o).bits = (sF.bank o).bits := fun o ho =>
    congrArg MultiHComBank.bits (hne o fun h => ho (h ▸ hs))
  dsimp only [mkRealMultiHCom]
  refine Prod.ext (MultiHComHybridState.ext (funext fun j => ?_) rfl)
    (mkRealHm_congr_of_bank_bits κ c C rfl rfl rfl rfl hbo ω)
  by_cases hj : j ∈ C
  · dsimp only [mkRealParty]
    rw [ite_eq_left hj, ite_eq_left hj]
  · have hjs : j ≠ sender := fun h => hj (h ▸ hs)
    refine (mkRealParty_notMem_ext κ c C s s sF sF' ω hj rfl rfl rfl
      (congrArg MultiHComBank.opened (hne j hjs)) (hbo j hj)
      (bank_update_congr_eq hbank MultiHComBank.aborted hab)
      (p := mkRealParty κ c C s sF ω j)
      (fun _ => by simp only [mkRealParty, hj, ↓reduceIte])
      (fun j' id' => by
        simp only [mkRealParty, hj, ↓reduceIte,
          bank_update_congr_eq hbank MultiHComBank.comDelivered hcd j'])
      (fun j' ids' => by
        simp only [mkRealParty, hj, ↓reduceIte,
          bank_update_congr_eq hbank MultiHComBank.openDelivered hod j']
        by_cases h : j' = sender
        · subst h
          rw [hbank j', ite_eq_left rfl]
          split_ifs with ho
          · exact (hop ids' j ho).symm
          · rfl
        · rw [hne j' h])).symm

private theorem inv_of_corrupt_bank_update {n : ℕ} {κ c : ℕ} {C : Finset (Fin n)}
    {s : MultiHComSimState n} {sF sF' : MultiHComState n} (hInv : MultiHComInv κ c C s sF)
    {sender : Fin n} (hs : sender ∈ C) {b : MultiHComBank n}
    (hbank : ∀ j, sF'.bank j = if j = sender then b else sF.bank j)
    (hcap : b.cap = (sF.bank sender).cap) (hab : b.aborted = (sF.bank sender).aborted)
    (hcd : b.comDelivered = (sF.bank sender).comDelivered)
    (hod : b.openDelivered = (sF.bank sender).openDelivered)
    (hidealOpen : ∀ ids v, b.opened ids = some v →
      b.allCommitted ids = true ∧ v = xorBits b.bits ids)
    (hidealComDel : ∀ r' id', (sF.bank sender).comDelivered (id', r') = true →
      (b.bits id').isSome = true)
    (hidealOpenDel : ∀ r' ids, (sF.bank sender).openDelivered (ids, r') = true →
      (b.opened ids).isSome = true)
    (hcbw : ∀ id' b', b.bits id' = some b' →
      ∃ r₀ ∉ C, ∃ hne₀ : sender ≠ r₀,
        pairSubBit s.hm sender r₀ hne₀ (multiHComDataSlot n κ id') = some b')
    (hccm : ∀ id' r', r' ∉ C → (sF.bank sender).comDelivered (id', r') = true →
      id' < c ∧ ∃ hne' : sender ≠ r',
        b.bits id' = pairSubBit s.hm sender r' hne' (multiHComDataSlot n κ id')) :
    MultiHComInv κ c C s sF' :=
  have hne : ∀ o ∉ C, sF'.bank o = sF.bank o := fun o ho =>
    (hbank o).trans (ite_eq_right fun (h : o = sender) => ho (h ▸ hs))
  { hInv with
    capF := fun j => (bank_update_congr_eq hbank MultiHComBank.cap hcap j).trans (hInv.capF j)
    idealOpen := fun j ids v hv => by
      rw [hbank j] at hv ⊢
      split_ifs at hv ⊢ with hjs
      · exact hidealOpen ids v hv
      · exact hInv.idealOpen j ids v hv
    idealComDel := fun j r' id' hc => by
      rw [bank_update_congr_eq hbank MultiHComBank.comDelivered hcd j] at hc
      rw [hbank j]
      split_ifs with hjs
      · subst hjs
        exact hidealComDel r' id' hc
      · exact hInv.idealComDel j r' id' hc
    idealOpenDel := fun j r' ids ho => by
      rw [bank_update_congr_eq hbank MultiHComBank.openDelivered hod j] at ho
      rw [hbank j]
      split_ifs with hjs
      · subst hjs
        exact hidealOpenDel r' ids ho
      · exact hInv.idealOpenDel j r' ids ho
    abortedSync := fun j => by
      rw [bank_update_congr_eq hbank MultiHComBank.aborted hab j]
      exact hInv.abortedSync j
    comDelSync := fun r' j id' hr' => by
      rw [bank_update_congr_eq hbank MultiHComBank.comDelivered hcd j]
      exact hInv.comDelSync r' j id' hr'
    openDelSync := fun r' j ids hr' => by
      rw [bank_update_congr_eq hbank MultiHComBank.openDelivered hod j]
      exact hInv.openDelSync r' j ids hr'
    dataCom := fun j id' hj hdc => by
      rw [hne j hj]
      exact hInv.dataCom j id' hj hdc
    openSent := fun j ids hj hos => by
      rw [hne j hj]
      exact hInv.openSent j ids hj hos
    honBits := fun e role hrole slot => by
      rw [realBits_congr_owner κ c (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun _ _ _ => rfl) (congrArg MultiHComBank.bits (hne _ hrole)) slot]
      exact hInv.honBits e role hrole slot
    honOpened := fun e role hrole slots v hw => by
      rw [hne _ hrole]
      exact hInv.honOpened e role hrole slots v hw
    corruptBitWitness := fun j hj id' b' hb' => by
      rw [hbank j] at hb'
      split_ifs at hb' with hjs
      · subst hjs
        exact hcbw id' b' hb'
      · exact hInv.corruptBitWitness j hj id' b' hb'
    corruptComMatch := fun j hj id' r' hr' hc => by
      rw [bank_update_congr_eq hbank MultiHComBank.comDelivered hcd j] at hc
      rw [hbank j]
      split_ifs with hjs
      · subst hjs
        exact hccm id' r' hr' hc
      · exact hInv.corruptComMatch j hj id' r' hr' hc }

private theorem inv_of_backdoor_del_update {n : ℕ} {κ c : ℕ} {C : Finset (Fin n)}
    {s s' : MultiHComSimState n} {sF sF' : MultiHComState n} (hInv : MultiHComInv κ c C s sF)
    {sender : Fin n} {b : MultiHComBank n}
    (hpub : s'.pub = s.pub) (hdc : s'.dataCommitted = s.dataCommitted)
    (hmc : s'.maskCommitted = s.maskCommitted) (hos : s'.openSent = s.openSent)
    (habS : s'.aborted = s.aborted) (hhm : s'.hm = s.hm)
    (hbank : ∀ j, sF'.bank j = if j = sender then b else sF.bank j)
    (hcap : b.cap = (sF.bank sender).cap) (hbits : b.bits = (sF.bank sender).bits)
    (hopen : b.opened = (sF.bank sender).opened) (hab : b.aborted = (sF.bank sender).aborted)
    (hidealComDel : ∀ r' id', b.comDelivered (id', r') = true →
      ((sF.bank sender).bits id').isSome = true)
    (hidealOpenDel : ∀ r' ids, b.openDelivered (ids, r') = true →
      ((sF.bank sender).opened ids).isSome = true)
    (hcomDelSync : ∀ r' j id', r' ∉ C →
      s'.comDelivered (r', j, id') = (sF'.bank j).comDelivered (id', r'))
    (hopenDelSync : ∀ r' j ids, r' ∉ C →
      s'.openDelivered (r', j, ids) = (sF'.bank j).openDelivered (ids, r'))
    (hccm : sender ∈ C → ∀ id' r', r' ∉ C → b.comDelivered (id', r') = true →
      id' < c ∧ ∃ hne' : sender ≠ r',
        (sF.bank sender).bits id' = pairSubBit s.hm sender r' hne' (multiHComDataSlot n κ id')) :
    MultiHComInv κ c C s' sF' :=
  have hbEq := bank_update_congr_eq hbank MultiHComBank.bits hbits
  have hoEq := bank_update_congr_eq hbank MultiHComBank.opened hopen
  { hInv with
    capF := fun j => (bank_update_congr_eq hbank MultiHComBank.cap hcap j).trans (hInv.capF j)
    capHm := hhm ▸ hInv.capHm
    hmCorruptOpen := hhm ▸ hInv.hmCorruptOpen
    hmComDel := hhm ▸ hInv.hmComDel
    hmOpenDel := hhm ▸ hInv.hmOpenDel
    idealOpen := fun j ids v hv => by
      rw [hoEq j] at hv
      have h0 := hInv.idealOpen j ids v hv
      dsimp only [MultiHComBank.allCommitted] at h0 ⊢
      rw [hbEq j]
      exact h0
    idealComDel := fun j r' id' hc => by
      rw [hbEq j]
      rw [hbank j] at hc
      split_ifs at hc with hjs
      · subst hjs
        exact hidealComDel r' id' hc
      · exact hInv.idealComDel j r' id' hc
    idealOpenDel := fun j r' ids ho => by
      rw [hoEq j]
      rw [hbank j] at ho
      split_ifs at ho with hjs
      · subst hjs
        exact hidealOpenDel r' ids ho
      · exact hInv.idealOpenDel j r' ids ho
    abortedSync := fun j => by
      rw [habS, bank_update_congr_eq hbank MultiHComBank.aborted hab j]
      exact hInv.abortedSync j
    comDelSync := hcomDelSync
    openDelSync := hopenDelSync
    dataCom := fun j id' hj hdc' => by
      rw [hbEq j]
      exact hInv.dataCom j id' hj (hdc ▸ hdc')
    maskCom := hdc ▸ hmc ▸ hInv.maskCom
    respHon := hpub ▸ hdc ▸ hmc ▸ hInv.respHon
    openSent := fun j ids hj hos' => by
      rw [hoEq j, hdc]
      exact hInv.openSent j ids hj (hos ▸ hos')
    honBits := fun e role hrole slot => by
      rw [hhm, realBits_congr_owner κ c (s₁ := s') (s₂ := s) (sF₁ := sF') (sF₂ := sF)
        (fun _ => by rw [hdc]) (fun _ _ _ => by rw [hmc]) (fun _ _ _ => by rw [hpub])
        (fun _ _ _ => by rw [hpub]) (hbEq _) slot]
      exact hInv.honBits e role hrole slot
    honOpened := fun e role hrole slots v hw => by
      rw [hpub, hos, hoEq _]
      exact hInv.honOpened e role hrole slots v (hhm ▸ hw)
    ackMaskInv := hpub ▸ hhm ▸ hInv.ackMaskInv
    verCheckInv := hpub ▸ hhm ▸ hInv.verCheckInv
    chalAck := hpub ▸ hInv.chalAck
    corruptBitWitness := fun j hj id' b' hb' => by
      rw [hbEq j] at hb'
      rw [hhm]
      exact hInv.corruptBitWitness j hj id' b' hb'
    corruptComMatch := fun j hj id' r' hr' hc => by
      rw [hbEq j, hhm]
      rw [hbank j] at hc
      split_ifs at hc with hjs
      · subst hjs
        exact hccm hj id' r' hr' hc
      · exact hInv.corruptComMatch j hj id' r' hr' hc
    noBadEquiv := noBadEquiv_congr_corrupt (s₁ := s) (s₂ := s') (c := c) (by rw [hpub])
      (fun _ _ _ => by rw [hhm]) hInv.noBadEquiv }

/-! ### Commitment delivery step (`deliverCommit`) -/

/-- Step discharge for `.outer (.deliverCommit r sender id)`. -/
theorem closeTo_step_multiHCom_outer_deliverCommit {n : ℕ} {β : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (r sender : Fin n) (id : ℕ)
    (s : MultiHComSimState n) (sF : MultiHComState n) (hInv : MultiHComInv κ (cap κ) C s sF)
    (k₁ : MultiHComRealR n × MultiHComRealState n → PMF β)
    (k₂ : MultiHComRealR n × MultiHComIdealState n → PMF β)
    (hk : ∀ r₀ st'', MultiHComInv κ (cap κ) C st''.1 st''.2 →
      CloseTo ((multiHComKernel κ (cap κ) C st'').bind fun t => k₁ (r₀, t)) (k₂ (r₀, st''))
        (multiHComTotalBudget κ (cap κ) C st'')) :
    CloseTo ((multiHComKernel κ (cap κ) C (s, sF)).bind fun t =>
        (Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
          (.inr (.inr (.outer (.deliverCommit r sender id))))).run t)).bind k₁)
      ((Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol
          (multiHComSim n cap) κ C).handle
          (.inr (.inr (.outer (.deliverCommit r sender id))))).run (s, sF))).bind k₂)
      (multiHComTotalBudget κ (cap κ) C (s, sF)) := by
  by_cases hact : r ∉ C ∧ r ≠ sender ∧ id < cap κ ∧ s.aborted sender = false ∧
      s.comDelivered (r, sender, id) = false ∧ canDeliverCommit κ s.pub sender id = true
  · rcases hact with ⟨hr, hne, hid, hab, hcd, hcan⟩
    have hall := (canDeliverCommit_eq_true_iff κ s.pub sender id).mp hcan
    have hsome : (pairSubBit s.hm sender r hne.symm (multiHComDataSlot n κ id)).isSome = true :=
      (hInv.ackMaskInv ⟨r, ⟨sender, id, r, 0⟩⟩ hr hne
        (hall r hne r hne 0 (Nat.succ_pos κ)).1).2.choose_spec.1
    obtain ⟨bw, hbw⟩ := Option.isSome_iff_exists.mp hsome
    let s' := { s with comDelivered := Function.update s.comDelivered (r, sender, id) true }
    let sF1 := if sender ∈ C then (sF.stepInput sender (.commit id bw)).2 else sF
    have hstep1 : MultiHComInv κ (cap κ) C s sF1 ∧ ((sF1.bank sender).bits id).isSome = true ∧
        (sender ∈ C → (sF1.bank sender).bits id = some bw) ∧
        ∀ ω, mkRealMultiHCom κ (cap κ) C ω (s, sF1) = mkRealMultiHCom κ (cap κ) C ω (s, sF) := by
      by_cases hs : sender ∈ C
      · have hcap : id < (sF.bank sender).cap := (hInv.capF sender).symm ▸ hid
        cases hcur : (sF.bank sender).bits id with
        | some b₀ =>
          have hsF1 : sF1 = sF := by simp [sF1, hs, MultiHComState.stepInput, hcap, hcur]
          have hbeq : b₀ = bw := by
            obtain ⟨r₀, hr₀, hne₀, hb₀⟩ := hInv.corruptBitWitness sender hs id b₀ hcur
            by_contra hdiff
            have hH : (Finset.univ \ C).Nonempty :=
              ⟨r₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr₀⟩⟩
            have hh0 : firstHonest C hH ∉ C := (Finset.mem_sdiff.mp (Finset.min'_mem _ hH)).2
            have hh0s : firstHonest C hH ≠ sender := fun he => hh0 (he ▸ hs)
            have halive : alive κ C s sender id := fun _ t ht ⟨ch, hch, k₁, k₂, hk₁, hk₂, hne₁,
                hne₂, a₁, a₂, r₁, r₂, ha₁, ha₂, hr₁, hr₂, hneq⟩ => by
              obtain ⟨_, ch₁, z₁, hch₁, hz₁, _, hop₁⟩ := hInv.verCheckInv
                ⟨k₁, ⟨sender, id, firstHonest C hH, t⟩⟩ hk₁ hne₁.symm
                (hall k₁ hne₁.symm (firstHonest C hH) hh0s t ht).2
              obtain ⟨_, ch₂, z₂, hch₂, hz₂, _, hop₂⟩ := hInv.verCheckInv
                ⟨k₂, ⟨sender, id, firstHonest C hH, t⟩⟩ hk₂ hne₂.symm
                (hall k₂ hne₂.symm (firstHonest C hH) hh0s t ht).2
              rw [Option.some.inj (hch₁.symm.trans hch), Option.some.inj (hz₁.symm.trans hz₂)]
                at hop₁
              rw [Option.some.inj (hch₂.symm.trans hch)] at hop₂
              have hv1 := (hInv.hmCorruptOpen _ _
                (by simpa only [pairEmb_findPair_self hne₁] using hs) _ _ hop₁).2
              have hv2 := (hInv.hmCorruptOpen _ _
                (by simpa only [pairEmb_findPair_self hne₂] using hs) _ _ hop₂).2
              dsimp only [pairSubBit] at ha₁ ha₂ hr₁ hr₂
              have h1 : z₂ = (r₁ ^^ (ch && a₁)) := by
                cases ch <;> cases a₁ <;> cases r₁ <;>
                  simpa [multiHComCheckIds, xorBits, ha₁, hr₁] using hv1
              have h2 : z₂ = (r₂ ^^ (ch && a₂)) := by
                cases ch <;> cases a₂ <;> cases r₂ <;>
                  simpa [multiHComCheckIds, xorBits, ha₂, hr₂] using hv2
              exact hneq (h1.symm.trans h2)
            have hkpos := hInv.noBadEquiv sender hs id hid
              ⟨r₀, r, hr₀, hr, hne₀, hne.symm, b₀, bw, hb₀, hbw, hdiff⟩ halive
            simp only [kRem, dite_eq_left hH] at hkpos
            obtain ⟨t, htmem⟩ := Finset.card_pos.mp hkpos
            rw [Finset.mem_filter, Finset.mem_range] at htmem
            obtain ⟨_, _, _, hch, _, _⟩ := hInv.verCheckInv
              ⟨r₀, ⟨sender, id, firstHonest C hH, t⟩⟩ hr₀ hne₀.symm
              (hall r₀ hne₀.symm (firstHonest C hH) hh0s t htmem.1).2
            rw [hch] at htmem
            exact Bool.noConfusion htmem.2
          exact ⟨hsF1 ▸ hInv, by simp [hsF1, hcur], fun _ => by simp [hsF1, hcur, hbeq],
            fun _ => hsF1 ▸ rfl⟩
        | none =>
          have hbank : ∀ j, sF1.bank j = if j = sender then
              { sF.bank sender with bits := Function.update (sF.bank sender).bits id (some bw) }
            else sF.bank j := fun j => by
            dsimp only [sF1]
            rw [ite_eq_left hs]
            dsimp only [MultiHComState.stepInput]
            simp only [hcap, hcur, Option.isNone_none]
            by_cases h : j = sender <;> simp [h]
          have hnb : ((sF.bank sender).bits id).isNone = true := by simp [hcur]
          refine ⟨inv_of_corrupt_bank_update hInv hs hbank rfl rfl rfl rfl
              (fun ids v hv => by
                have h0 := hInv.idealOpen sender ids v hv
                exact ⟨allCommitted_update_of_allCommitted h0.1,
                  by simpa [xorBits_update_of_allCommitted (v := bw) h0.1 hnb] using h0.2⟩)
              (fun r' id' hc => by
                by_cases hid' : id' = id
                · simp [hid']
                · update_simp
                  exact hInv.idealComDel sender r' id' hc)
              (hInv.idealOpenDel sender)
              (fun id' b' hb' => by
                by_cases hid' : id' = id
                · subst hid'
                  simp only [Function.update_self, Option.some.injEq] at hb'
                  exact ⟨r, hr, hne.symm, hb' ▸ hbw⟩
                · exact hInv.corruptBitWitness sender hs id' b' (by simpa [hid'] using hb'))
              (fun id' r' hr' hc => by
                obtain ⟨hid', hne', hbit'⟩ := hInv.corruptComMatch sender hs id' r' hr' hc
                have hneid : id' ≠ id := fun h => by
                  have hs0 := hInv.idealComDel sender r' id' hc
                  rw [h, hcur] at hs0
                  cases hs0
                exact ⟨hid', hne', by
                  update_simp
                  exact hbit'⟩),
            by simp [hbank sender], fun _ => by simp [hbank sender],
            mkRealMultiHCom_corrupt_bank_eq κ (cap κ) C hs hbank rfl rfl rfl (fun _ _ _ => rfl)⟩
      · have hmem := hInv.honBits (findPair sender r hne.symm) (pairRoleOf sender r)
          (by simpa [pairEmb_findPair_self] using hs) (multiHComDataSlot n κ id)
        dsimp only [pairSubBit] at hsome
        rw [hmem, pairEmb_findPair_self, realBits_dataSlot] at hsome
        have hbit : ((sF.bank sender).bits id).isSome = true := by
          split_ifs at hsome with hdc <;> [exact hsome; simp at hsome]
        exact ⟨by simpa [sF1, hs] using hInv, by simpa [sF1, hs] using hbit,
          fun h => absurd h hs, fun _ => by simp [sF1, hs]⟩
    obtain ⟨hInv1, hbit1, hcor1, hmk1⟩ := hstep1
    let sF2 := (sF1.stepBackdoor (.deliverCommit sender id r)).2
    have hab1 : (sF1.bank sender).aborted = false := (hInv1.abortedSync sender).symm.trans hab
    have hbank2 : ∀ j, sF2.bank j = if j = sender then
        { sF1.bank sender with
          comDelivered := Function.update (sF1.bank sender).comDelivered (id, r) true }
      else sF1.bank j := fun j => by
      dsimp only [sF2, MultiHComState.stepBackdoor]
      rw [ite_eq_left (by simp [hne, hab1, hbit1])]
      by_cases h : j = sender <;> simp [h]
    have hInv2 : MultiHComInv κ (cap κ) C s' sF2 :=
      inv_of_backdoor_del_update hInv1 rfl rfl rfl rfl rfl rfl hbank2 rfl rfl rfl rfl
        (fun r' id' hc => by
          by_cases hp : (id', r') = (id, r)
          · cases hp
            exact hbit1
          · exact hInv1.idealComDel sender r' id' (by simpa [hp] using hc))
        (hInv1.idealOpenDel sender)
        (fun r' j id' hr' => by
          rw [bank_update_field_eq hbank2 MultiHComBank.comDelivered j]
          exact triple_pair_sync s.comDelivered (fun k => (sF1.bank k).comDelivered)
            (hInv1.comDelSync r' j id' hr'))
        (fun r' j ids hr' => by
          rw [bank_update_congr_eq hbank2 MultiHComBank.openDelivered rfl j]
          exact hInv1.openDelSync r' j ids hr')
        (fun hs id' r' hr' hc => by
          by_cases hp : (id', r') = (id, r)
          · cases hp
            exact ⟨hid, hne.symm, (hcor1 hs).trans hbw.symm⟩
          · exact hInv1.corruptComMatch sender hs id' r' hr' (by simpa [hp] using hc))
    refine closeTo_step_outer_of_det cap κ C (.deliverCommit r sender id)
      (r := .ack) (s' := s') (sF' := sF2) (fun ω => ?_) ?_ hInv2
      (le_of_eq (totalBudget_congr_corrupt rfl fun _ _ _ => rfl)) hk
    · rw [← hmk1 ω]
      have hcondR : (r ∉ C && r ≠ sender && id < cap κ &&
          !(mkRealParty κ (cap κ) C s sF1 ω r).aborted sender &&
          !(mkRealParty κ (cap κ) C s sF1 ω r).comDelivered (sender, id) &&
          canDeliverCommit κ s.pub sender id) = true := by
        simp [mkRealParty, hr, hne, hid, ← hInv1.abortedSync sender, hab,
          ← hInv1.comDelSync r sender id hr, hcd, hcan]
      dsimp only [multiHComRealNetStep, mkRealMultiHCom]
      rw [ite_eq_left hcondR]
      exact mkRealMultiHCom_updReceiver_bank κ (cap κ) C ω hr _ (sF' := sF2) rfl rfl rfl rfl rfl
        hbank2 rfl rfl rfl
        (fun j' id' => by
          simp only [mkRealParty, hr, ↓reduceIte, hbank2 j']
          by_cases hjs : j' = sender
          · subst hjs
            by_cases hid' : id' = id
            · simp [hid']
            · have h1 : (j', id') ≠ (j', id) := fun h => hid' (Prod.mk.inj h).2
              have h2 : (id', r) ≠ (id, r) := fun h => hid' (Prod.mk.inj h).1
              simp only [↓reduceIte]
              update_simp
          · simp [hjs])
        (fun j' ids' => by
          simp only [mkRealParty, hr, ↓reduceIte,
            bank_update_congr_eq hbank2 MultiHComBank.openDelivered rfl j',
            bank_update_congr_eq hbank2 MultiHComBank.opened rfl j'])
        (fun j _ hjr j' id' => by
          rw [hbank2 j']
          split_ifs with hjs
          · subst hjs
            have h2 : (id', j) ≠ (id, r) := fun h => hjr (Prod.mk.inj h).2
            dsimp only
            update_simp
          · rfl)
        (fun j _ _ j' ids' => by
          rw [bank_update_congr_eq hbank2 MultiHComBank.openDelivered rfl j',
            bank_update_congr_eq hbank2 MultiHComBank.opened rfl j'])
    · have hcondI : (r ∉ C && id < cap κ && !s.aborted sender && !s.comDelivered (r, sender, id) &&
          canDeliverCommit κ s.pub sender id) = true := by simp [hr, hid, hab, hcd, hcan]
      dsimp only [multiHComIdealNetStep]
      rw [dite_eq_left hne, ite_eq_left hcondI]
      by_cases hs : sender ∈ C <;> simp [s', sF2, sF1, hs, hbw]
  · refine closeTo_step_outer_of_det cap κ C (.deliverCommit r sender id)
      (r := .ack) (s' := s) (sF' := sF) (fun ω => ?_) ?_ hInv le_rfl hk
    · dsimp only [multiHComRealNetStep, mkRealMultiHCom]
      by_cases hr : r ∈ C
      · simp [hr]
      · rw [ite_eq_right fun h => by
          simp only [mkRealParty, hr, ↓reduceIte, ← hInv.abortedSync sender,
            ← hInv.comDelSync r sender id hr, Bool.and_eq_true, decide_eq_true_eq,
            Bool.not_eq_true'] at h
          exact hact ⟨hr, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩]
    · dsimp only [multiHComIdealNetStep]
      by_cases hne : r ≠ sender
      · rw [dite_eq_left hne, ite_eq_right fun h => by
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
          exact hact ⟨h.1.1.1.1, hne, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩]
      · rw [dite_eq_right hne]

/-! ### Honest opening execution step (`execOpen`) -/

private theorem setOpenedAllPeers_preserves {n : ℕ} (sender : Fin n) (slots : List ℕ) (v : Bool)
    (hm : MultiHComSubState n) (e : Fin (pairCount n)) (role : Fin 2) :
    ((setOpenedAllPeers sender slots v hm e).bank role).cap = ((hm e).bank role).cap ∧
    ((setOpenedAllPeers sender slots v hm e).bank role).bits = ((hm e).bank role).bits ∧
    ((setOpenedAllPeers sender slots v hm e).bank role).comDelivered =
      ((hm e).bank role).comDelivered ∧
    ((setOpenedAllPeers sender slots v hm e).bank role).openDelivered =
      ((hm e).bank role).openDelivered := by
  by_cases he : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = sender
  · simp [setOpenedAllPeers_bank_of_eq sender slots v hm e role he]
  · simp [setOpenedAllPeers_bank_of_ne sender slots v hm e role he]

/-- Step discharge for `.outer (.execOpen sender ids)`. -/
theorem closeTo_step_multiHCom_outer_execOpen {n : ℕ} {β : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (sender : Fin n) (ids : List ℕ)
    (s : MultiHComSimState n) (sF : MultiHComState n) (hInv : MultiHComInv κ (cap κ) C s sF)
    (k₁ : MultiHComRealR n × MultiHComRealState n → PMF β)
    (k₂ : MultiHComRealR n × MultiHComIdealState n → PMF β)
    (hk : ∀ r₀ st'', MultiHComInv κ (cap κ) C st''.1 st''.2 →
      CloseTo ((multiHComKernel κ (cap κ) C st'').bind fun t => k₁ (r₀, t)) (k₂ (r₀, st''))
        (multiHComTotalBudget κ (cap κ) C st'')) :
    CloseTo ((multiHComKernel κ (cap κ) C (s, sF)).bind fun t =>
        (Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
          (.inr (.inr (.outer (.execOpen sender ids))))).run t)).bind k₁)
      ((Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol
          (multiHComSim n cap) κ C).handle
          (.inr (.inr (.outer (.execOpen sender ids))))).run (s, sF))).bind k₂)
      (multiHComTotalBudget κ (cap κ) C (s, sF)) := by
  by_cases hact : sender ∉ C ∧ s.openSent (sender, ids) = false ∧
      ids.all (fun id => s.dataCommitted (sender, id)) = true
  · rcases hact with ⟨hs, hnos, hall⟩
    cases hop : (sF.bank sender).opened ids with
    | none =>
      refine closeTo_step_outer_of_det cap κ C (.execOpen sender ids)
        (r := .ack) (s' := s) (sF' := sF)
        (fun ω => by
          dsimp only [multiHComRealNetStep, mkRealMultiHCom]
          simp only [mkRealParty, hs, hop, Option.isSome_none, Bool.and_false, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte])
        (by
          dsimp only [multiHComIdealNetStep, MultiHComState.stepBackdoor]
          simp only [hs, hnos, hall, hop]
          cases (sF.bank sender).aborted <;> rfl) hInv le_rfl hk
    | some v =>
      let mapped := ids.map (multiHComDataSlot n κ)
      let s' : MultiHComSimState n :=
        { s with
          openSent := Function.update s.openSent (sender, ids) true
          hm := setOpenedAllPeers sender mapped v s.hm }
      have hpres := setOpenedAllPeers_preserves sender mapped v s.hm
      have hcor : ∀ e role, pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role ∈ C →
          (s'.hm e).bank role = (s.hm e).bank role := fun e role hrole =>
        setOpenedAllPeers_bank_of_ne sender mapped v s.hm e role fun h => hs (h ▸ hrole)
      have hInv' : MultiHComInv κ (cap κ) C s' sF :=
        { hInv with
          capHm := fun e role => (hpres e role).1.trans (hInv.capHm e role)
          hmCorruptOpen := fun e role hrole => by
            rw [hcor e role hrole]
            exact hInv.hmCorruptOpen e role hrole
          hmComDel := fun e role id' hc => by
            rw [(hpres e role).2.1]
            exact hInv.hmComDel e role id' ((hpres e role).2.2.1 ▸ hc)
          hmOpenDel := fun e role ids' ho => by
            have ho0 := (hpres e role).2.2.2 ▸ ho
            by_cases he : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = sender
            · rw [setOpenedAllPeers_bank_of_eq sender mapped v s.hm e role he]
              dsimp only
              by_cases hids : ids' = mapped
              · subst hids
                simp
              · update_simp
                exact hInv.hmOpenDel e role ids' ho0
            · rw [setOpenedAllPeers_bank_of_ne sender mapped v s.hm e role he]
              exact hInv.hmOpenDel e role ids' ho0
          openSent := fun j ids' hj hos => by
            by_cases hp : (j, ids') = (sender, ids)
            · cases hp
              exact ⟨by rw [hop]; rfl, hall⟩
            · exact hInv.openSent j ids' hj (by simpa [s', hp] using hos)
          honBits := fun e role hrole slot => by
            rw [(hpres e role).2.1]
            exact hInv.honBits e role hrole slot
          honOpened := fun e role hrole slots w hw => by
            by_cases he : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = sender
            · rw [setOpenedAllPeers_bank_of_eq sender mapped v s.hm e role he] at hw
              dsimp only at hw
              by_cases hsl : slots = mapped
              · subst hsl
                simp only [Function.update_self, Option.some.injEq] at hw
                exact Or.inr ⟨ids, by simp [s', he], he ▸ hw ▸ hop, rfl⟩
              · rcases hInv.honOpened e role hrole slots w (by simpa [hsl] using hw) with
                    h1 | ⟨ids', hos, hop', hmap⟩
                · exact Or.inl h1
                · have hp : (pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role, ids') ≠
                      (sender, ids) := fun h =>
                    hsl (hmap.trans (congrArg (List.map (multiHComDataSlot n κ)) (Prod.mk.inj h).2))
                  exact Or.inr ⟨ids', by simp [s', hp, hos], hop', hmap⟩
            · rw [setOpenedAllPeers_bank_of_ne sender mapped v s.hm e role he] at hw
              rcases hInv.honOpened e role hrole slots w hw with h1 | ⟨ids', hos, hop', hmap⟩
              · exact Or.inl h1
              · have hp : (pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role, ids') ≠
                    (sender, ids) := fun h => he (Prod.mk.inj h).1
                exact Or.inr ⟨ids', by simp [s', hp, hos], hop', hmap⟩
          ackMaskInv := fun vk hvr hne hack => by
            obtain ⟨hval, hne', hds, hms⟩ := hInv.ackMaskInv vk hvr hne hack
            exact ⟨hval, hne', by simpa only [pairSubBit, ← (hpres _ _).2.1] using hds,
              by simpa only [pairSubBit, ← (hpres _ _).2.1] using hms⟩
          verCheckInv := fun vk hvr hne hver => by
            obtain ⟨hval, ch, z, hch, hz, hne', hop0⟩ := hInv.verCheckInv vk hvr hne hver
            refine ⟨hval, ch, z, hch, hz, hne', ?_⟩
            by_cases he : pairEmb (pair0 (findPair vk.check.sender vk.verifier hne'))
                (pair1 (findPair vk.check.sender vk.verifier hne')) (pair0_ne_pair1 _)
                (pairRoleOf vk.check.sender vk.verifier) = sender
            · rw [setOpenedAllPeers_bank_of_eq sender mapped v s.hm _ _ he]
              dsimp only [mapped]
              have hneM := multiHComCheckIds_ne_map_dataSlot (id := vk.check.id)
                vk.check.challenger (decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hval).2) ch ids
              update_simp
              exact hop0
            · rw [setOpenedAllPeers_bank_of_ne sender mapped v s.hm _ _ he]
              exact hop0
          corruptBitWitness := fun j hj id' b' hb' => by
            obtain ⟨r₀, hr₀, hne₀, hbit₀⟩ := hInv.corruptBitWitness j hj id' b' hb'
            exact ⟨r₀, hr₀, hne₀, by simpa only [pairSubBit, ← (hpres _ _).2.1] using hbit₀⟩
          corruptComMatch := fun j hj id' r' hr' hc => by
            obtain ⟨hid', hne', hbit'⟩ := hInv.corruptComMatch j hj id' r' hr' hc
            exact ⟨hid', hne', by simpa only [pairSubBit, ← (hpres _ _).2.1] using hbit'⟩
          noBadEquiv := noBadEquiv_congr_corrupt (s₁ := s) (s₂ := s') (c := cap κ) rfl
            (fun e role h => (hcor e role h).symm) hInv.noBadEquiv }
      refine closeTo_step_outer_of_det cap κ C (.execOpen sender ids)
        (r := .ack) (s' := s') (sF' := sF) (fun ω => ?_)
        (by
          dsimp only [multiHComIdealNetStep, MultiHComState.stepBackdoor]
          simp [s', mapped, hs, hnos, hall, hop])
        hInv' (le_of_eq (totalBudget_congr_corrupt rfl hcor)) hk
      have hcond : (sender ∉ C && (mkRealParty κ (cap κ) C s sF ω sender).openReq ids &&
          !(mkRealParty κ (cap κ) C s sF ω sender).openSent ids &&
          ids.all (mkRealParty κ (cap κ) C s sF ω sender).dataCommitted) = true := by
        simp [mkRealParty, hs, hop, hnos, hall]
      dsimp only [multiHComRealNetStep, mkRealMultiHCom]
      rw [ite_eq_left hcond]
      refine congrArg PMF.pure (Prod.ext rfl (Prod.ext (mkRealParty_updParty_eq κ (cap κ) C ω hs _
          rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
          (fun ids' => by
            dsimp only [mkRealParty, s']
            rw [ite_eq_right hs]
            by_cases hids : ids' = ids <;> simp [hids])
          (fun _ _ => by simp only [mkRealParty, hs, ↓reduceIte])
          (fun _ _ => by simp only [mkRealParty, hs, ↓reduceIte])
          (fun j _ hjs ids' => by
            dsimp only [s']
            have hp : (j, ids') ≠ (sender, ids) := fun h => hjs (Prod.mk.inj h).1
            update_simp)
          (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)) ?_))
      funext e
      dsimp only [mkRealHm]
      refine congrArg HCom2State.mk (funext fun role => ?_)
      by_cases he : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = sender
      · obtain ⟨hcom, hxor⟩ := hInv.idealOpen sender ids v hop
        have hcongr : ∀ id ∈ ids,
            realBits κ (cap κ) s sF ω sender (multiHComDataSlot n κ id) =
              (sF.bank sender).bits id := fun id hid => by
          rw [realBits_dataSlot, ite_eq_left (List.all_eq_true.mp hall id hid)]
        have hAll : (mapped.all fun sl => (realBits κ (cap κ) s sF ω sender sl).isSome) = true :=
          List.all_eq_true.mpr fun sl hsl => by
            rcases List.mem_map.mp hsl with ⟨id, hid, rfl⟩
            rw [hcongr id hid]
            exact List.all_eq_true.mp hcom id hid
        have hXor : xorBits (realBits κ (cap κ) s sF ω sender) mapped = v := by
          simpa only [mapped, xorBits, List.foldl_map] using
            (xorBits_congr (b₁ := fun id =>
              realBits κ (cap κ) s sF ω sender (multiHComDataSlot n κ id)) hcongr).trans hxor.symm
        erw [applySenderAllPeers_bank_of_eq sender _ _ e role he]
        dsimp only [HComState.stepSender, mkRealHm, mkRealBank]
        dsimp only [mapped] at hAll hXor
        rw [ite_eq_right (fun h => hs (he ▸ h)), he, ite_eq_right hs]
        dsimp only
        have hAll' : ({ (s.hm e).bank role with bits := realBits κ (cap κ) s sF ω sender }
            : HComState).allCommitted (ids.map (multiHComDataSlot n κ)) = true := hAll
        rw [ite_eq_left hAll', setOpenedAllPeers_bank_of_eq sender mapped v s.hm e role he, hXor]
        rfl
      · erw [applySenderAllPeers_bank_of_ne sender _ _ e role he]
        dsimp only [mkRealHm, mkRealBank]
        rw [setOpenedAllPeers_bank_of_ne sender mapped v s.hm e role he]
        rfl
  · refine closeTo_step_outer_of_det cap κ C (.execOpen sender ids)
      (r := .ack) (s' := s) (sF' := sF) (fun ω => ?_) ?_ hInv le_rfl hk
    · dsimp only [multiHComRealNetStep, mkRealMultiHCom]
      by_cases hs : sender ∈ C
      · simp [hs]
      · have hcond : (sender ∉ C && (mkRealParty κ (cap κ) C s sF ω sender).openReq ids &&
            !(mkRealParty κ (cap κ) C s sF ω sender).openSent ids &&
            ids.all (mkRealParty κ (cap κ) C s sF ω sender).dataCommitted) = false :=
          Bool.eq_false_iff.mpr fun h => by
            simp only [mkRealParty, hs, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
              Bool.not_eq_true'] at h
            exact hact ⟨hs, h.1.2, h.2⟩
        rw [ite_eq_right (Bool.eq_false_iff.mp hcond)]
    · dsimp only [multiHComIdealNetStep]
      have hcondI : (sender ∉ C && !s.openSent (sender, ids) &&
          ids.all (fun id => s.dataCommitted (sender, id))) = false :=
        Bool.eq_false_iff.mpr fun h => by
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
          exact hact ⟨h.1.1, h.1.2, h.2⟩
      rw [ite_eq_right (Bool.eq_false_iff.mp hcondI)]

/-! ### Opening delivery step (`deliverOpen`) -/

/-- Step discharge for `.outer (.deliverOpen r sender ids)`. -/
theorem closeTo_step_multiHCom_outer_deliverOpen {n : ℕ} {β : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (r sender : Fin n) (ids : List ℕ)
    (s : MultiHComSimState n) (sF : MultiHComState n) (hInv : MultiHComInv κ (cap κ) C s sF)
    (k₁ : MultiHComRealR n × MultiHComRealState n → PMF β)
    (k₂ : MultiHComRealR n × MultiHComIdealState n → PMF β)
    (hk : ∀ r₀ st'', MultiHComInv κ (cap κ) C st''.1 st''.2 →
      CloseTo ((multiHComKernel κ (cap κ) C st'').bind fun t => k₁ (r₀, t)) (k₂ (r₀, st''))
        (multiHComTotalBudget κ (cap κ) C st'')) :
    CloseTo ((multiHComKernel κ (cap κ) C (s, sF)).bind fun t =>
        (Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
          (.inr (.inr (.outer (.deliverOpen r sender ids))))).run t)).bind k₁)
      ((Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol
          (multiHComSim n cap) κ C).handle
          (.inr (.inr (.outer (.deliverOpen r sender ids))))).run (s, sF))).bind k₂)
      (multiHComTotalBudget κ (cap κ) C (s, sF)) := by
  by_cases hne : r ≠ sender
  · by_cases hact : r ∉ C ∧ s.aborted sender = false ∧ s.openDelivered (r, sender, ids) = false ∧
        ids.all (fun id => s.comDelivered (r, sender, id)) = true
    · rcases hact with ⟨hr, hab, hod, hcom⟩
      let mapped := ids.map (multiHComDataSlot n κ)
      have hodF : (sF.bank sender).openDelivered (ids, r) = false :=
        (hInv.openDelSync r sender ids hr).symm.trans hod
      have hcomF : ids.all (fun id => (sF.bank sender).comDelivered (id, r)) = true := by
        simpa [fun id => hInv.comDelSync r sender id hr] using hcom
      have hcondI : (r ∉ C && !s.aborted sender && !s.openDelivered (r, sender, ids) &&
          ids.all fun id => s.comDelivered (r, sender, id)) = true := by simp [hr, hab, hod, hcom]
      cases hex : extractPairOpened mapped
          (pairSubQueryReply s.hm r sender hne (.queryOpen mapped)) with
      | none =>
        refine closeTo_step_outer_of_det cap κ C (.deliverOpen r sender ids)
          (r := .ack) (s' := s) (sF' := sF) (fun ω => by
            have hcondR : (r ∉ C && !(mkRealParty κ (cap κ) C s sF ω r).aborted sender &&
                ((mkRealParty κ (cap κ) C s sF ω r).opened (sender, ids)).isNone &&
                ids.all fun id => (mkRealParty κ (cap κ) C s sF ω r).comDelivered (sender, id)) =
                true := by simp [mkRealParty, hr, ← hInv.abortedSync sender, hab, hodF, hcomF]
            dsimp only [multiHComRealNetStep, mkRealMultiHCom]
            rw [dite_eq_left hne, ite_eq_left hcondR, pairSubQueryReply_mkRealHm, hex])
          (by
            dsimp only [multiHComIdealNetStep]
            rw [dite_eq_left hne, ite_eq_left hcondI, hex]) hInv le_rfl hk
      | some v =>
        have hop : ((s.hm (findPair sender r hne.symm)).bank (pairRoleOf sender r)).opened
            mapped = some v := by
          dsimp only [pairSubQueryReply, HCom2State.stepInput, HComState.stepReceiver] at hex
          rw [← findPair_comm hne, ← pairRoleOf_comm hne] at hex
          split_ifs at hex with hod' hab'
          · cases h : ((s.hm (findPair sender r hne.symm)).bank (pairRoleOf sender r)).opened
                mapped with
            | none => simp [h, extractPairOpened] at hex
            | some w => simpa only [h, Option.map_some, extractPairOpened, ↓reduceIte,
                Option.some.injEq] using hex
          · simp [extractPairOpened] at hex
          · simp [extractPairOpened] at hex
        let s' := { s with openDelivered := Function.update s.openDelivered (r, sender, ids) true }
        let sF1 := if sender ∈ C then (sF.stepInput sender (.openLin ids)).2 else sF
        have hstep1 : MultiHComInv κ (cap κ) C s sF1 ∧ (sF1.bank sender).opened ids = some v ∧
            ∀ ω, mkRealMultiHCom κ (cap κ) C ω (s, sF1) =
              mkRealMultiHCom κ (cap κ) C ω (s, sF) := by
          by_cases hs : sender ∈ C
          · have hhmOpen := hInv.hmCorruptOpen _ _
              (by simpa [pairEmb_findPair_self] using hs) _ _ hop
            have hdel : ∀ id ∈ ids, (sF.bank sender).comDelivered (id, r) = true := fun id hid =>
              (hInv.comDelSync r sender id hr).symm.trans (List.all_eq_true.mp hcom id hid)
            have hall : (sF.bank sender).allCommitted ids = true :=
              List.all_eq_true.mpr fun id hid => hInv.idealComDel sender r id (hdel id hid)
            have hxor : xorBits (sF.bank sender).bits ids = v := by
              rw [hhmOpen.2]
              simpa only [mapped, xorBits, List.foldl_map] using (xorBits_congr (b₁ := fun id =>
                ((s.hm (findPair sender r hne.symm)).bank (pairRoleOf sender r)).bits
                  (multiHComDataSlot n κ id)) fun id hid =>
                (hInv.corruptComMatch sender hs id r hr (hdel id hid)).2.choose_spec.symm).symm
            have hbank : ∀ j, sF1.bank j = if j = sender then
                { sF.bank sender with
                  opened := Function.update (sF.bank sender).opened ids (some v) }
              else sF.bank j := fun j => by
              simp only [sF1, hs, ↓reduceIte, MultiHComState.stepInput, hall, hxor]
              by_cases h : j = sender <;> simp [h]
            refine ⟨inv_of_corrupt_bank_update hInv hs hbank rfl rfl rfl rfl
                (fun ids' w hw => by
                  by_cases hids : ids' = ids
                  · subst hids
                    exact ⟨hall, Option.some.inj (by simpa using hw) ▸ hxor.symm⟩
                  · exact hInv.idealOpen sender ids' w (by simpa [hids] using hw))
                (hInv.idealComDel sender)
                (fun r' ids' ho => by
                  by_cases hids : ids' = ids
                  · simp [hids]
                  · update_simp
                    exact hInv.idealOpenDel sender r' ids' ho)
                (hInv.corruptBitWitness sender hs) (hInv.corruptComMatch sender hs),
              by simp [hbank sender],
              mkRealMultiHCom_corrupt_bank_eq κ (cap κ) C hs hbank rfl rfl rfl
                (fun ids' j ho => by
                  by_cases hids : ids' = ids
                  · subst hids
                    obtain ⟨w, hw⟩ :=
                      Option.isSome_iff_exists.mp (hInv.idealOpenDel sender j ids' ho)
                    simpa [hw] using hxor.symm.trans (hInv.idealOpen sender ids' w hw).2.symm
                  · update_simp)⟩
          · have hopF : (sF.bank sender).opened ids = some v := by
              rcases hInv.honOpened _ _ (by simpa [pairEmb_findPair_self] using hs) _ _ hop with
                  ⟨ck, ch, _, hval, _, _, hbad⟩ | ⟨ids', _, hop', hmap⟩
              · exact absurd hbad.symm (multiHComCheckIds_ne_map_dataSlot ck.challenger
                  (decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hval).2) ch ids)
              · rw [pairEmb_findPair_self] at hop'
                rwa [List.map_injective_iff.mpr (fun _ _ => multiHComDataSlot_inj) hmap]
            exact ⟨by simpa [sF1, hs] using hInv, by simpa [sF1, hs] using hopF,
              fun _ => by simp [sF1, hs]⟩
        obtain ⟨hInv1, hop1, hmk1⟩ := hstep1
        let sF2 := (sF1.stepBackdoor (.deliverOpen sender ids r)).2
        have hab1 : (sF1.bank sender).aborted = false := (hInv1.abortedSync sender).symm.trans hab
        have hbank2 : ∀ j, sF2.bank j = if j = sender then
            { sF1.bank sender with
              openDelivered := Function.update (sF1.bank sender).openDelivered (ids, r) true }
          else sF1.bank j := fun j => by
          dsimp only [sF2, MultiHComState.stepBackdoor]
          rw [ite_eq_left (by simp [hne, hab1, hop1])]
          by_cases h : j = sender <;> simp [h]
        have hInv2 : MultiHComInv κ (cap κ) C s' sF2 :=
          inv_of_backdoor_del_update hInv1 rfl rfl rfl rfl rfl rfl hbank2 rfl rfl rfl rfl
            (hInv1.idealComDel sender)
            (fun r' ids' ho => by
              by_cases hp : (ids', r') = (ids, r)
              · cases hp
                simp [hop1]
              · exact hInv1.idealOpenDel sender r' ids' (by simpa [hp] using ho))
            (fun r' j id' hr' => by
              rw [bank_update_congr_eq hbank2 MultiHComBank.comDelivered rfl j]
              exact hInv1.comDelSync r' j id' hr')
            (fun r' j ids' hr' => by
              rw [bank_update_field_eq hbank2 MultiHComBank.openDelivered j]
              exact triple_pair_sync s.openDelivered (fun k => (sF1.bank k).openDelivered)
                (hInv1.openDelSync r' j ids' hr'))
            (fun hs => hInv1.corruptComMatch sender hs)
        refine closeTo_step_outer_of_det cap κ C (.deliverOpen r sender ids)
          (r := .ack) (s' := s') (sF' := sF2) (fun ω => ?_) ?_ hInv2
          (le_of_eq (totalBudget_congr_corrupt rfl fun _ _ _ => rfl)) hk
        · rw [← hmk1 ω]
          have hcondR : (r ∉ C && !(mkRealParty κ (cap κ) C s sF1 ω r).aborted sender &&
              ((mkRealParty κ (cap κ) C s sF1 ω r).opened (sender, ids)).isNone &&
              ids.all fun id => (mkRealParty κ (cap κ) C s sF1 ω r).comDelivered (sender, id)) =
              true := by
            simp [mkRealParty, hr, ← hInv1.abortedSync sender, hab,
              (hInv1.openDelSync r sender ids hr).symm.trans hod,
              show ids.all (fun id => (sF1.bank sender).comDelivered (id, r)) = true by
                simpa [fun id => hInv1.comDelSync r sender id hr] using hcom]
          dsimp only [multiHComRealNetStep, mkRealMultiHCom]
          rw [dite_eq_left hne, ite_eq_left hcondR, pairSubQueryReply_mkRealHm, hex]
          exact mkRealMultiHCom_updReceiver_bank κ (cap κ) C ω hr _ (sF' := sF2) rfl rfl rfl rfl
            rfl hbank2 rfl rfl rfl
            (fun j' id' => by
              simp only [mkRealParty, hr, ↓reduceIte,
                bank_update_congr_eq hbank2 MultiHComBank.comDelivered rfl j'])
            (fun j' ids' => by
              simp only [mkRealParty, hr, ↓reduceIte, hbank2 j']
              by_cases hp : (j', ids') = (sender, ids)
              · cases hp
                simp [hop1]
              · by_cases hjs : j' = sender
                · subst hjs
                  have hids' : ids' ≠ ids := fun h => hp (Prod.ext rfl h)
                  have h2 : (ids', r) ≠ (ids, r) := fun h => hids' (Prod.mk.inj h).1
                  simp only [↓reduceIte]
                  update_simp
                · simp only [hjs, ↓reduceIte]
                  update_simp)
            (fun _ _ _ j' _ =>
              (bank_update_congr_eq hbank2 MultiHComBank.comDelivered rfl j').symm ▸ rfl)
            (fun j _ hjr j' ids' => by
              rw [hbank2 j']
              by_cases hjs : j' = sender
              · subst hjs
                have h2 : (ids', j) ≠ (ids, r) := fun h => hjr (Prod.mk.inj h).2
                simp only [↓reduceIte]
                update_simp
              · simp [hjs])
        · dsimp only [multiHComIdealNetStep]
          rw [dite_eq_left hne, ite_eq_left hcondI]
          dsimp only [mapped] at hex
          rw [hex]
          by_cases hs : sender ∈ C <;> simp [s', sF2, sF1, hs]
    · refine closeTo_step_outer_of_det cap κ C (.deliverOpen r sender ids)
        (r := .ack) (s' := s) (sF' := sF) (fun ω => ?_) ?_ hInv le_rfl hk
      · dsimp only [multiHComRealNetStep, mkRealMultiHCom]
        rw [dite_eq_left hne]
        by_cases hr : r ∈ C
        · simp [hr]
        · have hodEq : ((mkRealParty κ (cap κ) C s sF ω r).opened (sender, ids)).isNone =
              !s.openDelivered (r, sender, ids) := by
            simp only [mkRealParty, hr, ↓reduceIte, ← hInv.openDelSync r sender ids hr]
            cases hod0 : s.openDelivered (r, sender, ids) with
            | false => rfl
            | true =>
              obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp
                (hInv.idealOpenDel sender r ids
                  ((hInv.openDelSync r sender ids hr).symm.trans hod0))
              simp [hw]
          rw [ite_eq_right fun h => by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            exact hact ⟨hr, by simpa [mkRealParty, hr, ← hInv.abortedSync sender] using h.1.1.2,
              by simpa [hodEq] using h.1.2,
              by simpa [mkRealParty, hr, fun id => hInv.comDelSync r sender id hr] using h.2⟩]
      · dsimp only [multiHComIdealNetStep]
        rw [dite_eq_left hne, ite_eq_right fun h => by
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
          exact hact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩]
  · refine closeTo_step_outer_of_det cap κ C (.deliverOpen r sender ids)
      (r := .ack) (s' := s) (sF' := sF)
      (fun ω => by
        dsimp only [multiHComRealNetStep, mkRealMultiHCom]
        rw [dite_eq_right hne])
      (by
        dsimp only [multiHComIdealNetStep]
        rw [dite_eq_right hne]) hInv le_rfl hk

end Cslib.Crypto.Protocols.UC

end
