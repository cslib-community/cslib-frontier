/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
-- upstream: candidate
module

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.Protocol
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.PMFSwap

/-!
# Committed-AND Simulator Invariant and Hop 1 Intertwining

Defines the shared simulator/functionality state invariant `SimInv` (preserved by every step of
`midMachine`) and proves exact `0`-error kernel intertwining (`eval_exec_real_eq_mid`) between
the real execution of `comAndProtocol` and `midMachine`.

## Main definitions and results

* `BankInv`, `SimInv`: per-party and joint invariant coupling `comAndSim` and `fHComAnd`.
* `simInv_init`, `simInv_mid_step`: `SimInv` holds initially and is preserved by `midMachine`.
* `eval_exec_real_eq_mid`: exact `0`-error equivalence of the real execution and `midMachine`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-! ### Simulator invariant `SimInv` -/

structure BankInv (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (s : Fin 2)
    (bS bF : HComState) (pS : ℕ → SimProverState) (vS : ℕ → VerifierProofState)
    (aF : ℕ → AndSlotState) : Prop where
  simCap : bS.cap = extCap cap κ
  idealCap : bF.cap = cap κ
  aborted_eq : bS.aborted = bF.aborted
  comDel_user : ∀ id, id < cap κ → bS.comDelivered id = bF.comDelivered id
  openDel_user : ∀ ids, ids.all (· < cap κ) = true → bS.openDelivered ids = bF.openDelivered ids
  simBits_lt : ∀ id, (bS.bits id).isSome = true → id < extCap cap κ
  idealBits_lt : ∀ id, (bF.bits id).isSome = true → id < cap κ
  comDel_bits : ∀ id, bS.comDelivered id = true → (bS.bits id).isSome = true
  openDel_opened : ∀ ids, bS.openDelivered ids = true → (bS.opened ids).isSome = true
  idealComDel_bits : ∀ id, bF.comDelivered id = true → (bF.bits id).isSome = true
  idealOpenDel_opened : ∀ ids, bF.openDelivered ids = true → (bF.opened ids).isSome = true
  idealOpened_xor : ∀ ids v, bF.opened ids = some v →
    bF.allCommitted ids = true ∧ v = xorBits bF.bits ids
  corrupt_bits : s ∈ C → ∀ id, id < cap κ → bS.bits id = bF.bits id
  corrupt_opened : s ∈ C → ∀ ids, ids.all (· < cap κ) = true → bS.opened ids = bF.opened ids
  corrupt_opened_xor : s ∈ C → ∀ ids v, bS.opened ids = some v →
    bS.allCommitted ids = true ∧ v = xorBits bS.bits ids
  corrupt_prover_idle : s ∈ C → ∀ idD, pS idD = .idle
  corrupt_ver_both : s ∈ C → (1 - s) ∈ C → ∀ idD, vS idD = .idle ∧ aF idD = .idle
  corrupt_ver_chal : s ∈ C → (1 - s) ∉ C → ∀ idD idA idB es,
    vS idD = .challenged idA idB es →
      idA < cap κ ∧ idB < cap κ ∧ idD < cap κ ∧ es.length = κ ∧ aF idD = .idle ∧
      (bS.bits idA).isSome = true ∧ (bS.bits idB).isSome = true ∧ (bS.bits idD).isSome = true ∧
      ∀ r < κ, (bS.bits (andRSlot (cap κ) κ idD r)).isSome = true ∧
        (bS.bits (andUSlot (cap κ) κ idD r)).isSome = true
  corrupt_ver_idle : s ∈ C → (1 - s) ∉ C → ∀ idD, vS idD = .idle → aF idD = .idle
  honest_bits_sub : s ∉ C → ∀ id, id < cap κ →
    (bS.bits id).isSome = true → (bF.bits id).isSome = true
  honest_opened_sub : s ∉ C → ∀ ids v, ids.all (· < cap κ) = true →
    bS.opened ids = some v → bF.opened ids = some v
  honest_and_no_abort : s ∉ C → ∀ idD, aF idD ≠ .aborted
  honest_and_valid : s ∉ C → ∀ idD idA idB,
    (aF idD = .pending idA idB ∨ aF idD = .verified idA idB) →
      idA < cap κ ∧ idB < cap κ ∧ idD < cap κ ∧ bankAndHolds bF.bits idA idB idD = true
  honest_prover_match : s ∉ C → ∀ idD idA idB,
    (pS idD = .committed idA idB ∨ ∃ es tBits, pS idD = .responded idA idB es tBits) →
      (aF idD = .pending idA idB ∨ aF idD = .verified idA idB)
  honest_resp_len : s ∉ C → ∀ idD idA idB es tBits,
    pS idD = .responded idA idB es tBits → es.length = κ ∧ tBits.length = κ
  honest_aux_bits : s ∉ C → ∀ id, cap κ ≤ id →
    ((bS.bits id).isSome = true ↔
      ∃ idD < cap κ, ∃ r < κ,
        (id = andRSlot (cap κ) κ idD r ∨ id = andUSlot (cap κ) κ idD r) ∧ pS idD ≠ .idle)
  honest_aux_lin2_no_true : s ∉ C → ∀ idD idB r e t,
    bS.opened (andLin2 (cap κ) κ idD idB r e t) ≠ some true
  honest_ver_no_abort : s ∉ C → ∀ idD, vS idD ≠ .aborted
  honest_ver_eq : s ∉ C → (1 - s) ∉ C → ∀ idD idA idB,
    vS idD = .verified idA idB ↔ aF idD = .verified idA idB
  honest_ver_chal : s ∉ C → (1 - s) ∉ C → ∀ idD idA idB es,
    vS idD = .challenged idA idB es → aF idD = .pending idA idB ∧ es.length = κ
  honest_ver_corrupt : s ∉ C → (1 - s) ∈ C → ∀ idD,
    vS idD = .idle ∧ ∀ idA idB, aF idD ≠ .verified idA idB

abbrev SimInv (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (st : ComAndSimState × HComAndState) : Prop :=
  ∀ s, BankInv cap κ C s (st.1.simHCom.bank s) (st.2.hcom.bank s)
    (st.1.simProver s) (st.1.simVerifier s) (st.2.andSlots s)

private theorem simInv_at {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS sS' : ComAndSimState} {sF sF' : HComAndState} (s₀ : Fin 2)
    (h : SimInv cap κ C (sS, sF))
    (hSame : ∀ s ≠ s₀,
      sS'.simHCom.bank s = sS.simHCom.bank s ∧ sF'.hcom.bank s = sF.hcom.bank s ∧
      sS'.simProver s = sS.simProver s ∧ sS'.simVerifier s = sS.simVerifier s ∧
      sF'.andSlots s = sF.andSlots s)
    (hAt : BankInv cap κ C s₀ (sS'.simHCom.bank s₀) (sF'.hcom.bank s₀)
      (sS'.simProver s₀) (sS'.simVerifier s₀) (sF'.andSlots s₀)) :
    SimInv cap κ C (sS', sF') := fun s => by
  by_cases e : s = s₀
  · exact e ▸ hAt
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hSame s e
    rw [h1, h2, h3, h4, h5]
    exact h s

theorem simInv_init (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    SimInv cap κ C ({ simHCom := HCom2State.init (extCap cap κ) }, HComAndState.init (cap κ)) :=
  fun _ =>
    { simCap := rfl
      idealCap := rfl
      aborted_eq := rfl
      comDel_user := fun _ _ => rfl
      openDel_user := fun _ _ => rfl
      simBits_lt := fun _ h => by simp [HCom2State.init] at h
      idealBits_lt := fun _ h => by simp [HComAndState.init, HCom2State.init] at h
      comDel_bits := fun _ h => by simp [HCom2State.init] at h
      openDel_opened := fun _ h => by simp [HCom2State.init] at h
      idealComDel_bits := fun _ h => by simp [HComAndState.init, HCom2State.init] at h
      idealOpenDel_opened := fun _ h => by simp [HComAndState.init, HCom2State.init] at h
      idealOpened_xor := fun _ _ h => by simp [HComAndState.init, HCom2State.init] at h
      corrupt_bits := fun _ _ _ => rfl
      corrupt_opened := fun _ _ _ => rfl
      corrupt_opened_xor := fun _ _ _ h => by simp [HCom2State.init] at h
      corrupt_prover_idle := fun _ _ => rfl
      corrupt_ver_both := fun _ _ _ => ⟨rfl, rfl⟩
      corrupt_ver_chal := fun _ _ _ _ _ _ h => by cases h
      corrupt_ver_idle := fun _ _ _ _ => rfl
      honest_bits_sub := fun _ _ _ h => by simp [HCom2State.init] at h
      honest_opened_sub := fun _ _ _ _ h => by simp [HCom2State.init] at h
      honest_and_no_abort := fun _ _ h => by cases h
      honest_and_valid := fun _ _ _ _ h => by rcases h with h | h <;> cases h
      honest_prover_match := fun _ _ _ _ h => by rcases h with h | ⟨_, _, h⟩ <;> cases h
      honest_resp_len := fun _ _ _ _ _ _ h => by cases h
      honest_aux_bits := fun _ _ _ => by simp [HCom2State.init]
      honest_aux_lin2_no_true := fun _ _ _ _ _ _ h => by simp [HCom2State.init] at h
      honest_ver_no_abort := fun _ _ h => by cases h
      honest_ver_eq := fun _ _ _ _ _ => by simp [HComAndState.init]
      honest_ver_chal := fun _ _ _ _ _ _ h => by cases h
      honest_ver_corrupt := fun _ _ _ => ⟨rfl, fun _ _ h => by cases h⟩ }

private theorem simInv_syncUserCommit {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {id : ℕ}
    (h : SimInv cap κ C (sS, sF)) (hs : sender ∉ C) (hid : id < cap κ) :
    SimInv cap κ C (syncUserCommitPure sender id sS sF, sF) := by
  dsimp only [syncUserCommitPure]
  split_ifs with h1 h2
  · exact h
  · refine simInv_at sender h (fun s ne => by simp [ComAndSimState.setBank, ne]) ?_
    have h0 := h sender
    simp only [ComAndSimState.setBank, Function.update_self]
    exact
      { h0 with
        simBits_lt := fun i hb => by
          by_cases eq : i = id
          · exact eq ▸ Nat.lt_of_lt_of_le hid (Nat.le_add_right _ _)
          · exact h0.simBits_lt i (by simpa [eq] using hb)
        comDel_bits := fun i hd => by
          by_cases eq : i = id <;> simp [eq, h0.comDel_bits i hd]
        corrupt_bits := fun hm => (hs hm).elim
        corrupt_opened_xor := fun hm => (hs hm).elim
        corrupt_ver_chal := fun hm => (hs hm).elim
        honest_bits_sub := fun hns i hi hb => by
          by_cases eq : i = id
          · exact eq ▸ h2
          · exact h0.honest_bits_sub hns i hi (by simpa [eq] using hb)
        honest_aux_bits := fun hns i hge => by
          dsimp only
          rw [Function.update_of_ne (show i ≠ id by omega)]
          exact h0.honest_aux_bits hns i hge }
  · exact h

private theorem simInv_syncUserOpen {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {ids : List ℕ}
    (h : SimInv cap κ C (sS, sF)) :
    SimInv cap κ C (syncUserOpenPure C (cap κ) sender ids sS sF, sF) := by
  dsimp only [syncUserOpenPure]
  cases hg :
      (decide (sender ∈ C) || !ids.all (· < cap κ) ||
        ((sS.simHCom.bank sender).opened ids).isSome) with
  | true =>
    simp only [↓reduceIte]
    exact h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hs : sender ∉ C := fun hm => by simp [hm] at hg
    have hu : ids.all (· < cap κ) = true := by
      by_contra hnu
      simp [Bool.eq_false_iff.mpr hnu] at hg
    cases ho : (sF.hcom.bank sender).opened ids with
    | none => exact h
    | some v =>
      refine simInv_at sender h (fun s ne => by simp [ComAndSimState.setBank, ne]) ?_
      have h0 := h sender
      simp only [ComAndSimState.setBank, Function.update_self]
      exact
        { h0 with
          openDel_opened := fun l hd => by
            by_cases eq : l = ids <;> simp [eq, h0.openDel_opened l hd]
          corrupt_opened := fun hm => (hs hm).elim
          corrupt_opened_xor := fun hm => (hs hm).elim
          honest_opened_sub := fun hns l w hl hlo => by
            by_cases eq : l = ids
            · subst eq
              simp only [Function.update_self, Option.some.injEq] at hlo
              exact hlo ▸ ho
            · exact h0.honest_opened_sub hns l w hl (by simpa [eq] using hlo)
          honest_aux_lin2_no_true := fun hns d b r e' t => by
            have hne : andLin2 (cap κ) κ d b r e' t ≠ ids := fun eq => by
              rw [← eq, andLin2_not_user] at hu
              cases hu
            dsimp only
            rw [Function.update_of_ne hne]
            exact h0.honest_aux_lin2_no_true hns d b r e' t }

theorem simInv_syncProof {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {idD : ℕ}
    (h : SimInv cap κ C (sS, sF)) :
    SimInv cap κ C (syncProofPure C (cap κ) κ sender idD sS sF, sF) := by
  dsimp only [syncProofPure]
  cases hg :
      (decide (sender ∈ C) || decide (sS.simProver sender idD ≠ .idle) ||
        !decide (idD < cap κ)) with
  | true =>
    simp only [↓reduceIte]
    exact h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hs : sender ∉ C := fun hm => by simp [hm] at hg
    have hidle : sS.simProver sender idD = .idle := by
      by_contra hne
      simp [hne] at hg
    have hidD : idD < cap κ := by
      by_contra hnl
      simp [hnl] at hg
    have h0 := h sender
    obtain ⟨hcap, hcd, hop, hod, hab, hbits⟩ :=
      markAuxCommitted_spec (sS.simHCom.bank sender) (cap κ) κ idD κ
    have hstep : ∀ idA idB,
        (sF.andSlots sender idD = .pending idA idB ∨
          sF.andSlots sender idD = .verified idA idB) →
        SimInv cap κ C
          (((sS.setBank sender
              (markAuxCommitted (sS.simHCom.bank sender) (cap κ) κ idD κ)).setProver
            sender idD (.committed idA idB)), sF) := fun idA idB hslot => by
      refine simInv_at sender h
        (fun s ne => by simp [ComAndSimState.setProver, ComAndSimState.setBank, ne]) ?_
      simp only [ComAndSimState.setProver, ComAndSimState.setBank, Function.update_self]
      exact
        { h0 with
          simCap := hcap.trans h0.simCap
          aborted_eq := hab.trans h0.aborted_eq
          comDel_user := fun i hi => by rw [hcd]; exact h0.comDel_user i hi
          openDel_user := fun l hl => by rw [hod]; exact h0.openDel_user l hl
          simBits_lt := fun i hb => by
            rcases (hbits i).mp hb with hb0 | ⟨r, hr, rfl | rfl⟩
            · exact h0.simBits_lt i hb0
            · exact andRSlot_lt hidD hr
            · exact andUSlot_lt hidD hr
          comDel_bits := fun i hd => (hbits i).mpr (Or.inl (h0.comDel_bits i (hcd ▸ hd)))
          openDel_opened := fun l hd => hop ▸ h0.openDel_opened l (hod ▸ hd)
          corrupt_bits := fun hm => (hs hm).elim
          corrupt_opened := fun hm => (hs hm).elim
          corrupt_opened_xor := fun hm => (hs hm).elim
          corrupt_prover_idle := fun hm => (hs hm).elim
          corrupt_ver_chal := fun hm => (hs hm).elim
          honest_bits_sub := fun hns i hi hb => by
            rcases (hbits i).mp hb with hb0 | ⟨r, _, rfl | rfl⟩
            · exact h0.honest_bits_sub hns i hi hb0
            · unfold andRSlot at hi; omega
            · unfold andUSlot at hi; omega
          honest_opened_sub := fun hns l w hl hlo =>
            h0.honest_opened_sub hns l w hl (hop ▸ hlo)
          honest_prover_match := fun hns d a b hp => by
            by_cases ed : d = idD
            · subst ed
              simp only [Function.update_self, SimProverState.committed.injEq, reduceCtorEq,
                exists_false, or_false] at hp
              exact hp.1 ▸ hp.2 ▸ hslot
            · exact h0.honest_prover_match hns d a b (by simpa [ed] using hp)
          honest_resp_len := fun hns d a b es ts hr => by
            by_cases ed : d = idD
            · subst ed
              simp only [Function.update_self, reduceCtorEq] at hr
            · exact h0.honest_resp_len hns d a b es ts (by simpa [ed] using hr)
          honest_aux_bits := fun hns i hge => by
            rw [hbits, h0.honest_aux_bits hns i hge]
            constructor
            · rintro (⟨d, hd, r, hr, hslot', hne⟩ | ⟨r, hr, hslot'⟩)
              · refine ⟨d, hd, r, hr, hslot', ?_⟩
                by_cases ed : d = idD
                · exact (hne (ed ▸ hidle)).elim
                · simpa [ed] using hne
              · exact ⟨idD, hidD, r, hr, hslot', by simp⟩
            · rintro ⟨d, hd, r, hr, hslot', hne⟩
              by_cases ed : d = idD
              · exact Or.inr ⟨r, hr, ed ▸ hslot'⟩
              · exact Or.inl ⟨d, hd, r, hr, hslot', by simpa [ed] using hne⟩
          honest_aux_lin2_no_true := fun hns d b r e' t =>
            hop ▸ h0.honest_aux_lin2_no_true hns d b r e' t }
    cases hslot : sF.andSlots sender idD with
    | idle | aborted => exact h
    | pending idA idB => exact hstep idA idB (Or.inl hslot)
    | verified idA idB => exact hstep idA idB (Or.inr hslot)

private theorem simInv_syncSlot {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {id : ℕ}
    (h : SimInv cap κ C (sS, sF)) :
    SimInv cap κ C (syncSlotPure C (cap κ) κ sender id sS sF, sF) := by
  dsimp only [syncSlotPure]
  split_ifs with h1 h2 h3
  · exact h
  · exact simInv_syncUserCommit h h1 h2
  · exact simInv_syncProof h
  · exact h

private theorem simInv_deliverChallenge {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {idD idA idB : ℕ}
    {es tBits : List Bool} (h : SimInv cap κ C (sS, sF)) (hs : sender ∉ C)
    (hp : sS.simProver sender idD = .committed idA idB)
    (hes : es.length = κ) (hts : tBits.length = κ) :
    SimInv cap κ C
      (((sS.setBank sender
          (recordAuxOpen (sS.simHCom.bank sender) (cap κ) κ idD idA idB es tBits κ)).setProver
        sender idD (.responded idA idB es tBits)), sF) := by
  refine simInv_at sender h
    (fun s ne => by simp [ComAndSimState.setProver, ComAndSimState.setBank, ne]) ?_
  have h0 := h sender
  have hslot := h0.honest_prover_match hs idD idA idB (Or.inl hp)
  obtain ⟨hcap, hbits, hcd, hod, hab, huser, hmono, hno⟩ :=
    recordAuxOpen_spec (sS.simHCom.bank sender) (cap κ) κ idD idA idB es tBits κ
  simp only [ComAndSimState.setProver, ComAndSimState.setBank, Function.update_self]
  exact
    { h0 with
      simCap := hcap.trans h0.simCap
      aborted_eq := hab.trans h0.aborted_eq
      comDel_user := fun i hi => by rw [hcd]; exact h0.comDel_user i hi
      openDel_user := fun l hl => by rw [hod]; exact h0.openDel_user l hl
      simBits_lt := fun i hb => h0.simBits_lt i (hbits ▸ hb)
      comDel_bits := fun i hd => hbits ▸ h0.comDel_bits i (hcd ▸ hd)
      openDel_opened := fun l hd => hmono l (h0.openDel_opened l (hod ▸ hd))
      corrupt_bits := fun hm => (hs hm).elim
      corrupt_opened := fun hm => (hs hm).elim
      corrupt_opened_xor := fun hm => (hs hm).elim
      corrupt_prover_idle := fun hm => (hs hm).elim
      corrupt_ver_chal := fun hm => (hs hm).elim
      honest_bits_sub := fun hns i hi hb => h0.honest_bits_sub hns i hi (hbits ▸ hb)
      honest_opened_sub := fun hns l w hl hlo =>
        h0.honest_opened_sub hns l w hl (huser l hl ▸ hlo)
      honest_prover_match := fun hns d a b hpr => by
        by_cases ed : d = idD
        · subst ed
          simp only [Function.update_self, reduceCtorEq, SimProverState.responded.injEq,
            false_or] at hpr
          rcases hpr with ⟨_, _, h1, h2, _, _⟩
          exact h1 ▸ h2 ▸ hslot
        · exact h0.honest_prover_match hns d a b (by simpa [ed] using hpr)
      honest_resp_len := fun hns d a b es' ts' hr => by
        by_cases ed : d = idD
        · subst ed
          simp only [Function.update_self, SimProverState.responded.injEq] at hr
          exact ⟨hr.2.2.1 ▸ hes, hr.2.2.2 ▸ hts⟩
        · exact h0.honest_resp_len hns d a b es' ts' (by simpa [ed] using hr)
      honest_aux_bits := fun hns i hge => by
        rw [hbits, h0.honest_aux_bits hns i hge]
        refine exists_congr fun d => and_congr_right fun _ => exists_congr fun r =>
          and_congr_right fun _ => and_congr_right fun _ => ?_
        by_cases ed : d = idD <;> simp [ed, hp]
      honest_aux_lin2_no_true := fun hns d b r e' t =>
        hno d b r e' t (h0.honest_aux_lin2_no_true hns d b r e' t) }

private theorem simInv_honestInput {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {i : Fin 2} {x : HComAndInput}
    (h : SimInv cap κ C (sS, sF)) (hi : i ∉ C) :
    SimInv cap κ C (sS, (sF.stepInput i x).2) := by
  have h0 := h i
  cases x with
  | commit id b =>
    dsimp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender]
    cases hg : (decide (id < (sF.hcom.bank i).cap) && ((sF.hcom.bank i).bits id).isNone) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]
      exact h
    | true =>
      simp only [↓reduceIte]
      have hlt : id < cap κ := h0.idealCap ▸ by simpa using ((Bool.and_eq_true _ _).mp hg).1
      have hnone : ((sF.hcom.bank i).bits id).isNone = true := ((Bool.and_eq_true _ _).mp hg).2
      refine simInv_at i h (fun s ne => by simp [ne]) ?_
      simp only [Function.update_self]
      exact
        { h0 with
          idealBits_lt := fun j hb => by
            by_cases eq : j = id
            · exact eq ▸ hlt
            · exact h0.idealBits_lt j (by simpa [eq] using hb)
          idealComDel_bits := fun j hd => by
            by_cases eq : j = id <;> simp [eq, h0.idealComDel_bits j hd]
          idealOpened_xor := fun l v ho => by
            obtain ⟨hall, hxor⟩ := h0.idealOpened_xor l v ho
            exact ⟨allCommitted_update_of_allCommitted hall,
              hxor.trans (xorBits_update_of_allCommitted hall hnone).symm⟩
          corrupt_bits := fun hm => (hi hm).elim
          honest_bits_sub := fun hns j hj hb => by
            by_cases eq : j = id <;> simp [eq, h0.honest_bits_sub hns j hj hb]
          honest_and_valid := fun hns d a b' hs => by
            obtain ⟨h1, h2, h3, h4⟩ := h0.honest_and_valid hns d a b' hs
            exact ⟨h1, h2, h3, bankAndHolds_update_of_isNone h4 hnone⟩ }
  | openLin ids =>
    dsimp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender]
    cases hall : (sF.hcom.bank i).allCommitted ids with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]
      exact h
    | true =>
      simp only [↓reduceIte]
      refine simInv_at i h (fun s ne => by simp [ne]) ?_
      simp only [Function.update_self]
      exact
        { h0 with
          idealOpenDel_opened := fun l hd => by
            by_cases eq : l = ids <;> simp [eq, h0.idealOpenDel_opened l hd]
          idealOpened_xor := fun l v ho => by
            by_cases eq : l = ids
            · subst eq
              simp only [Function.update_self, Option.some.injEq] at ho
              exact ⟨hall, ho.symm⟩
            · exact h0.idealOpened_xor l v (by simpa [eq] using ho)
          corrupt_opened := fun hm => (hi hm).elim
          honest_opened_sub := fun hns l v hl hlo => by
            have ho := h0.honest_opened_sub hns l v hl hlo
            by_cases eq : l = ids
            · subst eq
              simp only [Function.update_self, Option.some.injEq]
              exact (h0.idealOpened_xor _ _ ho).2.symm
            · simpa [eq] using ho }
  | proveAnd idA idB idD =>
    dsimp only [HComAndState.stepInput]
    cases hg : (decide (sF.andSlots i idD = .idle) && sF.andHolds i idA idB idD) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact h
    | true =>
      simp only [↓reduceIte]
      have hidle : sF.andSlots i idD = .idle := by simpa using ((Bool.and_eq_true _ _).mp hg).1
      have hholds : bankAndHolds (sF.hcom.bank i).bits idA idB idD = true :=
        ((Bool.and_eq_true _ _).mp hg).2
      have hlt : idA < cap κ ∧ idB < cap κ ∧ idD < cap κ := by
        dsimp only [bankAndHolds] at hholds
        cases ha : (sF.hcom.bank i).bits idA <;> rw [ha] at hholds
        · cases hholds
        cases hb : (sF.hcom.bank i).bits idB <;> rw [hb] at hholds
        · cases hholds
        cases hd : (sF.hcom.bank i).bits idD <;> rw [hd] at hholds
        · cases hholds
        exact ⟨h0.idealBits_lt idA (by simp [ha]), h0.idealBits_lt idB (by simp [hb]),
          h0.idealBits_lt idD (by simp [hd])⟩
      refine simInv_at i h (fun s ne => by simp [HComAndState.setAnd, ne]) ?_
      simp only [HComAndState.setAnd, Function.update_self]
      exact
        { h0 with
          corrupt_ver_both := fun hm => (hi hm).elim
          corrupt_ver_chal := fun hm => (hi hm).elim
          corrupt_ver_idle := fun hm => (hi hm).elim
          honest_and_no_abort := fun hns d => by
            by_cases ed : d = idD <;> simp [ed, h0.honest_and_no_abort hns d]
          honest_and_valid := fun hns d a b hslot => by
            by_cases ed : d = idD
            · subst ed
              simp only [Function.update_self, AndSlotState.pending.injEq, reduceCtorEq,
                or_false] at hslot
              exact ⟨hslot.1 ▸ hlt.1, hslot.2 ▸ hlt.2.1, hlt.2.2, hslot.1 ▸ hslot.2 ▸ hholds⟩
            · exact h0.honest_and_valid hns d a b (by simpa [ed] using hslot)
          honest_prover_match := fun hns d a b hp => by
            by_cases ed : d = idD
            · subst ed
              have hm := h0.honest_prover_match hns _ a b hp
              rw [hidle] at hm
              rcases hm with hm | hm <;> cases hm
            · simpa [ed] using h0.honest_prover_match hns d a b hp
          honest_ver_eq := fun hns hv d a b => by
            by_cases ed : d = idD
            · subst ed
              have hv0 := h0.honest_ver_eq hns hv d a b
              rw [hidle] at hv0
              simpa using hv0
            · simpa [ed] using h0.honest_ver_eq hns hv d a b
          honest_ver_chal := fun hns hv d a b es hc => by
            by_cases ed : d = idD
            · subst ed
              have h1 := (h0.honest_ver_chal hns hv d a b es hc).1
              rw [hidle] at h1
              cases h1
            · simpa [ed] using h0.honest_ver_chal hns hv d a b es hc
          honest_ver_corrupt := fun hns hv d => by
            by_cases ed : d = idD
            · exact ⟨(h0.honest_ver_corrupt hns hv d).1, fun _ _ => by simp [ed]⟩
            · simpa [ed] using h0.honest_ver_corrupt hns hv d }
  | queryCommit _ | queryOpen _ => simpa only [HComAndState.stepInput] using h
  | queryAnd idA idB idD =>
    dsimp only [HComAndState.stepInput]
    cases sF.andSlots (1 - i) idD with
    | verified a' b' =>
      dsimp only
      split_ifs <;> exact h
    | aborted | idle | pending _ _ => exact h

theorem simInv_sendChallenge {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {idA idB idD : ℕ} {es : List Bool}
    (h : SimInv cap κ C (sS, sF)) (hv : (1 - sender) ∉ C)
    (hidle : sS.simVerifier sender idD = .idle)
    (hA : idA < cap κ) (hB : idB < cap κ) (hD : idD < cap κ)
    (hauth : sender ∉ C → (sS.simProver sender idD).ann? = some (idA, idB))
    (hcA : (sS.simHCom.bank sender).comDelivered idA = true)
    (hcB : (sS.simHCom.bank sender).comDelivered idB = true)
    (hcD : (sS.simHCom.bank sender).comDelivered idD = true)
    (haux : evalCheckAuxCom (sS.simHCom.bank sender) (cap κ) κ idD κ = true)
    (hes : es.length = κ) :
    SimInv cap κ C (sS.setVerifier sender idD (.challenged idA idB es), sF) := by
  refine simInv_at sender h (fun s ne => by simp [ComAndSimState.setVerifier, ne]) ?_
  have h0 := h sender
  simp only [ComAndSimState.setVerifier, Function.update_self]
  exact
    { h0 with
      corrupt_ver_both := fun _ hvs => (hv hvs).elim
      corrupt_ver_chal := fun hm hvs d a b es' hc => by
        by_cases ed : d = idD
        · subst ed
          simp only [Function.update_self, VerifierProofState.challenged.injEq] at hc
          rcases hc with ⟨rfl, rfl, rfl⟩
          have haux' := (evalCheckAuxCom_iff _ _ _ _ _).mp haux
          exact ⟨hA, hB, hD, hes, h0.corrupt_ver_idle hm hvs _ hidle,
            h0.comDel_bits _ hcA, h0.comDel_bits _ hcB, h0.comDel_bits _ hcD,
            fun r hr => ⟨h0.comDel_bits _ (haux' r hr).1, h0.comDel_bits _ (haux' r hr).2⟩⟩
        · exact h0.corrupt_ver_chal hm hvs d a b es' (by simpa [ed] using hc)
      corrupt_ver_idle := fun hm hvs d hi' => by
        by_cases ed : d = idD
        · simp [ed] at hi'
        · exact h0.corrupt_ver_idle hm hvs d (by simpa [ed] using hi')
      honest_ver_no_abort := fun hns d => by
        by_cases ed : d = idD <;> simp [ed, h0.honest_ver_no_abort hns d]
      honest_ver_eq := fun hns hvs d a b => by
        by_cases ed : d = idD
        · subst ed
          have h1 := h0.honest_ver_eq hns hvs d a b
          rw [hidle] at h1
          simpa using h1
        · simpa [ed] using h0.honest_ver_eq hns hvs d a b
      honest_ver_chal := fun hns hvs d a b es' hc => by
        by_cases ed : d = idD
        · subst ed
          simp only [Function.update_self, VerifierProofState.challenged.injEq] at hc
          rcases hc with ⟨rfl, rfl, rfl⟩
          have hann := hauth hns
          have hp : sS.simProver sender d = .committed idA idB ∨
              ∃ e' t', sS.simProver sender d = .responded idA idB e' t' := by
            cases hpr : sS.simProver sender d with
            | idle => simp [hpr, SimProverState.ann?] at hann
            | committed a' b' =>
              simp only [hpr, SimProverState.ann?, Option.some.injEq, Prod.mk.injEq] at hann
              exact Or.inl (by rw [hann.1, hann.2])
            | responded a' b' e' t' =>
              simp only [hpr, SimProverState.ann?, Option.some.injEq, Prod.mk.injEq] at hann
              exact Or.inr ⟨e', t', by rw [hann.1, hann.2]⟩
          rcases h0.honest_prover_match hns d _ _ hp with hpend | hver
          · exact ⟨hpend, hes⟩
          · have h1 := (h0.honest_ver_eq hns hvs d idA idB).mpr hver
            rw [hidle] at h1
            cases h1
        · exact h0.honest_ver_chal hns hvs d a b es' (by simpa [ed] using hc)
      honest_ver_corrupt := fun _ hvs => (hv hvs).elim }

private theorem simInv_finishVerify_corrupt {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {idD : ℕ}
    {vSt : VerifierProofState} {aSt : AndSlotState}
    (h : SimInv cap κ C (sS, sF)) (hm : sender ∈ C) (hv : (1 - sender) ∉ C)
    (hnotIdle : vSt ≠ .idle) (hnotChal : ∀ a b es, vSt ≠ .challenged a b es) :
    SimInv cap κ C (sS.setVerifier sender idD vSt, sF.setAnd sender idD aSt) := by
  refine simInv_at sender h
    (fun s ne => by simp [ComAndSimState.setVerifier, HComAndState.setAnd, ne]) ?_
  have h0 := h sender
  simp only [ComAndSimState.setVerifier, HComAndState.setAnd, Function.update_self]
  exact
    { h0 with
      corrupt_ver_both := fun _ hvs => (hv hvs).elim
      corrupt_ver_chal := fun hms hvs d a b es hc => by
        by_cases ed : d = idD
        · subst ed
          simp only [Function.update_self] at hc
          exact (hnotChal a b es hc).elim
        · simpa [ed] using h0.corrupt_ver_chal hms hvs d a b es (by simpa [ed] using hc)
      corrupt_ver_idle := fun hms hvs d hi' => by
        by_cases ed : d = idD
        · subst ed
          simp only [Function.update_self] at hi'
          exact (hnotIdle hi').elim
        · simpa [ed] using h0.corrupt_ver_idle hms hvs d (by simpa [ed] using hi')
      honest_and_no_abort := fun hns => (hns hm).elim
      honest_and_valid := fun hns => (hns hm).elim
      honest_prover_match := fun hns => (hns hm).elim
      honest_ver_no_abort := fun hns => (hns hm).elim
      honest_ver_eq := fun hns => (hns hm).elim
      honest_ver_chal := fun hns => (hns hm).elim
      honest_ver_corrupt := fun hns => (hns hm).elim }

private theorem simInv_finishVerify_honest {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {idD idA idB : ℕ} {es : List Bool}
    (h : SimInv cap κ C (sS, sF)) (hs : sender ∉ C) (hv : (1 - sender) ∉ C)
    (hc : sS.simVerifier sender idD = .challenged idA idB es) :
    SimInv cap κ C
      (sS.setVerifier sender idD (.verified idA idB),
        sF.setAnd sender idD (.verified idA idB)) := by
  refine simInv_at sender h
    (fun s ne => by simp [ComAndSimState.setVerifier, HComAndState.setAnd, ne]) ?_
  have h0 := h sender
  have hpend := (h0.honest_ver_chal hs hv idD idA idB es hc).1
  have hvalid := h0.honest_and_valid hs idD idA idB (Or.inl hpend)
  simp only [ComAndSimState.setVerifier, HComAndState.setAnd, Function.update_self]
  exact
    { h0 with
      corrupt_ver_both := fun hm => (hs hm).elim
      corrupt_ver_chal := fun hm => (hs hm).elim
      corrupt_ver_idle := fun hm => (hs hm).elim
      honest_and_no_abort := fun hns d => by
        by_cases ed : d = idD <;> simp [ed, h0.honest_and_no_abort hns d]
      honest_and_valid := fun hns d a b hslot => by
        by_cases ed : d = idD
        · subst ed
          simp only [Function.update_self, reduceCtorEq, AndSlotState.verified.injEq,
            false_or] at hslot
          exact hslot.1 ▸ hslot.2 ▸ hvalid
        · exact h0.honest_and_valid hns d a b (by simpa [ed] using hslot)
      honest_prover_match := fun hns d a b hp => by
        by_cases ed : d = idD
        · subst ed
          have h1 := h0.honest_prover_match hns _ a b hp
          rw [hpend] at h1
          simp only [AndSlotState.pending.injEq, reduceCtorEq, or_false] at h1
          simp [h1.1, h1.2]
        · simpa [ed] using h0.honest_prover_match hns d a b hp
      honest_ver_no_abort := fun hns d => by
        by_cases ed : d = idD <;> simp [ed, h0.honest_ver_no_abort hns d]
      honest_ver_eq := fun hns hvs d a b => by
        by_cases ed : d = idD <;> simp [ed, h0.honest_ver_eq hns hvs d a b]
      honest_ver_chal := fun hns hvs d a b es' hc' => by
        by_cases ed : d = idD
        · simp [ed] at hc'
        · simpa [ed] using h0.honest_ver_chal hns hvs d a b es' (by simpa [ed] using hc')
      honest_ver_corrupt := fun _ hvs => (hv hvs).elim }

private theorem simInv_corruptCommit {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {i : Fin 2} {id : ℕ} {b : Bool}
    (h : SimInv cap κ C (sS, sF)) (hi : i ∈ C) :
    SimInv cap κ C
      ({ sS with simHCom := (sS.simHCom.stepInput i (.commit id b)).2 },
        if id < cap κ then (sF.stepInput i (.commit id b)).2 else sF) := by
  have h0 := h i
  have hchal_mono : ∀ (bS' : HComState)
      (_ : ∀ j, ((sS.simHCom.bank i).bits j).isSome = true → (bS'.bits j).isSome = true),
      ∀ hvs d a b' es, sS.simVerifier i d = .challenged a b' es →
        a < cap κ ∧ b' < cap κ ∧ d < cap κ ∧ es.length = κ ∧ sF.andSlots i d = .idle ∧
        (bS'.bits a).isSome = true ∧ (bS'.bits b').isSome = true ∧ (bS'.bits d).isSome = true ∧
        ∀ r < κ, (bS'.bits (andRSlot (cap κ) κ d r)).isSome = true ∧
          (bS'.bits (andUSlot (cap κ) κ d r)).isSome = true := fun bS' hb hvs d a b' es hc => by
    obtain ⟨h1, h2, h3, h4, h5, hA, hB, hD, haux⟩ := h0.corrupt_ver_chal hi hvs d a b' es hc
    exact ⟨h1, h2, h3, h4, h5, hb _ hA, hb _ hB, hb _ hD,
      fun r hr => ⟨hb _ (haux r hr).1, hb _ (haux r hr).2⟩⟩
  dsimp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender]
  by_cases hlt : id < cap κ
  · have hext : id < extCap cap κ := Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)
    have hbeq : (sS.simHCom.bank i).bits id = (sF.hcom.bank i).bits id := h0.corrupt_bits hi id hlt
    have hltS : decide (id < (sS.simHCom.bank i).cap) = true := by rw [h0.simCap]; simp [hext]
    have hltF : decide (id < (sF.hcom.bank i).cap) = true := by rw [h0.idealCap]; simp [hlt]
    simp only [hlt, ↓reduceIte, hltS, hltF, Bool.true_and, hbeq]
    cases hnone : ((sF.hcom.bank i).bits id).isNone with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]
      exact h
    | true =>
      simp only [↓reduceIte]
      have hnoneS : ((sS.simHCom.bank i).bits id).isNone = true := hbeq ▸ hnone
      refine simInv_at i h (fun s ne => by simp [ne]) ?_
      simp only [Function.update_self]
      exact
        { h0 with
          simBits_lt := fun j hb => by
            by_cases eq : j = id
            · exact eq ▸ hext
            · exact h0.simBits_lt j (by simpa [eq] using hb)
          idealBits_lt := fun j hb => by
            by_cases eq : j = id
            · exact eq ▸ hlt
            · exact h0.idealBits_lt j (by simpa [eq] using hb)
          comDel_bits := fun j hd => by
            by_cases eq : j = id <;> simp [eq, h0.comDel_bits j hd]
          idealComDel_bits := fun j hd => by
            by_cases eq : j = id <;> simp [eq, h0.idealComDel_bits j hd]
          idealOpened_xor := fun l v ho => by
            obtain ⟨hall, hxor⟩ := h0.idealOpened_xor l v ho
            exact ⟨allCommitted_update_of_allCommitted hall,
              hxor.trans (xorBits_update_of_allCommitted hall hnone).symm⟩
          corrupt_bits := fun hm j hj => by
            by_cases eq : j = id
            · simp [eq]
            · dsimp only
              rw [Function.update_of_ne eq, Function.update_of_ne eq]
              exact h0.corrupt_bits hm j hj
          corrupt_opened_xor := fun hm l v ho => by
            obtain ⟨hall, hxor⟩ := h0.corrupt_opened_xor hm l v ho
            exact ⟨allCommitted_update_of_allCommitted hall,
              hxor.trans (xorBits_update_of_allCommitted hall hnoneS).symm⟩
          corrupt_ver_chal := fun _ => hchal_mono _ (fun j hj => by
            by_cases eq : j = id <;> simp [eq, hj])
          honest_bits_sub := fun hns => (hns hi).elim
          honest_and_valid := fun hns => (hns hi).elim
          honest_aux_bits := fun hns => (hns hi).elim }
  · simp only [hlt, ↓reduceIte]
    cases hg : (decide (id < (sS.simHCom.bank i).cap) && ((sS.simHCom.bank i).bits id).isNone) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]
      exact h
    | true =>
      simp only [↓reduceIte]
      have hext : id < extCap cap κ := h0.simCap ▸ by simpa using ((Bool.and_eq_true _ _).mp hg).1
      have hnoneS : ((sS.simHCom.bank i).bits id).isNone = true := ((Bool.and_eq_true _ _).mp hg).2
      refine simInv_at i h (fun s ne => by simp [ne]) ?_
      simp only [Function.update_self]
      exact
        { h0 with
          simBits_lt := fun j hb => by
            by_cases eq : j = id
            · exact eq ▸ hext
            · exact h0.simBits_lt j (by simpa [eq] using hb)
          comDel_bits := fun j hd => by
            by_cases eq : j = id <;> simp [eq, h0.comDel_bits j hd]
          corrupt_bits := fun hm j hj => by
            have hne : j ≠ id := fun eq => hlt (eq ▸ hj)
            simpa [hne] using h0.corrupt_bits hm j hj
          corrupt_opened_xor := fun hm l v ho => by
            obtain ⟨hall, hxor⟩ := h0.corrupt_opened_xor hm l v ho
            exact ⟨allCommitted_update_of_allCommitted hall,
              hxor.trans (xorBits_update_of_allCommitted hall hnoneS).symm⟩
          corrupt_ver_chal := fun _ => hchal_mono _ (fun j hj => by
            by_cases eq : j = id <;> simp [eq, hj])
          honest_bits_sub := fun hns => (hns hi).elim
          honest_aux_bits := fun hns => (hns hi).elim }

private theorem simInv_corruptOpen {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {i : Fin 2} {ids : List ℕ}
    (h : SimInv cap κ C (sS, sF)) (hi : i ∈ C) :
    SimInv cap κ C
      ({ sS with simHCom := (sS.simHCom.stepInput i (.openLin ids)).2 },
        if ids.all (· < cap κ) then (sF.stepInput i (.openLin ids)).2 else sF) := by
  have h0 := h i
  dsimp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender]
  cases hu : ids.all (· < cap κ) with
  | true =>
    have hall_eq : (sS.simHCom.bank i).allCommitted ids = (sF.hcom.bank i).allCommitted ids :=
      allCommitted_congr fun j hj => by
        rw [h0.corrupt_bits hi j (by simpa using List.all_eq_true.mp hu j hj)]
    have hxor_eq : xorBits (sS.simHCom.bank i).bits ids = xorBits (sF.hcom.bank i).bits ids :=
      xorBits_congr fun j hj =>
        h0.corrupt_bits hi j (by simpa using List.all_eq_true.mp hu j hj)
    simp only [↓reduceIte, hall_eq]
    cases hall : (sF.hcom.bank i).allCommitted ids with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]
      exact h
    | true =>
      simp only [↓reduceIte]
      have hallS : (sS.simHCom.bank i).allCommitted ids = true := hall_eq.trans hall
      refine simInv_at i h (fun s ne => by simp [ne]) ?_
      simp only [Function.update_self]
      exact
        { h0 with
          openDel_opened := fun l hd => by
            by_cases eq : l = ids <;> simp [eq, h0.openDel_opened l hd]
          idealOpenDel_opened := fun l hd => by
            by_cases eq : l = ids <;> simp [eq, h0.idealOpenDel_opened l hd]
          idealOpened_xor := fun l v ho => by
            by_cases eq : l = ids
            · subst eq
              simp only [Function.update_self, Option.some.injEq] at ho
              exact ⟨hall, ho.symm⟩
            · exact h0.idealOpened_xor l v (by simpa [eq] using ho)
          corrupt_opened := fun hm l hl => by
            by_cases eq : l = ids
            · subst eq
              simp [hxor_eq]
            · simpa [eq] using h0.corrupt_opened hm l hl
          corrupt_opened_xor := fun hm l v ho => by
            by_cases eq : l = ids
            · subst eq
              simp only [Function.update_self, Option.some.injEq] at ho
              exact ⟨hallS, ho.symm⟩
            · exact h0.corrupt_opened_xor hm l v (by simpa [eq] using ho)
          honest_opened_sub := fun hns => (hns hi).elim
          honest_aux_lin2_no_true := fun hns => (hns hi).elim }
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hallS : (sS.simHCom.bank i).allCommitted ids with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]
      exact h
    | true =>
      simp only [↓reduceIte]
      refine simInv_at i h (fun s ne => by simp [ne]) ?_
      simp only [Function.update_self]
      exact
        { h0 with
          openDel_opened := fun l hd => by
            by_cases eq : l = ids <;> simp [eq, h0.openDel_opened l hd]
          corrupt_opened := fun hm l hl => by
            have hne : l ≠ ids := fun eq => by rw [eq, hu] at hl; cases hl
            simpa [hne] using h0.corrupt_opened hm l hl
          corrupt_opened_xor := fun hm l v ho => by
            by_cases eq : l = ids
            · subst eq
              simp only [Function.update_self, Option.some.injEq] at ho
              exact ⟨hallS, ho.symm⟩
            · exact h0.corrupt_opened_xor hm l v (by simpa [eq] using ho)
          honest_opened_sub := fun hns => (hns hi).elim
          honest_aux_lin2_no_true := fun hns => (hns hi).elim }

private theorem syncSlotPure_bits_isSome_eq {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {id : ℕ}
    (h : SimInv cap κ C (sS, sF)) (hid : id < cap κ) :
    (((syncSlotPure C (cap κ) κ sender id sS sF).simHCom.bank sender).bits id).isSome =
      ((sF.hcom.bank sender).bits id).isSome := by
  dsimp only [syncSlotPure]
  by_cases hm : sender ∈ C
  · simp only [hm, ↓reduceIte]
    rw [(h sender).corrupt_bits hm id hid]
  · simp only [hm, hid, ↓reduceIte, syncUserCommitPure]
    cases h1 : ((sS.simHCom.bank sender).bits id).isSome with
    | true =>
      simp only [↓reduceIte, h1]
      exact ((h sender).honest_bits_sub hm id hid h1).symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases h2 : ((sF.hcom.bank sender).bits id).isSome with
      | true => simp [ComAndSimState.setBank]
      | false => simp [h1]

private theorem syncUserOpenPure_opened_eq {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {ids : List ℕ}
    (h : SimInv cap κ C (sS, sF)) (hu : ids.all (· < cap κ) = true) :
    ((syncUserOpenPure C (cap κ) sender ids sS sF).simHCom.bank sender).opened ids =
      (sF.hcom.bank sender).opened ids := by
  dsimp only [syncUserOpenPure]
  by_cases hm : sender ∈ C
  · simp only [hm, decide_true, Bool.true_or, ↓reduceIte]
    exact (h sender).corrupt_opened hm ids hu
  · simp only [hm, decide_false, hu, Bool.not_true, Bool.false_or]
    cases h1 : (sS.simHCom.bank sender).opened ids with
    | some v =>
      simp only [Option.isSome_some, ↓reduceIte, h1]
      exact ((h sender).honest_opened_sub hm ids v hu h1).symm
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      cases h2 : (sF.hcom.bank sender).opened ids with
      | some v => simp [ComAndSimState.setBank]
      | none => exact h1

private theorem simInv_deliverCommit {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {id : ℕ}
    (h : SimInv cap κ C (sS, sF)) :
    let s1 := syncSlotPure C (cap κ) κ sender id sS sF
    SimInv cap κ C
      ({ s1 with simHCom := (s1.simHCom.stepBackdoor ⟨sender, .deliverCommit id⟩).2 },
        if id < cap κ then (sF.stepBackdoor (.hcom ⟨sender, .deliverCommit id⟩)).2 else sF) := by
  intro s1
  have h1 : SimInv cap κ C (s1, sF) := simInv_syncSlot (sender := sender) (id := id) h
  have h0 := h1 sender
  have hab : (s1.simHCom.bank sender).aborted = (sF.hcom.bank sender).aborted := h0.aborted_eq
  dsimp only [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor]
  by_cases hlt : id < cap κ
  · have hbeq :
        ((s1.simHCom.bank sender).bits id).isSome = ((sF.hcom.bank sender).bits id).isSome :=
      syncSlotPure_bits_isSome_eq (sender := sender) h hlt
    simp only [hlt, ↓reduceIte, hab, hbeq]
    cases hg : (!(sF.hcom.bank sender).aborted && ((sF.hcom.bank sender).bits id).isSome) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]
      exact h1
    | true =>
      simp only [↓reduceIte]
      have hfb : ((sF.hcom.bank sender).bits id).isSome = true := ((Bool.and_eq_true _ _).mp hg).2
      have hsb : ((s1.simHCom.bank sender).bits id).isSome = true := hbeq.trans hfb
      refine simInv_at sender h1 (fun s ne => by simp [ne]) ?_
      simp only [Function.update_self]
      exact
        { h0 with
          aborted_eq := rfl
          comDel_user := fun j hj => by
            by_cases eq : j = id
            · simp [eq]
            · dsimp only
              rw [Function.update_of_ne eq, Function.update_of_ne eq]
              exact h0.comDel_user j hj
          comDel_bits := fun j hd => by
            by_cases eq : j = id
            · exact eq ▸ hsb
            · exact h0.comDel_bits j (by simpa [eq] using hd)
          idealComDel_bits := fun j hd => by
            by_cases eq : j = id
            · exact eq ▸ hfb
            · exact h0.idealComDel_bits j (by simpa [eq] using hd) }
  · simp only [hlt, ↓reduceIte]
    cases hg : (!(s1.simHCom.bank sender).aborted && ((s1.simHCom.bank sender).bits id).isSome) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]
      exact h1
    | true =>
      simp only [↓reduceIte]
      have hsb : ((s1.simHCom.bank sender).bits id).isSome = true :=
        ((Bool.and_eq_true _ _).mp hg).2
      refine simInv_at sender h1 (fun s ne => by simp [ne]) ?_
      simp only [Function.update_self]
      exact
        { h0 with
          comDel_user := fun j hj => by
            have hne : j ≠ id := fun eq => hlt (eq ▸ hj)
            simpa [hne] using h0.comDel_user j hj
          comDel_bits := fun j hd => by
            by_cases eq : j = id
            · exact eq ▸ hsb
            · exact h0.comDel_bits j (by simpa [eq] using hd) }

private theorem simInv_deliverOpen {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {ids : List ℕ}
    (h : SimInv cap κ C (sS, sF)) :
    let s1 := syncUserOpenPure C (cap κ) sender ids sS sF
    SimInv cap κ C
      ({ s1 with simHCom := (s1.simHCom.stepBackdoor ⟨sender, .deliverOpen ids⟩).2 },
        if ids.all (· < cap κ) then (sF.stepBackdoor (.hcom ⟨sender, .deliverOpen ids⟩)).2
        else sF) := by
  intro s1
  have h1 : SimInv cap κ C (s1, sF) := simInv_syncUserOpen (sender := sender) (ids := ids) h
  have h0 := h1 sender
  have hab : (s1.simHCom.bank sender).aborted = (sF.hcom.bank sender).aborted := h0.aborted_eq
  dsimp only [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor]
  cases hu : ids.all (· < cap κ) with
  | true =>
    have hoeq : (s1.simHCom.bank sender).opened ids = (sF.hcom.bank sender).opened ids :=
      syncUserOpenPure_opened_eq (sender := sender) h hu
    simp only [↓reduceIte, hab, hoeq]
    cases hg : (!(sF.hcom.bank sender).aborted && ((sF.hcom.bank sender).opened ids).isSome) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]
      exact h1
    | true =>
      simp only [↓reduceIte]
      have hfo : ((sF.hcom.bank sender).opened ids).isSome = true :=
        ((Bool.and_eq_true _ _).mp hg).2
      have hso : ((s1.simHCom.bank sender).opened ids).isSome = true := hoeq ▸ hfo
      refine simInv_at sender h1 (fun s ne => by simp [ne]) ?_
      simp only [Function.update_self]
      exact
        { h0 with
          aborted_eq := rfl
          openDel_user := fun l hl => by
            by_cases eq : l = ids
            · simp [eq]
            · dsimp only
              rw [Function.update_of_ne eq, Function.update_of_ne eq]
              exact h0.openDel_user l hl
          openDel_opened := fun l hd => by
            by_cases eq : l = ids
            · exact eq ▸ hso
            · exact h0.openDel_opened l (by simpa [eq] using hd)
          idealOpenDel_opened := fun l hd => by
            by_cases eq : l = ids
            · exact eq ▸ hfo
            · exact h0.idealOpenDel_opened l (by simpa [eq] using hd) }
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hg :
        (!(s1.simHCom.bank sender).aborted && ((s1.simHCom.bank sender).opened ids).isSome) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]
      exact h1
    | true =>
      simp only [↓reduceIte]
      have hso : ((s1.simHCom.bank sender).opened ids).isSome = true :=
        ((Bool.and_eq_true _ _).mp hg).2
      refine simInv_at sender h1 (fun s ne => by simp [ne]) ?_
      simp only [Function.update_self]
      exact
        { h0 with
          openDel_user := fun l hl => by
            have hne : l ≠ ids := fun eq => by
              rw [eq, hu] at hl
              cases hl
            simpa [hne] using h0.openDel_user l hl
          openDel_opened := fun l hd => by
            by_cases eq : l = ids
            · exact eq ▸ hso
            · exact h0.openDel_opened l (by simpa [eq] using hd) }

private theorem simInv_abort {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2}
    (h : SimInv cap κ C (sS, sF)) :
    SimInv cap κ C
      ({ sS with simHCom := (sS.simHCom.stepBackdoor ⟨sender, .abort⟩).2 },
        (sF.stepBackdoor (.hcom ⟨sender, .abort⟩)).2) := by
  refine simInv_at sender h (fun s ne => by simp [HComAndState.stepBackdoor,
    HCom2State.stepBackdoor, ne]) ?_
  have h0 := h sender
  simp only [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor,
    Function.update_self]
  exact { h0 with aborted_eq := rfl }


private theorem simInv_mid_finishVerify {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sender : Fin 2} {idD : ℕ} {sS : ComAndSimState} {sF : HComAndState}
    (h : SimInv cap κ C (sS, sF))
    {y : RoutedNetR HComAndOutput ComAndFullNetR × (ComAndSimState × HComAndState)}
    (hy : y ∈ (Machine.closeEval
      (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle
        (.inr (.inr (.inl (.finishVerify sender idD))))).run (sS, sF))).support) :
    SimInv cap κ C y.2 := by
  have hy := mem_support_of_eq (closeEval_ideal_finishVerify cap κ C sender idD sS sF) hy
  by_cases hv : (1 - sender) ∈ C
  · simp only [hv, ↓reduceIte] at hy
    exact (eq_of_mem_support_pure hy) ▸ h
  · simp only [hv, ↓reduceIte] at hy
    cases hvs : sS.simVerifier sender idD with
    | idle | verified _ _ | aborted =>
      simp only [hvs] at hy
      exact (eq_of_mem_support_pure hy) ▸ h
    | challenged idA idB es =>
      simp only [hvs] at hy
      cases hab : (sS.simHCom.bank sender).aborted with
      | true =>
        simp only [hab, ↓reduceIte] at hy
        exact (eq_of_mem_support_pure hy) ▸ h
      | false =>
        simp only [hab, Bool.false_eq_true, ↓reduceIte] at hy
        cases hev : evalVerifyAux (sS.simHCom.bank sender) (cap κ) κ idD idA idB es κ with
        | waiting =>
          simp only [hev] at hy
          exact (eq_of_mem_support_pure hy) ▸ h
        | rejected =>
          simp only [hev] at hy
          have hy := eq_of_mem_support_pure hy
          by_cases hm : sender ∈ C
          · have hslot := (h sender).corrupt_ver_chal hm hv idD idA idB es hvs
            rw [hy]
            dsimp only [HComAndState.stepBackdoor]
            rw [hslot.2.2.2.2.1]
            exact simInv_finishVerify_corrupt h hm hv (fun h => by cases h)
              (fun _ _ _ h => by cases h)
          · exact (evalVerifyAux_ne_rejected idA es
              ((h sender).honest_aux_lin2_no_true hm idD idB) κ hev).elim
        | accepted =>
          simp only [hev] at hy
          by_cases hm : sender ∈ C
          · simp only [hm, ↓reduceIte] at hy
            have hy := eq_of_mem_support_pure hy
            have hslot := (h sender).corrupt_ver_chal hm hv idD idA idB es hvs
            have habF : (sF.hcom.bank sender).aborted = false := (h sender).aborted_eq ▸ hab
            rw [hy]
            dsimp only [HComAndState.stepInput, HComAndState.stepBackdoor]
            rw [hslot.2.2.2.2.1]
            cases sF.andHolds sender idA idB idD with
            | true =>
              simp only [decide_true, Bool.true_and, ↓reduceIte, HComAndState.setAnd, habF,
                Bool.not_false, Function.update_self, Function.update_idem]
              exact simInv_finishVerify_corrupt h hm hv (fun h => by cases h)
                (fun _ _ _ h => by cases h)
            | false =>
              simp only [decide_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, habF,
                Bool.not_false]
              have heqF : sF = sF.setAnd sender idD .idle := by
                have hs0 : sF.andSlots sender idD = .idle := hslot.2.2.2.2.1
                cases sF with
                | mk hc sl =>
                  dsimp only [HComAndState.setAnd] at hs0 ⊢
                  congr 1
                  funext s' d'
                  by_cases es' : s' = sender
                  · subst es'
                    by_cases ed' : d' = idD
                    · subst ed'
                      simp [hs0]
                    · simp [ed']
                  · simp [es']
              have hmain := simInv_finishVerify_corrupt (idD := idD) (vSt := .verified idA idB)
                (aSt := .idle) h hm hv (fun h => by cases h) (fun _ _ _ h => by cases h)
              rw [← heqF] at hmain
              rw [hslot.2.2.2.2.1]
              exact hmain
          · simp only [hm, ↓reduceIte] at hy
            have hy := eq_of_mem_support_pure hy
            have hpend : sF.andSlots sender idD = .pending idA idB :=
              ((h sender).honest_ver_chal hm hv idD idA idB es hvs).1
            have habF : (sF.hcom.bank sender).aborted = false := (h sender).aborted_eq ▸ hab
            rw [hy]
            dsimp only [HComAndState.stepBackdoor]
            rw [habF]
            simp only [Bool.not_false, ↓reduceIte, hpend]
            exact simInv_finishVerify_honest h hm hv hvs


theorem simInv_mid_step (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × HComAndInput) ⊕ RoutedNetQ 2 HComAndInput ComAndFullNetQ)
    (st : ComAndSimState × HComAndState) (h : SimInv cap κ C st)
    (y : ComAndExecSpec q × (ComAndSimState × HComAndState))
    (hy : y ∈ (Machine.closeEval (((midMachine cap κ C).handle q).run st)).support) :
    SimInv cap κ C y.2 := by
  rcases st with ⟨sS, sF⟩
  rcases q with ⟨i, x⟩ | nq
  · by_cases hqa : ∃ idA idB idD, x = .queryAnd idA idB idD
    · rcases hqa with ⟨idA, idB, idD, rfl⟩
      by_cases hi : i ∈ C
      · simp only [midMachine, hi, ↓reduceIte, StateT.run_pure, Machine.closeEval_pure] at hy
        exact (eq_of_mem_support_pure hy) ▸ h
      · simp only [midMachine, hi, ↓reduceIte] at hy
        dsimp only [StateT.run] at hy
        rw [Machine.closeEval_pure] at hy
        exact (congrArg Prod.snd (eq_of_mem_support_pure hy)) ▸ h
    · have hne : ∀ a b d, x ≠ .queryAnd a b d := fun a b d e => hqa ⟨a, b, d, e⟩
      rw [midMachine_handle_inl_of_ne_queryAnd cap κ C i x hne] at hy
      have hy := mem_support_of_eq
        (closeEval_execMachine_ideal_inl (fHComAnd cap) (comAndSim cap) κ C i x (sS, sF)) hy
      by_cases hi : i ∈ C
      · simp only [hi, ↓reduceIte] at hy
        exact (eq_of_mem_support_pure hy) ▸ h
      · simp only [hi, ↓reduceIte, fHComAnd] at hy
        dsimp only [StateT.run] at hy
        rw [ProbComp.eval_pure, PMF.pure_map] at hy
        exact (eq_of_mem_support_pure hy) ▸ simInv_honestInput h hi
  · rcases nq with ⟨i, x⟩ | nq | ⟨i, cmd⟩ | ⟨sender, bq⟩
    · have h0 := closeEval_ideal_inr_of_pure cap κ C (.inl (i, x)) sS sS sF sF (.inl none) rfl
      exact (eq_of_mem_support_pure (mem_support_of_eq h0 hy)) ▸ h
    · cases nq with
      | readProof sender idD =>
        have hy := eq_of_mem_support_pure
          (mem_support_of_eq (closeEval_ideal_readProof cap κ C sender idD sS sF) hy)
        rw [hy]
        split_ifs
        · exact h
        · exact simInv_syncProof h
      | sendChallenge sender idA idB idD =>
        have hy := mem_support_of_eq
          (closeEval_ideal_sendChallenge cap κ C sender idA idB idD sS sF) hy
        by_cases hv : (1 - sender) ∈ C
        · simp only [hv, ↓reduceIte] at hy
          exact (eq_of_mem_support_pure hy) ▸ h
        · simp only [hv, ↓reduceIte] at hy
          have h1 : SimInv cap κ C (syncProofPure C (cap κ) κ sender idD sS sF, sF) :=
            simInv_syncProof h
          generalize hs1 : syncProofPure C (cap κ) κ sender idD sS sF = s1 at hy h1
          cases hvs : s1.simVerifier sender idD with
          | challenged a' b' es =>
            simp only [hvs] at hy
            split_ifs at hy <;> exact (eq_of_mem_support_pure hy) ▸ h1
          | verified _ _ | aborted =>
            simp only [hvs] at hy
            exact (eq_of_mem_support_pure hy) ▸ h1
          | idle =>
            simp only [hvs] at hy
            cases hcond : (decide (idA < cap κ) && decide (idB < cap κ) && decide (idD < cap κ) &&
                (if sender ∈ C then true else (s1.simProver sender idD).ann? == some (idA, idB)) &&
                !(s1.simHCom.bank sender).aborted && (s1.simHCom.bank sender).comDelivered idA &&
                (s1.simHCom.bank sender).comDelivered idB &&
                (s1.simHCom.bank sender).comDelivered idD &&
                evalCheckAuxCom (s1.simHCom.bank sender) (cap κ) κ idD κ) with
            | false =>
              simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hy
              exact (eq_of_mem_support_pure hy) ▸ h1
            | true =>
              simp only [hcond, ↓reduceIte, eval_sampleBits, PMF.map_comp] at hy
              rcases exists_of_mem_support_map hy with ⟨eVec, _, rfl⟩
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨hA, hB⟩, hD⟩, hauth⟩, _⟩, hcA⟩, hcB⟩, hcD⟩, haux⟩
              exact simInv_sendChallenge (es := List.ofFn eVec) h1 hv hvs hA hB hD
                (fun hns => by simpa [hns] using hauth) hcA hcB hcD haux (List.length_ofFn ..)
      | deliverChallenge sender idD es =>
        have hy := mem_support_of_eq
          (closeEval_ideal_deliverChallenge cap κ C sender idD es sS sF) hy
        by_cases hm : sender ∈ C
        · simp only [hm, ↓reduceIte] at hy
          exact (eq_of_mem_support_pure hy) ▸ h
        · simp only [hm, ↓reduceIte] at hy
          have h1 : SimInv cap κ C (syncProofPure C (cap κ) κ sender idD sS sF, sF) :=
            simInv_syncProof h
          generalize hs1 : syncProofPure C (cap κ) κ sender idD sS sF = s1 at hy h1
          cases hp : s1.simProver sender idD with
          | idle | responded _ _ _ _ =>
            simp only [hp] at hy
            exact (eq_of_mem_support_pure hy) ▸ h1
          | committed idA idB =>
            simp only [hp] at hy
            split_ifs at hy with hlen
            · simp only [eval_sampleBits, PMF.map_comp] at hy
              rcases exists_of_mem_support_map hy with ⟨tVec, _, rfl⟩
              exact simInv_deliverChallenge h1 hm hp hlen (List.length_ofFn ..)
            · exact (eq_of_mem_support_pure hy) ▸ h1
      | finishVerify sender idD => exact simInv_mid_finishVerify h hy
    · have hy := mem_support_of_eq (closeEval_ideal_corruptHCom cap κ C i cmd sS sF) hy
      by_cases hi : i ∈ C
      · simp only [hi, not_true_eq_false, ↓reduceIte] at hy
        cases cmd with
        | commit id b => exact (eq_of_mem_support_pure hy) ▸ simInv_corruptCommit h hi
        | openLin ids => exact (eq_of_mem_support_pure hy) ▸ simInv_corruptOpen h hi
        | queryCommit _ | queryOpen _ => exact (eq_of_mem_support_pure hy) ▸ h
      · simp only [hi, not_false_eq_true, ↓reduceIte] at hy
        exact (eq_of_mem_support_pure hy) ▸ h
    · have hy := mem_support_of_eq (closeEval_ideal_hcomBackdoor cap κ C sender bq sS sF) hy
      cases bq with
      | queryCommit id =>
        rw [eq_of_mem_support_pure hy]
        simpa only [HCom2State.stepBackdoor, HComState.stepBackdoor, Function.update_eq_self] using
          simInv_syncSlot (sender := sender) (id := id) h
      | queryOpen ids =>
        rw [eq_of_mem_support_pure hy]
        simpa only [HCom2State.stepBackdoor, HComState.stepBackdoor, Function.update_eq_self] using
          simInv_syncUserOpen (sender := sender) (ids := ids) h
      | deliverCommit id =>
        exact (eq_of_mem_support_pure hy) ▸ simInv_deliverCommit (sender := sender) (id := id) h
      | deliverOpen ids =>
        exact (eq_of_mem_support_pure hy) ▸ simInv_deliverOpen (sender := sender) (ids := ids) h
      | abort => exact (eq_of_mem_support_pure hy) ▸ simInv_abort (sender := sender) h


/-! ### Hop 1: Real execution to `midMachine` (exact `0`-error kernel intertwining) -/

private abbrev RTable (cap : ℕ → ℕ) (κ : ℕ) : Type :=
  Fin 2 × Fin (cap κ) → (Fin κ → Bool)

private def reconstructAuxCell (c κ : ℕ) (pS : ℕ → SimProverState) (bitsF : ℕ → Option Bool)
    (aF : ℕ → AndSlotState) (rS : Fin c → Fin κ → Bool)
    (idD : Fin c) (r : Fin κ) (isU : Bool) : Option Bool :=
  match pS idD.val with
  | .responded idA idB es tBits =>
    let a := (bitsF idA).getD false
    let b := (bitsF idB).getD false
    let rBit := tBits.getD r.val false ^^ (es.getD r.val false && a)
    some (if isU then rBit && b else rBit)
  | _ =>
    match aF idD.val with
    | .pending _ idB | .verified _ idB =>
      let b := (bitsF idB).getD false
      let rBit := rS idD r
      some (if isU then rBit && b else rBit)
    | .idle | .aborted => none

private def reconstructAuxBit (c κ : ℕ) (pS : ℕ → SimProverState) (bitsF : ℕ → Option Bool)
    (aF : ℕ → AndSlotState) (rS : Fin c → Fin κ → Bool) (id : ℕ) : Option Bool :=
  if 0 < κ ∧ id < c + 2 * κ * c then
    let idD := ((id - c) / 2) / κ
    let r := ((id - c) / 2) % κ
    let isU := (id - c) % 2 == 1
    if hD : idD < c then
      if hr : r < κ then reconstructAuxCell c κ pS bitsF aF rS ⟨idD, hD⟩ ⟨r, hr⟩ isU
      else none
    else none
  else none

private theorem reconstructAuxBit_congr {c κ : ℕ} {pS₁ pS₂ : ℕ → SimProverState}
    {bitsF₁ bitsF₂ : ℕ → Option Bool} {aF₁ aF₂ : ℕ → AndSlotState}
    {rS₁ rS₂ : Fin c → Fin κ → Bool} {id : ℕ}
    (h : ∀ (d : Fin c) (r : Fin κ) (isU : Bool),
      reconstructAuxCell c κ pS₁ bitsF₁ aF₁ rS₁ d r isU =
        reconstructAuxCell c κ pS₂ bitsF₂ aF₂ rS₂ d r isU) :
    reconstructAuxBit c κ pS₁ bitsF₁ aF₁ rS₁ id =
      reconstructAuxBit c κ pS₂ bitsF₂ aF₂ rS₂ id := by
  dsimp only [reconstructAuxBit]
  split_ifs
  · exact h _ _ _
  · rfl
  · rfl
  · rfl

private def reconstructProver (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sS : ComAndSimState) (sF : HComAndState) (rT : RTable cap κ) (s : Fin 2) (idD : ℕ) :
    ProverProofState :=
  if s ∈ C then .idle
  else match sS.simProver s idD with
    | .responded idA idB _ _ => .responded idA idB
    | _ => match sF.andSlots s idD with
      | .pending idA idB | .verified idA idB =>
        if h : idD < cap κ then .committed idA idB (List.ofFn (rT (s, ⟨idD, h⟩)))
        else .idle
      | .idle | .aborted => .idle

private theorem reconstructProver_congr {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS₁ sS₂ : ComAndSimState} {sF₁ sF₂ : HComAndState} {rT₁ rT₂ : RTable cap κ}
    {s : Fin 2} {idD : ℕ}
    (hp : sS₁.simProver s idD = sS₂.simProver s idD)
    (ha : sF₁.andSlots s idD = sF₂.andSlots s idD)
    (hr : ∀ hD : idD < cap κ, rT₁ (s, ⟨idD, hD⟩) = rT₂ (s, ⟨idD, hD⟩)) :
    reconstructProver cap κ C sS₁ sF₁ rT₁ s idD =
      reconstructProver cap κ C sS₂ sF₂ rT₂ s idD := by
  dsimp only [reconstructProver]
  rw [hp, ha]
  by_cases hm : s ∈ C
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    cases sS₂.simProver s idD with
    | responded _ _ _ _ => rfl
    | idle | committed _ _ =>
      cases sF₂.andSlots s idD with
      | idle | aborted => rfl
      | pending _ _ | verified _ _ =>
        dsimp only
        by_cases hD : idD < cap κ
        · rw [dite_eq_left hD, dite_eq_left hD, hr hD]
        · rw [dite_eq_right hD, dite_eq_right hD]

private def reconstructBank (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sS : ComAndSimState) (sF : HComAndState) (rT : RTable cap κ) (s : Fin 2) : HComState :=
  if s ∈ C then sS.simHCom.bank s
  else
    let c := cap κ
    let bS := sS.simHCom.bank s
    let bF := sF.hcom.bank s
    { cap := extCap cap κ
      bits := fun id =>
        if id < c then bF.bits id
        else reconstructAuxBit c κ (sS.simProver s) bF.bits (sF.andSlots s) (fun d => rT (s, d)) id
      comDelivered := bS.comDelivered
      opened := fun ids => if ids.all (· < c) then bF.opened ids else bS.opened ids
      openDelivered := bS.openDelivered
      aborted := bF.aborted }

private def reconstructReal (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (st : ComAndSimState × HComAndState) (rT : RTable cap κ) :
    ComAndHybridState × HCom2State :=
  ({ proverBits := fun s id => if s ∈ C then none else (st.2.hcom.bank s).bits id
     proverProof := reconstructProver cap κ C st.1 st.2 rT
     verifierProof := st.1.simVerifier },
   { bank := reconstructBank cap κ C st.1 st.2 rT })

private theorem reconstructReal_init (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (rT : RTable cap κ) :
    reconstructReal cap κ C
      ({ simHCom := HCom2State.init (extCap cap κ) }, HComAndState.init (cap κ)) rT =
      ({}, HCom2State.init (extCap cap κ)) := by
  dsimp only [reconstructReal]
  congr 1
  · congr 1
    · funext s id
      by_cases h : s ∈ C <;> simp [h, HComAndState.init, HCom2State.init]
    · funext s idD
      dsimp only [reconstructProver]
      by_cases h : s ∈ C <;> simp [h, HComAndState.init]
  · congr 1
    funext s
    dsimp only [reconstructBank]
    by_cases h : s ∈ C
    · simp [h, HCom2State.init]
    · simp only [h, ↓reduceIte, HCom2State.init, HComAndState.init]
      refine hcomState_ext rfl ?_ rfl ?_ rfl rfl
      · funext id
        dsimp only [reconstructAuxBit, reconstructAuxCell]
        split_ifs <;> rfl
      · funext ids
        dsimp only
        split_ifs <;> rfl

private theorem reconstructBank_andRSlot {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {rT : RTable cap κ} {s : Fin 2}
    (hs : s ∉ C) {idD r : ℕ} (hD : idD < cap κ) (hr : r < κ) :
    (reconstructBank cap κ C sS sF rT s).bits (andRSlot (cap κ) κ idD r) =
      match sS.simProver s idD with
      | .responded idA _ es tBits =>
        some (tBits.getD r false ^^ (es.getD r false && ((sF.hcom.bank s).bits idA).getD false))
      | _ =>
        match sF.andSlots s idD with
        | .pending _ _ | .verified _ _ => some (rT (s, ⟨idD, hD⟩) ⟨r, hr⟩)
        | .idle | .aborted => none := by
  obtain ⟨hd, hmod, hpar⟩ := decode_andRSlot (c := cap κ) (idD := idD) hr
  have hge : ¬ andRSlot (cap κ) κ idD r < cap κ := Nat.not_lt_of_ge (Nat.le_add_right _ _)
  have hlt : andRSlot (cap κ) κ idD r < cap κ + 2 * κ * cap κ := andRSlot_lt hD hr
  have hκ : 0 < κ := Nat.zero_lt_of_lt hr
  dsimp only [reconstructBank, reconstructAuxBit, reconstructAuxCell]
  simp only [hs, hge, hκ, hlt, and_self, ↓reduceIte, hd, hmod, hpar, hD, hr, beq_iff_eq,
    zero_ne_one]
  cases sS.simProver s idD <;> rfl

private theorem reconstructBank_andUSlot {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {rT : RTable cap κ} {s : Fin 2}
    (hs : s ∉ C) {idD r : ℕ} (hD : idD < cap κ) (hr : r < κ) :
    (reconstructBank cap κ C sS sF rT s).bits (andUSlot (cap κ) κ idD r) =
      match sS.simProver s idD with
      | .responded idA idB es tBits =>
        let a := ((sF.hcom.bank s).bits idA).getD false
        let b := ((sF.hcom.bank s).bits idB).getD false
        some ((tBits.getD r false ^^ (es.getD r false && a)) && b)
      | _ =>
        match sF.andSlots s idD with
        | .pending _ idB | .verified _ idB =>
          some (rT (s, ⟨idD, hD⟩) ⟨r, hr⟩ && ((sF.hcom.bank s).bits idB).getD false)
        | .idle | .aborted => none := by
  obtain ⟨hd, hmod, hpar⟩ := decode_andUSlot (c := cap κ) (idD := idD) hr
  have hge : ¬ andUSlot (cap κ) κ idD r < cap κ :=
    Nat.not_lt_of_ge (Nat.le_succ_of_le (Nat.le_add_right _ _))
  have hlt : andUSlot (cap κ) κ idD r < cap κ + 2 * κ * cap κ := andUSlot_lt hD hr
  have hκ : 0 < κ := Nat.zero_lt_of_lt hr
  dsimp only [reconstructBank, reconstructAuxBit, reconstructAuxCell]
  simp only [hs, hge, hκ, hlt, and_self, ↓reduceIte, hd, hmod, hpar, hD, hr, beq_self_eq_true]
  cases sS.simProver s idD <;> rfl

private theorem reconstructReal_syncUserCommit {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {rT : RTable cap κ} {sender : Fin 2}
    (hs : sender ∉ C) (id : ℕ) :
    reconstructReal cap κ C (syncUserCommitPure sender id sS sF, sF) rT =
      reconstructReal cap κ C (sS, sF) rT := by
  dsimp only [syncUserCommitPure]
  split_ifs
  · rfl
  · dsimp only [reconstructReal]
    congr 1
    congr 1
    funext s
    dsimp only [reconstructBank]
    by_cases e : s = sender
    · subst e
      simp [hs, ComAndSimState.setBank]
    · simp [ComAndSimState.setBank, e]
  · rfl

private theorem reconstructReal_syncUserOpen {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {rT : RTable cap κ} (sender : Fin 2)
    (ids : List ℕ) :
    reconstructReal cap κ C (syncUserOpenPure C (cap κ) sender ids sS sF, sF) rT =
      reconstructReal cap κ C (sS, sF) rT := by
  dsimp only [syncUserOpenPure]
  cases hg :
      (decide (sender ∈ C) || !ids.all (· < cap κ) ||
        ((sS.simHCom.bank sender).opened ids).isSome) with
  | true => simp only [↓reduceIte]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hs : sender ∉ C := fun hm => by simp [hm] at hg
    have hu : ids.all (· < cap κ) = true := by
      by_contra hnu
      simp [Bool.eq_false_iff.mpr hnu] at hg
    cases (sF.hcom.bank sender).opened ids with
    | none => rfl
    | some v =>
      dsimp only [reconstructReal]
      congr 1
      congr 1
      funext s
      dsimp only [reconstructBank]
      by_cases e : s = sender
      · subst e
        simp only [hs, ↓reduceIte, ComAndSimState.setBank, Function.update_self]
        refine hcomState_ext rfl rfl rfl ?_ rfl rfl
        funext l
        dsimp only
        split_ifs with hl
        · rfl
        · have hne : l ≠ ids := fun eq => hl (eq ▸ hu)
          simp [hne]
      · simp [ComAndSimState.setBank, e]

private theorem reconstructReal_syncProof {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {rT : RTable cap κ} (sender : Fin 2) (idD : ℕ) :
    reconstructReal cap κ C (syncProofPure C (cap κ) κ sender idD sS sF, sF) rT =
      reconstructReal cap κ C (sS, sF) rT := by
  dsimp only [syncProofPure]
  cases hg :
      (decide (sender ∈ C) || decide (sS.simProver sender idD ≠ .idle) ||
        !decide (idD < cap κ)) with
  | true => simp only [↓reduceIte]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hs : sender ∉ C := fun hm => by simp [hm] at hg
    have hidle : sS.simProver sender idD = .idle := by
      by_contra hne
      simp [hne] at hg
    obtain ⟨_, hcd, hop, hod, _, _⟩ :=
      markAuxCommitted_spec (sS.simHCom.bank sender) (cap κ) κ idD κ
    cases sF.andSlots sender idD with
    | idle | aborted => rfl
    | pending idA idB | verified idA idB =>
      dsimp only [reconstructReal]
      congr 1
      · congr 1
        funext s d
        dsimp only [reconstructProver]
        by_cases e : s = sender
        · subst e
          by_cases ed : d = idD
          · subst ed
            simp [hs, ComAndSimState.setProver, hidle]
          · simp only [hs, ↓reduceIte, ComAndSimState.setProver, ComAndSimState.setBank,
              Function.update_self, Function.update_of_ne ed]
        · by_cases hm : s ∈ C
          · simp [hm]
          · simp only [hm, ↓reduceIte, ComAndSimState.setProver, ComAndSimState.setBank,
              Function.update_of_ne e]
      · congr 1
        funext s
        dsimp only [reconstructBank]
        by_cases e : s = sender
        · subst e
          simp only [hs, ↓reduceIte, ComAndSimState.setProver, ComAndSimState.setBank,
            Function.update_self, hcd, hop, hod]
          refine hcomState_ext rfl ?_ rfl rfl rfl rfl
          funext id
          dsimp only
          split_ifs
          · rfl
          · refine reconstructAuxBit_congr fun d _ _ => ?_
            dsimp only [reconstructAuxCell]
            by_cases ed : d.val = idD <;> simp [ed, hidle]
        · simp [ComAndSimState.setProver, ComAndSimState.setBank, e]

private theorem reconstructReal_syncSlot {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {rT : RTable cap κ} (sender : Fin 2) (id : ℕ) :
    reconstructReal cap κ C (syncSlotPure C (cap κ) κ sender id sS sF, sF) rT =
      reconstructReal cap κ C (sS, sF) rT := by
  dsimp only [syncSlotPure]
  split_ifs with h1 h2 h3
  · rfl
  · exact reconstructReal_syncUserCommit h1 id
  · exact reconstructReal_syncProof sender _
  · rfl

private theorem reconstructBank_bits_isSome_after_syncSlot {cap : ℕ → ℕ} {κ : ℕ}
    {C : Finset (Fin 2)} {sS : ComAndSimState} {sF : HComAndState} {rT : RTable cap κ}
    {sender : Fin 2} (h : SimInv cap κ C (sS, sF)) (id : ℕ) :
    let s1 := syncSlotPure C (cap κ) κ sender id sS sF
    ((reconstructBank cap κ C s1 sF rT sender).bits id).isSome =
      ((s1.simHCom.bank sender).bits id).isSome := by
  intro s1
  have h1 : SimInv cap κ C (s1, sF) := simInv_syncSlot h
  by_cases hm : sender ∈ C
  · simp [reconstructBank, hm]
  · by_cases hlt : id < cap κ
    · simp only [reconstructBank, hm, hlt, ↓reduceIte]
      exact (syncSlotPure_bits_isSome_eq (sender := sender) h hlt).symm
    · by_cases haux : 0 < κ ∧ id < extCap cap κ
      · obtain ⟨hκ, hhi⟩ := haux
        have hlo : cap κ ≤ id := Nat.le_of_not_lt hlt
        obtain ⟨hD, hr, hslot⟩ := decode_aux_slot hκ hlo hhi
        set idD := ((id - cap κ) / 2) / κ
        set r := ((id - cap κ) / 2) % κ
        have hsync : s1 = syncProofPure C (cap κ) κ sender idD sS sF := by
          dsimp only [s1, syncSlotPure]
          have hhi' : id < cap κ + 2 * κ * cap κ := hhi
          simp only [hm, hlt, hκ, hhi', decide_true, Bool.and_self, ↓reduceIte]
          rfl
        have hprover_iff : s1.simProver sender idD ≠ .idle ↔
            ∃ idA idB, sF.andSlots sender idD = .pending idA idB ∨
              sF.andSlots sender idD = .verified idA idB := by
          constructor
          · intro hne
            cases hp : s1.simProver sender idD with
            | idle => exact (hne hp).elim
            | committed a b => exact ⟨a, b, (h1 sender).honest_prover_match hm idD a b (Or.inl hp)⟩
            | responded a b es ts =>
              exact ⟨a, b, (h1 sender).honest_prover_match hm idD a b (Or.inr ⟨es, ts, hp⟩)⟩
          · rintro ⟨a, b, hs⟩
            rw [hsync]
            dsimp only [syncProofPure]
            by_cases hi0 : sS.simProver sender idD = .idle
            · have hnot : ¬(sS.simProver sender idD ≠ .idle) := not_not.mpr hi0
              simp only [hm, hnot, hD, decide_false, decide_true, Bool.not_true, Bool.or_self,
                Bool.false_eq_true, ↓reduceIte]
              rcases hs with hs | hs <;> simp [hs, ComAndSimState.setProver]
            · have hne0 : decide (sS.simProver sender idD ≠ .idle) = true := decide_eq_true hi0
              simp only [hm, decide_false, hne0, Bool.false_or, Bool.true_or, ↓reduceIte]
              exact hi0
        have haux_bits : ((s1.simHCom.bank sender).bits id).isSome = true ↔
            s1.simProver sender idD ≠ .idle := by
          rw [(h1 sender).honest_aux_bits hm id hlo]
          constructor
          · rintro ⟨d', _, r', hr', hR | hU, hne⟩
            · rcases hslot with ⟨hR', _⟩ | ⟨hU', _⟩
              · obtain ⟨rfl, _⟩ := andRSlot_inj hr hr' (hR'.symm.trans hR)
                exact hne
              · exact (andRSlot_ne_andUSlot (cap κ) κ d' r' idD r (hR.symm.trans hU')).elim
            · rcases hslot with ⟨hR', _⟩ | ⟨hU', _⟩
              · exact (andRSlot_ne_andUSlot (cap κ) κ idD r d' r' (hR'.symm.trans hU)).elim
              · obtain ⟨rfl, _⟩ := andUSlot_inj hr hr' (hU'.symm.trans hU)
                exact hne
          · intro hne
            exact ⟨idD, hD, r, hr, hslot.imp And.left And.left, hne⟩
        have hrec_bits : ((reconstructBank cap κ C s1 sF rT sender).bits id).isSome = true ↔
            s1.simProver sender idD ≠ .idle := by
          have hhi' : id < cap κ + 2 * κ * cap κ := hhi
          dsimp only [reconstructBank, reconstructAuxBit]
          simp only [hm, hlt, hκ, hhi', and_self, ↓reduceIte]
          rw [dite_eq_left hD, dite_eq_left hr]
          dsimp only [reconstructAuxCell]
          cases hp : s1.simProver sender idD with
          | responded _ _ _ _ => simp
          | idle =>
            cases hs : sF.andSlots sender idD with
            | idle | aborted => simp
            | pending a b =>
              simp only [Option.isSome_some, true_iff]
              exact hp ▸ hprover_iff.mpr ⟨a, b, Or.inl hs⟩
            | verified a b =>
              simp only [Option.isSome_some, true_iff]
              exact hp ▸ hprover_iff.mpr ⟨a, b, Or.inr hs⟩
          | committed _ _ =>
            cases hs : sF.andSlots sender idD with
            | idle | aborted =>
              simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_not]
              by_contra hne
              obtain ⟨_, _, h2 | h2⟩ := hprover_iff.mp (hp ▸ hne) <;> rw [hs] at h2 <;> cases h2
            | pending a b =>
              simp only [Option.isSome_some, true_iff]
              exact hp ▸ hprover_iff.mpr ⟨a, b, Or.inl hs⟩
            | verified a b =>
              simp only [Option.isSome_some, true_iff]
              exact hp ▸ hprover_iff.mpr ⟨a, b, Or.inr hs⟩
        exact Bool.eq_iff_iff.mpr (hrec_bits.trans haux_bits.symm)
      · have hnoneS : ((s1.simHCom.bank sender).bits id).isSome = false := by
          cases hb : ((s1.simHCom.bank sender).bits id).isSome with
          | false => rfl
          | true =>
            exfalso
            have hlt' := (h1 sender).simBits_lt id hb
            have hκ0 : κ = 0 := by
              by_contra hne
              exact haux ⟨Nat.pos_of_ne_zero hne, hlt'⟩
            subst hκ0
            simp only [extCap, Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at hlt'
            exact hlt hlt'
        have haux' : ¬ (0 < κ ∧ id < cap κ + 2 * κ * cap κ) := haux
        dsimp only [reconstructBank, reconstructAuxBit]
        simp only [hm, hlt, haux', ↓reduceIte, Option.isSome_none, hnoneS]

private theorem reconstructBank_opened_after_syncUserOpen {cap : ℕ → ℕ} {κ : ℕ}
    {C : Finset (Fin 2)} {sS : ComAndSimState} {sF : HComAndState} {rT : RTable cap κ}
    {sender : Fin 2} (h : SimInv cap κ C (sS, sF)) (ids : List ℕ) :
    let s1 := syncUserOpenPure C (cap κ) sender ids sS sF
    (reconstructBank cap κ C s1 sF rT sender).opened ids = (s1.simHCom.bank sender).opened ids := by
  intro s1
  by_cases hm : sender ∈ C
  · simp [reconstructBank, hm]
  · dsimp only [reconstructBank]
    simp only [hm, ↓reduceIte]
    cases hu : ids.all (· < cap κ) with
    | true =>
      simp only [↓reduceIte]
      exact (syncUserOpenPure_opened_eq (sender := sender) h hu).symm
    | false => simp only [Bool.false_eq_true, ↓reduceIte]

private theorem reconstructReal_proveAnd {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {rT : RTable cap κ} {i : Fin 2}
    {idA idB idD : ℕ} {b : Bool} (h : SimInv cap κ C (sS, sF)) (hi : i ∉ C)
    (hidle : sF.andSlots i idD = .idle) (hb : (sF.hcom.bank i).bits idB = some b)
    (hD : idD < cap κ) (rVec : Fin κ → Bool) :
    let stR := reconstructReal cap κ C (sS, sF) rT
    (stR.1.setProver i idD (.committed idA idB (List.ofFn rVec)),
      { bank := Function.update stR.2.bank i
          (applyCommitAux (stR.2.bank i) (cap κ) κ idD b (List.ofFn rVec) κ) }) =
      reconstructReal cap κ C (sS, sF.setAnd i idD (.pending idA idB))
        (Function.update rT (i, ⟨idD, hD⟩) rVec) := by
  have hpIdle : sS.simProver i idD = .idle := by
    cases hp : sS.simProver i idD with
    | idle => rfl
    | committed a' b' =>
      rcases (h i).honest_prover_match hi idD a' b' (Or.inl hp) with h1 | h1 <;>
        rw [hidle] at h1 <;> cases h1
    | responded a' b' es ts =>
      rcases (h i).honest_prover_match hi idD a' b' (Or.inr ⟨es, ts, hp⟩) with h1 | h1 <;>
        rw [hidle] at h1 <;> cases h1
  have hnone : ∀ r < κ,
      (reconstructBank cap κ C sS sF rT i).bits (andRSlot (cap κ) κ idD r) = none ∧
      (reconstructBank cap κ C sS sF rT i).bits (andUSlot (cap κ) κ idD r) = none := fun r hr => by
    rw [reconstructBank_andRSlot hi hD hr, reconstructBank_andUSlot hi hD hr, hpIdle, hidle]
    exact ⟨rfl, rfl⟩
  have hcapR : (reconstructBank cap κ C sS sF rT i).cap = cap κ + 2 * κ * cap κ := by
    simp [reconstructBank, hi, extCap]
  obtain ⟨h1, h2, h3, h4, h5, hbits⟩ :=
    applyCommitAux_spec (reconstructBank cap κ C sS sF rT i) (cap κ) κ idD b rVec hcapR hD hnone
      κ le_rfl
  dsimp only [reconstructReal, ComAndHybridState.setProver]
  congr 1
  · congr 1
    funext s d
    by_cases es : s = i
    · subst es
      by_cases ed : d = idD
      · subst ed
        simp [reconstructProver, hi, hpIdle, HComAndState.setAnd, hD]
      · simp only [Function.update_self, Function.update_of_ne ed]
        refine reconstructProver_congr rfl (by simp [HComAndState.setAnd, ed]) fun hd' => ?_
        exact (Function.update_of_ne (fun eq => ed (congrArg (fun p => p.2.val) eq)) _ _).symm
    · simp only [Function.update_of_ne es]
      refine reconstructProver_congr rfl (by simp [HComAndState.setAnd, es]) fun hd' => ?_
      exact (Function.update_of_ne (fun eq => es (congrArg Prod.fst eq)) _ _).symm
  · congr 1
    funext s
    by_cases es : s = i
    · subst es
      simp only [Function.update_self]
      refine hcomState_ext
        (h1.trans (by simp [reconstructBank, hi])) ?_
        (h2.trans (by simp [reconstructBank, hi]))
        (h3.trans (by simp [reconstructBank, hi, HComAndState.setAnd]))
        (h4.trans (by simp [reconstructBank, hi]))
        (h5.trans (by simp [reconstructBank, hi, HComAndState.setAnd]))
      funext id
      rw [hbits id]
      by_cases hlt : id < cap κ
      · rw [dite_eq_right (fun ⟨r, _, h⟩ => Nat.not_lt_of_ge (Nat.le_add_right _ _) (h ▸ hlt)),
          dite_eq_right (fun ⟨r, _, h⟩ =>
            Nat.not_lt_of_ge (Nat.le_succ_of_le (Nat.le_add_right _ _)) (h ▸ hlt))]
        simp [reconstructBank, hi, hlt, HComAndState.setAnd]
      · by_cases haux : 0 < κ ∧ id < extCap cap κ
        · obtain ⟨hκ, hhi⟩ := haux
          obtain ⟨hd', hr', hslot⟩ := decode_aux_slot hκ (Nat.le_of_not_lt hlt) hhi
          set d := ((id - cap κ) / 2) / κ
          set r := ((id - cap κ) / 2) % κ
          by_cases ed : d = idD
          · subst ed
            rcases hslot with ⟨hReq, _⟩ | ⟨hUeq, _⟩
            · have hyR : ∃ r' : Fin κ, r'.val < κ ∧ id = andRSlot (cap κ) κ d r'.val :=
                ⟨⟨r, hr'⟩, hr', hReq⟩
              rw [dite_eq_left hyR,
                show hyR.choose = ⟨r, hr'⟩ from
                  Fin.ext (andRSlot_inj hyR.choose.isLt hr' (hyR.choose_spec.2.symm.trans hReq)).2,
                hReq, reconstructBank_andRSlot hi hD hr']
              simp [hpIdle, HComAndState.setAnd]
            · have hnR : ¬ ∃ r' : Fin κ, r'.val < κ ∧ id = andRSlot (cap κ) κ d r'.val :=
                fun ⟨r', _, heq⟩ =>
                  andRSlot_ne_andUSlot (cap κ) κ d r'.val d r (heq.symm.trans hUeq)
              have hyU : ∃ r' : Fin κ, r'.val < κ ∧ id = andUSlot (cap κ) κ d r'.val :=
                ⟨⟨r, hr'⟩, hr', hUeq⟩
              rw [dite_eq_right hnR, dite_eq_left hyU,
                show hyU.choose = ⟨r, hr'⟩ from
                  Fin.ext (andUSlot_inj hyU.choose.isLt hr' (hyU.choose_spec.2.symm.trans hUeq)).2,
                hUeq, reconstructBank_andUSlot hi hD hr']
              simp [hpIdle, HComAndState.setAnd, hb]
          · have hnR : ¬ ∃ r' : Fin κ, r'.val < κ ∧ id = andRSlot (cap κ) κ idD r'.val := by
              rintro ⟨r', _, heq⟩
              rcases hslot with ⟨hReq, _⟩ | ⟨hUeq, _⟩
              · exact ed (andRSlot_inj hr' r'.isLt (hReq.symm.trans heq)).1
              · exact andRSlot_ne_andUSlot (cap κ) κ idD r'.val d r (heq.symm.trans hUeq)
            have hnU : ¬ ∃ r' : Fin κ, r'.val < κ ∧ id = andUSlot (cap κ) κ idD r'.val := by
              rintro ⟨r', _, heq⟩
              rcases hslot with ⟨hReq, _⟩ | ⟨hUeq, _⟩
              · exact andRSlot_ne_andUSlot (cap κ) κ d r idD r'.val (hReq.symm.trans heq)
              · exact ed (andUSlot_inj hr' r'.isLt (hUeq.symm.trans heq)).1
            rw [dite_eq_right hnR, dite_eq_right hnU]
            have hne : (s, (⟨d, hd'⟩ : Fin (cap κ))) ≠ (s, ⟨idD, hD⟩) := fun eq =>
              ed (congrArg (fun p => p.2.val) eq)
            rcases hslot with ⟨hReq, _⟩ | ⟨hUeq, _⟩
            · rw [hReq, reconstructBank_andRSlot hi hd' hr', reconstructBank_andRSlot hi hd' hr']
              simp [HComAndState.setAnd, ed, hne]
            · rw [hUeq, reconstructBank_andUSlot hi hd' hr', reconstructBank_andUSlot hi hd' hr']
              simp [HComAndState.setAnd, ed, hne]
        · have hnR : ¬ ∃ r' : Fin κ, r'.val < κ ∧ id = andRSlot (cap κ) κ idD r'.val :=
            fun ⟨r', _, heq⟩ => haux ⟨Nat.zero_lt_of_lt r'.isLt, heq ▸ andRSlot_lt hD r'.isLt⟩
          have hnU : ¬ ∃ r' : Fin κ, r'.val < κ ∧ id = andUSlot (cap κ) κ idD r'.val :=
            fun ⟨r', _, heq⟩ => haux ⟨Nat.zero_lt_of_lt r'.isLt, heq ▸ andUSlot_lt hD r'.isLt⟩
          have haux' : ¬ (0 < κ ∧ id < cap κ + 2 * κ * cap κ) := haux
          rw [dite_eq_right hnR, dite_eq_right hnU]
          simp [reconstructBank, reconstructAuxBit, hi, hlt, haux']
    · simp only [Function.update_of_ne es]
      dsimp only [reconstructBank]
      by_cases hm : s ∈ C
      · simp [hm]
      · simp [hm, HComAndState.setAnd, es]

private theorem reconstructReal_deliverChallenge {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {rT rT' : RTable cap κ} {sender : Fin 2}
    {idD idA idB : ℕ} {es : List Bool} {a b : Bool}
    (h : SimInv cap κ C (sS, sF)) (hs : sender ∉ C)
    (hp : sS.simProver sender idD = .committed idA idB) (hD : idD < cap κ)
    (ha : (sF.hcom.bank sender).bits idA = some a)
    (hb : (sF.hcom.bank sender).bits idB = some b)
    (hd : (sF.hcom.bank sender).bits idD = some (a && b))
    (hrT : ∀ k ≠ (sender, ⟨idD, hD⟩), rT k = rT' k) :
    let rVec := rT (sender, ⟨idD, hD⟩)
    let tVec : Fin κ → Bool := fun r => rVec r ^^ (es.getD r.val false && a)
    let stR := reconstructReal cap κ C (sS, sF) rT
    let sS' := (sS.setBank sender
      (recordAuxOpen (sS.simHCom.bank sender) (cap κ) κ idD idA idB es (List.ofFn tVec)
        κ)).setProver sender idD (.responded idA idB es (List.ofFn tVec))
    (stR.1.setProver sender idD (.responded idA idB),
      { bank := Function.update stR.2.bank sender
          (applyOpenAux (stR.2.bank sender) (cap κ) κ idD idA idB a (List.ofFn rVec) es κ) }) =
      reconstructReal cap κ C (sS', sF) rT' := by
  intro rVec tVec stR sS'
  have hslot := (h sender).honest_prover_match hs idD idA idB (Or.inl hp)
  have hvalid := (h sender).honest_and_valid hs idD idA idB hslot
  have hA : idA < cap κ := hvalid.1
  have hB : idB < cap κ := hvalid.2.1
  dsimp only at hslot
  have hauxR : ∀ r : Fin κ,
      (reconstructBank cap κ C sS sF rT sender).bits (andRSlot (cap κ) κ idD r.val) =
        some (rVec r) ∧
      (reconstructBank cap κ C sS sF rT sender).bits (andUSlot (cap κ) κ idD r.val) =
        some (rVec r && b) := fun r => by
    rw [reconstructBank_andRSlot hs hD r.isLt, reconstructBank_andUSlot hs hD r.isLt, hp]
    rcases hslot with hs' | hs' <;> simp [hs', hb, rVec]
  obtain ⟨h1, h2, h3, h4, h5, hop⟩ :=
    applyOpenAux_spec (reconstructBank cap κ C sS sF rT sender) (sS.simHCom.bank sender)
      (cap κ) κ idD idA idB a b rVec es
      (by simp [reconstructBank, hs, hA, ha])
      (by simp [reconstructBank, hs, hB, hb])
      (by simp [reconstructBank, hs, hD, hd]) hauxR
      (fun ids => by
        dsimp only [reconstructBank]
        simp only [hs, ↓reduceIte]
        split_ifs <;> rfl)
      κ le_rfl
  obtain ⟨_, _, hcdR, hodR, _, _, _, _⟩ :=
    recordAuxOpen_spec (sS.simHCom.bank sender) (cap κ) κ idD idA idB es (List.ofFn tVec) κ
  dsimp only [reconstructReal, ComAndHybridState.setProver, stR]
  congr 1
  · congr 1
    funext s d
    by_cases es' : s = sender
    · subst es'
      by_cases ed : d = idD
      · subst ed
        simp [reconstructProver, sS', ComAndSimState.setProver, hs]
      · simp only [Function.update_self, Function.update_of_ne ed]
        refine reconstructProver_congr
          (by simp [sS', ComAndSimState.setProver, ComAndSimState.setBank, ed]) rfl fun hd' => ?_
        exact hrT (s, ⟨d, hd'⟩) (fun eq => ed (congrArg (fun p => p.2.val) eq))
    · simp only [Function.update_of_ne es']
      refine reconstructProver_congr
        (by simp [sS', ComAndSimState.setProver, ComAndSimState.setBank, es']) rfl fun hd' => ?_
      exact hrT (s, ⟨d, hd'⟩) (fun eq => es' (congrArg Prod.fst eq))
  · congr 1
    funext s
    by_cases es' : s = sender
    · subst es'
      simp only [Function.update_self]
      refine hcomState_ext (by simpa [reconstructBank, hs] using h1) ?_
        (by simpa [reconstructBank, hs, sS', ComAndSimState.setProver, ComAndSimState.setBank,
          hcdR] using h3)
        ?_ (by simpa [reconstructBank, hs, sS', ComAndSimState.setProver, ComAndSimState.setBank,
          hodR] using h4)
        (by simpa [reconstructBank, hs] using h5)
      · rw [h2]
        funext id
        dsimp only [reconstructBank]
        simp only [hs, ↓reduceIte]
        split_ifs
        · rfl
        · refine reconstructAuxBit_congr fun d r isU => ?_
          dsimp only [reconstructAuxCell, sS', ComAndSimState.setProver, ComAndSimState.setBank]
          by_cases ed : d.val = idD
          · simp only [Function.update_self, ed, hp, ha, hb, Option.getD_some]
            have hgetT : (List.ofFn tVec).getD r.val false = tVec r := by
              simp [List.getD_eq_getElem?_getD, r.isLt]
            have hinv : (tVec r ^^ (es.getD r.val false && a)) = rVec r := by
              dsimp only [tVec]
              cases rVec r <;> cases es.getD r.val false <;> cases a <;> rfl
            have hdEq : d = ⟨idD, hD⟩ := Fin.ext ed
            rw [hgetT, hinv, hdEq]
            rcases hslot with hs' | hs' <;> simp [hs', hb, rVec]
          · simp only [Function.update_self, Function.update_of_ne ed]
            have hne : (s, d) ≠ (s, ⟨idD, hD⟩) := fun eq => ed (congrArg (fun p => p.2.val) eq)
            cases sS.simProver s d.val <;> try rfl
            all_goals
              cases sF.andSlots s d.val <;> try rfl
              all_goals rw [hrT (s, d) hne]
      · funext ids
        rw [hop ids]
        dsimp only [reconstructBank, sS', ComAndSimState.setProver, ComAndSimState.setBank]
        simp only [hs, ↓reduceIte, Function.update_self]
        split_ifs <;> rfl
    · simp only [Function.update_of_ne es']
      dsimp only [reconstructBank]
      by_cases hm : s ∈ C
      · simp [hm, sS', ComAndSimState.setProver, ComAndSimState.setBank, es']
      · have hrEq : (fun d : Fin (cap κ) => rT (s, d)) = (fun d => rT' (s, d)) :=
          _root_.funext fun d => hrT (s, d) (fun eq => es' (congrArg Prod.fst eq))
        simp [hm, sS', ComAndSimState.setProver, ComAndSimState.setBank, es', hrEq]

private theorem hop1_det {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {q : (Fin 2 × HComAndInput) ⊕ RoutedNetQ 2 HComAndInput ComAndFullNetQ}
    {st st' : ComAndSimState × HComAndState} {r : ComAndExecSpec q}
    (hMid : Machine.closeEval (((midMachine cap κ C).handle q).run st) = PMF.pure (r, st'))
    (hReal : ∀ rT : RTable cap κ,
      Machine.closeEval
        (((corruptRouter C (comAndProtocol cap κ C)).handle q).run
          (reconstructReal cap κ C st rT)) =
        PMF.pure (r, reconstructReal cap κ C st' rT)) :
    ((PMF.uniformOfFintype (RTable cap κ)).map (reconstructReal cap κ C st)).bind
        (fun s₁ => Machine.closeEval
          (((corruptRouter C (comAndProtocol cap κ C)).handle q).run s₁)) =
      (Machine.closeEval (((midMachine cap κ C).handle q).run st)).bind
        (fun y => ((PMF.uniformOfFintype (RTable cap κ)).map (reconstructReal cap κ C y.2)).map
          fun s₁ => (y.1, s₁)) := by
  erw [hMid, PMF.pure_bind, PMF.bind_map, PMF.map_comp]
  simp only [Function.comp_def, hReal, PMF.map]
  rfl

private theorem hop1_det_inr {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {nq : RoutedNetQ 2 HComAndInput ComAndFullNetQ}
    {st st' : ComAndSimState × HComAndState} {r : RoutedNetR HComAndOutput ComAndFullNetR}
    (hMid : Machine.closeEval
      (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle (.inr nq)).run st) =
      PMF.pure (r, st'))
    (hReal : ∀ rT : RTable cap κ,
      Machine.closeEval
        (((corruptRouter C (comAndProtocol cap κ C)).handle (.inr nq)).run
          (reconstructReal cap κ C st rT)) =
        PMF.pure (r, reconstructReal cap κ C st' rT)) :
    ((PMF.uniformOfFintype (RTable cap κ)).map (reconstructReal cap κ C st)).bind
        (fun s₁ => Machine.closeEval
          (((corruptRouter C (comAndProtocol cap κ C)).handle (.inr nq)).run s₁)) =
      (Machine.closeEval (((midMachine cap κ C).handle (.inr nq)).run st)).bind
        (fun y => ((PMF.uniformOfFintype (RTable cap κ)).map (reconstructReal cap κ C y.2)).map
          fun s₁ => (y.1, s₁)) :=
  hop1_det hMid hReal

private theorem hop1_honestInput_ideal {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (x : HComAndInput)
    (hne : ∀ a b d, x ≠ .queryAnd a b d) (sS : ComAndSimState) (sF : HComAndState) :
    Machine.closeEval (((midMachine cap κ C).handle (.inl (i, x))).run (sS, sF)) =
      PMF.pure ((sF.stepInput i x).1, (sS, (sF.stepInput i x).2)) := by
  rw [midMachine_handle_inl_of_ne_queryAnd cap κ C i x hne]
  erw [closeEval_execMachine_ideal_inl]
  simp only [hi, ↓reduceIte, fHComAnd, StateT.run, ProbComp.eval_pure, PMF.pure_map]
  rfl

private theorem hop1_det_honestInput {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (x : HComAndInput)
    (hne : ∀ a b d, x ≠ .queryAnd a b d) {sS : ComAndSimState} {sF : HComAndState}
    (hReal : ∀ rT : RTable cap κ,
      Machine.closeEval
        (((corruptRouter C (comAndProtocol cap κ C)).handle (.inl (i, x))).run
          (reconstructReal cap κ C (sS, sF) rT)) =
        PMF.pure ((sF.stepInput i x).1,
          reconstructReal cap κ C (sS, (sF.stepInput i x).2) rT)) :
    ((PMF.uniformOfFintype (RTable cap κ)).map (reconstructReal cap κ C (sS, sF))).bind
        (fun s₁ => Machine.closeEval
          (((corruptRouter C (comAndProtocol cap κ C)).handle (.inl (i, x))).run s₁)) =
      (Machine.closeEval (((midMachine cap κ C).handle (.inl (i, x))).run (sS, sF))).bind
        (fun y => ((PMF.uniformOfFintype (RTable cap κ)).map (reconstructReal cap κ C y.2)).map
          fun s₁ => (y.1, s₁)) :=
  hop1_det (hop1_honestInput_ideal (cap := cap) (κ := κ) hi x hne sS sF) hReal

private theorem syncProofPure_simProver_idle_imp {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {idD : ℕ}
    (h : SimInv cap κ C (sS, sF)) (hs : sender ∉ C)
    (hp : (syncProofPure C (cap κ) κ sender idD sS sF).simProver sender idD = .idle) :
    sF.andSlots sender idD = .idle := by
  cases hslot : sF.andSlots sender idD with
  | idle => rfl
  | aborted => exact ((h sender).honest_and_no_abort hs idD hslot).elim
  | pending a b | verified a b =>
    have hD : idD < cap κ := ((h sender).honest_and_valid hs idD a b (by simp [hslot])).2.2.1
    dsimp only [syncProofPure] at hp
    by_cases h0 : sS.simProver sender idD = .idle
    · simp [hs, h0, hD, hslot, ComAndSimState.setProver] at hp
    · simp [hs, h0, hD] at hp

private theorem simInv_aborted_eq {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} (h : SimInv cap κ C (sS, sF)) (s : Fin 2) :
    (sS.simHCom.bank s).aborted = (sF.hcom.bank s).aborted :=
  (h s).aborted_eq

private theorem simInv_comDel_user {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} (h : SimInv cap κ C (sS, sF))
    (s : Fin 2) {id : ℕ} (hid : id < cap κ) :
    (sS.simHCom.bank s).comDelivered id = (sF.hcom.bank s).comDelivered id :=
  (h s).comDel_user id hid

private theorem simInv_openDel_user {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} (h : SimInv cap κ C (sS, sF))
    (s : Fin 2) {ids : List ℕ} (hu : ids.all (· < cap κ) = true) :
    (sS.simHCom.bank s).openDelivered ids = (sF.hcom.bank s).openDelivered ids :=
  (h s).openDel_user ids hu

private theorem simInv_corrupt_opened {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} (h : SimInv cap κ C (sS, sF))
    {s : Fin 2} (hm : s ∈ C) {ids : List ℕ} (hu : ids.all (· < cap κ) = true) :
    (sS.simHCom.bank s).opened ids = (sF.hcom.bank s).opened ids :=
  (h s).corrupt_opened hm ids hu

private theorem reconstructBank_aborted {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} (h : SimInv cap κ C (sS, sF))
    (rT : RTable cap κ) (s : Fin 2) :
    (reconstructBank cap κ C sS sF rT s).aborted = (sF.hcom.bank s).aborted := by
  dsimp only [reconstructBank]
  by_cases hm : s ∈ C <;> simp [hm, simInv_aborted_eq h s]

private theorem reconstructBank_aborted_sim {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} (h : SimInv cap κ C (sS, sF))
    (rT : RTable cap κ) (s : Fin 2) :
    (reconstructBank cap κ C sS sF rT s).aborted = (sS.simHCom.bank s).aborted :=
  (reconstructBank_aborted h rT s).trans (h s).aborted_eq.symm

private theorem reconstructBank_stepReceiver_sentinel {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} (h : SimInv cap κ C (sS, sF))
    (rT : RTable cap κ) (s : Fin 2) :
    (HComState.stepReceiver (.queryCommit (extCap cap κ))
      (reconstructBank cap κ C sS sF rT s)).1 =
      if (sF.hcom.bank s).aborted then some .aborted else none := by
  have hcd : (sS.simHCom.bank s).comDelivered (extCap cap κ) = false := by
    cases hc : (sS.simHCom.bank s).comDelivered (extCap cap κ) with
    | false => rfl
    | true => exact (Nat.lt_irrefl _ ((h s).simBits_lt _ ((h s).comDel_bits _ hc))).elim
  have hcdR : (reconstructBank cap κ C sS sF rT s).comDelivered (extCap cap κ) = false := by
    by_cases hm : s ∈ C <;> simp [reconstructBank, hm, hcd]
  simp only [HComState.stepReceiver, hcdR, reconstructBank_aborted h rT s]
  cases (sF.hcom.bank s).aborted <;> rfl

private theorem reconstructBank_sentinel {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} (h : SimInv cap κ C (sS, sF))
    (rT : RTable cap κ) (s : Fin 2) :
    (HComState.stepReceiver (.queryCommit (extCap cap κ))
      (reconstructBank cap κ C sS sF rT s)).1 =
      if (reconstructBank cap κ C sS sF rT s).aborted then some .aborted else none :=
  (reconstructBank_stepReceiver_sentinel h rT s).trans (by rw [← reconstructBank_aborted h rT s])

private theorem ideal_allCommitted_imp_all_lt {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} (h : SimInv cap κ C (sS, sF))
    (s : Fin 2) {ids : List ℕ} (hall : (sF.hcom.bank s).allCommitted ids = true) :
    ids.all (· < cap κ) = true :=
  List.all_eq_true.mpr fun j hj =>
    decide_eq_true ((h s).idealBits_lt j (List.all_eq_true.mp hall j hj))

private theorem reconstructProver_ann_eq {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} (h : SimInv cap κ C (sS, sF))
    (rT : RTable cap κ) (sender : Fin 2) (idD : ℕ) (hs : sender ∉ C) :
    (reconstructProver cap κ C (syncProofPure C (cap κ) κ sender idD sS sF) sF rT
        sender idD).ann? =
      ((syncProofPure C (cap κ) κ sender idD sS sF).simProver sender idD).ann? := by
  have h1 := simInv_syncProof (sender := sender) (idD := idD) h
  dsimp only [reconstructProver]
  simp only [hs, ↓reduceIte]
  cases hp : (syncProofPure C (cap κ) κ sender idD sS sF).simProver sender idD with
  | responded _ _ _ _ => rfl
  | committed a b =>
    have hslot := (h1 sender).honest_prover_match hs idD a b (Or.inl hp)
    have hD := ((h1 sender).honest_and_valid hs idD a b hslot).2.2.1
    dsimp only at hslot
    rcases hslot with hslot | hslot <;>
      simp [hslot, hD, ProverProofState.ann?, SimProverState.ann?]
  | idle =>
    simp [syncProofPure_simProver_idle_imp h hs hp, ProverProofState.ann?, SimProverState.ann?]

private theorem reconstructReal_update_rT_of_responded {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {rT : RTable cap κ} {sender : Fin 2}
    {idD idA idB : ℕ} {es tBits : List Bool} (hD : idD < cap κ)
    (hresp : sS.simProver sender idD = .responded idA idB es tBits) (v : Fin κ → Bool) :
    reconstructReal cap κ C (sS, sF) (Function.update rT (sender, ⟨idD, hD⟩) v) =
      reconstructReal cap κ C (sS, sF) rT := by
  dsimp only [reconstructReal]
  congr 1
  · congr 1
    funext s d
    by_cases e : (s, d) = (sender, idD)
    · rcases Prod.mk.inj e with ⟨rfl, rfl⟩
      dsimp only [reconstructProver]
      by_cases hm : s ∈ C <;> simp [hm, hresp]
    · refine reconstructProver_congr rfl rfl fun hd => ?_
      have hne : (s, (⟨d, hd⟩ : Fin (cap κ))) ≠ (sender, ⟨idD, hD⟩) := fun eq =>
        e (Prod.ext (congrArg (Prod.fst : Fin 2 × Fin (cap κ) → Fin 2) eq)
          (congrArg (fun p : Fin 2 × Fin (cap κ) => p.2.val) eq))
      exact Function.update_of_ne hne v rT
  · congr 1
    funext s
    dsimp only [reconstructBank]
    by_cases hm : s ∈ C
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      refine hcomState_ext rfl ?_ rfl rfl rfl rfl
      funext id
      dsimp only
      split_ifs
      · rfl
      · refine reconstructAuxBit_congr fun d r isU => ?_
        dsimp only [reconstructAuxCell]
        by_cases e : (s, d) = (sender, ⟨idD, hD⟩)
        · rcases Prod.mk.inj e with ⟨rfl, rfl⟩
          simp [hresp]
        · rw [Function.update_of_ne e]

private theorem reconstructReal_honest_bank {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {rT : RTable cap κ} {i : Fin 2}
    {sρ' : ComAndHybridState} {bR bF' : HComState}
    (hpb : ∀ s j, sρ'.proverBits s j =
      if s ∈ C then none else (Function.update sF.hcom.bank i bF' s).bits j)
    (hpr : sρ'.proverProof = reconstructProver cap κ C sS sF rT)
    (hver : sρ'.verifierProof = sS.simVerifier)
    (hb : bR = reconstructBank cap κ C sS
      { sF with hcom := { bank := Function.update sF.hcom.bank i bF' } } rT i) :
    (sρ', { bank := Function.update (reconstructBank cap κ C sS sF rT) i bR }) =
      reconstructReal cap κ C
        (sS, { sF with hcom := { bank := Function.update sF.hcom.bank i bF' } }) rT := by
  dsimp only [reconstructReal]
  congr 1
  · cases sρ'
    simp only at hpb hpr hver
    subst hpr hver
    congr 1
    funext s j
    exact hpb s j
  · congr 1
    funext s
    by_cases es : s = i
    · subst es
      simpa only [Function.update_self] using hb
    · rw [Function.update_of_ne es]
      dsimp only [reconstructBank]
      by_cases hm : s ∈ C <;> simp [hm, es]


private theorem reconstructReal_corrupt_hcomInput {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF sF' : HComAndState} {rT : RTable cap κ} {i : Fin 2} (hi : i ∈ C)
    (b' : HComState)
    (hother : ∀ s ≠ i, (sF'.hcom.bank s) = (sF.hcom.bank s))
    (hand : sF'.andSlots = sF.andSlots) :
    ((reconstructReal cap κ C (sS, sF) rT).1,
      { bank := Function.update (reconstructReal cap κ C (sS, sF) rT).2.bank i b' }) =
      reconstructReal cap κ C
        ({ sS with simHCom := { bank := Function.update sS.simHCom.bank i b' } }, sF') rT := by
  dsimp only [reconstructReal]
  congr 1
  · congr 1
    · funext s j
      by_cases hm : s ∈ C
      · simp [hm]
      · have hne : s ≠ i := fun e => hm (e ▸ hi)
        simp [hm, hother s hne]
    · funext s d
      dsimp only [reconstructProver]
      by_cases hm : s ∈ C
      · simp [hm]
      · simp [hm, hand]
  · congr 1
    funext s
    by_cases es : s = i
    · subst es
      simp [reconstructBank, hi]
    · simp only [Function.update_of_ne es]
      dsimp only [reconstructBank]
      by_cases hm : s ∈ C
      · simp [hm, es]
      · simp [hm, es, hother s es, hand]

private theorem reconstructReal_of_hcom_delivery {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF sF' : HComAndState} {rT : RTable cap κ} {sender : Fin 2}
    {bR bS' : HComState}
    (hbits : ∀ s, (sF'.hcom.bank s).bits = (sF.hcom.bank s).bits)
    (hopened : ∀ s, (sF'.hcom.bank s).opened = (sF.hcom.bank s).opened)
    (hab : ∀ s, (sF'.hcom.bank s).aborted = (sF.hcom.bank s).aborted)
    (hand : sF'.andSlots = sF.andSlots)
    (hC : sender ∈ C → bR = bS')
    (hH : sender ∉ C →
      bR.cap = extCap cap κ ∧
      bR.bits = (reconstructBank cap κ C sS sF rT sender).bits ∧
      bR.comDelivered = bS'.comDelivered ∧
      bR.opened = (fun ids => if ids.all (· < cap κ) then (sF.hcom.bank sender).opened ids
        else bS'.opened ids) ∧
      bR.openDelivered = bS'.openDelivered ∧
      bR.aborted = (sF.hcom.bank sender).aborted) :
    ((reconstructReal cap κ C (sS, sF) rT).1,
      { bank := Function.update (reconstructReal cap κ C (sS, sF) rT).2.bank sender bR }) =
      reconstructReal cap κ C
        ({ sS with simHCom := { bank := Function.update sS.simHCom.bank sender bS' } },
          sF') rT := by
  dsimp only [reconstructReal]
  congr 1
  · congr 1
    · funext s j
      simp [hbits]
    · funext s d
      dsimp only [reconstructProver]
      simp [hand]
  · congr 1
    funext s
    by_cases es : s = sender
    · subst es
      simp only [Function.update_self]
      by_cases hm : s ∈ C
      · simpa [reconstructBank, hm] using hC hm
      · obtain ⟨hc, hbi, hcd, hop, hod, hab'⟩ := hH hm
        dsimp only [reconstructBank]
        simp only [hm, ↓reduceIte, Function.update_self]
        refine hcomState_ext hc ?_ hcd ?_ hod (hab'.trans (hab s).symm)
        · rw [hbi]
          dsimp only [reconstructBank]
          simp [hm, hbits, hand]
        · rw [hop]
          funext ids
          simp [hopened]
    · simp only [Function.update_of_ne es]
      dsimp only [reconstructBank]
      by_cases hm : s ∈ C
      · simp [hm, es]
      · simp [hm, es, hbits, hopened, hab, hand]

private theorem reconstructReal_hcom_delivery_ite {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF sF' : HComAndState} {rT : RTable cap κ} {sender : Fin 2}
    (hFb : ∀ s, (sF'.hcom.bank s).bits = (sF.hcom.bank s).bits)
    (hFo : ∀ s, (sF'.hcom.bank s).opened = (sF.hcom.bank s).opened)
    (hFa : ∀ s, (sF'.hcom.bank s).aborted = (sF.hcom.bank s).aborted)
    (hFand : sF'.andSlots = sF.andSlots)
    (cond : Bool) (f : HComState → HComState)
    (hf_cap : ∀ b, (f b).cap = b.cap) (hf_bits : ∀ b, (f b).bits = b.bits)
    (hf_op : ∀ b, (f b).opened = b.opened) (hf_ab : ∀ b, (f b).aborted = b.aborted)
    (hf_cd : ∀ b₁ b₂, b₁.comDelivered = b₂.comDelivered → (f b₁).comDelivered = (f b₂).comDelivered)
    (hf_od : ∀ b₁ b₂, b₁.openDelivered = b₂.openDelivered →
      (f b₁).openDelivered = (f b₂).openDelivered) :
    ((reconstructReal cap κ C (sS, sF) rT).1,
      { bank := Function.update (reconstructReal cap κ C (sS, sF) rT).2.bank sender
          (if cond = true then f ((reconstructReal cap κ C (sS, sF) rT).2.bank sender)
            else (reconstructReal cap κ C (sS, sF) rT).2.bank sender) }) =
      reconstructReal cap κ C
        ({ sS with
          simHCom := {
            bank := Function.update sS.simHCom.bank sender
              (if cond = true then f (sS.simHCom.bank sender) else sS.simHCom.bank sender) } },
          sF') rT :=
  reconstructReal_of_hcom_delivery hFb hFo hFa hFand
    (fun hm => by simp [reconstructReal, reconstructBank, hm])
    (fun hm => ⟨by cases cond <;> simp [hf_cap, reconstructReal, reconstructBank, hm],
      by cases cond <;> simp [hf_bits, reconstructReal],
      by
        cases cond
        · simp [reconstructReal, reconstructBank, hm]
        · exact hf_cd _ _ (by simp [reconstructReal, reconstructBank, hm]),
      by cases cond <;> simp [hf_op, reconstructReal, reconstructBank, hm],
      by
        cases cond
        · simp [reconstructReal, reconstructBank, hm]
        · exact hf_od _ _ (by simp [reconstructReal, reconstructBank, hm]),
      by cases cond <;> simp [hf_ab, reconstructReal, reconstructBank, hm]⟩)

private theorem stepBackdoor_deliver_unchanged (sF : HComAndState) (sender : Fin 2)
    (bq : HComBackdoor) (hnoab : bq ≠ .abort) :
    (∀ s, ((sF.stepBackdoor (.hcom ⟨sender, bq⟩)).2.hcom.bank s).bits = (sF.hcom.bank s).bits) ∧
    (∀ s, ((sF.stepBackdoor (.hcom ⟨sender, bq⟩)).2.hcom.bank s).opened =
      (sF.hcom.bank s).opened) ∧
    (∀ s, ((sF.stepBackdoor (.hcom ⟨sender, bq⟩)).2.hcom.bank s).aborted =
      (sF.hcom.bank s).aborted) ∧
    (sF.stepBackdoor (.hcom ⟨sender, bq⟩)).2.andSlots = sF.andSlots := by
  cases bq with
  | abort => exact (hnoab rfl).elim
  | queryCommit _ | queryOpen _ =>
    refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, rfl⟩ <;>
    · dsimp only [HComAndState.stepBackdoor, HCom2State.stepBackdoor]
      by_cases e : s = sender
      · subst e
        simp [HComState.stepBackdoor]
      · simp [e]
  | deliverCommit _ | deliverOpen _ =>
    refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, rfl⟩ <;>
    · dsimp only [HComAndState.stepBackdoor, HCom2State.stepBackdoor]
      by_cases e : s = sender
      · subst e
        simp only [Function.update_self, HComState.stepBackdoor]
        split_ifs <;> rfl
      · simp [e]

private theorem stepBackdoor_deliver_unchanged_ite (sF : HComAndState) (sender : Fin 2)
    (bq : HComBackdoor) (hnoab : bq ≠ .abort) (p : Prop) [Decidable p] :
    let sF' := if p then (sF.stepBackdoor (.hcom ⟨sender, bq⟩)).2 else sF
    (∀ s, (sF'.hcom.bank s).bits = (sF.hcom.bank s).bits) ∧
    (∀ s, (sF'.hcom.bank s).opened = (sF.hcom.bank s).opened) ∧
    (∀ s, (sF'.hcom.bank s).aborted = (sF.hcom.bank s).aborted) ∧
    sF'.andSlots = sF.andSlots := by
  obtain ⟨hb, ho, ha, hand⟩ := stepBackdoor_deliver_unchanged sF sender bq hnoab
  by_cases hp : p <;> exact ⟨fun _ => by simp [hp, hb], fun _ => by simp [hp, ho],
    fun _ => by simp [hp, ha], by simp [hp, hand]⟩

private theorem hop1_subNet_delivery_branch {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS s1 : ComAndSimState} {sF : HComAndState} {sender : Fin 2}
    {bq : HComBackdoor} (hnoab : bq ≠ .abort) {p : Prop} [Decidable p]
    (hMid : Machine.closeEval (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle
        (.inr (.inr (.inr (.inr ⟨sender, bq⟩))))).run (sS, sF)) =
      PMF.pure (.inr (.inr (.inr (HCom2State.stepBackdoor ⟨sender, bq⟩ s1.simHCom).1)),
        ({ s1 with simHCom := (HCom2State.stepBackdoor ⟨sender, bq⟩ s1.simHCom).2 },
          if p then (sF.stepBackdoor (.hcom ⟨sender, bq⟩)).2 else sF)))
    (hsyncR : ∀ rT, reconstructReal cap κ C (s1, sF) rT = reconstructReal cap κ C (sS, sF) rT)
    (h1 : SimInv cap κ C (s1, sF))
    (cond : HComState → Bool) (f : HComState → HComState)
    (hstep : ∀ b, b.stepBackdoor bq =
      if !b.aborted && cond b then (none, f b) else (none, b))
    (hcondEq : ∀ rT, cond ((reconstructReal cap κ C (s1, sF) rT).2.bank sender) =
      cond (s1.simHCom.bank sender))
    (hf_cap : ∀ b, (f b).cap = b.cap) (hf_bits : ∀ b, (f b).bits = b.bits)
    (hf_op : ∀ b, (f b).opened = b.opened) (hf_ab : ∀ b, (f b).aborted = b.aborted)
    (hf_cd : ∀ b₁ b₂, b₁.comDelivered = b₂.comDelivered → (f b₁).comDelivered = (f b₂).comDelivered)
    (hf_od : ∀ b₁ b₂, b₁.openDelivered = b₂.openDelivered →
      (f b₁).openDelivered = (f b₂).openDelivered) :
    ((PMF.uniformOfFintype (RTable cap κ)).map (reconstructReal cap κ C (sS, sF))).bind
        (fun s₁ => Machine.closeEval
          (((corruptRouter C (comAndProtocol cap κ C)).handle
            (.inr (.inr (.inr (.inr ⟨sender, bq⟩))))).run s₁)) =
      (Machine.closeEval
        (((midMachine cap κ C).handle (.inr (.inr (.inr (.inr ⟨sender, bq⟩))))).run (sS, sF))).bind
        fun y => ((PMF.uniformOfFintype (RTable cap κ)).map (reconstructReal cap κ C y.2)).map
          fun s₁ => (y.1, s₁) := by
  refine hop1_det_inr hMid fun rT => ?_
  rw [closeEval_comAndProtocol_subNet, routedPure_inr, ← hsyncR rT]
  have habEq : ((reconstructReal cap κ C (s1, sF) rT).2.bank sender).aborted =
      (s1.simHCom.bank sender).aborted :=
    (reconstructBank_aborted h1 rT sender).trans (simInv_aborted_eq h1 sender).symm
  obtain ⟨hsF_bits, hsF_op, hsF_ab, hsF_and⟩ :=
    stepBackdoor_deliver_unchanged_ite sF sender bq hnoab p
  dsimp only [HCom2State.stepBackdoor]
  rw [hstep, hstep]
  have hgc : (!((reconstructReal cap κ C (s1, sF) rT).2.bank sender).aborted &&
      cond ((reconstructReal cap κ C (s1, sF) rT).2.bank sender)) =
      (!(s1.simHCom.bank sender).aborted && cond (s1.simHCom.bank sender)) := by
    rw [habEq, hcondEq rT]
  rw [hgc]
  simp only [apply_ite Prod.fst, apply_ite Prod.snd, ite_self]
  refine congrArg PMF.pure (congrArg (Prod.mk _) ?_)
  exact reconstructReal_hcom_delivery_ite (sS := s1) hsF_bits hsF_op hsF_ab hsF_and
    (!(s1.simHCom.bank sender).aborted && cond (s1.simHCom.bank sender)) f
    hf_cap hf_bits hf_op hf_ab hf_cd hf_od



private theorem hop1_step_honestInput {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (x : HComAndInput) {sS : ComAndSimState} {sF : HComAndState}
    (h : SimInv cap κ C (sS, sF)) :
    ((PMF.uniformOfFintype (RTable cap κ)).map (reconstructReal cap κ C (sS, sF))).bind
        (fun s₁ => Machine.closeEval
          (((corruptRouter C (comAndProtocol cap κ C)).handle (.inl (i, x))).run s₁)) =
      (Machine.closeEval (((midMachine cap κ C).handle (.inl (i, x))).run (sS, sF))).bind
        (fun y => ((PMF.uniformOfFintype (RTable cap κ)).map (reconstructReal cap κ C y.2)).map
          fun s₁ => (y.1, s₁)) := by
  have hsent := fun rT s => reconstructBank_stepReceiver_sentinel h rT s
  cases x with
  | commit id b =>
    refine hop1_det_honestInput hi _ (by simp) fun rT =>
      (closeEval_real_commit hi id b _ _).trans ?_
    have hcapF : (sF.hcom.bank i).cap = cap κ := (h i).idealCap
    dsimp only [reconstructReal, HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender]
    simp only [hi, ↓reduceIte, hcapF]
    by_cases hlt : id < cap κ
    · cases hn : ((sF.hcom.bank i).bits id).isNone with
      | false =>
        simp only [hlt, decide_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
          Function.update_eq_self]
        rfl
      | true =>
        simp only [hlt,
          show id < extCap cap κ from Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _),
          show (reconstructBank cap κ C sS sF rT i).cap = extCap cap κ by
            simp [reconstructBank, hi],
          show ((reconstructBank cap κ C sS sF rT i).bits id).isNone = true by
            simp [reconstructBank, hi, hlt, hn], decide_true, Bool.true_and, ↓reduceIte]
        refine congrArg PMF.pure (congrArg (Prod.mk none) (reconstructReal_honest_bank
          (fun s j => by
            by_cases es : s = i <;> by_cases ej : j = id <;>
              simp [ComAndHybridState.setBit, es, ej, hi]) rfl rfl ?_))
        simp only [reconstructBank, hi, ↓reduceIte, Function.update_self]
        refine hcomState_ext rfl ?_ rfl rfl rfl rfl
        funext j
        dsimp only
        by_cases ej : j = id
        · simp [ej, hlt]
        · rw [Function.update_of_ne ej]
          by_cases h1 : j < cap κ
          · simp [h1, ej]
          · simp only [h1, ↓reduceIte]
            refine reconstructAuxBit_congr fun d r isU => ?_
            have hne_upd : ∀ k v, (sF.hcom.bank i).bits k = some v →
                Function.update (sF.hcom.bank i).bits id (some b) k = some v := fun k v hk => by
              rw [Function.update_of_ne (fun (eq : k = id) => Option.some_ne_none v
                ((eq ▸ hk).symm.trans (Option.isNone_iff_eq_none.mp hn))), hk]
            dsimp only [reconstructAuxCell]
            cases hp : sS.simProver i d.val with
            | responded idA idB es' tBits =>
              have hvl := (h i).honest_and_valid hi d.val idA idB
                ((h i).honest_prover_match hi d.val idA idB (Or.inr ⟨es', tBits, hp⟩))
              obtain ⟨_, _, ha, hb, _⟩ :=
                exists_bits_of_bankAndHolds (bits := (sF.hcom.bank i).bits) hvl.2.2.2
              simp [ha, hb, hne_upd idA _ ha, hne_upd idB _ hb]
            | idle | committed _ _ =>
              cases hs' : sF.andSlots i d.val with
              | idle | aborted => rfl
              | pending idA idB | verified idA idB =>
                have hvl := (h i).honest_and_valid hi d.val idA idB (by simp [hs'])
                obtain ⟨_, _, _, hb, _⟩ :=
                  exists_bits_of_bankAndHolds (bits := (sF.hcom.bank i).bits) hvl.2.2.2
                simp [hb, hne_upd idB _ hb]
    · simp only [hlt, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Function.update_eq_self]
      rfl
  | openLin ids =>
    refine hop1_det_honestInput hi _ (by simp) fun rT =>
      (closeEval_real_openLin hi ids _ _).trans ?_
    dsimp only [reconstructReal, HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender]
    cases hu : ids.all (· < cap κ) with
    | false =>
      have hallF : (sF.hcom.bank i).allCommitted ids = false :=
        Bool.eq_false_iff.mpr fun hall => by simpa [hu] using ideal_allCommitted_imp_all_lt h i hall
      simp only [hallF, Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]
      rfl
    | true =>
      have hbi : ∀ j ∈ ids, (reconstructBank cap κ C sS sF rT i).bits j =
          (sF.hcom.bank i).bits j := fun j hj => by
        simp [reconstructBank, hi, of_decide_eq_true (List.all_eq_true.mp hu j hj)]
      have hallEq : (reconstructBank cap κ C sS sF rT i).allCommitted ids =
          (sF.hcom.bank i).allCommitted ids :=
        allCommitted_congr fun j hj => congrArg Option.isSome (hbi j hj)
      simp only [↓reduceIte, hallEq, xorBits_congr hbi]
      cases hall : (sF.hcom.bank i).allCommitted ids with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]
        rfl
      | true =>
        simp only [↓reduceIte]
        refine congrArg PMF.pure (congrArg (Prod.mk none) (reconstructReal_honest_bank
          (fun s j => by by_cases es : s = i <;> simp [es, hi]) rfl rfl ?_))
        simp only [reconstructBank, hi, ↓reduceIte, Function.update_self]
        refine hcomState_ext rfl rfl rfl ?_ rfl rfl
        funext l
        dsimp only
        by_cases el : l = ids
        · simp [el, hu]
        · rw [Function.update_of_ne el]
          split_ifs <;> simp [el]
  | queryCommit id =>
    refine hop1_det_honestInput hi _ (by simp) fun rT =>
      (closeEval_real_queryCommit hi id _ _).trans ?_
    dsimp only [reconstructReal, HComAndState.stepInput, HCom2State.stepInput]
    by_cases hlt : id < cap κ
    · have hcd : (reconstructBank cap κ C sS sF rT (1 - i)).comDelivered id =
          (sF.hcom.bank (1 - i)).comDelivered id := by
        by_cases hm : (1 - i) ∈ C <;> simp [reconstructBank, hm, simInv_comDel_user h (1 - i) hlt]
      simp only [hlt, ↓reduceIte, HComState.stepReceiver, hcd, reconstructBank_aborted h rT (1 - i)]
      rfl
    · have hcdF : (sF.hcom.bank (1 - i)).comDelivered id = false :=
        Bool.eq_false_iff.mpr fun hc =>
          hlt ((h (1 - i)).idealBits_lt id ((h (1 - i)).idealComDel_bits id hc))
      simp only [hlt, ↓reduceIte]
      rw [hsent rT (1 - i)]
      simp only [HComState.stepReceiver, hcdF]
      cases (sF.hcom.bank (1 - i)).aborted <;> rfl
  | queryOpen ids =>
    refine hop1_det_honestInput hi _ (by simp) fun rT =>
      (closeEval_real_queryOpen hi ids _ _).trans ?_
    dsimp only [reconstructReal, HComAndState.stepInput, HCom2State.stepInput]
    cases hu : ids.all (· < cap κ) with
    | true =>
      have hod : (reconstructBank cap κ C sS sF rT (1 - i)).openDelivered ids =
          (sF.hcom.bank (1 - i)).openDelivered ids := by
        by_cases hm : (1 - i) ∈ C <;> simp [reconstructBank, hm, simInv_openDel_user h (1 - i) hu]
      have hop : (reconstructBank cap κ C sS sF rT (1 - i)).opened ids =
          (sF.hcom.bank (1 - i)).opened ids := by
        by_cases hm : (1 - i) ∈ C
        · simp [reconstructBank, hm, simInv_corrupt_opened h hm hu]
        · simp only [reconstructBank, hm, ↓reduceIte, hu]
      simp only [↓reduceIte, HComState.stepReceiver, hod, reconstructBank_aborted h rT (1 - i), hop]
      rfl
    | false =>
      have hodF : (sF.hcom.bank (1 - i)).openDelivered ids = false :=
        Bool.eq_false_iff.mpr fun ho => by
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((h (1 - i)).idealOpenDel_opened ids ho)
          simpa [hu] using ideal_allCommitted_imp_all_lt h (1 - i)
            ((h (1 - i)).idealOpened_xor ids v hv).1
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hsent rT (1 - i)]
      simp only [HComState.stepReceiver, hodF]
      cases (sF.hcom.bank (1 - i)).aborted <;> rfl
  | queryAnd idA idB idD =>
    refine hop1_det (st' := (sS, sF))
      (by
        simp only [midMachine, hi, ↓reduceIte, StateT.run, Machine.closeEval_pure]
        rfl)
      fun rT => (closeEval_real_queryAnd hi idA idB idD _ _).trans ?_
    dsimp only [reconstructReal, HCom2State.stepInput]
    rw [hsent rT (1 - i)]
    cases sS.simVerifier (1 - i) idD with
    | verified a' b' =>
      dsimp only
      split_ifs <;> cases (sF.hcom.bank (1 - i)).aborted <;> rfl
    | aborted => rfl
    | idle | challenged _ _ _ => cases (sF.hcom.bank (1 - i)).aborted <;> rfl
  | proveAnd idA idB idD =>
    have hMid := hop1_honestInput_ideal (cap := cap) (κ := κ) hi (.proveAnd idA idB idD)
      (by simp) sS sF
    have hidle_iff : ∀ rT,
        reconstructProver cap κ C sS sF rT i idD = .idle ↔ sF.andSlots i idD = .idle := fun rT => by
      simp only [reconstructProver, hi, ↓reduceIte]
      cases hp : sS.simProver i idD with
      | responded a' b' es' ts' =>
        rcases (h i).honest_prover_match hi idD a' b' (Or.inr ⟨es', ts', hp⟩) with hs | hs <;>
          · dsimp only at hs
            simp [hs]
      | idle | committed a' b' =>
        cases hs : sF.andSlots i idD with
        | idle => simp
        | aborted => exact ((h i).honest_and_no_abort hi idD hs).elim
        | pending a'' b'' => simp [((h i).honest_and_valid hi idD a'' b'' (Or.inl hs)).2.2.1]
        | verified a'' b'' => simp [((h i).honest_and_valid hi idD a'' b'' (Or.inr hs)).2.2.1]
    by_cases hgo : sF.andSlots i idD = .idle ∧ sF.andHolds i idA idB idD = true
    · obtain ⟨hidle, hholds⟩ := hgo
      obtain ⟨a, b, ha, hb, hd⟩ := exists_bits_of_bankAndHolds hholds
      have hD : idD < cap κ := (h i).idealBits_lt idD (by simp [hd])
      erw [show Machine.closeEval (((midMachine cap κ C).handle
          (.inl (i, .proveAnd idA idB idD))).run (sS, sF)) =
          PMF.pure (none, (sS, sF.setAnd i idD (.pending idA idB))) by
        simpa [HComAndState.stepInput, HComAndState.andHolds, hidle, ha, hb, hd] using hMid,
        PMF.pure_bind, PMF.bind_map, PMF.map_comp]
      have hReal : ∀ rT : RTable cap κ,
          Machine.closeEval (((corruptRouter C (comAndProtocol cap κ C)).handle
            (.inl (i, .proveAnd idA idB idD))).run (reconstructReal cap κ C (sS, sF) rT)) =
          (PMF.uniformOfFintype (Fin κ → Bool)).map fun rVec => (none,
            reconstructReal cap κ C (sS, sF.setAnd i idD (.pending idA idB))
              (Function.update rT (i, ⟨idD, hD⟩) rVec)) := fun rT =>
        (closeEval_real_proveAnd_go (idA := idA) (idB := idB) (idD := idD) (a := a) (b := b) hi
          ((hidle_iff rT).mpr hidle) (by simp [hi, ha]) (by simp [hi, hb])
          (by simp [hi, hd])).trans (congrArg (fun f => (PMF.uniformOfFintype (Fin κ → Bool)).map f)
            (_root_.funext fun rVec =>
              congrArg (Prod.mk none) (reconstructReal_proveAnd h hi hidle hb hD rVec)))
      simp only [Function.comp_def, hReal, PMF.map]
      erw [Probability.PMF.bind_uniformOfFintype_update (i := (i, ⟨idD, hD⟩))
        (F := fun rT : RTable cap κ => PMF.pure ((none : Option HComAndOutput),
          reconstructReal cap κ C (sS, sF.setAnd i idD (.pending idA idB)) rT))]
      pmf_swap
    · refine hop1_det (r := none) (st' := (sS, sF)) ?_ fun rT =>
        closeEval_real_proveAnd_noop hi fun ⟨h1, h2⟩ => hgo ⟨(hidle_iff rT).mp h1, by
          dsimp only [reconstructReal, HComAndState.andHolds, bankAndHolds] at h2 ⊢
          simp only [hi, ↓reduceIte] at h2
          exact h2⟩
      simpa [HComAndState.stepInput, Bool.eq_false_iff.mpr fun hc =>
        hgo ⟨of_decide_eq_true ((Bool.and_eq_true _ _).mp hc).1,
          ((Bool.and_eq_true _ _).mp hc).2⟩] using hMid


private theorem evalCheckAuxCom_congr_cd {b₁ b₂ : HComState} {c κ idD : ℕ}
    (hcd : b₁.comDelivered = b₂.comDelivered) :
    ∀ k, evalCheckAuxCom b₁ c κ idD k = evalCheckAuxCom b₂ c κ idD k
  | 0 => rfl
  | k + 1 => by simp [evalCheckAuxCom, evalCheckAuxCom_congr_cd hcd k, hcd]

private theorem evalVerifyAux_reconstruct {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} (rT : RTable cap κ)
    (sender : Fin 2) (idD idA idB : ℕ) (es : List Bool) :
    ∀ k, evalVerifyAux (reconstructBank cap κ C sS sF rT sender) (cap κ) κ idD idA idB es k =
      evalVerifyAux (sS.simHCom.bank sender) (cap κ) κ idD idA idB es k
  | 0 => rfl
  | k + 1 => by
    dsimp only [evalVerifyAux]
    rw [evalVerifyAux_reconstruct rT sender idD idA idB es k]
    have hod : ∀ l, (reconstructBank cap κ C sS sF rT sender).openDelivered l =
        (sS.simHCom.bank sender).openDelivered l := fun l => by
      dsimp only [reconstructBank]
      by_cases hm : sender ∈ C <;> simp [hm]
    have hop1 : (reconstructBank cap κ C sS sF rT sender).opened
          (andLin1 (cap κ) κ idD idA k (es.getD k false)) =
        (sS.simHCom.bank sender).opened (andLin1 (cap κ) κ idD idA k (es.getD k false)) := by
      dsimp only [reconstructBank]
      by_cases hm : sender ∈ C
      · simp [hm]
      · simp only [hm, ↓reduceIte, andLin1_not_user, Bool.false_eq_true]
    have hop2 : ∀ t, (reconstructBank cap κ C sS sF rT sender).opened
          (andLin2 (cap κ) κ idD idB k (es.getD k false) t) =
        (sS.simHCom.bank sender).opened (andLin2 (cap κ) κ idD idB k (es.getD k false) t) :=
      fun t => by
        dsimp only [reconstructBank]
        by_cases hm : sender ∈ C
        · simp [hm]
        · simp only [hm, ↓reduceIte, andLin2_not_user, Bool.false_eq_true]
    simp only [hod, hop1]
    split_ifs
    · rfl
    · cases (sS.simHCom.bank sender).opened _ with
      | none => rfl
      | some t => simp only [hop2]
    · rfl

private theorem reconstructReal_setVerifier_andSlots {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF sF' : HComAndState} {rT : RTable cap κ}
    {sender : Fin 2} {idD : ℕ} {vSt : VerifierProofState}
    (hhc : sF'.hcom = sF.hcom)
    (hslots : ∀ s ∉ C, ∀ d, sF'.andSlots s d = sF.andSlots s d ∨
      ∃ a b, sF.andSlots s d = .pending a b ∧ sF'.andSlots s d = .verified a b) :
    ((reconstructReal cap κ C (sS, sF) rT).1.setVerifier sender idD vSt,
      (reconstructReal cap κ C (sS, sF) rT).2) =
      reconstructReal cap κ C (sS.setVerifier sender idD vSt, sF') rT := by
  have hmatch : ∀ {α : Type} (s : Fin 2) (_ : s ∉ C) (d : ℕ) (f : ℕ → ℕ → α) (g : α),
      (match sF.andSlots s d with
        | .pending a b | .verified a b => f a b | .idle | .aborted => g) =
      (match sF'.andSlots s d with
        | .pending a b | .verified a b => f a b | .idle | .aborted => g) := by
    intro α s hm d f g
    rcases hslots s hm d with heq | ⟨a, b, h1s, h2s⟩
    · rw [heq]
    · rw [h1s, h2s]
  dsimp only [reconstructReal, ComAndHybridState.setVerifier, ComAndSimState.setVerifier]
  congr 1
  · congr 1
    · funext s j
      rw [hhc]
    · funext s d
      dsimp only [reconstructProver]
      by_cases hm : s ∈ C
      · simp [hm]
      · simp only [hm, ↓reduceIte]
        cases sS.simProver s d with
        | responded _ _ _ _ => rfl
        | idle | committed _ _ => exact hmatch s hm d _ _
  · congr 1
    funext s
    dsimp only [reconstructBank]
    by_cases hm : s ∈ C
    · simp [hm]
    · simp only [hm, ↓reduceIte, hhc]
      refine hcomState_ext rfl ?_ rfl rfl rfl rfl
      funext id
      dsimp only
      split_ifs
      · rfl
      · refine reconstructAuxBit_congr fun d _ _ => ?_
        dsimp only [reconstructAuxCell]
        cases sS.simProver s d.val with
        | responded _ _ _ _ => rfl
        | idle | committed _ _ => exact hmatch s hm d.val _ _

private theorem stepBackdoor_abortAnd_preserves (sF : HComAndState) (sender : Fin 2) (idD : ℕ) :
    (sF.stepBackdoor (.abortAnd sender idD)).2.hcom = sF.hcom ∧
      ∀ s ≠ sender, (sF.stepBackdoor (.abortAnd sender idD)).2.andSlots s = sF.andSlots s := by
  dsimp only [HComAndState.stepBackdoor]
  cases sF.andSlots sender idD <;> exact ⟨rfl, fun s hne => by simp [HComAndState.setAnd, hne]⟩

private theorem stepBackdoor_deliverAnd_preserves (sF : HComAndState) (sender : Fin 2) (idD : ℕ) :
    (sF.stepBackdoor (.deliverAnd sender idD)).2.hcom = sF.hcom ∧
      ∀ s ≠ sender, (sF.stepBackdoor (.deliverAnd sender idD)).2.andSlots s = sF.andSlots s := by
  dsimp only [HComAndState.stepBackdoor]
  split_ifs
  · cases sF.andSlots sender idD <;> exact ⟨rfl, fun s hne => by simp [HComAndState.setAnd, hne]⟩
  · exact ⟨rfl, fun _ _ => rfl⟩

private theorem stepInput_proveAnd_preserves (sF : HComAndState) (sender : Fin 2)
    (idA idB idD : ℕ) :
    (sF.stepInput sender (.proveAnd idA idB idD)).2.hcom = sF.hcom ∧
      ∀ s ≠ sender, (sF.stepInput sender (.proveAnd idA idB idD)).2.andSlots s = sF.andSlots s := by
  dsimp only [HComAndState.stepInput]
  split_ifs
  · exact ⟨rfl, fun s hne => by simp [HComAndState.setAnd, hne]⟩
  · exact ⟨rfl, fun _ _ => rfl⟩

private theorem closeEval_real_syncProof {cap : ℕ → ℕ} {κ : ℕ} (C : Finset (Fin 2))
    (sS : ComAndSimState) (sF : HComAndState) (nq : ComAndNetQ) (sender : Fin 2) (idD : ℕ)
    (rT : RTable cap κ) :
    Machine.closeEval (((corruptRouter C (comAndProtocol cap κ C)).handle
        (.inr (.inr (.inl nq)))).run (reconstructReal cap κ C (sS, sF) rT)) =
      Machine.closeEval (((corruptRouter C (comAndProtocol cap κ C)).handle
        (.inr (.inr (.inl nq)))).run
        (reconstructReal cap κ C (syncProofPure C (cap κ) κ sender idD sS sF, sF) rT)) :=
  congrArg (fun p => Machine.closeEval (((corruptRouter C (comAndProtocol cap κ C)).handle
    (.inr (.inr (.inl nq)))).run p)) (reconstructReal_syncProof sender idD).symm

private theorem reconstructReal_setVerifier_corrupt {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF sF' : HComAndState} {rT : RTable cap κ} {sender : Fin 2}
    (hm : sender ∈ C) {idD : ℕ} {v : VerifierProofState}
    (hh : sF'.hcom = sF.hcom) (ha : ∀ s ≠ sender, sF'.andSlots s = sF.andSlots s) :
    ((reconstructReal cap κ C (sS, sF) rT).1.setVerifier sender idD v,
      (reconstructReal cap κ C (sS, sF) rT).2) =
      reconstructReal cap κ C (sS.setVerifier sender idD v, sF') rT :=
  reconstructReal_setVerifier_andSlots hh fun s hns d =>
    Or.inl (congrFun (ha s fun e => hns (e ▸ hm)) d)

private theorem hop1_step_hybridNet {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (nq : ComAndNetQ) {sS : ComAndSimState} {sF : HComAndState} (h : SimInv cap κ C (sS, sF)) :
    ((PMF.uniformOfFintype (RTable cap κ)).map (reconstructReal cap κ C (sS, sF))).bind
        (fun s₁ => Machine.closeEval
          (((corruptRouter C (comAndProtocol cap κ C)).handle (.inr (.inr (.inl nq)))).run s₁)) =
      (Machine.closeEval (((midMachine cap κ C).handle (.inr (.inr (.inl nq)))).run (sS, sF))).bind
        (fun y => ((PMF.uniformOfFintype (RTable cap κ)).map (reconstructReal cap κ C y.2)).map
          fun s₁ => (y.1, s₁)) := by
  cases nq with
  | readProof sender idD =>
    have hMid := closeEval_ideal_readProof cap κ C sender idD sS sF
    by_cases hm : sender ∈ C <;> simp only [hm, ↓reduceIte] at hMid
    · exact hop1_det_inr hMid fun rT => (closeEval_real_readProof sender idD _ _).trans (by
        simp only [hm, ↓reduceIte]
        rfl)
    · exact hop1_det_inr hMid fun rT => (closeEval_real_syncProof C sS sF (.readProof sender idD)
        sender idD rT).trans ((closeEval_real_readProof sender idD _ _).trans (by
          simp only [hm, ↓reduceIte, reconstructReal, reconstructProver_ann_eq h rT sender idD hm]
          rfl))
  | sendChallenge sender idA idB idD =>
    have hMid := closeEval_ideal_sendChallenge cap κ C sender idA idB idD sS sF
    by_cases hv : (1 - sender) ∈ C <;> simp only [hv, ↓reduceIte] at hMid
    · exact hop1_det_inr hMid fun rT => (closeEval_real_sendChallenge (C := C)
        sender idA idB idD _ _ (reconstructBank_sentinel h rT sender)).trans (by
          simp only [hv, ↓reduceIte]
          rfl)
    · have h1 := simInv_syncProof (sender := sender) (idD := idD) h
      have hauth (rT : RTable cap κ) : (if sender ∈ C then true else (reconstructProver cap κ C
          (syncProofPure C (cap κ) κ sender idD sS sF) sF rT sender idD).ann? == some (idA, idB)) =
          (if sender ∈ C then true else ((syncProofPure C (cap κ) κ sender idD sS sF).simProver
            sender idD).ann? == some (idA, idB)) := by
        by_cases hm : sender ∈ C
        · simp [hm]
        · simp [hm, reconstructProver_ann_eq h rT sender idD hm]
      have hRealSC0 := fun rT => (closeEval_real_syncProof C sS sF
        (.sendChallenge sender idA idB idD) sender idD rT).trans (closeEval_real_sendChallenge
        (C := C) sender idA idB idD _ _ (reconstructBank_sentinel h1 rT sender))
      generalize hs1 : syncProofPure C (cap κ) κ sender idD sS sF = s1 at hMid h1 hauth hRealSC0
      have hRealSC := fun rT => by simpa only [hv, ↓reduceIte, reconstructReal] using hRealSC0 rT
      cases hvs : s1.simVerifier sender idD with
      | verified _ _ | aborted =>
        simp only [hvs] at hMid
        exact hop1_det_inr hMid fun rT => (hRealSC rT).trans (by
          simp only [hvs]
          rfl)
      | challenged a' b' es =>
        simp only [hvs] at hMid
        cases hbeq : (decide (a' = idA) && decide (b' = idB)) <;>
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hMid <;>
          exact hop1_det_inr hMid fun rT => (hRealSC rT).trans (by
            simp only [hvs, hbeq, Bool.false_eq_true, ↓reduceIte]
            rfl)
      | idle =>
        have hcdEq : ∀ rT, (reconstructBank cap κ C s1 sF rT sender).comDelivered =
            (s1.simHCom.bank sender).comDelivered := fun rT => by
          by_cases hm : sender ∈ C <;> simp [reconstructBank, hm]
        simp only [hvs] at hMid
        cases hc : (decide (idA < cap κ) && decide (idB < cap κ) && decide (idD < cap κ) &&
            (if sender ∈ C then true else (s1.simProver sender idD).ann? == some (idA, idB)) &&
            !(s1.simHCom.bank sender).aborted && (s1.simHCom.bank sender).comDelivered idA &&
            (s1.simHCom.bank sender).comDelivered idB && (s1.simHCom.bank sender).comDelivered idD
            && evalCheckAuxCom (s1.simHCom.bank sender) (cap κ) κ idD κ) with
        | true =>
          simp only [hc, ↓reduceIte] at hMid
          erw [hMid, PMF.bind_map, PMF.bind_map]
          have hReal : ∀ rT, Machine.closeEval (((corruptRouter C (comAndProtocol cap κ C)).handle
              (.inr (.inr (.inl (.sendChallenge sender idA idB idD))))).run (reconstructReal cap κ C
                (sS, sF) rT)) = (sampleBits κ).eval.map fun es => (.inr (.inl (.challenge
              (some es))), reconstructReal cap κ C (s1.setVerifier sender idD
                (.challenged idA idB es), sF) rT) := fun rT => (hRealSC rT).trans (by
              simp only [hvs, hauth rT, reconstructBank_aborted_sim h1 rT sender, hcdEq rT,
                evalCheckAuxCom_congr_cd (hcdEq rT) κ, hc, ↓reduceIte]
              rfl)
          simp only [Function.comp_def, hReal, PMF.map]
          pmf_swap
          simp only [PMF.bind_bind, PMF.pure_bind]
          rfl
        | false =>
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at hMid
          exact hop1_det_inr hMid fun rT => (hRealSC rT).trans (by
            simp only [hvs, hauth rT, reconstructBank_aborted_sim h1 rT sender, hcdEq rT,
              evalCheckAuxCom_congr_cd (hcdEq rT) κ, hc, Bool.false_eq_true, ↓reduceIte]
            rfl)
  | deliverChallenge sender idD es =>
    have hMid := closeEval_ideal_deliverChallenge cap κ C sender idD es sS sF
    by_cases hm : sender ∈ C <;> simp only [hm, ↓reduceIte] at hMid
    · exact hop1_det_inr hMid fun rT => (closeEval_real_deliverChallenge sender idD es _ _).trans
        (by
          simp only [hm, ↓reduceIte]
          rfl)
    · have h1 := simInv_syncProof (sender := sender) (idD := idD) h
      have hIdleImp := fun hp => syncProofPure_simProver_idle_imp (idD := idD) h hm hp
      have hRealDC (rT : RTable cap κ) := (closeEval_real_syncProof C sS sF (.deliverChallenge
        sender idD es) sender idD rT).trans (closeEval_real_deliverChallenge sender idD es _ _)
      generalize hs1 : syncProofPure C (cap κ) κ sender idD sS sF = s1 at hMid h1 hIdleImp hRealDC
      cases hp : s1.simProver sender idD with
      | idle =>
        simp only [hp] at hMid
        exact hop1_det_inr hMid fun rT => (hRealDC rT).trans (by
          simp only [hm, reconstructProver, hp, hIdleImp hp, ↓reduceIte]
          rfl)
      | responded _ _ _ _ =>
        simp only [hp] at hMid
        exact hop1_det_inr hMid fun rT => (hRealDC rT).trans (by
          simp only [hm, reconstructProver, hp, ↓reduceIte]
          rfl)
      | committed idA idB =>
        have hslot := (h1 sender).honest_prover_match hm idD idA idB (Or.inl hp)
        have hvalid := (h1 sender).honest_and_valid hm idD idA idB hslot
        dsimp only at hslot hvalid
        have hD : idD < cap κ := hvalid.2.2.1
        have hpr : ∀ rT, reconstructProver cap κ C s1 sF rT sender idD =
            .committed idA idB (List.ofFn (rT (sender, ⟨idD, hD⟩))) := fun rT => by
          rcases hslot with hs' | hs' <;> simp [reconstructProver, hm, hp, hs', hD]
        simp only [hp] at hMid
        by_cases hlen : es.length = κ <;> simp only [hlen, ↓reduceIte] at hMid
        · obtain ⟨a, b, ha, hb, hd⟩ := exists_bits_of_bankAndHolds hvalid.2.2.2
          let xorInv : (Fin κ → Bool) → _ := fun v r => v r ^^ (es.getD r.val false && a)
          have hinv : Function.Involutive xorInv := fun v => _root_.funext fun r =>
            (by decide : ∀ p q : Bool, ((p ^^ q) ^^ q) = p) (v r) (es.getD r.val false && a)
          erw [hMid, eval_sampleBits, PMF.map_comp, PMF.bind_map, PMF.bind_map]
          have hReal := fun rT => (hRealDC rT).trans (by
            simp only [hm, hpr rT, hlen, ha, Option.getD_some, ↓reduceIte]
            exact congrArg PMF.pure (congrArg (Prod.mk _) (reconstructReal_deliverChallenge
              (es := es) (rT' := rT) h1 hm hp hD ha hb hd (fun _ _ => rfl))))
          simp only [Function.comp_def, hReal]
          erw [Probability.PMF.bind_uniformOfFintype_update (i := (sender, ⟨idD, hD⟩))]
          conv_lhs =>
            rw [← Probability.PMF.uniformOfFintype_map_equiv hinv.toPerm, PMF.bind_map]
          refine congrArg _ (_root_.funext fun tVec => ?_)
          simp only [Function.comp_def, PMF.map, PMF.bind_bind, PMF.pure_bind]
          refine congrArg _ (_root_.funext fun rT => ?_)
          simp only [Function.update_self, show (fun r => (hinv.toPerm : Equiv.Perm _) tVec r ^^
            (es.getD r.val false && a)) = tVec from hinv tVec]
          exact congrArg PMF.pure (congrArg (Prod.mk _) (reconstructReal_update_rT_of_responded
            (idA := idA) (idB := idB) (es := es) (tBits := List.ofFn tVec) hD
            (by simp [ComAndSimState.setProver]) _))
        · exact hop1_det_inr hMid fun rT => (hRealDC rT).trans (by
            simp only [hm, hpr rT, hlen, ↓reduceIte]
            rfl)
  | finishVerify sender idD =>
    have hMid := closeEval_ideal_finishVerify cap κ C sender idD sS sF
    by_cases hv : (1 - sender) ∈ C <;> simp only [hv, ↓reduceIte] at hMid
    · exact hop1_det_inr hMid fun rT => (closeEval_real_finishVerify (C := C) sender idD _ _
        (reconstructBank_sentinel h rT sender)).trans (by
          simp only [hv, ↓reduceIte]
          rfl)
    · have hRealFV1 := fun (rT : RTable cap κ) => by
        simpa only [hv, ↓reduceIte, reconstructReal] using closeEval_real_finishVerify (C := C)
          sender idD (reconstructReal cap κ C (sS, sF) rT).1 (reconstructReal cap κ C (sS, sF) rT).2
          (reconstructBank_sentinel h rT sender)
      cases hvs : sS.simVerifier sender idD with
      | idle | verified _ _ | aborted =>
        simp only [hvs] at hMid
        exact hop1_det_inr hMid fun rT => (hRealFV1 rT).trans (by
          simp only [hvs]
          rfl)
      | challenged idA idB es =>
        simp only [hvs] at hMid
        cases hab : (sS.simHCom.bank sender).aborted with
        | true =>
          simp only [hab, ↓reduceIte] at hMid
          exact hop1_det_inr hMid fun rT => (hRealFV1 rT).trans (by
            simp only [hvs, reconstructBank_aborted_sim h rT sender, hab, ↓reduceIte]
            rfl)
        | false =>
          simp only [hab, Bool.false_eq_true, ↓reduceIte] at hMid
          have hRealFV := fun (rT : RTable cap κ) => by
            simpa only [hvs, reconstructBank_aborted_sim h rT sender, hab, Bool.false_eq_true,
              ↓reduceIte, evalVerifyAux_reconstruct (cap := cap) (κ := κ) (C := C) (sS := sS)
                (sF := sF) rT sender idD idA idB es κ] using hRealFV1 rT
          cases hev : evalVerifyAux (sS.simHCom.bank sender) (cap κ) κ idD idA idB es κ <;>
            simp only [hev] at hMid
          · exact hop1_det_inr hMid fun rT => (hRealFV rT).trans (by
              simp only [hev]
              rfl)
          · by_cases hm : sender ∈ C <;> simp only [hm, ↓reduceIte] at hMid
            · exact hop1_det_inr hMid fun rT => (hRealFV rT).trans (by
                simp only [hev]
                have hP := stepInput_proveAnd_preserves sF sender idA idB idD
                have hD := stepBackdoor_deliverAnd_preserves
                  (sF.stepInput sender (.proveAnd idA idB idD)).2 sender idD
                exact congrArg PMF.pure (congrArg (Prod.mk _) (reconstructReal_setVerifier_corrupt
                  hm (hD.1.trans hP.1) fun s hne => (hD.2 s hne).trans (hP.2 s hne))))
            · have hpend : sF.andSlots sender idD = .pending idA idB :=
                ((h sender).honest_ver_chal hm hv idD idA idB es hvs).1
              have habF : (sF.hcom.bank sender).aborted = false :=
                (h sender).aborted_eq.symm.trans hab
              have hF1_eq : (sF.stepBackdoor (.deliverAnd sender idD)).2 =
                  sF.setAnd sender idD (.verified idA idB) := by
                simp [HComAndState.stepBackdoor, habF, hpend]
              exact hop1_det_inr hMid fun rT => (hRealFV rT).trans (by
                simp only [hev]
                exact congrArg PMF.pure (congrArg (Prod.mk _) (reconstructReal_setVerifier_andSlots
                  (hF1_eq ▸ rfl) fun s _ d => by
                    rw [hF1_eq]
                    by_cases es' : s = sender <;> by_cases ed : d = idD
                    · exact Or.inr ⟨idA, idB, es' ▸ ed ▸ hpend,
                        by simp [HComAndState.setAnd, es', ed]⟩
                    all_goals exact Or.inl (by simp [HComAndState.setAnd, *]))))
          · by_cases hm : sender ∈ C
            · exact hop1_det_inr hMid fun rT => (hRealFV rT).trans (by
                simp only [hev]
                exact congrArg PMF.pure (congrArg (Prod.mk _) (reconstructReal_setVerifier_corrupt
                  hm (stepBackdoor_abortAnd_preserves sF sender idD).1
                  (stepBackdoor_abortAnd_preserves sF sender idD).2)))
            · exact (evalVerifyAux_ne_rejected idA es
                ((h sender).honest_aux_lin2_no_true hm idD idB) κ hev).elim

private theorem hop1_step_subNet {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (subQ : RoutedNetQ 2 HComInput HCom2Backdoor) {sS : ComAndSimState} {sF : HComAndState}
    (h : SimInv cap κ C (sS, sF)) :
    ((PMF.uniformOfFintype (RTable cap κ)).map (reconstructReal cap κ C (sS, sF))).bind
        (fun s₁ => Machine.closeEval
          (((corruptRouter C (comAndProtocol cap κ C)).handle (.inr (.inr (.inr subQ)))).run s₁)) =
      (Machine.closeEval
        (((midMachine cap κ C).handle (.inr (.inr (.inr subQ)))).run (sS, sF))).bind
        (fun y => ((PMF.uniformOfFintype (RTable cap κ)).map (reconstructReal cap κ C y.2)).map
          fun s₁ => (y.1, s₁)) := by
  rcases subQ with ⟨i, cmd⟩ | ⟨sender, bq⟩
  · have hMid := closeEval_ideal_corruptHCom cap κ C i cmd sS sF
    by_cases hi : i ∈ C
    · simp only [hi, not_true_eq_false, ↓reduceIte] at hMid
      cases cmd with
      | commit id b =>
        dsimp only at hMid
        refine hop1_det_inr hMid fun rT => ?_
        rw [closeEval_comAndProtocol_subNet, routedPure_inl_of_mem _ _ hi]
        have hiBank : (reconstructReal cap κ C (sS, sF) rT).2.bank i = sS.simHCom.bank i := by
          simp [reconstructReal, reconstructBank, hi]
        dsimp only [HCom2State.stepInput]
        rw [hiBank]
        exact congrArg PMF.pure (congrArg (Prod.mk _)
          (reconstructReal_corrupt_hcomInput hi _
            (fun s hne => by
              by_cases hlt : id < cap κ
              · simp only [hlt, ↓reduceIte, HComAndState.stepInput, HCom2State.stepInput,
                  Function.update_of_ne hne]
              · simp only [hlt, ↓reduceIte])
            (by
              by_cases hlt : id < cap κ
              · simp only [hlt, ↓reduceIte, HComAndState.stepInput]
              · simp only [hlt, ↓reduceIte])))
      | openLin ids =>
        dsimp only at hMid
        refine hop1_det_inr hMid fun rT => ?_
        rw [closeEval_comAndProtocol_subNet, routedPure_inl_of_mem _ _ hi]
        have hiBank : (reconstructReal cap κ C (sS, sF) rT).2.bank i = sS.simHCom.bank i := by
          simp [reconstructReal, reconstructBank, hi]
        dsimp only [HCom2State.stepInput]
        rw [hiBank]
        exact congrArg PMF.pure (congrArg (Prod.mk _)
          (reconstructReal_corrupt_hcomInput hi _
            (fun s hne => by
              cases ids.all (· < cap κ)
              · simp only [Bool.false_eq_true, ↓reduceIte]
              · simp only [↓reduceIte, HComAndState.stepInput, HCom2State.stepInput,
                  Function.update_of_ne hne])
            (by
              cases ids.all (· < cap κ)
              · simp only [Bool.false_eq_true, ↓reduceIte]
              · simp only [↓reduceIte, HComAndState.stepInput])))
      | queryCommit id =>
        dsimp only at hMid
        refine hop1_det_inr hMid fun rT => ?_
        rw [closeEval_comAndProtocol_subNet, routedPure_inl_of_mem _ _ hi]
        dsimp only [reconstructReal, HCom2State.stepInput, HComState.stepReceiver]
        rw [show (reconstructBank cap κ C sS sF rT (1 - i)).comDelivered id =
            (sS.simHCom.bank (1 - i)).comDelivered id by
            by_cases hm : (1 - i) ∈ C <;> simp [reconstructBank, hm],
          reconstructBank_aborted h rT (1 - i), ← simInv_aborted_eq h (1 - i)]
      | queryOpen ids =>
        dsimp only at hMid
        refine hop1_det_inr hMid fun rT => ?_
        rw [closeEval_comAndProtocol_subNet, routedPure_inl_of_mem _ _ hi]
        dsimp only [reconstructReal, HCom2State.stepInput, HComState.stepReceiver]
        rw [show (reconstructBank cap κ C sS sF rT (1 - i)).openDelivered ids =
            (sS.simHCom.bank (1 - i)).openDelivered ids by
            by_cases hm : (1 - i) ∈ C <;> simp [reconstructBank, hm],
          reconstructBank_aborted h rT (1 - i), ← simInv_aborted_eq h (1 - i)]
        cases hd : (sS.simHCom.bank (1 - i)).openDelivered ids with
        | false => rfl
        | true =>
          simp only [↓reduceIte]
          have hop : (reconstructBank cap κ C sS sF rT (1 - i)).opened ids =
              (sS.simHCom.bank (1 - i)).opened ids := by
            dsimp only [reconstructBank]
            by_cases hm : (1 - i) ∈ C
            · simp [hm]
            · simp only [hm, ↓reduceIte]
              split_ifs with hu
              · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((h (1 - i)).openDel_opened ids hd)
                rw [hv, (h (1 - i)).honest_opened_sub hm ids v hu hv]
              · rfl
          rw [hop]
    · simp only [hi, not_false_eq_true, ↓reduceIte] at hMid
      refine hop1_det_inr hMid fun rT => ?_
      rw [closeEval_comAndProtocol_subNet, routedPure_inl_of_notMem _ _ hi]
  · have hMid := closeEval_ideal_hcomBackdoor cap κ C sender bq sS sF
    cases bq with
    | queryCommit id =>
      dsimp only at hMid
      refine hop1_det_inr hMid fun rT => ?_
      rw [closeEval_comAndProtocol_subNet, routedPure_inr]
      have hsyncR := reconstructReal_syncSlot (cap := cap) (κ := κ) (C := C) (sS := sS) (sF := sF)
        (rT := rT) sender id
      let s1 := syncSlotPure C (cap κ) κ sender id sS sF
      have h1 : SimInv cap κ C (s1, sF) := simInv_syncSlot h
      have hbitsEq := reconstructBank_bits_isSome_after_syncSlot (rT := rT) (sender := sender) h id
      have habEq : (reconstructBank cap κ C s1 sF rT sender).aborted =
          (s1.simHCom.bank sender).aborted := by
        by_cases hm : sender ∈ C <;> simp [reconstructBank, hm, simInv_aborted_eq h1 sender]
      rw [← hsyncR]
      dsimp only [reconstructReal, HCom2State.stepBackdoor, HComState.stepBackdoor]
      rw [hbitsEq, habEq, Function.update_eq_self, Function.update_eq_self]
    | queryOpen ids =>
      dsimp only at hMid
      refine hop1_det_inr hMid fun rT => ?_
      rw [closeEval_comAndProtocol_subNet, routedPure_inr]
      have hsyncR := reconstructReal_syncUserOpen (cap := cap) (κ := κ) (C := C) (sS := sS)
        (sF := sF) (rT := rT) sender ids
      let s1 := syncUserOpenPure C (cap κ) sender ids sS sF
      have h1 : SimInv cap κ C (s1, sF) := simInv_syncUserOpen h
      have hopEq := reconstructBank_opened_after_syncUserOpen (rT := rT) (sender := sender) h ids
      have habEq : (reconstructBank cap κ C s1 sF rT sender).aborted =
          (s1.simHCom.bank sender).aborted := by
        by_cases hm : sender ∈ C <;> simp [reconstructBank, hm, simInv_aborted_eq h1 sender]
      rw [← hsyncR]
      dsimp only [reconstructReal, HCom2State.stepBackdoor, HComState.stepBackdoor]
      rw [hopEq, habEq, Function.update_eq_self, Function.update_eq_self]
    | deliverCommit id =>
      dsimp only at hMid
      exact hop1_subNet_delivery_branch (fun h => by cases h) hMid
        (fun _ => reconstructReal_syncSlot sender id) (simInv_syncSlot h)
        (fun b => (b.bits id).isSome)
        (fun b => { b with comDelivered := Function.update b.comDelivered id true })
        (fun _ => rfl) (fun rT => reconstructBank_bits_isSome_after_syncSlot h id)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ _ hcd => by simp [hcd]) (fun _ _ hod => hod)
    | deliverOpen ids =>
      dsimp only at hMid
      exact hop1_subNet_delivery_branch (fun h => by cases h) hMid
        (fun _ => reconstructReal_syncUserOpen sender ids) (simInv_syncUserOpen h)
        (fun b => (b.opened ids).isSome)
        (fun b => { b with openDelivered := Function.update b.openDelivered ids true })
        (fun _ => rfl)
        (fun rT => congrArg Option.isSome (reconstructBank_opened_after_syncUserOpen h ids))
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ _ hcd => hcd) (fun _ _ hod => by simp [hod])
    | abort =>
      dsimp only at hMid
      refine hop1_det_inr hMid fun rT => ?_
      rw [closeEval_comAndProtocol_subNet, routedPure_inr]
      dsimp only [reconstructReal, HComAndState.stepBackdoor, HCom2State.stepBackdoor,
        HComState.stepBackdoor]
      congr 1
      congr 1
      congr 1
      · congr 1
        funext s j
        by_cases es : s = sender <;> simp [es]
      · congr 1
        funext s
        by_cases es : s = sender
        · subst es
          simp only [Function.update_self]
          dsimp only [reconstructBank]
          by_cases hm : s ∈ C <;> simp [hm]
        · simp only [Function.update_of_ne es]
          dsimp only [reconstructBank]
          by_cases hm : s ∈ C <;> simp [hm, es]

/-- Exact `0`-error kernel intertwining between the real execution of `comAndProtocol cap`
and `midMachine cap` for every environment program `prog` and static corruption set `C`. -/
theorem eval_exec_real_eq_mid {α : Type} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp ComAndExecSpec α) :
    ((corruptRouter C (comAndProtocol cap κ C)).run prog).eval =
      ((midMachine cap κ C).run prog).eval := by
  let μ : (ComAndSimState × HComAndState) → PMF (ComAndHybridState × HCom2State) :=
    fun st => (PMF.uniformOfFintype (RTable cap κ)).map (reconstructReal cap κ C st)
  refine Machine.eval_run_eq_of_kernel (corruptRouter C (comAndProtocol cap κ C))
    (midMachine cap κ C) (SimInv cap κ C) μ ?_ (simInv_mid_step cap κ C) ?_ ?_ prog
  · intro q st hI
    rcases st with ⟨sS, sF⟩
    rcases q with ⟨i, x⟩ | nq
    · by_cases hi : i ∈ C
      · refine hop1_det (r := none) (st' := (sS, sF)) ?_ fun rT => ?_
        · cases x with
          | queryAnd _ _ _ =>
            simp only [midMachine, hi, ↓reduceIte, StateT.run_pure, Machine.closeEval_pure]
          | commit _ _ | openLin _ | queryCommit _ | queryOpen _ | proveAnd _ _ _ =>
            erw [closeEval_execMachine_ideal_inl]
            simp only [hi, ↓reduceIte]
            rfl
        · erw [corruptRouter_handle_inl_of_mem C _ hi]
          exact Machine.closeEval_pure _
      · exact hop1_step_honestInput hi x hI
    · rcases nq with ⟨i, x⟩ | nq | subQ
      · refine hop1_det_inr (closeEval_ideal_inr_of_pure cap κ C (.inl (i, x)) sS sS sF sF
            (.inl none) rfl) fun rT =>
          closeEval_corruptRouter_compose_routed_party (comAndHybrid cap)
            (fHCom2 (extCap cap)).toProtocol κ C i x _ _ fun hi => by
              cases x <;> simp [comAndHybrid, StateT.run, hi]
      · exact hop1_step_hybridNet nq hI
      · exact hop1_step_subNet subQ hI
  · erw [realMachine_init_eval, midMachine_init_eval, PMF.pure_bind]
    dsimp only [μ]
    change PMF.pure (({} : ComAndHybridState), HCom2State.init (extCap cap κ)) = _
    rw [show reconstructReal cap κ C
          ({ simHCom := HCom2State.init (extCap cap κ) }, HComAndState.init (cap κ)) =
        Function.const _ (({} : ComAndHybridState), HCom2State.init (extCap cap κ)) from
      _root_.funext (reconstructReal_init cap κ C), PMF.map_const]
  · intro st hst
    have heq : st = ({ simHCom := HCom2State.init (extCap cap κ) }, HComAndState.init (cap κ)) :=
      eq_of_mem_support_pure (mem_support_of_eq (midMachine_init_eval cap κ C) hst)
    exact heq ▸ simInv_init cap κ C


end Cslib.Crypto.Protocols.UC
