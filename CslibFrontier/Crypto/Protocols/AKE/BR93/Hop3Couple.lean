/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AKE.BR93.Hop3State
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support

/-!
# BR93 Hop 3 relational DDH coupling

Proves `simPreChallenger_couple_ddh`: for fixed presampled exponents `(α, β, γ)` and guessed
target indices `(iStar, jStar)`, the no-forgery presampled BR93 challenger couples identically
(up to dead-state masking) with `ddhSimHandler` on the DDH challenge triple
`(α • g, β • g, (if ideal then γ else α * β) • g)`.

## Main results

* `Cslib.Crypto.Protocols.AKE.simPreChallenger_couple_ddh`: exact relational dead-state coupling
  between `simPreChallenger` and `ddhSimHandler`.
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Crypto Cslib.Crypto.AKE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

private def ddhCplCtx (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (pkA skA pkB skB : List Bool) (iStar jStar : ℕ) (ideal : Bool)
    (α β γ : ZMod (F.order d)) : DDHSimCtx F :=
  let wExp : ZMod (F.order d) := if ideal then γ else α * β
  ⟨n, d, F.encode d (α • F.generator d), F.encode d (β • F.generator d),
    F.encode d (wExp • F.generator d), pkA, skA, pkB, skB, iStar, jStar⟩

private def ddhCplBad1 (uWord vWord : List Bool) (iStar jStar : ℕ) (s : BR93State) : Bool :=
  (s.tested && !isTargetPair iStar jStar s) ||
  (match s.alice[iStar]? with
    | some a => a.revealed && a.share1 == uWord && a.share2 == vWord
    | none => false) ||
  (match s.bob[jStar]? with
    | some b => b.revealed && b.share1 == uWord && b.share2 == vWord
    | none => false)

private def ddhCplBad2 (iStar jStar : ℕ) (ds : DDHSimState) : Bool :=
  ds.aborted || (ds.st.tested && !isTargetPair iStar jStar ds.st)

private def ddhCplDead1 (uWord vWord : List Bool) (iStar jStar : ℕ) (s : BR93State) : Prop :=
  br93AuthInv uWord vWord iStar jStar s ∧ ddhCplBad1 uWord vWord iStar jStar s = true

private def ddhCplDead2 (iStar jStar : ℕ) (ds : DDHSimState) : Prop :=
  ddhAuthInv ds.st ∧ ddhCplBad2 iStar jStar ds = true

private def ddhCplSlotRel (ignoreKey : Bool) (a b : BR93Slot) : Prop :=
  a.msg1 = b.msg1 ∧ a.msg2 = b.msg2 ∧ a.share1 = b.share1 ∧ a.share2 = b.share2 ∧
    a.phase = b.phase ∧ a.revealed = b.revealed ∧
    (ignoreKey = false → a.sessionKey = b.sessionKey)

private def ddhCplRel (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (pkA skA pkB skB : List Bool) (iStar jStar : ℕ) (ideal : Bool)
    (α β γ : ZMod (F.order d)) (s : BR93State) (ds : DDHSimState) : Prop :=
  let ctx := ddhCplCtx F n d pkA skA pkB skB iStar jStar ideal α β γ
  br93AuthInv ctx.uWord ctx.vWord iStar jStar s ∧ ddhAuthInv ds.st ∧
  ds.aborted = false ∧ ddhCplBad1 ctx.uWord ctx.vWord iStar jStar s = false ∧
  ddhCplBad2 iStar jStar ds = false ∧
  s.corruptedAlice = ds.st.corruptedAlice ∧ s.corruptedBob = ds.st.corruptedBob ∧
  s.tested = ds.st.tested ∧ s.testRole = ds.st.testRole ∧ s.testIdx = ds.st.testIdx ∧
  s.alice.length = ds.st.alice.length ∧ s.bob.length = ds.st.bob.length ∧
  (∀ k (h1k : k < s.alice.length) (h2k : k < ds.st.alice.length),
    ddhCplSlotRel (k == iStar && ds.aliceUsedW) s.alice[k] ds.st.alice[k] ∧
    (k ≠ iStar →
      s.alice[k].ephState = ds.st.alice[k].ephState ∧
      s.alice[k].share1 = F.smul (d, ofBits s.alice[k].ephState, F.encode d (F.generator d))) ∧
    (k = iStar →
      s.alice[k].ephState = encNat α.val ∧
      (s.alice[k].phase = .finished → s.alice[k].share2 = ctx.vWord →
        ds.aliceUsedW = true ∧ ds.st.alice[k].sessionKey = ctx.wWord ∧
        s.alice[k].sessionKey = F.encode d ((α * β) • F.generator d)) ∧
      (ds.aliceUsedW = true →
        s.alice[k].phase = .finished ∧ s.alice[k].share2 = ctx.vWord))) ∧
  (∀ k (h1k : k < s.bob.length) (h2k : k < ds.st.bob.length),
    ddhCplSlotRel (k == jStar && ds.bobUsedW) s.bob[k] ds.st.bob[k] ∧
    (k ≠ jStar →
      s.bob[k].share2 = F.smul (d, ofBits ds.st.bob[k].ephState, F.encode d (F.generator d))) ∧
    (k = jStar →
      (s.bob[k].share1 = ctx.uWord →
        ds.bobUsedW = true ∧ ds.st.bob[k].sessionKey = ctx.wWord ∧
        s.bob[k].sessionKey = F.encode d ((α * β) • F.generator d)) ∧
      (ds.bobUsedW = true → s.bob[k].share1 = ctx.uWord))) ∧
  (ds.aliceUsedW = true → iStar < s.alice.length) ∧
  (ds.bobUsedW = true → jStar < s.bob.length)

private def ddhCplStepProp (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (iStar jStar : ℕ) (ideal : Bool)
    (α β γ : ZMod (F.order d)) (q : BR93Op × List Bool)
    (s : BR93State) (ds : DDHSimState) : Prop :=
  let ctx := ddhCplCtx F n d pkA skA pkB skB iStar jStar ideal α β γ
  let h1 := simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal
    (PMF.pure α) (PMF.pure β) (PMF.pure γ)
  let h2 : BR93Op × List Bool → StateT DDHSimState PMF (List Bool) :=
    fun q ds => ProbComp.eval (ddhSimHandler F S ctx q ds)
  let rel := ddhCplRel F n d pkA skA pkB skB iStar jStar ideal α β γ
  let dead1 := ddhCplDead1 ctx.uWord ctx.vWord iStar jStar
  let dead2 := ddhCplDead2 iStar jStar
  (∃ μ : PMF (List Bool × BR93State × DDHSimState),
    μ.map (fun x => (x.1, x.2.1)) = h1 q s ∧
    μ.map (fun x => (x.1, x.2.2)) = h2 q ds ∧
    ∀ a' s₁' s₂', (a', s₁', s₂') ∈ μ.support → rel s₁' s₂' ∨ (dead1 s₁' ∧ dead2 s₂')) ∨
  ((∀ a' s₁', (a', s₁') ∈ (h1 q s).support → dead1 s₁') ∧
   (∀ a' s₂', (a', s₂') ∈ (h2 q ds).support → dead2 s₂'))

private theorem ddhCpl_pure_step (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (iStar jStar : ℕ) (ideal : Bool)
    (α β γ : ZMod (F.order d)) (q : BR93Op × List Bool)
    (s : BR93State) (ds : DDHSimState) (a : List Bool) (s' : BR93State) (ds' : DDHSimState)
    (h1eq : simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal
      (PMF.pure α) (PMF.pure β) (PMF.pure γ) q s = PMF.pure (a, s'))
    (h2eq : ProbComp.eval (ddhSimHandler F S
      (ddhCplCtx F n d pkA skA pkB skB iStar jStar ideal α β γ) q ds) = PMF.pure (a, ds'))
    (hnext : ddhCplRel F n d pkA skA pkB skB iStar jStar ideal α β γ s' ds' ∨
      (ddhCplDead1 (ddhCplCtx F n d pkA skA pkB skB iStar jStar ideal α β γ).uWord
        (ddhCplCtx F n d pkA skA pkB skB iStar jStar ideal α β γ).vWord iStar jStar s' ∧
       ddhCplDead2 iStar jStar ds')) :
    ddhCplStepProp F S n d pkA skA pkB skB iStar jStar ideal α β γ q s ds := by
  left
  refine ⟨PMF.pure (a, s', ds'), by simp [h1eq], by simp [h2eq], fun a' s₁' s₂' hm => ?_⟩
  simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
  rcases hm with ⟨_, rfl, rfl⟩; exact hnext

private theorem ddhCpl_bad1_false_of_tp (uWord vWord : List Bool) (iStar jStar : ℕ)
    (s : BR93State) (hinv : br93AuthInv uWord vWord iStar jStar s)
    (hTP : isTargetPair iStar jStar s = true) :
    ddhCplBad1 uWord vWord iStar jStar s = false := by
  obtain ⟨_, hAliA, hAiU, hBjV, hTestOk, hBobFin⟩ := hinv
  have htested : s.tested = true := by
    unfold isTargetPair at hTP
    cases hst : s.tested with
    | true => rfl
    | false => simp [hst] at hTP
  obtain ⟨tsl, htget, htfin, htrev, htnpr⟩ := hTestOk htested
  have hTP' := hTP
  unfold isTargetPair at hTP'
  rw [htested] at hTP'
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hTP'
  cases hr : s.testRole with
  | left =>
    simp only [hr, beq_self_eq_true, ↓reduceIte] at hTP'
    by_cases hi : (s.testIdx != iStar) = true
    · simp [hi] at hTP'
    · rw [ite_eq_right hi] at hTP'
      have hidx : s.testIdx = iStar := by
        simpa [bne_iff_ne] using hi
      simp only [BR93State.getSlot, hr, beq_self_eq_true, ↓reduceIte] at htget
      rw [htget] at hTP'; dsimp only at hTP'
      have hiLt : s.testIdx < s.alice.length := (List.getElem?_eq_some_iff.mp htget).1
      have haEq := Option.some.inj ((List.getElem?_eq_getElem hiLt).symm.trans htget)
      cases hf : s.bob.zipIdx.find? (fun p =>
          p.1.share1 == tsl.share1 && p.1.share2 == tsl.share2) with
      | none => simp [hf] at hTP'
      | some x =>
        rw [hf] at hTP'; dsimp only at hTP'
        rcases x with ⟨bSl, j'⟩
        have hjEq : j' = jStar := by simpa [beq_iff_eq] using hTP'
        subst hjEq
        obtain ⟨hjLt, hbEq, hbMatch⟩ := spec_of_find?_zipIdx_eq_some hf
        simp only [Bool.and_eq_true, beq_iff_eq] at hbMatch
        have hbRev : s.bob[j'].revealed = false := by
          simp only [BR93State.hasPartnerRevealed, hr, beq_self_eq_true, ↓reduceIte,
            List.any_eq_false] at htnpr
          have hmem := htnpr s.bob[j'] (List.getElem_mem hjLt)
          have hbFin : bSl.phase = .finished := hbEq ▸ hBobFin s.bob[j'] (List.getElem_mem hjLt)
          simp only [BR93Slot.matchesPartner, hbEq, hbMatch.1, hbMatch.2, htfin, hbFin,
            beq_self_eq_true, Bool.true_and] at hmem
          rw [hbEq]; exact Bool.eq_false_iff.mpr hmem
        unfold ddhCplBad1
        rw [htested, hTP, ← hidx, List.getElem?_eq_getElem hiLt, List.getElem?_eq_getElem hjLt]
        dsimp only
        rw [haEq, htrev, hbRev]; rfl
  | right =>
    simp only [hr, show (Role.right == .left) = false from rfl,
      Bool.false_eq_true, ↓reduceIte] at hTP'
    by_cases hj : (s.testIdx != jStar) = true
    · simp [hj] at hTP'
    · rw [ite_eq_right hj] at hTP'
      have hidx : s.testIdx = jStar := by
        simpa [bne_iff_ne] using hj
      simp only [BR93State.getSlot, hr, show (Role.right == .left) = false from rfl,
        Bool.false_eq_true, ↓reduceIte] at htget
      rw [htget] at hTP'; dsimp only at hTP'
      have hjLt : s.testIdx < s.bob.length := (List.getElem?_eq_some_iff.mp htget).1
      have hbEq := Option.some.inj ((List.getElem?_eq_getElem hjLt).symm.trans htget)
      cases hf : s.alice.zipIdx.find? (fun p => p.1.share1 == tsl.share1) with
      | none => simp [hf] at hTP'
      | some x =>
        rw [hf] at hTP'; dsimp only at hTP'
        rcases x with ⟨aSl, i'⟩
        have hiEq : i' = iStar := by simpa [beq_iff_eq] using hTP'
        subst hiEq
        obtain ⟨hiLt, haEq, haMatch⟩ := spec_of_find?_zipIdx_eq_some hf
        simp only [beq_iff_eq] at haMatch
        have hbS1 : s.bob[s.testIdx].share1 = uWord := by
          rw [hbEq, ← haMatch, ← haEq]; exact hAiU hiLt
        unfold ddhCplBad1
        rw [htested, hTP, ← hidx, List.getElem?_eq_getElem hiLt, List.getElem?_eq_getElem hjLt]
        dsimp only
        rw [hbEq, htrev]
        by_cases h2 : s.alice[i'].share2 = vWord
        · have hjLt' : jStar < s.bob.length := hidx ▸ hjLt
          have hbS2 : tsl.share2 = vWord := by
            rw [← hbEq]
            have hEqIdx : s.bob[s.testIdx] = s.bob[jStar] := by congr 1
            rw [hEqIdx]; exact hBjV hjLt'
          have har : s.alice[i'].revealed = false := by
            simp only [BR93State.hasPartnerRevealed, hr,
              show (Role.right == .left) = false from rfl, Bool.false_eq_true, ↓reduceIte,
              List.any_eq_false] at htnpr
            have hmem := htnpr s.alice[i'] (List.getElem_mem hiLt)
            have hs1Eq : s.alice[i'].share1 = tsl.share1 := by
              rw [hAiU hiLt, ← hbS1, hbEq]
            have hs2Eq : s.alice[i'].share2 = tsl.share2 := h2.trans hbS2.symm
            cases hrv : s.alice[i'].revealed with
            | false => rfl
            | true =>
              have haFin : s.alice[i'].phase = .finished :=
                (hAliA s.alice[i'] (List.getElem_mem hiLt)).2.1 hrv
              simp [BR93Slot.matchesPartner, hs1Eq, hs2Eq, htfin, haFin, hrv] at hmem
          simp [har]
        · have hne : (s.alice[i'].share2 == vWord) = false := beq_false_of_ne h2
          simp [hne]

private theorem ddhCpl_h1_tp (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (iStar jStar : ℕ) (ideal : Bool)
    (α β γ : ZMod (F.order d)) {q s a s'}
    (hinv : br93AuthInv (ddhCplCtx F n d pkA skA pkB skB iStar jStar ideal α β γ).uWord
      (ddhCplCtx F n d pkA skA pkB skB iStar jStar ideal α β γ).vWord iStar jStar s)
    (hm : (a, s') ∈ (simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal
      (PMF.pure α) (PMF.pure β) (PMF.pure γ) q s).support)
    (hst : s.tested = true) :
    isTargetPair iStar jStar s' = isTargetPair iStar jStar s := by
  have hMono := simPreChallenger_step_mono F S n d pkA skA pkB skB iStar jStar ideal
    (PMF.pure α) (PMF.pure β) (PMF.pure γ) q s a s' hm
  exact isTargetPair_eq_of_mono iStar jStar s s' hst (hMono.2.2.1 hst)
    (fun k hk => let ⟨hk', a1, a2, _⟩ := hMono.2.2.2.1 k hk; ⟨hk', a1, a2⟩)
    (fun k hk => let ⟨hk', b1, b2, _⟩ := hMono.2.2.2.2 k hk; ⟨hk', b1, b2⟩)
    (let ⟨sl, g, f, _, _⟩ := hinv.2.2.2.2.1 hst; ⟨sl, g, f⟩) hinv.1
    (fun x hx hf => (hinv.2.1 x hx).2.2 hf)

private theorem ddhCpl_h2_tp (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (ctx : DDHSimCtx F) {q ds a ds'} (hinv : ddhAuthInv ds.st)
    (hm : (a, ds') ∈ (ProbComp.eval (ddhSimHandler F S ctx q ds)).support)
    (hst : ds.st.tested = true) :
    isTargetPair ctx.iStar ctx.jStar ds'.st = isTargetPair ctx.iStar ctx.jStar ds.st := by
  have hMono := ddhSimHandler_step_mono F S ctx q ds a ds' hm
  exact isTargetPair_eq_of_mono ctx.iStar ctx.jStar ds.st ds'.st hst (hMono.2.2.2.1 hst)
    hMono.2.2.2.2.1 hMono.2.2.2.2.2 (hinv.2.2 hst) hinv.1
    (fun x hx hf => (hinv.2.1 x hx).2 hf)

private theorem ddhCpl_bad2_step (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (ctx : DDHSimCtx F) {q ds a ds'} (hinv : ddhAuthInv ds.st) (hab : ds.aborted = false)
    (hbad : ddhCplBad2 ctx.iStar ctx.jStar ds = false)
    (hm : (a, ds') ∈ (ProbComp.eval (ddhSimHandler F S ctx q ds)).support)
    (hab' : ds'.aborted = false) (htEq : ds'.st.tested = ds.st.tested) :
    ddhCplBad2 ctx.iStar ctx.jStar ds' = false := by
  simp only [ddhCplBad2, hab', Bool.false_or, htEq]
  cases hst : ds.st.tested with
  | false => rfl
  | true => simpa [ddhCplBad2, hab, hst, ddhCpl_h2_tp F S ctx hinv hm hst] using hbad

private theorem ddhCpl_bad1_test_step (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (iStar jStar : ℕ) (ideal : Bool)
    (α β γ : ZMod (F.order d)) {q s a s'}
    (hinv : br93AuthInv (ddhCplCtx F n d pkA skA pkB skB iStar jStar ideal α β γ).uWord
      (ddhCplCtx F n d pkA skA pkB skB iStar jStar ideal α β γ).vWord iStar jStar s)
    (hbt : (s.tested && !isTargetPair iStar jStar s) = false)
    (hm : (a, s') ∈ (simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal
      (PMF.pure α) (PMF.pure β) (PMF.pure γ) q s).support)
    (htEq : s'.tested = s.tested) :
    (s'.tested && !isTargetPair iStar jStar s') = false := by
  rw [htEq]
  cases hst : s.tested with
  | false => rfl
  | true =>
    simpa [hst, ddhCpl_h1_tp F S n d pkA skA pkB skB iStar jStar ideal α β γ hinv hm hst] using hbt

private theorem ddhCpl_rel_agree (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (pkA skA pkB skB : List Bool) (iStar jStar : ℕ) (ideal : Bool)
    (α β γ : ZMod (F.order d)) {s ds}
    (hr : ddhCplRel F n d pkA skA pkB skB iStar jStar ideal α β γ s ds) :
    isTargetPair iStar jStar s = isTargetPair iStar jStar ds.st ∧
    (∀ p : BR93Slot → Bool,
      (∀ a b, a.share1 = b.share1 → a.share2 = b.share2 → a.revealed = b.revealed →
        a.phase = b.phase → p a = p b) →
      s.alice.any p = ds.st.alice.any p ∧ s.bob.any p = ds.st.bob.any p) := by
  obtain ⟨_, _, _, _, _, _, _, ht, htr, hti, hAl, hBl, hA, hB, _, _⟩ := hr
  have hAny (p : BR93Slot → Bool)
      (hp : ∀ a b, a.share1 = b.share1 → a.share2 = b.share2 → a.revealed = b.revealed →
        a.phase = b.phase → p a = p b) :
      s.alice.any p = ds.st.alice.any p ∧ s.bob.any p = ds.st.bob.any p := by
    constructor
    · apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_iff_getElem]
      constructor
      · rintro ⟨_, ⟨k, hk, rfl⟩, hpk⟩
        have hk' : k < ds.st.alice.length := hAl ▸ hk
        obtain ⟨⟨_, _, s1, s2, ph, rev, _⟩, _⟩ := hA k hk hk'
        exact ⟨ds.st.alice[k], ⟨k, hk', rfl⟩, by rw [← hp _ _ s1 s2 rev ph]; exact hpk⟩
      · rintro ⟨_, ⟨k, hk', rfl⟩, hpk⟩
        have hk : k < s.alice.length := hAl.symm ▸ hk'
        obtain ⟨⟨_, _, s1, s2, ph, rev, _⟩, _⟩ := hA k hk hk'
        exact ⟨s.alice[k], ⟨k, hk, rfl⟩, by rw [hp _ _ s1 s2 rev ph]; exact hpk⟩
    · apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_iff_getElem]
      constructor
      · rintro ⟨_, ⟨k, hk, rfl⟩, hpk⟩
        have hk' : k < ds.st.bob.length := hBl ▸ hk
        obtain ⟨⟨_, _, s1, s2, ph, rev, _⟩, _⟩ := hB k hk hk'
        exact ⟨ds.st.bob[k], ⟨k, hk', rfl⟩, by rw [← hp _ _ s1 s2 rev ph]; exact hpk⟩
      · rintro ⟨_, ⟨k, hk', rfl⟩, hpk⟩
        have hk : k < s.bob.length := hBl.symm ▸ hk'
        obtain ⟨⟨_, _, s1, s2, ph, rev, _⟩, _⟩ := hB k hk hk'
        exact ⟨s.bob[k], ⟨k, hk, rfl⟩, by rw [hp _ _ s1 s2 rev ph]; exact hpk⟩
  refine ⟨?_, hAny⟩
  unfold isTargetPair
  rw [ht, htr, hti]
  by_cases hnt : (!ds.st.tested) = true
  · simp [hnt]
  · rw [ite_eq_right hnt, ite_eq_right hnt]
    cases ds.st.testRole
    · simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hi : (ds.st.testIdx != iStar) = true
      · simp [hi]
      · rw [ite_eq_right hi, ite_eq_right hi]
        by_cases hlt : ds.st.testIdx < s.alice.length
        · have hlt' : ds.st.testIdx < ds.st.alice.length := hAl ▸ hlt
          rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hlt']
          dsimp only
          obtain ⟨⟨_, _, s1, s2, _, _, _⟩, _⟩ := hA ds.st.testIdx hlt hlt'
          have hf := find?_zipIdx_map_snd_eq hBl
            (fun sl => sl.share1 == s.alice[ds.st.testIdx].share1 &&
              sl.share2 == s.alice[ds.st.testIdx].share2) fun k hk1 hk2 => by
                obtain ⟨⟨_, _, b1, b2, _, _, _⟩, _⟩ := hB k hk1 hk2; simp [b1, b2]
          simp only [s1, s2] at hf ⊢
          cases h1f : s.bob.zipIdx.find? (fun x =>
              x.1.share1 == ds.st.alice[ds.st.testIdx].share1 &&
                x.1.share2 == ds.st.alice[ds.st.testIdx].share2) with
          | none =>
            cases h2f : ds.st.bob.zipIdx.find? (fun x =>
                x.1.share1 == ds.st.alice[ds.st.testIdx].share1 &&
                  x.1.share2 == ds.st.alice[ds.st.testIdx].share2) with
            | none => rfl
            | some _ => simp only [h1f, h2f, Option.map_none, Option.map_some] at hf; cases hf
          | some x1 =>
            cases h2f : ds.st.bob.zipIdx.find? (fun x =>
                x.1.share1 == ds.st.alice[ds.st.testIdx].share1 &&
                  x.1.share2 == ds.st.alice[ds.st.testIdx].share2) with
            | none => simp only [h1f, h2f, Option.map_none, Option.map_some] at hf; cases hf
            | some x2 =>
              simp only [h1f, h2f, Option.map_some, Option.some.injEq] at hf
              simp only [hf]
        · have hlt' : ¬ ds.st.testIdx < ds.st.alice.length := hAl ▸ hlt
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt),
            List.getElem?_eq_none (Nat.le_of_not_lt hlt')]
    · simp only [show (Role.right == .left) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      by_cases hj : (ds.st.testIdx != jStar) = true
      · simp [hj]
      · rw [ite_eq_right hj, ite_eq_right hj]
        by_cases hlt : ds.st.testIdx < s.bob.length
        · have hlt' : ds.st.testIdx < ds.st.bob.length := hBl ▸ hlt
          rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hlt']
          dsimp only
          obtain ⟨⟨_, _, s1, _, _, _, _⟩, _⟩ := hB ds.st.testIdx hlt hlt'
          have hf := find?_zipIdx_map_snd_eq hAl
            (fun sl => sl.share1 == s.bob[ds.st.testIdx].share1) fun k hk1 hk2 => by
              obtain ⟨⟨_, _, a1, _, _, _, _⟩, _⟩ := hA k hk1 hk2; simp [a1]
          simp only [s1] at hf ⊢
          cases h1f : s.alice.zipIdx.find? (fun x =>
              x.1.share1 == ds.st.bob[ds.st.testIdx].share1) with
          | none =>
            cases h2f : ds.st.alice.zipIdx.find? (fun x =>
                x.1.share1 == ds.st.bob[ds.st.testIdx].share1) with
            | none => rfl
            | some _ => simp only [h1f, h2f, Option.map_none, Option.map_some] at hf; cases hf
          | some x1 =>
            cases h2f : ds.st.alice.zipIdx.find? (fun x =>
                x.1.share1 == ds.st.bob[ds.st.testIdx].share1) with
            | none => simp only [h1f, h2f, Option.map_none, Option.map_some] at hf; cases hf
            | some x2 =>
              simp only [h1f, h2f, Option.map_some, Option.some.injEq] at hf
              simp only [hf]
        · have hlt' : ¬ ds.st.testIdx < ds.st.bob.length := hBl ▸ hlt
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt),
            List.getElem?_eq_none (Nat.le_of_not_lt hlt')]

private theorem ddhCpl_step_sendInit (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (iStar jStar : ℕ) (ideal : Bool)
    (α β γ : ZMod (F.order d)) (req : List Bool) (s : BR93State) (ds : DDHSimState)
    (hr : ddhCplRel F n d pkA skA pkB skB iStar jStar ideal α β γ s ds) :
    ddhCplStepProp F S n d pkA skA pkB skB iStar jStar ideal α β γ (.sendInit, req) s ds := by
  let ctx := ddhCplCtx F n d pkA skA pkB skB iStar jStar ideal α β γ
  let h1 := simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal
    (PMF.pure α) (PMF.pure β) (PMF.pure γ)
  let h2 : BR93Op × List Bool → StateT DDHSimState PMF (List Bool) :=
    fun q ds => ProbComp.eval (ddhSimHandler F S ctx q ds)
  obtain ⟨hinv1, hinv2, hab, hbad1, hbad2, hcA, hcB, ht, htr, hti, hAl, hBl, hA, hB,
    hAUW, hBUW⟩ := hr
  by_cases hi : s.alice.length = iStar
  · have hi2 : ds.st.alice.length = iStar := hAl.symm.trans hi
    let payload := encSignedDHAuthPayload (.init pkA pkB ctx.uWord)
    have h1eq : h1 (.sendInit, req) s = (ProbComp.eval (S.sign skA payload)).map fun sigA =>
        let msg1 := encSignedDHWireMsg ⟨ctx.uWord, sigA⟩
        (msg1, { s with alice := s.alice ++
          [⟨encNat α.val, msg1, [], ctx.uWord, [], .running, [], false⟩] }) := by
      simp only [h1, simPreChallenger, hi, beq_self_eq_true, ↓reduceIte, PMF.pure_map,
        PMF.pure_bind, F.smul_encode, ZMod.natCast_zmod_val, ctx, ddhCplCtx, payload]
    have h2eq : h2 (.sendInit, req) ds = (ProbComp.eval (S.sign skA payload)).map fun sigA =>
        let msg1 := encSignedDHWireMsg ⟨ctx.uWord, sigA⟩
        (msg1, { ds with st := { ds.st with alice := ds.st.alice ++
          [⟨[], msg1, [], ctx.uWord, [], .running, [], false⟩] } }) := by
      simp only [h2, ddhSimHandler, hab, Bool.false_eq_true, ↓reduceIte,
        show (BR93Op.sendInit == .getParams) = false from rfl, beq_self_eq_true, hi2,
        ProbComp.eval_bind, ProbComp.eval_pure, ctx, ddhCplCtx, payload, PMF.map, Function.comp_def]
    left
    refine ⟨(ProbComp.eval (S.sign skA payload)).map fun sigA =>
        let msg1 := encSignedDHWireMsg ⟨ctx.uWord, sigA⟩
        (msg1,
          { s with alice := s.alice ++
            [⟨encNat α.val, msg1, [], ctx.uWord, [], .running, [], false⟩] },
          { ds with st := { ds.st with alice := ds.st.alice ++
            [⟨[], msg1, [], ctx.uWord, [], .running, [], false⟩] } }),
      by change _ = h1 _ _; simp [h1eq, PMF.map_comp, Function.comp_def],
      by change _ = h2 _ _; simp [h2eq, PMF.map_comp, Function.comp_def], fun a' s' ds' hm => ?_⟩
    rw [PMF.mem_support_map_iff] at hm
    rcases hm with ⟨sigA, hsigA, heq⟩; cases heq
    let msg1 := encSignedDHWireMsg ⟨ctx.uWord, sigA⟩
    let s1' : BR93State := { s with alice := s.alice ++
      [⟨encNat α.val, msg1, [], ctx.uWord, [], .running, [], false⟩] }
    let ds1' : DDHSimState := { ds with st := { ds.st with alice := ds.st.alice ++
      [⟨[], msg1, [], ctx.uWord, [], .running, [], false⟩] } }
    have h1m : (msg1, s1') ∈ (h1 (.sendInit, req) s).support := by
      rw [h1eq, PMF.mem_support_map_iff]; exact ⟨sigA, hsigA, rfl⟩
    have h2m : (msg1, ds1') ∈ (h2 (.sendInit, req) ds).support := by
      rw [h2eq, PMF.mem_support_map_iff]; exact ⟨sigA, hsigA, rfl⟩
    have hinv1' := br93AuthInv_pres_pre F S n d pkA skA pkB skB iStar jStar ideal α β γ
      (.sendInit, req) s hinv1 _ _ h1m
    have hinv2' := ddhAuthInv_pres F S ctx (.sendInit, req) ds hinv2 _ _ h2m
    have hAUWf : ds.aliceUsedW = false := by
      cases h : ds.aliceUsedW with
      | false => rfl
      | true => have := hAUW h; omega
    have hbad1' : ddhCplBad1 ctx.uWord ctx.vWord iStar jStar s1' = false := by
      simp only [ddhCplBad1, Bool.or_eq_false_iff, s1'] at hbad1 ⊢
      refine ⟨⟨ddhCpl_bad1_test_step F S n d pkA skA pkB skB iStar jStar ideal α β γ
        hinv1 hbad1.1.1 h1m rfl, ?_⟩, hbad1.2⟩
      rw [List.getElem?_append_right (by omega)]; simp [hi]
    have hbad2' : ddhCplBad2 iStar jStar ds1' = false :=
      ddhCpl_bad2_step F S ctx hinv2 hab hbad2 h2m hab rfl
    left
    refine ⟨hinv1', hinv2', hab, hbad1', hbad2', hcA, hcB, ht, htr, hti, by simp [hAl], hBl,
      fun k hk1 hk2 => ?_, hB, fun h => by simp [hAUWf] at h, hBUW⟩
    by_cases hklt : k < s.alice.length
    · have hklt2 : k < ds.st.alice.length := hAl ▸ hklt
      simp only [List.getElem_append_left hklt, List.getElem_append_left hklt2]
      exact hA k hklt hklt2
    · have hkeq : k = iStar := by simp at hk1; omega
      subst hkeq
      simp only [List.getElem_append_right (Nat.le_of_eq hi),
        List.getElem_append_right (Nat.le_of_eq hi2), hi, hi2, Nat.sub_self,
        List.getElem_cons_zero]
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩,
        fun hne => (hne rfl).elim,
        fun _ => ⟨trivial, (fun h => by cases h), (fun h => by rw [hAUWf] at h; cases h)⟩⟩
  · have hi1 : (s.alice.length == iStar) = false := beq_false_of_ne hi
    have hi2 : (ds.st.alice.length == iStar) = false := beq_false_of_ne (hAl ▸ hi)
    have h1eq : h1 (.sendInit, req) s = (ProbComp.eval (F.sampleExp n d)).bind fun exp =>
        let shareX := F.smul (d, exp, F.encode d (F.generator d))
        let payload := encSignedDHAuthPayload (.init pkA pkB shareX)
        (ProbComp.eval (S.sign skA payload)).map fun sigA =>
          let msg1 := encSignedDHWireMsg ⟨shareX, sigA⟩
          (msg1, { s with alice := s.alice ++
            [⟨encNat exp, msg1, [], shareX, [], .running, [], false⟩] }) := by
      simp only [h1, simPreChallenger, hi1, Bool.false_eq_true, ↓reduceIte]
    have h2eq : h2 (.sendInit, req) ds = (ProbComp.eval (F.sampleExp n d)).bind fun exp =>
        let shareX := F.smul (d, exp, F.encode d (F.generator d))
        let payload := encSignedDHAuthPayload (.init pkA pkB shareX)
        (ProbComp.eval (S.sign skA payload)).map fun sigA =>
          let msg1 := encSignedDHWireMsg ⟨shareX, sigA⟩
          (msg1, { ds with st := { ds.st with alice := ds.st.alice ++
            [⟨encNat exp, msg1, [], shareX, [], .running, [], false⟩] } }) := by
      simp only [h2, ddhSimHandler, hab, Bool.false_eq_true, ↓reduceIte,
        show (BR93Op.sendInit == .getParams) = false from rfl, beq_self_eq_true, hi2,
        ProbComp.eval_bind, ProbComp.eval_pure, ctx, ddhCplCtx, PMF.map, Function.comp_def]
    left
    refine ⟨(ProbComp.eval (F.sampleExp n d)).bind fun exp =>
        let shareX := F.smul (d, exp, F.encode d (F.generator d))
        let payload := encSignedDHAuthPayload (.init pkA pkB shareX)
        (ProbComp.eval (S.sign skA payload)).map fun sigA =>
          let msg1 := encSignedDHWireMsg ⟨shareX, sigA⟩
          (msg1,
            { s with alice := s.alice ++
              [⟨encNat exp, msg1, [], shareX, [], .running, [], false⟩] },
            { ds with st := { ds.st with alice := ds.st.alice ++
              [⟨encNat exp, msg1, [], shareX, [], .running, [], false⟩] } }),
      by change _ = h1 _ _; simp [h1eq, PMF.map_bind, PMF.map_comp, Function.comp_def],
      by change _ = h2 _ _; simp [h2eq, PMF.map_bind, PMF.map_comp, Function.comp_def],
      fun a' s' ds' hm => ?_⟩
    rw [PMF.mem_support_bind_iff] at hm; rcases hm with ⟨exp, hexp, hm⟩
    rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨sigA, hsigA, heq⟩; cases heq
    let shareX := F.smul (d, exp, F.encode d (F.generator d))
    let msg1 := encSignedDHWireMsg ⟨shareX, sigA⟩
    let s1' : BR93State := { s with alice := s.alice ++
      [⟨encNat exp, msg1, [], shareX, [], .running, [], false⟩] }
    let ds1' : DDHSimState := { ds with st := { ds.st with alice := ds.st.alice ++
      [⟨encNat exp, msg1, [], shareX, [], .running, [], false⟩] } }
    have h1m : (msg1, s1') ∈ (h1 (.sendInit, req) s).support := by
      rw [h1eq, PMF.mem_support_bind_iff]
      exact ⟨exp, hexp, (PMF.mem_support_map_iff _ _ _).mpr ⟨sigA, hsigA, rfl⟩⟩
    have h2m : (msg1, ds1') ∈ (h2 (.sendInit, req) ds).support := by
      rw [h2eq, PMF.mem_support_bind_iff]
      exact ⟨exp, hexp, (PMF.mem_support_map_iff _ _ _).mpr ⟨sigA, hsigA, rfl⟩⟩
    have hinv1' := br93AuthInv_pres_pre F S n d pkA skA pkB skB iStar jStar ideal α β γ
      (.sendInit, req) s hinv1 _ _ h1m
    have hinv2' := ddhAuthInv_pres F S ctx (.sendInit, req) ds hinv2 _ _ h2m
    have hbad1' : ddhCplBad1 ctx.uWord ctx.vWord iStar jStar s1' = false := by
      simp only [ddhCplBad1, Bool.or_eq_false_iff, s1'] at hbad1 ⊢
      refine ⟨⟨ddhCpl_bad1_test_step F S n d pkA skA pkB skB iStar jStar ideal α β γ
        hinv1 hbad1.1.1 h1m rfl, ?_⟩, hbad1.2⟩
      by_cases hiLt : iStar < s.alice.length
      · rw [List.getElem?_append_left hiLt]; exact hbad1.1.2
      · rw [List.getElem?_eq_none (by simp; omega)]
    have hbad2' : ddhCplBad2 iStar jStar ds1' = false :=
      ddhCpl_bad2_step F S ctx hinv2 hab hbad2 h2m hab rfl
    left
    refine ⟨hinv1', hinv2', hab, hbad1', hbad2', hcA, hcB, ht, htr, hti, by simp [hAl], hBl,
      fun k hk1 hk2 => ?_, hB, fun h => by have := hAUW h; simp; omega, hBUW⟩
    by_cases hklt : k < s.alice.length
    · have hklt2 : k < ds.st.alice.length := hAl ▸ hklt
      simp only [List.getElem_append_left hklt, List.getElem_append_left hklt2]
      exact hA k hklt hklt2
    · have hkeq : k = s.alice.length := by simp at hk1; omega
      subst hkeq
      simp only [List.getElem_append_right le_rfl,
        List.getElem_append_right (Nat.le_of_eq hAl), hAl, Nat.sub_self,
        List.getElem_cons_zero]
      have hof : ofBits (encNat exp) = exp := Decoder.nat.decode_enc exp
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩,
        fun _ => ⟨trivial, by rw [hof]⟩, fun he => (hi (hAl.trans he)).elim⟩

private theorem ddhCpl_step_sendRespond (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (iStar jStar : ℕ) (ideal : Bool)
    (α β γ : ZMod (F.order d)) (req : List Bool) (s : BR93State) (ds : DDHSimState)
    (hr : ddhCplRel F n d pkA skA pkB skB iStar jStar ideal α β γ s ds) :
    ddhCplStepProp F S n d pkA skA pkB skB iStar jStar ideal α β γ (.sendRespond, req) s ds := by
  let ctx := ddhCplCtx F n d pkA skA pkB skB iStar jStar ideal α β γ
  let h1 := simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal
    (PMF.pure α) (PMF.pure β) (PMF.pure γ)
  let h2 : BR93Op × List Bool → StateT DDHSimState PMF (List Bool) :=
    fun q ds => ProbComp.eval (ddhSimHandler F S ctx q ds)
  have hAnyEq := (ddhCpl_rel_agree F n d pkA skA pkB skB iStar jStar ideal α β γ hr).2
  obtain ⟨hinv1, hinv2, hab, hbad1, hbad2, hcA, hcB, ht, htr, hti, hAl, hBl, hA, hB,
    hAUW, hBUW⟩ := hr
  set w := decSignedDHWireMsg.decode req with hw
  have hAnyW : (s.alice.any fun a => a.share1 == w.share) =
      (ds.st.alice.any fun a => a.share1 == w.share) :=
    (hAnyEq (fun a => a.share1 == w.share) fun a b s1 _ _ _ => by rw [s1]).1
  by_cases hver : (encSignedDHWireMsg w == req &&
      S.verify pkA (encSignedDHAuthPayload (.init pkA pkB w.share)) w.sig) = true
  · by_cases hany : (s.alice.any fun a => a.share1 == w.share) = true
    · have hok2 : (encSignedDHWireMsg w == req &&
          S.verify pkA (encSignedDHAuthPayload (.init pkA pkB w.share)) w.sig &&
          (ds.st.alice.any fun a => a.share1 == w.share)) = true := by
        simp only [Bool.and_eq_true, ← hAnyW] at hver ⊢; exact ⟨hver, hany⟩
      by_cases hj : s.bob.length = jStar
      · have hj2 : ds.st.bob.length = jStar := hBl.symm.trans hj
        let payload := encSignedDHAuthPayload (.respond pkA pkB w.share ctx.vWord)
        let usedW := w.share == ctx.uWord
        let key2 := if usedW then ctx.wWord
          else match ds.st.alice.zipIdx.find? fun p =>
              p.1.share1 == w.share && p.2 != iStar with
            | some p => F.smul (d, ofBits p.1.ephState, ctx.vWord)
            | none => []
        have hKeyMatch : usedW = false → F.smul (d, β.val, w.share) = key2 := by
          intro hnu
          have hneU : w.share ≠ ctx.uWord := by
            simp only [usedW, beq_eq_false_iff_ne] at hnu; exact hnu
          have hFind : ∃ p, (ds.st.alice.zipIdx.find? fun p =>
              p.1.share1 == w.share && p.2 != iStar) = some p := by
            cases hf : ds.st.alice.zipIdx.find? fun p =>
                p.1.share1 == w.share && p.2 != iStar with
            | some p => exact ⟨p, rfl⟩
            | none =>
              rw [hAnyW, List.any_eq_true] at hany
              rcases hany with ⟨aSl, haMem, haSh⟩
              rw [List.mem_iff_getElem] at haMem
              rcases haMem with ⟨k, hk2, rfl⟩
              have hk1 : k < s.alice.length := hAl.symm ▸ hk2
              have hki : k ≠ iStar := by
                intro heq; subst heq
                have hEqS1 := (hA k hk1 hk2).1.2.2.1
                rw [hinv1.2.2.1 hk1] at hEqS1
                simp only [beq_iff_eq] at haSh
                exact hneU (haSh.symm.trans hEqS1.symm)
              have hmemZ : (ds.st.alice[k], k) ∈ ds.st.alice.zipIdx := by
                rw [List.mem_iff_getElem]; exact ⟨k, by simp [hk2], by simp⟩
              have hNone := List.find?_eq_none.mp hf _ hmemZ
              simp [haSh, hki] at hNone
          rcases hFind with ⟨⟨aSl, k⟩, hfind⟩
          obtain ⟨hk2, haEq, hpred⟩ := spec_of_find?_zipIdx_eq_some hfind
          have hk1 : k < s.alice.length := hAl.symm ▸ hk2
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hpred
          obtain ⟨⟨_, _, hs1, _, _, _, _⟩, hneK, _⟩ := hA k hk1 hk2
          obtain ⟨hephEq, hsmulEq⟩ := hneK hpred.2
          have hWsh : w.share = F.encode d
              ((ofBits aSl.ephState : ZMod (F.order d)) • F.generator d) := by
            rw [← hpred.1, ← haEq, ← hs1, hsmulEq, hephEq, F.smul_encode]
          dsimp only [key2]
          rw [hnu, ite_eq_right Bool.false_ne_true, hfind]
          dsimp only
          rw [hWsh]
          simp only [ctx, ddhCplCtx, F.smul_encode, ZMod.natCast_zmod_val, smul_smul, mul_comm]
        have h1eq : h1 (.sendRespond, req) s =
            (ProbComp.eval (S.sign skB payload)).map fun sigB =>
              let msg2 := encSignedDHWireMsg ⟨ctx.vWord, sigB⟩
              let slot : BR93Slot :=
                ⟨[], req, msg2, w.share, ctx.vWord, .finished,
                  F.smul (d, β.val, w.share), false⟩
              (encBR93RespondReply ⟨msg2, true⟩, { s with bob := s.bob ++ [slot] }) := by
          simp only [h1, simPreChallenger, ← hw, hver, ↓reduceIte, hany, Bool.not_true,
            Bool.false_eq_true, hj, beq_self_eq_true, PMF.pure_map, PMF.pure_bind,
            F.smul_encode, ZMod.natCast_zmod_val, ctx, ddhCplCtx, payload]
        have h2eq : h2 (.sendRespond, req) ds =
            (ProbComp.eval (S.sign skB payload)).map fun sigB =>
              let msg2 := encSignedDHWireMsg ⟨ctx.vWord, sigB⟩
              let slot : BR93Slot :=
                ⟨[], req, msg2, w.share, ctx.vWord, .finished, key2, false⟩
              (encBR93RespondReply ⟨msg2, true⟩,
                { ds with
                  st := { ds.st with bob := ds.st.bob ++ [slot] }
                  bobUsedW := ds.bobUsedW || usedW }) := by
          simp only [h2, ddhSimHandler, hab, Bool.false_eq_true, ↓reduceIte,
            show (BR93Op.sendRespond == .getParams) = false from rfl,
            show (BR93Op.sendRespond == .sendInit) = false from rfl, beq_self_eq_true,
            ← hw, ctx, ddhCplCtx, hok2, hj2, ProbComp.eval_bind, ProbComp.eval_pure,
            payload, usedW, key2, PMF.map, Function.comp_def]
          rfl
        left
        refine ⟨(ProbComp.eval (S.sign skB payload)).map fun sigB =>
            let msg2 := encSignedDHWireMsg ⟨ctx.vWord, sigB⟩
            (encBR93RespondReply ⟨msg2, true⟩,
              { s with bob := s.bob ++
                [⟨[], req, msg2, w.share, ctx.vWord, .finished,
                  F.smul (d, β.val, w.share), false⟩] },
              { ds with
                st := { ds.st with bob := ds.st.bob ++
                  [⟨[], req, msg2, w.share, ctx.vWord, .finished, key2, false⟩] }
                bobUsedW := ds.bobUsedW || usedW }),
          by change _ = h1 _ _; simp [h1eq, PMF.map_comp, Function.comp_def],
          by change _ = h2 _ _; simp [h2eq, PMF.map_comp, Function.comp_def],
          fun a' s' ds' hm => ?_⟩
        rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨sigB, hsigB, heq⟩; cases heq
        let msg2 := encSignedDHWireMsg ⟨ctx.vWord, sigB⟩
        let s1' : BR93State := { s with bob := s.bob ++
          [⟨[], req, msg2, w.share, ctx.vWord, .finished, F.smul (d, β.val, w.share), false⟩] }
        let ds1' : DDHSimState :=
          { ds with
            st := { ds.st with bob := ds.st.bob ++
              [⟨[], req, msg2, w.share, ctx.vWord, .finished, key2, false⟩] }
            bobUsedW := ds.bobUsedW || usedW }
        have h1m : (encBR93RespondReply ⟨msg2, true⟩, s1') ∈
            (h1 (.sendRespond, req) s).support := by
          rw [h1eq, PMF.mem_support_map_iff]; exact ⟨sigB, hsigB, rfl⟩
        have h2m : (encBR93RespondReply ⟨msg2, true⟩, ds1') ∈
            (h2 (.sendRespond, req) ds).support := by
          rw [h2eq, PMF.mem_support_map_iff]; exact ⟨sigB, hsigB, rfl⟩
        have hinv1' := br93AuthInv_pres_pre F S n d pkA skA pkB skB iStar jStar ideal α β γ
          (.sendRespond, req) s hinv1 _ _ h1m
        have hinv2' := ddhAuthInv_pres F S ctx (.sendRespond, req) ds hinv2 _ _ h2m
        have hBUWf : ds.bobUsedW = false := by
          cases h : ds.bobUsedW with
          | false => rfl
          | true => have := hBUW h; omega
        have hbad1' : ddhCplBad1 ctx.uWord ctx.vWord iStar jStar s1' = false := by
          simp only [ddhCplBad1, Bool.or_eq_false_iff, s1'] at hbad1 ⊢
          refine ⟨⟨ddhCpl_bad1_test_step F S n d pkA skA pkB skB iStar jStar ideal α β γ
            hinv1 hbad1.1.1 h1m rfl, hbad1.1.2⟩, ?_⟩
          rw [List.getElem?_append_right (by omega)]; simp [hj]
        have hbad2' : ddhCplBad2 iStar jStar ds1' = false :=
          ddhCpl_bad2_step F S ctx hinv2 hab hbad2 h2m hab rfl
        left
        refine ⟨hinv1', hinv2', hab, hbad1', hbad2', hcA, hcB, ht, htr, hti, hAl, by simp [hBl],
          hA, fun k hk1 hk2 => ?_, hAUW, fun _ => by simp; omega⟩
        by_cases hklt : k < s.bob.length
        · have hklt2 : k < ds.st.bob.length := hBl ▸ hklt
          have hkne : (k == jStar) = false := beq_false_of_ne (by omega)
          simp only [List.getElem_append_left hklt, List.getElem_append_left hklt2,
            hkne, Bool.false_and]
          obtain ⟨hsl, hne, _⟩ := hB k hklt hklt2
          exact ⟨by simpa [hkne] using hsl, hne, fun he => by omega⟩
        · have hkeq : k = jStar := by simp at hk1; omega
          subst hkeq
          simp only [List.getElem_append_right (Nat.le_of_eq hj),
            List.getElem_append_right (Nat.le_of_eq hj2), hj, hj2, Nat.sub_self,
            List.getElem_cons_zero, beq_self_eq_true, Bool.true_and, hBUWf, Bool.false_or]
          refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun hnu => hKeyMatch hnu⟩,
            fun hne => (hne rfl).elim, fun _ => ⟨fun hwU => ?_, fun huT =>
              beq_iff_eq.mp huT⟩⟩
          have huT : usedW = true := by simp [usedW, hwU, ctx]
          refine ⟨huT, by simp [key2, huT, ctx], ?_⟩
          rw [hwU]
          simp only [ddhCplCtx, F.smul_encode, ZMod.natCast_zmod_val, smul_smul, mul_comm]
      · have hj1 : (s.bob.length == jStar) = false := beq_false_of_ne hj
        have hj2 : (ds.st.bob.length == jStar) = false := beq_false_of_ne (hBl ▸ hj)
        have h1eq : h1 (.sendRespond, req) s =
            (ProbComp.eval (F.sampleExp n d)).bind fun exp =>
              let shareY := F.smul (d, exp, F.encode d (F.generator d))
              let payload := encSignedDHAuthPayload (.respond pkA pkB w.share shareY)
              (ProbComp.eval (S.sign skB payload)).map fun sigB =>
                let msg2 := encSignedDHWireMsg ⟨shareY, sigB⟩
                let slot : BR93Slot :=
                  ⟨[], req, msg2, w.share, shareY, .finished,
                    F.smul (d, exp, w.share), false⟩
                (encBR93RespondReply ⟨msg2, true⟩, { s with bob := s.bob ++ [slot] }) := by
          simp only [h1, simPreChallenger, ← hw, hver, ↓reduceIte, hany, Bool.not_true,
            Bool.false_eq_true, hj1]
        have h2eq : h2 (.sendRespond, req) ds =
            (ProbComp.eval (F.sampleExp n d)).bind fun exp =>
              let shareY := F.smul (d, exp, F.encode d (F.generator d))
              let payload := encSignedDHAuthPayload (.respond pkA pkB w.share shareY)
              (ProbComp.eval (S.sign skB payload)).map fun sigB =>
                let msg2 := encSignedDHWireMsg ⟨shareY, sigB⟩
                let slot : BR93Slot :=
                  ⟨encNat exp, req, msg2, w.share, shareY, .finished,
                    F.smul (d, exp, w.share), false⟩
                (encBR93RespondReply ⟨msg2, true⟩,
                  { ds with st := { ds.st with bob := ds.st.bob ++ [slot] } }) := by
          simp only [h2, ddhSimHandler, hab, Bool.false_eq_true, ↓reduceIte,
            show (BR93Op.sendRespond == .getParams) = false from rfl,
            show (BR93Op.sendRespond == .sendInit) = false from rfl, beq_self_eq_true,
            ← hw, ctx, ddhCplCtx, hok2, hj2, ProbComp.eval_bind, ProbComp.eval_pure,
            PMF.map, Function.comp_def]
        left
        refine ⟨(ProbComp.eval (F.sampleExp n d)).bind fun exp =>
            let shareY := F.smul (d, exp, F.encode d (F.generator d))
            let payload := encSignedDHAuthPayload (.respond pkA pkB w.share shareY)
            (ProbComp.eval (S.sign skB payload)).map fun sigB =>
              let msg2 := encSignedDHWireMsg ⟨shareY, sigB⟩
              (encBR93RespondReply ⟨msg2, true⟩,
                { s with bob := s.bob ++
                  [⟨[], req, msg2, w.share, shareY, .finished,
                    F.smul (d, exp, w.share), false⟩] },
                { ds with st := { ds.st with bob := ds.st.bob ++
                  [⟨encNat exp, req, msg2, w.share, shareY, .finished,
                    F.smul (d, exp, w.share), false⟩] } }),
          by change _ = h1 _ _; simp [h1eq, PMF.map_bind, PMF.map_comp, Function.comp_def],
          by change _ = h2 _ _; simp [h2eq, PMF.map_bind, PMF.map_comp, Function.comp_def],
          fun a' s' ds' hm => ?_⟩
        rw [PMF.mem_support_bind_iff] at hm; rcases hm with ⟨exp, hexp, hm⟩
        rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨sigB, hsigB, heq⟩; cases heq
        let shareY := F.smul (d, exp, F.encode d (F.generator d))
        let msg2 := encSignedDHWireMsg ⟨shareY, sigB⟩
        let s1' : BR93State := { s with bob := s.bob ++
          [⟨[], req, msg2, w.share, shareY, .finished, F.smul (d, exp, w.share), false⟩] }
        let ds1' : DDHSimState :=
          { ds with st := { ds.st with bob := ds.st.bob ++
            [⟨encNat exp, req, msg2, w.share, shareY, .finished,
              F.smul (d, exp, w.share), false⟩] } }
        have h1m : (encBR93RespondReply ⟨msg2, true⟩, s1') ∈
            (h1 (.sendRespond, req) s).support := by
          rw [h1eq, PMF.mem_support_bind_iff]
          exact ⟨exp, hexp, (PMF.mem_support_map_iff _ _ _).mpr ⟨sigB, hsigB, rfl⟩⟩
        have h2m : (encBR93RespondReply ⟨msg2, true⟩, ds1') ∈
            (h2 (.sendRespond, req) ds).support := by
          rw [h2eq, PMF.mem_support_bind_iff]
          exact ⟨exp, hexp, (PMF.mem_support_map_iff _ _ _).mpr ⟨sigB, hsigB, rfl⟩⟩
        have hinv1' := br93AuthInv_pres_pre F S n d pkA skA pkB skB iStar jStar ideal α β γ
          (.sendRespond, req) s hinv1 _ _ h1m
        have hinv2' := ddhAuthInv_pres F S ctx (.sendRespond, req) ds hinv2 _ _ h2m
        have hbad1' : ddhCplBad1 ctx.uWord ctx.vWord iStar jStar s1' = false := by
          simp only [ddhCplBad1, Bool.or_eq_false_iff, s1'] at hbad1 ⊢
          refine ⟨⟨ddhCpl_bad1_test_step F S n d pkA skA pkB skB iStar jStar ideal α β γ
            hinv1 hbad1.1.1 h1m rfl, hbad1.1.2⟩, ?_⟩
          by_cases hjLt : jStar < s.bob.length
          · rw [List.getElem?_append_left hjLt]; exact hbad1.2
          · rw [List.getElem?_eq_none (by simp; omega)]
        have hbad2' : ddhCplBad2 iStar jStar ds1' = false :=
          ddhCpl_bad2_step F S ctx hinv2 hab hbad2 h2m hab rfl
        left
        refine ⟨hinv1', hinv2', hab, hbad1', hbad2', hcA, hcB, ht, htr, hti, hAl, by simp [hBl],
          hA, fun k hk1 hk2 => ?_, hAUW, fun h => by have := hBUW h; simp; omega⟩
        by_cases hklt : k < s.bob.length
        · have hklt2 : k < ds.st.bob.length := hBl ▸ hklt
          simp only [List.getElem_append_left hklt, List.getElem_append_left hklt2]
          exact hB k hklt hklt2
        · have hkeq : k = s.bob.length := by simp at hk1; omega
          subst hkeq
          simp only [List.getElem_append_right le_rfl,
            List.getElem_append_right (Nat.le_of_eq hBl), hBl, Nat.sub_self,
            List.getElem_cons_zero]
          have hof : ofBits (encNat exp) = exp := Decoder.nat.decode_enc exp
          refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩,
            fun _ => by rw [hof], fun he => (hj (hBl.trans he)).elim⟩
    · have hnok2 : ¬ ((encSignedDHWireMsg w == req &&
          S.verify pkA (encSignedDHAuthPayload (.init pkA pkB w.share)) w.sig &&
          (ds.st.alice.any fun a => a.share1 == w.share)) = true) := by
        simp only [Bool.and_eq_true, ← hAnyW]; intro h; exact hany h.2
      have hnof : (!(s.alice.any fun a => a.share1 == w.share)) = true := by
        simp [Bool.eq_false_iff.mpr hany]
      exact ddhCpl_pure_step F S n d pkA skA pkB skB iStar jStar ideal α β γ
        (.sendRespond, req) s ds (encBR93RespondReply ⟨[], false⟩) s ds
        (by simp only [simPreChallenger, ← hw, hver, hnof, ↓reduceIte])
        (by simp only [ddhSimHandler, hab, Bool.false_eq_true, ↓reduceIte,
          show (BR93Op.sendRespond == .getParams) = false from rfl,
          show (BR93Op.sendRespond == .sendInit) = false from rfl, beq_self_eq_true,
          ← hw, ddhCplCtx, ite_eq_right hnok2, ProbComp.eval_pure])
        (Or.inl ⟨hinv1, hinv2, hab, hbad1, hbad2, hcA, hcB, ht, htr, hti, hAl, hBl,
          hA, hB, hAUW, hBUW⟩)
  · have hnok2 : ¬ ((encSignedDHWireMsg w == req &&
        S.verify pkA (encSignedDHAuthPayload (.init pkA pkB w.share)) w.sig &&
        (ds.st.alice.any fun a => a.share1 == w.share)) = true) := by
      simp only [Bool.and_eq_true]
      intro h; exact hver (Bool.and_eq_true_iff.mpr h.1)
    exact ddhCpl_pure_step F S n d pkA skA pkB skB iStar jStar ideal α β γ
      (.sendRespond, req) s ds (encBR93RespondReply ⟨[], false⟩) s ds
      (by simp only [simPreChallenger, ← hw, ite_eq_right hver])
      (by simp only [ddhSimHandler, hab, Bool.false_eq_true, ↓reduceIte,
        show (BR93Op.sendRespond == .getParams) = false from rfl,
        show (BR93Op.sendRespond == .sendInit) = false from rfl, beq_self_eq_true,
        ← hw, ddhCplCtx, ite_eq_right hnok2, ProbComp.eval_pure])
      (Or.inl ⟨hinv1, hinv2, hab, hbad1, hbad2, hcA, hcB, ht, htr, hti, hAl, hBl,
        hA, hB, hAUW, hBUW⟩)

private theorem ddhCpl_step_sendFinish (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (iStar jStar : ℕ) (ideal : Bool)
    (α β γ : ZMod (F.order d)) (req : List Bool) (s : BR93State) (ds : DDHSimState)
    (hr : ddhCplRel F n d pkA skA pkB skB iStar jStar ideal α β γ s ds) :
    ddhCplStepProp F S n d pkA skA pkB skB iStar jStar ideal α β γ (.sendFinish, req) s ds := by
  let ctx := ddhCplCtx F n d pkA skA pkB skB iStar jStar ideal α β γ
  let h1 := simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal
    (PMF.pure α) (PMF.pure β) (PMF.pure γ)
  let h2 : BR93Op × List Bool → StateT DDHSimState PMF (List Bool) :=
    fun q ds => ProbComp.eval (ddhSimHandler F S ctx q ds)
  have hAnyEq := (ddhCpl_rel_agree F n d pkA skA pkB skB iStar jStar ideal α β γ hr).2
  obtain ⟨hinv1, hinv2, hab, hbad1, hbad2, hcA, hcB, ht, htr, hti, hAl, hBl, hA, hB,
    hAUW, hBUW⟩ := hr
  have hSame : ddhCplRel F n d pkA skA pkB skB iStar jStar ideal α β γ s ds :=
    ⟨hinv1, hinv2, hab, hbad1, hbad2, hcA, hcB, ht, htr, hti, hAl, hBl, hA, hB, hAUW, hBUW⟩
  set f := decBR93FinishReq.decode req with hf
  by_cases hlt : f.sessionIdx < s.alice.length
  · have hlt2 : f.sessionIdx < ds.st.alice.length := hAl ▸ hlt
    let sl1 := s.alice[f.sessionIdx]
    let sl2 := ds.st.alice[f.sessionIdx]
    have hget1 : s.alice[f.sessionIdx]? = some sl1 := List.getElem?_eq_getElem hlt
    have hget2 : ds.st.alice[f.sessionIdx]? = some sl2 := List.getElem?_eq_getElem hlt2
    obtain ⟨⟨hm1, _, hs1, _, hph, _, _⟩, hneI, heqI⟩ := hA f.sessionIdx hlt hlt2
    have hm1' : sl1.msg1 = sl2.msg1 := hm1
    by_cases hrun : (sl1.phase == .running) = true
    · have hrun2 : (sl2.phase == .running) = true := hph ▸ hrun
      set w1 := decSignedDHWireMsg.decode sl1.msg1 with hw1
      set w2 := decSignedDHWireMsg.decode f.message with hw2
      have hAnyB : (s.bob.any fun b => b.share1 == w1.share && b.share2 == w2.share) =
          (ds.st.bob.any fun b => b.share1 == w1.share && b.share2 == w2.share) :=
        (hAnyEq (fun b => b.share1 == w1.share && b.share2 == w2.share)
          fun a b s1 s2 _ _ => by rw [s1, s2]).2
      by_cases hver : (encSignedDHWireMsg w2 == f.message &&
          S.verify pkB (encSignedDHAuthPayload (.respond pkA pkB w1.share w2.share)) w2.sig) =
          true
      · by_cases hany : (s.bob.any fun b => b.share1 == w1.share && b.share2 == w2.share) = true
        · have hok2 : (encSignedDHWireMsg w2 == f.message &&
              S.verify pkB
                (encSignedDHAuthPayload (.respond pkA pkB w1.share w2.share)) w2.sig &&
              (ds.st.bob.any fun b => b.share1 == w1.share && b.share2 == w2.share)) = true := by
            simp only [Bool.and_eq_true, ← hAnyB] at hver ⊢; exact ⟨hver, hany⟩
          have hnof : ¬ ((true && !(s.bob.any fun b =>
              b.share1 == w1.share && b.share2 == w2.share)) = true) := by simp [hany]
          by_cases hi : f.sessionIdx = iStar
          · let usedW := w2.share == ctx.vWord
            let key1 := F.smul (d, ofBits sl1.ephState, w2.share)
            let key2 := if usedW then ctx.wWord
              else match ds.st.bob.zipIdx.find? fun p =>
                  p.1.share1 == w1.share && p.1.share2 == w2.share && p.2 != jStar with
                | some p => F.smul (d, ofBits p.1.ephState, ctx.uWord)
                | none => []
            obtain ⟨hephA, _, hAUWImp⟩ := heqI hi
            have hAUWf : ds.aliceUsedW = false := by
              cases h : ds.aliceUsedW with
              | false => rfl
              | true => have hfin := (hAUWImp h).1; simp [sl1, hfin] at hrun
            have hKeyMatch : usedW = false → key1 = key2 := by
              intro hnu
              have hneV : w2.share ≠ ctx.vWord := by
                simp only [usedW, beq_eq_false_iff_ne] at hnu; exact hnu
              have hFind : ∃ p, (ds.st.bob.zipIdx.find? fun p =>
                  p.1.share1 == w1.share && p.1.share2 == w2.share && p.2 != jStar) = some p := by
                cases hf' : ds.st.bob.zipIdx.find? fun p =>
                    p.1.share1 == w1.share && p.1.share2 == w2.share && p.2 != jStar with
                | some p => exact ⟨p, rfl⟩
                | none =>
                  rw [hAnyB, List.any_eq_true] at hany
                  rcases hany with ⟨bSl, hbMem, hbSh⟩
                  rw [List.mem_iff_getElem] at hbMem
                  rcases hbMem with ⟨k, hk2, rfl⟩
                  have hk1 : k < s.bob.length := hBl.symm ▸ hk2
                  simp only [Bool.and_eq_true, beq_iff_eq] at hbSh
                  have hkj : k ≠ jStar := by
                    intro heq; subst heq
                    have hEqS2 := (hB k hk1 hk2).1.2.2.2.1
                    rw [hinv1.2.2.2.1 hk1] at hEqS2
                    exact hneV (hbSh.2.symm.trans hEqS2.symm)
                  have hmemZ : (ds.st.bob[k], k) ∈ ds.st.bob.zipIdx := by
                    rw [List.mem_iff_getElem]; exact ⟨k, by simp [hk2], by simp⟩
                  have hNone := List.find?_eq_none.mp hf' _ hmemZ
                  simp [hbSh.1, hbSh.2, hkj] at hNone
              rcases hFind with ⟨⟨bSl, k⟩, hfind⟩
              obtain ⟨hk2, hbEq, hpred⟩ := spec_of_find?_zipIdx_eq_some hfind
              have hk1 : k < s.bob.length := hBl.symm ▸ hk2
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hpred
              obtain ⟨⟨_, _, _, bs2, _, _, _⟩, hneK, _⟩ := hB k hk1 hk2
              have hW2 : w2.share = F.encode d
                  ((ofBits bSl.ephState : ZMod (F.order d)) • F.generator d) := by
                rw [← hpred.1.2, ← hbEq, ← bs2, hneK hpred.2, F.smul_encode]
              dsimp only [key1, key2]
              rw [hnu, ite_eq_right Bool.false_ne_true, hfind]
              dsimp only
              rw [hW2]
              change F.smul (d, ofBits s.alice[f.sessionIdx].ephState, _) = _
              have hof : ofBits (encNat α.val) = α.val := Decoder.nat.decode_enc α.val
              rw [hephA, hof]
              simp only [ctx, ddhCplCtx, F.smul_encode, ZMod.natCast_zmod_val, smul_smul, mul_comm]
            let newSl1 : BR93Slot :=
              { sl1 with
                msg2 := f.message
                share2 := w2.share
                phase := .finished
                sessionKey := key1 }
            let newSl2 : BR93Slot :=
              { sl2 with
                msg2 := f.message
                share2 := w2.share
                phase := .finished
                sessionKey := key2 }
            let s' : BR93State := { s with alice := s.alice.set f.sessionIdx newSl1 }
            let ds' : DDHSimState :=
              { ds with
                st := { ds.st with alice := ds.st.alice.set f.sessionIdx newSl2 }
                aliceUsedW := ds.aliceUsedW || usedW }
            have h1eq : h1 (.sendFinish, req) s = PMF.pure (encBool true, s') := by
              simp only [h1, simPreChallenger, simBR93Challenger, ← hf, hget1, hrun,
                ← hw1, ← hw2, hver, ite_eq_right hnof, ↓reduceIte, s', newSl1, key1]
            have h2eq : h2 (.sendFinish, req) ds = PMF.pure (encBool true, ds') := by
              dsimp only [h2, ddhSimHandler]
              rw [ite_eq_right (by simp [hab]),
                ite_eq_right (show (BR93Op.sendFinish == .getParams) ≠ true by decide),
                ite_eq_right (show (BR93Op.sendFinish == .sendInit) ≠ true by decide),
                ite_eq_right (show (BR93Op.sendFinish == .sendRespond) ≠ true by decide),
                ite_eq_left (by decide)]
              simp only [← hf, hget2]
              simp only [hrun2, ← hm1', ← hw1, ← hw2, ctx, ddhCplCtx, hok2,
                ↓reduceIte, hi, beq_self_eq_true, ProbComp.eval_pure, ds', newSl2, usedW, key2]
              rfl
            have h1m : (encBool true, s') ∈ (h1 (.sendFinish, req) s).support := by simp [h1eq]
            have h2m : (encBool true, ds') ∈ (h2 (.sendFinish, req) ds).support := by simp [h2eq]
            have hinv1' := br93AuthInv_pres_pre F S n d pkA skA pkB skB iStar jStar ideal α β γ
              (.sendFinish, req) s hinv1 _ _ h1m
            have hinv2' := ddhAuthInv_pres F S ctx (.sendFinish, req) ds hinv2 _ _ h2m
            have hsl1Rev : sl1.revealed = false := by
              cases h : sl1.revealed with
              | false => rfl
              | true =>
                have hfin := (hinv1.2.1 sl1 (List.mem_of_getElem? hget1)).2.1 h
                simp [hfin] at hrun
            have hbad1' : ddhCplBad1 ctx.uWord ctx.vWord iStar jStar s' = false := by
              simp only [ddhCplBad1, Bool.or_eq_false_iff] at hbad1 ⊢
              refine ⟨⟨ddhCpl_bad1_test_step F S n d pkA skA pkB skB iStar jStar ideal α β γ
                hinv1 hbad1.1.1 h1m rfl, ?_⟩, hbad1.2⟩
              simp [s', newSl1, hi, List.getElem?_set_self (hi ▸ hlt), hsl1Rev]
            have hbad2' : ddhCplBad2 iStar jStar ds' = false :=
              ddhCpl_bad2_step F S ctx hinv2 hab hbad2 h2m hab rfl
            refine ddhCpl_pure_step F S n d pkA skA pkB skB iStar jStar ideal α β γ
              (.sendFinish, req) s ds (encBool true) s' ds' h1eq h2eq (Or.inl ?_)
            refine ⟨hinv1', hinv2', hab, hbad1', hbad2', hcA, hcB, ht, htr, hti,
              by simp [s', ds', hAl], hBl, fun k hk1 hk2 => ?_, hB,
              fun _ => by simp [s']; omega, hBUW⟩
            simp only [s', ds', List.length_set] at hk1 hk2
            by_cases hki : k = f.sessionIdx
            · subst hki
              simp only [s', ds', List.getElem_set_self, hi, beq_self_eq_true, Bool.true_and,
                hAUWf, Bool.false_or]
              have hrevEq := (hA f.sessionIdx hlt hlt2).1.2.2.2.2.2.1
              refine ⟨⟨hm1, rfl, hs1, rfl, rfl, hrevEq, fun hnu => hKeyMatch hnu⟩,
                fun hne => (hne rfl).elim, fun _ => ⟨hephA, fun _ hw2V => ?_, fun huT =>
                  ⟨rfl, beq_iff_eq.mp huT⟩⟩⟩
              dsimp only [newSl1] at hw2V
              have huT : usedW = true := by simp [usedW, hw2V, ctx]
              refine ⟨huT, by simp [newSl2, key2, huT, ctx], ?_⟩
              dsimp only [newSl1, key1, sl1]
              have hof : ofBits (encNat α.val) = α.val := Decoder.nat.decode_enc α.val
              rw [hephA, hof, hw2V]
              simp only [ddhCplCtx, F.smul_encode, ZMod.natCast_zmod_val, smul_smul]
            · have hkne : (k == iStar) = false := beq_false_of_ne (by omega)
              simp only [s', ds', List.getElem_set_ne (Ne.symm hki), hkne, Bool.false_and]
              obtain ⟨hsl, hne, _⟩ := hA k hk1 hk2
              exact ⟨by simpa [hkne] using hsl, hne, fun he => (hki (he.trans hi.symm)).elim⟩
          · have hiF : (f.sessionIdx == iStar) = false := beq_false_of_ne hi
            have hephEq : sl1.ephState = sl2.ephState := (hneI hi).1
            let key := F.smul (d, ofBits sl1.ephState, w2.share)
            let newSl1 : BR93Slot :=
              { sl1 with
                msg2 := f.message
                share2 := w2.share
                phase := .finished
                sessionKey := key }
            let newSl2 : BR93Slot :=
              { sl2 with
                msg2 := f.message
                share2 := w2.share
                phase := .finished
                sessionKey := key }
            let s' : BR93State := { s with alice := s.alice.set f.sessionIdx newSl1 }
            let ds' : DDHSimState :=
              { ds with st := { ds.st with alice := ds.st.alice.set f.sessionIdx newSl2 } }
            have h1eq : h1 (.sendFinish, req) s = PMF.pure (encBool true, s') := by
              simp only [h1, simPreChallenger, simBR93Challenger, ← hf, hget1, hrun,
                ← hw1, ← hw2, hver, ite_eq_right hnof, ↓reduceIte, s', newSl1, key]
            have h2eq : h2 (.sendFinish, req) ds = PMF.pure (encBool true, ds') := by
              dsimp only [h2, ddhSimHandler]
              rw [ite_eq_right (by simp [hab]),
                ite_eq_right (show (BR93Op.sendFinish == .getParams) ≠ true by decide),
                ite_eq_right (show (BR93Op.sendFinish == .sendInit) ≠ true by decide),
                ite_eq_right (show (BR93Op.sendFinish == .sendRespond) ≠ true by decide),
                ite_eq_left (by decide)]
              simp only [← hf, hget2]
              simp only [hrun2, ← hm1', ← hw1, ← hw2, ctx, ddhCplCtx, hok2,
                hiF, Bool.false_eq_true, ↓reduceIte, ← hephEq, ProbComp.eval_pure, ds', newSl2, key]
            have h1m : (encBool true, s') ∈ (h1 (.sendFinish, req) s).support := by simp [h1eq]
            have h2m : (encBool true, ds') ∈ (h2 (.sendFinish, req) ds).support := by simp [h2eq]
            have hinv1' := br93AuthInv_pres_pre F S n d pkA skA pkB skB iStar jStar ideal α β γ
              (.sendFinish, req) s hinv1 _ _ h1m
            have hinv2' := ddhAuthInv_pres F S ctx (.sendFinish, req) ds hinv2 _ _ h2m
            have hbad1' : ddhCplBad1 ctx.uWord ctx.vWord iStar jStar s' = false := by
              simp only [ddhCplBad1, Bool.or_eq_false_iff] at hbad1 ⊢
              refine ⟨⟨ddhCpl_bad1_test_step F S n d pkA skA pkB skB iStar jStar ideal α β γ
                hinv1 hbad1.1.1 h1m rfl, ?_⟩, hbad1.2⟩
              simp only [s', List.getElem?_set_ne hi]; exact hbad1.1.2
            have hbad2' : ddhCplBad2 iStar jStar ds' = false :=
              ddhCpl_bad2_step F S ctx hinv2 hab hbad2 h2m hab rfl
            refine ddhCpl_pure_step F S n d pkA skA pkB skB iStar jStar ideal α β γ
              (.sendFinish, req) s ds (encBool true) s' ds' h1eq h2eq (Or.inl ?_)
            refine ⟨hinv1', hinv2', hab, hbad1', hbad2', hcA, hcB, ht, htr, hti,
              by simp [s', ds', hAl], hBl, fun k hk1 hk2 => ?_, hB,
              fun h => by simpa [s'] using hAUW h, hBUW⟩
            simp only [s', ds', List.length_set] at hk1 hk2
            by_cases hki : k = f.sessionIdx
            · subst hki
              have hrevEq := (hA f.sessionIdx hlt hlt2).1.2.2.2.2.2.1
              simp only [s', ds', List.getElem_set_self]
              exact ⟨⟨hm1, rfl, hs1, rfl, rfl, hrevEq, fun _ => rfl⟩,
                fun _ => hneI hi, fun h => (hi h).elim⟩
            · simp only [s', ds', List.getElem_set_ne (Ne.symm hki)]
              exact hA k hk1 hk2
        · have hnof : (true && !(s.bob.any fun b =>
              b.share1 == w1.share && b.share2 == w2.share)) = true := by
            simp [Bool.eq_false_iff.mpr hany]
          have hnok2 : ¬ ((encSignedDHWireMsg w2 == f.message &&
              S.verify pkB
                (encSignedDHAuthPayload (.respond pkA pkB w1.share w2.share)) w2.sig &&
              (ds.st.bob.any fun b => b.share1 == w1.share && b.share2 == w2.share)) = true) := by
            simp only [Bool.and_eq_true, ← hAnyB]; intro h; exact hany h.2
          exact ddhCpl_pure_step F S n d pkA skA pkB skB iStar jStar ideal α β γ
            (.sendFinish, req) s ds (encBool false) s ds
            (by simp only [simPreChallenger, simBR93Challenger, ← hf, hget1, hrun,
              ← hw1, ← hw2, hver, hnof, ↓reduceIte])
            (by dsimp only [ddhSimHandler]
                rw [ite_eq_right (by simp [hab]),
                  ite_eq_right (show (BR93Op.sendFinish == .getParams) ≠ true by decide),
                  ite_eq_right (show (BR93Op.sendFinish == .sendInit) ≠ true by decide),
                  ite_eq_right (show (BR93Op.sendFinish == .sendRespond) ≠ true by decide),
                  ite_eq_left (by decide)]
                simp only [← hf, hget2]
                simp only [hrun2, ← hm1', ← hw1, ← hw2, ddhCplCtx,
                  ↓reduceIte, ite_eq_right hnok2, ProbComp.eval_pure])
            (Or.inl hSame)
      · have hnok2 : ¬ ((encSignedDHWireMsg w2 == f.message &&
            S.verify pkB
              (encSignedDHAuthPayload (.respond pkA pkB w1.share w2.share)) w2.sig &&
            (ds.st.bob.any fun b => b.share1 == w1.share && b.share2 == w2.share)) = true) := by
          simp only [Bool.and_eq_true]
          intro h; exact hver (Bool.and_eq_true_iff.mpr h.1)
        exact ddhCpl_pure_step F S n d pkA skA pkB skB iStar jStar ideal α β γ
          (.sendFinish, req) s ds (encBool false) s ds
          (by simp only [simPreChallenger, simBR93Challenger, ← hf, hget1, hrun,
            ← hw1, ← hw2, ite_eq_right hver, ↓reduceIte])
          (by dsimp only [ddhSimHandler]
              rw [ite_eq_right (by simp [hab]),
                ite_eq_right (show (BR93Op.sendFinish == .getParams) ≠ true by decide),
                ite_eq_right (show (BR93Op.sendFinish == .sendInit) ≠ true by decide),
                ite_eq_right (show (BR93Op.sendFinish == .sendRespond) ≠ true by decide),
                ite_eq_left (by decide)]
              simp only [← hf, hget2]
              simp only [hrun2, ← hm1', ← hw1, ← hw2, ddhCplCtx,
                ↓reduceIte, ite_eq_right hnok2, ProbComp.eval_pure])
          (Or.inl hSame)
    · have hrun2 : ¬ ((sl2.phase == .running) = true) := hph ▸ hrun
      exact ddhCpl_pure_step F S n d pkA skA pkB skB iStar jStar ideal α β γ
        (.sendFinish, req) s ds (encBool false) s ds
        (by simp only [simPreChallenger, simBR93Challenger, ← hf, hget1, ite_eq_right hrun])
        (by simp only [ddhSimHandler, hab, Bool.false_eq_true, ↓reduceIte,
          show (BR93Op.sendFinish == .getParams) = false from rfl,
          show (BR93Op.sendFinish == .sendInit) = false from rfl,
          show (BR93Op.sendFinish == .sendRespond) = false from rfl, beq_self_eq_true,
          ← hf, hget2, ite_eq_right hrun2, ProbComp.eval_pure])
        (Or.inl hSame)
  · have hnone1 : s.alice[f.sessionIdx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
    have hnone2 : ds.st.alice[f.sessionIdx]? = none :=
      List.getElem?_eq_none (Nat.le_of_not_lt (hAl ▸ hlt))
    exact ddhCpl_pure_step F S n d pkA skA pkB skB iStar jStar ideal α β γ
      (.sendFinish, req) s ds (encBool false) s ds
      (by simp only [simPreChallenger, simBR93Challenger, ← hf, hnone1])
      (by simp only [ddhSimHandler, hab, Bool.false_eq_true, ↓reduceIte,
        show (BR93Op.sendFinish == .getParams) = false from rfl,
        show (BR93Op.sendFinish == .sendInit) = false from rfl,
        show (BR93Op.sendFinish == .sendRespond) = false from rfl, beq_self_eq_true,
        ← hf, hnone2, ProbComp.eval_pure])
      (Or.inl hSame)

private theorem ddhCpl_step_reveal (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (iStar jStar : ℕ) (ideal : Bool)
    (α β γ : ZMod (F.order d)) (req : List Bool) (s : BR93State) (ds : DDHSimState)
    (hr : ddhCplRel F n d pkA skA pkB skB iStar jStar ideal α β γ s ds) :
    ddhCplStepProp F S n d pkA skA pkB skB iStar jStar ideal α β γ (.reveal, req) s ds := by
  let ctx := ddhCplCtx F n d pkA skA pkB skB iStar jStar ideal α β γ
  let h1 := simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal
    (PMF.pure α) (PMF.pure β) (PMF.pure γ)
  let h2 : BR93Op × List Bool → StateT DDHSimState PMF (List Bool) :=
    fun q ds => ProbComp.eval (ddhSimHandler F S ctx q ds)
  obtain ⟨hinv1, hinv2, hab, hbad1, hbad2, hcA, hcB, ht, htr, hti, hAl, hBl, hA, hB,
    hAUW, hBUW⟩ := hr
  have hSame : ddhCplRel F n d pkA skA pkB skB iStar jStar ideal α β γ s ds :=
    ⟨hinv1, hinv2, hab, hbad1, hbad2, hcA, hcB, ht, htr, hti, hAl, hBl, hA, hB, hAUW, hBUW⟩
  set r := decBR93SessionRef.decode req with hreq
  have hIsTP_eq (sl1 sl2 : BR93Slot) (hs1 : sl1.share1 = sl2.share1)
      (hs2 : sl1.share2 = sl2.share2) (hph : sl1.phase = sl2.phase) :
      s.isTestedOrPartner r.role r.sessionIdx sl1 =
        ds.st.isTestedOrPartner r.role r.sessionIdx sl2 := by
    simp only [BR93State.isTestedOrPartner, ht, htr, hti]
    split_ifs
    · rfl
    · rfl
    · by_cases hlt : ds.st.testIdx < s.alice.length
      · have hlt2 : ds.st.testIdx < ds.st.alice.length := hAl ▸ hlt
        rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hlt2]
        dsimp only
        obtain ⟨⟨_, _, a1, a2, aph, _, _⟩, _⟩ := hA ds.st.testIdx hlt hlt2
        simp [BR93Slot.matchesPartner, a1, a2, aph, hs1, hs2, hph]
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt),
          List.getElem?_eq_none (Nat.le_of_not_lt (hAl ▸ hlt))]
    · by_cases hlt : ds.st.testIdx < s.bob.length
      · have hlt2 : ds.st.testIdx < ds.st.bob.length := hBl ▸ hlt
        rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hlt2]
        dsimp only
        obtain ⟨⟨_, _, b1, b2, bph, _, _⟩, _⟩ := hB ds.st.testIdx hlt hlt2
        simp [BR93Slot.matchesPartner, b1, b2, bph, hs1, hs2, hph]
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt),
          List.getElem?_eq_none (Nat.le_of_not_lt (hBl ▸ hlt))]
  cases hrole : r.role with
  | left =>
    by_cases hlt : r.sessionIdx < s.alice.length
    · have hlt2 : r.sessionIdx < ds.st.alice.length := hAl ▸ hlt
      let sl1 := s.alice[r.sessionIdx]
      let sl2 := ds.st.alice[r.sessionIdx]
      have hget1 : s.getSlot r.role r.sessionIdx = some sl1 := by
        simp only [BR93State.getSlot, hrole, beq_self_eq_true, ↓reduceIte,
          List.getElem?_eq_getElem hlt]; rfl
      have hget2 : ds.st.getSlot r.role r.sessionIdx = some sl2 := by
        simp only [BR93State.getSlot, hrole, beq_self_eq_true, ↓reduceIte,
          List.getElem?_eq_getElem hlt2]; rfl
      obtain ⟨⟨hm1, hm2, hs1, hs2, hph, hrev, hkey⟩, hneI, heqI⟩ := hA r.sessionIdx hlt hlt2
      have htpEq := hIsTP_eq sl1 sl2 hs1 hs2 hph
      by_cases hok : (sl1.phase == .finished && !s.isTestedOrPartner r.role r.sessionIdx sl1) = true
      · have hok2 : (sl2.phase == .finished &&
            !ds.st.isTestedOrPartner r.role r.sessionIdx sl2) = true := by
          rw [← hph, ← htpEq]; exact hok
        by_cases habTrig : (r.sessionIdx == iStar && ds.aliceUsedW) = true
        · right
          have habCond : ((r.role == .left && r.sessionIdx == iStar && ds.aliceUsedW) ||
              (r.role == .right && r.sessionIdx == jStar && ds.bobUsedW)) = true := by
            simp only [hrole, beq_self_eq_true, Bool.true_and, habTrig, Bool.true_or]
          have hidxEq : r.sessionIdx = iStar := by
            simp only [Bool.and_eq_true, beq_iff_eq] at habTrig; exact habTrig.1
          have huw : ds.aliceUsedW = true := by
            simp only [Bool.and_eq_true] at habTrig; exact habTrig.2
          have hsh2 : sl1.share2 = ctx.vWord := ((heqI hidxEq).2.2 huw).2
          have hsh1 : sl1.share1 = ctx.uWord := by
            have hEqA : sl1 = s.alice[iStar]'(hidxEq ▸ hlt) := by dsimp only [sl1]; congr 1
            rw [hEqA]; exact hinv1.2.2.1 (hidxEq ▸ hlt)
          constructor
          · intro a' s' hm
            have hinv1' := br93AuthInv_pres_pre F S n d pkA skA pkB skB iStar jStar ideal
              α β γ (.reveal, req) s hinv1 a' s' hm
            simp only [simPreChallenger, simBR93Challenger, ← hreq, hget1, hok, ↓reduceIte,
              PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
            rcases hm with ⟨_, rfl⟩
            refine ⟨hinv1', ?_⟩
            simp only [ddhCplBad1, BR93State.setSlot, hrole, beq_self_eq_true, ↓reduceIte, hidxEq,
              List.getElem?_set_self (hidxEq ▸ hlt), hsh1, hsh2, ctx, beq_self_eq_true,
              Bool.true_and, Bool.or_true, Bool.true_or]
          · intro a' ds' hm
            have hinv2' := ddhAuthInv_pres F S ctx (.reveal, req) ds hinv2 a' ds' hm
            simp only [ddhSimHandler, hab, Bool.false_eq_true, ↓reduceIte,
              show (BR93Op.reveal == .getParams) = false from rfl,
              show (BR93Op.reveal == .sendInit) = false from rfl,
              show (BR93Op.reveal == .sendRespond) = false from rfl,
              show (BR93Op.reveal == .sendFinish) = false from rfl, beq_self_eq_true,
              ← hreq, hget2, hok2, ddhCplCtx, habCond, ProbComp.eval_pure,
              PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
            rcases hm with ⟨_, rfl⟩
            exact ⟨hinv2', by simp [ddhCplBad2]⟩
        · have habF : ¬ (((r.role == .left && r.sessionIdx == iStar && ds.aliceUsedW) ||
              (r.role == .right && r.sessionIdx == jStar && ds.bobUsedW)) = true) := by
            simp only [hrole, beq_self_eq_true, Bool.true_and,
              show (Role.left == .right) = false from rfl, Bool.false_and, Bool.or_false]
            exact habTrig
          have hkEq : sl1.sessionKey = sl2.sessionKey := hkey (Bool.eq_false_iff.mpr habTrig)
          let s' := s.setSlot r.role r.sessionIdx { sl1 with revealed := true }
          let ds' : DDHSimState :=
            { ds with st := ds.st.setSlot r.role r.sessionIdx { sl2 with revealed := true } }
          have h1eq : h1 (.reveal, req) s = PMF.pure (sl1.sessionKey, s') := by
            simp only [h1, simPreChallenger, simBR93Challenger, ← hreq, hget1, hok, ↓reduceIte, s']
          have h2eq : h2 (.reveal, req) ds = PMF.pure (sl1.sessionKey, ds') := by
            simp only [h2, ddhSimHandler, hab, Bool.false_eq_true, ↓reduceIte,
              show (BR93Op.reveal == .getParams) = false from rfl,
              show (BR93Op.reveal == .sendInit) = false from rfl,
              show (BR93Op.reveal == .sendRespond) = false from rfl,
              show (BR93Op.reveal == .sendFinish) = false from rfl, beq_self_eq_true,
              ← hreq, hget2, hok2, ctx, ddhCplCtx, ite_eq_right habF, hkEq, ProbComp.eval_pure, ds']
          have h1m : (sl1.sessionKey, s') ∈ (h1 (.reveal, req) s).support := by simp [h1eq]
          have h2m : (sl1.sessionKey, ds') ∈ (h2 (.reveal, req) ds).support := by simp [h2eq]
          have hinv1' := br93AuthInv_pres_pre F S n d pkA skA pkB skB iStar jStar ideal α β γ
            (.reveal, req) s hinv1 _ _ h1m
          have hinv2' := ddhAuthInv_pres F S ctx (.reveal, req) ds hinv2 _ _ h2m
          have hs't : s'.tested = s.tested := by simp [s', BR93State.setSlot, hrole]
          have hds't : ds'.st.tested = ds.st.tested := by simp [ds', BR93State.setSlot, hrole]
          have hbad1' : ddhCplBad1 ctx.uWord ctx.vWord iStar jStar s' = false := by
            simp only [ddhCplBad1, Bool.or_eq_false_iff] at hbad1 ⊢
            refine ⟨⟨ddhCpl_bad1_test_step F S n d pkA skA pkB skB iStar jStar ideal α β γ
              hinv1 hbad1.1.1 h1m hs't, ?_⟩,
              by simpa [s', BR93State.setSlot, hrole] using hbad1.2⟩
            simp only [s', BR93State.setSlot, hrole, beq_self_eq_true, ↓reduceIte]
            by_cases hri : r.sessionIdx = iStar
            · rw [hri, List.getElem?_set_self (hri ▸ hlt)]
              have hfin1 : sl1.phase = .finished := by
                simp only [Bool.and_eq_true, beq_iff_eq] at hok; exact hok.1
              have hneV : sl1.share2 ≠ ctx.vWord := by
                intro hV
                have huw := ((heqI hri).2.1 hfin1 hV).1
                simp [hri, huw] at habTrig
              simp [beq_false_of_ne hneV]
            · rw [List.getElem?_set_ne hri]; exact hbad1.1.2
          have hbad2' : ddhCplBad2 iStar jStar ds' = false :=
            ddhCpl_bad2_step F S ctx hinv2 hab hbad2 h2m hab hds't
          refine ddhCpl_pure_step F S n d pkA skA pkB skB iStar jStar ideal α β γ
            (.reveal, req) s ds sl1.sessionKey s' ds' h1eq h2eq (Or.inl ?_)
          refine ⟨hinv1', hinv2', hab, hbad1', hbad2',
            by simpa [s', ds', BR93State.setSlot, hrole] using hcA,
            by simpa [s', ds', BR93State.setSlot, hrole] using hcB,
            by simpa [s', ds', BR93State.setSlot, hrole] using ht,
            by simpa [s', ds', BR93State.setSlot, hrole] using htr,
            by simpa [s', ds', BR93State.setSlot, hrole] using hti,
            by simp [s', ds', BR93State.setSlot, hrole, hAl],
            by simpa [s', ds', BR93State.setSlot, hrole] using hBl,
            fun k hk1 hk2 => ?_,
            by simpa [s', ds', BR93State.setSlot, hrole] using hB,
            fun h => by simpa [s', BR93State.setSlot, hrole] using hAUW h,
            by simpa [s', ds', BR93State.setSlot, hrole] using hBUW⟩
          simp only [s', ds', BR93State.setSlot, hrole, beq_self_eq_true, ↓reduceIte,
            List.length_set] at hk1 hk2 ⊢
          by_cases hki : k = r.sessionIdx
          · subst hki; simp only [List.getElem_set_self]
            exact ⟨⟨hm1, hm2, hs1, hs2, hph, rfl, hkey⟩, hneI, heqI⟩
          · rw [List.getElem_set_ne (Ne.symm hki), List.getElem_set_ne (Ne.symm hki)]
            exact hA k hk1 hk2
      · have hok2 : ¬ ((sl2.phase == .finished &&
            !ds.st.isTestedOrPartner r.role r.sessionIdx sl2) = true) := by
          rw [← hph, ← htpEq]; exact hok
        exact ddhCpl_pure_step F S n d pkA skA pkB skB iStar jStar ideal α β γ
          (.reveal, req) s ds [] s ds
          (by simp only [simPreChallenger, simBR93Challenger, ← hreq, hget1, ite_eq_right hok])
          (by simp only [ddhSimHandler, hab, Bool.false_eq_true, ↓reduceIte,
            show (BR93Op.reveal == .getParams) = false from rfl,
            show (BR93Op.reveal == .sendInit) = false from rfl,
            show (BR93Op.reveal == .sendRespond) = false from rfl,
            show (BR93Op.reveal == .sendFinish) = false from rfl, beq_self_eq_true,
            ← hreq, hget2, ite_eq_right hok2, ProbComp.eval_pure])
          (Or.inl hSame)
    · have hnone1 : s.getSlot r.role r.sessionIdx = none := by
        simp [BR93State.getSlot, hrole, List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
      have hnone2 : ds.st.getSlot r.role r.sessionIdx = none := by
        simp [BR93State.getSlot, hrole, List.getElem?_eq_none (Nat.le_of_not_lt (hAl ▸ hlt))]
      exact ddhCpl_pure_step F S n d pkA skA pkB skB iStar jStar ideal α β γ
        (.reveal, req) s ds [] s ds
        (by simp only [simPreChallenger, simBR93Challenger, ← hreq, hnone1])
        (by simp only [ddhSimHandler, hab, Bool.false_eq_true, ↓reduceIte,
          show (BR93Op.reveal == .getParams) = false from rfl,
          show (BR93Op.reveal == .sendInit) = false from rfl,
          show (BR93Op.reveal == .sendRespond) = false from rfl,
          show (BR93Op.reveal == .sendFinish) = false from rfl, beq_self_eq_true,
          ← hreq, hnone2, ProbComp.eval_pure])
        (Or.inl hSame)
  | right =>
    by_cases hlt : r.sessionIdx < s.bob.length
    · have hlt2 : r.sessionIdx < ds.st.bob.length := hBl ▸ hlt
      let sl1 := s.bob[r.sessionIdx]
      let sl2 := ds.st.bob[r.sessionIdx]
      have hget1 : s.getSlot r.role r.sessionIdx = some sl1 := by
        simp only [BR93State.getSlot, hrole, show (Role.right == .left) = false from rfl,
          Bool.false_eq_true, ↓reduceIte, List.getElem?_eq_getElem hlt]; rfl
      have hget2 : ds.st.getSlot r.role r.sessionIdx = some sl2 := by
        simp only [BR93State.getSlot, hrole, show (Role.right == .left) = false from rfl,
          Bool.false_eq_true, ↓reduceIte, List.getElem?_eq_getElem hlt2]; rfl
      obtain ⟨⟨hm1, hm2, hs1, hs2, hph, hrev, hkey⟩, hneJ, heqJ⟩ := hB r.sessionIdx hlt hlt2
      have htpEq := hIsTP_eq sl1 sl2 hs1 hs2 hph
      by_cases hok : (sl1.phase == .finished && !s.isTestedOrPartner r.role r.sessionIdx sl1) = true
      · have hok2 : (sl2.phase == .finished &&
            !ds.st.isTestedOrPartner r.role r.sessionIdx sl2) = true := by
          rw [← hph, ← htpEq]; exact hok
        by_cases habTrig : (r.sessionIdx == jStar && ds.bobUsedW) = true
        · right
          have habCond : ((r.role == .left && r.sessionIdx == iStar && ds.aliceUsedW) ||
              (r.role == .right && r.sessionIdx == jStar && ds.bobUsedW)) = true := by
            simp only [hrole, beq_self_eq_true, Bool.true_and, habTrig, Bool.or_true]
          have hidxEq : r.sessionIdx = jStar := by
            simp only [Bool.and_eq_true, beq_iff_eq] at habTrig; exact habTrig.1
          have huw : ds.bobUsedW = true := by
            simp only [Bool.and_eq_true] at habTrig; exact habTrig.2
          have hsh1 : sl1.share1 = ctx.uWord := (heqJ hidxEq).2 huw
          have hsh2 : sl1.share2 = ctx.vWord := by
            have hEqB : sl1 = s.bob[jStar]'(hidxEq ▸ hlt) := by dsimp only [sl1]; congr 1
            rw [hEqB]; exact hinv1.2.2.2.1 (hidxEq ▸ hlt)
          constructor
          · intro a' s' hm
            have hinv1' := br93AuthInv_pres_pre F S n d pkA skA pkB skB iStar jStar ideal
              α β γ (.reveal, req) s hinv1 a' s' hm
            simp only [simPreChallenger, simBR93Challenger, ← hreq, hget1, hok, ↓reduceIte,
              PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
            rcases hm with ⟨_, rfl⟩
            refine ⟨hinv1', ?_⟩
            simp only [ddhCplBad1, BR93State.setSlot, hrole,
              show (Role.right == .left) = false from rfl, Bool.false_eq_true, ↓reduceIte,
              hidxEq, List.getElem?_set_self (hidxEq ▸ hlt), hsh1, hsh2, ctx, beq_self_eq_true,
              Bool.true_and, Bool.or_true]
          · intro a' ds' hm
            have hinv2' := ddhAuthInv_pres F S ctx (.reveal, req) ds hinv2 a' ds' hm
            simp only [ddhSimHandler, hab, Bool.false_eq_true, ↓reduceIte,
              show (BR93Op.reveal == .getParams) = false from rfl,
              show (BR93Op.reveal == .sendInit) = false from rfl,
              show (BR93Op.reveal == .sendRespond) = false from rfl,
              show (BR93Op.reveal == .sendFinish) = false from rfl, beq_self_eq_true,
              ← hreq, hget2, hok2, ddhCplCtx, habCond, ProbComp.eval_pure,
              PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
            rcases hm with ⟨_, rfl⟩
            exact ⟨hinv2', by simp [ddhCplBad2]⟩
        · have habF : ¬ (((r.role == .left && r.sessionIdx == iStar && ds.aliceUsedW) ||
              (r.role == .right && r.sessionIdx == jStar && ds.bobUsedW)) = true) := by
            simp only [hrole, beq_self_eq_true, Bool.true_and,
              show (Role.right == .left) = false from rfl, Bool.false_and, Bool.false_or]
            exact habTrig
          have hkEq : sl1.sessionKey = sl2.sessionKey := hkey (Bool.eq_false_iff.mpr habTrig)
          let s' := s.setSlot r.role r.sessionIdx { sl1 with revealed := true }
          let ds' : DDHSimState :=
            { ds with st := ds.st.setSlot r.role r.sessionIdx { sl2 with revealed := true } }
          have h1eq : h1 (.reveal, req) s = PMF.pure (sl1.sessionKey, s') := by
            simp only [h1, simPreChallenger, simBR93Challenger, ← hreq, hget1, hok, ↓reduceIte, s']
          have h2eq : h2 (.reveal, req) ds = PMF.pure (sl1.sessionKey, ds') := by
            simp only [h2, ddhSimHandler, hab, Bool.false_eq_true, ↓reduceIte,
              show (BR93Op.reveal == .getParams) = false from rfl,
              show (BR93Op.reveal == .sendInit) = false from rfl,
              show (BR93Op.reveal == .sendRespond) = false from rfl,
              show (BR93Op.reveal == .sendFinish) = false from rfl, beq_self_eq_true,
              ← hreq, hget2, hok2, ctx, ddhCplCtx, ite_eq_right habF, hkEq, ProbComp.eval_pure, ds']
          have h1m : (sl1.sessionKey, s') ∈ (h1 (.reveal, req) s).support := by simp [h1eq]
          have h2m : (sl1.sessionKey, ds') ∈ (h2 (.reveal, req) ds).support := by simp [h2eq]
          have hinv1' := br93AuthInv_pres_pre F S n d pkA skA pkB skB iStar jStar ideal α β γ
            (.reveal, req) s hinv1 _ _ h1m
          have hinv2' := ddhAuthInv_pres F S ctx (.reveal, req) ds hinv2 _ _ h2m
          have hs't : s'.tested = s.tested := by simp [s', BR93State.setSlot, hrole]
          have hds't : ds'.st.tested = ds.st.tested := by simp [ds', BR93State.setSlot, hrole]
          have hbad1' : ddhCplBad1 ctx.uWord ctx.vWord iStar jStar s' = false := by
            simp only [ddhCplBad1, Bool.or_eq_false_iff] at hbad1 ⊢
            refine ⟨⟨ddhCpl_bad1_test_step F S n d pkA skA pkB skB iStar jStar ideal α β γ
              hinv1 hbad1.1.1 h1m hs't,
              by simpa [s', BR93State.setSlot, hrole] using hbad1.1.2⟩, ?_⟩
            simp only [s', BR93State.setSlot, hrole,
              show (Role.right == .left) = false from rfl, Bool.false_eq_true, ↓reduceIte]
            by_cases hrj : r.sessionIdx = jStar
            · rw [hrj, List.getElem?_set_self (hrj ▸ hlt)]
              have hneU : sl1.share1 ≠ ctx.uWord := by
                intro hU
                have huw := ((heqJ hrj).1 hU).1
                simp [hrj, huw] at habTrig
              simp [beq_false_of_ne hneU]
            · rw [List.getElem?_set_ne hrj]; exact hbad1.2
          have hbad2' : ddhCplBad2 iStar jStar ds' = false :=
            ddhCpl_bad2_step F S ctx hinv2 hab hbad2 h2m hab hds't
          refine ddhCpl_pure_step F S n d pkA skA pkB skB iStar jStar ideal α β γ
            (.reveal, req) s ds sl1.sessionKey s' ds' h1eq h2eq (Or.inl ?_)
          refine ⟨hinv1', hinv2', hab, hbad1', hbad2',
            by simpa [s', ds', BR93State.setSlot, hrole] using hcA,
            by simpa [s', ds', BR93State.setSlot, hrole] using hcB,
            by simpa [s', ds', BR93State.setSlot, hrole] using ht,
            by simpa [s', ds', BR93State.setSlot, hrole] using htr,
            by simpa [s', ds', BR93State.setSlot, hrole] using hti,
            by simpa [s', ds', BR93State.setSlot, hrole] using hAl,
            by simp [s', ds', BR93State.setSlot, hrole, hBl],
            by simpa [s', ds', BR93State.setSlot, hrole] using hA,
            fun k hk1 hk2 => ?_,
            by simpa [s', ds', BR93State.setSlot, hrole] using hAUW,
            fun h => by simpa [s', BR93State.setSlot, hrole] using hBUW h⟩
          simp only [s', ds', BR93State.setSlot, hrole,
            show (Role.right == .left) = false from rfl, Bool.false_eq_true, ↓reduceIte,
            List.length_set] at hk1 hk2 ⊢
          by_cases hki : k = r.sessionIdx
          · subst hki; simp only [List.getElem_set_self]
            exact ⟨⟨hm1, hm2, hs1, hs2, hph, rfl, hkey⟩, hneJ, heqJ⟩
          · rw [List.getElem_set_ne (Ne.symm hki), List.getElem_set_ne (Ne.symm hki)]
            exact hB k hk1 hk2
      · have hok2 : ¬ ((sl2.phase == .finished &&
            !ds.st.isTestedOrPartner r.role r.sessionIdx sl2) = true) := by
          rw [← hph, ← htpEq]; exact hok
        exact ddhCpl_pure_step F S n d pkA skA pkB skB iStar jStar ideal α β γ
          (.reveal, req) s ds [] s ds
          (by simp only [simPreChallenger, simBR93Challenger, ← hreq, hget1, ite_eq_right hok])
          (by simp only [ddhSimHandler, hab, Bool.false_eq_true, ↓reduceIte,
            show (BR93Op.reveal == .getParams) = false from rfl,
            show (BR93Op.reveal == .sendInit) = false from rfl,
            show (BR93Op.reveal == .sendRespond) = false from rfl,
            show (BR93Op.reveal == .sendFinish) = false from rfl, beq_self_eq_true,
            ← hreq, hget2, ite_eq_right hok2, ProbComp.eval_pure])
          (Or.inl hSame)
    · have hnone1 : s.getSlot r.role r.sessionIdx = none := by
        simp [BR93State.getSlot, hrole, List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
      have hnone2 : ds.st.getSlot r.role r.sessionIdx = none := by
        simp [BR93State.getSlot, hrole, List.getElem?_eq_none (Nat.le_of_not_lt (hBl ▸ hlt))]
      exact ddhCpl_pure_step F S n d pkA skA pkB skB iStar jStar ideal α β γ
        (.reveal, req) s ds [] s ds
        (by simp only [simPreChallenger, simBR93Challenger, ← hreq, hnone1])
        (by simp only [ddhSimHandler, hab, Bool.false_eq_true, ↓reduceIte,
          show (BR93Op.reveal == .getParams) = false from rfl,
          show (BR93Op.reveal == .sendInit) = false from rfl,
          show (BR93Op.reveal == .sendRespond) = false from rfl,
          show (BR93Op.reveal == .sendFinish) = false from rfl, beq_self_eq_true,
          ← hreq, hnone2, ProbComp.eval_pure])
        (Or.inl hSame)

private theorem ddhCpl_step_corrupt (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (iStar jStar : ℕ) (ideal : Bool)
    (α β γ : ZMod (F.order d)) (req : List Bool) (s : BR93State) (ds : DDHSimState)
    (hr : ddhCplRel F n d pkA skA pkB skB iStar jStar ideal α β γ s ds) :
    ddhCplStepProp F S n d pkA skA pkB skB iStar jStar ideal α β γ (.corrupt, req) s ds := by
  obtain ⟨hinv1, hinv2, hab, hbad1, hbad2, hcA, hcB, ht, htr, hti, hAl, hBl, hA, hB,
    hAUW, hBUW⟩ := hr
  have hSame : ddhCplRel F n d pkA skA pkB skB iStar jStar ideal α β γ s ds :=
    ⟨hinv1, hinv2, hab, hbad1, hbad2, hcA, hcB, ht, htr, hti, hAl, hBl, hA, hB, hAUW, hBUW⟩
  by_cases hst : s.tested = true
  · have hst2 : ds.st.tested = true := ht.symm.trans hst
    exact ddhCpl_pure_step F S n d pkA skA pkB skB iStar jStar ideal α β γ
      (.corrupt, req) s ds [] s ds
      (by simp only [simPreChallenger, simBR93Challenger, hst, ↓reduceIte])
      (by simp only [ddhSimHandler, hab, Bool.false_eq_true, ↓reduceIte,
        show (BR93Op.corrupt == .getParams) = false from rfl,
        show (BR93Op.corrupt == .sendInit) = false from rfl,
        show (BR93Op.corrupt == .sendRespond) = false from rfl,
        show (BR93Op.corrupt == .sendFinish) = false from rfl,
        show (BR93Op.corrupt == .reveal) = false from rfl, beq_self_eq_true, hst2,
        ProbComp.eval_pure])
      (Or.inl hSame)
  · have hst2 : ¬ (ds.st.tested = true) := ht ▸ hst
    cases hrole : decRole.decode req with
    | left =>
      exact ddhCpl_pure_step F S n d pkA skA pkB skB iStar jStar ideal α β γ
        (.corrupt, req) s ds [] { s with corruptedAlice := true }
        { ds with st := { ds.st with corruptedAlice := true } }
        (by simp only [simPreChallenger, simBR93Challenger, ite_eq_right hst, hrole,
          Bool.false_eq_true, ↓reduceIte])
        (by simp only [ddhSimHandler, hab, Bool.false_eq_true, ↓reduceIte,
          show (BR93Op.corrupt == .getParams) = false from rfl,
          show (BR93Op.corrupt == .sendInit) = false from rfl,
          show (BR93Op.corrupt == .sendRespond) = false from rfl,
          show (BR93Op.corrupt == .sendFinish) = false from rfl,
          show (BR93Op.corrupt == .reveal) = false from rfl, beq_self_eq_true,
          ite_eq_right hst2, hrole, ProbComp.eval_pure])
        (Or.inl ⟨hinv1, hinv2, hab, hbad1, hbad2, rfl, hcB, ht, htr, hti, hAl, hBl,
          hA, hB, hAUW, hBUW⟩)
    | right =>
      exact ddhCpl_pure_step F S n d pkA skA pkB skB iStar jStar ideal α β γ
        (.corrupt, req) s ds [] { s with corruptedBob := true }
        { ds with st := { ds.st with corruptedBob := true } }
        (by simp only [simPreChallenger, simBR93Challenger, ite_eq_right hst, hrole,
          Bool.false_eq_true, ↓reduceIte])
        (by simp only [ddhSimHandler, hab, Bool.false_eq_true, ↓reduceIte,
          show (BR93Op.corrupt == .getParams) = false from rfl,
          show (BR93Op.corrupt == .sendInit) = false from rfl,
          show (BR93Op.corrupt == .sendRespond) = false from rfl,
          show (BR93Op.corrupt == .sendFinish) = false from rfl,
          show (BR93Op.corrupt == .reveal) = false from rfl, beq_self_eq_true,
          ite_eq_right hst2, hrole, show (Role.right == .left) = false from rfl,
          ProbComp.eval_pure])
        (Or.inl ⟨hinv1, hinv2, hab, hbad1, hbad2, hcA, rfl, ht, htr, hti, hAl, hBl,
          hA, hB, hAUW, hBUW⟩)

private theorem ddhCpl_step_test (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (iStar jStar : ℕ) (ideal : Bool)
    (α β γ : ZMod (F.order d)) (req : List Bool) (s : BR93State) (ds : DDHSimState)
    (hr : ddhCplRel F n d pkA skA pkB skB iStar jStar ideal α β γ s ds) :
    ddhCplStepProp F S n d pkA skA pkB skB iStar jStar ideal α β γ (.test, req) s ds := by
  let ctx := ddhCplCtx F n d pkA skA pkB skB iStar jStar ideal α β γ
  let h1 := simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal
    (PMF.pure α) (PMF.pure β) (PMF.pure γ)
  let h2 : BR93Op × List Bool → StateT DDHSimState PMF (List Bool) :=
    fun q ds => ProbComp.eval (ddhSimHandler F S ctx q ds)
  have hAnyEq := (ddhCpl_rel_agree F n d pkA skA pkB skB iStar jStar ideal α β γ hr).2
  obtain ⟨hinv1, hinv2, hab, hbad1, hbad2, hcA, hcB, ht, htr, hti, hAl, hBl, hA, hB,
    hAUW, hBUW⟩ := hr
  have hSame : ddhCplRel F n d pkA skA pkB skB iStar jStar ideal α β γ s ds :=
    ⟨hinv1, hinv2, hab, hbad1, hbad2, hcA, hcB, ht, htr, hti, hAl, hBl, hA, hB, hAUW, hBUW⟩
  set r := decBR93SessionRef.decode req with hreq
  have hguardEq : (s.tested || s.corruptedAlice || s.corruptedBob) =
      (ds.st.tested || ds.st.corruptedAlice || ds.st.corruptedBob) := by rw [ht, hcA, hcB]
  by_cases hguard : (s.tested || s.corruptedAlice || s.corruptedBob) = true
  · have hguard2 : (ds.st.tested || ds.st.corruptedAlice || ds.st.corruptedBob) = true :=
      hguardEq.symm.trans hguard
    exact ddhCpl_pure_step F S n d pkA skA pkB skB iStar jStar ideal α β γ
      (.test, req) s ds [] s ds
      (by simp only [simPreChallenger, simBR93Challenger, hguard, ↓reduceIte])
      (by simp only [ddhSimHandler, hab, Bool.false_eq_true, ↓reduceIte,
        show (BR93Op.test == .getParams) = false from rfl,
        show (BR93Op.test == .sendInit) = false from rfl,
        show (BR93Op.test == .sendRespond) = false from rfl,
        show (BR93Op.test == .sendFinish) = false from rfl,
        show (BR93Op.test == .reveal) = false from rfl,
        show (BR93Op.test == .corrupt) = false from rfl, hguard2, ProbComp.eval_pure])
      (Or.inl hSame)
  · have hguard2 : ¬ ((ds.st.tested || ds.st.corruptedAlice || ds.st.corruptedBob) = true) :=
      hguardEq ▸ hguard
    have hTestSlot (sl1 sl2 : BR93Slot)
        (hget1 : s.getSlot r.role r.sessionIdx = some sl1)
        (hget2 : ds.st.getSlot r.role r.sessionIdx = some sl2)
        (hs1 : sl1.share1 = sl2.share1) (hs2 : sl1.share2 = sl2.share2)
        (hph : sl1.phase = sl2.phase) (hrev : sl1.revealed = sl2.revealed)
        (hTargetKey :
          isTargetPair iStar jStar
            { s with tested := true, testRole := r.role, testIdx := r.sessionIdx } = true →
          sl1.phase = .finished →
          sl2.sessionKey = ctx.wWord ∧
          sl1.sessionKey = F.encode d ((α * β) • F.generator d) ∧
          s.isAuthenticated r.role sl1 = true) :
        ddhCplStepProp F S n d pkA skA pkB skB iStar jStar ideal α β γ (.test, req) s ds := by
      have hprEq : s.hasPartnerRevealed r.role sl1 = ds.st.hasPartnerRevealed r.role sl2 := by
        cases hro : r.role
        · simp only [BR93State.hasPartnerRevealed, beq_self_eq_true, ↓reduceIte]
          have := (hAnyEq (fun b => sl1.matchesPartner b && b.revealed)
            fun a b s1 s2 rv ph => by simp [BR93Slot.matchesPartner, s1, s2, rv, ph]).2
          simpa [BR93Slot.matchesPartner, hs1, hs2, hph] using this
        · simp only [BR93State.hasPartnerRevealed,
            show (Role.right == .left) = false from rfl, Bool.false_eq_true, ↓reduceIte]
          have := (hAnyEq (fun a => a.matchesPartner sl1 && a.revealed)
            fun a b s1 s2 rv ph => by simp [BR93Slot.matchesPartner, s1, s2, rv, ph]).1
          simpa [BR93Slot.matchesPartner, hs1, hs2, hph] using this
      by_cases hfr : (sl1.phase == .finished && !sl1.revealed &&
          !s.hasPartnerRevealed r.role sl1) = true
      · have hfr2 : (sl2.phase == .finished && !sl2.revealed &&
            !ds.st.hasPartnerRevealed r.role sl2) = true := by
          rw [← hph, ← hrev, ← hprEq]; exact hfr
        let s' : BR93State :=
          { s with tested := true, testRole := r.role, testIdx := r.sessionIdx }
        let ds' : DDHSimState :=
          { ds with st :=
            { ds.st with tested := true, testRole := r.role, testIdx := r.sessionIdx } }
        have htpEq' : isTargetPair iStar jStar s' = isTargetPair iStar jStar ds'.st := by
          unfold isTargetPair
          simp only [s', ds', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hro : r.role
          · simp only [beq_self_eq_true, ↓reduceIte]
            by_cases hi : (r.sessionIdx != iStar) = true
            · simp [hi]
            · rw [ite_eq_right hi, ite_eq_right hi]
              simp only [BR93State.getSlot, hro, beq_self_eq_true, ↓reduceIte] at hget1 hget2
              rw [hget1, hget2]; dsimp only
              have hf := find?_zipIdx_map_snd_eq hBl
                (fun b => b.share1 == sl1.share1 && b.share2 == sl1.share2) fun k hk1 hk2 => by
                  obtain ⟨⟨_, _, b1, b2, _, _, _⟩, _⟩ := hB k hk1 hk2; simp [b1, b2]
              simp only [hs1, hs2] at hf ⊢
              cases h1f : s.bob.zipIdx.find? (fun p =>
                  p.1.share1 == sl2.share1 && p.1.share2 == sl2.share2) with
              | none =>
                cases h2f : ds.st.bob.zipIdx.find? (fun p =>
                    p.1.share1 == sl2.share1 && p.1.share2 == sl2.share2) with
                | none => rfl
                | some _ => simp only [h1f, h2f, Option.map_none, Option.map_some] at hf; cases hf
              | some x1 =>
                cases h2f : ds.st.bob.zipIdx.find? (fun p =>
                    p.1.share1 == sl2.share1 && p.1.share2 == sl2.share2) with
                | none => simp only [h1f, h2f, Option.map_none, Option.map_some] at hf; cases hf
                | some x2 =>
                  simp only [h1f, h2f, Option.map_some, Option.some.injEq] at hf
                  simp only [hf]
          · simp only [show (Role.right == .left) = false from rfl, Bool.false_eq_true,
              ↓reduceIte]
            by_cases hj : (r.sessionIdx != jStar) = true
            · simp [hj]
            · rw [ite_eq_right hj, ite_eq_right hj]
              simp only [BR93State.getSlot, hro, show (Role.right == .left) = false from rfl,
                Bool.false_eq_true, ↓reduceIte] at hget1 hget2
              rw [hget1, hget2]; dsimp only
              have hf := find?_zipIdx_map_snd_eq hAl (fun a => a.share1 == sl1.share1)
                fun k hk1 hk2 => by
                  obtain ⟨⟨_, _, a1, _, _, _, _⟩, _⟩ := hA k hk1 hk2; simp [a1]
              simp only [hs1] at hf ⊢
              cases h1f : s.alice.zipIdx.find? (fun p => p.1.share1 == sl2.share1) with
              | none =>
                cases h2f : ds.st.alice.zipIdx.find? (fun p => p.1.share1 == sl2.share1) with
                | none => rfl
                | some _ => simp only [h1f, h2f, Option.map_none, Option.map_some] at hf; cases hf
              | some x1 =>
                cases h2f : ds.st.alice.zipIdx.find? (fun p => p.1.share1 == sl2.share1) with
                | none => simp only [h1f, h2f, Option.map_none, Option.map_some] at hf; cases hf
                | some x2 =>
                  simp only [h1f, h2f, Option.map_some, Option.some.injEq] at hf
                  simp only [hf]
        by_cases hTP : isTargetPair iStar jStar s' = true
        · have hfin1 : sl1.phase = .finished := by
            simp only [Bool.and_eq_true, beq_iff_eq] at hfr; exact hfr.1.1
          obtain ⟨hk2w, hk1ab, hau⟩ := hTargetKey hTP hfin1
          have h1eq : h1 (.test, req) s =
              PMF.pure (encSilentOption encBits (some ctx.wWord), s') := by
            cases ideal with
            | false =>
              simp only [h1, simPreChallenger, simBR93Challenger, ← hreq, ite_eq_right hguard,
                hget1, hfr, Bool.false_eq_true, ↓reduceIte, hk1ab, ctx, ddhCplCtx, s']
            | true =>
              simp only [h1, simPreChallenger, simBR93Challenger, ← hreq, ite_eq_right hguard,
                hget1, hfr, ↓reduceIte, hau, PMF.pure_map, ctx, ddhCplCtx, s']
          have h2eq : h2 (.test, req) ds =
              PMF.pure (encSilentOption encBits (some ctx.wWord), ds') := by
            simp only [h2, ddhSimHandler, hab, Bool.false_eq_true, ↓reduceIte,
              show (BR93Op.test == .getParams) = false from rfl,
              show (BR93Op.test == .sendInit) = false from rfl,
              show (BR93Op.test == .sendRespond) = false from rfl,
              show (BR93Op.test == .sendFinish) = false from rfl,
              show (BR93Op.test == .reveal) = false from rfl,
              show (BR93Op.test == .corrupt) = false from rfl,
              ← hreq, ite_eq_right hguard2, hget2, hfr2, hk2w, ProbComp.eval_pure, ds']
          have h1m : (encSilentOption encBits (some ctx.wWord), s') ∈
              (h1 (.test, req) s).support := by simp [h1eq]
          have h2m : (encSilentOption encBits (some ctx.wWord), ds') ∈
              (h2 (.test, req) ds).support := by simp [h2eq]
          have hinv1' := br93AuthInv_pres_pre F S n d pkA skA pkB skB iStar jStar ideal α β γ
            (.test, req) s hinv1 _ _ h1m
          have hinv2' := ddhAuthInv_pres F S ctx (.test, req) ds hinv2 _ _ h2m
          have hbad1' : ddhCplBad1 ctx.uWord ctx.vWord iStar jStar s' = false :=
            ddhCpl_bad1_false_of_tp ctx.uWord ctx.vWord iStar jStar s' hinv1' hTP
          have hbad2' : ddhCplBad2 iStar jStar ds' = false := by
            simp [ddhCplBad2, ds', hab, htpEq' ▸ hTP]
          refine ddhCpl_pure_step F S n d pkA skA pkB skB iStar jStar ideal α β γ
            (.test, req) s ds (encSilentOption encBits (some ctx.wWord)) s' ds' h1eq h2eq
            (Or.inl ?_)
          exact ⟨hinv1', hinv2', hab, hbad1', hbad2', hcA, hcB, rfl, rfl, rfl, hAl, hBl,
            hA, hB, hAUW, hBUW⟩
        · right
          have hTPF : isTargetPair iStar jStar s' = false := Bool.eq_false_iff.mpr hTP
          have hTPF2 : isTargetPair iStar jStar ds'.st = false := htpEq'.symm.trans hTPF
          constructor
          · intro a' s₁' hm
            have hinv1' := br93AuthInv_pres_pre F S n d pkA skA pkB skB iStar jStar ideal
              α β γ (.test, req) s hinv1 a' s₁' hm
            have hsEq : s₁' = s' := by
              simp only [simPreChallenger, simBR93Challenger, ← hreq, ite_eq_right hguard,
                hget1, hfr, ↓reduceIte] at hm
              cases ideal
              · simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_pure_iff,
                  Prod.mk.injEq] at hm
                exact hm.2
              · simp only [↓reduceIte] at hm
                split_ifs at hm
                · simp only [PMF.pure_map, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
                  exact hm.2
                · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
                  exact hm.2
            subst hsEq
            exact ⟨hinv1', by simp [ddhCplBad1, s', hTPF]⟩
          · intro a' ds₁' hm
            have hinv2' := ddhAuthInv_pres F S ctx (.test, req) ds hinv2 a' ds₁' hm
            simp only [ddhSimHandler, hab, Bool.false_eq_true, ↓reduceIte,
              show (BR93Op.test == .getParams) = false from rfl,
              show (BR93Op.test == .sendInit) = false from rfl,
              show (BR93Op.test == .sendRespond) = false from rfl,
              show (BR93Op.test == .sendFinish) = false from rfl,
              show (BR93Op.test == .reveal) = false from rfl,
              show (BR93Op.test == .corrupt) = false from rfl,
              ← hreq, ite_eq_right hguard2, hget2, hfr2, ProbComp.eval_pure,
              PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
            rcases hm with ⟨_, rfl⟩
            exact ⟨hinv2', by simp [ddhCplBad2, ds', hTPF2]⟩
      · have hfr2 : ¬ ((sl2.phase == .finished && !sl2.revealed &&
            !ds.st.hasPartnerRevealed r.role sl2) = true) := by
          rw [← hph, ← hrev, ← hprEq]; exact hfr
        exact ddhCpl_pure_step F S n d pkA skA pkB skB iStar jStar ideal α β γ
          (.test, req) s ds [] s ds
          (by simp only [simPreChallenger, simBR93Challenger, ← hreq, ite_eq_right hguard,
            hget1, ite_eq_right hfr])
          (by simp only [ddhSimHandler, hab, Bool.false_eq_true, ↓reduceIte,
            show (BR93Op.test == .getParams) = false from rfl,
            show (BR93Op.test == .sendInit) = false from rfl,
            show (BR93Op.test == .sendRespond) = false from rfl,
            show (BR93Op.test == .sendFinish) = false from rfl,
            show (BR93Op.test == .reveal) = false from rfl,
            show (BR93Op.test == .corrupt) = false from rfl,
            ← hreq, ite_eq_right hguard2, hget2, ite_eq_right hfr2, ProbComp.eval_pure])
          (Or.inl hSame)
    cases hrole : r.role with
    | left =>
      by_cases hlt : r.sessionIdx < s.alice.length
      · have hlt2 : r.sessionIdx < ds.st.alice.length := hAl ▸ hlt
        obtain ⟨⟨_, _, hs1, hs2, hph, hrev, _⟩, _, heqI⟩ := hA r.sessionIdx hlt hlt2
        refine hTestSlot s.alice[r.sessionIdx] ds.st.alice[r.sessionIdx]
          (by simp [BR93State.getSlot, hrole, List.getElem?_eq_getElem hlt])
          (by simp [BR93State.getSlot, hrole, List.getElem?_eq_getElem hlt2])
          hs1 hs2 hph hrev fun hTP hfin => ?_
        have hidx : r.sessionIdx = iStar := by
          unfold isTargetPair at hTP
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrole,
            beq_self_eq_true] at hTP
          by_contra hne
          have : (r.sessionIdx != iStar) = true := bne_iff_ne.mpr hne
          simp [this] at hTP
        have hsh2V : s.alice[r.sessionIdx].share2 = ctx.vWord := by
          unfold isTargetPair at hTP
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrole, beq_self_eq_true,
            hidx, bne_self_eq_false, List.getElem?_eq_getElem (hidx ▸ hlt)] at hTP
          cases hf : s.bob.zipIdx.find? (fun p =>
              p.1.share1 == s.alice[iStar].share1 && p.1.share2 == s.alice[iStar].share2) with
          | none => simp [hf] at hTP
          | some x =>
            rw [hf] at hTP; dsimp only at hTP
            rcases x with ⟨bSl, j'⟩
            have hjEq : j' = jStar := by simpa [beq_iff_eq] using hTP
            subst hjEq
            obtain ⟨hjLt, hbEq, hbM⟩ := spec_of_find?_zipIdx_eq_some hf
            simp only [Bool.and_eq_true, beq_iff_eq] at hbM
            have hEqA : s.alice[r.sessionIdx] = s.alice[iStar]'(hidx ▸ hlt) := by congr 1
            rw [hEqA, ← hbM.2, ← hbEq]; exact hinv1.2.2.2.1 hjLt
        obtain ⟨_, h1k, h2k⟩ := (heqI hidx).2.1 hfin hsh2V
        refine ⟨h1k, h2k, ?_⟩
        simp only [BR93State.isAuthenticated, hrole, beq_self_eq_true, ↓reduceIte]
        rcases List.any_eq_true.mp ((hinv1.2.1 _ (List.getElem_mem hlt)).2.2 hfin) with
          ⟨b, hbMem, hbM⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hbM
        exact List.any_eq_true.mpr ⟨b, hbMem, by
          simp [BR93Slot.matchesPartner, hfin, hinv1.2.2.2.2.2 b hbMem, hbM.1, hbM.2]⟩
      · have hnone1 : s.getSlot r.role r.sessionIdx = none := by
          simp [BR93State.getSlot, hrole, List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
        have hnone2 : ds.st.getSlot r.role r.sessionIdx = none := by
          simp [BR93State.getSlot, hrole, List.getElem?_eq_none (Nat.le_of_not_lt (hAl ▸ hlt))]
        exact ddhCpl_pure_step F S n d pkA skA pkB skB iStar jStar ideal α β γ
          (.test, req) s ds [] s ds
          (by simp only [simPreChallenger, simBR93Challenger, ← hreq, ite_eq_right hguard, hnone1])
          (by simp only [ddhSimHandler, hab, Bool.false_eq_true, ↓reduceIte,
            show (BR93Op.test == .getParams) = false from rfl,
            show (BR93Op.test == .sendInit) = false from rfl,
            show (BR93Op.test == .sendRespond) = false from rfl,
            show (BR93Op.test == .sendFinish) = false from rfl,
            show (BR93Op.test == .reveal) = false from rfl,
            show (BR93Op.test == .corrupt) = false from rfl,
            ← hreq, ite_eq_right hguard2, hnone2, ProbComp.eval_pure])
          (Or.inl hSame)
    | right =>
      by_cases hlt : r.sessionIdx < s.bob.length
      · have hlt2 : r.sessionIdx < ds.st.bob.length := hBl ▸ hlt
        obtain ⟨⟨_, _, hs1, hs2, hph, hrev, _⟩, _, heqJ⟩ := hB r.sessionIdx hlt hlt2
        refine hTestSlot s.bob[r.sessionIdx] ds.st.bob[r.sessionIdx]
          (by simp [BR93State.getSlot, hrole, List.getElem?_eq_getElem hlt])
          (by simp [BR93State.getSlot, hrole, List.getElem?_eq_getElem hlt2])
          hs1 hs2 hph hrev fun hTP _ => ?_
        have hidx : r.sessionIdx = jStar := by
          unfold isTargetPair at hTP
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrole,
            show (Role.right == .left) = false from rfl] at hTP
          by_contra hne
          have : (r.sessionIdx != jStar) = true := bne_iff_ne.mpr hne
          simp [this] at hTP
        have hsh1U : s.bob[r.sessionIdx].share1 = ctx.uWord := by
          unfold isTargetPair at hTP
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrole,
            show (Role.right == .left) = false from rfl, hidx, bne_self_eq_false,
            List.getElem?_eq_getElem (hidx ▸ hlt)] at hTP
          cases hf : s.alice.zipIdx.find? (fun p => p.1.share1 == s.bob[jStar].share1) with
          | none => simp [hf] at hTP
          | some x =>
            rw [hf] at hTP; dsimp only at hTP
            rcases x with ⟨aSl, i'⟩
            have hiEq : i' = iStar := by simpa [beq_iff_eq] using hTP
            subst hiEq
            obtain ⟨hiLt, haEq, haM⟩ := spec_of_find?_zipIdx_eq_some hf
            simp only [beq_iff_eq] at haM
            have hEqB : s.bob[r.sessionIdx] = s.bob[jStar]'(hidx ▸ hlt) := by congr 1
            rw [hEqB, ← haM, ← haEq]; exact hinv1.2.2.1 hiLt
        obtain ⟨_, h1k, h2k⟩ := (heqJ hidx).1 hsh1U
        refine ⟨h1k, h2k, ?_⟩
        simp only [BR93State.isAuthenticated, hrole,
          show (Role.right == .left) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        exact hinv1.1 _ (List.getElem_mem hlt)
      · have hnone1 : s.getSlot r.role r.sessionIdx = none := by
          simp [BR93State.getSlot, hrole, List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
        have hnone2 : ds.st.getSlot r.role r.sessionIdx = none := by
          simp [BR93State.getSlot, hrole, List.getElem?_eq_none (Nat.le_of_not_lt (hBl ▸ hlt))]
        exact ddhCpl_pure_step F S n d pkA skA pkB skB iStar jStar ideal α β γ
          (.test, req) s ds [] s ds
          (by simp only [simPreChallenger, simBR93Challenger, ← hreq, ite_eq_right hguard, hnone1])
          (by simp only [ddhSimHandler, hab, Bool.false_eq_true, ↓reduceIte,
            show (BR93Op.test == .getParams) = false from rfl,
            show (BR93Op.test == .sendInit) = false from rfl,
            show (BR93Op.test == .sendRespond) = false from rfl,
            show (BR93Op.test == .sendFinish) = false from rfl,
            show (BR93Op.test == .reveal) = false from rfl,
            show (BR93Op.test == .corrupt) = false from rfl,
            ← hreq, ite_eq_right hguard2, hnone2, ProbComp.eval_pure])
          (Or.inl hSame)

/-- Exact relational coupling for fixed `(α, β, γ)` between `simPreChallenger (pure α) (pure β)
(pure γ)` and `ddhSimHandler` on `(α • g, β • g, (if ideal then γ else α * β) • g)`. -/
theorem simPreChallenger_couple_ddh (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (iStar jStar : ℕ) (ideal : Bool)
    (adversary : BR93Adversary) (α β γ : ZMod (F.order d)) :
    let wExp : ZMod (F.order d) := if ideal then γ else α * β
    let ctx : DDHSimCtx F :=
      ⟨n, d, F.encode d (α • F.generator d), F.encode d (β • F.generator d),
        F.encode d (wExp • F.generator d), pkA, skA, pkB, skB, iStar, jStar⟩
    (ProbOracleComp.runWith
      (simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal
        (PMF.pure α) (PMF.pure β) (PMF.pure γ))
      (adversary n []) {}).map
        (fun p => p.1 && !(p.2.corruptedAlice || p.2.corruptedBob) &&
          isTargetPair iStar jStar p.2) =
    (ProbOracleComp.runWith (fun q ds => ProbComp.eval (ddhSimHandler F S ctx q ds))
      (adversary n []) {}).map
        (fun out => out.1 && !(out.2.st.corruptedAlice || out.2.st.corruptedBob) &&
          !out.2.aborted && isTargetPair iStar jStar out.2.st) := by
  intro wExp ctx
  let h1 := simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal
    (PMF.pure α) (PMF.pure β) (PMF.pure γ)
  let h2 : BR93Op × List Bool → StateT DDHSimState PMF (List Bool) :=
    fun q ds => ProbComp.eval (ddhSimHandler F S ctx q ds)
  let rel := ddhCplRel F n d pkA skA pkB skB iStar jStar ideal α β γ
  let dead1 := ddhCplDead1 ctx.uWord ctx.vWord iStar jStar
  let dead2 := ddhCplDead2 iStar jStar
  let post1 (p : Bool × BR93State) : Bool :=
    p.1 && !(p.2.corruptedAlice || p.2.corruptedBob) && isTargetPair iStar jStar p.2
  let post2 (p : Bool × DDHSimState) : Bool :=
    p.1 && !(p.2.st.corruptedAlice || p.2.st.corruptedBob) && !p.2.aborted &&
      isTargetPair iStar jStar p.2.st
  refine runWith_map_eq_of_rel_dead h1 h2 rel dead1 dead2 post1 post2 ?_ ?_ ?_ ?_ ?_ ?_
    (adversary n []) {} {} ?_
  · intro b s ds hr
    have hTP := (ddhCpl_rel_agree F n d pkA skA pkB skB iStar jStar ideal α β γ hr).1
    obtain ⟨_, _, hab, _, _, hcA, hcB, _⟩ := hr
    simp only [post1, post2, hcA, hcB, hab, Bool.not_false, Bool.and_true, hTP]
  · intro b s ⟨hinv, hbad⟩
    have htp : isTargetPair iStar jStar s = false := by
      cases h : isTargetPair iStar jStar s with
      | false => rfl
      | true =>
        have := ddhCpl_bad1_false_of_tp ctx.uWord ctx.vWord iStar jStar s hinv h
        rw [hbad] at this; cases this
    simp [post1, htp]
  · intro b ds ⟨_, hbad⟩
    simp only [ddhCplBad2, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hbad
    rcases hbad with hab | ⟨_, htp⟩
    · simp [post2, hab]
    · simp [post2, htp]
  · intro q s ⟨hinv, hbad⟩ a s' hm
    have hinv' := br93AuthInv_pres_pre F S n d pkA skA pkB skB iStar jStar ideal α β γ
      q s hinv a s' hm
    refine ⟨hinv', ?_⟩
    have hMono := simPreChallenger_step_mono F S n d pkA skA pkB skB iStar jStar ideal
      (PMF.pure α) (PMF.pure β) (PMF.pure γ) q s a s' hm
    simp only [ddhCplBad1, Bool.or_eq_true] at hbad ⊢
    rcases hbad with (ht | hArev) | hBrev
    · left; left
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at ht ⊢
      exact ⟨(hMono.2.2.1 ht.1).1,
        (ddhCpl_h1_tp F S n d pkA skA pkB skB iStar jStar ideal α β γ hinv hm ht.1).trans ht.2⟩
    · left; right
      cases hget : s.alice[iStar]? with
      | none => simp [hget] at hArev
      | some sl =>
        rw [hget] at hArev; dsimp only at hArev
        simp only [Bool.and_eq_true, beq_iff_eq] at hArev
        have hiLt := (List.getElem?_eq_some_iff.mp hget).1
        have hEq := Option.some.inj ((List.getElem?_eq_getElem hiLt).symm.trans hget)
        obtain ⟨hiLt', hs1, hs2, hrev⟩ := hMono.2.2.2.1 iStar hiLt
        have hfin : sl.phase = .finished :=
          (hinv.2.1 sl (List.mem_of_getElem? hget)).2.1 hArev.1.1
        rw [List.getElem?_eq_getElem hiLt']; dsimp only
        rw [hs1, (hs2 (by rw [hEq]; exact hfin)).1, hEq, hrev (by rw [hEq]; exact hArev.1.1),
          hArev.1.2, hArev.2]
        simp
    · right
      cases hget : s.bob[jStar]? with
      | none => simp [hget] at hBrev
      | some sl =>
        rw [hget] at hBrev; dsimp only at hBrev
        simp only [Bool.and_eq_true, beq_iff_eq] at hBrev
        have hjLt := (List.getElem?_eq_some_iff.mp hget).1
        have hEq := Option.some.inj ((List.getElem?_eq_getElem hjLt).symm.trans hget)
        obtain ⟨hjLt', hs1, hs2, hrev⟩ := hMono.2.2.2.2 jStar hjLt
        rw [List.getElem?_eq_getElem hjLt']; dsimp only
        rw [hs1, hs2, hEq, hrev (by rw [hEq]; exact hBrev.1.1), hBrev.1.2, hBrev.2]
        simp
  · intro q ds ⟨hinv, hbad⟩ a ds' hm
    have hinv' := ddhAuthInv_pres F S ctx q ds hinv a ds' hm
    refine ⟨hinv', ?_⟩
    have hMono := ddhSimHandler_step_mono F S ctx q ds a ds' hm
    simp only [ddhCplBad2, Bool.or_eq_true] at hbad ⊢
    rcases hbad with hab | ht
    · left; rw [hMono.1 hab]; exact hab
    · right
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at ht ⊢
      exact ⟨(hMono.2.2.2.1 ht.1).1, (ddhCpl_h2_tp F S ctx hinv hm ht.1).trans ht.2⟩
  · rintro ⟨op, req⟩ s ds hr
    cases op with
    | getParams =>
      exact ddhCpl_pure_step F S n d pkA skA pkB skB iStar jStar ideal α β γ
        (.getParams, req) s ds (encBR93Public F ⟨d, pkA, pkB⟩) s ds rfl
        (by simp [ddhSimHandler, hr.2.2.1, ddhCplCtx]) (Or.inl hr)
    | sendInit =>
      exact ddhCpl_step_sendInit F S n d pkA skA pkB skB iStar jStar ideal α β γ req s ds hr
    | sendRespond =>
      exact ddhCpl_step_sendRespond F S n d pkA skA pkB skB iStar jStar ideal α β γ req s ds hr
    | sendFinish =>
      exact ddhCpl_step_sendFinish F S n d pkA skA pkB skB iStar jStar ideal α β γ req s ds hr
    | reveal =>
      exact ddhCpl_step_reveal F S n d pkA skA pkB skB iStar jStar ideal α β γ req s ds hr
    | corrupt =>
      exact ddhCpl_step_corrupt F S n d pkA skA pkB skB iStar jStar ideal α β γ req s ds hr
    | test =>
      exact ddhCpl_step_test F S n d pkA skA pkB skB iStar jStar ideal α β γ req s ds hr
  · refine ⟨⟨fun _ h => by simp at h, fun _ h => by simp at h, fun h => by simp at h,
        fun h => by simp at h, by simp, fun _ h => by simp at h⟩,
      ⟨fun _ h => by simp at h, fun _ h => by simp at h, by simp⟩,
      rfl, by simp [ddhCplBad1], by simp [ddhCplBad2], rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ h => by simp at h, fun _ h => by simp at h, by simp, by simp⟩

end Cslib.Crypto.Protocols.AKE
