/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AKE.BR93.Defs
public import CslibFrontier.Crypto.Protocols.AKE.BR93.Forge
public import CslibFrontier.Crypto.Protocols.AKE.BR93.DDH
import CslibFrontier.Crypto.Protocols.AKE.BR93.Hop3Couple
import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible

/-!
# Bellare–Rogaway 1993 (BR93) authenticated key exchange security proof

Re-exports the BR93 definitions, `unauthDH` active MITM attack (`br93Advantage = 1`), and
`signedDH` protocol from `CslibFrontier.Crypto.Protocols.AKE.BR93.Defs`, the certified EUF-CMA
reductions `signedDHToEUFCMAA` and `signedDHToEUFCMAB` from
`CslibFrontier.Crypto.Protocols.AKE.BR93.Forge`, and the certified DDH distinguisher
`signedDHToDDH` from `CslibFrontier.Crypto.Protocols.AKE.BR93.DDH`, and proves the concrete
multi-session advantage bound `br93Advantage_signedDH_le` and asymptotic `BR93Secure` theorem
`br93Secure_signedDH`.

Mathematical background context: M. Bellare and P. Rogaway, *Entity Authentication and Key
Distribution*, CRYPTO 1993; compare [BonehShoup2023], §21.9, pp. 885–888.

## Model scope

The BR93 experiment models two honest long-term identities (`Role.left` / Alice and `Role.right` /
Bob) with unbounded concurrent sessions, active `Send` / `Reveal` / `Corrupt` / `Test` queries,
and timeless BR93 freshness (neither party may be corrupted before `Test`, and `Corrupt` is
disabled after `Test`). Under this model, `signedDH F S` achieves concrete and asymptotic
`BR93Secure` under `F.DDH` ([BonehShoup2023], Attack Game 10.6 and Definition 10.8, pp. 410–411)
and `S.EUFCMA` ([BonehShoup2023], Attack Game 13.1 and Definition 13.2, pp. 529–530), with an
efficiently samplable group setup `setupComp` (used by the EUF-CMA reductions).

## Main results

* `Cslib.Crypto.Protocols.AKE.br93Advantage_signedDH_le`: concrete multi-session BR93 advantage
  bound for `signedDH F S`.
* `Cslib.Crypto.Protocols.AKE.br93Secure_signedDH`: asymptotic `BR93Secure` of `signedDH F S`
  from `F.DDH` and `S.EUFCMA`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 10.5 (Attack Game 10.6, Definition 10.8, pp. 410–411),
  Section 13.1 (Attack Game 13.1, Definition 13.2, pp. 529–530), and Section 21.9 (pp. 885–888).
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Crypto Cslib.Crypto.AKE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Hop 3 advantage bound and main BR93 theorems -/

private theorem simPreChallenger_eq_simBR93 (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (iStar jStar : ℕ) (ideal : Bool) :
    let dSample : PMF (ZMod (F.order d)) :=
      (ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))
    let dUnif : PMF (ZMod (F.order d)) := PMF.uniformOfFintype (ZMod (F.order d))
    simBR93Challenger F S n d pkA skA pkB skB false true true
        (if ideal then some ((signedDH F S).idealKey d) else none) =
      simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal dSample dSample dUnif := by
  intro dSample dUnif
  have hSV : dSample.map ZMod.val = ProbComp.eval (F.sampleExp n d) := by
    simp only [dSample, PMF.map_comp, Function.comp_def]
    trans (ProbComp.eval (F.sampleExp n d)).map id
    · refine PMF.bind_congr_on_support _ _ _ fun a ha => ?_
      simp [ZMod.val_natCast, Nat.mod_eq_of_lt (F.lt_order_of_mem_support_sampleExp ha)]
    · exact PMF.map_id _
  funext ⟨op, req⟩ s
  cases op with
  | sendInit =>
    have hI : (if s.alice.length == iStar then dSample.map ZMod.val
        else ProbComp.eval (F.sampleExp n d)) = ProbComp.eval (F.sampleExp n d) := by
      rw [hSV]; split_ifs <;> rfl
    simp only [simPreChallenger, hI]
    simp only [simBR93Challenger, signedDH, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.map, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun sigA => ?_))
    have hdec : (decSignedDHWireMsg.decode
        (encSignedDHWireMsg ⟨F.smul (d, a, F.encode d (F.generator d)), sigA⟩)).share =
        F.smul (d, a, F.encode d (F.generator d)) :=
      congrArg SignedDHWireMsg.share (decSignedDHWireMsg.decode_enc _)
    simp only [hdec]
  | sendRespond =>
    have hI : (if s.bob.length == jStar then dSample.map ZMod.val
        else ProbComp.eval (F.sampleExp n d)) = ProbComp.eval (F.sampleExp n d) := by
      rw [hSV]; split_ifs <;> rfl
    simp only [simPreChallenger, hI, simBR93Challenger, Bool.true_and]
  | getParams | sendFinish | reveal | corrupt | test =>
    cases ideal <;> rfl

private theorem simPreChallenger_length_le_add_one (F : PrimeOrderGroupFamily)
    (S : WordSignatureScheme) (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool)
    (iStar jStar : ℕ) (ideal : Bool) (dA dB dC : PMF (ZMod (F.order d)))
    (q : BR93Op × List Bool) (s : BR93State) (a : List Bool) (s' : BR93State)
    (hm : (a, s') ∈
      (simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal dA dB dC q s).support) :
    s'.alice.length ≤ s.alice.length + 1 ∧ s'.bob.length ≤ s.bob.length + 1 := by
  have hMono := simPreChallenger_step_mono F S n d pkA skA pkB skB iStar jStar ideal
    dA dB dC q s a s' hm
  rcases q with ⟨op, req⟩
  cases op with
  | sendInit =>
    simp only [simPreChallenger, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
      Prod.mk.injEq] at hm
    rcases hm with ⟨_, _, _, _, _, rfl⟩
    exact ⟨by simp, Nat.le_succ _⟩
  | sendRespond =>
    simp only [simPreChallenger] at hm
    set w := decSignedDHWireMsg.decode req
    by_cases hver : (encSignedDHWireMsg w == req &&
        S.verify pkA (encSignedDHAuthPayload (.init pkA pkB w.share)) w.sig) = true
    · rw [ite_eq_left hver] at hm
      by_cases hnof : (!(s.alice.any fun a => a.share1 == w.share)) = true
      · rw [ite_eq_left hnof] at hm
        simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩; exact ⟨Nat.le_succ _, Nat.le_succ _⟩
      · rw [ite_eq_right hnof] at hm
        simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, _, _, _, _, rfl⟩; exact ⟨Nat.le_succ _, by simp⟩
    · rw [ite_eq_right hver] at hm
      simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩; exact ⟨Nat.le_succ _, Nat.le_succ _⟩
  | getParams | sendFinish | reveal | corrupt | test =>
    have hA := hMono.1.2 (by rintro ⟨⟩)
    have hB := hMono.2.1.2 (by rintro ⟨⟩)
    omega

private theorem simPreChallenger_tested_unchanged (F : PrimeOrderGroupFamily)
    (S : WordSignatureScheme) (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool)
    (iStar jStar : ℕ) (ideal : Bool) (dA dB dC : PMF (ZMod (F.order d)))
    (op : BR93Op) (hop : op ≠ .test) (req : List Bool) (s : BR93State)
    (a : List Bool) (s' : BR93State)
    (hm : (a, s') ∈ (simPreChallenger F S n d pkA skA pkB skB iStar jStar ideal
      dA dB dC (op, req) s).support) :
    s'.tested = s.tested := by
  cases op with
  | test => exact (hop rfl).elim
  | getParams =>
    simp only [simPreChallenger, simBR93Challenger, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    rw [hm.2]
  | sendInit =>
    simp only [simPreChallenger, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
      Prod.mk.injEq] at hm
    rcases hm with ⟨_, _, _, _, _, rfl⟩; rfl
  | sendRespond =>
    simp only [simPreChallenger] at hm
    set w := decSignedDHWireMsg.decode req
    by_cases hver : (encSignedDHWireMsg w == req &&
        S.verify pkA (encSignedDHAuthPayload (.init pkA pkB w.share)) w.sig) = true
    · rw [ite_eq_left hver] at hm
      by_cases hnof : (!(s.alice.any fun a => a.share1 == w.share)) = true
      · rw [ite_eq_left hnof] at hm
        simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rw [hm.2]
      · rw [ite_eq_right hnof] at hm
        simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, _, _, _, _, rfl⟩; rfl
    · rw [ite_eq_right hver] at hm
      simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rw [hm.2]
  | sendFinish =>
    simp only [simPreChallenger, simBR93Challenger] at hm
    cases hget : s.alice[(decBR93FinishReq.decode req).sessionIdx]? with
    | none =>
      rw [hget] at hm; dsimp only at hm
      simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rw [hm.2]
    | some sl =>
      rw [hget] at hm; dsimp only at hm
      split_ifs at hm <;>
        (simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rw [hm.2])
  | reveal =>
    simp only [simPreChallenger, simBR93Challenger] at hm
    cases hget : s.getSlot (decBR93SessionRef.decode req).role
        (decBR93SessionRef.decode req).sessionIdx with
    | none =>
      rw [hget] at hm; dsimp only at hm
      simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rw [hm.2]
    | some sl =>
      rw [hget] at hm; dsimp only at hm
      split_ifs at hm
      · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩
        cases (decBR93SessionRef.decode req).role <;> rfl
      · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rw [hm.2]
  | corrupt =>
    simp only [simPreChallenger, simBR93Challenger, Bool.false_eq_true, ↓reduceIte] at hm
    split_ifs at hm
    · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rw [hm.2]
    · cases hro : decRole.decode req <;>
        (rw [hro] at hm; dsimp only at hm
         simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rw [hm.2])

private theorem advantage_simBR93Game_noForge_le_ddh (F : PrimeOrderGroupFamily)
    (S : WordSignatureScheme) (setup : ℕ → PMF F.Desc) (qBound : ℕ → ℕ)
    (adversary : BR93Adversary) (n : ℕ)
    (hQ : (adversary n []).IsQueryBounded (qBound n)) :
    Game.advantage
      (simBR93Game F S setup true true (fun _ => none) adversary n)
      (simBR93Game F S setup true true (fun d => some ((signedDH F S).idealKey d)) adversary n) ≤
      (dyadicSize (qBound n) : ℝ≥0) ^ 2 *
        Game.advantage
          (F.ddhRealGame setup (signedDHToDDH F S qBound adversary) n)
          (F.ddhRandomGame setup (signedDHToDDH F S qBound adversary) n) +
        (4 * (dyadicSize (qBound n) : ℝ≥0) ^ 2) / 2 ^ n := by
  let M := dyadicSize (qBound n)
  have hMpos : 0 < M := dyadicSize_pos (qBound n)
  have hQltM : qBound n < M := lt_dyadicSize (qBound n)
  have hGap (d : F.Desc) (pkA skA pkB skB : List Bool) :
      let hReal := simBR93Challenger F S n d pkA skA pkB skB false true true none
      let hIdeal := simBR93Challenger F S n d pkA skA pkB skB false true true
        (some ((signedDH F S).idealKey d))
      let gReal : Game := (ProbOracleComp.runWith hReal (adversary n []) {}).map
        fun p => p.1 && !(p.2.corruptedAlice || p.2.corruptedBob)
      let gIdeal : Game := (ProbOracleComp.runWith hIdeal (adversary n []) {}).map
        fun p => p.1 && !(p.2.corruptedAlice || p.2.corruptedBob)
      let ddhOf (u v w : F.Carrier d) (iStar jStar : ℕ) : Game :=
        (ProbOracleComp.runWith
          (fun q ds => ProbComp.eval (ddhSimHandler F S
            ⟨n, d, F.encode d u, F.encode d v, F.encode d w,
              pkA, skA, pkB, skB, iStar, jStar⟩ q ds))
          (adversary n []) {}).map fun out =>
            out.1 && !(out.2.st.corruptedAlice || out.2.st.corruptedBob) &&
              !out.2.aborted && isTargetPair iStar jStar out.2.st
      let ddhReal : Game :=
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
            (PMF.uniformOfFintype (Fin M)).bind fun i =>
              (PMF.uniformOfFintype (Fin M)).bind fun j =>
                ddhOf (α • F.generator d) (β • F.generator d)
                  ((α * β) • F.generator d) i.val j.val
      let ddhRand : Game :=
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ =>
              (PMF.uniformOfFintype (Fin M)).bind fun i =>
                (PMF.uniformOfFintype (Fin M)).bind fun j =>
                  ddhOf (α • F.generator d) (β • F.generator d) (γ • F.generator d) i.val j.val
      |(Game.succProbability gReal : ℝ) - Game.succProbability gIdeal -
        ((M : ℝ) ^ 2 * ((Game.succProbability ddhReal : ℝ) - Game.succProbability ddhRand))| ≤
          (4 * (M : ℝ) ^ 2) / (2 : ℝ) ^ n := by
    intro hReal hIdeal gReal gIdeal ddhOf ddhReal ddhRand
    let dSample : PMF (ZMod (F.order d)) :=
      (ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))
    let dUnif : PMF (ZMod (F.order d)) := PMF.uniformOfFintype (ZMod (F.order d))
    have hEqPre (i j : ℕ) (ideal : Bool) : (if ideal then hIdeal else hReal) =
        simPreChallenger F S n d pkA skA pkB skB i j ideal dSample dSample dUnif := by
      simpa only [hReal, hIdeal, apply_ite] using
        simPreChallenger_eq_simBR93 F S n d pkA skA pkB skB i j ideal
    -- 1. Every tested state in `hReal` or `hIdeal` has `targetPair = some (i, j)` with `i, j < M`.
    have hSupportTarget (ideal : Bool) :
        ∀ b s, (b, s) ∈ (ProbOracleComp.runWith
          (if ideal then hIdeal else hReal) (adversary n []) {}).support →
          s.tested = true → ∃ i : Fin M, ∃ j : Fin M, targetPair s = some (i.val, j.val) := by
      let hC := if ideal then hIdeal else hReal
      let invS (st : BR93State ×
          OracleComp.Transcript (fun _ : BR93Op × List Bool => List Bool)) : Prop :=
        st.1.alice.length ≤ st.2.length ∧ st.1.bob.length ≤ st.2.length ∧ ddhAuthInv st.1
      have hInvPres : ∀ q st, invS st → ∀ a st',
          (a, st') ∈ (OracleComp.withTranscript hC q st).support → invS st' := by
        rintro q ⟨s, tr⟩ ⟨hAl, hBl, hinv⟩ a ⟨s', tr'⟩ hm
        simp only [OracleComp.withTranscript, PMF.mem_support_map_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨⟨a', s''⟩, hm, rfl, rfl, rfl⟩
        rw [show hC = simPreChallenger F S n d pkA skA pkB skB 0 0 ideal dSample dSample dUnif
          from hEqPre 0 0 ideal] at hm
        obtain ⟨hLA, hLB⟩ := simPreChallenger_length_le_add_one F S n d pkA skA pkB skB 0 0 ideal
          dSample dSample dUnif q s a' s'' hm
        have hInv' := simPreChallenger_ddhAuthInv_pres F S n d pkA skA pkB skB 0 0 ideal
          dSample dSample dUnif q s hinv a' s'' hm
        exact ⟨hLA.trans (Nat.add_le_add_right hAl 1),
          hLB.trans (Nat.add_le_add_right hBl 1), hInv'⟩
      intro b s hmem ht
      have hlift := ProbOracleComp.run_interpret_withTranscript hC (adversary n []) {} []
      rw [← hlift, PMF.mem_support_map_iff] at hmem
      rcases hmem with ⟨⟨b', s', tr⟩, hmemT, heq⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      have hInvEnd : invS (s', tr) :=
        ProbOracleComp.runWith_invariant (OracleComp.withTranscript hC) invS hInvPres
          (adversary n []) ({}, [])
          ⟨by simp, by simp, fun _ h => by simp at h, fun _ h => by simp at h, by simp⟩
          b' (s', tr) hmemT
      have hTrLe : tr.length ≤ qBound n := hQ.length_transcript_le hC hmemT
      obtain ⟨hAl, hBl, hBobA, hAliA, hTest⟩ := hInvEnd
      obtain ⟨tsl, htget, htfin⟩ := hTest ht
      cases hr : s'.testRole with
      | left =>
        simp only [BR93State.getSlot, hr, beq_self_eq_true, ↓reduceIte] at htget
        have hiLt : s'.testIdx < s'.alice.length := (List.getElem?_eq_some_iff.mp htget).1
        have hany := (hAliA tsl (List.mem_of_getElem? htget)).2 htfin
        obtain ⟨bSl, j, hf, hjLt, _, _⟩ := exists_find?_zipIdx_of_any s'.bob _ hany
        refine ⟨⟨s'.testIdx, (hiLt.trans_le (hAl.trans hTrLe)).trans hQltM⟩,
          ⟨j, (hjLt.trans_le (hBl.trans hTrLe)).trans hQltM⟩, ?_⟩
        simp [targetPair, ht, hr, htget, hf]
      | right =>
        simp only [BR93State.getSlot, hr, show (Role.right == .left) = false from rfl,
          Bool.false_eq_true, ↓reduceIte] at htget
        have hjLt : s'.testIdx < s'.bob.length := (List.getElem?_eq_some_iff.mp htget).1
        have hany := hBobA tsl (List.mem_of_getElem? htget)
        obtain ⟨aSl, i, hf, hiLt, _, _⟩ := exists_find?_zipIdx_of_any s'.alice _ hany
        refine ⟨⟨i, (hiLt.trans_le (hAl.trans hTrLe)).trans hQltM⟩,
          ⟨s'.testIdx, (hjLt.trans_le (hBl.trans hTrLe)).trans hQltM⟩, ?_⟩
        simp [targetPair, ht, hr, htget, hf]
    -- 2. Untested runs agree identically between `hReal` and `hIdeal`.
    have hUntested :
        (Game.succProbability ((ProbOracleComp.runWith hReal (adversary n []) {}).map fun p =>
          p.1 && !(p.2.corruptedAlice || p.2.corruptedBob) && !p.2.tested) : ℝ) =
        Game.succProbability ((ProbOracleComp.runWith hIdeal (adversary n []) {}).map fun p =>
          p.1 && !(p.2.corruptedAlice || p.2.corruptedBob) && !p.2.tested) := by
      congr 1
      let postU (p : Bool × BR93State) : Bool :=
        p.1 && !(p.2.corruptedAlice || p.2.corruptedBob) && !p.2.tested
      have hEq : (ProbOracleComp.runWith hReal (adversary n []) {}).map postU =
          (ProbOracleComp.runWith hIdeal (adversary n []) {}).map postU :=
        runWith_map_eq_of_rel_dead hReal hIdeal (fun s₁ s₂ => s₁ = s₂ ∧ s₁.tested = false)
          (fun s => s.tested = true) (fun s => s.tested = true) postU postU
          (fun b s₁ s₂ ⟨h, _⟩ => by rw [h])
          (fun b s ht => by simp [postU, ht])
          (fun b s ht => by simp [postU, ht])
          (fun q s ht a s' hm => by
            have h0 := hEqPre 0 0 false; simp only [Bool.false_eq_true, ↓reduceIte] at h0
            rw [h0] at hm
            exact ((simPreChallenger_step_mono F S n d pkA skA pkB skB 0 0 false
              dSample dSample dUnif q s a s' hm).2.2.1 ht).1)
          (fun q s ht a s' hm => by
            have h1 := hEqPre 0 0 true; simp only [↓reduceIte] at h1
            rw [h1] at hm
            exact ((simPreChallenger_step_mono F S n d pkA skA pkB skB 0 0 true
              dSample dSample dUnif q s a s' hm).2.2.1 ht).1)
          (fun ⟨op, req⟩ s₁ s₂ ⟨hEqS, hnt⟩ => by
            subst hEqS
            by_cases hop : op = .test
            · subst hop
              simp only [hReal, hIdeal, simBR93Challenger]
              by_cases hguard : (s₁.tested || s₁.corruptedAlice || s₁.corruptedBob) = true
              · left
                refine ⟨PMF.pure ([], s₁, s₁), by simp [hguard], by simp [hguard],
                  fun a' s' s'' hm => ?_⟩
                simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
                rcases hm with ⟨_, rfl, rfl⟩; exact Or.inl ⟨rfl, hnt⟩
              · rw [ite_eq_right hguard, ite_eq_right hguard]
                cases hget : s₁.getSlot (decBR93SessionRef.decode req).role
                    (decBR93SessionRef.decode req).sessionIdx with
                | none =>
                  left
                  refine ⟨PMF.pure ([], s₁, s₁), by simp, by simp, fun a' s' s'' hm => ?_⟩
                  simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
                  rcases hm with ⟨_, rfl, rfl⟩; exact Or.inl ⟨rfl, hnt⟩
                | some sl =>
                  dsimp only
                  by_cases hfr : (sl.phase == .finished && !sl.revealed &&
                      !s₁.hasPartnerRevealed (decBR93SessionRef.decode req).role sl) = true
                  · right
                    rw [ite_eq_left hfr, ite_eq_left hfr]
                    refine ⟨fun a s' hm => ?_, fun a s' hm => ?_⟩
                    · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
                      rcases hm with ⟨_, rfl⟩; rfl
                    · split_ifs at hm
                      · simp only [PMF.mem_support_map_iff, Prod.mk.injEq] at hm
                        rcases hm with ⟨_, _, _, rfl⟩; rfl
                      · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
                        rcases hm with ⟨_, rfl⟩; rfl
                  · left
                    rw [ite_eq_right hfr, ite_eq_right hfr]
                    refine ⟨PMF.pure ([], s₁, s₁), by simp, by simp, fun a' s' s'' hm => ?_⟩
                    simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
                    rcases hm with ⟨_, rfl, rfl⟩; exact Or.inl ⟨rfl, hnt⟩
            · have hEqOp : hReal (op, req) s₁ = hIdeal (op, req) s₁ := by
                cases op with
                | test => exact (hop rfl).elim
                | getParams | sendInit | sendRespond | sendFinish | reveal | corrupt => rfl
              left
              refine ⟨(hReal (op, req) s₁).map fun x => (x.1, x.2, x.2),
                by simp only [PMF.map_comp, Function.comp_def]; exact PMF.map_id _,
                by rw [← hEqOp]; simp only [PMF.map_comp, Function.comp_def]; exact PMF.map_id _,
                fun a' s' s'' hm => ?_⟩
              rw [PMF.mem_support_map_iff] at hm
              rcases hm with ⟨⟨a, s₀⟩, hm0, heq⟩; cases heq
              left
              have h0 := hEqPre 0 0 false; simp only [Bool.false_eq_true, ↓reduceIte] at h0
              rw [h0] at hm0
              have htEq := simPreChallenger_tested_unchanged F S n d pkA skA pkB skB 0 0 false
                dSample dSample dUnif op hop req s₁ a s₀ hm0
              exact ⟨rfl, htEq.trans hnt⟩)
          (adversary n []) {} {} ⟨rfl, rfl⟩
      exact congrArg Game.succProbability hEq
    -- 3. Partitioning a run over `Fin M × Fin M`.
    have hPartition (μ : PMF (Bool × BR93State))
        (hSup : ∀ b s, (b, s) ∈ μ.support → s.tested = true →
          ∃ i : Fin M, ∃ j : Fin M, targetPair s = some (i.val, j.val)) :
        (Game.succProbability (μ.map fun p => p.1 && !(p.2.corruptedAlice || p.2.corruptedBob)) :
            ℝ) =
          (Game.succProbability (μ.map fun p =>
            p.1 && !(p.2.corruptedAlice || p.2.corruptedBob) && !p.2.tested) : ℝ) +
          ∑ ij : Fin M × Fin M, (Game.succProbability (μ.map fun p =>
            p.1 && !(p.2.corruptedAlice || p.2.corruptedBob) &&
              isTargetPair ij.1.val ij.2.val p.2) : ℝ) := by
      have hEqENN :
          (μ.map fun p => p.1 && !(p.2.corruptedAlice || p.2.corruptedBob)) true =
          (μ.map fun p => p.1 && !(p.2.corruptedAlice || p.2.corruptedBob) && !p.2.tested) true +
          ∑ ij : Fin M × Fin M, (μ.map fun p =>
            p.1 && !(p.2.corruptedAlice || p.2.corruptedBob) &&
              isTargetPair ij.1.val ij.2.val p.2) true := by
        simp only [PMF.map_apply]
        rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), ← tsum_add]
        refine tsum_congr fun ⟨b, s⟩ => ?_
        by_cases hμ0 : μ (b, s) = 0
        · simp [hμ0]
        · have hmem : (b, s) ∈ μ.support := (PMF.mem_support_iff _ _).mpr hμ0
          cases hb : b && !(s.corruptedAlice || s.corruptedBob) with
          | false => simp
          | true =>
            cases ht : s.tested with
            | false =>
              have hnot : ∀ ij : Fin M × Fin M, isTargetPair ij.1.val ij.2.val s = false := by
                intro ij; simp [isTargetPair, ht]
              simp [hnot]
            | true =>
              obtain ⟨i₀, j₀, htp⟩ := hSup b s hmem ht
              have hsum : (∑ ij : Fin M × Fin M,
                  if true = (true && isTargetPair ij.1.val ij.2.val s) then μ (b, s) else 0) =
                  μ (b, s) := by
                rw [Finset.sum_eq_single (i₀, j₀)]
                · simp [isTargetPair_eq_decide, htp]
                · intro ij _ hne
                  have hne' : ¬ (targetPair s = some (ij.1.val, ij.2.val)) := by
                    rw [htp, Option.some.injEq, Prod.mk.injEq]
                    intro ⟨h1, h2⟩
                    exact hne (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm))
                  simp [isTargetPair_eq_decide, hne']
                · intro h; exact (h (Finset.mem_univ _)).elim
              simp only [Bool.not_true, Bool.and_false, Bool.true_eq_false, ↓reduceIte, zero_add]
              convert hsum.symm using 2
              split_ifs <;> rfl
      have hCoe := congrArg ENNReal.toReal hEqENN
      rw [ENNReal.toReal_add (PMF.apply_ne_top _ _)
        (ENNReal.sum_ne_top.mpr fun _ _ => PMF.apply_ne_top _ _),
        ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)] at hCoe
      simpa only [Game.coe_succProbability] using hCoe
    -- 4. Per fixed `(i, j) : Fin M × Fin M` and `ideal : Bool`, presample `(a_i, b_j)` and `γ`,
    -- replace `sampleExp` by uniform (`≤ 2 / 2 ^ n`), and couple via `simPreChallenger_couple_ddh`.
    have hPerPair (i j : Fin M) (ideal : Bool) :
        Game.advantage
          ((ProbOracleComp.runWith (if ideal then hIdeal else hReal) (adversary n []) {}).map
            fun p => p.1 && !(p.2.corruptedAlice || p.2.corruptedBob) &&
              isTargetPair i.val j.val p.2)
          ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
              if ideal then
                (PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ =>
                  ddhOf (α • F.generator d) (β • F.generator d) (γ • F.generator d) i.val j.val
              else
                ddhOf (α • F.generator d) (β • F.generator d) ((α * β) • F.generator d)
                  i.val j.val) ≤
          2 / (2 : ℝ≥0) ^ n := by
      have hPresA (dA dB dC : PMF (ZMod (F.order d))) :
          ProbOracleComp.runWith
            (simPreChallenger F S n d pkA skA pkB skB i.val j.val ideal dA dB dC)
            (adversary n []) {} =
          dA.bind fun α => ProbOracleComp.runWith
            (simPreChallenger F S n d pkA skA pkB skB i.val j.val ideal (PMF.pure α) dB dC)
            (adversary n []) {} :=
        runWith_presample_once
          (fun d' => simPreChallenger F S n d pkA skA pkB skB i.val j.val ideal d' dB dC)
          dA (fun s => i.val < s.alice.length)
          (fun d₁ d₂ ⟨op, req⟩ s hdone => by
            cases op with
            | sendInit =>
              have hne : (s.alice.length == i.val) = false := beq_false_of_ne (by omega)
              simp [simPreChallenger, hne]
            | getParams | sendRespond | sendFinish | reveal | corrupt | test => rfl)
          (fun d' q s hdone a s' hm => lt_of_lt_of_le hdone
            (simPreChallenger_step_mono F S n d pkA skA pkB skB i.val j.val ideal d' dB dC
              q s a s' hm).1.1)
          (fun ⟨op, req⟩ s hnd => by
            cases op with
            | sendInit =>
              by_cases heq : s.alice.length = i.val
              · right
                refine ⟨by simp only [simPreChallenger, heq, beq_self_eq_true, ↓reduceIte,
                    PMF.bind_map, PMF.pure_map, PMF.pure_bind, Function.comp_def],
                  fun α a s' hm => ?_⟩
                simp only [simPreChallenger, heq, beq_self_eq_true, ↓reduceIte, PMF.pure_map,
                  PMF.pure_bind, PMF.mem_support_map_iff, Prod.mk.injEq] at hm
                rcases hm with ⟨_, _, _, rfl⟩; simp; omega
              · left
                have hne : (s.alice.length == i.val) = false := beq_false_of_ne heq
                refine ⟨fun d₁ d₂ => by simp [simPreChallenger, hne], fun a s' hm => ?_⟩
                simp only [simPreChallenger, hne, Bool.false_eq_true, ↓reduceIte,
                  PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Prod.mk.injEq] at hm
                rcases hm with ⟨_, _, _, _, _, rfl⟩; simp; omega
            | getParams | sendRespond | sendFinish | reveal | corrupt | test =>
              left
              refine ⟨fun _ _ => rfl, fun a s' hm => ?_⟩
              have heq := (simPreChallenger_step_mono F S n d pkA skA pkB skB i.val j.val ideal
                dA dB dC (_, req) s a s' hm).1.2 (by rintro ⟨⟩)
              omega)
          (adversary n []) {} (by simp)
      have hPresB (dA dB dC : PMF (ZMod (F.order d))) :
          ProbOracleComp.runWith
            (simPreChallenger F S n d pkA skA pkB skB i.val j.val ideal dA dB dC)
            (adversary n []) {} =
          dB.bind fun β => ProbOracleComp.runWith
            (simPreChallenger F S n d pkA skA pkB skB i.val j.val ideal dA (PMF.pure β) dC)
            (adversary n []) {} :=
        runWith_presample_once
          (fun d' => simPreChallenger F S n d pkA skA pkB skB i.val j.val ideal dA d' dC)
          dB (fun s => j.val < s.bob.length)
          (fun d₁ d₂ ⟨op, req⟩ s hdone => by
            cases op with
            | sendRespond =>
              have hne : (s.bob.length == j.val) = false := beq_false_of_ne (by omega)
              simp [simPreChallenger, hne]
            | getParams | sendInit | sendFinish | reveal | corrupt | test => rfl)
          (fun d' q s hdone a s' hm => lt_of_lt_of_le hdone
            (simPreChallenger_step_mono F S n d pkA skA pkB skB i.val j.val ideal dA d' dC
              q s a s' hm).2.1.1)
          (fun ⟨op, req⟩ s hnd => by
            cases op with
            | sendRespond =>
              simp only [simPreChallenger]
              set w := decSignedDHWireMsg.decode req
              by_cases hver : (encSignedDHWireMsg w == req &&
                  S.verify pkA (encSignedDHAuthPayload (.init pkA pkB w.share)) w.sig) = true
              · rw [ite_eq_left hver]
                by_cases hnof : (!(s.alice.any fun a => a.share1 == w.share)) = true
                · left
                  refine ⟨fun d₁ d₂ => by rw [ite_eq_left hnof, ite_eq_left hnof],
                    fun a s' hm => ?_⟩
                  rw [ite_eq_left hnof] at hm
                  simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
                  rcases hm with ⟨_, rfl⟩; exact hnd
                · rw [ite_eq_right hnof]
                  by_cases heq : s.bob.length = j.val
                  · right
                    refine ⟨by simp only [ite_eq_left hver, ite_eq_right hnof, heq,
                        beq_self_eq_true, ↓reduceIte, PMF.bind_map, PMF.pure_map, PMF.pure_bind,
                        Function.comp_def],
                      fun β a s' hm => ?_⟩
                    simp only [ite_eq_left hver, ite_eq_right hnof, heq, beq_self_eq_true,
                      ↓reduceIte, PMF.pure_map, PMF.pure_bind, PMF.mem_support_map_iff,
                      Prod.mk.injEq] at hm
                    rcases hm with ⟨_, _, _, rfl⟩; simp; omega
                  · left
                    have hne : (s.bob.length == j.val) = false := beq_false_of_ne heq
                    refine ⟨fun d₁ d₂ => by
                      simp only [ite_eq_left hver, ite_eq_right hnof, hne, Bool.false_eq_true,
                        ↓reduceIte], fun a s' hm => ?_⟩
                    simp only [hne, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_bind_iff,
                      PMF.mem_support_map_iff, Prod.mk.injEq] at hm
                    rcases hm with ⟨_, _, _, _, _, rfl⟩; simp; omega
              · left
                refine ⟨fun d₁ d₂ => by rw [ite_eq_right hver, ite_eq_right hver],
                  fun a s' hm => ?_⟩
                rw [ite_eq_right hver] at hm
                simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
                rcases hm with ⟨_, rfl⟩; exact hnd
            | getParams | sendInit | sendFinish | reveal | corrupt | test =>
              left
              refine ⟨fun _ _ => rfl, fun a s' hm => ?_⟩
              have heq := (simPreChallenger_step_mono F S n d pkA skA pkB skB i.val j.val ideal
                dA dB dC (_, req) s a s' hm).2.1.2 (by rintro ⟨⟩)
              omega)
          (adversary n []) {} (by simp)
      have hPresC (α β : ZMod (F.order d)) :
          ProbOracleComp.runWith
            (simPreChallenger F S n d pkA skA pkB skB i.val j.val ideal
              (PMF.pure α) (PMF.pure β) dUnif)
            (adversary n []) {} =
          dUnif.bind fun γ => ProbOracleComp.runWith
            (simPreChallenger F S n d pkA skA pkB skB i.val j.val ideal
              (PMF.pure α) (PMF.pure β) (PMF.pure γ))
            (adversary n []) {} :=
        runWith_presample_once
          (fun d' => simPreChallenger F S n d pkA skA pkB skB i.val j.val ideal
            (PMF.pure α) (PMF.pure β) d')
          dUnif (fun s => s.tested = true)
          (fun d₁ d₂ ⟨op, req⟩ s ht => by
            cases op with
            | test => simp [simPreChallenger, simBR93Challenger, ht]
            | getParams | sendInit | sendRespond | sendFinish | reveal | corrupt => rfl)
          (fun d' q s ht a s' hm =>
            ((simPreChallenger_step_mono F S n d pkA skA pkB skB i.val j.val ideal
              (PMF.pure α) (PMF.pure β) d' q s a s' hm).2.2.1 ht).1)
          (fun ⟨op, req⟩ s hnt => by
            cases op with
            | test =>
              simp only [simPreChallenger, simBR93Challenger]
              by_cases hguard : (s.tested || s.corruptedAlice || s.corruptedBob) = true
              · left
                refine ⟨fun d₁ d₂ => by rw [ite_eq_left hguard, ite_eq_left hguard],
                  fun a s' hm => ?_⟩
                rw [ite_eq_left hguard] at hm
                simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
                rcases hm with ⟨_, rfl⟩; exact hnt
              · rw [ite_eq_right hguard]
                cases hget : s.getSlot (decBR93SessionRef.decode req).role
                    (decBR93SessionRef.decode req).sessionIdx with
                | none =>
                  left
                  refine ⟨fun d₁ d₂ => rfl, fun a s' hm => ?_⟩
                  simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
                  rcases hm with ⟨_, rfl⟩; exact hnt
                | some sl =>
                  dsimp only
                  by_cases hfr : (sl.phase == .finished && !sl.revealed &&
                      !s.hasPartnerRevealed (decBR93SessionRef.decode req).role sl) = true
                  · right
                    refine ⟨?_, fun γ a s' hm => ?_⟩
                    · cases ideal
                      · simp only [ite_eq_right hguard, ite_eq_left hfr, Bool.false_eq_true,
                          ↓reduceIte, PMF.bind_const]
                      · simp only [ite_eq_right hguard, ite_eq_left hfr, ↓reduceIte]
                        split_ifs
                        · simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
                        · simp only [PMF.bind_const]
                    · simp only [ite_eq_right hguard, ite_eq_left hfr] at hm
                      cases ideal
                      · simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_pure_iff,
                          Prod.mk.injEq] at hm
                        rcases hm with ⟨_, rfl⟩; rfl
                      · simp only [↓reduceIte] at hm
                        split_ifs at hm
                        · simp only [PMF.pure_map, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
                          rcases hm with ⟨_, rfl⟩; rfl
                        · simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
                          rcases hm with ⟨_, rfl⟩; rfl
                  · left
                    refine ⟨fun d₁ d₂ => by rw [ite_eq_right hfr, ite_eq_right hfr],
                      fun a s' hm => ?_⟩
                    simp only [ite_eq_right hfr, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
                    rcases hm with ⟨_, rfl⟩; exact hnt
            | getParams | sendInit | sendRespond | sendFinish | reveal | corrupt =>
              left
              refine ⟨fun _ _ => rfl, fun a s' hm => ?_⟩
              have hEq := simPreChallenger_tested_unchanged F S n d pkA skA pkB skB i.val j.val
                ideal (PMF.pure α) (PMF.pure β) dUnif _ (by rintro ⟨⟩) req s a s' hm
              rwa [hEq])
          (adversary n []) {} (by simp)
      have hLHS :
          ((ProbOracleComp.runWith (if ideal then hIdeal else hReal) (adversary n []) {}).map
            fun p => p.1 && !(p.2.corruptedAlice || p.2.corruptedBob) &&
              isTargetPair i.val j.val p.2) =
          (ProbComp.eval (F.sampleExp n d)).bind fun a =>
            (ProbComp.eval (F.sampleExp n d)).bind fun b =>
              (ProbOracleComp.runWith
                (simPreChallenger F S n d pkA skA pkB skB i.val j.val ideal
                  (PMF.pure (a : ZMod (F.order d))) (PMF.pure (b : ZMod (F.order d))) dUnif)
                (adversary n []) {}).map
                  fun p => p.1 && !(p.2.corruptedAlice || p.2.corruptedBob) &&
                    isTargetPair i.val j.val p.2 := by
        rw [hEqPre i.val j.val ideal, hPresA]
        rw [congrArg (PMF.bind dSample) (funext fun α => hPresB (PMF.pure α) dSample dUnif)]
        simp only [dSample, PMF.map_bind, PMF.bind_map, Function.comp_def]
      have hRHS (α β : ZMod (F.order d)) :
          ((ProbOracleComp.runWith
            (simPreChallenger F S n d pkA skA pkB skB i.val j.val ideal
              (PMF.pure α) (PMF.pure β) dUnif)
            (adversary n []) {}).map
              fun p => p.1 && !(p.2.corruptedAlice || p.2.corruptedBob) &&
                isTargetPair i.val j.val p.2) =
          if ideal then
            dUnif.bind fun γ =>
              ddhOf (α • F.generator d) (β • F.generator d) (γ • F.generator d) i.val j.val
          else
            ddhOf (α • F.generator d) (β • F.generator d) ((α * β) • F.generator d)
              i.val j.val := by
        rw [hPresC, PMF.map_bind]
        have hC := fun γ => simPreChallenger_couple_ddh F S n d pkA skA pkB skB i.val j.val
          ideal adversary α β γ
        cases ideal
        · simp only [Bool.false_eq_true, ↓reduceIte] at hC ⊢
          simp_rw [hC]
          exact PMF.bind_const _ _
        · simp only [↓reduceIte] at hC ⊢
          exact congrArg (PMF.bind dUnif) (funext hC)
      rw [hLHS]
      have hAdv := F.advantage_bind_sampleExp_pair_le n d fun α β =>
        (ProbOracleComp.runWith
          (simPreChallenger F S n d pkA skA pkB skB i.val j.val ideal
            (PMF.pure α) (PMF.pure β) dUnif)
          (adversary n []) {}).map
            fun p => p.1 && !(p.2.corruptedAlice || p.2.corruptedBob) &&
              isTargetPair i.val j.val p.2
      simpa only [hRHS] using hAdv
    -- 5. Sum over `Fin M × Fin M` and relate to `ddhReal` / `ddhRand`.
    have hDdhAvg (f : Fin M → Fin M → Game) :
        (M : ℝ) ^ 2 * (Game.succProbability
          ((PMF.uniformOfFintype (Fin M)).bind fun i =>
            (PMF.uniformOfFintype (Fin M)).bind fun j => f i j) : ℝ) =
        ∑ ij : Fin M × Fin M, (Game.succProbability (f ij.1 ij.2) : ℝ) := by
      have hENN :
          ((PMF.uniformOfFintype (Fin M)).bind fun i =>
            (PMF.uniformOfFintype (Fin M)).bind fun j => f i j) true =
          ((M : ENNReal) ^ 2)⁻¹ * ∑ ij : Fin M × Fin M, f ij.1 ij.2 true := by
        have hMne0 : (M : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
        have hMnt : (M : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top M
        simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_fin, tsum_fintype,
          Fintype.sum_prod_type, Finset.mul_sum, ← mul_assoc, sq,
          ENNReal.mul_inv (Or.inl hMne0) (Or.inl hMnt)]
      have hR := congrArg ENNReal.toReal hENN
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast,
        ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)] at hR
      simp only [Game.coe_succProbability]
      rw [hR, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hMpos.ne')),
        one_mul]
    have hDdhRealEq :
        (M : ℝ) ^ 2 * (Game.succProbability ddhReal : ℝ) =
        ∑ ij : Fin M × Fin M,
          (Game.succProbability ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
              ddhOf (α • F.generator d) (β • F.generator d) ((α * β) • F.generator d)
                ij.1.val ij.2.val) : ℝ) := by
      have hComm : ddhReal = (PMF.uniformOfFintype (Fin M)).bind fun i =>
          (PMF.uniformOfFintype (Fin M)).bind fun j =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
              (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
                ddhOf (α • F.generator d) (β • F.generator d) ((α * β) • F.generator d)
                  i.val j.val := by
        dsimp only [ddhReal]
        conv_lhs => arg 2; ext α; rw [PMF.bind_comm]
        rw [PMF.bind_comm]
        refine congrArg (PMF.bind _) (funext fun i => ?_)
        conv_lhs => arg 2; ext α; rw [PMF.bind_comm]
        rw [PMF.bind_comm]
      rw [hComm]
      exact hDdhAvg _
    have hDdhRandEq :
        (M : ℝ) ^ 2 * (Game.succProbability ddhRand : ℝ) =
        ∑ ij : Fin M × Fin M,
          (Game.succProbability ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
              (PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ =>
                ddhOf (α • F.generator d) (β • F.generator d) (γ • F.generator d)
                  ij.1.val ij.2.val) : ℝ) := by
      have hComm : ddhRand = (PMF.uniformOfFintype (Fin M)).bind fun i =>
          (PMF.uniformOfFintype (Fin M)).bind fun j =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
              (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
                (PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ =>
                  ddhOf (α • F.generator d) (β • F.generator d) (γ • F.generator d)
                    i.val j.val := by
        dsimp only [ddhRand]
        conv_lhs => arg 2; ext α; arg 2; ext β; rw [PMF.bind_comm]
        conv_lhs => arg 2; ext α; rw [PMF.bind_comm]
        rw [PMF.bind_comm]
        refine congrArg (PMF.bind _) (funext fun i => ?_)
        conv_lhs => arg 2; ext α; arg 2; ext β; rw [PMF.bind_comm]
        conv_lhs => arg 2; ext α; rw [PMF.bind_comm]
        rw [PMF.bind_comm]
      rw [hComm]
      exact hDdhAvg _
    have hPartR := hPartition (ProbOracleComp.runWith hReal (adversary n []) {})
      (hSupportTarget false)
    have hPartI := hPartition (ProbOracleComp.runWith hIdeal (adversary n []) {})
      (hSupportTarget true)
    have hDiff :
        (Game.succProbability gReal : ℝ) - Game.succProbability gIdeal -
          ((M : ℝ) ^ 2 * ((Game.succProbability ddhReal : ℝ) - Game.succProbability ddhRand)) =
        ∑ ij : Fin M × Fin M,
          (((Game.succProbability ((ProbOracleComp.runWith hReal (adversary n []) {}).map fun p =>
              p.1 && !(p.2.corruptedAlice || p.2.corruptedBob) &&
                isTargetPair ij.1.val ij.2.val p.2) : ℝ) -
            Game.succProbability ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
              (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
                ddhOf (α • F.generator d) (β • F.generator d) ((α * β) • F.generator d)
                  ij.1.val ij.2.val)) -
           ((Game.succProbability ((ProbOracleComp.runWith hIdeal (adversary n []) {}).map fun p =>
              p.1 && !(p.2.corruptedAlice || p.2.corruptedBob) &&
                isTargetPair ij.1.val ij.2.val p.2) : ℝ) -
            Game.succProbability ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
              (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
                (PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ =>
                  ddhOf (α • F.generator d) (β • F.generator d) (γ • F.generator d)
                    ij.1.val ij.2.val))) := by
      rw [mul_sub, hDdhRealEq, hDdhRandEq, hPartR, hPartI, hUntested]
      simp only [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ij _ => by ring
    rw [hDiff]
    calc |∑ ij : Fin M × Fin M, _|
      _ ≤ ∑ ij : Fin M × Fin M, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ij : Fin M × Fin M, ((2 : ℝ) / 2 ^ n + 2 / 2 ^ n) := by
        refine Finset.sum_le_sum fun ij _ => ?_
        have hR := NNReal.coe_le_coe.mpr (hPerPair ij.1 ij.2 false)
        have hI := NNReal.coe_le_coe.mpr (hPerPair ij.1 ij.2 true)
        simp only [Bool.false_eq_true, ↓reduceIte, Game.coe_advantage, NNReal.coe_div,
          NNReal.coe_pow, NNReal.coe_ofNat] at hR hI
        exact (abs_sub _ _).trans (add_le_add hR hI)
      _ = (4 * (M : ℝ) ^ 2) / (2 : ℝ) ^ n := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]
        ring
  -- Average `hGap` over `(d, keysA, keysB)` via `Game.succProbability_bind_gap`.
  have hDDHGameEq (isRand : Bool) :
      (if isRand then F.ddhRandomGame setup (signedDHToDDH F S qBound adversary) n
       else F.ddhRealGame setup (signedDHToDDH F S qBound adversary) n) =
      (setup n).bind fun d =>
        (ProbComp.eval (S.keyGen n)).bind fun keysA =>
          (ProbComp.eval (S.keyGen n)).bind fun keysB =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
              (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
                if isRand then
                  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ =>
                    (PMF.uniformOfFintype (Fin M)).bind fun i =>
                      (PMF.uniformOfFintype (Fin M)).bind fun j =>
                        (ProbOracleComp.runWith
                          (fun q ds => ProbComp.eval (ddhSimHandler F S
                            ⟨n, d, F.encode d (α • F.generator d), F.encode d (β • F.generator d),
                              F.encode d (γ • F.generator d),
                              keysA.1, keysA.2, keysB.1, keysB.2, i.val, j.val⟩ q ds))
                          (adversary n []) {}).map fun out =>
                            out.1 && !(out.2.st.corruptedAlice || out.2.st.corruptedBob) &&
                              !out.2.aborted && isTargetPair i.val j.val out.2.st
                else
                  (PMF.uniformOfFintype (Fin M)).bind fun i =>
                    (PMF.uniformOfFintype (Fin M)).bind fun j =>
                      (ProbOracleComp.runWith
                        (fun q ds => ProbComp.eval (ddhSimHandler F S
                          ⟨n, d, F.encode d (α • F.generator d), F.encode d (β • F.generator d),
                            F.encode d ((α * β) • F.generator d),
                            keysA.1, keysA.2, keysB.1, keysB.2, i.val, j.val⟩ q ds))
                        (adversary n []) {}).map fun out =>
                          out.1 && !(out.2.st.corruptedAlice || out.2.st.corruptedBob) &&
                            !out.2.aborted && isTargetPair i.val j.val out.2.st := by
    cases isRand with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, PrimeOrderGroupFamily.ddhRealGame, Game.withSetup,
        eval_ddhRealExperiment, signedDHToDDH, ProbComp.eval_bind, ProbComp.eval_pure,
        ProbComp.eval_sampleDyadicIndex, ProbOracleComp.eval_run_interpret_eq_runWith,
        PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      refine congrArg (PMF.bind (setup n)) (funext fun d => ?_)
      conv_lhs => arg 2; ext α; rw [PMF.bind_comm]
      rw [PMF.bind_comm]
      refine congrArg (PMF.bind _) (funext fun keysA => ?_)
      conv_lhs => arg 2; ext α; rw [PMF.bind_comm]
      rw [PMF.bind_comm]
    | true =>
      simp only [↓reduceIte, PrimeOrderGroupFamily.ddhRandomGame, Game.withSetup,
        eval_ddhRandomExperiment, signedDHToDDH, ProbComp.eval_bind, ProbComp.eval_pure,
        ProbComp.eval_sampleDyadicIndex, ProbOracleComp.eval_run_interpret_eq_runWith,
        PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      refine congrArg (PMF.bind (setup n)) (funext fun d => ?_)
      conv_lhs => arg 2; ext α; arg 2; ext β; rw [PMF.bind_comm]
      conv_lhs => arg 2; ext α; rw [PMF.bind_comm]
      rw [PMF.bind_comm]
      refine congrArg (PMF.bind _) (funext fun keysA => ?_)
      conv_lhs => arg 2; ext α; arg 2; ext β; rw [PMF.bind_comm]
      conv_lhs => arg 2; ext α; rw [PMF.bind_comm]
      rw [PMF.bind_comm]
  let μ : PMF (F.Desc × (List Bool × List Bool) × (List Bool × List Bool)) :=
    (setup n).bind fun d =>
      (ProbComp.eval (S.keyGen n)).bind fun keysA =>
        (ProbComp.eval (S.keyGen n)).map fun keysB => (d, keysA, keysB)
  let g₀ (t : F.Desc × (List Bool × List Bool) × (List Bool × List Bool)) : Game :=
    (ProbOracleComp.runWith
      (simBR93Challenger F S n t.1 t.2.1.1 t.2.1.2 t.2.2.1 t.2.2.2 false true true none)
      (adversary n []) {}).map fun p => p.1 && !(p.2.corruptedAlice || p.2.corruptedBob)
  let g₁ (t : F.Desc × (List Bool × List Bool) × (List Bool × List Bool)) : Game :=
    (ProbOracleComp.runWith
      (simBR93Challenger F S n t.1 t.2.1.1 t.2.1.2 t.2.2.1 t.2.2.2 false true true
        (some ((signedDH F S).idealKey t.1)))
      (adversary n []) {}).map fun p => p.1 && !(p.2.corruptedAlice || p.2.corruptedBob)
  let h₀ (t : F.Desc × (List Bool × List Bool) × (List Bool × List Bool)) : Game :=
    (PMF.uniformOfFintype (ZMod (F.order t.1))).bind fun α =>
      (PMF.uniformOfFintype (ZMod (F.order t.1))).bind fun β =>
        (PMF.uniformOfFintype (Fin M)).bind fun i =>
          (PMF.uniformOfFintype (Fin M)).bind fun j =>
            (ProbOracleComp.runWith
              (fun q ds => ProbComp.eval (ddhSimHandler F S
                ⟨n, t.1, F.encode t.1 (α • F.generator t.1), F.encode t.1 (β • F.generator t.1),
                  F.encode t.1 ((α * β) • F.generator t.1),
                  t.2.1.1, t.2.1.2, t.2.2.1, t.2.2.2, i.val, j.val⟩ q ds))
              (adversary n []) {}).map fun out =>
                out.1 && !(out.2.st.corruptedAlice || out.2.st.corruptedBob) &&
                  !out.2.aborted && isTargetPair i.val j.val out.2.st
  let h₁ (t : F.Desc × (List Bool × List Bool) × (List Bool × List Bool)) : Game :=
    (PMF.uniformOfFintype (ZMod (F.order t.1))).bind fun α =>
      (PMF.uniformOfFintype (ZMod (F.order t.1))).bind fun β =>
        (PMF.uniformOfFintype (ZMod (F.order t.1))).bind fun γ =>
          (PMF.uniformOfFintype (Fin M)).bind fun i =>
            (PMF.uniformOfFintype (Fin M)).bind fun j =>
              (ProbOracleComp.runWith
                (fun q ds => ProbComp.eval (ddhSimHandler F S
                  ⟨n, t.1, F.encode t.1 (α • F.generator t.1), F.encode t.1 (β • F.generator t.1),
                    F.encode t.1 (γ • F.generator t.1),
                    t.2.1.1, t.2.1.2, t.2.2.1, t.2.2.2, i.val, j.val⟩ q ds))
                (adversary n []) {}).map fun out =>
                  out.1 && !(out.2.st.corruptedAlice || out.2.st.corruptedBob) &&
                    !out.2.aborted && isTargetPair i.val j.val out.2.st
  have hg0 : simBR93Game F S setup true true (fun _ => none) adversary n = μ.bind g₀ := by
    simp only [simBR93Game, μ, g₀, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  have hg1 :
      simBR93Game F S setup true true (fun d => some ((signedDH F S).idealKey d)) adversary n =
        μ.bind g₁ := by
    simp only [simBR93Game, μ, g₁, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  have hh0 : F.ddhRealGame setup (signedDHToDDH F S qBound adversary) n = μ.bind h₀ := by
    have h := hDDHGameEq false
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [h]; simp only [μ, h₀, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  have hh1 : F.ddhRandomGame setup (signedDHToDDH F S qBound adversary) n = μ.bind h₁ := by
    have h := hDDHGameEq true
    simp only [↓reduceIte] at h
    rw [h]; simp only [μ, h₁, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rw [hg0, hg1, hh0, hh1, ← NNReal.coe_le_coe, Game.coe_advantage, NNReal.coe_add,
    NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast, Game.coe_advantage,
    NNReal.coe_div, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_ofNat]
  have hSumG (g : F.Desc × (List Bool × List Bool) × (List Bool × List Bool) → Game) :
      Summable fun t => (μ t).toReal * (g t true).toReal :=
    (Probability.PMF.summable_toReal μ).of_nonneg_of_le (fun _ => by positivity) fun t =>
      mul_le_of_le_one_right ENNReal.toReal_nonneg (Probability.PMF.toReal_apply_le_one _ _)
  have hDiffEq :
      (Game.succProbability (μ.bind g₀) : ℝ) - Game.succProbability (μ.bind g₁) -
        (M : ℝ) ^ 2 * ((Game.succProbability (μ.bind h₀) : ℝ) -
          Game.succProbability (μ.bind h₁)) =
      ∑' t, (μ t).toReal *
        (((Game.succProbability (g₀ t) : ℝ) - Game.succProbability (g₁ t)) -
          (M : ℝ) ^ 2 * ((Game.succProbability (h₀ t) : ℝ) - Game.succProbability (h₁ t))) := by
    simp only [Game.coe_succProbability, Probability.PMF.bind_apply_toReal_tsum]
    rw [← (hSumG g₀).tsum_sub (hSumG g₁), ← (hSumG h₀).tsum_sub (hSumG h₁), ← tsum_mul_left,
      ← ((hSumG g₀).sub (hSumG g₁)).tsum_sub (((hSumG h₀).sub (hSumG h₁)).mul_left _)]
    refine tsum_congr fun t => by ring
  have hTermLe (t : F.Desc × (List Bool × List Bool) × (List Bool × List Bool)) :
      ‖(μ t).toReal *
        (((Game.succProbability (g₀ t) : ℝ) - Game.succProbability (g₁ t)) -
          (M : ℝ) ^ 2 * ((Game.succProbability (h₀ t) : ℝ) - Game.succProbability (h₁ t)))‖ ≤
        (μ t).toReal * ((4 * (M : ℝ) ^ 2) / (2 : ℝ) ^ n) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hGap t.1 t.2.1.1 t.2.1.2 t.2.2.1 t.2.2.2)
      ENNReal.toReal_nonneg
  have hSummableNorm : Summable fun t =>
      ‖(μ t).toReal *
        (((Game.succProbability (g₀ t) : ℝ) - Game.succProbability (g₁ t)) -
          (M : ℝ) ^ 2 * ((Game.succProbability (h₀ t) : ℝ) - Game.succProbability (h₁ t)))‖ :=
    ((Probability.PMF.summable_toReal μ).mul_right
      ((4 * (M : ℝ) ^ 2) / (2 : ℝ) ^ n)).of_nonneg_of_le (fun _ => norm_nonneg _) hTermLe
  have hBound :
      |(Game.succProbability (μ.bind g₀) : ℝ) - Game.succProbability (μ.bind g₁) -
        (M : ℝ) ^ 2 * ((Game.succProbability (μ.bind h₀) : ℝ) -
          Game.succProbability (μ.bind h₁))| ≤ (4 * (M : ℝ) ^ 2) / (2 : ℝ) ^ n := by
    rw [hDiffEq, ← Real.norm_eq_abs]
    calc ‖∑' t, _‖
      _ ≤ ∑' t, ‖_‖ := norm_tsum_le_tsum_norm hSummableNorm
      _ ≤ ∑' t, (μ t).toReal * ((4 * (M : ℝ) ^ 2) / (2 : ℝ) ^ n) :=
          hSummableNorm.tsum_le_tsum hTermLe ((Probability.PMF.summable_toReal μ).mul_right _)
      _ = (4 * (M : ℝ) ^ 2) / (2 : ℝ) ^ n := by
          rw [tsum_mul_right, Probability.PMF.tsum_toReal, one_mul]
  have hTri := abs_sub_abs_le_abs_sub
    ((Game.succProbability (μ.bind g₀) : ℝ) - Game.succProbability (μ.bind g₁))
    ((M : ℝ) ^ 2 * ((Game.succProbability (μ.bind h₀) : ℝ) - Game.succProbability (μ.bind h₁)))
  rw [abs_mul, abs_of_nonneg (sq_nonneg (M : ℝ))] at hTri
  dsimp only [M] at hBound hTri
  simp only [NNReal.coe_pow, NNReal.coe_ofNat]
  linarith

/-- **Concrete multi-session BR93 security bound for signed ephemeral Diffie–Hellman.**
For any adversary making at most `qBound n` queries and any signature-length upper bound
`sigBound`, the BR93 distinguishing advantage of `adversary` against `signedDH F S` is bounded by
four EUF-CMA terms (two for Alice's key and two for Bob's key, in real and ideal hybrids),
`(dyadicSize (qBound n)) ^ 2` times the DDH advantage of `signedDHToDDH`, plus an explicit
exponentially small exponent-sampling error `(4 * (dyadicSize (qBound n)) ^ 2 + 2) / 2 ^ n`. -/
theorem br93Advantage_signedDH_le (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc) (sigBound : ℕ → ℕ → ℕ) (qBound : ℕ → ℕ)
    (adversary : BR93Adversary) (n : ℕ)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support → sig.length ≤ sigBound n msg.length)
    (hQ : (adversary n []).IsQueryBounded (qBound n)) :
    br93Advantage (signedDH F S) (fun m => ProbComp.eval (setupComp m)) adversary n ≤
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (signedDHToEUFCMAA F S setupComp sigBound false adversary) n)) +
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (signedDHToEUFCMAB F S setupComp sigBound false adversary) n)) +
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (signedDHToEUFCMAA F S setupComp sigBound true adversary) n)) +
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (signedDHToEUFCMAB F S setupComp sigBound true adversary) n)) +
      (dyadicSize (qBound n) : ℝ≥0) ^ 2 *
        Game.advantage
          (F.ddhRealGame (fun m => ProbComp.eval (setupComp m))
            (signedDHToDDH F S qBound adversary) n)
          (F.ddhRandomGame (fun m => ProbComp.eval (setupComp m))
            (signedDHToDDH F S qBound adversary) n) +
      (4 * (dyadicSize (qBound n) : ℝ≥0) ^ 2 + 2) / 2 ^ n := by
  let setup := fun m => ProbComp.eval (setupComp m)
  rw [br93Advantage_signedDH_eq_sim F S setup adversary n]
  let g0 := simBR93Game F S setup false false (fun _ => none) adversary n
  let g1 := simBR93Game F S setup true false (fun _ => none) adversary n
  let g2 := simBR93Game F S setup true true (fun _ => none) adversary n
  let g3 := simBR93Game F S setup true true (fun d => some ((signedDH F S).idealKey d)) adversary n
  let g4 := simBR93Game F S setup true true (fun d => some (sampleExpKeyLaw F n d)) adversary n
  let g5 := simBR93Game F S setup true false (fun d => some (sampleExpKeyLaw F n d)) adversary n
  let g6 := simBR93Game F S setup false false (fun d => some (sampleExpKeyLaw F n d)) adversary n
  let g7 :=
    simBR93Game F S setup false false (fun d => some ((signedDH F S).idealKey d)) adversary n
  have h01 := advantage_simBR93Game_forgeA_le F S setupComp sigBound false adversary n hsigBound
  have h12 := advantage_simBR93Game_forgeB_le F S setupComp sigBound false adversary n hsigBound
  have h23 := advantage_simBR93Game_noForge_le_ddh F S setup qBound adversary n hQ
  have h34 := advantage_simBR93Game_idealExact_idealSampleExp_le F S setup true true adversary n
  have h45 := Game.advantage_comm g4 g5 ▸
    advantage_simBR93Game_forgeB_le F S setupComp sigBound true adversary n hsigBound
  have h56 := Game.advantage_comm g5 g6 ▸
    advantage_simBR93Game_forgeA_le F S setupComp sigBound true adversary n hsigBound
  have h67 := Game.advantage_comm g6 g7 ▸
    advantage_simBR93Game_idealExact_idealSampleExp_le F S setup false false adversary n
  simp only [Bool.false_eq_true, ↓reduceIte] at h01 h12
  have hTri : Game.advantage g0 g7 ≤
      Game.advantage g0 g1 + Game.advantage g1 g2 + Game.advantage g2 g3 +
      Game.advantage g3 g4 + Game.advantage g4 g5 + Game.advantage g5 g6 +
      Game.advantage g6 g7 := by
    calc Game.advantage g0 g7
      _ ≤ Game.advantage g0 g1 + Game.advantage g1 g7 := Game.advantage_triangle g0 g1 g7
      _ ≤ Game.advantage g0 g1 + (Game.advantage g1 g2 + Game.advantage g2 g7) :=
          add_le_add le_rfl (Game.advantage_triangle g1 g2 g7)
      _ ≤ Game.advantage g0 g1 + (Game.advantage g1 g2 +
            (Game.advantage g2 g3 + Game.advantage g3 g7)) :=
          add_le_add le_rfl (add_le_add le_rfl (Game.advantage_triangle g2 g3 g7))
      _ ≤ Game.advantage g0 g1 + (Game.advantage g1 g2 +
            (Game.advantage g2 g3 + (Game.advantage g3 g4 + Game.advantage g4 g7))) :=
          add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl
            (Game.advantage_triangle g3 g4 g7)))
      _ ≤ Game.advantage g0 g1 + (Game.advantage g1 g2 +
            (Game.advantage g2 g3 + (Game.advantage g3 g4 +
              (Game.advantage g4 g5 + Game.advantage g5 g7)))) :=
          add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl
            (Game.advantage_triangle g4 g5 g7))))
      _ ≤ Game.advantage g0 g1 + (Game.advantage g1 g2 +
            (Game.advantage g2 g3 + (Game.advantage g3 g4 +
              (Game.advantage g4 g5 + (Game.advantage g5 g6 + Game.advantage g6 g7))))) :=
          add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl
            (add_le_add le_rfl (Game.advantage_triangle g5 g6 g7)))))
      _ = _ := by simp only [add_assoc]
  refine hTri.trans ?_
  have hSum := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h01 h12)
    h23) h34) h45) h56) h67
  refine hSum.trans (le_of_eq ?_)
  have hDiv : (4 * (dyadicSize (qBound n) : ℝ≥0) ^ 2) / 2 ^ n + 1 / 2 ^ n + 1 / 2 ^ n =
      (4 * (dyadicSize (qBound n) : ℝ≥0) ^ 2 + 2) / 2 ^ n := by
    rw [← add_div, ← add_div]
    congr 1
    ring
  rw [← hDiv]
  have hRearr (a b c d e f g h : ℝ≥0) :
      a + b + (c + f) + g + e + d + h = a + b + d + e + c + (f + g + h) := by
    ring
  exact hRearr _ _ _ _ _ _ _ _

/-- **Asymptotic BR93 security of signed ephemeral Diffie–Hellman.**
When `setupComp` is uniform strict PPT, `F.DDH` holds for `setupComp`, and `S.EUFCMA` holds,
`signedDH F S` satisfies `BR93Secure` in the two-identity multi-session BR93 model. -/
theorem br93Secure_signedDH (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc)
    (hsetup : IsPPTOn encUnary F.encDesc setupComp)
    (hDDH : F.DDH fun n => ProbComp.eval (setupComp n))
    (hSig : S.EUFCMA) :
    BR93Secure (signedDH F S) (fun n => ProbComp.eval (setupComp n)) := by
  intro adversary hadv
  obtain ⟨sigBound, hsigPoly, hsigBound⟩ := S.toSignatureScheme.exists_sign_length_bound
  obtain ⟨c, deg, hq⟩ := hadv.query_bounds
  let qBound : ℕ → ℕ := fun n => c * (n + 2) ^ deg
  have hqPoly : ComputableInPolyTime qBound encUnary encUnary := by
    dsimp only [qBound]; fun_prop
  have hQ : ∀ n, (adversary n []).IsQueryBounded (qBound n) := fun n => by
    simpa [qBound] using (hq n []).1
  have hF1 : Negligible fun n => Game.succProbability (ProbComp.eval (S.eufCmaGame
      (signedDHToEUFCMAA F S setupComp sigBound false adversary) n)) := by
    simpa only [Game.advantage_pure_false] using
      hSig _ (isOraclePPT_signedDHToEUFCMAA F S setupComp sigBound false adversary
        hsetup hsigPoly hadv)
  have hF2 : Negligible fun n => Game.succProbability (ProbComp.eval (S.eufCmaGame
      (signedDHToEUFCMAB F S setupComp sigBound false adversary) n)) := by
    simpa only [Game.advantage_pure_false] using
      hSig _ (isOraclePPT_signedDHToEUFCMAB F S setupComp sigBound false adversary
        hsetup hsigPoly hadv)
  have hF3 : Negligible fun n => Game.succProbability (ProbComp.eval (S.eufCmaGame
      (signedDHToEUFCMAA F S setupComp sigBound true adversary) n)) := by
    simpa only [Game.advantage_pure_false] using
      hSig _ (isOraclePPT_signedDHToEUFCMAA F S setupComp sigBound true adversary
        hsetup hsigPoly hadv)
  have hF4 : Negligible fun n => Game.succProbability (ProbComp.eval (S.eufCmaGame
      (signedDHToEUFCMAB F S setupComp sigBound true adversary) n)) := by
    simpa only [Game.advantage_pure_false] using
      hSig _ (isOraclePPT_signedDHToEUFCMAB F S setupComp sigBound true adversary
        hsetup hsigPoly hadv)
  have hD := hDDH _ (isPPT_signedDHToDDH F S qBound adversary hqPoly hadv)
  have hM2Neg : Negligible fun n =>
      (dyadicSize (qBound n) : ℝ≥0) ^ 2 *
        Game.advantage
          (F.ddhRealGame (fun m => ProbComp.eval (setupComp m))
            (signedDHToDDH F S qBound adversary) n)
          (F.ddhRandomGame (fun m => ProbComp.eval (setupComp m))
            (signedDHToDDH F S qBound adversary) n) := by
    have hSq : ∀ n, (dyadicSize (qBound n) : ℝ≥0) ^ 2 ≤
        ((2 * (c * (n + 2) ^ deg + 1)) ^ 2 : ℕ) := by
      intro n
      have h1 : dyadicSize (qBound n) ≤ 2 * (c * (n + 2) ^ deg + 1) := dyadicSize_le (qBound n)
      exact_mod_cast Nat.pow_le_pow_left h1 2
    negligible using fun n => mul_le_mul_of_nonneg_right (hSq n) (by positivity)
  have hErrNeg : Negligible fun n => (4 * (dyadicSize (qBound n) : ℝ≥0) ^ 2 + 2) / 2 ^ n := by
    have hNum : ∀ n, (4 * (dyadicSize (qBound n) : ℝ≥0) ^ 2 + 2) / 2 ^ n ≤
        ((4 * (2 * (c * (n + 2) ^ deg + 1)) ^ 2 + 2 : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ n) := by
      intro n
      have h1 : dyadicSize (qBound n) ≤ 2 * (c * (n + 2) ^ deg + 1) := dyadicSize_le (qBound n)
      have h2 : 4 * (dyadicSize (qBound n)) ^ 2 + 2 ≤
          4 * (2 * (c * (n + 2) ^ deg + 1)) ^ 2 + 2 := by
        have := Nat.pow_le_pow_left h1 2; omega
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast h2) (by positivity)
    negligible using hNum
  have hSumNeg : Negligible fun n =>
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (signedDHToEUFCMAA F S setupComp sigBound false adversary) n)) +
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (signedDHToEUFCMAB F S setupComp sigBound false adversary) n)) +
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (signedDHToEUFCMAA F S setupComp sigBound true adversary) n)) +
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (signedDHToEUFCMAB F S setupComp sigBound true adversary) n)) +
      (dyadicSize (qBound n) : ℝ≥0) ^ 2 *
        Game.advantage
          (F.ddhRealGame (fun m => ProbComp.eval (setupComp m))
            (signedDHToDDH F S qBound adversary) n)
          (F.ddhRandomGame (fun m => ProbComp.eval (setupComp m))
            (signedDHToDDH F S qBound adversary) n) +
      (4 * (dyadicSize (qBound n) : ℝ≥0) ^ 2 + 2) / 2 ^ n :=
    ((((hF1.add hF2).add hF3).add hF4).add hM2Neg).add hErrNeg
  exact negligible_of_le hSumNeg fun n =>
    br93Advantage_signedDH_le F S setupComp sigBound qBound adversary n (hsigBound n) (hQ n)

end Cslib.Crypto.Protocols.AKE
