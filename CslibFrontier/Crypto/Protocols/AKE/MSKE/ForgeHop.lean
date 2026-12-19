/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AKE.MSKE.Forge
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.UntilBad
import CslibFrontier.Crypto.Protocols.AKE.BR93.Hop3State
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.ToReal

/-!
# MSKE Hop 1 (`sampleExp` ideal key) and Hop 2 (EUF-CMA forgery elimination)

Defines the parameterized hybrid MSKE challenger `simMSKEChallenger` and game `simMSKEGame` for
`twoStageSignedDH F S`, and proves:

* `mskeGame_eq_simMSKEGame`: exact identification with `mskeGame (twoStageSignedDH F S)`.
* `advantage_simMSKEGame_idealKey_le` (Hop 1): switching the ideal key law between uniform group
  elements and `mskeSampleExpKeyLaw` costs at most `1 / 2 ^ n`.
* `advantage_simMSKEGame_forgeA_le` (Hop 2a) and `advantage_simMSKEGame_forgeB_le` (Hop 2b):
  rejecting uncorrupted Alice and Bob signature forgeries in Stage 0 and Stage 1 costs at most the
  EUF-CMA success probabilities of `mskeToEUFCMAA` and `mskeToEUFCMAB`.
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Crypto Cslib.Crypto.AKE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF


private theorem toOuterMeasure_bool_eq_map_true {α : Type} (μ : PMF α) (p : α → Bool) :
    μ.toOuterMeasure {x | p x = true} = (μ.map p) true := by
  rw [PMF.toOuterMeasure_apply, PMF.map_apply]
  refine tsum_congr fun x => ?_
  cases h : p x <;> simp [Set.indicator, h]

private theorem map_true_le_of_support {α : Type} (μ : PMF α) (p q : α → Bool)
    (h : ∀ x ∈ μ.support, p x = true → q x = true) :
    (μ.map p) true ≤ (μ.map q) true := by
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_le_tsum fun x => ?_
  by_cases hx : μ x = 0
  · simp [hx]
  · cases hp : p x
    · simp
    · simp [h x ((PMF.mem_support_iff μ x).mpr hx) hp]

/-- Per-step flagged kernel for MSKE Hop 2 (`forBob = false`: Alice-forgery hop; `forBob = true`:
Bob-forgery hop with Alice forgeries already rejected). -/
private noncomputable def mskeForgeFlagStep (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (forBob ideal rejectTarget : Bool)
    (q : MSKEOp × List Bool) (s : MSKEState) : PMF (List Bool × (MSKEState × Bool)) :=
  let dK := if ideal then some (mskeSampleExpKeyLaw F n d) else none
  let base := simMSKEChallenger F S n d pkA skA pkB skB
    (forBob || rejectTarget) (forBob && rejectTarget) dK q s
  match q with
  | (.sendStage0Respond, req) =>
    if !forBob && !s.b0Fin then
      let w := decMSKEWireMsg.decode req
      let payloadA := encMSKEAuthPayload ⟨.stage0Init, pkA, pkB, [], w.share, []⟩
      let a0A := (decMSKEWireMsg.decode s.a0Sent).share
      if encMSKEWireMsg w == req && S.verify pkA payloadA w.sig &&
          !s.corruptA && (!s.a0Init || w.share != a0A) then
        base.map fun x => (x.1, (x.2, true))
      else base.map fun x => (x.1, (x.2, false))
    else base.map fun x => (x.1, (x.2, false))
  | (.sendStage0Finish, req) =>
    if forBob && s.a0Init && !s.a0Fin then
      let w1 := decMSKEWireMsg.decode s.a0Sent
      let w2 := decMSKEWireMsg.decode req
      let payloadB := encMSKEAuthPayload ⟨.stage0Respond, pkA, pkB, [], w1.share, w2.share⟩
      let b0A := (decMSKEWireMsg.decode s.b0Recv).share
      let b0B := (decMSKEWireMsg.decode s.b0Sent).share
      if encMSKEWireMsg w2 == req && S.verify pkB payloadB w2.sig &&
          !s.corruptB && (!s.b0Fin || w1.share != b0A || w2.share != b0B) then
        base.map fun x => (x.1, (x.2, true))
      else base.map fun x => (x.1, (x.2, false))
    else base.map fun x => (x.1, (x.2, false))
  | (.sendStage1Respond, req) =>
    if !forBob && s.b0Fin && !s.b1Fin then
      let w0A := decMSKEWireMsg.decode s.b0Recv
      let w1 := decMSKEWireMsg.decode req
      let payloadA := encMSKEAuthPayload ⟨.stage1Init, pkA, pkB, w0A.share, w1.share, []⟩
      let a0A := (decMSKEWireMsg.decode s.a0Sent).share
      let a1A := (decMSKEWireMsg.decode s.a1Sent).share
      if encMSKEWireMsg w1 == req && S.verify pkA payloadA w1.sig &&
          !s.corruptA && (!s.a1Init || w0A.share != a0A || w1.share != a1A) then
        base.map fun x => (x.1, (x.2, true))
      else base.map fun x => (x.1, (x.2, false))
    else base.map fun x => (x.1, (x.2, false))
  | (.sendStage1Finish, req) =>
    if forBob && s.a1Init && !s.a1Fin then
      let w0B := decMSKEWireMsg.decode s.a0Recv
      let w1 := decMSKEWireMsg.decode s.a1Sent
      let w2 := decMSKEWireMsg.decode req
      let payloadB :=
        encMSKEAuthPayload ⟨.stage1Respond, pkA, pkB, w0B.share, w1.share, w2.share⟩
      let b0B := (decMSKEWireMsg.decode s.b0Sent).share
      let b1A := (decMSKEWireMsg.decode s.b1Recv).share
      let b1B := (decMSKEWireMsg.decode s.b1Sent).share
      if encMSKEWireMsg w2 == req && S.verify pkB payloadB w2.sig &&
          !s.corruptB && (!s.b1Fin || w0B.share != b0B || w1.share != b1A || w2.share != b1B) then
        base.map fun x => (x.1, (x.2, true))
      else base.map fun x => (x.1, (x.2, false))
    else base.map fun x => (x.1, (x.2, false))
  | _ => base.map fun x => (x.1, (x.2, false))

private theorem mskeForgeFlagStep_map_fst (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (forBob ideal rejectTarget : Bool)
    (q : MSKEOp × List Bool) (s : MSKEState) :
    (mskeForgeFlagStep F S n d pkA skA pkB skB forBob ideal rejectTarget q s).map
        (Prod.map id Prod.fst) =
      simMSKEChallenger F S n d pkA skA pkB skB (forBob || rejectTarget) (forBob && rejectTarget)
        (if ideal then some (mskeSampleExpKeyLaw F n d) else none) q s := by
  rcases q with ⟨op, req⟩
  cases op <;> simp only [mskeForgeFlagStep]
  all_goals
    try (rw [PMF.map_comp]; exact PMF.map_id _)
  all_goals
    split_ifs <;> (rw [PMF.map_comp]; exact PMF.map_id _)

private theorem mskeForgeFlagStep_agree_false (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (forBob ideal : Bool)
    (q : MSKEOp × List Bool) (s : MSKEState) (a : List Bool) (s' : MSKEState) :
    mskeForgeFlagStep F S n d pkA skA pkB skB forBob ideal false q s (a, (s', false)) =
      mskeForgeFlagStep F S n d pkA skA pkB skB forBob ideal true q s (a, (s', false)) := by
  rcases q with ⟨op, req⟩
  cases op <;> simp only [mskeForgeFlagStep, Bool.or_false, Bool.and_false, Bool.or_true,
    Bool.and_true]
  all_goals
    try rfl
  · cases forBob <;> simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, simMSKEChallenger]
    · by_cases hb : s.b0Fin = true
      · simp [hb]
      · have hbf : s.b0Fin = false := Bool.eq_false_iff.mpr hb
        simp only [hbf, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hv : (encMSKEWireMsg (decMSKEWireMsg.decode req) == req &&
            S.verify pkA (encMSKEAuthPayload ⟨.stage0Init, pkA, pkB, [],
              (decMSKEWireMsg.decode req).share, []⟩) (decMSKEWireMsg.decode req).sig) = true
        · by_cases hf : (!s.corruptA && (!s.a0Init ||
              (decMSKEWireMsg.decode req).share != (decMSKEWireMsg.decode s.a0Sent).share)) = true
          · simp only [Bool.and_assoc, hv, hf, Bool.and_self, ↓reduceIte, PMF.map_apply]
            refine tsum_congr fun x => by simp
          · have hfF := Bool.eq_false_iff.mpr hf
            simp only [Bool.and_assoc, hv, hfF, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        · have hvF := Bool.eq_false_iff.mpr hv
          simp only [hvF, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · cases forBob <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
      simMSKEChallenger]
    by_cases hg : (s.a0Init && !s.a0Fin) = true
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg
      simp only [hg.1, hg.2, Bool.not_true, Bool.false_or, Bool.not_false, Bool.and_self,
        Bool.false_eq_true, ↓reduceIte]
      by_cases hv : (encMSKEWireMsg (decMSKEWireMsg.decode req) == req &&
          S.verify pkB (encMSKEAuthPayload ⟨.stage0Respond, pkA, pkB, [],
            (decMSKEWireMsg.decode s.a0Sent).share, (decMSKEWireMsg.decode req).share⟩)
            (decMSKEWireMsg.decode req).sig) = true
      · by_cases hf : (!s.corruptB && (!s.b0Fin ||
            (decMSKEWireMsg.decode s.a0Sent).share != (decMSKEWireMsg.decode s.b0Recv).share ||
            (decMSKEWireMsg.decode req).share != (decMSKEWireMsg.decode s.b0Sent).share)) = true
        · simp only [Bool.and_assoc, hv, hf, Bool.and_self, ↓reduceIte, PMF.map_apply]
          refine tsum_congr fun x => by simp
        · have hfF := Bool.eq_false_iff.mpr hf
          simp only [Bool.and_assoc, hv, hfF, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      · have hvF := Bool.eq_false_iff.mpr hv
        simp only [hvF, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · have hg' : (!s.a0Init || s.a0Fin) = true := by
        cases h1 : s.a0Init <;> cases h2 : s.a0Fin <;> simp_all
      simp [hg, hg']
  · cases forBob <;> simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, simMSKEChallenger]
    · by_cases hg : (s.b0Fin && !s.b1Fin) = true
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg
        simp only [hg.1, hg.2, Bool.not_true, Bool.false_or, Bool.not_false, Bool.and_self,
          Bool.false_eq_true, ↓reduceIte]
        by_cases hv : (encMSKEWireMsg (decMSKEWireMsg.decode req) == req &&
            S.verify pkA (encMSKEAuthPayload ⟨.stage1Init, pkA, pkB,
              (decMSKEWireMsg.decode s.b0Recv).share, (decMSKEWireMsg.decode req).share, []⟩)
              (decMSKEWireMsg.decode req).sig) = true
        · by_cases hf : (!s.corruptA && (!s.a1Init ||
              (decMSKEWireMsg.decode s.b0Recv).share != (decMSKEWireMsg.decode s.a0Sent).share ||
              (decMSKEWireMsg.decode req).share != (decMSKEWireMsg.decode s.a1Sent).share)) = true
          · simp only [Bool.and_assoc, hv, hf, Bool.and_self, ↓reduceIte, PMF.map_apply]
            refine tsum_congr fun x => by simp
          · have hfF := Bool.eq_false_iff.mpr hf
            simp only [Bool.and_assoc, hv, hfF, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        · have hvF := Bool.eq_false_iff.mpr hv
          simp only [hvF, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      · have hg' : (!s.b0Fin || s.b1Fin) = true := by
          cases h1 : s.b0Fin <;> cases h2 : s.b1Fin <;> simp_all
        simp [hg, hg']
  · cases forBob <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
      simMSKEChallenger]
    by_cases hg : (s.a1Init && !s.a1Fin) = true
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg
      simp only [hg.1, hg.2, Bool.not_true, Bool.false_or, Bool.not_false, Bool.and_self,
        Bool.false_eq_true, ↓reduceIte]
      by_cases hv : (encMSKEWireMsg (decMSKEWireMsg.decode req) == req &&
          S.verify pkB (encMSKEAuthPayload ⟨.stage1Respond, pkA, pkB,
            (decMSKEWireMsg.decode s.a0Recv).share, (decMSKEWireMsg.decode s.a1Sent).share,
            (decMSKEWireMsg.decode req).share⟩) (decMSKEWireMsg.decode req).sig) = true
      · by_cases hf : (!s.corruptB && (!s.b1Fin ||
            (decMSKEWireMsg.decode s.a0Recv).share != (decMSKEWireMsg.decode s.b0Sent).share ||
            (decMSKEWireMsg.decode s.a1Sent).share != (decMSKEWireMsg.decode s.b1Recv).share ||
            (decMSKEWireMsg.decode req).share != (decMSKEWireMsg.decode s.b1Sent).share)) = true
        · simp only [Bool.and_assoc, hv, hf, Bool.and_self, ↓reduceIte, PMF.map_apply]
          refine tsum_congr fun x => by simp
        · have hfF := Bool.eq_false_iff.mpr hf
          simp only [Bool.and_assoc, hv, hfF, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      · have hvF := Bool.eq_false_iff.mpr hv
        simp only [hvF, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · have hg' : (!s.a1Init || s.a1Fin) = true := by
        cases h1 : s.a1Init <;> cases h2 : s.a1Fin <;> simp_all
      simp [hg, hg']

private def mskeLogInv (pkA pkB : List Bool) (forBob : Bool) (s : MSKEState)
    (log : List (List Bool)) : Prop :=
  (s.a0Fin = true → s.a0Init = true) ∧
  (s.a1Init = true → s.a0Fin = true) ∧
  (s.b1Fin = true → s.b0Fin = true) ∧
  ∀ m ∈ log,
    if forBob then
      (s.b0Fin = true ∧
        m = encMSKEAuthPayload ⟨.stage0Respond, pkA, pkB, [],
          (decMSKEWireMsg.decode s.b0Recv).share, (decMSKEWireMsg.decode s.b0Sent).share⟩) ∨
      (s.b1Fin = true ∧
        m = encMSKEAuthPayload ⟨.stage1Respond, pkA, pkB,
          (decMSKEWireMsg.decode s.b0Sent).share, (decMSKEWireMsg.decode s.b1Recv).share,
          (decMSKEWireMsg.decode s.b1Sent).share⟩)
    else
      (s.a0Init = true ∧
        m = encMSKEAuthPayload ⟨.stage0Init, pkA, pkB, [],
          (decMSKEWireMsg.decode s.a0Sent).share, []⟩) ∨
      (s.a1Init = true ∧
        m = encMSKEAuthPayload ⟨.stage1Init, pkA, pkB,
          (decMSKEWireMsg.decode s.a0Sent).share, (decMSKEWireMsg.decode s.a1Sent).share, []⟩)

private noncomputable def mskeForgeCombH (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (forBob ideal : Bool) (n : ℕ) (d : F.Desc)
    (pkA skA pkB skB : List Bool) :
    MSKEOp × List Bool → StateT (MSKEForgeState × List (List Bool)) PMF (List Bool) :=
  let pkSelf := if forBob then pkB else pkA
  let skSelf := if forBob then skB else skA
  let pkOther := if forBob then pkA else pkB
  let skOther := if forBob then skA else skB
  let ctx : MSKEForgeCtx F := ⟨n, d, pkSelf, pkOther, skOther⟩
  fun q st => (ProbOracleComp.runWith (fun q' log => ProbComp.eval (S.signingOracle skSelf q' log))
    (mskeForgeHandler F S sigBound forBob ideal ctx q st.1) st.2).map
    fun ⟨⟨a, fs'⟩, log'⟩ => (a, fs', log')

private noncomputable def mskeForgeStopH (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (forBob ideal : Bool) :
    MSKEOp × List Bool → StateT (MSKEState × Bool) PMF (List Bool) :=
  fun q st =>
    if st.2 then PMF.pure ([], (st.1, true))
    else mskeForgeFlagStep F S n d pkA skA pkB skB forBob ideal true q st.1

private def mskeForgeDead1 (st : MSKEForgeState × List (List Bool)) : Prop :=
  st.1.aborted = true ∧ st.1.forged = false

private def mskeForgeDead2 (forBob : Bool) (st : MSKEState × Bool) : Prop :=
  (if forBob then st.1.corruptB else st.1.corruptA) = true ∧ st.2 = false

private def mskeForgeRel (S : WordSignatureScheme) (pkA pkB : List Bool) (forBob : Bool)
    (st1 : MSKEForgeState × List (List Bool)) (st2 : MSKEState × Bool) : Prop :=
  let pkSelf := if forBob then pkB else pkA
  st1.1.aborted = false ∧ st1.1.forged = st2.2 ∧
  mskeLogInv pkA pkB forBob st1.1.st st1.2 ∧
  (st1.1.forged = true →
    st1.2.contains st1.1.forgeMsg = false ∧
    S.verify pkSelf st1.1.forgeMsg st1.1.forgeSig = true) ∧
  (st2.2 = false →
    st1.1.st = st2.1 ∧ (if forBob then st2.1.corruptB else st2.1.corruptA) = false)

private theorem mskeForge_dead2_mono (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (forBob ideal : Bool) :
    ∀ q st, mskeForgeDead2 forBob st → ∀ a st',
      (a, st') ∈ (mskeForgeStopH F S n d pkA skA pkB skB forBob ideal q st).support →
      mskeForgeDead2 forBob st' := by
  intro ⟨op, req⟩ ⟨s, bad⟩ ⟨hc, hbf⟩ a ⟨s', bad'⟩ hm
  dsimp only at hc hbf
  subst hbf
  let dK := if ideal then some (mskeSampleExpKeyLaw F n d) else none
  simp only [mskeForgeStopH, Bool.false_eq_true, ↓reduceIte] at hm
  cases op <;> simp only [mskeForgeFlagStep] at hm
  all_goals
    try (rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨⟨a0, s0⟩, hm0, heq⟩; cases heq)
  · simp only [simMSKEChallenger, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm0
    rcases hm0 with ⟨_, rfl⟩; exact ⟨hc, rfl⟩
  · simp only [simMSKEChallenger] at hm0
    split_ifs at hm0
    · rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm0; rcases hm0 with ⟨_, rfl⟩
      exact ⟨hc, rfl⟩
    · rw [PMF.mem_support_bind_iff] at hm0; rcases hm0 with ⟨_, _, hm0⟩
      rw [PMF.mem_support_map_iff] at hm0; rcases hm0 with ⟨_, _, heq⟩; cases heq
      exact ⟨hc, rfl⟩
  · have hm' : (a, (s', bad')) ∈ ((simMSKEChallenger F S n d pkA skA pkB skB true forBob dK
        (.sendStage0Respond, req) s).map (fun x => (x.1, (x.2, false)))).support := by
      cases hfb : forBob
      · simp only [hfb, Bool.false_eq_true, ↓reduceIte] at hc
        dsimp only [dK]
        by_cases h1 : (!s.b0Fin) = true
        · simp only [hfb, h1, hc, Bool.not_false, Bool.not_true, Bool.and_false,
            Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.or_true, Bool.and_true] at hm
          exact hm
        · simp only [hfb, ite_eq_right h1, Bool.not_false, Bool.true_and,
            Bool.or_true, Bool.and_true] at hm
          exact hm
      · simp only [hfb, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          Bool.or_true, Bool.and_true] at hm ⊢
        exact hm
    rw [PMF.mem_support_map_iff] at hm'; rcases hm' with ⟨⟨_, s0⟩, hm0, heq⟩; cases heq
    simp only [simMSKEChallenger] at hm0
    split_ifs at hm0 <;>
      first
      | (rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm0; rcases hm0 with ⟨_, rfl⟩
         exact ⟨hc, rfl⟩)
      | (rw [PMF.mem_support_bind_iff] at hm0; rcases hm0 with ⟨_, _, hm0⟩
         rw [PMF.mem_support_map_iff] at hm0; rcases hm0 with ⟨_, _, heq⟩; cases heq
         exact ⟨hc, rfl⟩)
  · have hm' : (a, (s', bad')) ∈ ((simMSKEChallenger F S n d pkA skA pkB skB true forBob dK
        (.sendStage0Finish, req) s).map (fun x => (x.1, (x.2, false)))).support := by
      cases hfb : forBob
      · simp only [hfb, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.or_true,
          Bool.and_true] at hm ⊢
        exact hm
      · simp only [hfb, ↓reduceIte] at hc
        dsimp only [dK]
        by_cases h1 : (s.a0Init && !s.a0Fin) = true
        · simp only [hfb, h1, hc, Bool.not_true, Bool.true_and, Bool.and_false,
            Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.or_true, Bool.and_true] at hm
          exact hm
        · simp only [hfb, Bool.true_and, Bool.and_assoc, ite_eq_right h1,
            Bool.or_true, Bool.and_true] at hm
          exact hm
    rw [PMF.mem_support_map_iff] at hm'; rcases hm' with ⟨⟨_, s0⟩, hm0, heq⟩; cases heq
    simp only [simMSKEChallenger] at hm0
    split_ifs at hm0 <;>
      (rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm0; rcases hm0 with ⟨_, rfl⟩
       exact ⟨hc, rfl⟩)
  · simp only [simMSKEChallenger] at hm0
    split_ifs at hm0
    · rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm0; rcases hm0 with ⟨_, rfl⟩
      exact ⟨hc, rfl⟩
    · rw [PMF.mem_support_bind_iff] at hm0; rcases hm0 with ⟨_, _, hm0⟩
      rw [PMF.mem_support_map_iff] at hm0; rcases hm0 with ⟨_, _, heq⟩; cases heq
      exact ⟨hc, rfl⟩
  · have hm' : (a, (s', bad')) ∈ ((simMSKEChallenger F S n d pkA skA pkB skB true forBob dK
        (.sendStage1Respond, req) s).map (fun x => (x.1, (x.2, false)))).support := by
      cases hfb : forBob
      · simp only [hfb, Bool.false_eq_true, ↓reduceIte] at hc
        dsimp only [dK]
        by_cases h1 : (s.b0Fin && !s.b1Fin) = true
        · simp only [hfb, h1, hc, Bool.not_false, Bool.not_true, Bool.true_and,
            Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.or_true,
            Bool.and_true] at hm
          exact hm
        · simp only [hfb, Bool.not_false, Bool.true_and, Bool.and_assoc, ite_eq_right h1,
            Bool.or_true, Bool.and_true] at hm
          exact hm
      · simp only [hfb, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          Bool.or_true, Bool.and_true] at hm ⊢
        exact hm
    rw [PMF.mem_support_map_iff] at hm'; rcases hm' with ⟨⟨_, s0⟩, hm0, heq⟩; cases heq
    simp only [simMSKEChallenger] at hm0
    split_ifs at hm0 <;>
      first
      | (rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm0; rcases hm0 with ⟨_, rfl⟩
         exact ⟨hc, rfl⟩)
      | (rw [PMF.mem_support_bind_iff] at hm0; rcases hm0 with ⟨_, _, hm0⟩
         rw [PMF.mem_support_map_iff] at hm0; rcases hm0 with ⟨_, _, heq⟩; cases heq
         exact ⟨hc, rfl⟩)
  · have hm' : (a, (s', bad')) ∈ ((simMSKEChallenger F S n d pkA skA pkB skB true forBob dK
        (.sendStage1Finish, req) s).map (fun x => (x.1, (x.2, false)))).support := by
      cases hfb : forBob
      · simp only [hfb, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.or_true,
          Bool.and_true] at hm ⊢
        exact hm
      · simp only [hfb, ↓reduceIte] at hc
        dsimp only [dK]
        by_cases h1 : (s.a1Init && !s.a1Fin) = true
        · simp only [hfb, h1, hc, Bool.not_true, Bool.true_and, Bool.and_false,
            Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.or_true, Bool.and_true] at hm
          exact hm
        · simp only [hfb, Bool.true_and, Bool.and_assoc, ite_eq_right h1,
            Bool.or_true, Bool.and_true] at hm
          exact hm
    rw [PMF.mem_support_map_iff] at hm'; rcases hm' with ⟨⟨_, s0⟩, hm0, heq⟩; cases heq
    simp only [simMSKEChallenger] at hm0
    split_ifs at hm0 <;>
      (rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm0; rcases hm0 with ⟨_, rfl⟩
       exact ⟨hc, rfl⟩)
  · simp only [simMSKEChallenger] at hm0
    split_ifs at hm0 <;>
      (rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm0; rcases hm0 with ⟨_, rfl⟩
       exact ⟨hc, rfl⟩)
  · simp only [simMSKEChallenger] at hm0
    split_ifs at hm0 <;>
      (rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm0; rcases hm0 with ⟨_, rfl⟩
       exact ⟨by cases forBob <;> simp_all, rfl⟩)
  · simp only [simMSKEChallenger] at hm0
    by_cases hte : s.tested = true
    · simp only [hte, ↓reduceIte, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm0
      rcases hm0 with ⟨_, rfl⟩; exact ⟨hc, rfl⟩
    · simp only [ite_eq_right hte] at hm0
      by_cases hdy : (if (decMSKEStageQuery.decode req).stage == 0 then
          if (decMSKEStageQuery.decode req).role == .left then s.a0Fin else s.b0Fin
          else if (decMSKEStageQuery.decode req).role == .left then s.a1Fin else s.b1Fin) = true
      · simp only [hdy, ↓reduceIte] at hm0
        cases ideal
        · simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm0
          rcases hm0 with ⟨_, rfl⟩; exact ⟨hc, rfl⟩
        · simp only [↓reduceIte, PMF.mem_support_map_iff] at hm0
          rcases hm0 with ⟨_, _, heq⟩; cases heq; exact ⟨hc, rfl⟩
      · simp only [ite_eq_right hdy, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm0
        rcases hm0 with ⟨_, rfl⟩; exact ⟨hc, rfl⟩

private def mskeForgeStepGoal (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (forBob ideal : Bool) (n : ℕ) (d : F.Desc)
    (pkA skA pkB skB : List Bool) (q : MSKEOp × List Bool)
    (st1 : MSKEForgeState × List (List Bool)) (st2 : MSKEState × Bool) : Prop :=
  let hComb := mskeForgeCombH F S sigBound forBob ideal n d pkA skA pkB skB
  let hStop := mskeForgeStopH F S n d pkA skA pkB skB forBob ideal
  (∃ μ : PMF (List Bool × (MSKEForgeState × List (List Bool)) × (MSKEState × Bool)),
    μ.map (fun x => (x.1, x.2.1)) = hComb q st1 ∧
    μ.map (fun x => (x.1, x.2.2)) = hStop q st2 ∧
    ∀ a s1' s2', (a, s1', s2') ∈ μ.support →
      mskeForgeRel S pkA pkB forBob s1' s2' ∨ (mskeForgeDead1 s1' ∧ mskeForgeDead2 forBob s2')) ∨
  ((∀ a s1', (a, s1') ∈ (hComb q st1).support → mskeForgeDead1 s1') ∧
   (∀ a s2', (a, s2') ∈ (hStop q st2).support → mskeForgeDead2 forBob s2'))

private theorem mskeForge_couple_stage0 (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (forBob ideal : Bool) (n : ℕ) (d : F.Desc)
    (pkA skA pkB skB : List Bool)
    (hBoundSelf : ∀ msg sig,
      sig ∈ (ProbComp.eval (S.sign (if forBob then skB else skA) msg)).support →
        sig.length ≤ sigBound n msg.length)
    (op : MSKEOp) (req : List Bool) (fs : MSKEForgeState) (log : List (List Bool))
    (s : MSKEState) (bad : Bool)
    (hop : op = .getParams ∨ op = .sendStage0Init ∨ op = .sendStage0Respond ∨
      op = .sendStage0Finish)
    (hbadF : bad = false)
    (hrel : mskeForgeRel S pkA pkB forBob (fs, log) (s, bad)) :
    mskeForgeStepGoal F S sigBound forBob ideal n d pkA skA pkB skB
      (op, req) (fs, log) (s, bad) := by
  let hComb := mskeForgeCombH F S sigBound forBob ideal n d pkA skA pkB skB
  let hStop := mskeForgeStopH F S n d pkA skA pkB skB forBob ideal
  obtain ⟨hab, hfg, hlog, hfgOk, hEq⟩ := hrel
  dsimp only at hab hfg hlog hfgOk hEq
  have hfgF : fs.forged = false := hfg.trans hbadF
  obtain ⟨rfl, hncSelf⟩ := hEq hbadF
  obtain ⟨hOrdA0, hOrdA1, hOrdB1, hLogM⟩ := hlog
  have hLogSame : mskeLogInv pkA pkB forBob fs.st log := ⟨hOrdA0, hOrdA1, hOrdB1, hLogM⟩
  have hpkA : (if forBob then (if forBob then pkA else pkB) else (if forBob then pkB else pkA)) =
      pkA := by cases forBob <;> rfl
  have hpkB : (if forBob then (if forBob then pkB else pkA) else (if forBob then pkA else pkB)) =
      pkB := by cases forBob <;> rfl
  have hLift (q : MSKEOp × List Bool)
      (hEqStep : (hComb q (fs, log)).map (fun x => (x.1, (x.2.1.st, x.2.1.forged))) =
        hStop q (fs.st, bad))
      (hRelStep : ∀ a fs' log', (a, (fs', log')) ∈ (hComb q (fs, log)).support →
        mskeForgeRel S pkA pkB forBob (fs', log') (fs'.st, fs'.forged)) :
      mskeForgeStepGoal F S sigBound forBob ideal n d pkA skA pkB skB q (fs, log) (fs.st, bad) := by
    refine Or.inl ⟨(hComb q (fs, log)).map fun x => (x.1, x.2, (x.2.1.st, x.2.1.forged)),
      ?_, ?_, fun a s1' s2' hm => ?_⟩
    · rw [PMF.map_comp]; exact PMF.map_id _
    · rw [PMF.map_comp]; exact hEqStep
    · rw [PMF.mem_support_map_iff] at hm
      rcases hm with ⟨⟨a0, ⟨fs', log'⟩⟩, hm0, heq⟩; cases heq
      exact Or.inl (hRelStep a0 fs' log' hm0)
  cases op with
  | getParams =>
    have hC : hComb (.getParams, req) (fs, log) =
        PMF.pure (encMSKEPublic F ⟨d, pkA, pkB⟩, (fs, log)) := by
      simp only [hComb, mskeForgeCombH, mskeForgeHandler, mskeForgeStage0Handler, hab, hfgF,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_or,
        hpkA, hpkB, ProbOracleComp.runWith_pure, PMF.pure_map]
    refine hLift (.getParams, req) ?_ fun a fs' log' hm => ?_
    · simp only [hC, hStop, mskeForgeStopH, hbadF, Bool.false_eq_true, ↓reduceIte,
        mskeForgeFlagStep, simMSKEChallenger, hfgF, PMF.pure_map]
    · simp only [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      rcases hm with ⟨_, hfs', hlog'⟩
      rw [hfs', hlog']
      exact ⟨hab, rfl, hLogSame, hfgOk, fun _ => ⟨rfl, hncSelf⟩⟩
  | sendStage0Init =>
    by_cases hi : fs.st.a0Init = true
    · have hC : hComb (.sendStage0Init, req) (fs, log) = PMF.pure ([], (fs, log)) := by
        simp only [hComb, mskeForgeCombH, mskeForgeHandler, mskeForgeStage0Handler, hab, hfgF,
          Bool.or_self, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          show (MSKEOp.sendStage0Init == .getParams) = false from rfl,
          Bool.false_or, Bool.true_or, hi, ProbOracleComp.runWith_pure, PMF.pure_map]
      refine hLift (.sendStage0Init, req) ?_ fun a fs' log' hm => ?_
      · simp only [hC, hStop, mskeForgeStopH, hbadF, Bool.false_eq_true, ↓reduceIte,
          mskeForgeFlagStep, simMSKEChallenger, hi, hfgF, PMF.pure_map]
      · simp only [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, hfs', hlog'⟩
        rw [hfs', hlog']
        exact ⟨hab, rfl, hLogSame, hfgOk, fun _ => ⟨rfl, hncSelf⟩⟩
    · have hC : hComb (.sendStage0Init, req) (fs, log) =
          (ProbComp.eval (F.sampleExp n d)).bind fun x =>
            let shX := F.smul (d, x, F.encode d (F.generator d))
            let payload := encMSKEAuthPayload ⟨.stage0Init, pkA, pkB, [], shX, []⟩
            (ProbComp.eval (S.sign skA payload)).map fun sig =>
              let msg := encMSKEWireMsg ⟨shX, sig⟩
              (msg, ({ fs with st :=
                { fs.st with a0Init := true, a0Eph := encNat x, a0Sent := msg } },
                if forBob then log else payload :: log)) := by
        cases forBob with
        | false =>
          simp only [hComb, mskeForgeCombH, mskeForgeHandler, mskeForgeStage0Handler, hab, hfgF,
            Bool.or_self, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
            show (MSKEOp.sendStage0Init == .getParams) = false from rfl,
            Bool.false_or, Bool.true_or, ite_eq_right hi,
            ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
            ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
            ProbOracleComp.runWith_pure, WordSignatureScheme.signingOracle,
            SignatureScheme.signingOracleOf, SignatureScheme.signingOracleOn,
            ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
            Function.comp_def, Prod.map, id_eq, PMF.map]
          refine congrArg (PMF.bind _) (funext fun x =>
            PMF.bind_congr_on_support _ _ _ fun sig hsig => ?_)
          simp only [List.take_of_length_le (hBoundSelf _ sig hsig)]
        | true =>
          simp only [hComb, mskeForgeCombH, mskeForgeHandler, mskeForgeStage0Handler, hab, hfgF,
            Bool.or_self, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
            show (MSKEOp.sendStage0Init == .getParams) = false from rfl,
            Bool.false_or, Bool.true_or, ite_eq_right hi,
            ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
            ProbOracleComp.runWith_pure, PMF.bind_bind, PMF.pure_bind,
            Function.comp_def, PMF.map]
      refine hLift (.sendStage0Init, req) ?_ fun a fs' log' hm => ?_
      · simp only [hC, hStop, mskeForgeStopH, hbadF, Bool.false_eq_true, ↓reduceIte,
          mskeForgeFlagStep, simMSKEChallenger, ite_eq_right hi, hfgF,
          PMF.map_bind, PMF.map_comp, Function.comp_def]
      · rw [hC, PMF.mem_support_bind_iff] at hm; rcases hm with ⟨x, _, hm⟩
        rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨sig, _, heq⟩; cases heq
        refine ⟨hab, rfl, ⟨fun _ => rfl, hOrdA1, hOrdB1, fun m hm' => ?_⟩,
          by simp [hfgF], fun _ => ⟨rfl, hncSelf⟩⟩
        cases forBob with
        | true =>
          have h := hLogM m hm'
          simp only [↓reduceIte] at h ⊢; exact h
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hm' ⊢
          rcases hm' with rfl | hm'
          · left; exact ⟨trivial, by rw [decMSKEWireMsg.decode_enc]⟩
          · have h := hLogM m hm'
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            rcases h with ⟨ha0, _⟩ | ⟨ha1, _⟩
            · exact absurd ha0 hi
            · exact absurd (hOrdA0 (hOrdA1 ha1)) hi
  | sendStage0Respond =>
    have hOp : (MSKEOp.sendStage0Respond == .getParams) = false ∧
        (MSKEOp.sendStage0Respond == .sendStage0Init) = false := ⟨rfl, rfl⟩
    by_cases hb : fs.st.b0Fin = true
    · have hC : hComb (.sendStage0Respond, req) (fs, log) =
          PMF.pure (encMSKERespondReply ⟨[], false⟩, (fs, log)) := by
        simp only [hComb, mskeForgeCombH, mskeForgeHandler, mskeForgeStage0Handler, hab, hfgF,
          Bool.or_self, Bool.false_eq_true, ↓reduceIte, hOp.1, hOp.2, beq_self_eq_true,
          Bool.false_or, Bool.true_or, hb, ProbOracleComp.runWith_pure, PMF.pure_map]
      refine hLift (.sendStage0Respond, req) ?_ fun a fs' log' hm => ?_
      · simp only [hC, hStop, mskeForgeStopH, hbadF, Bool.false_eq_true, ↓reduceIte,
          mskeForgeFlagStep, simMSKEChallenger, hb, hfgF, Bool.not_true, Bool.and_false,
          PMF.pure_map]
      · simp only [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, hfs', hlog'⟩
        rw [hfs', hlog']
        exact ⟨hab, rfl, hLogSame, hfgOk, fun _ => ⟨rfl, hncSelf⟩⟩
    · have hbf : fs.st.b0Fin = false := Bool.eq_false_iff.mpr hb
      let w := decMSKEWireMsg.decode req
      let payloadA := encMSKEAuthPayload ⟨.stage0Init, pkA, pkB, [], w.share, []⟩
      by_cases hv : (encMSKEWireMsg w == req && S.verify pkA payloadA w.sig) = true
      · by_cases hfgc : (!fs.st.corruptA && (!fs.st.a0Init ||
            w.share != (decMSKEWireMsg.decode fs.st.a0Sent).share)) = true
        · cases forBob with
          | true =>
            have hC : hComb (.sendStage0Respond, req) (fs, log) =
                PMF.pure (encMSKERespondReply ⟨[], false⟩, (fs, log)) := by
              simp only [hComb, mskeForgeCombH, mskeForgeHandler, mskeForgeStage0Handler, hab, hfgF,
                Bool.or_self, Bool.false_eq_true, ↓reduceIte, hOp.1, hOp.2,
                beq_self_eq_true, Bool.false_or, Bool.true_or, hbf,
                w, payloadA, hv, hfgc, ProbOracleComp.runWith_pure, PMF.pure_map]
            refine hLift (.sendStage0Respond, req) ?_ fun a fs' log' hm => ?_
            · simp only [hC, hStop, mskeForgeStopH, hbadF, Bool.false_eq_true, ↓reduceIte,
                mskeForgeFlagStep, simMSKEChallenger, hbf, w, payloadA, hv, hfgc, hfgF,
                Bool.not_true, Bool.false_and, Bool.or_true, Bool.true_and, PMF.pure_map]
            · simp only [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
              rcases hm with ⟨_, hfs', hlog'⟩; rw [hfs', hlog']
              exact ⟨hab, rfl, hLogSame, hfgOk, fun _ => ⟨rfl, hncSelf⟩⟩
          | false =>
            have hC : hComb (.sendStage0Respond, req) (fs, log) =
                PMF.pure (encMSKERespondReply ⟨[], false⟩,
                  ({ fs with forged := true, forgeMsg := payloadA, forgeSig := w.sig },
                    log)) := by
              simp only [hComb, mskeForgeCombH, mskeForgeHandler, mskeForgeStage0Handler, hab, hfgF,
                Bool.or_self, Bool.false_eq_true, ↓reduceIte, hOp.1, hOp.2,
                beq_self_eq_true, Bool.false_or, Bool.true_or, hbf,
                w, payloadA, hv, hfgc, ProbOracleComp.runWith_pure, PMF.pure_map]
            refine hLift (.sendStage0Respond, req) ?_ fun a fs' log' hm => ?_
            · simp only [Bool.and_eq_true] at hv hfgc
              simp only [hC, hStop, mskeForgeStopH, hbadF, Bool.false_eq_true, ↓reduceIte,
                mskeForgeFlagStep, simMSKEChallenger, hbf, w, payloadA, hv.1, hv.2,
                hfgc.1, hfgc.2, Bool.not_false, Bool.true_and, Bool.false_or, PMF.pure_map]
            · simp only [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
              rcases hm with ⟨_, hfs', hlog'⟩; rw [hfs', hlog']
              refine ⟨hab, rfl, hLogSame, fun _ => ?_, fun h => by simp at h⟩
              have hnotMem : payloadA ∉ log := by
                intro hmem
                have h := hLogM payloadA hmem
                simp only [Bool.false_eq_true, ↓reduceIte] at h
                rcases h with ⟨ha0, heq⟩ | ⟨_, heq⟩
                · have hinj := encMSKEAuthPayload.injective heq
                  have hsh : w.share = (decMSKEWireMsg.decode fs.st.a0Sent).share :=
                    congrArg MSKEAuthPayload.shareA hinj
                  simp [ha0, hsh] at hfgc
                · have htag := congrArg MSKEAuthPayload.tag
                    (encMSKEAuthPayload.injective heq)
                  cases htag
              simp only [Bool.and_eq_true] at hv
              exact ⟨Bool.eq_false_iff.mpr fun hc =>
                  hnotMem (List.contains_iff_mem.mp hc), hv.2⟩
        · have hC : hComb (.sendStage0Respond, req) (fs, log) =
              (ProbComp.eval (F.sampleExp n d)).bind fun y =>
                let shY := F.smul (d, y, F.encode d (F.generator d))
                let payloadB := encMSKEAuthPayload ⟨.stage0Respond, pkA, pkB, [],
                  w.share, shY⟩
                (ProbComp.eval (S.sign skB payloadB)).map fun sig =>
                  let msg := encMSKEWireMsg ⟨shY, sig⟩
                  (encMSKERespondReply ⟨msg, true⟩,
                    ({ fs with st := { fs.st with
                      b0Fin := true, b0Recv := req, b0Sent := msg,
                      b0Key := F.smul (d, y, w.share),
                      b0CorruptAtAccept := fs.st.corruptA || fs.st.corruptB } },
                    if forBob then payloadB :: log else log)) := by
            cases forBob with
            | false =>
              simp only [hComb, mskeForgeCombH, mskeForgeHandler, mskeForgeStage0Handler, hab, hfgF,
                Bool.or_self, Bool.false_eq_true, ↓reduceIte, hOp.1, hOp.2,
                beq_self_eq_true, Bool.false_or, Bool.true_or, hbf,
                w, payloadA, hv, ite_eq_right hfgc,
                ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
                ProbOracleComp.runWith_pure, PMF.bind_bind, PMF.pure_bind,
                Function.comp_def, PMF.map]
            | true =>
              simp only [hComb, mskeForgeCombH, mskeForgeHandler, mskeForgeStage0Handler, hab, hfgF,
                Bool.or_self, Bool.false_eq_true, ↓reduceIte, hOp.1, hOp.2,
                beq_self_eq_true, Bool.false_or, Bool.true_or, hbf,
                w, payloadA, hv, ite_eq_right hfgc,
                ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
                ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
                ProbOracleComp.runWith_pure, WordSignatureScheme.signingOracle,
                SignatureScheme.signingOracleOf, SignatureScheme.signingOracleOn,
                ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
                Function.comp_def, Prod.map, id_eq, PMF.map]
              refine congrArg (PMF.bind _) (funext fun y =>
                PMF.bind_congr_on_support _ _ _ fun sig hsig => ?_)
              simp only [List.take_of_length_le (hBoundSelf _ sig hsig)]
          refine hLift (.sendStage0Respond, req) ?_ fun a fs' log' hm => ?_
          · have hfgF' : (!fs.st.corruptA && (!fs.st.a0Init ||
                w.share != (decMSKEWireMsg.decode fs.st.a0Sent).share)) = false :=
              Bool.eq_false_iff.mpr hfgc
            simp only [hC, hStop, mskeForgeStopH, hbadF, Bool.false_eq_true, ↓reduceIte,
              mskeForgeFlagStep, simMSKEChallenger, hbf, w, payloadA, hv, hfgF',
              hfgF, Bool.or_true, Bool.true_and, PMF.map_bind,
              PMF.map_comp, Function.comp_def]
            split_ifs <;> rfl
          · rw [hC, PMF.mem_support_bind_iff] at hm; rcases hm with ⟨y, _, hm⟩
            rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨sig, _, heq⟩; cases heq
            refine ⟨hab, rfl, ⟨hOrdA0, hOrdA1, fun _ => rfl, fun m hm' => ?_⟩,
              by simp [hfgF], fun _ => ⟨rfl, hncSelf⟩⟩
            cases forBob with
            | false =>
              have h := hLogM m hm'
              simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h
            | true =>
              simp only [↓reduceIte, List.mem_cons] at hm' ⊢
              rcases hm' with rfl | hm'
              · left; exact ⟨trivial, by rw [decMSKEWireMsg.decode_enc]⟩
              · have h := hLogM m hm'
                simp only [↓reduceIte] at h
                rcases h with ⟨hb0, _⟩ | ⟨hb1, _⟩
                · exact absurd hb0 hb
                · exact absurd (hOrdB1 hb1) hb
      · have hC : hComb (.sendStage0Respond, req) (fs, log) =
            PMF.pure (encMSKERespondReply ⟨[], false⟩, (fs, log)) := by
          simp only [hComb, mskeForgeCombH, mskeForgeHandler, mskeForgeStage0Handler, hab, hfgF,
            Bool.or_self, Bool.false_eq_true, ↓reduceIte, hOp.1, hOp.2, beq_self_eq_true,
            Bool.false_or, Bool.true_or, hbf, hpkA, hpkB, w, payloadA, ite_eq_right hv,
            ProbOracleComp.runWith_pure, PMF.pure_map]
        refine hLift (.sendStage0Respond, req) ?_ fun a fs' log' hm => ?_
        · have hvF : (encMSKEWireMsg w == req && S.verify pkA payloadA w.sig) = false :=
            Bool.eq_false_iff.mpr hv
          simp only [hC, hStop, mskeForgeStopH, hbadF, Bool.false_eq_true, ↓reduceIte,
            mskeForgeFlagStep, simMSKEChallenger, hbf, w, payloadA, hvF, hfgF,
            Bool.false_and, PMF.pure_map]
          split_ifs <;> rfl
        · simp only [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, hfs', hlog'⟩
          rw [hfs', hlog']
          exact ⟨hab, rfl, hLogSame, hfgOk, fun _ => ⟨rfl, hncSelf⟩⟩
  | sendStage0Finish =>
    have hOp : (MSKEOp.sendStage0Finish == .getParams) = false ∧
        (MSKEOp.sendStage0Finish == .sendStage0Init) = false ∧
        (MSKEOp.sendStage0Finish == .sendStage0Respond) = false := ⟨rfl, rfl, rfl⟩
    by_cases hg : (!fs.st.a0Init || fs.st.a0Fin) = true
    · have hC : hComb (.sendStage0Finish, req) (fs, log) =
          PMF.pure (encBool false, (fs, log)) := by
        simp only [hComb, mskeForgeCombH, mskeForgeHandler, mskeForgeStage0Handler, hab, hfgF,
          Bool.or_self, Bool.false_eq_true, ↓reduceIte, hOp.1, hOp.2.1, hOp.2.2,
          beq_self_eq_true, Bool.false_or, hg, ProbOracleComp.runWith_pure,
          PMF.pure_map]
      refine hLift (.sendStage0Finish, req) ?_ fun a fs' log' hm => ?_
      · have hgF : (forBob && fs.st.a0Init && !fs.st.a0Fin) = false := by
          cases h1 : fs.st.a0Init <;> cases h2 : fs.st.a0Fin <;> cases forBob <;> simp_all
        simp only [hC, hStop, mskeForgeStopH, hbadF, Bool.false_eq_true, ↓reduceIte,
          mskeForgeFlagStep, simMSKEChallenger, hg, hgF, hfgF, PMF.pure_map]
      · simp only [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, hfs', hlog'⟩
        rw [hfs', hlog']
        exact ⟨hab, rfl, hLogSame, hfgOk, fun _ => ⟨rfl, hncSelf⟩⟩
    · have ha0 : fs.st.a0Init = true ∧ fs.st.a0Fin = false := by
        cases h1 : fs.st.a0Init <;> cases h2 : fs.st.a0Fin <;> simp_all
      let w1 := decMSKEWireMsg.decode fs.st.a0Sent
      let w2 := decMSKEWireMsg.decode req
      let payloadB := encMSKEAuthPayload ⟨.stage0Respond, pkA, pkB, [], w1.share, w2.share⟩
      by_cases hv : (encMSKEWireMsg w2 == req && S.verify pkB payloadB w2.sig) = true
      · by_cases hfgc : (forBob && !fs.st.corruptB && (!fs.st.b0Fin ||
            w1.share != (decMSKEWireMsg.decode fs.st.b0Recv).share ||
            w2.share != (decMSKEWireMsg.decode fs.st.b0Sent).share)) = true
        · have hfb : forBob = true := by cases h : forBob <;> simp_all
          have hC : hComb (.sendStage0Finish, req) (fs, log) =
              PMF.pure (encBool false,
                ({ fs with forged := true, forgeMsg := payloadB, forgeSig := w2.sig },
                  log)) := by
            simp only [hComb, mskeForgeCombH, mskeForgeHandler, mskeForgeStage0Handler, hab, hfgF,
              Bool.or_self, Bool.false_eq_true, ↓reduceIte, hOp.1, hOp.2.1, hOp.2.2,
              beq_self_eq_true, Bool.false_or, ite_eq_right hg, hpkA, hpkB,
              w1, w2, payloadB, hv, hfgc, ProbOracleComp.runWith_pure, PMF.pure_map]
          refine hLift (.sendStage0Finish, req) ?_ fun a fs' log' hm => ?_
          · simp only [Bool.and_eq_true, hfb, Bool.true_and] at hv hfgc
            simp only [hC, hStop, mskeForgeStopH, hbadF, Bool.false_eq_true, ↓reduceIte,
              mskeForgeFlagStep, simMSKEChallenger, hfb, ha0.1, ha0.2, Bool.not_true,
              Bool.not_false, Bool.false_or, Bool.and_true, w1, w2,
              payloadB, hv.1, hv.2, hfgc.1, hfgc.2, PMF.pure_map]
          · simp only [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
            rcases hm with ⟨_, hfs', hlog'⟩
            rw [hfs', hlog']
            refine ⟨hab, rfl, hLogSame, fun _ => ?_, fun h => by simp at h⟩
            have hnotMem : payloadB ∉ log := by
              intro hmem
              have h := hLogM payloadB hmem
              simp only [hfb, ↓reduceIte] at h
              rcases h with ⟨hb0, heq⟩ | ⟨_, heq⟩
              · have hinj := encMSKEAuthPayload.injective heq
                have hA : w1.share = (decMSKEWireMsg.decode fs.st.b0Recv).share :=
                  congrArg MSKEAuthPayload.shareA hinj
                have hB : w2.share = (decMSKEWireMsg.decode fs.st.b0Sent).share :=
                  congrArg MSKEAuthPayload.shareB hinj
                simp [hfb, hb0, hA, hB] at hfgc
              · have htag := congrArg MSKEAuthPayload.tag
                  (encMSKEAuthPayload.injective heq)
                cases htag
            simp only [Bool.and_eq_true] at hv
            exact ⟨Bool.eq_false_iff.mpr fun hc =>
                hnotMem (List.contains_iff_mem.mp hc), by simp only [hfb, ↓reduceIte]; exact hv.2⟩
        · have hC : hComb (.sendStage0Finish, req) (fs, log) =
              PMF.pure (encBool true,
                ({ fs with st := { fs.st with
                  a0Fin := true, a0Recv := req,
                  a0Key := F.smul (d, ofBits fs.st.a0Eph, w2.share),
                  a0CorruptAtAccept := fs.st.corruptA || fs.st.corruptB } }, log)) := by
            simp only [hComb, mskeForgeCombH, mskeForgeHandler, mskeForgeStage0Handler, hab, hfgF,
              Bool.or_self, Bool.false_eq_true, ↓reduceIte, hOp.1, hOp.2.1, hOp.2.2,
              beq_self_eq_true, Bool.false_or, ite_eq_right hg, hpkA, hpkB,
              w1, w2, payloadB, hv, ite_eq_right hfgc, ProbOracleComp.runWith_pure,
              PMF.pure_map]
          refine hLift (.sendStage0Finish, req) ?_ fun a fs' log' hm => ?_
          · have hfgF' : (forBob && !fs.st.corruptB && (!fs.st.b0Fin ||
                w1.share != (decMSKEWireMsg.decode fs.st.b0Recv).share ||
                w2.share != (decMSKEWireMsg.decode fs.st.b0Sent).share)) = false :=
              Bool.eq_false_iff.mpr hfgc
            cases forBob with
            | false =>
              simp only [hC, hStop, mskeForgeStopH, hbadF, Bool.false_eq_true, ↓reduceIte,
                mskeForgeFlagStep, simMSKEChallenger, ha0.1, ha0.2, Bool.not_true,
                Bool.false_or, Bool.false_and, Bool.and_true, w1, w2, payloadB, hv, hfgF,
                PMF.pure_map]
            | true =>
              simp only [Bool.true_and] at hfgF'
              have hAndF : (encMSKEWireMsg w2 == req && S.verify pkB payloadB w2.sig &&
                  !fs.st.corruptB && (!fs.st.b0Fin ||
                    w1.share != (decMSKEWireMsg.decode fs.st.b0Recv).share ||
                    w2.share != (decMSKEWireMsg.decode fs.st.b0Sent).share)) = false := by
                simp only [hv, Bool.true_and, hfgF']
              simp only [hC, hStop, mskeForgeStopH, hbadF, Bool.false_eq_true, ↓reduceIte,
                mskeForgeFlagStep, simMSKEChallenger, ha0.1, ha0.2, Bool.not_true,
                Bool.not_false, Bool.false_or, Bool.true_and, Bool.and_true, w1, w2,
                payloadB, hv, hfgF', hfgF, PMF.pure_map]
          · simp only [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
            rcases hm with ⟨_, hfs', hlog'⟩
            rw [hfs', hlog']
            exact ⟨hab, rfl, ⟨fun _ => ha0.1, fun _ => rfl, hOrdB1, hLogM⟩,
              by simp [hfgF], fun _ => ⟨rfl, hncSelf⟩⟩
      · have hC : hComb (.sendStage0Finish, req) (fs, log) =
            PMF.pure (encBool false, (fs, log)) := by
          simp only [hComb, mskeForgeCombH, mskeForgeHandler, mskeForgeStage0Handler, hab, hfgF,
            Bool.or_self, Bool.false_eq_true, ↓reduceIte, hOp.1, hOp.2.1, hOp.2.2,
            beq_self_eq_true, Bool.false_or, ite_eq_right hg, hpkA, hpkB,
            w1, w2, payloadB, ite_eq_right hv, ProbOracleComp.runWith_pure, PMF.pure_map]
        refine hLift (.sendStage0Finish, req) ?_ fun a fs' log' hm => ?_
        · have hvF : (encMSKEWireMsg w2 == req && S.verify pkB payloadB w2.sig) = false :=
            Bool.eq_false_iff.mpr hv
          simp only [hC, hStop, mskeForgeStopH, hbadF, Bool.false_eq_true, ↓reduceIte,
            mskeForgeFlagStep, simMSKEChallenger, ite_eq_right hg, w1, w2, payloadB, hvF,
            hfgF, Bool.false_and, PMF.pure_map]
          split_ifs <;> rfl
        · simp only [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, hfs', hlog'⟩
          rw [hfs', hlog']
          exact ⟨hab, rfl, hLogSame, hfgOk, fun _ => ⟨rfl, hncSelf⟩⟩
  | _ => rcases hop with h | h | h | h <;> cases h

private theorem mskeForge_couple_stage1 (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (forBob ideal : Bool) (n : ℕ) (d : F.Desc)
    (pkA skA pkB skB : List Bool)
    (hBoundSelf : ∀ msg sig,
      sig ∈ (ProbComp.eval (S.sign (if forBob then skB else skA) msg)).support →
        sig.length ≤ sigBound n msg.length)
    (op : MSKEOp) (req : List Bool) (fs : MSKEForgeState) (log : List (List Bool))
    (s : MSKEState) (bad : Bool)
    (hop : op = .sendStage1Init ∨ op = .sendStage1Respond ∨ op = .sendStage1Finish)
    (hbadF : bad = false)
    (hrel : mskeForgeRel S pkA pkB forBob (fs, log) (s, bad)) :
    mskeForgeStepGoal F S sigBound forBob ideal n d pkA skA pkB skB
      (op, req) (fs, log) (s, bad) := by
  let hComb := mskeForgeCombH F S sigBound forBob ideal n d pkA skA pkB skB
  let hStop := mskeForgeStopH F S n d pkA skA pkB skB forBob ideal
  obtain ⟨hab, hfg, hlog, hfgOk, hEq⟩ := hrel
  dsimp only at hab hfg hlog hfgOk hEq
  have hfgF : fs.forged = false := hfg.trans hbadF
  obtain ⟨rfl, hncSelf⟩ := hEq hbadF
  obtain ⟨hOrdA0, hOrdA1, hOrdB1, hLogM⟩ := hlog
  have hLogSame : mskeLogInv pkA pkB forBob fs.st log := ⟨hOrdA0, hOrdA1, hOrdB1, hLogM⟩
  have hpkA : (if forBob then (if forBob then pkA else pkB) else (if forBob then pkB else pkA)) =
      pkA := by cases forBob <;> rfl
  have hpkB : (if forBob then (if forBob then pkB else pkA) else (if forBob then pkA else pkB)) =
      pkB := by cases forBob <;> rfl
  have hLift (q : MSKEOp × List Bool)
      (hEqStep : (hComb q (fs, log)).map (fun x => (x.1, (x.2.1.st, x.2.1.forged))) =
        hStop q (fs.st, bad))
      (hRelStep : ∀ a fs' log', (a, (fs', log')) ∈ (hComb q (fs, log)).support →
        mskeForgeRel S pkA pkB forBob (fs', log') (fs'.st, fs'.forged)) :
      mskeForgeStepGoal F S sigBound forBob ideal n d pkA skA pkB skB q (fs, log) (fs.st, bad) := by
    refine Or.inl ⟨(hComb q (fs, log)).map fun x => (x.1, x.2, (x.2.1.st, x.2.1.forged)),
      ?_, ?_, fun a s1' s2' hm => ?_⟩
    · rw [PMF.map_comp]; exact PMF.map_id _
    · rw [PMF.map_comp]; exact hEqStep
    · rw [PMF.mem_support_map_iff] at hm
      rcases hm with ⟨⟨a0, ⟨fs', log'⟩⟩, hm0, heq⟩; cases heq
      exact Or.inl (hRelStep a0 fs' log' hm0)
  cases op with
  | sendStage1Init =>
    have hS0 : (MSKEOp.sendStage1Init == .getParams ||
        MSKEOp.sendStage1Init == .sendStage0Init ||
        MSKEOp.sendStage1Init == .sendStage0Respond ||
        MSKEOp.sendStage1Init == .sendStage0Finish) = false := rfl
    by_cases hg : (!fs.st.a0Fin || fs.st.a1Init) = true
    · have hC : hComb (.sendStage1Init, req) (fs, log) = PMF.pure ([], (fs, log)) := by
        simp only [hComb, mskeForgeCombH, mskeForgeHandler, mskeForgeStage1Handler, hab, hfgF,
          Bool.or_self, Bool.false_eq_true, ↓reduceIte, hS0, beq_self_eq_true,
          Bool.true_or, hg, ProbOracleComp.runWith_pure, PMF.pure_map]
      refine hLift (.sendStage1Init, req) ?_ fun a fs' log' hm => ?_
      · simp only [hC, hStop, mskeForgeStopH, hbadF, Bool.false_eq_true, ↓reduceIte,
          mskeForgeFlagStep, simMSKEChallenger, hg, hfgF, PMF.pure_map]
      · simp only [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, hfs', hlog'⟩
        rw [hfs', hlog']
        exact ⟨hab, rfl, hLogSame, hfgOk, fun _ => ⟨rfl, hncSelf⟩⟩
    · have ha1 : fs.st.a0Fin = true ∧ fs.st.a1Init = false := by
        cases h1 : fs.st.a0Fin <;> cases h2 : fs.st.a1Init <;> simp_all
      have hC : hComb (.sendStage1Init, req) (fs, log) =
          (ProbComp.eval (F.sampleExp n d)).bind fun x =>
            let shX := F.smul (d, x, F.encode d (F.generator d))
            let payload := encMSKEAuthPayload ⟨.stage1Init, pkA, pkB,
              (decMSKEWireMsg.decode fs.st.a0Sent).share, shX, []⟩
            (ProbComp.eval (S.sign skA payload)).map fun sig =>
              let msg := encMSKEWireMsg ⟨shX, sig⟩
              (msg, ({ fs with st :=
                { fs.st with a1Init := true, a1Eph := encNat x, a1Sent := msg } },
                if forBob then log else payload :: log)) := by
        cases forBob with
        | false =>
          simp only [hComb, mskeForgeCombH, mskeForgeHandler, mskeForgeStage1Handler, hab, hfgF,
            Bool.or_self, Bool.false_eq_true, ↓reduceIte, hS0, beq_self_eq_true,
            Bool.true_or, ite_eq_right hg,
            ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
            ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
            ProbOracleComp.runWith_pure, WordSignatureScheme.signingOracle,
            SignatureScheme.signingOracleOf, SignatureScheme.signingOracleOn,
            ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
            Function.comp_def, Prod.map, id_eq, PMF.map]
          refine congrArg (PMF.bind _) (funext fun x =>
            PMF.bind_congr_on_support _ _ _ fun sig hsig => ?_)
          simp only [List.take_of_length_le (hBoundSelf _ sig hsig)]
        | true =>
          simp only [hComb, mskeForgeCombH, mskeForgeHandler, mskeForgeStage1Handler, hab, hfgF,
            Bool.or_self, Bool.false_eq_true, ↓reduceIte, hS0, beq_self_eq_true,
            Bool.true_or, ite_eq_right hg,
            ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
            ProbOracleComp.runWith_pure, PMF.bind_bind, PMF.pure_bind,
            Function.comp_def, PMF.map]
      refine hLift (.sendStage1Init, req) ?_ fun a fs' log' hm => ?_
      · simp only [hC, hStop, mskeForgeStopH, hbadF, Bool.false_eq_true, ↓reduceIte,
          mskeForgeFlagStep, simMSKEChallenger, ite_eq_right hg, hfgF,
          PMF.map_bind, PMF.map_comp, Function.comp_def]
      · rw [hC, PMF.mem_support_bind_iff] at hm; rcases hm with ⟨x, _, hm⟩
        rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨sig, _, heq⟩; cases heq
        refine ⟨hab, rfl, ⟨hOrdA0, fun _ => ha1.1, hOrdB1, fun m hm' => ?_⟩,
          by simp [hfgF], fun _ => ⟨rfl, hncSelf⟩⟩
        cases forBob with
        | true =>
          have h := hLogM m hm'
          simp only [↓reduceIte] at h ⊢; exact h
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hm' ⊢
          rcases hm' with rfl | hm'
          · right; exact ⟨trivial, by rw [decMSKEWireMsg.decode_enc]⟩
          · have h := hLogM m hm'
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            rcases h with ⟨ha0, heq⟩ | ⟨ha1', _⟩
            · exact Or.inl ⟨ha0, heq⟩
            · exact absurd ha1' (by simp [ha1.2])
  | sendStage1Respond =>
    have hS0 : (MSKEOp.sendStage1Respond == .getParams ||
        MSKEOp.sendStage1Respond == .sendStage0Init ||
        MSKEOp.sendStage1Respond == .sendStage0Respond ||
        MSKEOp.sendStage1Respond == .sendStage0Finish) = false := rfl
    have hOp1 : (MSKEOp.sendStage1Respond == .sendStage1Init) = false := rfl
    by_cases hg : (!fs.st.b0Fin || fs.st.b1Fin) = true
    · have hC : hComb (.sendStage1Respond, req) (fs, log) =
          PMF.pure (encMSKERespondReply ⟨[], false⟩, (fs, log)) := by
        simp only [hComb, mskeForgeCombH, mskeForgeHandler, mskeForgeStage1Handler, hab, hfgF,
          Bool.or_self, Bool.false_eq_true, ↓reduceIte, hS0, hOp1, beq_self_eq_true,
          Bool.false_or, Bool.true_or, hg, ProbOracleComp.runWith_pure, PMF.pure_map]
      refine hLift (.sendStage1Respond, req) ?_ fun a fs' log' hm => ?_
      · have hgF : (!forBob && fs.st.b0Fin && !fs.st.b1Fin) = false := by
          cases h1 : fs.st.b0Fin <;> cases h2 : fs.st.b1Fin <;> cases forBob <;> simp_all
        simp only [hC, hStop, mskeForgeStopH, hbadF, Bool.false_eq_true, ↓reduceIte,
          mskeForgeFlagStep, simMSKEChallenger, hg, hgF, hfgF, PMF.pure_map]
      · simp only [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, hfs', hlog'⟩
        rw [hfs', hlog']
        exact ⟨hab, rfl, hLogSame, hfgOk, fun _ => ⟨rfl, hncSelf⟩⟩
    · have hb1 : fs.st.b0Fin = true ∧ fs.st.b1Fin = false := by
        cases h1 : fs.st.b0Fin <;> cases h2 : fs.st.b1Fin <;> simp_all
      let w0A := decMSKEWireMsg.decode fs.st.b0Recv
      let w0B := decMSKEWireMsg.decode fs.st.b0Sent
      let w1 := decMSKEWireMsg.decode req
      let payloadA := encMSKEAuthPayload ⟨.stage1Init, pkA, pkB, w0A.share, w1.share, []⟩
      by_cases hv : (encMSKEWireMsg w1 == req && S.verify pkA payloadA w1.sig) = true
      · by_cases hfgc : (!fs.st.corruptA && (!fs.st.a1Init ||
            w0A.share != (decMSKEWireMsg.decode fs.st.a0Sent).share ||
            w1.share != (decMSKEWireMsg.decode fs.st.a1Sent).share)) = true
        · cases forBob with
          | true =>
            have hC : hComb (.sendStage1Respond, req) (fs, log) =
                PMF.pure (encMSKERespondReply ⟨[], false⟩, (fs, log)) := by
              simp only [hComb, mskeForgeCombH, mskeForgeHandler, mskeForgeStage1Handler, hab, hfgF,
                Bool.or_self, Bool.false_eq_true, ↓reduceIte, hS0, hOp1, beq_self_eq_true,
                Bool.false_or, Bool.true_or, ite_eq_right hg, w0A, w1,
                payloadA, hv, hfgc, ProbOracleComp.runWith_pure, PMF.pure_map]
            refine hLift (.sendStage1Respond, req) ?_ fun a fs' log' hm => ?_
            · simp only [hC, hStop, mskeForgeStopH, hbadF, Bool.false_eq_true, ↓reduceIte,
                mskeForgeFlagStep, simMSKEChallenger, ite_eq_right hg, w0A, w1,
                payloadA, hv, hfgc, hfgF, Bool.not_true, Bool.false_and, Bool.or_true,
                Bool.true_and, PMF.pure_map]
            · simp only [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
              rcases hm with ⟨_, hfs', hlog'⟩; rw [hfs', hlog']
              exact ⟨hab, rfl, hLogSame, hfgOk, fun _ => ⟨rfl, hncSelf⟩⟩
          | false =>
            have hC : hComb (.sendStage1Respond, req) (fs, log) =
                PMF.pure (encMSKERespondReply ⟨[], false⟩,
                  ({ fs with forged := true, forgeMsg := payloadA, forgeSig := w1.sig },
                    log)) := by
              simp only [hComb, mskeForgeCombH, mskeForgeHandler, mskeForgeStage1Handler, hab, hfgF,
                Bool.or_self, Bool.false_eq_true, ↓reduceIte, hS0, hOp1, beq_self_eq_true,
                Bool.false_or, Bool.true_or, ite_eq_right hg, w0A, w1,
                payloadA, hv, hfgc, ProbOracleComp.runWith_pure, PMF.pure_map]
            refine hLift (.sendStage1Respond, req) ?_ fun a fs' log' hm => ?_
            · simp only [Bool.and_eq_true] at hv hfgc
              simp only [hC, hStop, mskeForgeStopH, hbadF, Bool.false_eq_true, ↓reduceIte,
                mskeForgeFlagStep, simMSKEChallenger, hb1.1, hb1.2, Bool.not_true,
                Bool.not_false, Bool.false_or, Bool.and_true, w0A, w1,
                payloadA, hv.1, hv.2, hfgc.1, hfgc.2, PMF.pure_map]
            · simp only [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
              rcases hm with ⟨_, hfs', hlog'⟩; rw [hfs', hlog']
              refine ⟨hab, rfl, hLogSame, fun _ => ?_, fun h => by simp at h⟩
              have hnotMem : payloadA ∉ log := by
                intro hmem
                have h := hLogM payloadA hmem
                simp only [Bool.false_eq_true, ↓reduceIte] at h
                rcases h with ⟨_, heq⟩ | ⟨ha1, heq⟩
                · have htag := congrArg MSKEAuthPayload.tag
                    (encMSKEAuthPayload.injective heq)
                  cases htag
                · have hinj := encMSKEAuthPayload.injective heq
                  have hb0s : w0A.share = (decMSKEWireMsg.decode fs.st.a0Sent).share :=
                    congrArg MSKEAuthPayload.bindShare hinj
                  have hs1 : w1.share = (decMSKEWireMsg.decode fs.st.a1Sent).share :=
                    congrArg MSKEAuthPayload.shareA hinj
                  simp [ha1, hb0s, hs1] at hfgc
              simp only [Bool.and_eq_true] at hv
              exact ⟨Bool.eq_false_iff.mpr fun hc =>
                  hnotMem (List.contains_iff_mem.mp hc), hv.2⟩
        · have hC : hComb (.sendStage1Respond, req) (fs, log) =
              (ProbComp.eval (F.sampleExp n d)).bind fun y =>
                let shY := F.smul (d, y, F.encode d (F.generator d))
                let payloadB := encMSKEAuthPayload ⟨.stage1Respond, pkA, pkB,
                  w0B.share, w1.share, shY⟩
                (ProbComp.eval (S.sign skB payloadB)).map fun sig =>
                  let msg := encMSKEWireMsg ⟨shY, sig⟩
                  (encMSKERespondReply ⟨msg, true⟩,
                    ({ fs with st := { fs.st with
                      b1Fin := true, b1Recv := req, b1Sent := msg,
                      b1Key := F.smul (d, y, w1.share),
                      b1CorruptAtAccept := fs.st.corruptA || fs.st.corruptB } },
                    if forBob then payloadB :: log else log)) := by
            cases forBob with
            | false =>
              simp only [hComb, mskeForgeCombH, mskeForgeHandler, mskeForgeStage1Handler, hab, hfgF,
                Bool.or_self, Bool.false_eq_true, ↓reduceIte, hS0, hOp1, beq_self_eq_true,
                Bool.false_or, Bool.true_or, ite_eq_right hg, w0A, w0B, w1,
                payloadA, hv, ite_eq_right hfgc,
                ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
                ProbOracleComp.runWith_pure, PMF.bind_bind, PMF.pure_bind,
                Function.comp_def, PMF.map]
            | true =>
              simp only [hComb, mskeForgeCombH, mskeForgeHandler, mskeForgeStage1Handler, hab, hfgF,
                Bool.or_self, Bool.false_eq_true, ↓reduceIte, hS0, hOp1, beq_self_eq_true,
                Bool.false_or, Bool.true_or, ite_eq_right hg, w0A, w0B, w1,
                payloadA, hv, ite_eq_right hfgc,
                ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
                ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
                ProbOracleComp.runWith_pure, WordSignatureScheme.signingOracle,
                SignatureScheme.signingOracleOf, SignatureScheme.signingOracleOn,
                ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
                Function.comp_def, Prod.map, id_eq, PMF.map]
              refine congrArg (PMF.bind _) (funext fun y =>
                PMF.bind_congr_on_support _ _ _ fun sig hsig => ?_)
              simp only [List.take_of_length_le (hBoundSelf _ sig hsig)]
          refine hLift (.sendStage1Respond, req) ?_ fun a fs' log' hm => ?_
          · have hfgF' : (!fs.st.corruptA && (!fs.st.a1Init ||
                w0A.share != (decMSKEWireMsg.decode fs.st.a0Sent).share ||
                w1.share != (decMSKEWireMsg.decode fs.st.a1Sent).share)) = false :=
              Bool.eq_false_iff.mpr hfgc
            have hAndF : (encMSKEWireMsg w1 == req && S.verify pkA payloadA w1.sig &&
                !fs.st.corruptA && (!fs.st.a1Init ||
                  w0A.share != (decMSKEWireMsg.decode fs.st.a0Sent).share ||
                  w1.share != (decMSKEWireMsg.decode fs.st.a1Sent).share)) = false := by
              simp only [hv, Bool.true_and, hfgF']
            simp only [hC, hStop, mskeForgeStopH, hbadF, Bool.false_eq_true, ↓reduceIte,
              mskeForgeFlagStep, simMSKEChallenger, ite_eq_right hg, w0A, w0B, w1,
              payloadA, hv, hfgF', hfgF, Bool.or_true,
              Bool.true_and, PMF.map_bind, PMF.map_comp, Function.comp_def]
            split_ifs <;> rfl
          · rw [hC, PMF.mem_support_bind_iff] at hm; rcases hm with ⟨y, _, hm⟩
            rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨sig, _, heq⟩; cases heq
            refine ⟨hab, rfl, ⟨hOrdA0, hOrdA1, fun _ => hb1.1, fun m hm' => ?_⟩,
              by simp [hfgF], fun _ => ⟨rfl, hncSelf⟩⟩
            cases forBob with
            | false =>
              have h := hLogM m hm'
              simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h
            | true =>
              simp only [↓reduceIte, List.mem_cons] at hm' ⊢
              rcases hm' with rfl | hm'
              · right; exact ⟨trivial, by rw [decMSKEWireMsg.decode_enc]⟩
              · have h := hLogM m hm'
                simp only [↓reduceIte] at h
                rcases h with ⟨hb0, heq⟩ | ⟨hb1', _⟩
                · exact Or.inl ⟨hb0, heq⟩
                · exact absurd hb1' (by simp [hb1.2])
      · have hC : hComb (.sendStage1Respond, req) (fs, log) =
            PMF.pure (encMSKERespondReply ⟨[], false⟩, (fs, log)) := by
          simp only [hComb, mskeForgeCombH, mskeForgeHandler, mskeForgeStage1Handler, hab, hfgF,
            Bool.or_self, Bool.false_eq_true, ↓reduceIte, hS0, hOp1, beq_self_eq_true,
            Bool.false_or, Bool.true_or, ite_eq_right hg, hpkA, hpkB, w0A, w1,
            payloadA, ite_eq_right hv, ProbOracleComp.runWith_pure, PMF.pure_map]
        refine hLift (.sendStage1Respond, req) ?_ fun a fs' log' hm => ?_
        · have hvF : (encMSKEWireMsg w1 == req && S.verify pkA payloadA w1.sig) = false :=
            Bool.eq_false_iff.mpr hv
          simp only [hC, hStop, mskeForgeStopH, hbadF, Bool.false_eq_true, ↓reduceIte,
            mskeForgeFlagStep, simMSKEChallenger, ite_eq_right hg, w0A, w1,
            payloadA, hvF, hfgF, Bool.false_and, PMF.pure_map]
          split_ifs <;> rfl
        · simp only [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, hfs', hlog'⟩
          rw [hfs', hlog']
          exact ⟨hab, rfl, hLogSame, hfgOk, fun _ => ⟨rfl, hncSelf⟩⟩
  | sendStage1Finish =>
    have hS0 : (MSKEOp.sendStage1Finish == .getParams ||
        MSKEOp.sendStage1Finish == .sendStage0Init ||
        MSKEOp.sendStage1Finish == .sendStage0Respond ||
        MSKEOp.sendStage1Finish == .sendStage0Finish) = false := rfl
    have hOp : (MSKEOp.sendStage1Finish == .sendStage1Init) = false ∧
        (MSKEOp.sendStage1Finish == .sendStage1Respond) = false := ⟨rfl, rfl⟩
    by_cases hg : (!fs.st.a1Init || fs.st.a1Fin) = true
    · have hC : hComb (.sendStage1Finish, req) (fs, log) =
          PMF.pure (encBool false, (fs, log)) := by
        simp only [hComb, mskeForgeCombH, mskeForgeHandler, mskeForgeStage1Handler, hab, hfgF,
          Bool.or_self, Bool.false_eq_true, ↓reduceIte, hS0, hOp.1, hOp.2,
          beq_self_eq_true, Bool.false_or, hg, ProbOracleComp.runWith_pure,
          PMF.pure_map]
      refine hLift (.sendStage1Finish, req) ?_ fun a fs' log' hm => ?_
      · have hgF : (forBob && fs.st.a1Init && !fs.st.a1Fin) = false := by
          cases h1 : fs.st.a1Init <;> cases h2 : fs.st.a1Fin <;> cases forBob <;> simp_all
        simp only [hC, hStop, mskeForgeStopH, hbadF, Bool.false_eq_true, ↓reduceIte,
          mskeForgeFlagStep, simMSKEChallenger, hg, hgF, hfgF, PMF.pure_map]
      · simp only [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, hfs', hlog'⟩
        rw [hfs', hlog']
        exact ⟨hab, rfl, hLogSame, hfgOk, fun _ => ⟨rfl, hncSelf⟩⟩
    · have ha1 : fs.st.a1Init = true ∧ fs.st.a1Fin = false := by
        cases h1 : fs.st.a1Init <;> cases h2 : fs.st.a1Fin <;> simp_all
      let w0B := decMSKEWireMsg.decode fs.st.a0Recv
      let w1 := decMSKEWireMsg.decode fs.st.a1Sent
      let w2 := decMSKEWireMsg.decode req
      let payloadB :=
        encMSKEAuthPayload ⟨.stage1Respond, pkA, pkB, w0B.share, w1.share, w2.share⟩
      by_cases hv : (encMSKEWireMsg w2 == req && S.verify pkB payloadB w2.sig) = true
      · by_cases hfgc : (forBob && !fs.st.corruptB && (!fs.st.b1Fin ||
            w0B.share != (decMSKEWireMsg.decode fs.st.b0Sent).share ||
            w1.share != (decMSKEWireMsg.decode fs.st.b1Recv).share ||
            w2.share != (decMSKEWireMsg.decode fs.st.b1Sent).share)) = true
        · have hfb : forBob = true := by cases h : forBob <;> simp_all
          have hC : hComb (.sendStage1Finish, req) (fs, log) =
              PMF.pure (encBool false,
                ({ fs with forged := true, forgeMsg := payloadB, forgeSig := w2.sig },
                  log)) := by
            simp only [hComb, mskeForgeCombH, mskeForgeHandler, mskeForgeStage1Handler, hab, hfgF,
              Bool.or_self, Bool.false_eq_true, ↓reduceIte, hS0, hOp.1, hOp.2,
              beq_self_eq_true, Bool.false_or, ite_eq_right hg, hpkA, hpkB,
              w0B, w1, w2, payloadB, hv, hfgc, ProbOracleComp.runWith_pure, PMF.pure_map]
          refine hLift (.sendStage1Finish, req) ?_ fun a fs' log' hm => ?_
          · simp only [Bool.and_eq_true, hfb, Bool.true_and] at hv hfgc
            simp only [hC, hStop, mskeForgeStopH, hbadF, Bool.false_eq_true, ↓reduceIte,
              mskeForgeFlagStep, simMSKEChallenger, hfb, ha1.1, ha1.2, Bool.not_true,
              Bool.not_false, Bool.false_or, Bool.and_true, w0B, w1, w2,
              payloadB, hv.1, hv.2, hfgc.1, hfgc.2, PMF.pure_map]
          · simp only [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
            rcases hm with ⟨_, hfs', hlog'⟩
            rw [hfs', hlog']
            refine ⟨hab, rfl, hLogSame, fun _ => ?_, fun h => by simp at h⟩
            have hnotMem : payloadB ∉ log := by
              intro hmem
              have h := hLogM payloadB hmem
              simp only [hfb, ↓reduceIte] at h
              rcases h with ⟨_, heq⟩ | ⟨hb1, heq⟩
              · have htag := congrArg MSKEAuthPayload.tag
                  (encMSKEAuthPayload.injective heq)
                cases htag
              · have hinj := encMSKEAuthPayload.injective heq
                have h0B : w0B.share = (decMSKEWireMsg.decode fs.st.b0Sent).share :=
                  congrArg MSKEAuthPayload.bindShare hinj
                have hA : w1.share = (decMSKEWireMsg.decode fs.st.b1Recv).share :=
                  congrArg MSKEAuthPayload.shareA hinj
                have hB : w2.share = (decMSKEWireMsg.decode fs.st.b1Sent).share :=
                  congrArg MSKEAuthPayload.shareB hinj
                simp [hfb, hb1, h0B, hA, hB] at hfgc
            simp only [Bool.and_eq_true] at hv
            exact ⟨Bool.eq_false_iff.mpr fun hc =>
                hnotMem (List.contains_iff_mem.mp hc), by simp only [hfb, ↓reduceIte]; exact hv.2⟩
        · have hC : hComb (.sendStage1Finish, req) (fs, log) =
              PMF.pure (encBool true,
                ({ fs with st := { fs.st with
                  a1Fin := true, a1Recv := req,
                  a1Key := F.smul (d, ofBits fs.st.a1Eph, w2.share),
                  a1CorruptAtAccept := fs.st.corruptA || fs.st.corruptB } }, log)) := by
            simp only [hComb, mskeForgeCombH, mskeForgeHandler, mskeForgeStage1Handler, hab, hfgF,
              Bool.or_self, Bool.false_eq_true, ↓reduceIte, hS0, hOp.1, hOp.2,
              beq_self_eq_true, Bool.false_or, ite_eq_right hg, hpkA, hpkB,
              w0B, w1, w2, payloadB, hv, ite_eq_right hfgc,
              ProbOracleComp.runWith_pure, PMF.pure_map]
          refine hLift (.sendStage1Finish, req) ?_ fun a fs' log' hm => ?_
          · have hfgF' : (forBob && !fs.st.corruptB && (!fs.st.b1Fin ||
                w0B.share != (decMSKEWireMsg.decode fs.st.b0Sent).share ||
                w1.share != (decMSKEWireMsg.decode fs.st.b1Recv).share ||
                w2.share != (decMSKEWireMsg.decode fs.st.b1Sent).share)) = false :=
              Bool.eq_false_iff.mpr hfgc
            cases forBob with
            | false =>
              simp only [hC, hStop, mskeForgeStopH, hbadF, Bool.false_eq_true, ↓reduceIte,
                mskeForgeFlagStep, simMSKEChallenger, ha1.1, ha1.2, Bool.not_true,
                Bool.false_or, Bool.false_and, Bool.and_true, w0B, w1, w2, payloadB, hv,
                hfgF, PMF.pure_map]
            | true =>
              simp only [Bool.true_and] at hfgF'
              have hAndF : (encMSKEWireMsg w2 == req && S.verify pkB payloadB w2.sig &&
                  !fs.st.corruptB && (!fs.st.b1Fin ||
                    w0B.share != (decMSKEWireMsg.decode fs.st.b0Sent).share ||
                    w1.share != (decMSKEWireMsg.decode fs.st.b1Recv).share ||
                    w2.share != (decMSKEWireMsg.decode fs.st.b1Sent).share)) = false := by
                simp only [hv, Bool.true_and, hfgF']
              simp only [hC, hStop, mskeForgeStopH, hbadF, Bool.false_eq_true, ↓reduceIte,
                mskeForgeFlagStep, simMSKEChallenger, ha1.1, ha1.2, Bool.not_true,
                Bool.not_false, Bool.false_or, Bool.true_and, Bool.and_true, w0B, w1, w2,
                payloadB, hv, hfgF', hfgF, PMF.pure_map]
          · simp only [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
            rcases hm with ⟨_, hfs', hlog'⟩
            rw [hfs', hlog']
            exact ⟨hab, rfl, hLogSame, by simp [hfgF], fun _ => ⟨rfl, hncSelf⟩⟩
      · have hC : hComb (.sendStage1Finish, req) (fs, log) =
            PMF.pure (encBool false, (fs, log)) := by
          simp only [hComb, mskeForgeCombH, mskeForgeHandler, mskeForgeStage1Handler, hab, hfgF,
            Bool.or_self, Bool.false_eq_true, ↓reduceIte, hS0, hOp.1, hOp.2,
            beq_self_eq_true, Bool.false_or, ite_eq_right hg, hpkA, hpkB,
            w0B, w1, w2, payloadB, ite_eq_right hv, ProbOracleComp.runWith_pure, PMF.pure_map]
        refine hLift (.sendStage1Finish, req) ?_ fun a fs' log' hm => ?_
        · have hvF : (encMSKEWireMsg w2 == req && S.verify pkB payloadB w2.sig) = false :=
            Bool.eq_false_iff.mpr hv
          simp only [hC, hStop, mskeForgeStopH, hbadF, Bool.false_eq_true, ↓reduceIte,
            mskeForgeFlagStep, simMSKEChallenger, ite_eq_right hg, w0B, w1, w2,
            payloadB, hvF, hfgF, Bool.false_and, PMF.pure_map]
          split_ifs <;> rfl
        · simp only [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, hfs', hlog'⟩
          rw [hfs', hlog']
          exact ⟨hab, rfl, hLogSame, hfgOk, fun _ => ⟨rfl, hncSelf⟩⟩
  | _ => rcases hop with h | h | h <;> cases h

private theorem mskeForge_couple_oracle (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (forBob ideal : Bool) (n : ℕ) (d : F.Desc)
    (pkA skA pkB skB : List Bool)
    (op : MSKEOp) (req : List Bool) (fs : MSKEForgeState) (log : List (List Bool))
    (s : MSKEState) (bad : Bool)
    (hop : op = .revealStage ∨ op = .corrupt ∨ op = .testStage)
    (hbadF : bad = false)
    (hrel : mskeForgeRel S pkA pkB forBob (fs, log) (s, bad)) :
    mskeForgeStepGoal F S sigBound forBob ideal n d pkA skA pkB skB
      (op, req) (fs, log) (s, bad) := by
  let hComb := mskeForgeCombH F S sigBound forBob ideal n d pkA skA pkB skB
  let hStop := mskeForgeStopH F S n d pkA skA pkB skB forBob ideal
  obtain ⟨hab, hfg, hlog, hfgOk, hEq⟩ := hrel
  dsimp only at hab hfg hlog hfgOk hEq
  have hfgF : fs.forged = false := hfg.trans hbadF
  obtain ⟨rfl, hncSelf⟩ := hEq hbadF
  obtain ⟨hOrdA0, hOrdA1, hOrdB1, hLogM⟩ := hlog
  have hLogSame : mskeLogInv pkA pkB forBob fs.st log := ⟨hOrdA0, hOrdA1, hOrdB1, hLogM⟩
  have hLift (q : MSKEOp × List Bool)
      (hEqStep : (hComb q (fs, log)).map (fun x => (x.1, (x.2.1.st, x.2.1.forged))) =
        hStop q (fs.st, bad))
      (hRelStep : ∀ a fs' log', (a, (fs', log')) ∈ (hComb q (fs, log)).support →
        mskeForgeRel S pkA pkB forBob (fs', log') (fs'.st, fs'.forged)) :
      mskeForgeStepGoal F S sigBound forBob ideal n d pkA skA pkB skB q (fs, log) (fs.st, bad) := by
    refine Or.inl ⟨(hComb q (fs, log)).map fun x => (x.1, x.2, (x.2.1.st, x.2.1.forged)),
      ?_, ?_, fun a s1' s2' hm => ?_⟩
    · rw [PMF.map_comp]; exact PMF.map_id _
    · rw [PMF.map_comp]; exact hEqStep
    · rw [PMF.mem_support_map_iff] at hm
      rcases hm with ⟨⟨a0, ⟨fs', log'⟩⟩, hm0, heq⟩; cases heq
      exact Or.inl (hRelStep a0 fs' log' hm0)
  cases op with
  | revealStage =>
    have hS : (MSKEOp.revealStage == .getParams || MSKEOp.revealStage == .sendStage0Init ||
        MSKEOp.revealStage == .sendStage0Respond ||
        MSKEOp.revealStage == .sendStage0Finish) = false ∧
        (MSKEOp.revealStage == .sendStage1Init ||
        MSKEOp.revealStage == .sendStage1Respond ||
        MSKEOp.revealStage == .sendStage1Finish) = false := ⟨rfl, rfl⟩
    have hStopF : (fs.aborted || fs.forged) = false := by simp [hab, hfgF]
    refine hLift (.revealStage, req) ?_ fun a fs' log' hm => ?_
    · simp only [hComb, mskeForgeCombH, mskeForgeHandler, mskeForgeOracleHandler, hStopF,
        Bool.false_eq_true, ↓reduceIte, hS.1, hS.2, beq_self_eq_true, hStop, mskeForgeStopH, hbadF,
        mskeForgeFlagStep, simMSKEChallenger]
      split_ifs <;> simp [ProbOracleComp.runWith_pure, hfgF]
    · simp only [hComb, mskeForgeCombH, mskeForgeHandler, mskeForgeOracleHandler, hStopF,
        Bool.false_eq_true, ↓reduceIte, hS.1, hS.2, beq_self_eq_true] at hm
      split_ifs at hm <;>
        (simp only [ProbOracleComp.runWith_pure, PMF.pure_map, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hm; rcases hm with ⟨_, hfs', hlog'⟩; rw [hfs', hlog']
         exact ⟨hab, rfl, hLogSame, by simp [hfgF], fun _ => ⟨rfl, hncSelf⟩⟩)
  | corrupt =>
    have hS : (MSKEOp.corrupt == .getParams || MSKEOp.corrupt == .sendStage0Init ||
        MSKEOp.corrupt == .sendStage0Respond ||
        MSKEOp.corrupt == .sendStage0Finish) = false ∧
        (MSKEOp.corrupt == .sendStage1Init || MSKEOp.corrupt == .sendStage1Respond ||
        MSKEOp.corrupt == .sendStage1Finish) = false ∧
        (MSKEOp.corrupt == .revealStage) = false := ⟨rfl, rfl, rfl⟩
    by_cases hro : (decRole.decode req == .left) = true
    · cases forBob with
      | false =>
        refine Or.inr ⟨fun a st1' hm => ?_, fun a st2' hm => ?_⟩
        · simp only [mskeForgeCombH, mskeForgeHandler, mskeForgeOracleHandler, hab, hfgF,
            Bool.or_self, Bool.false_eq_true, ↓reduceIte, hS.1, hS.2.1, hS.2.2,
            beq_self_eq_true, hro, Bool.not_false, ProbOracleComp.runWith_pure,
            PMF.pure_map, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, hst1⟩; rw [hst1]; exact ⟨rfl, rfl⟩
        · simp only [mskeForgeStopH, hbadF, Bool.false_eq_true, ↓reduceIte, mskeForgeFlagStep,
            simMSKEChallenger, hro, PMF.pure_map, PMF.mem_support_pure_iff,
            Prod.mk.injEq] at hm
          rcases hm with ⟨_, hst2⟩; rw [hst2]; exact ⟨rfl, rfl⟩
      | true =>
        have hC : hComb (.corrupt, req) (fs, log) =
            PMF.pure (skA, ({ fs with st := { fs.st with corruptA := true } }, log)) := by
          simp only [hComb, mskeForgeCombH, mskeForgeHandler, mskeForgeOracleHandler, hab, hfgF,
            Bool.or_self, Bool.false_eq_true, ↓reduceIte, hS.1, hS.2.1, hS.2.2,
            beq_self_eq_true, hro, Bool.not_true,
            ProbOracleComp.runWith_pure, PMF.pure_map]
        refine hLift (.corrupt, req) ?_ fun a fs' log' hm => ?_
        · simp only [hC, hStop, mskeForgeStopH, hbadF, Bool.false_eq_true, ↓reduceIte,
            mskeForgeFlagStep, simMSKEChallenger, hro, hfgF, PMF.pure_map]
        · simp only [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, hfs', hlog'⟩
          rw [hfs', hlog']
          exact ⟨hab, rfl, hLogSame, by simp [hfgF], fun _ => ⟨rfl, hncSelf⟩⟩
    · cases forBob with
      | true =>
        refine Or.inr ⟨fun a st1' hm => ?_, fun a st2' hm => ?_⟩
        · simp only [mskeForgeCombH, mskeForgeHandler, mskeForgeOracleHandler, hab, hfgF,
            Bool.or_self, Bool.false_eq_true, ↓reduceIte, hS.1, hS.2.1, hS.2.2,
            beq_self_eq_true, ite_eq_right hro, ProbOracleComp.runWith_pure,
            PMF.pure_map, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, hst1⟩; rw [hst1]; exact ⟨rfl, rfl⟩
        · simp only [mskeForgeStopH, hbadF, Bool.false_eq_true, ↓reduceIte, mskeForgeFlagStep,
            simMSKEChallenger, ite_eq_right hro, PMF.pure_map, PMF.mem_support_pure_iff,
            Prod.mk.injEq] at hm
          rcases hm with ⟨_, hst2⟩; rw [hst2]; exact ⟨rfl, rfl⟩
      | false =>
        have hC : hComb (.corrupt, req) (fs, log) =
            PMF.pure (skB, ({ fs with st := { fs.st with corruptB := true } }, log)) := by
          simp only [hComb, mskeForgeCombH, mskeForgeHandler, mskeForgeOracleHandler, hab, hfgF,
            Bool.or_self, Bool.false_eq_true, ↓reduceIte, hS.1, hS.2.1, hS.2.2,
            beq_self_eq_true, ite_eq_right hro,
            ProbOracleComp.runWith_pure, PMF.pure_map]
        refine hLift (.corrupt, req) ?_ fun a fs' log' hm => ?_
        · simp only [hC, hStop, mskeForgeStopH, hbadF, Bool.false_eq_true, ↓reduceIte,
            mskeForgeFlagStep, simMSKEChallenger, ite_eq_right hro, hfgF, PMF.pure_map]
        · simp only [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, hfs', hlog'⟩
          rw [hfs', hlog']
          exact ⟨hab, rfl, hLogSame, by simp [hfgF], fun _ => ⟨rfl, hncSelf⟩⟩
  | testStage =>
    have hS : (MSKEOp.testStage == .getParams || MSKEOp.testStage == .sendStage0Init ||
        MSKEOp.testStage == .sendStage0Respond ||
        MSKEOp.testStage == .sendStage0Finish) = false ∧
        (MSKEOp.testStage == .sendStage1Init || MSKEOp.testStage == .sendStage1Respond ||
        MSKEOp.testStage == .sendStage1Finish) = false ∧
        (MSKEOp.testStage == .revealStage) = false ∧
        (MSKEOp.testStage == .corrupt) = false := ⟨rfl, rfl, rfl, rfl⟩
    by_cases htst : fs.st.tested = true
    · have hC : hComb (.testStage, req) (fs, log) = PMF.pure ([], (fs, log)) := by
        simp only [hComb, mskeForgeCombH, mskeForgeHandler, mskeForgeOracleHandler, hab, hfgF,
          Bool.or_self, Bool.false_eq_true, ↓reduceIte, hS.1, hS.2.1, hS.2.2.1, hS.2.2.2,
          htst, ProbOracleComp.runWith_pure, PMF.pure_map]
      refine hLift (.testStage, req) ?_ fun a fs' log' hm => ?_
      · simp only [hC, hStop, mskeForgeStopH, hbadF, Bool.false_eq_true, ↓reduceIte,
          mskeForgeFlagStep, simMSKEChallenger, htst, hfgF, PMF.pure_map]
      · simp only [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, hfs', hlog'⟩
        rw [hfs', hlog']
        exact ⟨hab, rfl, hLogSame, hfgOk, fun _ => ⟨rfl, hncSelf⟩⟩
    · let sq := decMSKEStageQuery.decode req
      by_cases hdy : (if sq.stage == 0 then
          if sq.role == .left then fs.st.a0Fin else fs.st.b0Fin
          else if sq.role == .left then fs.st.a1Fin else fs.st.b1Fin) = true
      · let st' := { fs.st with tested := true, testRole := sq.role, testStage := sq.stage }
        cases ideal with
        | false =>
          have hC : hComb (.testStage, req) (fs, log) =
              PMF.pure (encSilentOption encBits (some
                (if sq.stage == 0 then
                  if sq.role == .left then fs.st.a0Key else fs.st.b0Key
                else if sq.role == .left then fs.st.a1Key else fs.st.b1Key)),
                ({ fs with st := st' }, log)) := by
            simp only [hComb, mskeForgeCombH, mskeForgeHandler, mskeForgeOracleHandler, hab, hfgF,
              Bool.or_self, Bool.false_eq_true, ↓reduceIte, hS.1, hS.2.1, hS.2.2.1,
              hS.2.2.2, ite_eq_right htst, sq, hdy, st',
              ProbOracleComp.runWith_pure, PMF.pure_map]
          refine hLift (.testStage, req) ?_ fun a fs' log' hm => ?_
          · simp only [hC, hStop, mskeForgeStopH, hbadF, Bool.false_eq_true, ↓reduceIte,
              mskeForgeFlagStep, simMSKEChallenger, ite_eq_right htst, sq, hdy, st', hfgF,
              PMF.pure_map]
          · simp only [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
            rcases hm with ⟨_, hfs', hlog'⟩
            rw [hfs', hlog']
            exact ⟨hab, rfl, hLogSame, by simp [hfgF], fun _ => ⟨rfl, hncSelf⟩⟩
        | true =>
          have hC : hComb (.testStage, req) (fs, log) =
              (ProbComp.eval (F.sampleExp n d)).map fun c =>
                (encSilentOption encBits
                    (some (F.smul (d, c, F.encode d (F.generator d)))),
                  ({ fs with st := st' }, log)) := by
            simp only [hComb, mskeForgeCombH, mskeForgeHandler, mskeForgeOracleHandler, hab, hfgF,
              Bool.or_self, Bool.false_eq_true, ↓reduceIte, hS.1, hS.2.1, hS.2.2.1,
              hS.2.2.2, ite_eq_right htst, sq, hdy, st',
              ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
              ProbOracleComp.runWith_pure, PMF.bind_bind, PMF.pure_bind,
              Function.comp_def, PMF.map]
          refine hLift (.testStage, req) ?_ fun a fs' log' hm => ?_
          · simp only [hC, hStop, mskeForgeStopH, hbadF, Bool.false_eq_true, ↓reduceIte,
              mskeForgeFlagStep, simMSKEChallenger, mskeSampleExpKeyLaw, ite_eq_right htst,
              sq, hdy, st', hfgF, PMF.map_comp, Function.comp_def]
          · rw [hC, PMF.mem_support_map_iff] at hm; rcases hm with ⟨_, _, heq⟩; cases heq
            exact ⟨hab, rfl, hLogSame, by simp [hfgF], fun _ => ⟨rfl, hncSelf⟩⟩
      · have hC : hComb (.testStage, req) (fs, log) = PMF.pure ([], (fs, log)) := by
          simp only [hComb, mskeForgeCombH, mskeForgeHandler, mskeForgeOracleHandler, hab, hfgF,
            Bool.or_self, Bool.false_eq_true, ↓reduceIte, hS.1, hS.2.1, hS.2.2.1, hS.2.2.2,
            ite_eq_right htst, sq, ite_eq_right hdy, ProbOracleComp.runWith_pure,
            PMF.pure_map]
        refine hLift (.testStage, req) ?_ fun a fs' log' hm => ?_
        · simp only [hC, hStop, mskeForgeStopH, hbadF, Bool.false_eq_true, ↓reduceIte,
            mskeForgeFlagStep, simMSKEChallenger, ite_eq_right htst, sq, ite_eq_right hdy,
            hfgF, PMF.pure_map]
        · simp only [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, hfs', hlog'⟩
          rw [hfs', hlog']
          exact ⟨hab, rfl, hLogSame, hfgOk, fun _ => ⟨rfl, hncSelf⟩⟩
  | _ => rcases hop with h | h | h <;> cases h

private theorem advantage_simMSKEGame_forge_le (F : PrimeOrderGroupFamily)
    (S : WordSignatureScheme) (setupComp : ℕ → ProbComp F.Desc) (sigBound : ℕ → ℕ → ℕ)
    (forBob ideal : Bool) (adversary : MSKEAdversary) (n : ℕ)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support → sig.length ≤ sigBound n msg.length) :
    Game.advantage
      (simMSKEGame F S (fun m => ProbComp.eval (setupComp m)) forBob false
        (fun d => if ideal then some (mskeSampleExpKeyLaw F n d) else none) adversary n)
      (simMSKEGame F S (fun m => ProbComp.eval (setupComp m)) true forBob
        (fun d => if ideal then some (mskeSampleExpKeyLaw F n d) else none) adversary n) ≤
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (mskeToEUFCMA F S setupComp sigBound forBob ideal adversary) n)) := by
  have hInner (d : F.Desc) (pkA skA pkB skB : List Bool)
      (hBoundSelf : ∀ msg sig,
        sig ∈ (ProbComp.eval (S.sign (if forBob then skB else skA) msg)).support →
          sig.length ≤ sigBound n msg.length) :
      let dK := if ideal then some (mskeSampleExpKeyLaw F n d) else none
      let pkSelf := if forBob then pkB else pkA
      let skSelf := if forBob then skB else skA
      let pkOther := if forBob then pkA else pkB
      let skOther := if forBob then skA else skB
      let ctx : MSKEForgeCtx F := ⟨n, d, pkSelf, pkOther, skOther⟩
      Game.advantage
        ((ProbOracleComp.runWith
          (simMSKEChallenger F S n d pkA skA pkB skB forBob false dK)
          (adversary n []) {}).map fun p => p.1 && p.2.tested && mskeFreshBool p.2)
        ((ProbOracleComp.runWith
          (simMSKEChallenger F S n d pkA skA pkB skB true forBob dK)
          (adversary n []) {}).map fun p => p.1 && p.2.tested && mskeFreshBool p.2) ≤
        Game.succProbability
          ((ProbOracleComp.runWith (fun q log => ProbComp.eval (S.signingOracle skSelf q log))
            ((OracleComp.interpret
              (OracleComp.sumHandler
                (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
                (mskeForgeHandler F S sigBound forBob ideal ctx))
              (adversary n [])).run {}) []).map
            fun out => !out.2.contains out.1.2.forgeMsg &&
              S.verify pkSelf out.1.2.forgeMsg out.1.2.forgeSig) := by
    intro dK pkSelf skSelf pkOther skOther ctx
    let step0 := mskeForgeFlagStep F S n d pkA skA pkB skB forBob ideal false
    let step1 := mskeForgeFlagStep F S n d pkA skA pkB skB forBob ideal true
    let hBefore := OracleComp.withBadFlag step0
    let hAfter := OracleComp.withBadFlag step1
    let hStop := mskeForgeStopH F S n d pkA skA pkB skB forBob ideal
    have hiub01 : ProbOracleComp.IdenticalUntilBad hBefore hAfter OracleComp.FlagBad :=
      ProbOracleComp.identicalUntilBad_withBadFlag step0 step1
        (mskeForgeFlagStep_agree_false F S n d pkA skA pkB skB forBob ideal)
    have hStopMono : OracleComp.IsFlagMonotone hStop := by
      intro q s x hx
      simp only [hStop, mskeForgeStopH, ↓reduceIte, PMF.mem_support_pure_iff] at hx
      rw [hx]
    have hiub1S : ProbOracleComp.IdenticalUntilBad hAfter hStop OracleComp.FlagBad :=
      ProbOracleComp.IdenticalUntilBad.of_flag (OracleComp.isFlagMonotone_withBadFlag step1)
        hStopMono fun q s a s' => by simp [hAfter, hStop, mskeForgeStopH, step1]
    have hDrop0 : (ProbOracleComp.runWith hBefore (adversary n []) ({}, false)).map
        (Prod.map id Prod.fst) =
        ProbOracleComp.runWith (simMSKEChallenger F S n d pkA skA pkB skB forBob false dK)
          (adversary n []) {} := by
      simpa only [Bool.or_false, Bool.and_false] using
        ProbOracleComp.runWith_withBadFlag_map_fst step0
          (simMSKEChallenger F S n d pkA skA pkB skB (forBob || false) (forBob && false) dK)
          (mskeForgeFlagStep_map_fst F S n d pkA skA pkB skB forBob ideal false)
          (adversary n []) {} false
    have hDrop1 : (ProbOracleComp.runWith hAfter (adversary n []) ({}, false)).map
        (Prod.map id Prod.fst) =
        ProbOracleComp.runWith (simMSKEChallenger F S n d pkA skA pkB skB true forBob dK)
          (adversary n []) {} := by
      simpa only [Bool.or_true, Bool.and_true] using
        ProbOracleComp.runWith_withBadFlag_map_fst step1
          (simMSKEChallenger F S n d pkA skA pkB skB (forBob || true) (forBob && true) dK)
          (mskeForgeFlagStep_map_fst F S n d pkA skA pkB skB forBob ideal true)
          (adversary n []) {} false
    let next : Bool × (MSKEState × Bool) → Game :=
      fun p => PMF.pure (p.1 && p.2.1.tested && mskeFreshBool p.2.1)
    have hBind0 : (ProbOracleComp.runWith hBefore (adversary n []) ({}, false)).bind next =
        (ProbOracleComp.runWith (simMSKEChallenger F S n d pkA skA pkB skB forBob false dK)
          (adversary n []) {}).map fun p => p.1 && p.2.tested && mskeFreshBool p.2 := by
      rw [← hDrop0, PMF.map_comp, PMF.map]; rfl
    have hBind1 : (ProbOracleComp.runWith hAfter (adversary n []) ({}, false)).bind next =
        (ProbOracleComp.runWith (simMSKEChallenger F S n d pkA skA pkB skB true forBob dK)
          (adversary n []) {}).map fun p => p.1 && p.2.tested && mskeFreshBool p.2 := by
      rw [← hDrop1, PMF.map_comp, PMF.map]; rfl
    have hAdvReal : (Game.advantage
        ((ProbOracleComp.runWith (simMSKEChallenger F S n d pkA skA pkB skB forBob false dK)
          (adversary n []) {}).map (fun p : Bool × MSKEState =>
            p.1 && p.2.tested && mskeFreshBool p.2))
        ((ProbOracleComp.runWith (simMSKEChallenger F S n d pkA skA pkB skB true forBob dK)
          (adversary n []) {}).map (fun p : Bool × MSKEState =>
            p.1 && p.2.tested && mskeFreshBool p.2)) : ℝ) ≤
        (((ProbOracleComp.runWith hStop (adversary n []) ({}, false)).map
          (fun p : Bool × MSKEState × Bool => p.2.2)).toOuterMeasure {true}).toReal := by
      rw [← hBind0, ← hBind1]
      have h1 := hiub01.advantage_le (adversary n []) ({}, false) next
      have h2 := hiub01.bad_eq (adversary n []) ({}, false)
      have h3 := hiub1S.bad_eq (adversary n []) ({}, false)
      rw [h2, h3, toOuterMeasure_bool_eq_map_true] at h1
      simpa [PMF.toOuterMeasure_apply_singleton] using h1
    let signH : Unit × List Bool → StateT (List (List Bool)) PMF (List Bool) :=
      fun q log => ProbComp.eval (S.signingOracle skSelf q log)
    let hComb := mskeForgeCombH F S sigBound forBob ideal n d pkA skA pkB skB
    let post1 : Bool × (MSKEForgeState × List (List Bool)) → Bool := fun x =>
      x.2.1.forged && !x.2.2.contains x.2.1.forgeMsg &&
        S.verify pkSelf x.2.1.forgeMsg x.2.1.forgeSig
    let post2 : Bool × (MSKEState × Bool) → Bool := fun x => x.2.2
    have hCouple : (ProbOracleComp.runWith hComb (adversary n []) ({}, [])).map post1 =
        (ProbOracleComp.runWith hStop (adversary n []) ({}, false)).map post2 := by
      refine runWith_map_eq_of_rel_dead hComb hStop (mskeForgeRel S pkA pkB forBob) mskeForgeDead1
        (mskeForgeDead2 forBob) post1 post2 ?_ ?_ ?_ ?_
        (mskeForge_dead2_mono F S n d pkA skA pkB skB forBob ideal) ?_
        (adversary n []) ({}, []) ({}, false)
        ⟨rfl, rfl, ⟨by simp, by simp, by simp, fun _ h => by simp at h⟩, by simp,
          fun _ => ⟨rfl, by cases forBob <;> rfl⟩⟩
      · intro b ⟨fs, log⟩ ⟨s, bad⟩ ⟨_, hfg, _, hfgOk, _⟩
        dsimp only [mskeForgeRel] at hfg hfgOk
        cases hbd : bad
        · simp [post1, post2, hfg, hbd]
        · obtain ⟨hnot, hver⟩ := hfgOk (hfg.trans hbd)
          simp only [post1, post2, hfg, hbd, Bool.true_and, hnot, Bool.not_false, pkSelf, hver]
      · intro b ⟨fs, log⟩ ⟨_, hfg⟩
        dsimp only [mskeForgeDead1] at hfg
        simp only [post1, hfg, Bool.false_and]
      · intro b ⟨s, bad⟩ ⟨_, hbf⟩
        dsimp only [mskeForgeDead2] at hbf
        simp only [post2, hbf]
      · intro q ⟨fs, log⟩ ⟨hab, hfg⟩ a ⟨fs', log'⟩ hm
        dsimp only at hab hfg
        have hC : hComb q (fs, log) = PMF.pure ([], (fs, log)) := by
          simp [hComb, mskeForgeCombH, mskeForgeHandler, hab, ProbOracleComp.runWith_pure]
        simp only [hC, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, hfs', hlog'⟩; rw [hfs', hlog']; exact ⟨hab, hfg⟩
      · intro ⟨op, req⟩ ⟨fs, log⟩ ⟨s, bad⟩ hrel
        by_cases hbad : bad = true
        · obtain ⟨hab, hfg, hlog, hfgOk, _⟩ := hrel
          dsimp only at hab hfg hlog hfgOk
          have hfgT : fs.forged = true := hfg.trans hbad
          have hC : hComb (op, req) (fs, log) = PMF.pure ([], (fs, log)) := by
            simp [hComb, mskeForgeCombH, mskeForgeHandler, hfgT, ProbOracleComp.runWith_pure]
          refine Or.inl ⟨PMF.pure ([], (fs, log), (s, true)), ?_, ?_, fun a s1' s2' hm => ?_⟩
          · simp [hC]
          · simp [hStop, mskeForgeStopH, hbad]
          · rw [PMF.mem_support_pure_iff, Prod.mk.injEq, Prod.mk.injEq] at hm
            rcases hm with ⟨_, rfl, rfl⟩
            exact Or.inl ⟨hab, hfgT, hlog, hfgOk, fun h => by simp at h⟩
        · have hbadF : bad = false := Bool.eq_false_iff.mpr hbad
          cases op with
          | getParams =>
            exact mskeForge_couple_stage0 F S sigBound forBob ideal n d pkA skA pkB skB
              hBoundSelf .getParams req fs log s bad (Or.inl rfl) hbadF hrel
          | sendStage0Init =>
            exact mskeForge_couple_stage0 F S sigBound forBob ideal n d pkA skA pkB skB
              hBoundSelf .sendStage0Init req fs log s bad (Or.inr (Or.inl rfl)) hbadF hrel
          | sendStage0Respond =>
            exact mskeForge_couple_stage0 F S sigBound forBob ideal n d pkA skA pkB skB
              hBoundSelf .sendStage0Respond req fs log s bad (Or.inr (Or.inr (Or.inl rfl)))
              hbadF hrel
          | sendStage0Finish =>
            exact mskeForge_couple_stage0 F S sigBound forBob ideal n d pkA skA pkB skB
              hBoundSelf .sendStage0Finish req fs log s bad (Or.inr (Or.inr (Or.inr rfl)))
              hbadF hrel
          | sendStage1Init =>
            exact mskeForge_couple_stage1 F S sigBound forBob ideal n d pkA skA pkB skB
              hBoundSelf .sendStage1Init req fs log s bad (Or.inl rfl) hbadF hrel
          | sendStage1Respond =>
            exact mskeForge_couple_stage1 F S sigBound forBob ideal n d pkA skA pkB skB
              hBoundSelf .sendStage1Respond req fs log s bad (Or.inr (Or.inl rfl)) hbadF hrel
          | sendStage1Finish =>
            exact mskeForge_couple_stage1 F S sigBound forBob ideal n d pkA skA pkB skB
              hBoundSelf .sendStage1Finish req fs log s bad (Or.inr (Or.inr rfl)) hbadF hrel
          | revealStage =>
            exact mskeForge_couple_oracle F S sigBound forBob ideal n d pkA skA pkB skB
              .revealStage req fs log s bad (Or.inl rfl) hbadF hrel
          | corrupt =>
            exact mskeForge_couple_oracle F S sigBound forBob ideal n d pkA skA pkB skB
              .corrupt req fs log s bad (Or.inr (Or.inl rfl)) hbadF hrel
          | testStage =>
            exact mskeForge_couple_oracle F S sigBound forBob ideal n d pkA skA pkB skB
              .testStage req fs log s bad (Or.inr (Or.inr rfl)) hbadF hrel
    have hRunInterp := ProbOracleComp.runWith_run_interpret
      (mskeForgeHandler F S sigBound forBob ideal ctx) signH (adversary n []) {} []
    have hProb : ((ProbOracleComp.runWith hStop (adversary n []) ({}, false)).map
        fun p => p.2.2) true ≤
        ((ProbOracleComp.runWith signH
          ((OracleComp.interpret
            (OracleComp.sumHandler
              (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
              (mskeForgeHandler F S sigBound forBob ideal ctx))
            (adversary n [])).run {}) []).map
          fun out => !out.2.contains out.1.2.forgeMsg &&
            S.verify pkSelf out.1.2.forgeMsg out.1.2.forgeSig) true := by
      change ((ProbOracleComp.runWith hStop (adversary n []) ({}, false)).map post2) true ≤ _
      rw [← hCouple, hRunInterp, PMF.map_comp]
      dsimp only [hComb, mskeForgeCombH, ctx, pkSelf, skSelf, pkOther, skOther, signH]
      refine map_true_le_of_support _ _ _ fun x _ h => ?_
      simp only [post1, Function.comp_def, Bool.and_eq_true] at h ⊢
      exact ⟨h.1.2, h.2⟩
    rw [← NNReal.coe_le_coe]
    refine hAdvReal.trans ?_
    rw [PMF.toOuterMeasure_apply_singleton, Game.coe_succProbability]
    exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) hProb
  have hEuf : ProbComp.eval
      (S.eufCmaGame (mskeToEUFCMA F S setupComp sigBound forBob ideal adversary) n) =
      (ProbComp.eval (setupComp n)).bind fun d =>
        (ProbComp.eval (S.keyGen n)).bind fun keysA =>
          (ProbComp.eval (S.keyGen n)).bind fun keysB =>
            let pkSelf := if forBob then keysB.1 else keysA.1
            let skSelf := if forBob then keysB.2 else keysA.2
            let pkOther := if forBob then keysA.1 else keysB.1
            let skOther := if forBob then keysA.2 else keysB.2
            (ProbOracleComp.runWith (fun q log => ProbComp.eval (S.signingOracle skSelf q log))
              ((OracleComp.interpret
                (OracleComp.sumHandler
                  (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
                  (mskeForgeHandler F S sigBound forBob ideal ⟨n, d, pkSelf, pkOther, skOther⟩))
                (adversary n [])).run {}) []).map
              fun out => !out.2.contains out.1.2.forgeMsg &&
                S.verify pkSelf out.1.2.forgeMsg out.1.2.forgeSig := by
    simp only [WordSignatureScheme.eufCmaGame, mskeToEUFCMA, ProbComp.eval_bind,
      ProbComp.eval_pure]
    have hInnerEval (keysSelf : List Bool × List Bool) :
        (ProbComp.eval ((OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (S.signingOracle keysSelf.2))
          (do
            let d ← ProbOracleComp.sample (setupComp n)
            let keysOther ← ProbOracleComp.sample (S.keyGen n)
            let ctx : MSKEForgeCtx F := ⟨n, d, keysSelf.1, keysOther.1, keysOther.2⟩
            let out ← (OracleComp.interpret
              (OracleComp.sumHandler
                (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
                (mskeForgeHandler F S sigBound forBob ideal ctx))
              (adversary n [])).run {}
            return (out.2.forgeMsg, out.2.forgeSig))).run [])).bind
          (fun out => PMF.pure (!out.2.contains out.1.1 && S.verify keysSelf.1 out.1.1 out.1.2)) =
        (ProbComp.eval (setupComp n)).bind fun d =>
          (ProbComp.eval (S.keyGen n)).bind fun keysOther =>
            (ProbOracleComp.runWith
              (fun q log => ProbComp.eval (S.signingOracle keysSelf.2 q log))
              ((OracleComp.interpret
                (OracleComp.sumHandler
                  (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
                  (mskeForgeHandler F S sigBound forBob ideal
                    ⟨n, d, keysSelf.1, keysOther.1, keysOther.2⟩))
                (adversary n [])).run {}) []).map
              fun out => !out.2.contains out.1.2.forgeMsg &&
                S.verify keysSelf.1 out.1.2.forgeMsg out.1.2.forgeSig := by
      rw [ProbOracleComp.eval_run_interpret_eq_runWith]
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        ProbOracleComp.runWith_pure, PMF.bind_bind, PMF.pure_bind, Function.comp_def, PMF.map]
    simp_rw [hInnerEval]
    rw [PMF.bind_comm (ProbComp.eval (S.keyGen n)) (ProbComp.eval (setupComp n))]
    refine congrArg (PMF.bind _) (funext fun d => ?_)
    cases forBob with
    | false => rfl
    | true =>
      rw [PMF.bind_comm (ProbComp.eval (S.keyGen n)) (ProbComp.eval (S.keyGen n))]
      rfl
  have hBindAdv : ∀ {α : Type} (μ : PMF α) (g₁ g₂ e : α → Game),
      (∀ x ∈ μ.support, Game.advantage (g₁ x) (g₂ x) ≤ Game.succProbability (e x)) →
      Game.advantage (μ.bind g₁) (μ.bind g₂) ≤ Game.succProbability (μ.bind e) := by
    intro α μ g₁ g₂ e hle
    have h1 : Game.succProbability (μ.bind g₁) ≤
        Game.succProbability (μ.bind g₂) + Game.succProbability (μ.bind e) :=
      Game.succProbability_bind_le_add_on_support μ fun x hx => by
        have h := NNReal.coe_le_coe.mpr (hle x hx)
        rw [Game.coe_advantage] at h
        have hr : (Game.succProbability (g₁ x) : ℝ) ≤
            Game.succProbability (g₂ x) + Game.succProbability (e x) := by
          linarith [(abs_le.mp h).2]
        exact_mod_cast hr
    have h2 : Game.succProbability (μ.bind g₂) ≤
        Game.succProbability (μ.bind g₁) + Game.succProbability (μ.bind e) :=
      Game.succProbability_bind_le_add_on_support μ fun x hx => by
        have h := NNReal.coe_le_coe.mpr (hle x hx)
        rw [Game.coe_advantage] at h
        have hr : (Game.succProbability (g₂ x) : ℝ) ≤
            Game.succProbability (g₁ x) + Game.succProbability (e x) := by
          linarith [(abs_le.mp h).1]
        exact_mod_cast hr
    rw [← NNReal.coe_le_coe, Game.coe_advantage, abs_le]
    have h1' : (Game.succProbability (μ.bind g₁) : ℝ) ≤
        Game.succProbability (μ.bind g₂) + Game.succProbability (μ.bind e) := by exact_mod_cast h1
    have h2' : (Game.succProbability (μ.bind g₂) : ℝ) ≤
        Game.succProbability (μ.bind g₁) + Game.succProbability (μ.bind e) := by exact_mod_cast h2
    constructor <;> linarith
  rw [hEuf]
  simp only [simMSKEGame]
  refine hBindAdv (ProbComp.eval (setupComp n)) _ _ _ fun d _ => ?_
  refine hBindAdv (ProbComp.eval (S.keyGen n)) _ _ _ fun keysA hA => ?_
  refine hBindAdv (ProbComp.eval (S.keyGen n)) _ _ _ fun keysB hB => ?_
  exact hInner d keysA.1 keysA.2 keysB.1 keysB.2 (by
    cases forBob
    · exact hsigBound keysA hA
    · exact hsigBound keysB hB)

/-- Hop 2a advantage bound: rejecting uncorrupted Alice forgeries (`rejectForgeA`: `false → true`)
changes `simMSKEGame` by at most the EUF-CMA success probability of `mskeToEUFCMAA`. -/
theorem advantage_simMSKEGame_forgeA_le (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc) (sigBound : ℕ → ℕ → ℕ) (ideal : Bool)
    (adversary : MSKEAdversary) (n : ℕ)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support → sig.length ≤ sigBound n msg.length) :
    Game.advantage
      (simMSKEGame F S (fun m => ProbComp.eval (setupComp m)) false false
        (fun d => if ideal then some (mskeSampleExpKeyLaw F n d) else none) adversary n)
      (simMSKEGame F S (fun m => ProbComp.eval (setupComp m)) true false
        (fun d => if ideal then some (mskeSampleExpKeyLaw F n d) else none) adversary n) ≤
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (mskeToEUFCMAA F S setupComp sigBound ideal adversary) n)) :=
  advantage_simMSKEGame_forge_le F S setupComp sigBound false ideal adversary n hsigBound

/-- Hop 2b advantage bound: with Alice forgeries rejected, rejecting uncorrupted Bob forgeries
(`rejectForgeB`: `false → true`) changes `simMSKEGame` by at most the EUF-CMA success probability
of `mskeToEUFCMAB`. -/
theorem advantage_simMSKEGame_forgeB_le (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc) (sigBound : ℕ → ℕ → ℕ) (ideal : Bool)
    (adversary : MSKEAdversary) (n : ℕ)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support → sig.length ≤ sigBound n msg.length) :
    Game.advantage
      (simMSKEGame F S (fun m => ProbComp.eval (setupComp m)) true false
        (fun d => if ideal then some (mskeSampleExpKeyLaw F n d) else none) adversary n)
      (simMSKEGame F S (fun m => ProbComp.eval (setupComp m)) true true
        (fun d => if ideal then some (mskeSampleExpKeyLaw F n d) else none) adversary n) ≤
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (mskeToEUFCMAB F S setupComp sigBound ideal adversary) n)) :=
  advantage_simMSKEGame_forge_le F S setupComp sigBound true ideal adversary n hsigBound

end Cslib.Crypto.Protocols.AKE
