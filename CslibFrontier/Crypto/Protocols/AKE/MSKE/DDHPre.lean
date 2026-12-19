/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AKE.MSKE.Defs
public import CslibFrontier.Crypto.Protocols.AKE.MSKE.Forge
public import CslibFrontier.Crypto.Protocols.AKE.MSKE.DDH
import CslibFrontier.Crypto.Protocols.AKE.BR93.Hop1
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support

/-!
# Presampling and invariants for the MSKE DDH hop

Defines the stage-indexed presampled MSKE challenger `mskePreChallenger`, proves its equivalence to
`simMSKEChallenger ... true true` and its one-shot presampling lemmas for initiator exponent,
responder exponent, and ideal test key, and establishes the structural invariant `mskeStructInv`,
dead-state predicate `mskeDDHDead1` (with monotonicity `mskeDDH_dead1_mono`), and coupling relation
`mskeDDHRel` used by `CslibFrontier.Crypto.Protocols.AKE.MSKE.DDHCouple`.
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Crypto Cslib.Crypto.AKE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Stage-indexed presampling for `simMSKEChallenger ... true true` -/

/-- No-forgery MSKE challenger with target stage `stage : Fin 2` drawing its initiator and responder
ephemeral exponents from `dX` and `dY`, and its test ideal key from `dK`. -/
@[expose] noncomputable def mskePreChallenger (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (stage : Fin 2)
    (dX dY : PMF ℕ) (dK : Option (PMF (List Bool))) :
    (q : MSKEOp × List Bool) → StateT MSKEState PMF (List Bool) :=
  fun ⟨op, req⟩ s =>
    match op with
    | .getParams => PMF.pure (encMSKEPublic F ⟨d, pkA, pkB⟩, s)
    | .sendStage0Init =>
      if s.a0Init then PMF.pure ([], s)
      else
        (if stage == 0 then dX else ProbComp.eval (F.sampleExp n d)).bind fun x =>
          let shX := F.smul (d, x, F.encode d (F.generator d))
          let payload := encMSKEAuthPayload ⟨.stage0Init, pkA, pkB, [], shX, []⟩
          (ProbComp.eval (S.sign skA payload)).map fun sig =>
            let msg := encMSKEWireMsg ⟨shX, sig⟩
            (msg, { s with a0Init := true, a0Eph := encNat x, a0Sent := msg })
    | .sendStage0Respond =>
      if s.b0Fin then PMF.pure (encMSKERespondReply ⟨[], false⟩, s)
      else
        let w := decMSKEWireMsg.decode req
        let payloadA := encMSKEAuthPayload ⟨.stage0Init, pkA, pkB, [], w.share, []⟩
        if encMSKEWireMsg w == req && S.verify pkA payloadA w.sig then
          let a0A := (decMSKEWireMsg.decode s.a0Sent).share
          if !s.corruptA && (!s.a0Init || w.share != a0A) then
            PMF.pure (encMSKERespondReply ⟨[], false⟩, s)
          else
            (if stage == 0 then dY else ProbComp.eval (F.sampleExp n d)).bind fun y =>
              let shY := F.smul (d, y, F.encode d (F.generator d))
              let payloadB := encMSKEAuthPayload ⟨.stage0Respond, pkA, pkB, [], w.share, shY⟩
              (ProbComp.eval (S.sign skB payloadB)).map fun sig =>
                let msg := encMSKEWireMsg ⟨shY, sig⟩
                (encMSKERespondReply ⟨msg, true⟩,
                  { s with
                    b0Fin := true, b0Recv := req, b0Sent := msg,
                    b0Key := F.smul (d, y, w.share),
                    b0CorruptAtAccept := s.corruptA || s.corruptB })
        else PMF.pure (encMSKERespondReply ⟨[], false⟩, s)
    | .sendStage0Finish =>
      if !s.a0Init || s.a0Fin then PMF.pure (encBool false, s)
      else
        let w1 := decMSKEWireMsg.decode s.a0Sent
        let w2 := decMSKEWireMsg.decode req
        let payloadB := encMSKEAuthPayload ⟨.stage0Respond, pkA, pkB, [], w1.share, w2.share⟩
        if encMSKEWireMsg w2 == req && S.verify pkB payloadB w2.sig then
          let b0A := (decMSKEWireMsg.decode s.b0Recv).share
          let b0B := (decMSKEWireMsg.decode s.b0Sent).share
          if !s.corruptB && (!s.b0Fin || w1.share != b0A || w2.share != b0B) then
            PMF.pure (encBool false, s)
          else
            PMF.pure (encBool true,
              { s with
                a0Fin := true, a0Recv := req,
                a0Key := F.smul (d, ofBits s.a0Eph, w2.share),
                a0CorruptAtAccept := s.corruptA || s.corruptB })
        else PMF.pure (encBool false, s)
    | .sendStage1Init =>
      if !s.a0Fin || s.a1Init then PMF.pure ([], s)
      else
        let w0A := decMSKEWireMsg.decode s.a0Sent
        (if stage == 1 then dX else ProbComp.eval (F.sampleExp n d)).bind fun x =>
          let shX := F.smul (d, x, F.encode d (F.generator d))
          let payload := encMSKEAuthPayload ⟨.stage1Init, pkA, pkB, w0A.share, shX, []⟩
          (ProbComp.eval (S.sign skA payload)).map fun sig =>
            let msg := encMSKEWireMsg ⟨shX, sig⟩
            (msg, { s with a1Init := true, a1Eph := encNat x, a1Sent := msg })
    | .sendStage1Respond =>
      if !s.b0Fin || s.b1Fin then PMF.pure (encMSKERespondReply ⟨[], false⟩, s)
      else
        let w0A := decMSKEWireMsg.decode s.b0Recv
        let w0B := decMSKEWireMsg.decode s.b0Sent
        let w1 := decMSKEWireMsg.decode req
        let payloadA := encMSKEAuthPayload ⟨.stage1Init, pkA, pkB, w0A.share, w1.share, []⟩
        if encMSKEWireMsg w1 == req && S.verify pkA payloadA w1.sig then
          let a0A := (decMSKEWireMsg.decode s.a0Sent).share
          let a1A := (decMSKEWireMsg.decode s.a1Sent).share
          if !s.corruptA && (!s.a1Init || w0A.share != a0A || w1.share != a1A) then
            PMF.pure (encMSKERespondReply ⟨[], false⟩, s)
          else
            (if stage == 1 then dY else ProbComp.eval (F.sampleExp n d)).bind fun y =>
              let shY := F.smul (d, y, F.encode d (F.generator d))
              let payloadB :=
                encMSKEAuthPayload ⟨.stage1Respond, pkA, pkB, w0B.share, w1.share, shY⟩
              (ProbComp.eval (S.sign skB payloadB)).map fun sig =>
                let msg := encMSKEWireMsg ⟨shY, sig⟩
                (encMSKERespondReply ⟨msg, true⟩,
                  { s with
                    b1Fin := true, b1Recv := req, b1Sent := msg,
                    b1Key := F.smul (d, y, w1.share),
                    b1CorruptAtAccept := s.corruptA || s.corruptB })
        else PMF.pure (encMSKERespondReply ⟨[], false⟩, s)
    | .sendStage1Finish =>
      if !s.a1Init || s.a1Fin then PMF.pure (encBool false, s)
      else
        let w0B := decMSKEWireMsg.decode s.a0Recv
        let w1 := decMSKEWireMsg.decode s.a1Sent
        let w2 := decMSKEWireMsg.decode req
        let payloadB :=
          encMSKEAuthPayload ⟨.stage1Respond, pkA, pkB, w0B.share, w1.share, w2.share⟩
        if encMSKEWireMsg w2 == req && S.verify pkB payloadB w2.sig then
          let b0B := (decMSKEWireMsg.decode s.b0Sent).share
          let b1A := (decMSKEWireMsg.decode s.b1Recv).share
          let b1B := (decMSKEWireMsg.decode s.b1Sent).share
          if !s.corruptB &&
              (!s.b1Fin || w0B.share != b0B || w1.share != b1A || w2.share != b1B) then
            PMF.pure (encBool false, s)
          else
            PMF.pure (encBool true,
              { s with
                a1Fin := true, a1Recv := req,
                a1Key := F.smul (d, ofBits s.a1Eph, w2.share),
                a1CorruptAtAccept := s.corruptA || s.corruptB })
        else PMF.pure (encBool false, s)
    | .revealStage =>
      let sq := decMSKEStageQuery.decode req
      if sq.stage == 0 then
        if sq.role == .left then
          if s.a0Fin then PMF.pure (s.a0Key, { s with revA0 := true }) else PMF.pure ([], s)
        else
          if s.b0Fin then PMF.pure (s.b0Key, { s with revB0 := true }) else PMF.pure ([], s)
      else
        if sq.role == .left then
          if s.a1Fin then PMF.pure (s.a1Key, { s with revA1 := true }) else PMF.pure ([], s)
        else
          if s.b1Fin then PMF.pure (s.b1Key, { s with revB1 := true }) else PMF.pure ([], s)
    | .corrupt =>
      if decRole.decode req == .left then PMF.pure (skA, { s with corruptA := true })
      else PMF.pure (skB, { s with corruptB := true })
    | .testStage =>
      if s.tested then PMF.pure ([], s)
      else
        let sq := decMSKEStageQuery.decode req
        let ready :=
          if sq.stage == 0 then (if sq.role == .left then s.a0Fin else s.b0Fin)
          else (if sq.role == .left then s.a1Fin else s.b1Fin)
        let realKey :=
          if sq.stage == 0 then (if sq.role == .left then s.a0Key else s.b0Key)
          else (if sq.role == .left then s.a1Key else s.b1Key)
        if ready then
          let s' := { s with tested := true, testRole := sq.role, testStage := sq.stage }
          match dK with
          | some law => law.map fun k => (encSilentOption encBits (some k), s')
          | none => PMF.pure (encSilentOption encBits (some realKey), s')
        else PMF.pure ([], s)

/-- `mskePreChallenger` with honest `sampleExp` exponent draws coincides with
`simMSKEChallenger ... true true`. -/
theorem mskePreChallenger_eq_sim (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (stage : Fin 2)
    (dK : Option (PMF (List Bool))) :
    mskePreChallenger F S n d pkA skA pkB skB stage
        (ProbComp.eval (F.sampleExp n d)) (ProbComp.eval (F.sampleExp n d)) dK =
      simMSKEChallenger F S n d pkA skA pkB skB true true dK := by
  funext ⟨op, req⟩ s
  cases op <;> simp only [mskePreChallenger, simMSKEChallenger, ite_self, Bool.true_and]
  cases dK <;> rfl

/-- Presamples the initiator ephemeral exponent for target `stage` in `mskePreChallenger`. -/
theorem mskePreChallenger_presample_x (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (stage : Fin 2)
    (dX dY : PMF ℕ) (dK : Option (PMF (List Bool)))
    (prog : ProbOracleComp (fun _ : MSKEOp × List Bool => List Bool) Bool) :
    ProbOracleComp.runWith (mskePreChallenger F S n d pkA skA pkB skB stage dX dY dK) prog {} =
      dX.bind fun x => ProbOracleComp.runWith
        (mskePreChallenger F S n d pkA skA pkB skB stage (PMF.pure x) dY dK) prog {} := by
  let h (dR : PMF ℕ) := mskePreChallenger F S n d pkA skA pkB skB stage dR dY dK
  let done (s : MSKEState) : Prop := (if stage == 0 then s.a0Init else s.a1Init) = true
  have hFin : stage = 0 ∨ stage = 1 := by fin_cases stage <;> simp
  have hdone_eq : ∀ d₁ d₂ q s, done s → h d₁ q s = h d₂ q s := by
    intro d₁ d₂ ⟨op, req⟩ s hs
    rcases hFin with rfl | rfl
    · simp only [done, beq_self_eq_true, ↓reduceIte] at hs
      cases op <;> simp [h, mskePreChallenger, hs]
    · simp only [done, show ((1 : Fin 2) == 0) = false from rfl,
        Bool.false_eq_true, ↓reduceIte] at hs
      cases op <;> simp [h, mskePreChallenger, hs]
  have hpres : ∀ dR q s, done s → ∀ a s', (a, s') ∈ (h dR q s).support → done s' := by
    intro dR ⟨op, req⟩ s hs a s' hm
    rcases hFin with rfl | rfl <;>
      simp only [done, beq_self_eq_true, show ((1 : Fin 2) == 0) = false from rfl,
        Bool.false_eq_true, ↓reduceIte] at hs ⊢
    all_goals
      cases op <;> simp only [h, mskePreChallenger] at hm
      all_goals cases dK
      all_goals try split_ifs at hm
      all_goals
        first
        | (rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩; exact hs)
        | (rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨_, _, heq⟩; cases heq; exact hs)
        | (rw [PMF.mem_support_bind_iff] at hm; rcases hm with ⟨_, _, hm⟩
           rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨_, _, heq⟩; cases heq
           first | rfl | exact hs)
  have hstep : ∀ q s, ¬ done s →
      ((∀ d₁ d₂, h d₁ q s = h d₂ q s) ∧ ∀ a s', (a, s') ∈ (h dX q s).support → ¬ done s') ∨
      (h dX q s = dX.bind (fun x => h (PMF.pure x) q s) ∧
        ∀ x a s', (a, s') ∈ (h (PMF.pure x) q s).support → done s') := by
    intro ⟨op, req⟩ s hs
    rcases hFin with rfl | rfl <;> dsimp only [done] at hs ⊢
    · cases op with
      | sendStage0Init =>
        have hf : s.a0Init = false := Bool.eq_false_iff.mpr hs
        refine Or.inr ⟨by simp [h, mskePreChallenger, hf], fun x a s' hm => ?_⟩
        simp only [h, mskePreChallenger, hf, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true,
          PMF.pure_bind, PMF.mem_support_map_iff] at hm
        rcases hm with ⟨_, _, heq⟩; cases heq; rfl
      | _ =>
        refine Or.inl ⟨fun _ _ => by simp [h, mskePreChallenger], fun a s' hm => ?_⟩
        simp only [h, mskePreChallenger] at hm
        try split_ifs at hm
        all_goals
          first
          | (rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩; exact hs)
          | (rw [PMF.mem_support_bind_iff] at hm; rcases hm with ⟨_, _, hm⟩
             rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨_, _, heq⟩; cases heq; exact hs)
          | (cases dK with
             | none =>
               rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩; exact hs
             | some law =>
               rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨_, _, heq⟩; cases heq; exact hs)
    · cases op with
      | sendStage1Init =>
        have hf : s.a1Init = false := Bool.eq_false_iff.mpr hs
        by_cases ha0 : s.a0Fin = true
        · refine Or.inr ⟨by simp [h, mskePreChallenger, hf, ha0], fun x a s' hm => ?_⟩
          simp only [h, mskePreChallenger, hf, ha0, Bool.not_true, Bool.false_or, beq_self_eq_true,
            ↓reduceIte, Bool.false_eq_true, PMF.pure_bind, PMF.mem_support_map_iff] at hm
          rcases hm with ⟨_, _, heq⟩; cases heq; rfl
        · have ha0f : s.a0Fin = false := Bool.eq_false_iff.mpr ha0
          refine Or.inl ⟨fun _ _ => by simp [h, mskePreChallenger, ha0f], fun a s' hm => ?_⟩
          simp only [h, mskePreChallenger, ha0f, Bool.not_false, Bool.true_or, ↓reduceIte,
            PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩; exact hs
      | _ =>
        refine Or.inl ⟨fun _ _ => by simp [h, mskePreChallenger], fun a s' hm => ?_⟩
        simp only [h, mskePreChallenger] at hm
        try split_ifs at hm
        all_goals
          first
          | (rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩; exact hs)
          | (rw [PMF.mem_support_bind_iff] at hm; rcases hm with ⟨_, _, hm⟩
             rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨_, _, heq⟩; cases heq; exact hs)
          | (cases dK with
             | none =>
               rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩; exact hs
             | some law =>
               rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨_, _, heq⟩; cases heq; exact hs)
  exact runWith_presample_once h dX done hdone_eq hpres hstep prog {}
    (by rcases hFin with rfl | rfl <;> decide)

/-- Presamples the responder ephemeral exponent for target `stage` in `mskePreChallenger`. -/
theorem mskePreChallenger_presample_y (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (stage : Fin 2)
    (dX dY : PMF ℕ) (dK : Option (PMF (List Bool)))
    (prog : ProbOracleComp (fun _ : MSKEOp × List Bool => List Bool) Bool) :
    ProbOracleComp.runWith (mskePreChallenger F S n d pkA skA pkB skB stage dX dY dK) prog {} =
      dY.bind fun y => ProbOracleComp.runWith
        (mskePreChallenger F S n d pkA skA pkB skB stage dX (PMF.pure y) dK) prog {} := by
  let h (dR : PMF ℕ) := mskePreChallenger F S n d pkA skA pkB skB stage dX dR dK
  let done (s : MSKEState) : Prop := (if stage == 0 then s.b0Fin else s.b1Fin) = true
  have hFin : stage = 0 ∨ stage = 1 := by fin_cases stage <;> simp
  have hdone_eq : ∀ d₁ d₂ q s, done s → h d₁ q s = h d₂ q s := by
    intro d₁ d₂ ⟨op, req⟩ s hs
    rcases hFin with rfl | rfl
    · simp only [done, beq_self_eq_true, ↓reduceIte] at hs
      cases op <;> simp [h, mskePreChallenger, hs]
    · simp only [done, show ((1 : Fin 2) == 0) = false from rfl,
        Bool.false_eq_true, ↓reduceIte] at hs
      cases op <;> simp [h, mskePreChallenger, hs]
  have hpres : ∀ dR q s, done s → ∀ a s', (a, s') ∈ (h dR q s).support → done s' := by
    intro dR ⟨op, req⟩ s hs a s' hm
    rcases hFin with rfl | rfl <;>
      simp only [done, beq_self_eq_true, show ((1 : Fin 2) == 0) = false from rfl,
        Bool.false_eq_true, ↓reduceIte] at hs ⊢
    all_goals
      cases op <;> simp only [h, mskePreChallenger] at hm
      all_goals cases dK
      all_goals try split_ifs at hm
      all_goals
        first
        | (rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩; exact hs)
        | (rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨_, _, heq⟩; cases heq; exact hs)
        | (rw [PMF.mem_support_bind_iff] at hm; rcases hm with ⟨_, _, hm⟩
           rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨_, _, heq⟩; cases heq
           first | rfl | exact hs)
  have hstep : ∀ q s, ¬ done s →
      ((∀ d₁ d₂, h d₁ q s = h d₂ q s) ∧ ∀ a s', (a, s') ∈ (h dY q s).support → ¬ done s') ∨
      (h dY q s = dY.bind (fun y => h (PMF.pure y) q s) ∧
        ∀ y a s', (a, s') ∈ (h (PMF.pure y) q s).support → done s') := by
    intro ⟨op, req⟩ s hs
    rcases hFin with rfl | rfl <;> dsimp only [done] at hs ⊢
    · cases op with
      | sendStage0Respond =>
        have hf : s.b0Fin = false := Bool.eq_false_iff.mpr hs
        let w := decMSKEWireMsg.decode req
        let payA := encMSKEAuthPayload ⟨.stage0Init, pkA, pkB, [], w.share, []⟩
        by_cases hv : (encMSKEWireMsg w == req && S.verify pkA payA w.sig) = true
        · by_cases hfg : (!s.corruptA && (!s.a0Init ||
              w.share != (decMSKEWireMsg.decode s.a0Sent).share)) = true
          · refine Or.inl ⟨fun _ _ => by simp [h, mskePreChallenger, hf, w, hfg],
              fun a s' hm => ?_⟩
            simp only [h, mskePreChallenger, hf, w, payA, hv, hfg, ↓reduceIte, Bool.false_eq_true,
              PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
            rcases hm with ⟨_, rfl⟩; exact hs
          · refine Or.inr ⟨by
              simp only [h, mskePreChallenger, hf, w, payA, hv, ite_eq_right hfg,
                beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, PMF.pure_bind],
              fun y a s' hm => ?_⟩
            simp only [h, mskePreChallenger, hf, w, payA, hv, ite_eq_right hfg, beq_self_eq_true,
              ↓reduceIte, Bool.false_eq_true, PMF.pure_bind, PMF.mem_support_map_iff] at hm
            rcases hm with ⟨_, _, heq⟩; cases heq; rfl
        · refine Or.inl ⟨fun _ _ => by
            simp only [h, mskePreChallenger, hf, w, payA, ite_eq_right hv, Bool.false_eq_true,
              ↓reduceIte], fun a s' hm => ?_⟩
          simp only [h, mskePreChallenger, hf, w, payA, ite_eq_right hv, Bool.false_eq_true,
            ↓reduceIte, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩; exact hs
      | _ =>
        refine Or.inl ⟨fun _ _ => by simp [h, mskePreChallenger], fun a s' hm => ?_⟩
        simp only [h, mskePreChallenger] at hm
        try split_ifs at hm
        all_goals
          first
          | (rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩; exact hs)
          | (rw [PMF.mem_support_bind_iff] at hm; rcases hm with ⟨_, _, hm⟩
             rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨_, _, heq⟩; cases heq; exact hs)
          | (cases dK with
             | none =>
               rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩; exact hs
             | some law =>
               rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨_, _, heq⟩; cases heq; exact hs)
    · cases op with
      | sendStage1Respond =>
        have hf : s.b1Fin = false := Bool.eq_false_iff.mpr hs
        by_cases hb0 : s.b0Fin = true
        · let w0A := decMSKEWireMsg.decode s.b0Recv
          let w1 := decMSKEWireMsg.decode req
          let payA := encMSKEAuthPayload ⟨.stage1Init, pkA, pkB, w0A.share, w1.share, []⟩
          by_cases hv : (encMSKEWireMsg w1 == req && S.verify pkA payA w1.sig) = true
          · by_cases hfg : (!s.corruptA && (!s.a1Init ||
                w0A.share != (decMSKEWireMsg.decode s.a0Sent).share ||
                w1.share != (decMSKEWireMsg.decode s.a1Sent).share)) = true
            · refine Or.inl ⟨fun _ _ => by
                simp only [h, mskePreChallenger, hb0, hf, Bool.not_true, Bool.false_or, w0A, w1,
                  payA, hv, hfg, ↓reduceIte, Bool.false_eq_true], fun a s' hm => ?_⟩
              simp only [h, mskePreChallenger, hb0, hf, Bool.not_true, Bool.false_or, w0A, w1,
                payA, hv, hfg, ↓reduceIte, Bool.false_eq_true, PMF.mem_support_pure_iff,
                Prod.mk.injEq] at hm
              rcases hm with ⟨_, rfl⟩; exact hs
            · refine Or.inr ⟨by
                simp only [h, mskePreChallenger, hb0, hf, Bool.not_true, Bool.false_or, w0A, w1,
                  payA, hv, ite_eq_right hfg, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true,
                  PMF.pure_bind], fun y a s' hm => ?_⟩
              simp only [h, mskePreChallenger, hb0, hf, Bool.not_true, Bool.false_or, w0A, w1,
                payA, hv, ite_eq_right hfg, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true,
                PMF.pure_bind, PMF.mem_support_map_iff] at hm
              rcases hm with ⟨_, _, heq⟩; cases heq; rfl
          · refine Or.inl ⟨fun _ _ => by
              simp only [h, mskePreChallenger, hb0, hf, Bool.not_true, Bool.false_or, w0A, w1,
                payA, ite_eq_right hv, Bool.false_eq_true, ↓reduceIte], fun a s' hm => ?_⟩
            simp only [h, mskePreChallenger, hb0, hf, Bool.not_true, Bool.false_or, w0A, w1,
              payA, ite_eq_right hv, Bool.false_eq_true, ↓reduceIte, PMF.mem_support_pure_iff,
              Prod.mk.injEq] at hm
            rcases hm with ⟨_, rfl⟩; exact hs
        · have hb0f : s.b0Fin = false := Bool.eq_false_iff.mpr hb0
          refine Or.inl ⟨fun _ _ => by simp [h, mskePreChallenger, hb0f], fun a s' hm => ?_⟩
          simp only [h, mskePreChallenger, hb0f, Bool.not_false, Bool.true_or, ↓reduceIte,
            PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩; exact hs
      | _ =>
        refine Or.inl ⟨fun _ _ => by simp [h, mskePreChallenger], fun a s' hm => ?_⟩
        simp only [h, mskePreChallenger] at hm
        try split_ifs at hm
        all_goals
          first
          | (rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩; exact hs)
          | (rw [PMF.mem_support_bind_iff] at hm; rcases hm with ⟨_, _, hm⟩
             rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨_, _, heq⟩; cases heq; exact hs)
          | (cases dK with
             | none =>
               rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩; exact hs
             | some law =>
               rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨_, _, heq⟩; cases heq; exact hs)
  exact runWith_presample_once h dY done hdone_eq hpres hstep prog {}
    (by rcases hFin with rfl | rfl <;> decide)

/-- Presamples the ideal test key drawn by `testStage` in `mskePreChallenger`. -/
theorem mskePreChallenger_presample_k (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (stage : Fin 2)
    (dX dY : PMF ℕ) (dU : PMF (ZMod (F.order d)))
    (prog : ProbOracleComp (fun _ : MSKEOp × List Bool => List Bool) Bool) :
    ProbOracleComp.runWith
        (mskePreChallenger F S n d pkA skA pkB skB stage dX dY
          (some (dU.map fun γ => F.encode d (γ • F.generator d)))) prog {} =
      dU.bind fun γ => ProbOracleComp.runWith
        (mskePreChallenger F S n d pkA skA pkB skB stage dX dY
          (some (PMF.pure (F.encode d (γ • F.generator d))))) prog {} := by
  let h (dC : PMF (ZMod (F.order d))) :=
    mskePreChallenger F S n d pkA skA pkB skB stage dX dY
      (some (dC.map fun γ => F.encode d (γ • F.generator d)))
  have hdone_eq : ∀ d₁ d₂ q s, s.tested = true → h d₁ q s = h d₂ q s := by
    intro d₁ d₂ ⟨op, req⟩ s ht; cases op <;> simp [h, mskePreChallenger, ht]
  have hpres : ∀ dC q s, s.tested = true →
      ∀ a s', (a, s') ∈ (h dC q s).support → s'.tested = true := by
    intro dC ⟨op, req⟩ s ht a s' hm
    cases op <;> simp only [h, mskePreChallenger, ht, ↓reduceIte] at hm
    all_goals try split_ifs at hm
    all_goals
      first
      | (rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩;
          first | rfl | exact ht)
      | (rw [PMF.mem_support_bind_iff] at hm; rcases hm with ⟨_, _, hm⟩
         rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨_, _, heq⟩; cases heq; rfl)
  have hstep : ∀ q s, ¬ s.tested = true →
      ((∀ d₁ d₂, h d₁ q s = h d₂ q s) ∧ ∀ a s', (a, s') ∈ (h dU q s).support → ¬ s'.tested = true) ∨
      (h dU q s = dU.bind (fun γ => h (PMF.pure γ) q s) ∧
        ∀ γ a s', (a, s') ∈ (h (PMF.pure γ) q s).support → s'.tested = true) := by
    intro ⟨op, req⟩ s ht
    cases op with
    | testStage =>
      have htf : s.tested = false := Bool.eq_false_iff.mpr ht
      by_cases hdy : (if (decMSKEStageQuery.decode req).stage == 0 then
          if (decMSKEStageQuery.decode req).role == .left then s.a0Fin else s.b0Fin
          else if (decMSKEStageQuery.decode req).role == .left then s.a1Fin else s.b1Fin) = true
      · refine Or.inr ⟨?_, fun γ a s' hm => ?_⟩
        · simp only [h, mskePreChallenger, htf, Bool.false_eq_true, ↓reduceIte, hdy,
            PMF.pure_map, PMF.map_comp, Function.comp_def]; rfl
        · simp only [h, mskePreChallenger, htf, Bool.false_eq_true, ↓reduceIte, hdy,
            PMF.pure_map, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩; rfl
      · refine Or.inl ⟨fun _ _ => by
          simp only [h, mskePreChallenger, htf, Bool.false_eq_true, ↓reduceIte, ite_eq_right hdy],
          fun a s' hm => ?_⟩
        simp only [h, mskePreChallenger, htf, Bool.false_eq_true, ↓reduceIte, ite_eq_right hdy,
          PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩; exact ht
    | _ =>
      refine Or.inl ⟨fun _ _ => rfl, fun a s' hm => ?_⟩
      simp only [h, mskePreChallenger] at hm
      try split_ifs at hm
      all_goals
        first
        | (rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩; exact ht)
        | (rw [PMF.mem_support_bind_iff] at hm; rcases hm with ⟨_, _, hm⟩
           rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨_, _, heq⟩; cases heq; exact ht)
  simpa only [h, PMF.pure_map] using
    runWith_presample_once h dU (fun s => s.tested = true) hdone_eq hpres hstep prog {} (by decide)

/-! ### Exact per-stage relational DDH coupling -/

/-- Structural MSKE state invariant preserved by `mskePreChallenger`: tested sessions have
finished, and uncorrupted initiator finishes imply the responder finished in that stage. -/
@[expose] def mskeStructInv (s : MSKEState) : Prop :=
  (s.tested = true →
    (if s.testStage == 0 then (if s.testRole == .left then s.a0Fin else s.b0Fin)
     else (if s.testRole == .left then s.a1Fin else s.b1Fin)) = true) ∧
  (s.a0Fin = true → s.a0CorruptAtAccept = false → s.b0Fin = true) ∧
  (s.a1Fin = true → s.a1CorruptAtAccept = false → s.b1Fin = true)

/-- Dead-state predicate on the presampled MSKE challenger for target `stage`: once satisfied,
the stage-restricted test output is guaranteed `false`. -/
@[expose] def mskeDDHDead1 (stage : Fin 2) (s : MSKEState) : Prop :=
  mskeStructInv s ∧
  ((s.tested = true ∧ (s.testStage ≠ stage ∨ mskeFreshBool s = false)) ∨
   (if stage == 0 then
      s.revA0 = true ∨ s.revB0 = true ∨
      (s.b0Fin = true ∧ s.b0CorruptAtAccept = true) ∨
      (s.a0Fin = true ∧ s.a0CorruptAtAccept = true)
    else
      s.revA1 = true ∨ s.revB1 = true ∨
      (s.b1Fin = true ∧ s.b1CorruptAtAccept = true) ∨
      (s.a1Fin = true ∧ s.a1CorruptAtAccept = true)))

/-- Relational invariant coupling the presampled MSKE challenger with `mskeDDHHandler` for
target `stage` and fixed exponents `x, y`. -/
@[expose] def mskeDDHRel (F : PrimeOrderGroupFamily) (d : F.Desc) (stage : Fin 2)
    (x y : ℕ) (s : MSKEState) (ds : MSKEDDHSimState) : Prop :=
  let α : ZMod (F.order d) := (x : ZMod (F.order d))
  let β : ZMod (F.order d) := (y : ZMod (F.order d))
  let uWord := F.encode d (α • F.generator d)
  let vWord := F.encode d (β • F.generator d)
  let abWord := F.encode d ((α * β) • F.generator d)
  ds.aborted = false ∧ mskeStructInv s ∧
  s.a0Init = ds.st.a0Init ∧ s.a0Fin = ds.st.a0Fin ∧ s.a0Sent = ds.st.a0Sent ∧
  s.a0Recv = ds.st.a0Recv ∧ s.a0CorruptAtAccept = ds.st.a0CorruptAtAccept ∧
  s.b0Fin = ds.st.b0Fin ∧ s.b0Recv = ds.st.b0Recv ∧ s.b0Sent = ds.st.b0Sent ∧
  s.b0CorruptAtAccept = ds.st.b0CorruptAtAccept ∧
  s.a1Init = ds.st.a1Init ∧ s.a1Fin = ds.st.a1Fin ∧ s.a1Sent = ds.st.a1Sent ∧
  s.a1Recv = ds.st.a1Recv ∧ s.a1CorruptAtAccept = ds.st.a1CorruptAtAccept ∧
  s.b1Fin = ds.st.b1Fin ∧ s.b1Recv = ds.st.b1Recv ∧ s.b1Sent = ds.st.b1Sent ∧
  s.b1CorruptAtAccept = ds.st.b1CorruptAtAccept ∧
  s.revA0 = ds.st.revA0 ∧ s.revB0 = ds.st.revB0 ∧ s.revA1 = ds.st.revA1 ∧ s.revB1 = ds.st.revB1 ∧
  s.corruptA = ds.st.corruptA ∧ s.corruptB = ds.st.corruptB ∧
  s.tested = ds.st.tested ∧ s.testRole = ds.st.testRole ∧ s.testStage = ds.st.testStage ∧
  (if stage == 0 then
    s.a1Eph = ds.st.a1Eph ∧ s.a1Key = ds.st.a1Key ∧ s.b1Key = ds.st.b1Key ∧
    (s.a0Init = true → s.a0Eph = encNat x ∧ (decMSKEWireMsg.decode s.a0Sent).share = uWord) ∧
    (s.b0Fin = true → s.b0CorruptAtAccept = false ∧
      (decMSKEWireMsg.decode s.b0Recv).share = uWord ∧
      (decMSKEWireMsg.decode s.b0Sent).share = vWord ∧ s.b0Key = abWord) ∧
    (s.a0Fin = true → s.a0CorruptAtAccept = false → s.a0Key = abWord)
   else
    s.a0Eph = ds.st.a0Eph ∧ s.a0Key = ds.st.a0Key ∧ s.b0Key = ds.st.b0Key ∧
    (s.a1Init = true → s.a1Eph = encNat x ∧ (decMSKEWireMsg.decode s.a1Sent).share = uWord) ∧
    (s.b1Fin = true → s.b1CorruptAtAccept = false ∧
      (decMSKEWireMsg.decode s.b1Recv).share = uWord ∧
      (decMSKEWireMsg.decode s.b1Sent).share = vWord ∧ s.b1Key = abWord) ∧
    (s.a1Fin = true → s.a1CorruptAtAccept = false → s.a1Key = abWord))

/-- `mskeStructInv` is preserved across every step of `mskePreChallenger`. -/
theorem mskeStructInv_pres (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (stage : Fin 2)
    (dX dY : PMF ℕ) (dK : Option (PMF (List Bool))) (q : MSKEOp × List Bool) (s : MSKEState)
    (hinv : mskeStructInv s) (a : List Bool) (s' : MSKEState)
    (hm : (a, s') ∈ (mskePreChallenger F S n d pkA skA pkB skB stage dX dY dK q s).support) :
    mskeStructInv s' := by
  obtain ⟨hT, hA0, hA1⟩ := hinv
  rcases q with ⟨op, req⟩
  cases op with
  | getParams =>
    simp only [mskePreChallenger, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    rcases hm with ⟨_, rfl⟩; exact ⟨hT, hA0, hA1⟩
  | sendStage0Init =>
    simp only [mskePreChallenger] at hm
    by_cases h1 : s.a0Init = true
    · simp only [h1, ↓reduceIte, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩; exact ⟨hT, hA0, hA1⟩
    · simp only [ite_eq_right h1, PMF.mem_support_bind_iff] at hm
      rcases hm with ⟨_, _, hm⟩
      rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨_, _, heq⟩; cases heq
      exact ⟨hT, hA0, hA1⟩
  | sendStage0Respond =>
    simp only [mskePreChallenger] at hm
    by_cases h1 : s.b0Fin = true
    · simp only [h1, ↓reduceIte, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩; exact ⟨hT, hA0, hA1⟩
    · simp only [ite_eq_right h1] at hm
      by_cases h2 : (encMSKEWireMsg (decMSKEWireMsg.decode req) == req &&
          S.verify pkA (encMSKEAuthPayload ⟨.stage0Init, pkA, pkB, [],
            (decMSKEWireMsg.decode req).share, []⟩) (decMSKEWireMsg.decode req).sig) = true
      · simp only [h2, ↓reduceIte] at hm
        by_cases h3 : (!s.corruptA && (!s.a0Init ||
            (decMSKEWireMsg.decode req).share != (decMSKEWireMsg.decode s.a0Sent).share)) = true
        · simp only [h3, ↓reduceIte, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩; exact ⟨hT, hA0, hA1⟩
        · simp only [ite_eq_right h3, PMF.mem_support_bind_iff] at hm
          rcases hm with ⟨_, _, hm⟩
          rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨_, _, heq⟩; cases heq
          refine ⟨fun ht => ?_, fun _ _ => rfl, hA1⟩
          have h := hT ht; split_ifs at h ⊢ <;> first | rfl | exact h
      · simp only [ite_eq_right h2, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩; exact ⟨hT, hA0, hA1⟩
  | sendStage0Finish =>
    simp only [mskePreChallenger] at hm
    split_ifs at hm with h1 h2 h3
    · rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩
      exact ⟨hT, hA0, hA1⟩
    · rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩
      exact ⟨hT, hA0, hA1⟩
    · rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩
      refine ⟨fun ht => ?_, fun _ hnc => ?_, hA1⟩
      · have h := hT ht; split_ifs at h ⊢ <;> first | rfl | exact h
      · have hcB : s.corruptB = false := by
          cases hc1 : s.corruptA <;> cases hc2 : s.corruptB <;> simp_all
        cases hb0 : s.b0Fin
        · simp [hcB, hb0] at h3
        · rfl
    · rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩
      exact ⟨hT, hA0, hA1⟩
  | sendStage1Init =>
    simp only [mskePreChallenger] at hm
    by_cases h1 : (!s.a0Fin || s.a1Init) = true
    · simp only [h1, ↓reduceIte, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩; exact ⟨hT, hA0, hA1⟩
    · simp only [ite_eq_right h1, PMF.mem_support_bind_iff] at hm
      rcases hm with ⟨_, _, hm⟩
      rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨_, _, heq⟩; cases heq
      exact ⟨hT, hA0, hA1⟩
  | sendStage1Respond =>
    simp only [mskePreChallenger] at hm
    by_cases h1 : (!s.b0Fin || s.b1Fin) = true
    · simp only [h1, ↓reduceIte, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩; exact ⟨hT, hA0, hA1⟩
    · simp only [ite_eq_right h1] at hm
      by_cases h2 : (encMSKEWireMsg (decMSKEWireMsg.decode req) == req &&
          S.verify pkA (encMSKEAuthPayload ⟨.stage1Init, pkA, pkB,
            (decMSKEWireMsg.decode s.b0Recv).share,
            (decMSKEWireMsg.decode req).share, []⟩) (decMSKEWireMsg.decode req).sig) = true
      · simp only [h2, ↓reduceIte] at hm
        by_cases h3 : (!s.corruptA && (!s.a1Init ||
            (decMSKEWireMsg.decode s.b0Recv).share != (decMSKEWireMsg.decode s.a0Sent).share ||
            (decMSKEWireMsg.decode req).share != (decMSKEWireMsg.decode s.a1Sent).share)) = true
        · simp only [h3, ↓reduceIte, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩; exact ⟨hT, hA0, hA1⟩
        · simp only [ite_eq_right h3, PMF.mem_support_bind_iff] at hm
          rcases hm with ⟨_, _, hm⟩
          rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨_, _, heq⟩; cases heq
          refine ⟨fun ht => ?_, hA0, fun _ _ => rfl⟩
          have h := hT ht; split_ifs at h ⊢ <;> first | rfl | exact h
      · simp only [ite_eq_right h2, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩; exact ⟨hT, hA0, hA1⟩
  | sendStage1Finish =>
    simp only [mskePreChallenger] at hm
    split_ifs at hm with h1 h2 h3
    · rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩
      exact ⟨hT, hA0, hA1⟩
    · rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩
      exact ⟨hT, hA0, hA1⟩
    · rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩
      refine ⟨fun ht => ?_, hA0, fun _ hnc => ?_⟩
      · have h := hT ht; split_ifs at h ⊢ <;> first | rfl | exact h
      · have hcB : s.corruptB = false := by
          cases hc1 : s.corruptA <;> cases hc2 : s.corruptB <;> simp_all
        cases hb1 : s.b1Fin
        · simp [hcB, hb1] at h3
        · rfl
    · rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩
      exact ⟨hT, hA0, hA1⟩
  | revealStage =>
    simp only [mskePreChallenger] at hm
    split_ifs at hm <;>
      (rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩
       exact ⟨hT, hA0, hA1⟩)
  | corrupt =>
    simp only [mskePreChallenger] at hm
    split_ifs at hm <;>
      (rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩
       exact ⟨hT, hA0, hA1⟩)
  | testStage =>
    simp only [mskePreChallenger] at hm
    by_cases h1 : s.tested = true
    · simp only [h1, ↓reduceIte, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩; exact ⟨hT, hA0, hA1⟩
    · simp only [ite_eq_right h1] at hm
      let sq := decMSKEStageQuery.decode req
      by_cases h2 : (if sq.stage == 0 then
          if sq.role == .left then s.a0Fin else s.b0Fin
          else if sq.role == .left then s.a1Fin else s.b1Fin) = true
      · simp only [sq, h2, ↓reduceIte] at hm
        cases dK with
        | none =>
          rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩
          exact ⟨fun _ => h2, hA0, hA1⟩
        | some law =>
          rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨_, _, heq⟩; cases heq
          exact ⟨fun _ => h2, hA0, hA1⟩
      · simp only [sq, ite_eq_right h2, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        rcases hm with ⟨_, rfl⟩; exact ⟨hT, hA0, hA1⟩

/-- `mskeDDHDead1 stage` is monotone across every step of `mskePreChallenger`. -/
theorem mskeDDH_dead1_mono (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (stage : Fin 2)
    (dX dY : PMF ℕ) (dK : Option (PMF (List Bool))) :
    ∀ q s, mskeDDHDead1 stage s → ∀ a s',
      (a, s') ∈ (mskePreChallenger F S n d pkA skA pkB skB stage dX dY dK q s).support →
      mskeDDHDead1 stage s' := by
  intro ⟨op, req⟩ s ⟨hinv, hdead⟩ a s' hm
  refine ⟨mskeStructInv_pres F S n d pkA skA pkB skB stage dX dY dK (op, req) s hinv a s' hm, ?_⟩
  have hPres (hMono :
      (s.tested = true → s'.tested = true ∧ s'.testRole = s.testRole ∧ s'.testStage = s.testStage) ∧
      (s.a0Fin = true → s'.a0Fin = true ∧ s'.a0CorruptAtAccept = s.a0CorruptAtAccept) ∧
      (s.b0Fin = true → s'.b0Fin = true ∧ s'.b0CorruptAtAccept = s.b0CorruptAtAccept) ∧
      (s.a1Fin = true → s'.a1Fin = true ∧ s'.a1CorruptAtAccept = s.a1CorruptAtAccept) ∧
      (s.b1Fin = true → s'.b1Fin = true ∧ s'.b1CorruptAtAccept = s.b1CorruptAtAccept) ∧
      (s.revA0 = true → s'.revA0 = true) ∧ (s.revB0 = true → s'.revB0 = true) ∧
      (s.revA1 = true → s'.revA1 = true) ∧ (s.revB1 = true → s'.revB1 = true)) :
      (s'.tested = true ∧ (s'.testStage ≠ stage ∨ mskeFreshBool s' = false)) ∨
      (if stage == 0 then
        s'.revA0 = true ∨ s'.revB0 = true ∨
        (s'.b0Fin = true ∧ s'.b0CorruptAtAccept = true) ∨
        (s'.a0Fin = true ∧ s'.a0CorruptAtAccept = true)
       else
        s'.revA1 = true ∨ s'.revB1 = true ∨
        (s'.b1Fin = true ∧ s'.b1CorruptAtAccept = true) ∨
        (s'.a1Fin = true ∧ s'.a1CorruptAtAccept = true)) := by
    obtain ⟨hmT, hmA0, hmB0, hmA1, hmB1, hmRA0, hmRB0, hmRA1, hmRB1⟩ := hMono
    rcases hdead with ⟨ht, hne | hnf⟩ | hst
    · obtain ⟨ht', _, hts'⟩ := hmT ht
      exact Or.inl ⟨ht', Or.inl (hts' ▸ hne)⟩
    · obtain ⟨ht', htr', hts'⟩ := hmT ht
      refine Or.inl ⟨ht', Or.inr ?_⟩
      have hR := hinv.1 ht
      simp only [mskeFreshBool, htr', hts'] at hnf ⊢
      cases hs0 : s.testStage == 0 <;> cases hr : s.testRole == .left <;>
        simp only [hs0, hr, Bool.false_eq_true, ↓reduceIte] at hR hnf ⊢
      · simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false'] at hnf ⊢
        rcases hnf with ((h | (⟨h1, h2⟩ | ⟨h1, h2⟩)) | h) | h
        · exact absurd h (by simp [hR])
        · obtain ⟨h1', h2'⟩ := hmA1 h1
          exact Or.inl (Or.inl (Or.inr (Or.inl ⟨h1', h2'.trans h2⟩)))
        · obtain ⟨h1', h2'⟩ := hmB1 h1
          exact Or.inl (Or.inl (Or.inr (Or.inr ⟨h1', h2'.trans h2⟩)))
        · exact Or.inl (Or.inr (hmRA1 h))
        · exact Or.inr (hmRB1 h)
      · simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false'] at hnf ⊢
        rcases hnf with ((h | (⟨h1, h2⟩ | ⟨h1, h2⟩)) | h) | h
        · exact absurd h (by simp [hR])
        · obtain ⟨h1', h2'⟩ := hmA1 h1
          exact Or.inl (Or.inl (Or.inr (Or.inl ⟨h1', h2'.trans h2⟩)))
        · obtain ⟨h1', h2'⟩ := hmB1 h1
          exact Or.inl (Or.inl (Or.inr (Or.inr ⟨h1', h2'.trans h2⟩)))
        · exact Or.inl (Or.inr (hmRA1 h))
        · exact Or.inr (hmRB1 h)
      · simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false'] at hnf ⊢
        rcases hnf with ((h | (⟨h1, h2⟩ | ⟨h1, h2⟩)) | h) | h
        · exact absurd h (by simp [hR])
        · obtain ⟨h1', h2'⟩ := hmA0 h1
          exact Or.inl (Or.inl (Or.inr (Or.inl ⟨h1', h2'.trans h2⟩)))
        · obtain ⟨h1', h2'⟩ := hmB0 h1
          exact Or.inl (Or.inl (Or.inr (Or.inr ⟨h1', h2'.trans h2⟩)))
        · exact Or.inl (Or.inr (hmRA0 h))
        · exact Or.inr (hmRB0 h)
      · simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false'] at hnf ⊢
        rcases hnf with ((h | (⟨h1, h2⟩ | ⟨h1, h2⟩)) | h) | h
        · exact absurd h (by simp [hR])
        · obtain ⟨h1', h2'⟩ := hmA0 h1
          exact Or.inl (Or.inl (Or.inr (Or.inl ⟨h1', h2'.trans h2⟩)))
        · obtain ⟨h1', h2'⟩ := hmB0 h1
          exact Or.inl (Or.inl (Or.inr (Or.inr ⟨h1', h2'.trans h2⟩)))
        · exact Or.inl (Or.inr (hmRA0 h))
        · exact Or.inr (hmRB0 h)
    · refine Or.inr ?_
      have hFin : stage = 0 ∨ stage = 1 := by fin_cases stage <;> simp
      rcases hFin with rfl | rfl
      · simp only [beq_self_eq_true, ↓reduceIte] at hst ⊢
        rcases hst with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (hmRA0 h)
        · exact Or.inr (Or.inl (hmRB0 h))
        · obtain ⟨h1', h2'⟩ := hmB0 h1; exact Or.inr (Or.inr (Or.inl ⟨h1', h2'.trans h2⟩))
        · obtain ⟨h1', h2'⟩ := hmA0 h1; exact Or.inr (Or.inr (Or.inr ⟨h1', h2'.trans h2⟩))
      · simp only [show ((1 : Fin 2) == 0) = false from rfl,
          Bool.false_eq_true, ↓reduceIte] at hst ⊢
        rcases hst with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (hmRA1 h)
        · exact Or.inr (Or.inl (hmRB1 h))
        · obtain ⟨h1', h2'⟩ := hmB1 h1; exact Or.inr (Or.inr (Or.inl ⟨h1', h2'.trans h2⟩))
        · obtain ⟨h1', h2'⟩ := hmA1 h1; exact Or.inr (Or.inr (Or.inr ⟨h1', h2'.trans h2⟩))
  refine hPres ?_
  have hSame (heq : s' = s) :
      (s.tested = true → s'.tested = true ∧ s'.testRole = s.testRole ∧ s'.testStage = s.testStage) ∧
      (s.a0Fin = true → s'.a0Fin = true ∧ s'.a0CorruptAtAccept = s.a0CorruptAtAccept) ∧
      (s.b0Fin = true → s'.b0Fin = true ∧ s'.b0CorruptAtAccept = s.b0CorruptAtAccept) ∧
      (s.a1Fin = true → s'.a1Fin = true ∧ s'.a1CorruptAtAccept = s.a1CorruptAtAccept) ∧
      (s.b1Fin = true → s'.b1Fin = true ∧ s'.b1CorruptAtAccept = s.b1CorruptAtAccept) ∧
      (s.revA0 = true → s'.revA0 = true) ∧ (s.revB0 = true → s'.revB0 = true) ∧
      (s.revA1 = true → s'.revA1 = true) ∧ (s.revB1 = true → s'.revB1 = true) := by
    subst heq
    exact ⟨fun ht => ⟨ht, rfl, rfl⟩, fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩,
      fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩, id, id, id, id⟩
  cases op <;> simp only [mskePreChallenger] at hm
  · rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; exact hSame hm.2
  · by_cases h1 : s.a0Init = true
    · simp only [h1, ↓reduceIte, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; exact hSame hm.2
    · simp only [ite_eq_right h1, PMF.mem_support_bind_iff] at hm; rcases hm with ⟨_, _, hm⟩
      rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨_, _, heq⟩; cases heq
      exact ⟨fun ht => ⟨ht, rfl, rfl⟩, fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩,
        fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩, id, id, id, id⟩
  · by_cases h1 : s.b0Fin = true
    · simp only [h1, ↓reduceIte, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; exact hSame hm.2
    · simp only [ite_eq_right h1] at hm
      by_cases h2 : (encMSKEWireMsg (decMSKEWireMsg.decode req) == req &&
          S.verify pkA (encMSKEAuthPayload ⟨.stage0Init, pkA, pkB, [],
            (decMSKEWireMsg.decode req).share, []⟩) (decMSKEWireMsg.decode req).sig) = true
      · simp only [h2, ↓reduceIte] at hm
        by_cases h3 : (!s.corruptA && (!s.a0Init ||
            (decMSKEWireMsg.decode req).share != (decMSKEWireMsg.decode s.a0Sent).share)) = true
        · simp only [h3, ↓reduceIte, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          exact hSame hm.2
        · simp only [ite_eq_right h3, PMF.mem_support_bind_iff] at hm; rcases hm with ⟨_, _, hm⟩
          rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨_, _, heq⟩; cases heq
          exact ⟨fun ht => ⟨ht, rfl, rfl⟩, fun h => ⟨h, rfl⟩, fun h => absurd h h1,
            fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩, id, id, id, id⟩
      · simp only [ite_eq_right h2, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; exact hSame hm.2
  · split_ifs at hm with h1
    · rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; exact hSame hm.2
    · rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; exact hSame hm.2
    · rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩
      have ha0f : ¬ s.a0Fin = true := by intro h; apply h1; simp [h]
      exact ⟨fun ht => ⟨ht, rfl, rfl⟩, fun h => absurd h ha0f, fun h => ⟨h, rfl⟩,
        fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩, id, id, id, id⟩
    · rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; exact hSame hm.2
  · by_cases h1 : (!s.a0Fin || s.a1Init) = true
    · simp only [h1, ↓reduceIte, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; exact hSame hm.2
    · simp only [ite_eq_right h1, PMF.mem_support_bind_iff] at hm; rcases hm with ⟨_, _, hm⟩
      rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨_, _, heq⟩; cases heq
      exact ⟨fun ht => ⟨ht, rfl, rfl⟩, fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩,
        fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩, id, id, id, id⟩
  · by_cases h1 : (!s.b0Fin || s.b1Fin) = true
    · simp only [h1, ↓reduceIte, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; exact hSame hm.2
    · have hb1f : ¬ s.b1Fin = true := by intro h; apply h1; simp [h]
      simp only [ite_eq_right h1] at hm
      by_cases h2 : (encMSKEWireMsg (decMSKEWireMsg.decode req) == req &&
          S.verify pkA (encMSKEAuthPayload ⟨.stage1Init, pkA, pkB,
            (decMSKEWireMsg.decode s.b0Recv).share,
            (decMSKEWireMsg.decode req).share, []⟩) (decMSKEWireMsg.decode req).sig) = true
      · simp only [h2, ↓reduceIte] at hm
        by_cases h3 : (!s.corruptA && (!s.a1Init ||
            (decMSKEWireMsg.decode s.b0Recv).share != (decMSKEWireMsg.decode s.a0Sent).share ||
            (decMSKEWireMsg.decode req).share != (decMSKEWireMsg.decode s.a1Sent).share)) = true
        · simp only [h3, ↓reduceIte, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          exact hSame hm.2
        · simp only [ite_eq_right h3, PMF.mem_support_bind_iff] at hm; rcases hm with ⟨_, _, hm⟩
          rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨_, _, heq⟩; cases heq
          exact ⟨fun ht => ⟨ht, rfl, rfl⟩, fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩,
            fun h => ⟨h, rfl⟩, fun h => absurd h hb1f, id, id, id, id⟩
      · simp only [ite_eq_right h2, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; exact hSame hm.2
  · split_ifs at hm with h1
    · rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; exact hSame hm.2
    · rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; exact hSame hm.2
    · rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩
      have ha1f : ¬ s.a1Fin = true := by intro h; apply h1; simp [h]
      exact ⟨fun ht => ⟨ht, rfl, rfl⟩, fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩,
        fun h => absurd h ha1f, fun h => ⟨h, rfl⟩, id, id, id, id⟩
    · rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; exact hSame hm.2
  · split_ifs at hm <;>
      (rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩
       exact ⟨fun ht => ⟨ht, rfl, rfl⟩, fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩,
         fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩,
         fun h => by first | rfl | exact h, fun h => by first | rfl | exact h,
         fun h => by first | rfl | exact h, fun h => by first | rfl | exact h⟩)
  · split_ifs at hm <;>
      (rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩
       exact ⟨fun ht => ⟨ht, rfl, rfl⟩, fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩,
         fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩, id, id, id, id⟩)
  · by_cases h1 : s.tested = true
    · simp only [h1, ↓reduceIte, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; exact hSame hm.2
    · simp only [ite_eq_right h1] at hm
      let sq := decMSKEStageQuery.decode req
      by_cases h2 : (if sq.stage == 0 then
          if sq.role == .left then s.a0Fin else s.b0Fin
          else if sq.role == .left then s.a1Fin else s.b1Fin) = true
      · simp only [sq, h2, ↓reduceIte] at hm
        cases dK with
        | none =>
          rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm; rcases hm with ⟨_, rfl⟩
          exact ⟨fun ht => absurd ht h1, fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩,
            fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩, id, id, id, id⟩
        | some law =>
          rw [PMF.mem_support_map_iff] at hm; rcases hm with ⟨_, _, heq⟩; cases heq
          exact ⟨fun ht => absurd ht h1, fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩,
            fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩, id, id, id, id⟩
      · simp only [sq, ite_eq_right h2, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        exact hSame hm.2


end Cslib.Crypto.Protocols.AKE
