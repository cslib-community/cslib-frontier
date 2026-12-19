/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AKE.MSKE.Defs
public import CslibFrontier.Crypto.Protocols.AKE.MSKE.DDH
public import CslibFrontier.Crypto.Protocols.AKE.MSKE.DDHPre
import CslibFrontier.Crypto.Protocols.AKE.BR93.Hop3State
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support

/-!
# Relational DDH coupling for `twoStageSignedDH`

Proves `mskePreChallenger_couple_ddh`, coupling the presampled no-forgery MSKE challenger
`mskePreChallenger` against the stage-indexed DDH simulator `mskeDDHHandler` via
`runWith_map_eq_of_rel_dead`.
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Crypto Cslib.Crypto.AKE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

private def mskeDDHStepGoal (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (stage : Fin 2)
    (x y : ℕ) (γ : ZMod (F.order d)) (ideal : Bool)
    (q : MSKEOp × List Bool) (s : MSKEState) (ds : MSKEDDHSimState) : Prop :=
  let α : ZMod (F.order d) := (x : ZMod (F.order d))
  let β : ZMod (F.order d) := (y : ZMod (F.order d))
  let uWord := F.encode d (α • F.generator d)
  let vWord := F.encode d (β • F.generator d)
  let wWord := F.encode d ((if ideal then γ else α * β) • F.generator d)
  let dK := if ideal then some (PMF.pure wWord) else none
  let ctx : MSKEDDHSimCtx F := ⟨n, d, stage, pkA, skA, pkB, skB, uWord, vWord, wWord⟩
  let h1 := mskePreChallenger F S n d pkA skA pkB skB stage (PMF.pure x) (PMF.pure y) dK
  let h2 : MSKEOp × List Bool → StateT MSKEDDHSimState PMF (List Bool) :=
    fun q ds => ProbComp.eval (mskeDDHHandler F S ctx q ds)
  (∃ μ : PMF (List Bool × MSKEState × MSKEDDHSimState),
    μ.map (fun z => (z.1, z.2.1)) = h1 q s ∧
    μ.map (fun z => (z.1, z.2.2)) = h2 q ds ∧
    ∀ a' s₁' s₂', (a', s₁', s₂') ∈ μ.support →
      mskeDDHRel F d stage x y s₁' s₂' ∨ (mskeDDHDead1 stage s₁' ∧ s₂'.aborted = true)) ∨
  ((∀ a' s₁', (a', s₁') ∈ (h1 q s).support → mskeDDHDead1 stage s₁') ∧
   (∀ a' s₂', (a', s₂') ∈ (h2 q ds).support → s₂'.aborted = true))

private theorem mskeDDHStep_det (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (stage : Fin 2)
    (x y : ℕ) (γ : ZMod (F.order d)) (ideal : Bool)
    (q : MSKEOp × List Bool) (s : MSKEState) (ds : MSKEDDHSimState)
    (a : List Bool) (s' : MSKEState) (ds' : MSKEDDHSimState)
    (hL : mskePreChallenger F S n d pkA skA pkB skB stage (PMF.pure x) (PMF.pure y)
      (if ideal then some (PMF.pure (F.encode d ((if ideal then γ else
        (x : ZMod (F.order d)) * (y : ZMod (F.order d))) • F.generator d))) else none)
      q s = PMF.pure (a, s'))
    (hR : ProbComp.eval (mskeDDHHandler F S
      ⟨n, d, stage, pkA, skA, pkB, skB,
        F.encode d ((x : ZMod (F.order d)) • F.generator d),
        F.encode d ((y : ZMod (F.order d)) • F.generator d),
        F.encode d ((if ideal then γ else
          (x : ZMod (F.order d)) * (y : ZMod (F.order d))) • F.generator d)⟩ q ds) =
      PMF.pure (a, ds'))
    (hrel' : mskeDDHRel F d stage x y s' ds') :
    mskeDDHStepGoal F S n d pkA skA pkB skB stage x y γ ideal q s ds := by
  dsimp only [mskeDDHStepGoal]
  refine Or.inl ⟨PMF.pure (a, s', ds'), by rw [PMF.pure_map, hL], by rw [PMF.pure_map, hR],
    fun a' s₁' s₂' hm => ?_⟩
  simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
  rcases hm with ⟨_, rfl, rfl⟩
  exact Or.inl hrel'

private theorem mskeDDHStep_map {γ' : Type} (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (stage : Fin 2)
    (x y : ℕ) (γ : ZMod (F.order d)) (ideal : Bool)
    (q : MSKEOp × List Bool) (s : MSKEState) (ds : MSKEDDHSimState)
    (μ0 : PMF γ') (fA : γ' → List Bool) (f1 : γ' → MSKEState) (f2 : γ' → MSKEDDHSimState)
    (hL : mskePreChallenger F S n d pkA skA pkB skB stage (PMF.pure x) (PMF.pure y)
      (if ideal then some (PMF.pure (F.encode d ((if ideal then γ else
        (x : ZMod (F.order d)) * (y : ZMod (F.order d))) • F.generator d))) else none)
      q s = μ0.map fun z => (fA z, f1 z))
    (hR : ProbComp.eval (mskeDDHHandler F S
      ⟨n, d, stage, pkA, skA, pkB, skB,
        F.encode d ((x : ZMod (F.order d)) • F.generator d),
        F.encode d ((y : ZMod (F.order d)) • F.generator d),
        F.encode d ((if ideal then γ else
          (x : ZMod (F.order d)) * (y : ZMod (F.order d))) • F.generator d)⟩ q ds) =
      μ0.map fun z => (fA z, f2 z))
    (hrel' : ∀ z ∈ μ0.support, mskeDDHRel F d stage x y (f1 z) (f2 z)) :
    mskeDDHStepGoal F S n d pkA skA pkB skB stage x y γ ideal q s ds := by
  dsimp only [mskeDDHStepGoal]
  refine Or.inl ⟨μ0.map fun z => (fA z, f1 z, f2 z), ?_, ?_, fun a' s₁' s₂' hm => ?_⟩
  · rw [hL, PMF.map_comp]; rfl
  · rw [hR, PMF.map_comp]; rfl
  · rw [PMF.mem_support_map_iff] at hm
    rcases hm with ⟨z, hz, heq⟩; cases heq
    exact Or.inl (hrel' z hz)

private theorem mskeDDHStep_bindMap {γ₁ γ₂ : Type} (F : PrimeOrderGroupFamily)
    (S : WordSignatureScheme) (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (stage : Fin 2)
    (x y : ℕ) (γ : ZMod (F.order d)) (ideal : Bool)
    (q : MSKEOp × List Bool) (s : MSKEState) (ds : MSKEDDHSimState)
    (μ1 : PMF γ₁) (μ2 : γ₁ → PMF γ₂)
    (fA : γ₁ → γ₂ → List Bool) (f1 : γ₁ → γ₂ → MSKEState) (f2 : γ₁ → γ₂ → MSKEDDHSimState)
    (hL : mskePreChallenger F S n d pkA skA pkB skB stage (PMF.pure x) (PMF.pure y)
      (if ideal then some (PMF.pure (F.encode d ((if ideal then γ else
        (x : ZMod (F.order d)) * (y : ZMod (F.order d))) • F.generator d))) else none)
      q s = μ1.bind fun z₁ => (μ2 z₁).map fun z₂ => (fA z₁ z₂, f1 z₁ z₂))
    (hR : ProbComp.eval (mskeDDHHandler F S
      ⟨n, d, stage, pkA, skA, pkB, skB,
        F.encode d ((x : ZMod (F.order d)) • F.generator d),
        F.encode d ((y : ZMod (F.order d)) • F.generator d),
        F.encode d ((if ideal then γ else
          (x : ZMod (F.order d)) * (y : ZMod (F.order d))) • F.generator d)⟩ q ds) =
      μ1.bind fun z₁ => (μ2 z₁).map fun z₂ => (fA z₁ z₂, f2 z₁ z₂))
    (hrel' : ∀ z₁ ∈ μ1.support, ∀ z₂ ∈ (μ2 z₁).support,
      mskeDDHRel F d stage x y (f1 z₁ z₂) (f2 z₁ z₂)) :
    mskeDDHStepGoal F S n d pkA skA pkB skB stage x y γ ideal q s ds := by
  dsimp only [mskeDDHStepGoal]
  refine Or.inl ⟨μ1.bind fun z₁ => (μ2 z₁).map fun z₂ => (fA z₁ z₂, f1 z₁ z₂, f2 z₁ z₂),
    ?_, ?_, fun a' s₁' s₂' hm => ?_⟩
  · rw [hL, PMF.map_bind]
    refine congrArg μ1.bind (funext fun z₁ => ?_)
    rw [PMF.map_comp]; rfl
  · rw [hR, PMF.map_bind]
    refine congrArg μ1.bind (funext fun z₁ => ?_)
    rw [PMF.map_comp]; rfl
  · rw [PMF.mem_support_bind_iff] at hm
    rcases hm with ⟨z₁, hz₁, hm⟩
    rw [PMF.mem_support_map_iff] at hm
    rcases hm with ⟨z₂, hz₂, heq⟩; cases heq
    exact Or.inl (hrel' z₁ hz₁ z₂ hz₂)

private theorem mskeDDH_couple_stage0_init (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (stage : Fin 2)
    (x y : ℕ) (γ : ZMod (F.order d)) (ideal : Bool)
    (op : MSKEOp) (req : List Bool) (s : MSKEState) (ds : MSKEDDHSimState)
    (hop : op = .getParams ∨ op = .sendStage0Init)
    (hr : mskeDDHRel F d stage x y s ds) :
    mskeDDHStepGoal F S n d pkA skA pkB skB stage x y γ ideal (op, req) s ds := by
  let α : ZMod (F.order d) := (x : ZMod (F.order d))
  let β : ZMod (F.order d) := (y : ZMod (F.order d))
  let uWord := F.encode d (α • F.generator d)
  let vWord := F.encode d (β • F.generator d)
  let wWord := F.encode d ((if ideal then γ else α * β) • F.generator d)
  let dK := if ideal then some (PMF.pure wWord) else none
  have hAlpha : F.smul (d, x, F.encode d (F.generator d)) = uWord := by
    simp only [uWord, α, F.smul_encode]
  have hFin : stage = 0 ∨ stage = 1 := by fin_cases stage <;> simp
  have hSame : mskeDDHRel F d stage x y s ds := hr
  obtain ⟨hab, hSI, ha0I, ha0F, ha0S, ha0R, ha0C, hb0F, hb0R, hb0S, hb0C,
    ha1I, ha1F, ha1S, ha1R, ha1C, hb1F, hb1R, hb1S, hb1C,
    hrA0, hrB0, hrA1, hrB1, hcA, hcB, htst, htR, htS, hStg⟩ := hr
  have hDet := mskeDDHStep_det F S n d pkA skA pkB skB stage x y γ ideal (op, req) s ds
  have hMap {γ' : Type} :=
    @mskeDDHStep_map γ' F S n d pkA skA pkB skB stage x y γ ideal (op, req) s ds
  have hBindMap {γ₁ γ₂ : Type} :=
    @mskeDDHStep_bindMap γ₁ γ₂ F S n d pkA skA pkB skB stage x y γ ideal (op, req) s ds
  cases op with
  | getParams =>
    exact hDet (encMSKEPublic F ⟨d, pkA, pkB⟩) s ds (by simp [mskePreChallenger])
      (by simp [mskeDDHHandler, mskeDDHStage0Handler, hab]) hSame
  | sendStage0Init =>
    by_cases hi : s.a0Init = true
    · exact hDet [] s ds (by simp [mskePreChallenger, hi])
        (by simp [mskeDDHHandler, mskeDDHStage0Handler, hab, ← ha0I, hi]) hSame
    · rcases hFin with rfl | rfl
      · simp only [beq_self_eq_true, ↓reduceIte] at hStg
        obtain ⟨he1, hk1A, hk1B, _, hB0R, hA0R⟩ := hStg
        let pay := encMSKEAuthPayload ⟨.stage0Init, pkA, pkB, [], uWord, []⟩
        refine hMap (ProbComp.eval (S.sign skA pay))
          (fun sig => encMSKEWireMsg ⟨uWord, sig⟩)
          (fun sig => { s with
            a0Init := true, a0Eph := encNat x,
            a0Sent := encMSKEWireMsg ⟨uWord, sig⟩ })
          (fun sig => { ds with st := { ds.st with
            a0Init := true,
            a0Sent := encMSKEWireMsg ⟨uWord, sig⟩ } })
          (by simp only [mskePreChallenger, ite_eq_right hi, beq_self_eq_true, ↓reduceIte,
            PMF.pure_bind, hAlpha, pay])
          (by simp only [mskeDDHHandler, mskeDDHStage0Handler, hab, Bool.false_eq_true,
            ↓reduceIte, show (MSKEOp.sendStage0Init == .getParams) = false from rfl,
            beq_self_eq_true, Bool.false_or, Bool.true_or, ← ha0I, ite_eq_right hi,
            ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, Function.comp_def,
            pay, uWord, α])
          fun sig _ => ⟨hab, hSI, rfl, ha0F, rfl, ha0R, ha0C, hb0F, hb0R, hb0S, hb0C,
            ha1I, ha1F, ha1S, ha1R, ha1C, hb1F, hb1R, hb1S, hb1C,
            hrA0, hrB0, hrA1, hrB1, hcA, hcB, htst, htR, htS,
            by simp only [beq_self_eq_true, ↓reduceIte]
               exact ⟨he1, hk1A, hk1B, fun _ => ⟨trivial, by rw [decMSKEWireMsg.decode_enc]⟩,
                 hB0R, hA0R⟩⟩
      · simp only [show ((1 : Fin 2) == 0) = false from rfl,
          Bool.false_eq_true, ↓reduceIte] at hStg
        obtain ⟨he0, hk0A, hk0B, hA1R, hB1R, hA1K⟩ := hStg
        refine hBindMap (ProbComp.eval (F.sampleExp n d))
          (fun x => ProbComp.eval (S.sign skA (encMSKEAuthPayload ⟨.stage0Init, pkA, pkB, [],
            F.smul (d, x, F.encode d (F.generator d)), []⟩)))
          (fun x sig => encMSKEWireMsg ⟨F.smul (d, x, F.encode d (F.generator d)), sig⟩)
          (fun x sig => { s with
            a0Init := true, a0Eph := encNat x,
            a0Sent := encMSKEWireMsg ⟨F.smul (d, x, F.encode d (F.generator d)), sig⟩ })
          (fun x sig => { ds with st := { ds.st with
            a0Init := true, a0Eph := encNat x,
            a0Sent := encMSKEWireMsg ⟨F.smul (d, x, F.encode d (F.generator d)), sig⟩ } })
          (by simp only [mskePreChallenger, ite_eq_right hi,
            show ((1 : Fin 2) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte])
          (by simp only [mskeDDHHandler, mskeDDHStage0Handler, hab, Bool.false_eq_true,
            ↓reduceIte, show (MSKEOp.sendStage0Init == .getParams) = false from rfl,
            beq_self_eq_true, Bool.false_or, Bool.true_or, ← ha0I, ite_eq_right hi,
            show ((1 : Fin 2) == 0) = false from rfl, ProbComp.eval_bind, ProbComp.eval_pure,
            PMF.map, Function.comp_def])
          fun x _ sig _ => ⟨hab, hSI, rfl, ha0F, rfl, ha0R, ha0C, hb0F, hb0R, hb0S, hb0C,
            ha1I, ha1F, ha1S, ha1R, ha1C, hb1F, hb1R, hb1S, hb1C,
            hrA0, hrB0, hrA1, hrB1, hcA, hcB, htst, htR, htS,
            by simp only [show ((1 : Fin 2) == 0) = false from rfl,
              Bool.false_eq_true, ↓reduceIte]
               exact ⟨trivial, hk0A, hk0B, hA1R, hB1R, hA1K⟩⟩
  | _ => rcases hop with h | h <;> cases h

private theorem mskeDDH_couple_stage0_resp (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (stage : Fin 2)
    (x y : ℕ) (γ : ZMod (F.order d)) (ideal : Bool)
    (req : List Bool) (s : MSKEState) (ds : MSKEDDHSimState)
    (hr : mskeDDHRel F d stage x y s ds) :
    mskeDDHStepGoal F S n d pkA skA pkB skB stage x y γ ideal (.sendStage0Respond, req) s ds := by
  let α : ZMod (F.order d) := (x : ZMod (F.order d))
  let β : ZMod (F.order d) := (y : ZMod (F.order d))
  let uWord := F.encode d (α • F.generator d)
  let vWord := F.encode d (β • F.generator d)
  let wWord := F.encode d ((if ideal then γ else α * β) • F.generator d)
  let dK := if ideal then some (PMF.pure wWord) else none
  have hBeta : F.smul (d, y, F.encode d (F.generator d)) = vWord := by
    simp only [vWord, β, F.smul_encode]
  have hAB1 : F.smul (d, y, uWord) = F.encode d ((α * β) • F.generator d) := by
    simp only [uWord, α, β, F.smul_encode, smul_smul, mul_comm]
  have hFin : stage = 0 ∨ stage = 1 := by fin_cases stage <;> simp
  have hSame : mskeDDHRel F d stage x y s ds := hr
  obtain ⟨hab, hSI, ha0I, ha0F, ha0S, ha0R, ha0C, hb0F, hb0R, hb0S, hb0C,
    ha1I, ha1F, ha1S, ha1R, ha1C, hb1F, hb1R, hb1S, hb1C,
    hrA0, hrB0, hrA1, hrB1, hcA, hcB, htst, htR, htS, hStg⟩ := hr
  have hDet := mskeDDHStep_det F S n d pkA skA pkB skB stage x y γ ideal
    (.sendStage0Respond, req) s ds
  have hMap {γ' : Type} :=
    @mskeDDHStep_map γ' F S n d pkA skA pkB skB stage x y γ ideal (.sendStage0Respond, req) s ds
  have hBindMap {γ₁ γ₂ : Type} :=
    @mskeDDHStep_bindMap γ₁ γ₂ F S n d pkA skA pkB skB stage x y γ ideal
      (.sendStage0Respond, req) s ds
  by_cases hb : s.b0Fin = true
  · exact hDet (encMSKERespondReply ⟨[], false⟩) s ds
      (by simp [mskePreChallenger, hb])
      (by simp [mskeDDHHandler, mskeDDHStage0Handler, hab, ← hb0F, hb]) hSame
  · let w := decMSKEWireMsg.decode req
    let payA := encMSKEAuthPayload ⟨.stage0Init, pkA, pkB, [], w.share, []⟩
    by_cases hv : (encMSKEWireMsg w == req && S.verify pkA payA w.sig) = true
    · by_cases hfg : (!s.corruptA && (!s.a0Init ||
          w.share != (decMSKEWireMsg.decode s.a0Sent).share)) = true
      · exact hDet (encMSKERespondReply ⟨[], false⟩) s ds
          (by simp only [mskePreChallenger, ite_eq_right hb, w, payA, hv, hfg, ↓reduceIte])
          (by rcases hFin with rfl | rfl <;>
            simp only [mskeDDHHandler, mskeDDHStage0Handler, hab, Bool.false_eq_true,
              ↓reduceIte, show (MSKEOp.sendStage0Respond == .getParams) = false from rfl,
              show (MSKEOp.sendStage0Respond == .sendStage0Init) = false from rfl,
              beq_self_eq_true, Bool.false_or, Bool.true_or, ← hb0F, ite_eq_right hb,
              w, payA, hv, ← hcA, ← ha0I, ← ha0S, hfg, ProbComp.eval_pure,
              show ((1 : Fin 2) == 0) = false from rfl])
          hSame
      · rcases hFin with rfl | rfl
        · simp only [beq_self_eq_true, ↓reduceIte] at hStg
          obtain ⟨he1, hk1A, hk1B, hA0R, hB0R, hA0K⟩ := hStg
          by_cases hcor : (s.corruptA || s.corruptB) = true
          · refine Or.inr ⟨fun a' s₁' hm => ?_, fun a' s₂' hm => ?_⟩
            · refine ⟨mskeStructInv_pres F S n d pkA skA pkB skB 0 (PMF.pure x)
                (PMF.pure y) dK (.sendStage0Respond, req) s hSI a' s₁' hm, Or.inr ?_⟩
              simp only [mskePreChallenger, ite_eq_right hb, w, payA, hv, ite_eq_right hfg,
                beq_self_eq_true, ↓reduceIte, PMF.pure_bind, PMF.mem_support_map_iff] at hm
              rcases hm with ⟨_, _, heq⟩; cases heq
              simp only [beq_self_eq_true, ↓reduceIte]
              exact Or.inr (Or.inr (Or.inl ⟨trivial, hcor⟩))
            · simp only [mskeDDHHandler, mskeDDHStage0Handler, hab, Bool.false_eq_true,
                ↓reduceIte, show (MSKEOp.sendStage0Respond == .getParams) = false from rfl,
                show (MSKEOp.sendStage0Respond == .sendStage0Init) = false from rfl,
                beq_self_eq_true, Bool.false_or, Bool.true_or, ← hb0F, ite_eq_right hb,
                w, payA, hv, ← hcA, ← hcB, ← ha0I, ← ha0S, ite_eq_right hfg, hcor,
                ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
              rcases hm with ⟨_, rfl⟩; rfl
          · have hcAF : s.corruptA = false := by cases h : s.corruptA <;> simp_all
            have hcBF : s.corruptB = false := by cases h : s.corruptB <;> simp_all
            have hcorF : (s.corruptA || s.corruptB) = false := by simp [hcAF, hcBF]
            have hMatch : s.a0Init = true ∧
                w.share = (decMSKEWireMsg.decode s.a0Sent).share := by
              simp only [hcAF, Bool.not_false, Bool.true_and, Bool.or_eq_true,
                Bool.not_eq_true', bne_iff_ne, not_or, not_ne_iff] at hfg
              exact ⟨by cases h : s.a0Init <;> simp_all, hfg.2⟩
            have hwU : w.share = uWord := hMatch.2.trans (hA0R hMatch.1).2
            let payB := encMSKEAuthPayload ⟨.stage0Respond, pkA, pkB, [], uWord, vWord⟩
            refine hMap (ProbComp.eval (S.sign skB payB))
              (fun sig => encMSKERespondReply ⟨encMSKEWireMsg ⟨vWord, sig⟩, true⟩)
              (fun sig => { s with
                b0Fin := true, b0Recv := req,
                b0Sent := encMSKEWireMsg ⟨vWord, sig⟩,
                b0Key := F.encode d ((α * β) • F.generator d), b0CorruptAtAccept := false })
              (fun sig => { ds with st := { ds.st with
                b0Fin := true, b0Recv := req,
                b0Sent := encMSKEWireMsg ⟨vWord, sig⟩, b0Key := wWord,
                b0CorruptAtAccept := false } })
              (by simp only [mskePreChallenger, ite_eq_right hb, w, payA, hv,
                    ite_eq_right hfg, beq_self_eq_true, ↓reduceIte, PMF.pure_bind]
                  rw [hBeta, hwU, hAB1, hcorF])
              (by simp only [mskeDDHHandler, mskeDDHStage0Handler, hab, Bool.false_eq_true,
                    ↓reduceIte, show (MSKEOp.sendStage0Respond == .getParams) = false from rfl,
                    show (MSKEOp.sendStage0Respond == .sendStage0Init) = false from rfl,
                    beq_self_eq_true, Bool.false_or, Bool.true_or, ← hb0F, ite_eq_right hb,
                    w, payA, hv, ← hcA, ← hcB, ← ha0I, ← ha0S, ite_eq_right hfg,
                    ite_eq_right hcor, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
                    Function.comp_def]
                  rfl)
              fun sig _ => ⟨hab,
                ⟨fun ht => by have h := hSI.1 ht; split_ifs at h ⊢ <;> first | rfl | exact h,
                  fun _ _ => rfl, hSI.2.2⟩,
                ha0I, ha0F, ha0S, ha0R, ha0C, rfl, rfl, rfl, rfl,
                ha1I, ha1F, ha1S, ha1R, ha1C, hb1F, hb1R, hb1S, hb1C,
                hrA0, hrB0, hrA1, hrB1, hcA, hcB, htst, htR, htS,
                by simp only [beq_self_eq_true, ↓reduceIte]
                   exact ⟨he1, hk1A, hk1B, hA0R,
                     fun _ => ⟨trivial, hwU, by rw [decMSKEWireMsg.decode_enc], rfl⟩, hA0K⟩⟩
        · simp only [show ((1 : Fin 2) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
            at hStg
          obtain ⟨he0, hk0A, hk0B, hA1R, hB1R, hA1K⟩ := hStg
          refine hBindMap (ProbComp.eval (F.sampleExp n d))
            (fun y => ProbComp.eval (S.sign skB (encMSKEAuthPayload ⟨.stage0Respond, pkA, pkB,
              [], w.share, F.smul (d, y, F.encode d (F.generator d))⟩)))
            (fun y sig => encMSKERespondReply ⟨encMSKEWireMsg
              ⟨F.smul (d, y, F.encode d (F.generator d)), sig⟩, true⟩)
            (fun y sig => { s with
              b0Fin := true, b0Recv := req,
              b0Sent := encMSKEWireMsg ⟨F.smul (d, y, F.encode d (F.generator d)), sig⟩,
              b0Key := F.smul (d, y, w.share), b0CorruptAtAccept := s.corruptA || s.corruptB })
            (fun y sig => { ds with st := { ds.st with
              b0Fin := true, b0Recv := req,
              b0Sent := encMSKEWireMsg ⟨F.smul (d, y, F.encode d (F.generator d)), sig⟩,
              b0Key := F.smul (d, y, w.share),
              b0CorruptAtAccept := s.corruptA || s.corruptB } })
            (by simp only [mskePreChallenger, ite_eq_right hb, w, payA, hv,
              ite_eq_right hfg,
              show ((1 : Fin 2) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte])
            (by simp only [mskeDDHHandler, mskeDDHStage0Handler, hab, Bool.false_eq_true,
              ↓reduceIte, show (MSKEOp.sendStage0Respond == .getParams) = false from rfl,
              show (MSKEOp.sendStage0Respond == .sendStage0Init) = false from rfl,
              beq_self_eq_true, Bool.false_or, Bool.true_or, ← hb0F, ite_eq_right hb,
              w, payA, hv, ← hcA, ← hcB, ← ha0I, ← ha0S, ite_eq_right hfg,
              show ((1 : Fin 2) == 0) = false from rfl, ProbComp.eval_bind, ProbComp.eval_pure,
              PMF.map, Function.comp_def])
            fun y _ sig _ => ⟨hab,
              ⟨fun ht => by have h := hSI.1 ht; split_ifs at h ⊢ <;> first | rfl | exact h,
                fun _ _ => rfl, hSI.2.2⟩,
              ha0I, ha0F, ha0S, ha0R, ha0C, rfl, rfl, rfl, rfl,
              ha1I, ha1F, ha1S, ha1R, ha1C, hb1F, hb1R, hb1S, hb1C,
              hrA0, hrB0, hrA1, hrB1, hcA, hcB, htst, htR, htS,
              by simp only [show ((1 : Fin 2) == 0) = false from rfl, Bool.false_eq_true,
                  ↓reduceIte]
                 exact ⟨he0, hk0A, trivial, hA1R, hB1R, hA1K⟩⟩
    · exact hDet (encMSKERespondReply ⟨[], false⟩) s ds
        (by simp only [mskePreChallenger, ite_eq_right hb, w, payA, ite_eq_right hv])
        (by simp only [mskeDDHHandler, mskeDDHStage0Handler, hab, Bool.false_eq_true,
          ↓reduceIte, show (MSKEOp.sendStage0Respond == .getParams) = false from rfl,
          show (MSKEOp.sendStage0Respond == .sendStage0Init) = false from rfl,
          beq_self_eq_true, Bool.false_or, Bool.true_or, ← hb0F, ite_eq_right hb,
          w, payA, ite_eq_right hv, ProbComp.eval_pure]) hSame

private theorem mskeDDH_couple_stage0_fin (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (stage : Fin 2)
    (x y : ℕ) (γ : ZMod (F.order d)) (ideal : Bool)
    (req : List Bool) (s : MSKEState) (ds : MSKEDDHSimState)
    (hr : mskeDDHRel F d stage x y s ds) :
    mskeDDHStepGoal F S n d pkA skA pkB skB stage x y γ ideal (.sendStage0Finish, req) s ds := by
  let α : ZMod (F.order d) := (x : ZMod (F.order d))
  let β : ZMod (F.order d) := (y : ZMod (F.order d))
  let uWord := F.encode d (α • F.generator d)
  let vWord := F.encode d (β • F.generator d)
  let wWord := F.encode d ((if ideal then γ else α * β) • F.generator d)
  let dK := if ideal then some (PMF.pure wWord) else none
  have hAB2 : F.smul (d, x, vWord) = F.encode d ((α * β) • F.generator d) := by
    simp only [vWord, α, β, F.smul_encode, smul_smul]
  have hFin : stage = 0 ∨ stage = 1 := by fin_cases stage <;> simp
  have hSame : mskeDDHRel F d stage x y s ds := hr
  obtain ⟨hab, hSI, ha0I, ha0F, ha0S, ha0R, ha0C, hb0F, hb0R, hb0S, hb0C,
    ha1I, ha1F, ha1S, ha1R, ha1C, hb1F, hb1R, hb1S, hb1C,
    hrA0, hrB0, hrA1, hrB1, hcA, hcB, htst, htR, htS, hStg⟩ := hr
  have hDet := mskeDDHStep_det F S n d pkA skA pkB skB stage x y γ ideal
    (.sendStage0Finish, req) s ds
  by_cases hg : (!s.a0Init || s.a0Fin) = true
  · exact hDet (encBool false) s ds (by simp [mskePreChallenger, hg])
      (by simp [mskeDDHHandler, mskeDDHStage0Handler, hab, ← ha0I, ← ha0F, hg]) hSame
  · have ha0 : s.a0Init = true ∧ s.a0Fin = false := by
      cases h1' : s.a0Init <;> cases h2' : s.a0Fin <;> simp_all
    let w1 := decMSKEWireMsg.decode s.a0Sent
    let w2 := decMSKEWireMsg.decode req
    let payB := encMSKEAuthPayload ⟨.stage0Respond, pkA, pkB, [], w1.share, w2.share⟩
    by_cases hv : (encMSKEWireMsg w2 == req && S.verify pkB payB w2.sig) = true
    · by_cases hfg : (!s.corruptB && (!s.b0Fin ||
          w1.share != (decMSKEWireMsg.decode s.b0Recv).share ||
          w2.share != (decMSKEWireMsg.decode s.b0Sent).share)) = true
      · exact hDet (encBool false) s ds
          (by simp only [mskePreChallenger, ite_eq_right hg, w1, w2, payB, hv, hfg,
            ↓reduceIte])
          (by rcases hFin with rfl | rfl <;>
            simp only [mskeDDHHandler, mskeDDHStage0Handler, hab, Bool.false_eq_true,
              ↓reduceIte, show (MSKEOp.sendStage0Finish == .getParams) = false from rfl,
              show (MSKEOp.sendStage0Finish == .sendStage0Init) = false from rfl,
              show (MSKEOp.sendStage0Finish == .sendStage0Respond) = false from rfl,
              beq_self_eq_true, Bool.false_or, ← ha0I, ← ha0F, ite_eq_right hg,
              ← ha0S, w1, w2, payB, hv, ← hcB, ← hb0F, ← hb0R, ← hb0S, hfg,
              ProbComp.eval_pure, show ((1 : Fin 2) == 0) = false from rfl])
          hSame
      · have hSI' : mskeStructInv { s with
            a0Fin := true, a0Recv := req,
            a0Key := F.smul (d, ofBits s.a0Eph, w2.share),
            a0CorruptAtAccept := s.corruptA || s.corruptB } := by
          refine ⟨fun ht => by have h := hSI.1 ht; split_ifs at h ⊢ <;> first | rfl | exact h,
            fun _ hnc => ?_, hSI.2.2⟩
          have hcBF : s.corruptB = false := by
            cases h1' : s.corruptA <;> cases h2' : s.corruptB <;> simp_all
          cases hb0 : s.b0Fin
          · simp [hcBF, hb0] at hfg
          · rfl
        rcases hFin with rfl | rfl
        · simp only [beq_self_eq_true, ↓reduceIte] at hStg
          obtain ⟨he1, hk1A, hk1B, hA0R, hB0R, _⟩ := hStg
          refine hDet (encBool true)
            { s with
              a0Fin := true, a0Recv := req,
              a0Key := F.smul (d, ofBits s.a0Eph, w2.share),
              a0CorruptAtAccept := s.corruptA || s.corruptB }
            { ds with st := { ds.st with
              a0Fin := true, a0Recv := req, a0Key := wWord,
              a0CorruptAtAccept := s.corruptA || s.corruptB } }
            (by simp only [mskePreChallenger, ite_eq_right hg, w1, w2, payB, hv,
              ite_eq_right hfg, ↓reduceIte])
            (by simp only [mskeDDHHandler, mskeDDHStage0Handler, hab, Bool.false_eq_true,
              ↓reduceIte, show (MSKEOp.sendStage0Finish == .getParams) = false from rfl,
              show (MSKEOp.sendStage0Finish == .sendStage0Init) = false from rfl,
              show (MSKEOp.sendStage0Finish == .sendStage0Respond) = false from rfl,
              beq_self_eq_true, Bool.false_or, ← ha0I, ← ha0F, ite_eq_right hg,
              ← ha0S, w1, w2, payB, hv, ← hcA, ← hcB, ← hb0F, ← hb0R, ← hb0S,
              ite_eq_right hfg, ProbComp.eval_pure]; rfl)
            ⟨hab, hSI', ha0I, rfl, ha0S, rfl, rfl, hb0F, hb0R, hb0S, hb0C,
              ha1I, ha1F, ha1S, ha1R, ha1C, hb1F, hb1R, hb1S, hb1C,
              hrA0, hrB0, hrA1, hrB1, hcA, hcB, htst, htR, htS, ?_⟩
          simp only [beq_self_eq_true, ↓reduceIte]
          refine ⟨he1, hk1A, hk1B, hA0R, hB0R, fun _ hnc => ?_⟩
          have hcBF : s.corruptB = false := by
            cases h1' : s.corruptA <;> cases h2' : s.corruptB <;> simp_all
          have hMatch : s.b0Fin = true ∧ w2.share = (decMSKEWireMsg.decode s.b0Sent).share := by
            simp only [hcBF, Bool.not_false, Bool.true_and, Bool.or_eq_true,
              Bool.not_eq_true', bne_iff_ne, not_or, not_ne_iff] at hfg
            exact ⟨by cases h : s.b0Fin <;> simp_all, hfg.2⟩
          have hof : ofBits (encNat x) = x := Decoder.nat.decode_enc x
          rw [(hA0R ha0.1).1, hof, hMatch.2, (hB0R hMatch.1).2.2.1, hAB2]
        · simp only [show ((1 : Fin 2) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
            at hStg
          obtain ⟨he0, _, hk0B, hA1R, hB1R, hA1K⟩ := hStg
          refine hDet (encBool true)
            { s with
              a0Fin := true, a0Recv := req,
              a0Key := F.smul (d, ofBits s.a0Eph, w2.share),
              a0CorruptAtAccept := s.corruptA || s.corruptB }
            { ds with st := { ds.st with
              a0Fin := true, a0Recv := req,
              a0Key := F.smul (d, ofBits s.a0Eph, w2.share),
              a0CorruptAtAccept := s.corruptA || s.corruptB } }
            (by simp only [mskePreChallenger, ite_eq_right hg, w1, w2, payB, hv,
              ite_eq_right hfg, ↓reduceIte])
            (by simp only [mskeDDHHandler, mskeDDHStage0Handler, hab, Bool.false_eq_true,
              ↓reduceIte, show (MSKEOp.sendStage0Finish == .getParams) = false from rfl,
              show (MSKEOp.sendStage0Finish == .sendStage0Init) = false from rfl,
              show (MSKEOp.sendStage0Finish == .sendStage0Respond) = false from rfl,
              beq_self_eq_true, Bool.false_or, ← ha0I, ← ha0F, ite_eq_right hg,
              ← ha0S, w1, w2, payB, hv, ← hcA, ← hcB, ← hb0F, ← hb0R, ← hb0S, ← he0,
              ite_eq_right hfg, show ((1 : Fin 2) == 0) = false from rfl, ProbComp.eval_pure])
            ⟨hab, hSI', ha0I, rfl, ha0S, rfl, rfl, hb0F, hb0R, hb0S, hb0C,
              ha1I, ha1F, ha1S, ha1R, ha1C, hb1F, hb1R, hb1S, hb1C,
              hrA0, hrB0, hrA1, hrB1, hcA, hcB, htst, htR, htS,
              by simp only [show ((1 : Fin 2) == 0) = false from rfl, Bool.false_eq_true,
                  ↓reduceIte]
                 exact ⟨he0, trivial, hk0B, hA1R, hB1R, hA1K⟩⟩
    · exact hDet (encBool false) s ds
        (by simp only [mskePreChallenger, ite_eq_right hg, w1, w2, payB, ite_eq_right hv])
        (by simp only [mskeDDHHandler, mskeDDHStage0Handler, hab, Bool.false_eq_true,
          ↓reduceIte, show (MSKEOp.sendStage0Finish == .getParams) = false from rfl,
          show (MSKEOp.sendStage0Finish == .sendStage0Init) = false from rfl,
          show (MSKEOp.sendStage0Finish == .sendStage0Respond) = false from rfl,
          beq_self_eq_true, Bool.false_or, ← ha0I, ← ha0F, ite_eq_right hg,
          ← ha0S, w1, w2, payB, ite_eq_right hv, ProbComp.eval_pure]) hSame

private theorem mskeDDH_couple_stage1_init (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (stage : Fin 2)
    (x y : ℕ) (γ : ZMod (F.order d)) (ideal : Bool)
    (req : List Bool) (s : MSKEState) (ds : MSKEDDHSimState)
    (hr : mskeDDHRel F d stage x y s ds) :
    mskeDDHStepGoal F S n d pkA skA pkB skB stage x y γ ideal (.sendStage1Init, req) s ds := by
  let α : ZMod (F.order d) := (x : ZMod (F.order d))
  let β : ZMod (F.order d) := (y : ZMod (F.order d))
  let uWord := F.encode d (α • F.generator d)
  let vWord := F.encode d (β • F.generator d)
  let wWord := F.encode d ((if ideal then γ else α * β) • F.generator d)
  let dK := if ideal then some (PMF.pure wWord) else none
  have hAlpha : F.smul (d, x, F.encode d (F.generator d)) = uWord := by
    simp only [uWord, α, F.smul_encode]
  have hFin : stage = 0 ∨ stage = 1 := by fin_cases stage <;> simp
  have hSame : mskeDDHRel F d stage x y s ds := hr
  obtain ⟨hab, hSI, ha0I, ha0F, ha0S, ha0R, ha0C, hb0F, hb0R, hb0S, hb0C,
    ha1I, ha1F, ha1S, ha1R, ha1C, hb1F, hb1R, hb1S, hb1C,
    hrA0, hrB0, hrA1, hrB1, hcA, hcB, htst, htR, htS, hStg⟩ := hr
  have hDet := mskeDDHStep_det F S n d pkA skA pkB skB stage x y γ ideal (.sendStage1Init, req) s ds
  have hMap {γ' : Type} :=
    @mskeDDHStep_map γ' F S n d pkA skA pkB skB stage x y γ ideal (.sendStage1Init, req) s ds
  have hBindMap {γ₁ γ₂ : Type} :=
    @mskeDDHStep_bindMap γ₁ γ₂ F S n d pkA skA pkB skB stage x y γ ideal
      (.sendStage1Init, req) s ds
  by_cases hg : (!s.a0Fin || s.a1Init) = true
  · exact hDet [] s ds (by simp [mskePreChallenger, hg])
      (by simp [mskeDDHHandler, mskeDDHStage1Handler, hab, ← ha0F, ← ha1I, hg]) hSame
  · rcases hFin with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte] at hStg
      obtain ⟨he1, hk1A, hk1B, hA0R, hB0R, hA0K⟩ := hStg
      refine hBindMap (ProbComp.eval (F.sampleExp n d))
        (fun x => ProbComp.eval (S.sign skA (encMSKEAuthPayload ⟨.stage1Init, pkA, pkB,
          (decMSKEWireMsg.decode s.a0Sent).share,
          F.smul (d, x, F.encode d (F.generator d)), []⟩)))
        (fun x sig => encMSKEWireMsg ⟨F.smul (d, x, F.encode d (F.generator d)), sig⟩)
        (fun x sig => { s with
          a1Init := true, a1Eph := encNat x,
          a1Sent := encMSKEWireMsg ⟨F.smul (d, x, F.encode d (F.generator d)), sig⟩ })
        (fun x sig => { ds with st := { ds.st with
          a1Init := true, a1Eph := encNat x,
          a1Sent := encMSKEWireMsg ⟨F.smul (d, x, F.encode d (F.generator d)), sig⟩ } })
        (by simp only [mskePreChallenger, ite_eq_right hg,
          show ((0 : Fin 2) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte])
        (by simp only [mskeDDHHandler, mskeDDHStage1Handler, hab, Bool.false_eq_true,
          ↓reduceIte, show (MSKEOp.sendStage1Init == .getParams ||
            MSKEOp.sendStage1Init == .sendStage0Init ||
            MSKEOp.sendStage1Init == .sendStage0Respond ||
            MSKEOp.sendStage1Init == .sendStage0Finish) = false from rfl,
          beq_self_eq_true, Bool.true_or, ← ha0F, ← ha1I, ite_eq_right hg, ← ha0S,
          show ((0 : Fin 2) == 1) = false from rfl, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.map, Function.comp_def])
        fun x _ sig _ => ⟨hab, hSI, ha0I, ha0F, ha0S, ha0R, ha0C, hb0F, hb0R, hb0S, hb0C,
          rfl, ha1F, rfl, ha1R, ha1C, hb1F, hb1R, hb1S, hb1C,
          hrA0, hrB0, hrA1, hrB1, hcA, hcB, htst, htR, htS,
          by simp only [beq_self_eq_true, ↓reduceIte]
             exact ⟨trivial, hk1A, hk1B, hA0R, hB0R, hA0K⟩⟩
    · simp only [show ((1 : Fin 2) == 0) = false from rfl,
        Bool.false_eq_true, ↓reduceIte] at hStg
      obtain ⟨he0, hk0A, hk0B, _, hB1R, hA1K⟩ := hStg
      let pay := encMSKEAuthPayload ⟨.stage1Init, pkA, pkB,
        (decMSKEWireMsg.decode s.a0Sent).share, uWord, []⟩
      refine hMap (ProbComp.eval (S.sign skA pay))
        (fun sig => encMSKEWireMsg ⟨uWord, sig⟩)
        (fun sig => { s with
          a1Init := true, a1Eph := encNat x,
          a1Sent := encMSKEWireMsg ⟨uWord, sig⟩ })
        (fun sig => { ds with st := { ds.st with
          a1Init := true,
          a1Sent := encMSKEWireMsg ⟨uWord, sig⟩ } })
        (by simp only [mskePreChallenger, ite_eq_right hg, beq_self_eq_true, ↓reduceIte,
          PMF.pure_bind, hAlpha, pay])
        (by simp only [mskeDDHHandler, mskeDDHStage1Handler, hab, Bool.false_eq_true,
          ↓reduceIte, show (MSKEOp.sendStage1Init == .getParams ||
            MSKEOp.sendStage1Init == .sendStage0Init ||
            MSKEOp.sendStage1Init == .sendStage0Respond ||
            MSKEOp.sendStage1Init == .sendStage0Finish) = false from rfl,
          beq_self_eq_true, Bool.true_or, ← ha0F, ← ha1I, ite_eq_right hg, ← ha0S,
          ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, Function.comp_def,
            pay, uWord, α])
        fun sig _ => ⟨hab, hSI, ha0I, ha0F, ha0S, ha0R, ha0C, hb0F, hb0R, hb0S, hb0C,
          rfl, ha1F, rfl, ha1R, ha1C, hb1F, hb1R, hb1S, hb1C,
          hrA0, hrB0, hrA1, hrB1, hcA, hcB, htst, htR, htS,
          by simp only [show ((1 : Fin 2) == 0) = false from rfl,
            Bool.false_eq_true, ↓reduceIte]
             exact ⟨he0, hk0A, hk0B, fun _ => ⟨trivial, by rw [decMSKEWireMsg.decode_enc]⟩,
               hB1R, hA1K⟩⟩

private theorem mskeDDH_couple_stage1_resp_s0 (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool)
    (x y : ℕ) (γ : ZMod (F.order d)) (ideal : Bool)
    (req : List Bool) (s : MSKEState) (ds : MSKEDDHSimState)
    (hr : mskeDDHRel F d 0 x y s ds) :
    mskeDDHStepGoal F S n d pkA skA pkB skB 0 x y γ ideal (.sendStage1Respond, req) s ds := by
  have hSame : mskeDDHRel F d 0 x y s ds := hr
  obtain ⟨hab, hSI, ha0I, ha0F, ha0S, ha0R, ha0C, hb0F, hb0R, hb0S, hb0C,
    ha1I, ha1F, ha1S, ha1R, ha1C, hb1F, hb1R, hb1S, hb1C,
    hrA0, hrB0, hrA1, hrB1, hcA, hcB, htst, htR, htS, hStg⟩ := hr
  have hDet := mskeDDHStep_det F S n d pkA skA pkB skB 0 x y γ ideal
    (.sendStage1Respond, req) s ds
  have hBindMap {γ₁ γ₂ : Type} :=
    @mskeDDHStep_bindMap γ₁ γ₂ F S n d pkA skA pkB skB 0 x y γ ideal
      (.sendStage1Respond, req) s ds
  by_cases hg : (!s.b0Fin || s.b1Fin) = true
  · exact hDet (encMSKERespondReply ⟨[], false⟩) s ds
      (by simp [mskePreChallenger, hg])
      (by simp [mskeDDHHandler, mskeDDHStage1Handler, hab, ← hb0F, ← hb1F, hg]) hSame
  · let w0A := decMSKEWireMsg.decode s.b0Recv
    let w0B := decMSKEWireMsg.decode s.b0Sent
    let w1 := decMSKEWireMsg.decode req
    let payA := encMSKEAuthPayload ⟨.stage1Init, pkA, pkB, w0A.share, w1.share, []⟩
    by_cases hv : (encMSKEWireMsg w1 == req && S.verify pkA payA w1.sig) = true
    · by_cases hfg : (!s.corruptA && (!s.a1Init ||
          w0A.share != (decMSKEWireMsg.decode s.a0Sent).share ||
          w1.share != (decMSKEWireMsg.decode s.a1Sent).share)) = true
      · exact hDet (encMSKERespondReply ⟨[], false⟩) s ds
          (by simp only [mskePreChallenger, ite_eq_right hg, w0A, w1, payA, hv, hfg,
            ↓reduceIte])
          (by simp only [mskeDDHHandler, mskeDDHStage1Handler, hab, Bool.false_eq_true,
            ↓reduceIte, show (MSKEOp.sendStage1Respond == .getParams ||
              MSKEOp.sendStage1Respond == .sendStage0Init ||
              MSKEOp.sendStage1Respond == .sendStage0Respond ||
              MSKEOp.sendStage1Respond == .sendStage0Finish) = false from rfl,
            show (MSKEOp.sendStage1Respond == .sendStage1Init) = false from rfl,
            beq_self_eq_true, Bool.false_or, Bool.true_or, ← hb0F, ← hb1F, ite_eq_right hg,
            ← hb0R, w0A, w1, payA, hv, ← hcA, ← ha1I, ← ha0S, ← ha1S, hfg,
            ProbComp.eval_pure, show ((0 : Fin 2) == 1) = false from rfl])
          hSame
      · simp only [beq_self_eq_true, ↓reduceIte] at hStg
        obtain ⟨he1, hk1A, _, hA0R, hB0R, hA0K⟩ := hStg
        refine hBindMap (ProbComp.eval (F.sampleExp n d))
          (fun y => ProbComp.eval (S.sign skB (encMSKEAuthPayload ⟨.stage1Respond, pkA, pkB,
            w0B.share, w1.share, F.smul (d, y, F.encode d (F.generator d))⟩)))
          (fun y sig => encMSKERespondReply ⟨encMSKEWireMsg
            ⟨F.smul (d, y, F.encode d (F.generator d)), sig⟩, true⟩)
          (fun y sig => { s with
            b1Fin := true, b1Recv := req,
            b1Sent := encMSKEWireMsg ⟨F.smul (d, y, F.encode d (F.generator d)), sig⟩,
            b1Key := F.smul (d, y, w1.share), b1CorruptAtAccept := s.corruptA || s.corruptB })
          (fun y sig => { ds with st := { ds.st with
            b1Fin := true, b1Recv := req,
            b1Sent := encMSKEWireMsg ⟨F.smul (d, y, F.encode d (F.generator d)), sig⟩,
            b1Key := F.smul (d, y, w1.share),
            b1CorruptAtAccept := s.corruptA || s.corruptB } })
          (by simp only [mskePreChallenger, ite_eq_right hg, w0A, w0B, w1, payA, hv,
            ite_eq_right hfg, show ((0 : Fin 2) == 1) = false from rfl, Bool.false_eq_true,
            ↓reduceIte])
          (by simp only [mskeDDHHandler, mskeDDHStage1Handler, hab, Bool.false_eq_true,
            ↓reduceIte, show (MSKEOp.sendStage1Respond == .getParams ||
              MSKEOp.sendStage1Respond == .sendStage0Init ||
              MSKEOp.sendStage1Respond == .sendStage0Respond ||
              MSKEOp.sendStage1Respond == .sendStage0Finish) = false from rfl,
            show (MSKEOp.sendStage1Respond == .sendStage1Init) = false from rfl,
            beq_self_eq_true, Bool.false_or, Bool.true_or, ← hb0F, ← hb1F, ite_eq_right hg,
            ← hb0R, ← hb0S, w0A, w0B, w1, payA, hv, ← hcA, ← hcB, ← ha1I, ← ha0S, ← ha1S,
            ite_eq_right hfg, show ((0 : Fin 2) == 1) = false from rfl, ProbComp.eval_bind,
            ProbComp.eval_pure, PMF.map, Function.comp_def])
          fun y _ sig _ => ⟨hab,
            ⟨fun ht => by have h := hSI.1 ht; split_ifs at h ⊢ <;> first | rfl | exact h,
              hSI.2.1, fun _ _ => rfl⟩,
            ha0I, ha0F, ha0S, ha0R, ha0C, hb0F, hb0R, hb0S, hb0C,
            ha1I, ha1F, ha1S, ha1R, ha1C, rfl, rfl, rfl, rfl,
            hrA0, hrB0, hrA1, hrB1, hcA, hcB, htst, htR, htS,
            by simp only [beq_self_eq_true, ↓reduceIte]
               exact ⟨he1, hk1A, trivial, hA0R, hB0R, hA0K⟩⟩
    · exact hDet (encMSKERespondReply ⟨[], false⟩) s ds
        (by simp only [mskePreChallenger, ite_eq_right hg, w0A, w1, payA, ite_eq_right hv])
        (by simp only [mskeDDHHandler, mskeDDHStage1Handler, hab, Bool.false_eq_true,
          ↓reduceIte, show (MSKEOp.sendStage1Respond == .getParams ||
            MSKEOp.sendStage1Respond == .sendStage0Init ||
            MSKEOp.sendStage1Respond == .sendStage0Respond ||
            MSKEOp.sendStage1Respond == .sendStage0Finish) = false from rfl,
          show (MSKEOp.sendStage1Respond == .sendStage1Init) = false from rfl,
          beq_self_eq_true, Bool.false_or, Bool.true_or, ← hb0F, ← hb1F, ite_eq_right hg,
          ← hb0R, w0A, w1, payA, ite_eq_right hv, ProbComp.eval_pure]) hSame

private theorem mskeDDH_couple_stage1_resp_s1 (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool)
    (x y : ℕ) (γ : ZMod (F.order d)) (ideal : Bool)
    (req : List Bool) (s : MSKEState) (ds : MSKEDDHSimState)
    (hr : mskeDDHRel F d 1 x y s ds) :
    mskeDDHStepGoal F S n d pkA skA pkB skB 1 x y γ ideal (.sendStage1Respond, req) s ds := by
  let α : ZMod (F.order d) := (x : ZMod (F.order d))
  let β : ZMod (F.order d) := (y : ZMod (F.order d))
  let uWord := F.encode d (α • F.generator d)
  let vWord := F.encode d (β • F.generator d)
  let wWord := F.encode d ((if ideal then γ else α * β) • F.generator d)
  let dK := if ideal then some (PMF.pure wWord) else none
  have hBeta : F.smul (d, y, F.encode d (F.generator d)) = vWord := by
    simp only [vWord, β, F.smul_encode]
  have hAB1 : F.smul (d, y, uWord) = F.encode d ((α * β) • F.generator d) := by
    simp only [uWord, α, β, F.smul_encode, smul_smul, mul_comm]
  have hSame : mskeDDHRel F d 1 x y s ds := hr
  obtain ⟨hab, hSI, ha0I, ha0F, ha0S, ha0R, ha0C, hb0F, hb0R, hb0S, hb0C,
    ha1I, ha1F, ha1S, ha1R, ha1C, hb1F, hb1R, hb1S, hb1C,
    hrA0, hrB0, hrA1, hrB1, hcA, hcB, htst, htR, htS, hStg⟩ := hr
  have hDet := mskeDDHStep_det F S n d pkA skA pkB skB 1 x y γ ideal
    (.sendStage1Respond, req) s ds
  have hMap {γ' : Type} :=
    @mskeDDHStep_map γ' F S n d pkA skA pkB skB 1 x y γ ideal (.sendStage1Respond, req) s ds
  by_cases hg : (!s.b0Fin || s.b1Fin) = true
  · exact hDet (encMSKERespondReply ⟨[], false⟩) s ds
      (by simp [mskePreChallenger, hg])
      (by simp [mskeDDHHandler, mskeDDHStage1Handler, hab, ← hb0F, ← hb1F, hg]) hSame
  · let w0A := decMSKEWireMsg.decode s.b0Recv
    let w0B := decMSKEWireMsg.decode s.b0Sent
    let w1 := decMSKEWireMsg.decode req
    let payA := encMSKEAuthPayload ⟨.stage1Init, pkA, pkB, w0A.share, w1.share, []⟩
    by_cases hv : (encMSKEWireMsg w1 == req && S.verify pkA payA w1.sig) = true
    · by_cases hfg : (!s.corruptA && (!s.a1Init ||
          w0A.share != (decMSKEWireMsg.decode s.a0Sent).share ||
          w1.share != (decMSKEWireMsg.decode s.a1Sent).share)) = true
      · exact hDet (encMSKERespondReply ⟨[], false⟩) s ds
          (by simp only [mskePreChallenger, ite_eq_right hg, w0A, w1, payA, hv, hfg,
            ↓reduceIte])
          (by simp only [mskeDDHHandler, mskeDDHStage1Handler, hab, Bool.false_eq_true,
            ↓reduceIte, show (MSKEOp.sendStage1Respond == .getParams ||
              MSKEOp.sendStage1Respond == .sendStage0Init ||
              MSKEOp.sendStage1Respond == .sendStage0Respond ||
              MSKEOp.sendStage1Respond == .sendStage0Finish) = false from rfl,
            show (MSKEOp.sendStage1Respond == .sendStage1Init) = false from rfl,
            beq_self_eq_true, Bool.false_or, Bool.true_or, ← hb0F, ← hb1F, ite_eq_right hg,
            ← hb0R, w0A, w1, payA, hv, ← hcA, ← ha1I, ← ha0S, ← ha1S, hfg,
            ProbComp.eval_pure])
          hSame
      · simp only [show ((1 : Fin 2) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
          at hStg
        obtain ⟨he0, hk0A, hk0B, hA1R, _, hA1K⟩ := hStg
        by_cases hcor : (s.corruptA || s.corruptB) = true
        · refine Or.inr ⟨fun a' s₁' hm => ?_, fun a' s₂' hm => ?_⟩
          · refine ⟨mskeStructInv_pres F S n d pkA skA pkB skB 1 (PMF.pure x)
              (PMF.pure y) dK (.sendStage1Respond, req) s hSI a' s₁' hm, Or.inr ?_⟩
            simp only [mskePreChallenger, ite_eq_right hg, w0A, w1, payA, hv,
              ite_eq_right hfg, beq_self_eq_true, ↓reduceIte, PMF.pure_bind,
              PMF.mem_support_map_iff] at hm
            rcases hm with ⟨_, _, heq⟩; cases heq
            simp only [show ((1 : Fin 2) == 0) = false from rfl,
              Bool.false_eq_true, ↓reduceIte]
            exact Or.inr (Or.inr (Or.inl ⟨trivial, hcor⟩))
          · simp only [mskeDDHHandler, mskeDDHStage1Handler, hab, Bool.false_eq_true,
              ↓reduceIte, show (MSKEOp.sendStage1Respond == .getParams ||
                MSKEOp.sendStage1Respond == .sendStage0Init ||
                MSKEOp.sendStage1Respond == .sendStage0Respond ||
                MSKEOp.sendStage1Respond == .sendStage0Finish) = false from rfl,
              show (MSKEOp.sendStage1Respond == .sendStage1Init) = false from rfl,
              beq_self_eq_true, Bool.false_or, Bool.true_or, ← hb0F, ← hb1F, ite_eq_right hg,
              ← hb0R, w0A, w1, payA, hv, ← hcA, ← hcB, ← ha1I, ← ha0S,
              ← ha1S, ite_eq_right hfg, hcor, ProbComp.eval_pure, PMF.mem_support_pure_iff,
              Prod.mk.injEq] at hm
            rcases hm with ⟨_, rfl⟩; rfl
        · have hcAF : s.corruptA = false := by cases h : s.corruptA <;> simp_all
          have hcBF : s.corruptB = false := by cases h : s.corruptB <;> simp_all
          have hcorF : (s.corruptA || s.corruptB) = false := by simp [hcAF, hcBF]
          have hMatch : s.a1Init = true ∧
              w1.share = (decMSKEWireMsg.decode s.a1Sent).share := by
            cases ha1i : s.a1Init with
            | false => exfalso; exact hfg (by simp [hcAF, ha1i])
            | true =>
              refine ⟨rfl, ?_⟩
              by_contra hne
              exact hfg (by simp [hcAF, ha1i, bne_iff_ne.mpr hne])
          have hwU : w1.share = uWord := hMatch.2.trans (hA1R hMatch.1).2
          let payB := encMSKEAuthPayload ⟨.stage1Respond, pkA, pkB, w0B.share, uWord, vWord⟩
          refine hMap (ProbComp.eval (S.sign skB payB))
            (fun sig => encMSKERespondReply ⟨encMSKEWireMsg ⟨vWord, sig⟩, true⟩)
            (fun sig => { s with
              b1Fin := true, b1Recv := req,
              b1Sent := encMSKEWireMsg ⟨vWord, sig⟩,
              b1Key := F.encode d ((α * β) • F.generator d), b1CorruptAtAccept := false })
            (fun sig => { ds with st := { ds.st with
              b1Fin := true, b1Recv := req,
              b1Sent := encMSKEWireMsg ⟨vWord, sig⟩, b1Key := wWord,
              b1CorruptAtAccept := false } })
            (by simp only [mskePreChallenger, ite_eq_right hg, w0A, w1, payA, hv,
                  ite_eq_right hfg, beq_self_eq_true, ↓reduceIte, PMF.pure_bind]
                rw [hBeta, hwU, hAB1, hcorF])
            (by simp only [mskeDDHHandler, mskeDDHStage1Handler, hab, Bool.false_eq_true,
                  ↓reduceIte, show (MSKEOp.sendStage1Respond == .getParams ||
                    MSKEOp.sendStage1Respond == .sendStage0Init ||
                    MSKEOp.sendStage1Respond == .sendStage0Respond ||
                    MSKEOp.sendStage1Respond == .sendStage0Finish) = false from rfl,
                  show (MSKEOp.sendStage1Respond == .sendStage1Init) = false from rfl,
                  beq_self_eq_true, Bool.false_or, Bool.true_or, ← hb0F, ← hb1F, ite_eq_right hg,
                  ← hb0R, ← hb0S, w0A, w1, payA, hv, ← hcA, ← hcB, ← ha1I, ← ha0S,
                  ← ha1S, ite_eq_right hfg, ite_eq_right hcor, ProbComp.eval_bind,
                  ProbComp.eval_pure, PMF.map, Function.comp_def]
                rfl)
            fun sig _ => ⟨hab,
              ⟨fun ht => by have h := hSI.1 ht; split_ifs at h ⊢ <;> first | rfl | exact h,
                hSI.2.1, fun _ _ => rfl⟩,
              ha0I, ha0F, ha0S, ha0R, ha0C, hb0F, hb0R, hb0S, hb0C,
              ha1I, ha1F, ha1S, ha1R, ha1C, rfl, rfl, rfl, rfl,
              hrA0, hrB0, hrA1, hrB1, hcA, hcB, htst, htR, htS,
              by simp only [show ((1 : Fin 2) == 0) = false from rfl, Bool.false_eq_true,
                  ↓reduceIte]
                 exact ⟨he0, hk0A, hk0B, hA1R,
                   fun _ => ⟨trivial, hwU, by rw [decMSKEWireMsg.decode_enc], rfl⟩, hA1K⟩⟩
    · exact hDet (encMSKERespondReply ⟨[], false⟩) s ds
        (by simp only [mskePreChallenger, ite_eq_right hg, w0A, w1, payA, ite_eq_right hv])
        (by simp only [mskeDDHHandler, mskeDDHStage1Handler, hab, Bool.false_eq_true,
          ↓reduceIte, show (MSKEOp.sendStage1Respond == .getParams ||
            MSKEOp.sendStage1Respond == .sendStage0Init ||
            MSKEOp.sendStage1Respond == .sendStage0Respond ||
            MSKEOp.sendStage1Respond == .sendStage0Finish) = false from rfl,
          show (MSKEOp.sendStage1Respond == .sendStage1Init) = false from rfl,
          beq_self_eq_true, Bool.false_or, Bool.true_or, ← hb0F, ← hb1F, ite_eq_right hg,
          ← hb0R, w0A, w1, payA, ite_eq_right hv, ProbComp.eval_pure]) hSame

private theorem mskeDDH_couple_stage1_fin (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (stage : Fin 2)
    (x y : ℕ) (γ : ZMod (F.order d)) (ideal : Bool)
    (req : List Bool) (s : MSKEState) (ds : MSKEDDHSimState)
    (hr : mskeDDHRel F d stage x y s ds) :
    mskeDDHStepGoal F S n d pkA skA pkB skB stage x y γ ideal (.sendStage1Finish, req) s ds := by
  let α : ZMod (F.order d) := (x : ZMod (F.order d))
  let β : ZMod (F.order d) := (y : ZMod (F.order d))
  let uWord := F.encode d (α • F.generator d)
  let vWord := F.encode d (β • F.generator d)
  let wWord := F.encode d ((if ideal then γ else α * β) • F.generator d)
  let dK := if ideal then some (PMF.pure wWord) else none
  have hAB2 : F.smul (d, x, vWord) = F.encode d ((α * β) • F.generator d) := by
    simp only [vWord, α, β, F.smul_encode, smul_smul]
  have hFin : stage = 0 ∨ stage = 1 := by fin_cases stage <;> simp
  have hSame : mskeDDHRel F d stage x y s ds := hr
  obtain ⟨hab, hSI, ha0I, ha0F, ha0S, ha0R, ha0C, hb0F, hb0R, hb0S, hb0C,
    ha1I, ha1F, ha1S, ha1R, ha1C, hb1F, hb1R, hb1S, hb1C,
    hrA0, hrB0, hrA1, hrB1, hcA, hcB, htst, htR, htS, hStg⟩ := hr
  have hDet := mskeDDHStep_det F S n d pkA skA pkB skB stage x y γ ideal
    (.sendStage1Finish, req) s ds
  by_cases hg : (!s.a1Init || s.a1Fin) = true
  · exact hDet (encBool false) s ds (by simp [mskePreChallenger, hg])
      (by simp [mskeDDHHandler, mskeDDHStage1Handler, hab, ← ha1I, ← ha1F, hg]) hSame
  · have ha1 : s.a1Init = true ∧ s.a1Fin = false := by
      cases h1' : s.a1Init <;> cases h2' : s.a1Fin <;> simp_all
    let w0B := decMSKEWireMsg.decode s.a0Recv
    let w1 := decMSKEWireMsg.decode s.a1Sent
    let w2 := decMSKEWireMsg.decode req
    let payB := encMSKEAuthPayload ⟨.stage1Respond, pkA, pkB, w0B.share, w1.share, w2.share⟩
    by_cases hv : (encMSKEWireMsg w2 == req && S.verify pkB payB w2.sig) = true
    · by_cases hfg : (!s.corruptB && (!s.b1Fin ||
          w0B.share != (decMSKEWireMsg.decode s.b0Sent).share ||
          w1.share != (decMSKEWireMsg.decode s.b1Recv).share ||
          w2.share != (decMSKEWireMsg.decode s.b1Sent).share)) = true
      · exact hDet (encBool false) s ds
          (by simp only [mskePreChallenger, ite_eq_right hg, w0B, w1, w2, payB, hv, hfg,
            ↓reduceIte])
          (by rcases hFin with rfl | rfl <;>
            simp only [mskeDDHHandler, mskeDDHStage1Handler, hab, Bool.false_eq_true,
              ↓reduceIte, show (MSKEOp.sendStage1Finish == .getParams ||
                MSKEOp.sendStage1Finish == .sendStage0Init ||
                MSKEOp.sendStage1Finish == .sendStage0Respond ||
                MSKEOp.sendStage1Finish == .sendStage0Finish) = false from rfl,
              show (MSKEOp.sendStage1Finish == .sendStage1Init) = false from rfl,
              show (MSKEOp.sendStage1Finish == .sendStage1Respond) = false from rfl,
              beq_self_eq_true, Bool.false_or, ← ha1I, ← ha1F, ite_eq_right hg,
              ← ha0R, ← ha1S, w0B, w1, w2, payB, hv, ← hcB, ← hb1F, ← hb0S, ← hb1R,
              ← hb1S, hfg, ProbComp.eval_pure, show ((0 : Fin 2) == 1) = false from rfl])
          hSame
      · have hSI' : mskeStructInv { s with
            a1Fin := true, a1Recv := req,
            a1Key := F.smul (d, ofBits s.a1Eph, w2.share),
            a1CorruptAtAccept := s.corruptA || s.corruptB } := by
          refine ⟨fun ht => by have h := hSI.1 ht; split_ifs at h ⊢ <;> first | rfl | exact h,
            hSI.2.1, fun _ hnc => ?_⟩
          have hcBF : s.corruptB = false := by
            cases h1' : s.corruptA <;> cases h2' : s.corruptB <;> simp_all
          cases hb1 : s.b1Fin
          · simp [hcBF, hb1] at hfg
          · rfl
        rcases hFin with rfl | rfl
        · simp only [beq_self_eq_true, ↓reduceIte] at hStg
          obtain ⟨he1, _, hk1B, hA0R, hB0R, hA0K⟩ := hStg
          refine hDet (encBool true)
            { s with
              a1Fin := true, a1Recv := req,
              a1Key := F.smul (d, ofBits s.a1Eph, w2.share),
              a1CorruptAtAccept := s.corruptA || s.corruptB }
            { ds with st := { ds.st with
              a1Fin := true, a1Recv := req,
              a1Key := F.smul (d, ofBits s.a1Eph, w2.share),
              a1CorruptAtAccept := s.corruptA || s.corruptB } }
            (by simp only [mskePreChallenger, ite_eq_right hg, w0B, w1, w2, payB, hv,
              ite_eq_right hfg, ↓reduceIte])
            (by simp only [mskeDDHHandler, mskeDDHStage1Handler, hab, Bool.false_eq_true,
              ↓reduceIte, show (MSKEOp.sendStage1Finish == .getParams ||
                MSKEOp.sendStage1Finish == .sendStage0Init ||
                MSKEOp.sendStage1Finish == .sendStage0Respond ||
                MSKEOp.sendStage1Finish == .sendStage0Finish) = false from rfl,
              show (MSKEOp.sendStage1Finish == .sendStage1Init) = false from rfl,
              show (MSKEOp.sendStage1Finish == .sendStage1Respond) = false from rfl,
              beq_self_eq_true, Bool.false_or, ← ha1I, ← ha1F, ite_eq_right hg,
              ← ha0R, ← ha1S, w0B, w1, w2, payB, hv, ← hcA, ← hcB, ← hb1F, ← hb0S,
              ← hb1R, ← hb1S, ← he1, ite_eq_right hfg, show ((0 : Fin 2) == 1) = false from rfl,
              ProbComp.eval_pure])
            ⟨hab, hSI', ha0I, ha0F, ha0S, ha0R, ha0C, hb0F, hb0R, hb0S, hb0C,
              ha1I, rfl, ha1S, rfl, rfl, hb1F, hb1R, hb1S, hb1C,
              hrA0, hrB0, hrA1, hrB1, hcA, hcB, htst, htR, htS,
              by simp only [beq_self_eq_true, ↓reduceIte]
                 exact ⟨he1, trivial, hk1B, hA0R, hB0R, hA0K⟩⟩
        · simp only [show ((1 : Fin 2) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
            at hStg
          obtain ⟨he0, hk0A, hk0B, hA1R, hB1R, _⟩ := hStg
          refine hDet (encBool true)
            { s with
              a1Fin := true, a1Recv := req,
              a1Key := F.smul (d, ofBits s.a1Eph, w2.share),
              a1CorruptAtAccept := s.corruptA || s.corruptB }
            { ds with st := { ds.st with
              a1Fin := true, a1Recv := req, a1Key := wWord,
              a1CorruptAtAccept := s.corruptA || s.corruptB } }
            (by simp only [mskePreChallenger, ite_eq_right hg, w0B, w1, w2, payB, hv,
              ite_eq_right hfg, ↓reduceIte])
            (by simp only [mskeDDHHandler, mskeDDHStage1Handler, hab, Bool.false_eq_true,
              ↓reduceIte, show (MSKEOp.sendStage1Finish == .getParams ||
                MSKEOp.sendStage1Finish == .sendStage0Init ||
                MSKEOp.sendStage1Finish == .sendStage0Respond ||
                MSKEOp.sendStage1Finish == .sendStage0Finish) = false from rfl,
              show (MSKEOp.sendStage1Finish == .sendStage1Init) = false from rfl,
              show (MSKEOp.sendStage1Finish == .sendStage1Respond) = false from rfl,
              beq_self_eq_true, Bool.false_or, ← ha1I, ← ha1F, ite_eq_right hg,
              ← ha0R, ← ha1S, w0B, w1, w2, payB, hv, ← hcA, ← hcB, ← hb1F, ← hb0S,
              ← hb1R, ← hb1S, ite_eq_right hfg, ProbComp.eval_pure]; rfl)
            ⟨hab, hSI', ha0I, ha0F, ha0S, ha0R, ha0C, hb0F, hb0R, hb0S, hb0C,
              ha1I, rfl, ha1S, rfl, rfl, hb1F, hb1R, hb1S, hb1C,
              hrA0, hrB0, hrA1, hrB1, hcA, hcB, htst, htR, htS, ?_⟩
          simp only [show ((1 : Fin 2) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
          refine ⟨he0, hk0A, hk0B, hA1R, hB1R, fun _ hnc => ?_⟩
          have hcBF : s.corruptB = false := by
            cases h1' : s.corruptA <;> cases h2' : s.corruptB <;> simp_all
          have hMatch : s.b1Fin = true ∧ w2.share = (decMSKEWireMsg.decode s.b1Sent).share := by
            simp only [hcBF, Bool.not_false, Bool.true_and, Bool.or_eq_true,
              Bool.not_eq_true', bne_iff_ne, not_or, not_ne_iff] at hfg
            exact ⟨by cases h : s.b1Fin <;> simp_all, hfg.2⟩
          have hof : ofBits (encNat x) = x := Decoder.nat.decode_enc x
          rw [(hA1R ha1.1).1, hof, hMatch.2, (hB1R hMatch.1).2.2.1, hAB2]
    · exact hDet (encBool false) s ds
        (by simp only [mskePreChallenger, ite_eq_right hg, w0B, w1, w2, payB,
          ite_eq_right hv])
        (by simp only [mskeDDHHandler, mskeDDHStage1Handler, hab, Bool.false_eq_true,
          ↓reduceIte, show (MSKEOp.sendStage1Finish == .getParams ||
            MSKEOp.sendStage1Finish == .sendStage0Init ||
            MSKEOp.sendStage1Finish == .sendStage0Respond ||
            MSKEOp.sendStage1Finish == .sendStage0Finish) = false from rfl,
          show (MSKEOp.sendStage1Finish == .sendStage1Init) = false from rfl,
          show (MSKEOp.sendStage1Finish == .sendStage1Respond) = false from rfl,
          beq_self_eq_true, Bool.false_or, ← ha1I, ← ha1F, ite_eq_right hg,
          ← ha0R, ← ha1S, w0B, w1, w2, payB, ite_eq_right hv, ProbComp.eval_pure]) hSame

private theorem mskeDDH_couple_oracle (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (stage : Fin 2)
    (x y : ℕ) (γ : ZMod (F.order d)) (ideal : Bool)
    (op : MSKEOp) (req : List Bool) (s : MSKEState) (ds : MSKEDDHSimState)
    (hop : op = .revealStage ∨ op = .corrupt ∨ op = .testStage)
    (hr : mskeDDHRel F d stage x y s ds) :
    mskeDDHStepGoal F S n d pkA skA pkB skB stage x y γ ideal (op, req) s ds := by
  let α : ZMod (F.order d) := (x : ZMod (F.order d))
  let β : ZMod (F.order d) := (y : ZMod (F.order d))
  let uWord := F.encode d (α • F.generator d)
  let vWord := F.encode d (β • F.generator d)
  let wWord := F.encode d ((if ideal then γ else α * β) • F.generator d)
  let dK := if ideal then some (PMF.pure wWord) else none
  have hFin : stage = 0 ∨ stage = 1 := by fin_cases stage <;> simp
  have hSame : mskeDDHRel F d stage x y s ds := hr
  obtain ⟨hab, hSI, ha0I, ha0F, ha0S, ha0R, ha0C, hb0F, hb0R, hb0S, hb0C,
    ha1I, ha1F, ha1S, ha1R, ha1C, hb1F, hb1R, hb1S, hb1C,
    hrA0, hrB0, hrA1, hrB1, hcA, hcB, htst, htR, htS, hStg⟩ := hr
  have hDet := mskeDDHStep_det F S n d pkA skA pkB skB stage x y γ ideal (op, req) s ds
  cases op with
  | revealStage =>
    let sq := decMSKEStageQuery.decode req
    have hS : (MSKEOp.revealStage == .getParams || MSKEOp.revealStage == .sendStage0Init ||
        MSKEOp.revealStage == .sendStage0Respond ||
        MSKEOp.revealStage == .sendStage0Finish) = false ∧
        (MSKEOp.revealStage == .sendStage1Init || MSKEOp.revealStage == .sendStage1Respond ||
        MSKEOp.revealStage == .sendStage1Finish) = false := ⟨rfl, rfl⟩
    by_cases hst0 : (sq.stage == 0) = true
    · by_cases hro : (sq.role == .left) = true
      · by_cases hf : s.a0Fin = true
        · rcases hFin with rfl | rfl
          · refine Or.inr ⟨fun a' s₁' hm => ?_, fun a' s₂' hm => ?_⟩
            · have hSI' := mskeStructInv_pres F S n d pkA skA pkB skB 0 (PMF.pure x)
                (PMF.pure y) dK (.revealStage, req) s hSI a' s₁' hm
              simp only [mskePreChallenger, sq, hst0, hro, hf, ↓reduceIte,
                PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
              rcases hm with ⟨_, rfl⟩
              exact ⟨hSI', Or.inr (by simp)⟩
            · simp only [mskeDDHHandler, mskeDDHOracleHandler, hab, Bool.false_eq_true,
                ↓reduceIte, hS.1, hS.2, beq_self_eq_true, sq, hst0, hro, ← ha0F, hf,
                ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
              rcases hm with ⟨_, rfl⟩; rfl
          · simp only [show ((1 : Fin 2) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
              at hStg
            obtain ⟨he0, hk0A, hk0B, hA1R, hB1R, hA1K⟩ := hStg
            exact hDet s.a0Key { s with revA0 := true }
              { ds with st := { ds.st with revA0 := true } }
              (by simp only [mskePreChallenger, sq, hst0, hro, hf, ↓reduceIte])
              (by simp only [mskeDDHHandler, mskeDDHOracleHandler, hab, Bool.false_eq_true,
                ↓reduceIte, hS.1, hS.2, beq_self_eq_true, sq, hst0, hro, ← ha0F, hf, ← hk0A,
                show ((1 : Fin 2) == 0) = false from rfl, ProbComp.eval_pure])
              ⟨hab, hSI, ha0I, ha0F, ha0S, ha0R, ha0C, hb0F, hb0R, hb0S, hb0C,
                ha1I, ha1F, ha1S, ha1R, ha1C, hb1F, hb1R, hb1S, hb1C,
                rfl, hrB0, hrA1, hrB1, hcA, hcB, htst, htR, htS,
                by simp only [show ((1 : Fin 2) == 0) = false from rfl, Bool.false_eq_true,
                    ↓reduceIte]
                   exact ⟨he0, hk0A, hk0B, hA1R, hB1R, hA1K⟩⟩
        · exact hDet [] s ds
            (by simp only [mskePreChallenger, sq, hst0, hro, ite_eq_right hf, ↓reduceIte])
            (by simp only [mskeDDHHandler, mskeDDHOracleHandler, hab, Bool.false_eq_true,
              ↓reduceIte, hS.1, hS.2, beq_self_eq_true, sq, hst0, hro, ← ha0F, ite_eq_right hf,
              ProbComp.eval_pure]) hSame
      · by_cases hf : s.b0Fin = true
        · rcases hFin with rfl | rfl
          · refine Or.inr ⟨fun a' s₁' hm => ?_, fun a' s₂' hm => ?_⟩
            · have hSI' := mskeStructInv_pres F S n d pkA skA pkB skB 0 (PMF.pure x)
                (PMF.pure y) dK (.revealStage, req) s hSI a' s₁' hm
              simp only [mskePreChallenger, sq, hst0, ite_eq_right hro, hf, ↓reduceIte,
                PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
              rcases hm with ⟨_, rfl⟩
              exact ⟨hSI', Or.inr (by simp)⟩
            · simp only [mskeDDHHandler, mskeDDHOracleHandler, hab, Bool.false_eq_true,
                ↓reduceIte, hS.1, hS.2, beq_self_eq_true, sq, hst0, ite_eq_right hro, ← hb0F,
                hf, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
              rcases hm with ⟨_, rfl⟩; rfl
          · simp only [show ((1 : Fin 2) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
              at hStg
            obtain ⟨he0, hk0A, hk0B, hA1R, hB1R, hA1K⟩ := hStg
            exact hDet s.b0Key { s with revB0 := true }
              { ds with st := { ds.st with revB0 := true } }
              (by simp only [mskePreChallenger, sq, hst0, ite_eq_right hro, hf, ↓reduceIte])
              (by simp only [mskeDDHHandler, mskeDDHOracleHandler, hab, Bool.false_eq_true,
                ↓reduceIte, hS.1, hS.2, beq_self_eq_true, sq, hst0, ite_eq_right hro, ← hb0F,
                hf, ← hk0B, show ((1 : Fin 2) == 0) = false from rfl, ProbComp.eval_pure])
              ⟨hab, hSI, ha0I, ha0F, ha0S, ha0R, ha0C, hb0F, hb0R, hb0S, hb0C,
                ha1I, ha1F, ha1S, ha1R, ha1C, hb1F, hb1R, hb1S, hb1C,
                hrA0, rfl, hrA1, hrB1, hcA, hcB, htst, htR, htS,
                by simp only [show ((1 : Fin 2) == 0) = false from rfl, Bool.false_eq_true,
                    ↓reduceIte]
                   exact ⟨he0, hk0A, hk0B, hA1R, hB1R, hA1K⟩⟩
        · exact hDet [] s ds
            (by simp only [mskePreChallenger, sq, hst0, ite_eq_right hro, ite_eq_right hf,
              ↓reduceIte])
            (by simp only [mskeDDHHandler, mskeDDHOracleHandler, hab, Bool.false_eq_true,
              ↓reduceIte, hS.1, hS.2, beq_self_eq_true, sq, hst0, ite_eq_right hro, ← hb0F,
              ite_eq_right hf, ProbComp.eval_pure]) hSame
    · by_cases hro : (sq.role == .left) = true
      · by_cases hf : s.a1Fin = true
        · rcases hFin with rfl | rfl
          · simp only [beq_self_eq_true, ↓reduceIte] at hStg
            obtain ⟨he1, hk1A, hk1B, hA0R, hB0R, hA0K⟩ := hStg
            exact hDet s.a1Key { s with revA1 := true }
              { ds with st := { ds.st with revA1 := true } }
              (by simp only [mskePreChallenger, sq, ite_eq_right hst0, hro, hf, ↓reduceIte])
              (by simp only [mskeDDHHandler, mskeDDHOracleHandler, hab, Bool.false_eq_true,
                ↓reduceIte, hS.1, hS.2, beq_self_eq_true, sq, ite_eq_right hst0, hro, ← ha1F,
                hf, ← hk1A, show ((0 : Fin 2) == 1) = false from rfl, ProbComp.eval_pure])
              ⟨hab, hSI, ha0I, ha0F, ha0S, ha0R, ha0C, hb0F, hb0R, hb0S, hb0C,
                ha1I, ha1F, ha1S, ha1R, ha1C, hb1F, hb1R, hb1S, hb1C,
                hrA0, hrB0, rfl, hrB1, hcA, hcB, htst, htR, htS,
                by simp only [beq_self_eq_true, ↓reduceIte]
                   exact ⟨he1, hk1A, hk1B, hA0R, hB0R, hA0K⟩⟩
          · refine Or.inr ⟨fun a' s₁' hm => ?_, fun a' s₂' hm => ?_⟩
            · have hSI' := mskeStructInv_pres F S n d pkA skA pkB skB 1 (PMF.pure x)
                (PMF.pure y) dK (.revealStage, req) s hSI a' s₁' hm
              simp only [mskePreChallenger, sq, ite_eq_right hst0, hro, hf, ↓reduceIte,
                PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
              rcases hm with ⟨_, rfl⟩
              exact ⟨hSI', Or.inr (by simp)⟩
            · simp only [mskeDDHHandler, mskeDDHOracleHandler, hab, Bool.false_eq_true,
                ↓reduceIte, hS.1, hS.2, beq_self_eq_true, sq, ite_eq_right hst0, hro, ← ha1F,
                hf, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
              rcases hm with ⟨_, rfl⟩; rfl
        · exact hDet [] s ds
            (by simp only [mskePreChallenger, sq, ite_eq_right hst0, hro, ite_eq_right hf,
              ↓reduceIte])
            (by simp only [mskeDDHHandler, mskeDDHOracleHandler, hab, Bool.false_eq_true,
              ↓reduceIte, hS.1, hS.2, beq_self_eq_true, sq, ite_eq_right hst0, hro, ← ha1F,
              ite_eq_right hf, ProbComp.eval_pure]) hSame
      · by_cases hf : s.b1Fin = true
        · rcases hFin with rfl | rfl
          · simp only [beq_self_eq_true, ↓reduceIte] at hStg
            obtain ⟨he1, hk1A, hk1B, hA0R, hB0R, hA0K⟩ := hStg
            exact hDet s.b1Key { s with revB1 := true }
              { ds with st := { ds.st with revB1 := true } }
              (by simp only [mskePreChallenger, sq, ite_eq_right hst0, ite_eq_right hro, hf,
                ↓reduceIte])
              (by simp only [mskeDDHHandler, mskeDDHOracleHandler, hab, Bool.false_eq_true,
                ↓reduceIte, hS.1, hS.2, beq_self_eq_true, sq, ite_eq_right hst0,
                ite_eq_right hro, ← hb1F, hf, ← hk1B,
                show ((0 : Fin 2) == 1) = false from rfl, ProbComp.eval_pure])
              ⟨hab, hSI, ha0I, ha0F, ha0S, ha0R, ha0C, hb0F, hb0R, hb0S, hb0C,
                ha1I, ha1F, ha1S, ha1R, ha1C, hb1F, hb1R, hb1S, hb1C,
                hrA0, hrB0, hrA1, rfl, hcA, hcB, htst, htR, htS,
                by simp only [beq_self_eq_true, ↓reduceIte]
                   exact ⟨he1, hk1A, hk1B, hA0R, hB0R, hA0K⟩⟩
          · refine Or.inr ⟨fun a' s₁' hm => ?_, fun a' s₂' hm => ?_⟩
            · have hSI' := mskeStructInv_pres F S n d pkA skA pkB skB 1 (PMF.pure x)
                (PMF.pure y) dK (.revealStage, req) s hSI a' s₁' hm
              simp only [mskePreChallenger, sq, ite_eq_right hst0, ite_eq_right hro, hf,
                ↓reduceIte, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
              rcases hm with ⟨_, rfl⟩
              exact ⟨hSI', Or.inr (by simp)⟩
            · simp only [mskeDDHHandler, mskeDDHOracleHandler, hab, Bool.false_eq_true,
                ↓reduceIte, hS.1, hS.2, beq_self_eq_true, sq, ite_eq_right hst0,
                ite_eq_right hro, ← hb1F, hf, ProbComp.eval_pure, PMF.mem_support_pure_iff,
                Prod.mk.injEq] at hm
              rcases hm with ⟨_, rfl⟩; rfl
        · exact hDet [] s ds
            (by simp only [mskePreChallenger, sq, ite_eq_right hst0, ite_eq_right hro,
              ite_eq_right hf])
            (by simp only [mskeDDHHandler, mskeDDHOracleHandler, hab, Bool.false_eq_true,
              ↓reduceIte, hS.1, hS.2, beq_self_eq_true, sq, ite_eq_right hst0, ite_eq_right hro,
              ← hb1F, ite_eq_right hf, ProbComp.eval_pure]) hSame
  | corrupt =>
    have hS : (MSKEOp.corrupt == .getParams || MSKEOp.corrupt == .sendStage0Init ||
        MSKEOp.corrupt == .sendStage0Respond || MSKEOp.corrupt == .sendStage0Finish) = false ∧
        (MSKEOp.corrupt == .sendStage1Init || MSKEOp.corrupt == .sendStage1Respond ||
        MSKEOp.corrupt == .sendStage1Finish) = false ∧
        (MSKEOp.corrupt == .revealStage) = false := ⟨rfl, rfl, rfl⟩
    by_cases hro : (decRole.decode req == .left) = true
    · exact hDet skA { s with corruptA := true } { ds with st := { ds.st with corruptA := true } }
        (by simp only [mskePreChallenger, hro, ↓reduceIte])
        (by simp only [mskeDDHHandler, mskeDDHOracleHandler, hab, Bool.false_eq_true,
          ↓reduceIte, hS.1, hS.2.1, hS.2.2, beq_self_eq_true, hro, ProbComp.eval_pure])
        ⟨hab, hSI, ha0I, ha0F, ha0S, ha0R, ha0C, hb0F, hb0R, hb0S, hb0C,
          ha1I, ha1F, ha1S, ha1R, ha1C, hb1F, hb1R, hb1S, hb1C,
          hrA0, hrB0, hrA1, hrB1, rfl, hcB, htst, htR, htS, hStg⟩
    · exact hDet skB { s with corruptB := true } { ds with st := { ds.st with corruptB := true } }
        (by simp only [mskePreChallenger, ite_eq_right hro])
        (by simp only [mskeDDHHandler, mskeDDHOracleHandler, hab, Bool.false_eq_true,
          ↓reduceIte, hS.1, hS.2.1, hS.2.2, beq_self_eq_true, ite_eq_right hro,
          ProbComp.eval_pure])
        ⟨hab, hSI, ha0I, ha0F, ha0S, ha0R, ha0C, hb0F, hb0R, hb0S, hb0C,
          ha1I, ha1F, ha1S, ha1R, ha1C, hb1F, hb1R, hb1S, hb1C,
          hrA0, hrB0, hrA1, hrB1, hcA, rfl, htst, htR, htS, hStg⟩
  | testStage =>
    have hS : (MSKEOp.testStage == .getParams || MSKEOp.testStage == .sendStage0Init ||
        MSKEOp.testStage == .sendStage0Respond ||
        MSKEOp.testStage == .sendStage0Finish) = false ∧
        (MSKEOp.testStage == .sendStage1Init || MSKEOp.testStage == .sendStage1Respond ||
        MSKEOp.testStage == .sendStage1Finish) = false ∧
        (MSKEOp.testStage == .revealStage) = false ∧
        (MSKEOp.testStage == .corrupt) = false := ⟨rfl, rfl, rfl, rfl⟩
    by_cases hte : s.tested = true
    · exact hDet [] s ds (by simp [mskePreChallenger, hte])
        (by simp [mskeDDHHandler, mskeDDHOracleHandler, hab, hS.1, hS.2.1, hS.2.2.1, hS.2.2.2,
          ← htst, hte]) hSame
    · let sq := decMSKEStageQuery.decode req
      by_cases hdy : (if sq.stage == 0 then
          if sq.role == .left then s.a0Fin else s.b0Fin
          else if sq.role == .left then s.a1Fin else s.b1Fin) = true
      · let corruptAtAcc :=
          if sq.stage == 0 then
            if sq.role == .left then s.a0CorruptAtAccept else s.b0CorruptAtAccept
          else if sq.role == .left then s.a1CorruptAtAccept else s.b1CorruptAtAccept
        by_cases habT : (sq.stage != stage || corruptAtAcc) = true
        · refine Or.inr ⟨fun a' s₁' hm => ?_, fun a' s₂' hm => ?_⟩
          · refine ⟨mskeStructInv_pres F S n d pkA skA pkB skB stage (PMF.pure x)
              (PMF.pure y) dK (.testStage, req) s hSI a' s₁' hm, Or.inl ?_⟩
            have hs1 : s₁' = { s with
                tested := true, testRole := sq.role,
                testStage := sq.stage } := by
              simp only [mskePreChallenger, ite_eq_right hte, sq, hdy, ↓reduceIte] at hm
              cases ideal
              · simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_pure_iff,
                  Prod.mk.injEq] at hm
                exact hm.2
              · simp only [↓reduceIte, PMF.pure_map, PMF.mem_support_pure_iff,
                  Prod.mk.injEq] at hm
                exact hm.2
            subst hs1
            refine ⟨rfl, ?_⟩
            simp only [Bool.or_eq_true, bne_iff_ne] at habT
            rcases habT with hne | hca
            · exact Or.inl hne
            · refine Or.inr ?_
              simp only [mskeFreshBool]
              dsimp only [corruptAtAcc] at hca
              split_ifs at hdy hca ⊢ <;> simp [hdy, hca]
          · dsimp only [corruptAtAcc] at habT
            simp only [mskeDDHHandler, mskeDDHOracleHandler, hab, Bool.false_eq_true,
              ↓reduceIte, hS.1, hS.2.1, hS.2.2.1, hS.2.2.2, ← htst, ite_eq_right hte, sq,
              ← ha0F, ← hb0F, ← ha1F, ← hb1F, ← ha0C, ← hb0C, ← ha1C, ← hb1C, hdy,
              habT, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
            rcases hm with ⟨_, rfl⟩; rfl
        · have hstEq : sq.stage = stage := by
            simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_ne_iff] at habT; exact habT.1
          have hcaF : corruptAtAcc = false := by
            simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at habT; exact habT.2
          dsimp only [corruptAtAcc] at hcaF
          have hKey : (if ideal then wWord else
              if sq.stage == 0 then (if sq.role == .left then s.a0Key else s.b0Key)
              else (if sq.role == .left then s.a1Key else s.b1Key)) = wWord := by
            cases ideal
            · simp only [Bool.false_eq_true, ↓reduceIte, wWord]
              rcases hFin with rfl | rfl
              · simp only [beq_self_eq_true, ↓reduceIte] at hStg
                simp only [hstEq, beq_self_eq_true, ↓reduceIte] at hdy hcaF ⊢
                cases hro : sq.role
                · simp only [hro, beq_self_eq_true, ↓reduceIte] at hdy hcaF ⊢
                  exact hStg.2.2.2.2.2 hdy hcaF
                · simp only [hro, show (Role.right == .left) = false from rfl,
                    Bool.false_eq_true, ↓reduceIte] at hdy hcaF ⊢
                  exact (hStg.2.2.2.2.1 hdy).2.2.2
              · simp only [show ((1 : Fin 2) == 0) = false from rfl, Bool.false_eq_true,
                  ↓reduceIte] at hStg
                simp only [hstEq, show ((1 : Fin 2) == 0) = false from rfl, Bool.false_eq_true,
                  ↓reduceIte] at hdy hcaF ⊢
                cases hro : sq.role
                · simp only [hro, beq_self_eq_true, ↓reduceIte] at hdy hcaF ⊢
                  exact hStg.2.2.2.2.2 hdy hcaF
                · simp only [hro, show (Role.right == .left) = false from rfl,
                    Bool.false_eq_true, ↓reduceIte] at hdy hcaF ⊢
                  exact (hStg.2.2.2.2.1 hdy).2.2.2
            · rfl
          refine hDet (encSilentOption encBits (some wWord))
            { s with tested := true, testRole := sq.role, testStage := sq.stage }
            { ds with st := { ds.st with
              tested := true, testRole := sq.role,
              testStage := sq.stage } }
            (by cases ideal <;> simp only [mskePreChallenger, ite_eq_right hte, sq, hdy,
                  Bool.false_eq_true, ↓reduceIte, PMF.pure_map] at hKey ⊢
                · rw [hKey]
                · rfl)
            (by dsimp only [corruptAtAcc] at habT
                simp only [mskeDDHHandler, mskeDDHOracleHandler, hab, Bool.false_eq_true,
                  ↓reduceIte, hS.1, hS.2.1, hS.2.2.1, hS.2.2.2, ← htst, ite_eq_right hte, sq,
                  ← ha0F, ← hb0F, ← ha1F, ← hb1F, ← ha0C, ← hb0C, ← ha1C, ← hb1C, hdy,
                  ite_eq_right habT, ProbComp.eval_pure]; rfl)
            ⟨hab, ⟨fun _ => hdy, hSI.2.1, hSI.2.2⟩,
              ha0I, ha0F, ha0S, ha0R, ha0C, hb0F, hb0R, hb0S, hb0C,
              ha1I, ha1F, ha1S, ha1R, ha1C, hb1F, hb1R, hb1S, hb1C,
              hrA0, hrB0, hrA1, hrB1, hcA, hcB, rfl, rfl, rfl, hStg⟩
      · exact hDet [] s ds
          (by simp only [mskePreChallenger, ite_eq_right hte, sq, ite_eq_right hdy])
          (by simp only [mskeDDHHandler, mskeDDHOracleHandler, hab, Bool.false_eq_true,
            ↓reduceIte, hS.1, hS.2.1, hS.2.2.1, hS.2.2.2, ← htst, ite_eq_right hte, sq,
            ← ha0F, ← hb0F, ← ha1F, ← hb1F, ite_eq_right hdy, ProbComp.eval_pure]) hSame
  | _ => rcases hop with h | h | h <;> cases h

/-- Exact relational DDH coupling between `mskePreChallenger` (with fixed exponents `x, y`) and
the stage-indexed DDH simulator `mskeDDHHandler`. -/
theorem mskePreChallenger_couple_ddh (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (stage : Fin 2)
    (x y : ℕ) (γ : ZMod (F.order d)) (ideal : Bool)
    (prog : ProbOracleComp (fun _ : MSKEOp × List Bool => List Bool) Bool) :
    let α : ZMod (F.order d) := (x : ZMod (F.order d))
    let β : ZMod (F.order d) := (y : ZMod (F.order d))
    let uWord := F.encode d (α • F.generator d)
    let vWord := F.encode d (β • F.generator d)
    let wWord := F.encode d ((if ideal then γ else α * β) • F.generator d)
    let dK := if ideal then some (PMF.pure wWord) else none
    let ctx : MSKEDDHSimCtx F := ⟨n, d, stage, pkA, skA, pkB, skB, uWord, vWord, wWord⟩
    (ProbOracleComp.runWith
      (mskePreChallenger F S n d pkA skA pkB skB stage (PMF.pure x) (PMF.pure y) dK)
      prog {}).map (fun out => out.1 && out.2.tested && mskeFreshBool out.2 &&
        (out.2.testStage == stage)) =
    (ProbOracleComp.runWith (fun q ds => ProbComp.eval (mskeDDHHandler F S ctx q ds))
      prog {}).map (fun out => out.1 && !out.2.aborted && out.2.st.tested &&
        mskeFreshBool out.2.st && (out.2.st.testStage == stage)) := by
  intro α β uWord vWord wWord dK ctx
  let h1 := mskePreChallenger F S n d pkA skA pkB skB stage (PMF.pure x) (PMF.pure y) dK
  let h2 : MSKEOp × List Bool → StateT MSKEDDHSimState PMF (List Bool) :=
    fun q ds => ProbComp.eval (mskeDDHHandler F S ctx q ds)
  let post1 : Bool × MSKEState → Bool := fun out =>
    out.1 && out.2.tested && mskeFreshBool out.2 && (out.2.testStage == stage)
  let post2 : Bool × MSKEDDHSimState → Bool := fun out =>
    out.1 && !out.2.aborted && out.2.st.tested && mskeFreshBool out.2.st &&
      (out.2.st.testStage == stage)
  have hFin : stage = 0 ∨ stage = 1 := by fin_cases stage <;> simp
  refine runWith_map_eq_of_rel_dead h1 h2 (mskeDDHRel F d stage x y) (mskeDDHDead1 stage)
    (fun ds => ds.aborted = true) post1 post2 ?_ ?_ ?_
    (mskeDDH_dead1_mono F S n d pkA skA pkB skB stage (PMF.pure x) (PMF.pure y) dK) ?_ ?_
    prog {} {} ?_
  · -- post1 = post2 on rel
    intro b s ds hr
    obtain ⟨hab, _, h1, h2, _, _, h5, h6, _, _, h9, h10, h11, _, _, h14, h15, _, _, h18,
      h19, h20, h21, h22, h23, h24, h25, h26, h27, _⟩ := hr
    simp only [post1, post2, mskeFreshBool, hab, Bool.not_false, Bool.and_true, h2, h5, h6, h9,
      h11, h14, h15, h18, h19, h20, h21, h22, h25, h26, h27]
  · -- dead1 → post1 = false
    intro b s ⟨_, hdead⟩
    simp only [post1]
    cases ht : s.tested with
    | false => simp
    | true =>
      rcases hdead with ⟨_, hne | hnf⟩ | hst
      · simp [beq_false_of_ne hne]
      · simp [hnf]
      · by_cases hts : s.testStage = stage
        · rcases hFin with rfl | rfl
          · simp only [beq_self_eq_true, ↓reduceIte] at hst
            rcases hst with h | h | ⟨hf, hc⟩ | ⟨hf, hc⟩
            · simp [mskeFreshBool, hts, h]
            · simp [mskeFreshBool, hts, h]
            · simp [mskeFreshBool, hts, hf, hc]
            · simp [mskeFreshBool, hts, hf, hc]
          · simp only [show ((1 : Fin 2) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
              at hst
            rcases hst with h | h | ⟨hf, hc⟩ | ⟨hf, hc⟩
            · simp [mskeFreshBool, hts, h]
            · simp [mskeFreshBool, hts, h]
            · simp [mskeFreshBool, hts, hf, hc]
            · simp [mskeFreshBool, hts, hf, hc]
        · simp [beq_false_of_ne hts]
  · -- dead2 → post2 = false
    intro b ds hab; simp [post2, hab]
  · -- dead2 monotone
    intro q ds hab a ds' hm
    simp only [h2, mskeDDHHandler, hab, ↓reduceIte, ProbComp.eval_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    rcases hm with ⟨_, rfl⟩; exact hab
  · -- step coupling
    intro ⟨op, req⟩ s ds hr
    cases op with
    | getParams | sendStage0Init =>
      exact mskeDDH_couple_stage0_init F S n d pkA skA pkB skB stage x y γ ideal _ req s ds
        (by simp) hr
    | sendStage0Respond =>
      exact mskeDDH_couple_stage0_resp F S n d pkA skA pkB skB stage x y γ ideal req s ds hr
    | sendStage0Finish =>
      exact mskeDDH_couple_stage0_fin F S n d pkA skA pkB skB stage x y γ ideal req s ds hr
    | sendStage1Init =>
      exact mskeDDH_couple_stage1_init F S n d pkA skA pkB skB stage x y γ ideal req s ds hr
    | sendStage1Respond =>
      rcases hFin with rfl | rfl
      · exact mskeDDH_couple_stage1_resp_s0 F S n d pkA skA pkB skB x y γ ideal req s ds hr
      · exact mskeDDH_couple_stage1_resp_s1 F S n d pkA skA pkB skB x y γ ideal req s ds hr
    | sendStage1Finish =>
      exact mskeDDH_couple_stage1_fin F S n d pkA skA pkB skB stage x y γ ideal req s ds hr
    | revealStage | corrupt | testStage =>
      exact mskeDDH_couple_oracle F S n d pkA skA pkB skB stage x y γ ideal _ req s ds
        (by simp) hr
  · -- initial rel
    exact ⟨rfl, ⟨by simp, by simp, by simp⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by rcases hFin with rfl | rfl <;> simp⟩


end Cslib.Crypto.Protocols.AKE
