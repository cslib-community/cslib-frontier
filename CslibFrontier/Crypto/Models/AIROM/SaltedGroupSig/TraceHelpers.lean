/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.Games
public import CslibFrontier.Crypto.Models.AIROM.SliceTrack
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Signature-Slice Planting, Query Tracking, and Traceability Loop Bridges

This module provides the signature-challenge slice infrastructure (`SigCoord`, `sigEmbed`,
`plantSigOracle`, `sigSliceHandler`), cylinder tracking bounds reusing `bindTrack` from
`CslibFrontier.Crypto.Models.AIROM.SliceTrack`, and exact
bridges between the adaptive traceability loops (`traceJointLoop`, `traceGapSliceLoop`) used by
`CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.TraceBFROM`.
-/

namespace Cslib.Crypto.AIROM.SaltedGroupSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

variable {Salt MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp State : Type} {kLen : ℕ}

/-- Coordinate inside a fixed `(a, mpk)` signature-challenge slice. -/
public structure SigCoord (CTHead M Com : Type) (kLen : ℕ) where
  /-- Opener ciphertext bound into the Fiat-Shamir challenge. -/
  ct : OpenerCiphertext CTHead kLen
  /-- Message bound into the Fiat-Shamir challenge. -/
  msg : M
  /-- First-move commitment bound into the Fiat-Shamir challenge. -/
  com : Com
  deriving DecidableEq

public instance [Fintype CTHead] [Fintype M] [Fintype Com] :
    Fintype (SigCoord CTHead M Com kLen) :=
  Fintype.ofEquiv (OpenerCiphertext CTHead kLen × M × Com)
    { toFun := fun (ct, m, com) => ⟨ct, m, com⟩
      invFun := fun x => (x.ct, x.msg, x.com)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun _ => rfl }

/-- Embed a `(a, mpk)` signature-challenge slice into the full group-signature oracle domain. -/
@[expose] public def sigEmbed (a : Salt) (mpk : MPK) (x : SigCoord CTHead M Com kLen) :
    SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen :=
  (a, .sig mpk x.ct x.msg x.com)

/-- `sigEmbed a mpk` is injective on `SigCoord`. -/
public theorem sigEmbed_injective (a : Salt) (mpk : MPK) :
    Function.Injective (sigEmbed (OPK := OPK) (Rnd := Rnd) (CTHead := CTHead) (M := M) (Com := Com)
      (kLen := kLen) a mpk) := by
  intro x₁ x₂ h
  rcases x₁ with ⟨ct₁, m₁, com₁⟩
  rcases x₂ with ⟨ct₂, m₂, com₂⟩
  have hinp : SaltedGroupSigInput.sig (OPK := OPK) (Rnd := Rnd) mpk ct₁ m₁ com₁ =
      .sig mpk ct₂ m₂ com₂ := (Prod.mk.inj h).2
  injection hinp with _ hct hm hcom
  subst hct
  subst hm
  subst hcom
  rfl

/-- Plant `f` on the `(a, mpk)` signature-challenge slice of `H0`. -/
@[expose] public def plantSigOracle [DecidableEq Salt] [DecidableEq MPK] (a : Salt) (mpk : MPK)
    (H₀ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen → BitString kLen)
    (f : SigCoord CTHead M Com kLen → BitString kLen) :
    SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen → BitString kLen
  | (a', .sig mpk' ct m com) =>
    if a' = a ∧ mpk' = mpk then f ⟨ct, m, com⟩ else H₀ (a', .sig mpk' ct m com)
  | (a', .enc opk' r') => H₀ (a', .enc opk' r')

/-- `Function.extend (sigEmbed a mpk) f H0` equals `plantSigOracle a mpk H0 f`. -/
public theorem extend_eq_plantSigOracle [DecidableEq Salt] [DecidableEq MPK]
    (a : Salt) (mpk : MPK)
    (H₀ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen → BitString kLen)
    (f : SigCoord CTHead M Com kLen → BitString kLen) :
    Function.extend (sigEmbed a mpk) f H₀ = plantSigOracle a mpk H₀ f := by
  funext d
  rcases d with ⟨a', ⟨opk', r'⟩ | ⟨mpk', ct, m, com⟩⟩
  · have hnot : ¬ ∃ x : SigCoord CTHead M Com kLen,
        sigEmbed (OPK := OPK) (Rnd := Rnd) a mpk x = (a', .enc opk' r') := by
      rintro ⟨x, hx⟩
      have hinp := (Prod.mk.inj hx).2
      cases hinp
    simp [plantSigOracle, Function.extend_apply' _ _ _ hnot]
  · by_cases h : a' = a ∧ mpk' = mpk
    · rcases h with ⟨ha, hmpk⟩
      subst ha
      subst hmpk
      simpa [plantSigOracle, sigEmbed] using
        (sigEmbed_injective (OPK := OPK) (Rnd := Rnd) a' mpk').extend_apply f H₀ ⟨ct, m, com⟩
    · have hnot : ¬ ∃ x : SigCoord CTHead M Com kLen,
          sigEmbed (OPK := OPK) (Rnd := Rnd) a mpk x = (a', .sig mpk' ct m com) := by
        rintro ⟨x, hx⟩
        obtain ⟨ha, hinp⟩ := Prod.mk.inj hx
        injection hinp with hmpk _ _ _
        exact h ⟨ha.symm, hmpk.symm⟩
      simp [plantSigOracle, h, Function.extend_apply' _ _ _ hnot]

/-- Forward `(a, mpk)`-`.sig` queries to the slice oracle and answer all other queries via `H0`. -/
@[expose] public def sigSliceHandler [DecidableEq Salt] [DecidableEq MPK] (a : Salt) (mpk : MPK)
    (H₀ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen → BitString kLen) :
    SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen →
      ProbOracleComp (fun _ : SigCoord CTHead M Com kLen => BitString kLen) (BitString kLen)
  | (a', .sig mpk' ct m com) =>
    if a' = a ∧ mpk' = mpk then ProbOracleComp.query ⟨ct, m, com⟩
    else pure (H₀ (a', .sig mpk' ct m com))
  | (a', .enc opk' r') => pure (H₀ (a', .enc opk' r'))

/-- Lift a cylinder-proportional acceptance bound across a `bindTrack`-wrapped prefix program. -/
public theorem cylinderAcc_trackSlice_le {D Out α : Type}
    [Fintype D] [DecidableEq D] [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (p : ProbOracleComp (fun _ : D => Out) α)
    (k : α → List D → ProbOracleComp (fun _ : D => Out) Bool) {c : ℝ} :
    ∀ (J : Finset D) (z : D → Out) (seen : List D),
      (∀ (a : α) (J' : Finset D) (z' : D → Out) (seen' : List D),
        (∀ q ∈ seen, q ∈ seen') → (∀ q ∈ J', q ∈ J ∨ q ∈ seen') →
        cylinderAcc (uniformOracle D Out) J' z' (k a seen') ≤
          c * (1 / (Fintype.card Out : ℝ) ^ J'.card)) →
      cylinderAcc (uniformOracle D Out) J z (bindTrack p seen k) ≤
        c * (1 / (Fintype.card Out : ℝ) ^ J.card) := by
  have hOut : (Fintype.card Out : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Out)
  induction p with
  | pure a =>
    intro J z seen hk
    exact hk a J z seen (fun _ h => h) (fun _ h => Or.inl h)
  | liftBind q cont ih =>
    intro J z seen hk
    cases q with
    | inl m =>
      change cylinderAcc _ J z (OracleComp.query (Sum.inl m) >>= fun a =>
        bindTrack (cont a) seen k) ≤ _
      rw [cylinderAcc_query_inl]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ih a J z seen hk)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ (by positivity)]
    | inr d =>
      change cylinderAcc _ J z (OracleComp.query (Sum.inr d) >>= fun r =>
        bindTrack (cont r) (d :: seen) k) ≤ _
      by_cases hd : d ∈ J
      · rw [cylinderAcc_query_inr_mem _ z hd]
        exact ih (z d) J z (d :: seen) fun a J' z' seen' hsub hJ' =>
          hk a J' z' seen' (fun q hq => hsub q (List.mem_cons_of_mem d hq)) hJ'
      · rw [cylinderAcc_split_coord _ z hd]
        refine (Finset.sum_le_sum fun r _ =>
          ih r (insert d J) (Function.update z d r) (d :: seen) fun a J' z' seen' hsub hJ' =>
            hk a J' z' seen' (fun q hq => hsub q (List.mem_cons_of_mem d hq)) fun q hq =>
              (hJ' q hq).elim (fun hqI => (Finset.mem_insert.mp hqI).elim
                (fun hqd => Or.inr (hqd ▸ hsub d List.mem_cons_self)) Or.inl) Or.inr).trans_eq ?_
        simp only [Finset.card_insert_of_notMem hd, pow_succ, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        field_simp [hOut]

/-- Joint traceability loop returning `(win, advQueriedTarget)`. -/
@[expose] public noncomputable def traceJointLoop [Fintype Rnd] [Nonempty Rnd]
    [Fintype ComRnd] [Nonempty ComRnd]
    [DecidableEq Salt] [DecidableEq OPK] [DecidableEq Rnd] [DecidableEq MPK]
    [DecidableEq CTHead] [DecidableEq M] [DecidableEq Com]
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (a : Salt) (msk : MSK) (osk : OSK)
    (B : SaltedGroupSigTraceOnline Salt MPK OPK OSK Rnd CTHead M Com Resp State kLen) :
    ℕ → List (BitString kLen × M) →
      List (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen × BitString kLen) →
      Option (State × SaltedGroupSig CTHead Com Resp kLen) →
      ProbOracleComp
        (fun _ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen => BitString kLen)
        (Bool × Bool)
  | r, signedLog, advLog, st => do
    let mpk := spec.mpkOf msk
    let opk := spec.opkOf osk
    let (resp, advLog') ← (simulateState logHandler (B (a, mpk, osk, st))).run advLog
    match resp with
    | .forge mStar sigStar =>
      let win ← saltedGroupSigTraceCheckM spec mpk osk a signedLog mStar sigStar
      let queried := advLog'.any fun entry =>
        decide (entry.1 = (a, .sig mpk sigStar.ct mStar sigStar.com))
      return (win, queried)
    | .sign id m st' =>
      match r with
      | 0 => return (false, false)
      | r' + 1 =>
        let rSig ← ProbOracleComp.sample ($ᵗ Rnd)
        let rho ← ProbOracleComp.sample ($ᵗ ComRnd)
        let sig ← saltedGroupSigSignM spec mpk opk a id (spec.issue msk id) rSig rho m
        traceJointLoop spec a msk osk B r' ((id, m) :: signedLog) advLog' (some (st', sig))

private theorem runState_log_map_fst {Q R α : Type}
    (p : ProbOracleComp (fun _ : Q => R) α) (H : Q → R) (log : List (Q × R)) :
    Prod.fst <$> ((p.runState fun q s => ((logHandler q).run s).run fun d => pure (H d)).run log) =
      p.run fun d => pure (H d) := by
  induction p using ProbOracleComp.induction generalizing log with
  | pure a => simp [run_pure, runState_pure, StateT.run_pure]
  | sample_bind n cont ih =>
    simp only [run_bind, run_sample, runState_bind, runState_sample, StateT.run_bind,
      StateT.run_lift, bind_assoc, pure_bind, map_bind]
    exact bind_congr fun v => ih v log
  | query_bind q cont ih =>
    simp only [run_bind, run_query, runState_bind, runState_query, logHandler, StateT.run,
      pure_bind]
    exact ih (H q) (log ++ [(q, H q)])

/-- Projecting `traceJointLoop` onto its first coordinate recovers `saltedGroupSigTraceLoop`. -/
public theorem run_traceJointLoop_map_fst [Fintype Rnd] [Nonempty Rnd]
    [Fintype ComRnd] [Nonempty ComRnd]
    [DecidableEq Salt] [DecidableEq OPK] [DecidableEq Rnd] [DecidableEq MPK]
    [DecidableEq CTHead] [DecidableEq M] [DecidableEq Com]
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (a : Salt) (msk : MSK) (osk : OSK)
    (B : SaltedGroupSigTraceOnline Salt MPK OPK OSK Rnd CTHead M Com Resp State kLen)
    (H : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen → BitString kLen) :
    ∀ (r : ℕ) (signedLog : List (BitString kLen × M))
      (advLog : List (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen × BitString kLen))
      (st : Option (State × SaltedGroupSig CTHead Com Resp kLen)),
      (ProbComp.eval ((traceJointLoop spec a msk osk B r signedLog advLog st).run
          fun d => pure (H d))).map Prod.fst =
        ProbComp.eval ((saltedGroupSigTraceLoop spec a msk osk B r signedLog st).run
          fun d => pure (H d))
  | r, signedLog, advLog, st => by
    unfold traceJointLoop saltedGroupSigTraceLoop
    simp only [run_bind, ProbComp.eval_bind, PMF.map_bind, run_simulateState]
    have hlog_fst : (ProbComp.eval (((B (a, spec.mpkOf msk, osk, st)).runState
        fun q s => ((logHandler q).run s).run fun d => pure (H d)).run advLog)).map Prod.fst =
        ProbComp.eval ((B (a, spec.mpkOf msk, osk, st)).run fun d => pure (H d)) := by
      rw [← ProbComp.eval_map, runState_log_map_fst]
    rw [← hlog_fst, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun z => ?_)
    dsimp only [Function.comp_def]
    cases z.1 with
    | forge mStar sigStar =>
      simp only [run_bind, run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
        PMF.bind_bind, PMF.pure_bind, Function.comp_apply, PMF.bind_pure]
    | sign id m st' =>
      cases r with
      | zero => simp [run_pure, ProbComp.eval_pure]
      | succ r' =>
        simp only [run_bind, run_sample, ProbComp.eval_bind, PMF.map_bind]
        refine congrArg (PMF.bind _) (funext fun rSig => congrArg (PMF.bind _) (funext fun rho =>
          congrArg (PMF.bind _) (funext fun sig =>
            run_traceJointLoop_map_fst spec a msk osk B H r' _ _ _)))

/-- Conjoining the two outputs of `traceJointLoop` recovers `saltedGroupSigTraceExtractLoop`. -/
public theorem run_traceJointLoop_map_and [Fintype Rnd] [Nonempty Rnd]
    [Fintype ComRnd] [Nonempty ComRnd]
    [DecidableEq Salt] [DecidableEq OPK] [DecidableEq Rnd] [DecidableEq MPK]
    [DecidableEq CTHead] [DecidableEq M] [DecidableEq Com]
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (a : Salt) (msk : MSK) (osk : OSK)
    (B : SaltedGroupSigTraceOnline Salt MPK OPK OSK Rnd CTHead M Com Resp State kLen)
    (H : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen → BitString kLen) :
    ∀ (r : ℕ) (signedLog : List (BitString kLen × M))
      (advLog : List (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen × BitString kLen))
      (st : Option (State × SaltedGroupSig CTHead Com Resp kLen)),
      (ProbComp.eval ((traceJointLoop spec a msk osk B r signedLog advLog st).run
          fun d => pure (H d))).map (fun wb => wb.1 && wb.2) =
        ProbComp.eval ((saltedGroupSigTraceExtractLoop spec a msk osk B r signedLog
          advLog st).run fun d => pure (H d))
  | r, signedLog, advLog, st => by
    unfold traceJointLoop saltedGroupSigTraceExtractLoop
    simp only [run_bind, ProbComp.eval_bind, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun z => ?_)
    cases z.1 with
    | forge mStar sigStar => simp [PMF.map_comp, Function.comp_def]
    | sign id m st' =>
      cases r with
      | zero => simp [run_pure, ProbComp.eval_pure]
      | succ r' =>
        simp only [run_bind, run_sample, ProbComp.eval_bind, PMF.map_bind]
        refine congrArg (PMF.bind _) (funext fun rSig => congrArg (PMF.bind _) (funext fun rho =>
          congrArg (PMF.bind _) (funext fun sig =>
            run_traceJointLoop_map_and spec a msk osk B H r' _ _ _)))

/-- Pure opener-freshness check against fixed base oracle `H0` (never queries the `.sig` slice). -/
@[expose] public def traceOpenOk [DecidableEq CTHead] [DecidableEq M]
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (a : Salt) (osk : OSK)
    (H₀ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen → BitString kLen)
    (signedLog : List (BitString kLen × M)) (mStar : M) (ct : OpenerCiphertext CTHead kLen) :
    Bool :=
  let opk := spec.opkOf osk
  let rOpen := spec.decHead osk ct.head
  if spec.encHead opk rOpen = ct.head then
    decide ((ct.maskedId + H₀ (a, .enc opk rOpen), mStar) ∉ signedLog)
  else true

/-- Slice-level unqueried-forgery gap loop running against a uniform `.sig`-slice oracle `f`. -/
@[expose] public noncomputable def traceGapSliceLoop [Fintype Rnd] [Nonempty Rnd]
    [Fintype ComRnd] [Nonempty ComRnd] [DecidableEq Salt] [DecidableEq MPK]
    [DecidableEq CTHead] [DecidableEq M] [DecidableEq Com]
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (a : Salt) (msk : MSK) (osk : OSK)
    (H₀ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen → BitString kLen)
    (B : SaltedGroupSigTraceOnline Salt MPK OPK OSK Rnd CTHead M Com Resp State kLen) :
    ℕ → List (BitString kLen × M) → List (SigCoord CTHead M Com kLen) →
      Option (State × SaltedGroupSig CTHead Com Resp kLen) →
      ProbOracleComp (fun _ : SigCoord CTHead M Com kLen => BitString kLen) Bool
  | r, signedLog, advSeen, st =>
    let mpk := spec.mpkOf msk
    let opk := spec.opkOf osk
    bindTrack (ProbOracleComp.simulate (sigSliceHandler a mpk H₀) (B (a, mpk, osk, st))) advSeen
      fun resp advSeen' =>
        match resp with
        | .forge mStar sigStar =>
          let xStar : SigCoord CTHead M Com kLen := ⟨sigStar.ct, mStar, sigStar.com⟩
          ProbOracleComp.query xStar >>= fun c =>
            pure (spec.verifyProof mpk opk sigStar.ct mStar sigStar.com c sigStar.resp &&
              traceOpenOk spec a osk H₀ signedLog mStar sigStar.ct &&
              !decide (xStar ∈ advSeen'))
        | .sign id m st' =>
          match r with
          | 0 => pure false
          | r' + 1 =>
            ProbOracleComp.sample ($ᵗ Rnd) >>= fun rSig =>
            ProbOracleComp.sample ($ᵗ ComRnd) >>= fun rho =>
              let pad := H₀ (a, .enc opk rSig)
              let ct : OpenerCiphertext CTHead kLen := ⟨spec.encHead opk rSig, id + pad⟩
              let com := spec.commit mpk opk id (spec.issue msk id) rSig rho
              ProbOracleComp.query ⟨ct, m, com⟩ >>= fun c =>
                let z := spec.respond mpk opk id (spec.issue msk id) rSig rho ct m c
                traceGapSliceLoop spec a msk osk H₀ B r' ((id, m) :: signedLog) advSeen'
                  (some (st', ⟨ct, com, z⟩))

private theorem run_traceCheckM_plantSig [DecidableEq Salt] [DecidableEq MPK] [DecidableEq CTHead]
    [DecidableEq M]
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (a : Salt) (mpk : MPK) (osk : OSK)
    (H₀ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen → BitString kLen)
    (f : SigCoord CTHead M Com kLen → BitString kLen)
    (signedLog : List (BitString kLen × M)) (mStar : M)
    (sigStar : SaltedGroupSig CTHead Com Resp kLen) :
    (saltedGroupSigTraceCheckM spec mpk osk a signedLog mStar sigStar).run
        (fun d => pure (plantSigOracle a mpk H₀ f d)) =
      pure (spec.verifyProof mpk (spec.opkOf osk) sigStar.ct mStar sigStar.com
          (f ⟨sigStar.ct, mStar, sigStar.com⟩) sigStar.resp &&
        traceOpenOk spec a osk H₀ signedLog mStar sigStar.ct) := by
  rcases sigStar with ⟨ct, com, resp⟩
  simp only [saltedGroupSigTraceCheckM, saltedGroupSigVerifyM, traceOpenOk, plantSigOracle,
    run_bind, run_query, pure_bind, and_self, ↓reduceIte]
  cases hok : spec.verifyProof mpk (spec.opkOf osk) ct mStar com (f ⟨ct, mStar, com⟩) resp with
  | false => simp
  | true =>
    simp only [Bool.true_and]
    by_cases hh : spec.encHead (spec.opkOf osk) (spec.decHead osk ct.head) = ct.head
    · simp [hh]
    · simp [hh]

/-- Running `traceGapSliceLoop` against `f` equals `fun wb => wb.1 && !wb.2` mapped over
`traceJointLoop` against `plantSigOracle a (spec.mpkOf msk) H0 f`. -/
public theorem run_traceGapSliceLoop_eq [Fintype Rnd] [Nonempty Rnd]
    [Fintype ComRnd] [Nonempty ComRnd]
    [DecidableEq Salt] [DecidableEq OPK] [DecidableEq Rnd] [DecidableEq MPK]
    [DecidableEq CTHead] [DecidableEq M] [DecidableEq Com]
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (a : Salt) (msk : MSK) (osk : OSK)
    (H₀ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen → BitString kLen)
    (f : SigCoord CTHead M Com kLen → BitString kLen)
    (B : SaltedGroupSigTraceOnline Salt MPK OPK OSK Rnd CTHead M Com Resp State kLen) :
    ∀ (r : ℕ) (signedLog : List (BitString kLen × M))
      (advSeen : List (SigCoord CTHead M Com kLen))
      (advLog : List (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen × BitString kLen))
      (st : Option (State × SaltedGroupSig CTHead Com Resp kLen)),
      (∀ x : SigCoord CTHead M Com kLen, decide (x ∈ advSeen) =
        advLog.any fun entry => decide (entry.1 = sigEmbed a (spec.mpkOf msk) x)) →
      (traceGapSliceLoop spec a msk osk H₀ B r signedLog advSeen st).run
          (fun x => pure (f x)) =
        (fun wb => wb.1 && !wb.2) <$>
          ((traceJointLoop spec a msk osk B r signedLog advLog st).run
            fun d => pure (plantSigOracle a (spec.mpkOf msk) H₀ f d))
  | r, signedLog, advSeen, advLog, st, hseen => by
    let plantH := plantSigOracle a (spec.mpkOf msk) H₀ f
    let k₂ (resp : SaltedGroupSigTraceAction CTHead Com Resp M State kLen)
        (log' : List (SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen × BitString kLen)) :
        ProbComp Bool :=
      (fun wb : Bool × Bool => wb.1 && !wb.2) <$>
        ((match resp with
          | .forge mStar sigStar => do
            let win ← saltedGroupSigTraceCheckM spec (spec.mpkOf msk) osk a signedLog mStar sigStar
            let queried := log'.any fun entry =>
              decide (entry.1 = (a, SaltedGroupSigInput.sig (spec.mpkOf msk) sigStar.ct mStar
                sigStar.com))
            return (win, queried)
          | .sign id m st' =>
            match r with
            | 0 => return (false, false)
            | r' + 1 => do
              let rSig ← ProbOracleComp.sample ($ᵗ Rnd)
              let rho ← ProbOracleComp.sample ($ᵗ ComRnd)
              let sig ← saltedGroupSigSignM spec (spec.mpkOf msk) (spec.opkOf osk) a id
                (spec.issue msk id) rSig rho m
              traceJointLoop spec a msk osk B r' ((id, m) :: signedLog) log'
                (some (st', sig))).run fun d => pure (plantH d))
    have hlog_eq : (fun q s => ((logHandler q).run s).run fun d => pure (plantH d)) =
        fun q s => pure (plantH q, s ++ [(q, plantH q)]) := by
      funext q s
      simp [logHandler, StateT.run]
    unfold traceGapSliceLoop traceJointLoop
    rw [run_bind, map_bind, run_simulateState, hlog_eq]
    refine run_bindTrack_simulate_eq_runState (sigEmbed a (spec.mpkOf msk))
      (sigEmbed_injective a (spec.mpkOf msk)) (sigSliceHandler a (spec.mpkOf msk) H₀)
      (plantSigOracle a (spec.mpkOf msk) H₀ f) f
      (fun x => by
        rcases x with ⟨ct, m, com⟩
        simp [sigEmbed, sigSliceHandler, plantSigOracle])
      (fun d hne => by
        rcases d with ⟨a', ⟨opk', r'⟩ | ⟨mpk', ct, m, com⟩⟩
        · simp [sigSliceHandler, plantSigOracle]
        · have h : ¬ (a' = a ∧ mpk' = spec.mpkOf msk) := fun ⟨ha, hmpk⟩ =>
            hne ⟨ct, m, com⟩ (by simp [sigEmbed, ha, hmpk])
          simp [sigSliceHandler, plantSigOracle, h])
      (B (a, spec.mpkOf msk, osk, st)) _ k₂ advSeen advLog hseen fun resp seen' log' hseen' => ?_
    dsimp only [k₂, plantH]
    cases resp with
    | forge mStar sigStar =>
      simp only [run_bind, run_query, run_pure, pure_bind, map_pure, run_traceCheckM_plantSig]
      rw [hseen' ⟨sigStar.ct, mStar, sigStar.com⟩]
      rfl
    | sign id m st' =>
      cases r with
      | zero => simp [run_pure]
      | succ r' =>
        simp only [run_bind, run_sample, run_query, pure_bind, map_bind, run_saltedGroupSigSignM,
          saltedGroupSigSign, plantSigOracle, and_self, ↓reduceIte]
        refine congrArg (($ᵗ Rnd) >>= ·) (funext fun rSig =>
          congrArg (($ᵗ ComRnd) >>= ·) (funext fun rho => ?_))
        exact run_traceGapSliceLoop_eq spec a msk osk H₀ f B r' ((id, m) :: signedLog)
          seen' log' _ hseen'

end Cslib.Crypto.AIROM.SaltedGroupSig
