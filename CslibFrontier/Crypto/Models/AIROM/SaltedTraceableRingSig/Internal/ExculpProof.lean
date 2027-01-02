/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Games
public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.ExculpBad
public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.SaltEngine
public import Mathlib.Analysis.Real.Sqrt
public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.ForkEngine
public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.TwoChan
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind

/-!
# Internal Adaptive-Exculpability Forking Helpers for Salted TRS

Internal proof scaffolding (not re-exported from the public umbrella `SaltedTraceableRingSig.lean`)
supplying the two-channel adapter, trapdoor-free DLog extraction body, and pointwise forking bound
for `CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Exculp`.
-/

namespace Cslib.Crypto.AIROM.SaltedTraceableRingSig

open Cslib.Probability Cslib.ProbOracleComp Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SigmaProtocol
open scoped ENNReal Probability

section ExculpForkHelpers

variable {Salt Issue M G State : Type} {q n : ℕ}
  [DecidableEq Salt] [DecidableEq Issue] [DecidableEq M]
  [AddCommGroup G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime]

/-- Placeholder challenge query for aborted exculpability runs. -/
@[expose] public def exculpEmptyChal (i₀ : Issue) (m₀ : M) : SaltedTRSChalQuery Issue M G n :=
  ⟨⟨i₀, fun _ => 0⟩, m₀, 0, fun _ => 0, fun _ => 0⟩

/-- Placeholder signature for aborted exculpability runs. -/
@[expose] public def exculpEmptySig : SaltedTRSSig G q n := ⟨0, fun _ => 0, fun _ => 0⟩

/-- Two-channel loop driving the trapdoor-free exculpability forking reduction. -/
@[expose] public def exculpTwoChanLoop (i₀ : Issue) (m₀ : M) (g : G) (a : Salt) (pkStar : G)
    (Hbase : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (B : SaltedTRSExculpOnline Salt Issue M G State q n) :
    ℕ → List (SaltedTRSTag Issue G n × M) → Option (State × SaltedTRSSig G q n) →
      ProbOracleComp (TrsTwoChan Issue M G q n)
        (Option (SaltedTRSTag Issue G n × Fin n × M) ×
          (SaltedTRSChalQuery Issue M G n × SaltedTRSSig G q n))
  | 0, log, st => do
    match ← ProbOracleComp.simulate (routeToTwoChan a Hbase f₁) (B ⟨a, pkStar, st⟩) with
    | .sign _ _ _ _ => pure (none, (exculpEmptyChal i₀ m₀, exculpEmptySig))
    | .frame tag iStar m₁ sig₁ m₂ sig₂ =>
      let (m, sig) := if (tag, m₁) ∉ log then (m₁, sig₁) else (m₂, sig₂)
      let ch : SaltedTRSChalQuery Issue M G n :=
        ⟨tag, m, sig.a1, trsCommitG g tag sig,
          trsCommitH (trsTagBase Hbase a tag) (trsMsgBase Hbase a tag m) sig⟩
      pure (some (tag, iStar, m), (ch, sig))
  | r + 1, log, st => do
    match ← ProbOracleComp.simulate (routeToTwoChan a Hbase f₁) (B ⟨a, pkStar, st⟩) with
    | .frame tag iStar m₁ sig₁ m₂ sig₂ =>
      let (m, sig) := if (tag, m₁) ∉ log then (m₁, sig₁) else (m₂, sig₂)
      let ch : SaltedTRSChalQuery Issue M G n :=
        ⟨tag, m, sig.a1, trsCommitG g tag sig,
          trsCommitH (trsTagBase Hbase a tag) (trsMsgBase Hbase a tag m) sig⟩
      pure (some (tag, iStar, m), (ch, sig))
    | .sign tag iStar m st' =>
      if tag.ring iStar = pkStar then do
        let sig ← ProbOracleComp.query
          (Sum.inl ⟨tag, iStar, m⟩ : SaltedTRSSignReq Issue M G n ⊕ _)
        exculpTwoChanLoop i₀ m₀ g a pkStar Hbase f₁ B r ((tag, m) :: log) (some (st', sig))
      else pure (none, (exculpEmptyChal i₀ m₀, exculpEmptySig))

/-- Final acceptance and freshness check for the exculpability forking reduction. -/
@[expose] public def exculpCheck (g : G) (pkStar : G) (h1 : SaltedTRSTag Issue G n → ZMod q)
    (tagBase : SaltedTRSTag Issue G n → G) (msgBase : SaltedTRSTag Issue G n → M → G) :
    ForkingReduction.Check (Option (SaltedTRSTag Issue G n × Fin n × M))
      (SaltedTRSChalQuery Issue M G n) (ZMod q) (SaltedTRSSig G q n)
      (SaltedTRSChalQuery Issue M G n) (SaltedTRSTag Issue G n × M) where
  point _ ch := ch
  accepts cm ch c sig :=
    match cm with
    | none => false
    | some (tag, iStar, m) =>
      let a0 := msgBase tag m
      decide (tag.ring iStar = pkStar ∧
        ch = ⟨tag, m, sig.a1, trsCommitG g tag sig, trsCommitH (tagBase tag) a0 sig⟩ ∧
        ∑ i : Fin n, sig.chal i = c ∧
        trsTagPoint q a0 sig.a1 iStar = h1 tag • pkStar ∧
        ∀ j : Fin n, j ≠ iStar →
          trsLineEval q iStar j a0 (h1 tag • tag.ring j) ≠ h1 tag • pkStar)
  fresh _ ch log := decide ((ch.tag, ch.msg) ∉ log)

/-- Extract the discrete logarithm at the first coordinate where two forked signatures differ. -/
@[expose] public def extractExculpDLog (sig₁ sig₂ : SaltedTRSSig G q n) : Option (ZMod q) :=
  ((List.finRange n).find? fun i => decide (sig₁.chal i ≠ sig₂.chal i)).map fun i =>
    (sig₁.resp i - sig₂.resp i) * (sig₂.chal i - sig₁.chal i)⁻¹

/-- Per-sample trapdoor-free DLog extraction PMF inside `saltedTrsExculpDLogGame`. -/
@[expose] public noncomputable def exculpForkExtract [Fintype G] (i₀ : Issue) (m₀ : M) (g : G)
    (qSign T : ℕ) (B : SaltedTRSExculpOnline Salt Issue M G State q n)
    (a : Salt) (skStar : ZMod q)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1 h1s : SaltedTRSTag Issue G n → ZMod q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G) : PMF Bool :=
  let pkStar := skStar • g
  let Hbase := plantTag a H₀ (fun t => h1 t • g) h1s
  let prog := exculpTwoChanLoop i₀ m₀ g a pkStar Hbase f₁ B qSign [] none
  let κ := exculpCheck g pkStar h1 (trsTagBase Hbase a) (trsMsgBase Hbase a)
  (trsForkPMF g (trsTagBase Hbase a) (trsMsgBase Hbase a)
    (trsSimSlope h1 (trsMsgBase Hbase a))
    (fun req => (req.tag, req.msg)) κ prog qSign ((qSign + 1) * T)).map fun
      | none => false
      | some (_, ((_, o₁), _), ((_, o₂), _)) =>
        extractExculpDLog o₁.response o₂.response == some skStar

/-- Salt-indexed body of `saltedTrsExculpDLogGame`. -/
@[expose] public noncomputable def exculpDLogOfSalt [Fintype Salt] [Fintype Issue] [Fintype M]
    [Fintype G] {P : ℕ} (i₀ : Issue) (m₀ : M) (g : G) (qSign T : ℕ)
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    (B : SaltedTRSExculpOnline Salt Issue M G State q n) (a : Salt) : PMF Bool :=
  (PMF.uniformOfFintype (ZMod q)).bind fun skStar =>
    O.toPMF.bind fun H₀ =>
      (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1 =>
        (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1s =>
          (uniformOracle (SaltedTRSChalQuery Issue M G n) G).bind fun f₁ =>
            exculpForkExtract i₀ m₀ g qSign T B a skStar H₀ h1 h1s f₁

private theorem isCostBounded_sign_exculpTwoChanLoop (i₀ : Issue) (m₀ : M) (g : G) (a : Salt)
    (pkStar : G) (Hbase : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (B : SaltedTRSExculpOnline Salt Issue M G State q n) :
    ∀ r log st,
      OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0)))
        (exculpTwoChanLoop i₀ m₀ g a pkStar Hbase f₁ B r log st) r
  | 0, _, st =>
    ((isCostBounded_sign_routeToTwoChan a Hbase f₁ (B ⟨a, pkStar, st⟩)).bind (m := 0)
      fun act => by cases act <;> exact OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  | r + 1, log, st =>
    let cost : ℕ ⊕ (SaltedTRSSignReq Issue M G n ⊕ SaltedTRSChalQuery Issue M G n) → ℕ :=
      Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0))
    ((isCostBounded_sign_routeToTwoChan a Hbase f₁ (B ⟨a, pkStar, st⟩)).bind (cost := cost)
      (m := r + 1) fun act => by
        cases act with
        | frame => exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
        | sign tag iStar m st' =>
          dsimp only; split_ifs
          · have hq : OracleComp.IsCostBounded cost
                (OracleComp.query (Sum.inr (Sum.inl ⟨tag, iStar, m⟩)) >>= fun sig =>
                  exculpTwoChanLoop i₀ m₀ g a pkStar Hbase f₁ B r ((tag, m) :: log)
                    (some (st', sig)))
                (r + cost (Sum.inr (Sum.inl ⟨tag, iStar, m⟩))) :=
              OracleComp.IsCostBounded.liftBind _ _ r fun sig =>
                isCostBounded_sign_exculpTwoChanLoop i₀ m₀ g a pkStar Hbase f₁ B r _ _
            exact hq.mono (by simp [cost])
          · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)).mono (by omega)

private theorem isCostBounded_chal_exculpTwoChanLoop (i₀ : Issue) (m₀ : M) (g : G) (a : Salt)
    (pkStar : G) (Hbase : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G) {T : ℕ}
    {B : SaltedTRSExculpOnline Salt Issue M G State q n} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ r log st,
      OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1)))
        (exculpTwoChanLoop i₀ m₀ g a pkStar Hbase f₁ B r log st) ((r + 1) * T)
  | 0, _, st =>
    ((isCostBounded_chal_routeToTwoChan a Hbase f₁ (hB _)).bind (m := 0)
      fun act => by cases act <;> exact OracleComp.IsCostBounded.pure _ 0).mono (by simp)
  | r + 1, log, st =>
    let cost : ℕ ⊕ (SaltedTRSSignReq Issue M G n ⊕ SaltedTRSChalQuery Issue M G n) → ℕ :=
      Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))
    ((isCostBounded_chal_routeToTwoChan a Hbase f₁ (hB _)).bind (cost := cost)
      (m := (r + 1) * T) fun act => by
        cases act with
        | frame => exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
        | sign tag iStar m st' =>
          dsimp only; split_ifs
          · have hq : OracleComp.IsCostBounded cost
                (OracleComp.query (Sum.inr (Sum.inl ⟨tag, iStar, m⟩)) >>= fun sig =>
                  exculpTwoChanLoop i₀ m₀ g a pkStar Hbase f₁ B r ((tag, m) :: log)
                    (some (st', sig)))
                ((r + 1) * T + cost (Sum.inr (Sum.inl ⟨tag, iStar, m⟩))) :=
              OracleComp.IsCostBounded.liftBind _ _ ((r + 1) * T) fun sig =>
                isCostBounded_chal_exculpTwoChanLoop i₀ m₀ g a pkStar Hbase f₁ hB r _ _
            exact hq.mono (by simp [cost])
          · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)).mono (by ring_nf; omega)

private theorem rejectsProgrammed_exculpCheck (g : G) (pkStar : G)
    (h1 : SaltedTRSTag Issue G n → ZMod q)
    (tagBase : SaltedTRSTag Issue G n → G) (msgBase : SaltedTRSTag Issue G n → M → G)
    (slopeOf : SaltedTRSSignReq Issue M G n → G) :
    ForkingReduction.RejectsProgrammed
      (trsForkSigner (q := q) g tagBase msgBase slopeOf fun req => (req.tag, req.msg))
      (exculpCheck (q := q) g pkStar h1 tagBase msgBase) := by
  intro _ req x _ l hstep _ ch log hpt hmem
  simp only [trsForkSigner, Option.some.injEq, Prod.mk.injEq] at hstep
  obtain ⟨rfl, _, rfl⟩ := hstep
  simp only [exculpCheck] at hpt ⊢
  rw [hpt]
  simp [hmem]

private theorem finishGame_exculp_none (g : G) (pkStar : G)
    (h1 : SaltedTRSTag Issue G n → ZMod q) (tagBase : SaltedTRSTag Issue G n → G)
    (msgBase : SaltedTRSTag Issue G n → M → G) (i₀ : Issue) (m₀ : M)
    (cache : List (SaltedTRSChalQuery Issue M G n × ZMod q))
    (log : List (SaltedTRSTag Issue G n × M)) :
    PMF.pure false = ForkingReduction.finishGame (exculpCheck g pkStar h1 tagBase msgBase)
      ((none, (exculpEmptyChal i₀ m₀, exculpEmptySig)), (cache, log)) := by
  simp only [ForkingReduction.finishGame, exculpCheck, Bool.false_and]
  exact ((PMF.bind_pure_comp _ _).symm.trans (PMF.bind_const _ _)).symm

private theorem finishGame_exculp_eq (g : G) (a : Salt) (pkStar : G)
    (h1 : SaltedTRSTag Issue G n → ZMod q)
    (Hbase : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G) (log : List (SaltedTRSTag Issue G n × M))
    (tag : SaltedTRSTag Issue G n) (iStar : Fin n) (m : M) (sig : SaltedTRSSig G q n)
    (cache : List (SaltedTRSChalQuery Issue M G n × ZMod q)) :
    (ProbOracleComp.runWith
      (memoize fun _ : SaltedTRSChalQuery Issue M G n => PMF.uniformOfFintype (ZMod q))
      (ProbOracleComp.simulate (routeChalSnd a Hbase f₁) (do
        let hOut ← ProbOracleComp.query (a, .inl (.inl tag))
        let a0Out ← ProbOracleComp.query (a, .inl (.inr (tag, m)))
        let cOut ← ProbOracleComp.query (a, .inr ⟨tag, m, sig.a1, trsCommitG g tag sig,
          trsCommitH hOut.1 a0Out.1 sig⟩)
        pure (decide (tag.ring iStar = pkStar ∧ cOut.2 = ∑ i, sig.chal i ∧
          trsTagPoint q a0Out.1 sig.a1 iStar = h1 tag • pkStar ∧
          (∀ j : Fin n, j ≠ iStar →
            trsLineEval q iStar j a0Out.1 (h1 tag • tag.ring j) ≠ h1 tag • pkStar) ∧
          (tag, m) ∉ log)))) cache).map Prod.fst =
      ForkingReduction.finishGame (exculpCheck g pkStar h1 (trsTagBase Hbase a)
          (trsMsgBase Hbase a))
        ((some (tag, iStar, m), (⟨tag, m, sig.a1, trsCommitG g tag sig,
          trsCommitH (trsTagBase Hbase a tag) (trsMsgBase Hbase a tag m) sig⟩, sig)),
          (cache, log)) := by
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, routeChalSnd, ↓reduceIte,
    ProbOracleComp.simulate_pure, pure_bind, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    ForkingReduction.finishGame, exculpCheck, ROMSignature.oracle, trsTagBase, trsMsgBase,
    pmf_norm, Prod.map, id_eq, true_and]
  refine congrArg (PMF.map · _) (funext fun ⟨c, _⟩ => ?_)
  by_cases hf : (tag, m) ∉ log
  · simp only [hf, not_false_eq_true, and_true, decide_true, Bool.and_true]
    exact decide_eq_decide.mpr (by tauto)
  · simp only [hf, and_false, decide_false, Bool.and_false]

private theorem runWith_exculpTwoChanLoop_eq (i₀ : Issue) (m₀ : M) (g : G) (a : Salt)
    (skStar : ZMod q) (h1 : SaltedTRSTag Issue G n → ZMod q)
    (Hbase : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (skOf : SaltedTRSSignReq Issue M G n → ZMod q)
    (hskOf : ∀ req, req.tag.ring req.signer = skStar • g → skOf req = skStar)
    (B : SaltedTRSExculpOnline Salt Issue M G State q n) :
    ∀ r log st cache,
      (ProbOracleComp.runWith
        (memoize fun _ : SaltedTRSChalQuery Issue M G n => PMF.uniformOfFintype (ZMod q))
        (ProbOracleComp.simulate (routeChalSnd a Hbase f₁)
          (exculpLoopWith g a skStar B (exculpCheckGood g a (skStar • g) h1) r log st)) cache).map
        Prod.fst =
        (ProbOracleComp.runWith
          (trsRealLazyHandler g (trsTagBase Hbase a) (trsMsgBase Hbase a) skOf
            fun req => (req.tag, req.msg))
          (exculpTwoChanLoop i₀ m₀ g a (skStar • g) Hbase f₁ B r log st) (cache, log)).bind
          (ForkingReduction.finishGame (exculpCheck g (skStar • g) h1 (trsTagBase Hbase a)
            (trsMsgBase Hbase a)))
  | 0, log, st, cache => by
    simp only [exculpLoopWith, exculpTwoChanLoop, ProbOracleComp.simulate_bind,
      ProbOracleComp.runWith_bind, runWith_trsRealLazy_routeToTwoChan, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun ⟨act, c₁⟩ => ?_)
    cases act with
    | sign =>
      simpa only [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm] using
        finishGame_exculp_none g (skStar • g) h1 (trsTagBase Hbase a) (trsMsgBase Hbase a)
          i₀ m₀ c₁ log
    | frame tag iStar m₁ s₁ m₂ s₂ =>
      simp only [exculpCheckGood, ProbOracleComp.runWith_pure, pmf_norm]
      split_ifs <;> exact finishGame_exculp_eq g a (skStar • g) h1 Hbase f₁ log tag iStar _ _ c₁
  | r + 1, log, st, cache => by
    simp only [exculpLoopWith, exculpTwoChanLoop, ProbOracleComp.simulate_bind,
      ProbOracleComp.runWith_bind, runWith_trsRealLazy_routeToTwoChan, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun ⟨act, c₁⟩ => ?_)
    cases act with
    | frame tag iStar m₁ s₁ m₂ s₂ =>
      simp only [exculpCheckGood, ProbOracleComp.runWith_pure, pmf_norm]
      split_ifs <;> exact finishGame_exculp_eq g a (skStar • g) h1 Hbase f₁ log tag iStar _ _ c₁
    | sign tag iStar m st' =>
      dsimp only
      split_ifs with hpk
      · simp only [ProbOracleComp.simulate_bind, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_query, pmf_norm]
        rw [runWith_trsRealLazy_sign_eq (f₁ := f₁), hskOf ⟨tag, iStar, m⟩ hpk]
        simp only [pmf_norm]
        exact congrArg (PMF.bind _) (funext fun ⟨sig, c₂⟩ =>
          runWith_exculpTwoChanLoop_eq i₀ m₀ g a skStar h1 Hbase f₁ skOf hskOf B r
            ((tag, m) :: log) (some (st', sig)) c₂)
      · simpa only [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm] using
          finishGame_exculp_none g (skStar • g) h1 (trsTagBase Hbase a) (trsMsgBase Hbase a)
            i₀ m₀ c₁ log

private theorem extractExculpDLog_eq_some (hnq : n < q) {g : G}
    (hg : Function.Injective fun w : ZMod q => w • g) (skStar : ZMod q)
    (h1 : SaltedTRSTag Issue G n → ZMod q)
    (tagBase : SaltedTRSTag Issue G n → G) (msgBase : SaltedTRSTag Issue G n → M → G)
    (htag : ∀ tag, tagBase tag = h1 tag • g)
    {cm₁ cm₂ : Option (SaltedTRSTag Issue G n × Fin n × M)}
    {ch₁ ch₂ : SaltedTRSChalQuery Issue M G n} {c₁ c₂ : ZMod q}
    {sig₁ sig₂ : SaltedTRSSig G q n} (hch : ch₁ = ch₂) (hcne : c₁ ≠ c₂)
    (h₁ : (exculpCheck g (skStar • g) h1 tagBase msgBase).accepts cm₁ ch₁ c₁ sig₁ = true)
    (h₂ : (exculpCheck g (skStar • g) h1 tagBase msgBase).accepts cm₂ ch₂ c₂ sig₂ = true) :
    extractExculpDLog sig₁ sig₂ = some skStar := by
  subst hch
  rcases cm₁ with _ | ⟨tag₁, iStar₁, m₁⟩
  · simp [exculpCheck] at h₁
  rcases cm₂ with _ | ⟨tag₂, _, m₂⟩
  · simp [exculpCheck] at h₂
  simp only [exculpCheck, decide_eq_true_eq] at h₁ h₂
  obtain ⟨hring₁, hch₁, hsum₁, hline₁, hne₁⟩ := h₁
  obtain ⟨_, hch₂, hsum₂, _, _⟩ := h₂
  injection hch₁.symm.trans hch₂ with ht hm ha1 hG hH
  subst ht hm
  obtain ⟨k, hk, hne⟩ := find_distinct_chal (show ∑ i, sig₁.chal i ≠ ∑ i, sig₂.chal i by
    rwa [hsum₁, hsum₂])
  let x : ZMod q := (sig₁.resp k - sig₂.resp k) * (sig₂.chal k - sig₁.chal k)⁻¹
  have hxg : tag₁.ring k = x • g := schnorr_extract_eq (congrFun hG k) hne
  have hxh : trsTagPoint q (msgBase tag₁ m₁) sig₁.a1 k = x • tagBase tag₁ :=
    schnorr_extract_eq (by simpa only [trsCommitH, ha1] using congrFun hH k) hne
  have hki : k = iStar₁ := by
    by_contra hkne
    exact hne₁ k hkne ((trsTagPoint_eq_lineEval hnq iStar₁ k (tj := h1 tag₁ • tag₁.ring k)
      (by rw [hxh, htag, hxg, smul_comm])).symm.trans hline₁)
  unfold extractExculpDLog
  rw [hk, Option.map_some]
  exact congrArg some (hg (by dsimp only; rw [← hxg, hki, hring₁]))

/-- Pointwise HVZK + forking bound for the good-frame branch of adaptive exculpability. -/
public theorem exculp_good_pointwise_le [Fintype Issue] [Fintype M] [Fintype G]
    (i₀ : Issue) (m₀ : M) (hnq : n < q) {g : G}
    (hg : Function.Bijective fun w : ZMod q => w • g) (qSign T : ℕ)
    (B : SaltedTRSExculpOnline Salt Issue M G State q n) (hB : ∀ c, (B c).IsQueryBounded T)
    (a : Salt) (skStar : ZMod q)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1 h1s : SaltedTRSTag Issue G n → ZMod q) (f₁ : SaltedTRSChalQuery Issue M G n → G) :
    let Hbase := plantTag a H₀ (fun t => h1 t • g) h1s
    let Qro := (qSign + 1) * T
    Pr[(uniformOracle (SaltedTRSChalQuery Issue M G n) (ZMod q)).bind fun f₂ =>
      ProbComp.eval ((exculpLoopWith g a skStar B (exculpCheckGood g a (skStar • g) h1)
        qSign [] none).run fun d => pure (plantChal a Hbase f₁ f₂ d))] ≤
      ((qSign * (qSign + Qro) + (Qro + 1) : ℕ) : ℝ) / (q : ℝ) +
        Real.sqrt (((Qro + 1 : ℕ) : ℝ) *
          Pr[exculpForkExtract i₀ m₀ g qSign T B a skStar H₀ h1 h1s f₁]) := by
  intro Hbase Qro
  have hpk := trsSkOf_spec (Issue := Issue) (M := M) (n := n) hg
  have hskOf : ∀ req, req.tag.ring req.signer = skStar • g → trsSkOf hg req = skStar := fun req h =>
    hg.injective ((hpk req).symm.trans h)
  simp_rw [show ∀ f₂, ProbComp.eval ((exculpLoopWith g a skStar B
      (exculpCheckGood g a (skStar • g) h1) qSign [] none).run
        fun d => pure (plantChal a Hbase f₁ f₂ d)) =
      ProbComp.eval ((ProbOracleComp.simulate (routeChalSnd a Hbase f₁)
        (exculpLoopWith g a skStar B (exculpCheckGood g a (skStar • g) h1) qSign [] none)).run
        fun ch => pure (f₂ ch)) from
    fun f₂ => congrArg ProbComp.eval (run_simulate_routeChalSnd a Hbase f₁ f₂ _).symm]
  rw [bind_uniform_eq_memoize, runWith_exculpTwoChanLoop_eq i₀ m₀ g a skStar h1 Hbase f₁
    (trsSkOf hg) hskOf B]
  let κ := exculpCheck (q := q) g (skStar • g) h1 (trsTagBase Hbase a) (trsMsgBase Hbase a)
  let prog := exculpTwoChanLoop i₀ m₀ g a (skStar • g) Hbase f₁ B qSign [] none
  have hrej := rejectsProgrammed_exculpCheck (q := q) g (skStar • g) h1 (trsTagBase Hbase a)
    (trsMsgBase Hbase a) (trsSimSlope (q := q) h1 (trsMsgBase Hbase a))
  have hfk_le : (trsForkPMF g (trsTagBase Hbase a) (trsMsgBase Hbase a)
      (trsSimSlope h1 (trsMsgBase Hbase a)) (fun req => (req.tag, req.msg)) κ prog qSign
      Qro).map Option.isSome true ≤
      exculpForkExtract i₀ m₀ g qSign T B a skStar H₀ h1 h1s f₁ true := by
    rw [exculpForkExtract, ← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun opt hmem => ?_
    rcases opt with _ | ⟨_, ⟨⟨_, o₁⟩, _⟩, ⟨⟨_, o₂⟩, _⟩⟩
    · rfl
    · obtain ⟨_, -, hpt, hcne, ha₁, ha₂⟩ := ForkingReduction.exists_of_mem_support_fork
        (trsForkSigner (q := q) g (trsTagBase Hbase a) (trsMsgBase Hbase a)
          (trsSimSlope h1 (trsMsgBase Hbase a)) fun req => (req.tag, req.msg))
        (fun _ => κ) (fun _ => hrej) _ _ hmem
      simp [extractExculpDLog_eq_some hnq hg.injective skStar h1 _ _
        (fun tag => by simp [Hbase, trsTagBase, plantTag]) hpt hcne ha₁ ha₂]
  exact trsRealLazy_finishGame_le_fork hnq (bijective_smul_ne_zero hg) (trsTagBase Hbase a)
    (trsMsgBase Hbase a) (trsSkOf hg) (trsSimSlope h1 (trsMsgBase Hbase a))
    (fun req => (req.tag, req.msg)) hpk
    (fun req => trsSimSlope_eq_signSlope a H₀ h1 h1s req (hpk req)) κ hrej prog
    (isCostBounded_sign_exculpTwoChanLoop i₀ m₀ g a (skStar • g) Hbase f₁ B qSign [] none)
    (isCostBounded_chal_exculpTwoChanLoop i₀ m₀ g a (skStar • g) Hbase f₁ hB qSign [] none)
    (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hfk_le)

end ExculpForkHelpers

end Cslib.Crypto.AIROM.SaltedTraceableRingSig
