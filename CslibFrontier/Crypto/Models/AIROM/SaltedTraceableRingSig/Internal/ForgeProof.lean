/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Games
public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.SaltEngine
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.ForkEngine
import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.TwoChan
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind

/-!
# Internal Adaptive-Unforgeability Reduction Helpers for Salted TRS

Internal proof scaffolding (not re-exported from the public umbrella `SaltedTraceableRingSig.lean`)
supplying the two-channel adapter, trapdoor-free DLog extraction body, and pointwise forking bound
for `CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Forge`.
-/

namespace Cslib.Crypto.AIROM.SaltedTraceableRingSig

open Cslib.Probability Cslib.ProbOracleComp Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SigmaProtocol
open scoped ENNReal Probability

section ForgeHelpers

variable {Salt Issue M G State : Type} {q n : ℕ}
  [DecidableEq Salt] [DecidableEq Issue] [DecidableEq M]
  [AddCommGroup G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime]

private def forgeEmptyChal (i₀ : Issue) (m₀ : M) : SaltedTRSChalQuery Issue M G n :=
  ⟨⟨i₀, fun _ => 0⟩, m₀, 0, fun _ => 0, fun _ => 0⟩

private def forgeEmptySig : SaltedTRSSig G q n := ⟨0, fun _ => 0, fun _ => 0⟩

private def forgeTwoChanLoop (i₀ : Issue) (m₀ : M) (g : G) (a : Salt) (ring : Fin n → G)
    (Hbase : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (B : SaltedTRSForgeOnline Salt Issue M G State q n) :
    ℕ → Option (State × SaltedTRSSig G q n) →
      ProbOracleComp (TrsTwoChan Issue M G q n)
        (Option (Issue × M) × (SaltedTRSChalQuery Issue M G n × SaltedTRSSig G q n))
  | 0, st => do
    match ← ProbOracleComp.simulate (routeToTwoChan a Hbase f₁) (B ⟨a, ring, st⟩) with
    | .sign _ _ _ _ => pure (none, (forgeEmptyChal i₀ m₀, forgeEmptySig))
    | .forge issue m sig =>
      let tag : SaltedTRSTag Issue G n := ⟨issue, ring⟩
      let ch : SaltedTRSChalQuery Issue M G n :=
        ⟨tag, m, sig.a1, trsCommitG g tag sig,
          trsCommitH (trsTagBase Hbase a tag) (trsMsgBase Hbase a tag m) sig⟩
      pure (some (issue, m), (ch, sig))
  | r + 1, st => do
    match ← ProbOracleComp.simulate (routeToTwoChan a Hbase f₁) (B ⟨a, ring, st⟩) with
    | .forge issue m sig =>
      let tag : SaltedTRSTag Issue G n := ⟨issue, ring⟩
      let ch : SaltedTRSChalQuery Issue M G n :=
        ⟨tag, m, sig.a1, trsCommitG g tag sig,
          trsCommitH (trsTagBase Hbase a tag) (trsMsgBase Hbase a tag m) sig⟩
      pure (some (issue, m), (ch, sig))
    | .sign issue j m st' => do
      let sig ← ProbOracleComp.query
        (Sum.inl ⟨⟨issue, ring⟩, j, m⟩ : SaltedTRSSignReq Issue M G n ⊕ _)
      forgeTwoChanLoop i₀ m₀ g a ring Hbase f₁ B r (some (st', sig))

private def forgeCheck (g : G) (ring : Fin n → G) (tagBase : SaltedTRSTag Issue G n → G)
    (msgBase : SaltedTRSTag Issue G n → M → G) :
    ForkingReduction.Check (Option (Issue × M)) (SaltedTRSChalQuery Issue M G n) (ZMod q)
      (SaltedTRSSig G q n) (SaltedTRSChalQuery Issue M G n) (Issue × M) where
  point _ ch := ch
  accepts cm ch c sig :=
    match cm with
    | none => false
    | some (issue, m) =>
      let tag : SaltedTRSTag Issue G n := ⟨issue, ring⟩
      decide (ch = ⟨tag, m, sig.a1, trsCommitG g tag sig,
        trsCommitH (tagBase tag) (msgBase tag m) sig⟩ ∧ ∑ i : Fin n, sig.chal i = c)
  fresh _ ch log := decide ((ch.tag.issue, ch.msg) ∉ log)

private def extractDLogFromFork (r : Fin n → ZMod q)
    (sig₁ sig₂ : SaltedTRSSig G q n) : Option (ZMod q) :=
  ((List.finRange n).find? fun i => decide (sig₁.chal i ≠ sig₂.chal i)).map fun i =>
    (sig₁.resp i - sig₂.resp i) * (sig₂.chal i - sig₁.chal i)⁻¹ - r i

/-- Per-sample trapdoor-free DLog extraction PMF inside `saltedTrsForgeDLogGame`. -/
public noncomputable def forgeForkExtract [Fintype G] (i₀ : Issue) (m₀ : M) (g : G)
    (qSign T : ℕ) (B : SaltedTRSForgeOnline Salt Issue M G State q n)
    (a : Salt) (xStar : ZMod q) (r : Fin n → ZMod q)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1 h1s : SaltedTRSTag Issue G n → ZMod q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G) : PMF Bool :=
  let ring : Fin n → G := fun j => xStar • g + r j • g
  let Hbase := plantTag a H₀ (fun t => h1 t • g) h1s
  let prog := forgeTwoChanLoop i₀ m₀ g a ring Hbase f₁ B qSign none
  let κ := forgeCheck (q := q) g ring (trsTagBase Hbase a) (trsMsgBase Hbase a)
  (trsForkPMF g (trsTagBase Hbase a) (trsMsgBase Hbase a)
    (trsSimSlope h1 (trsMsgBase Hbase a))
    (fun req => (req.tag.issue, req.msg)) κ prog qSign ((qSign + 1) * T)).map fun
      | none => false
      | some (_, ((_, o₁), _), ((_, o₂), _)) =>
        extractDLogFromFork r o₁.response o₂.response == some xStar

/-- Salt-indexed body of `saltedTrsForgeDLogGame`. -/
@[expose] public noncomputable def forgeDLogOfSalt [Fintype Salt] [Fintype Issue] [Fintype M]
    [Fintype G] {P : ℕ} (i₀ : Issue) (m₀ : M) (g : G) (qSign T : ℕ)
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    (B : SaltedTRSForgeOnline Salt Issue M G State q n) (a : Salt) : PMF Bool :=
  (PMF.uniformOfFintype (ZMod q)).bind fun xStar =>
    (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun r =>
      O.toPMF.bind fun H₀ =>
        (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1 =>
          (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1s =>
            (uniformOracle (SaltedTRSChalQuery Issue M G n) G).bind fun f₁ =>
              forgeForkExtract i₀ m₀ g qSign T B a xStar r H₀ h1 h1s f₁

omit [DecidableEq Issue] [DecidableEq M] [DecidableEq G] in
private theorem isCostBounded_sign_forgeTwoChanLoop (i₀ : Issue) (m₀ : M) (g : G) (a : Salt)
    (ring : Fin n → G) (Hbase : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (B : SaltedTRSForgeOnline Salt Issue M G State q n) :
    ∀ (r : ℕ) (st : Option (State × SaltedTRSSig G q n)),
      OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0)))
        (forgeTwoChanLoop i₀ m₀ g a ring Hbase f₁ B r st) r
  | 0, st =>
    ((isCostBounded_sign_routeToTwoChan a Hbase f₁ (B ⟨a, ring, st⟩)).bind (m := 0) fun act => by
      cases act <;> exact OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  | r + 1, st =>
    let cost : ℕ ⊕ (SaltedTRSSignReq Issue M G n ⊕ SaltedTRSChalQuery Issue M G n) → ℕ :=
      Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0))
    ((isCostBounded_sign_routeToTwoChan a Hbase f₁ (B ⟨a, ring, st⟩)).bind (cost := cost)
      (m := r + 1) fun act => by
        cases act with
        | forge => exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
        | sign issue j m st' =>
          have hq : OracleComp.IsCostBounded cost
              (OracleComp.query (Sum.inr (Sum.inl ⟨⟨issue, ring⟩, j, m⟩)) >>=
                fun sig => forgeTwoChanLoop i₀ m₀ g a ring Hbase f₁ B r (some (st', sig)))
              (r + cost (Sum.inr (Sum.inl ⟨⟨issue, ring⟩, j, m⟩))) :=
            OracleComp.IsCostBounded.liftBind _ _ r fun sig =>
              isCostBounded_sign_forgeTwoChanLoop i₀ m₀ g a ring Hbase f₁ B r (some (st', sig))
          exact hq.mono (by simp [cost])).mono (by omega)

omit [DecidableEq Issue] [DecidableEq M] [DecidableEq G] in
private theorem isCostBounded_chal_forgeTwoChanLoop (i₀ : Issue) (m₀ : M) (g : G) (a : Salt)
    (ring : Fin n → G) (Hbase : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G) {T : ℕ}
    {B : SaltedTRSForgeOnline Salt Issue M G State q n} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × SaltedTRSSig G q n)),
      OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1)))
        (forgeTwoChanLoop i₀ m₀ g a ring Hbase f₁ B r st) ((r + 1) * T)
  | 0, st =>
    ((isCostBounded_chal_routeToTwoChan a Hbase f₁ (hB _)).bind (m := 0) fun act => by
      cases act <;> exact OracleComp.IsCostBounded.pure _ 0).mono (by simp)
  | r + 1, st =>
    let cost : ℕ ⊕ (SaltedTRSSignReq Issue M G n ⊕ SaltedTRSChalQuery Issue M G n) → ℕ :=
      Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))
    ((isCostBounded_chal_routeToTwoChan a Hbase f₁ (hB _)).bind (cost := cost)
      (m := (r + 1) * T) fun act => by
        cases act with
        | forge => exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
        | sign issue j m st' =>
          have hq : OracleComp.IsCostBounded cost
              (OracleComp.query (Sum.inr (Sum.inl ⟨⟨issue, ring⟩, j, m⟩)) >>=
                fun sig => forgeTwoChanLoop i₀ m₀ g a ring Hbase f₁ B r (some (st', sig)))
              ((r + 1) * T + cost (Sum.inr (Sum.inl ⟨⟨issue, ring⟩, j, m⟩))) :=
            OracleComp.IsCostBounded.liftBind _ _ ((r + 1) * T) fun sig =>
              isCostBounded_chal_forgeTwoChanLoop i₀ m₀ g a ring Hbase f₁ hB r (some (st', sig))
          exact hq.mono (by simp [cost])).mono (by ring_nf; omega)

private theorem rejectsProgrammed_forgeCheck (g : G) (ring : Fin n → G)
    (tagBase : SaltedTRSTag Issue G n → G) (msgBase : SaltedTRSTag Issue G n → M → G)
    (slopeOf : SaltedTRSSignReq Issue M G n → G) :
    ForkingReduction.RejectsProgrammed
      (trsForkSigner (q := q) g tagBase msgBase slopeOf fun req => (req.tag.issue, req.msg))
      (forgeCheck g ring tagBase msgBase) := by
  intro _ req x _ l hstep _ ch log hpt hmem
  simp only [trsForkSigner, Option.some.injEq, Prod.mk.injEq] at hstep
  obtain ⟨rfl, _, rfl⟩ := hstep
  simp only [forgeCheck] at hpt ⊢
  rw [hpt]
  simp [hmem]

private theorem finishGame_forge_eq (g : G) (a : Salt) (ring : Fin n → G)
    (Hbase : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G) (issue : Issue) (m : M) (sig : SaltedTRSSig G q n)
    (log : List (Issue × M)) (cache : List (SaltedTRSChalQuery Issue M G n × ZMod q)) :
    (ProbOracleComp.runWith
      (memoize fun _ : SaltedTRSChalQuery Issue M G n => PMF.uniformOfFintype (ZMod q))
      (ProbOracleComp.simulate (routeChalSnd a Hbase f₁)
        (saltedTrsVerifyComp g a ⟨issue, ring⟩ m sig >>= fun ok =>
          pure (ok && decide ((issue, m) ∉ log)))) cache).map Prod.fst =
      ForkingReduction.finishGame (forgeCheck g ring (trsTagBase Hbase a) (trsMsgBase Hbase a))
        ((some (issue, m), (⟨⟨issue, ring⟩, m, sig.a1, trsCommitG g ⟨issue, ring⟩ sig,
          trsCommitH (trsTagBase Hbase a ⟨issue, ring⟩)
            (trsMsgBase Hbase a ⟨issue, ring⟩ m) sig⟩, sig)), (cache, log)) := by
  simp only [saltedTrsVerifyComp, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    routeChalSnd, ↓reduceIte, ProbOracleComp.simulate_pure, pure_bind,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, ForkingReduction.finishGame, forgeCheck, ROMSignature.oracle,
    trsTagBase, trsMsgBase, pmf_norm, Prod.map, id_eq, true_and]
  refine congrArg (PMF.map · _) (funext fun ⟨c, _⟩ => ?_)
  exact congrArg (· && decide ((issue, m) ∉ log)) (decide_eq_decide.mpr eq_comm)

private theorem runWith_forgeTwoChanLoop_eq (i₀ : Issue) (m₀ : M) (g : G) (a : Salt)
    (sk : Fin n → ZMod q) (Hbase : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (f₁ : SaltedTRSChalQuery Issue M G n → G)
    (skOf : SaltedTRSSignReq Issue M G n → ZMod q)
    (hskOf : ∀ req, req.tag.ring = (fun j => sk j • g) → skOf req = sk req.signer)
    (B : SaltedTRSForgeOnline Salt Issue M G State q n) :
    ∀ (r : ℕ) (log : List (Issue × M)) (st : Option (State × SaltedTRSSig G q n))
      (cache : List (SaltedTRSChalQuery Issue M G n × ZMod q)),
      (ProbOracleComp.runWith
        (memoize fun _ : SaltedTRSChalQuery Issue M G n => PMF.uniformOfFintype (ZMod q))
        (ProbOracleComp.simulate (routeChalSnd a Hbase f₁)
          (saltedTrsForgeLoop g a sk B r log st)) cache).map Prod.fst =
        (ProbOracleComp.runWith
          (trsRealLazyHandler g (trsTagBase Hbase a) (trsMsgBase Hbase a) skOf
            fun req => (req.tag.issue, req.msg))
          (forgeTwoChanLoop i₀ m₀ g a (fun j => sk j • g) Hbase f₁ B r st) (cache, log)).bind
          (ForkingReduction.finishGame
            (forgeCheck g (fun j => sk j • g) (trsTagBase Hbase a) (trsMsgBase Hbase a)))
  | 0, log, st, cache => by
    simp only [saltedTrsForgeLoop, forgeTwoChanLoop, ProbOracleComp.simulate_bind,
      ProbOracleComp.runWith_bind, runWith_trsRealLazy_routeToTwoChan, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun ⟨act, c₁⟩ => ?_)
    cases act with
    | sign =>
      simp only [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure,
        ForkingReduction.finishGame, forgeCheck, Bool.false_and, pmf_norm]
      exact ((PMF.bind_pure_comp _ _).symm.trans (PMF.bind_const _ _)).symm
    | forge issue m sig =>
      simpa [ProbOracleComp.runWith_pure, pmf_norm] using
        finishGame_forge_eq g a (fun j => sk j • g) Hbase f₁ issue m sig log c₁
  | r + 1, log, st, cache => by
    simp only [saltedTrsForgeLoop, forgeTwoChanLoop, ProbOracleComp.simulate_bind,
      ProbOracleComp.runWith_bind, runWith_trsRealLazy_routeToTwoChan, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun ⟨act, c₁⟩ => ?_)
    cases act with
    | forge issue m sig =>
      simpa [ProbOracleComp.runWith_pure, pmf_norm] using
        finishGame_forge_eq g a (fun j => sk j • g) Hbase f₁ issue m sig log c₁
    | sign issue j m st' =>
      simp only [ProbOracleComp.simulate_bind, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, pmf_norm]
      rw [runWith_trsRealLazy_sign_eq (f₁ := f₁), hskOf ⟨⟨issue, fun k => sk k • g⟩, j, m⟩ rfl]
      simp only [pmf_norm]
      exact congrArg (PMF.bind _) (funext fun ⟨sig, c₂⟩ =>
        runWith_forgeTwoChanLoop_eq i₀ m₀ g a sk Hbase f₁ skOf hskOf B r
          ((issue, m) :: log) (some (st', sig)) c₂)

private theorem extractDLogFromFork_eq_some {g : G}
    (hg : Function.Injective fun w : ZMod q => w • g) (xStar : ZMod q) (r : Fin n → ZMod q)
    (tagBase : SaltedTRSTag Issue G n → G) (msgBase : SaltedTRSTag Issue G n → M → G)
    {cm₁ cm₂ : Option (Issue × M)} {ch₁ ch₂ : SaltedTRSChalQuery Issue M G n}
    {c₁ c₂ : ZMod q} {sig₁ sig₂ : SaltedTRSSig G q n}
    (hch : ch₁ = ch₂) (hcne : c₁ ≠ c₂)
    (h1 : (forgeCheck g (fun j => xStar • g + r j • g) tagBase msgBase).accepts cm₁ ch₁ c₁ sig₁ =
      true)
    (h2 : (forgeCheck g (fun j => xStar • g + r j • g) tagBase msgBase).accepts cm₂ ch₂ c₂ sig₂ =
      true) :
    extractDLogFromFork r sig₁ sig₂ = some xStar := by
  subst hch
  cases cm₁ with
  | none => simp [forgeCheck] at h1
  | some im₁ =>
    cases cm₂ with
    | none => simp [forgeCheck] at h2
    | some im₂ =>
      simp only [forgeCheck, decide_eq_true_eq] at h1 h2
      injection h1.1.symm.trans h2.1 with _ _ _ hG _
      obtain ⟨i, hi, hne⟩ := find_distinct_chal (show ∑ k, sig₁.chal k ≠ ∑ k, sig₂.chal k by
        rwa [h1.2, h2.2])
      have hsmul : ((sig₁.resp i - sig₂.resp i) * (sig₂.chal i - sig₁.chal i)⁻¹) • g =
          (xStar + r i) • g := by
        rw [add_smul]
        exact (schnorr_extract_eq (congrFun hG i) hne).symm
      unfold extractDLogFromFork
      rw [hi, Option.map_some, hg hsmul, add_sub_cancel_right]

/-- Pointwise (fixed `(a, xStar, r, H0, h1, h1s, f1)`) HVZK + forking bound for adaptive
unforgeability. -/
public theorem forge_pointwise_le [Fintype Issue] [Fintype M] [Fintype G]
    (i₀ : Issue) (m₀ : M) (hnq : n < q) {g : G}
    (hg : Function.Bijective fun w : ZMod q => w • g) (qSign T : ℕ)
    (B : SaltedTRSForgeOnline Salt Issue M G State q n) (hB : ∀ c, (B c).IsQueryBounded T)
    (a : Salt) (xStar : ZMod q) (r : Fin n → ZMod q)
    (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (h1 h1s : SaltedTRSTag Issue G n → ZMod q) (f₁ : SaltedTRSChalQuery Issue M G n → G) :
    let Hbase := plantTag a H₀ (fun t => h1 t • g) h1s
    let Qro := (qSign + 1) * T
    Pr[(uniformOracle (SaltedTRSChalQuery Issue M G n) (ZMod q)).bind fun f₂ =>
      ProbComp.eval ((saltedTrsForgeLoop g a (fun j => xStar + r j) B qSign [] none).run
        fun d => pure (plantChal a Hbase f₁ f₂ d))] ≤
      ((qSign * (qSign + Qro) + (Qro + 1) : ℕ) : ℝ) / (q : ℝ) +
        Real.sqrt (((Qro + 1 : ℕ) : ℝ) *
          Pr[forgeForkExtract i₀ m₀ g qSign T B a xStar r H₀ h1 h1s f₁]) := by
  intro Hbase Qro
  have hg0 : g ≠ 0 := bijective_smul_ne_zero hg
  let skOf := trsSkOf (Issue := Issue) (M := M) (n := n) hg
  have hpk := trsSkOf_spec (Issue := Issue) (M := M) (n := n) hg
  have hskOf : ∀ req, req.tag.ring = (fun j => (xStar + r j) • g) →
      skOf req = xStar + r req.signer := fun req hreq =>
    hg.injective ((hpk req).symm.trans (congrFun hreq req.signer))
  let ring : Fin n → G := fun j => xStar • g + r j • g
  have hring : (fun j => (xStar + r j) • g) = ring := funext fun j => add_smul xStar (r j) g
  have hrew : ∀ f₂, ProbComp.eval ((saltedTrsForgeLoop g a (fun j => xStar + r j) B qSign []
      none).run fun d => pure (plantChal a Hbase f₁ f₂ d)) =
      ProbComp.eval ((ProbOracleComp.simulate (routeChalSnd a Hbase f₁)
        (saltedTrsForgeLoop g a (fun j => xStar + r j) B qSign [] none)).run
        fun ch => pure (f₂ ch)) :=
    fun f₂ => congrArg ProbComp.eval (run_simulate_routeChalSnd a Hbase f₁ f₂ _).symm
  simp_rw [hrew]
  rw [bind_uniform_eq_memoize, runWith_forgeTwoChanLoop_eq i₀ m₀ g a _ Hbase f₁ skOf hskOf B]
  simp only [hring]
  let κ := forgeCheck (q := q) g ring (trsTagBase Hbase a) (trsMsgBase Hbase a)
  let prog := forgeTwoChanLoop i₀ m₀ g a ring Hbase f₁ B qSign none
  have hrej := rejectsProgrammed_forgeCheck (q := q) g ring (trsTagBase Hbase a)
    (trsMsgBase Hbase a) (trsSimSlope (q := q) h1 (trsMsgBase Hbase a))
  have hfk_le : (trsForkPMF g (trsTagBase Hbase a) (trsMsgBase Hbase a)
      (trsSimSlope h1 (trsMsgBase Hbase a)) (fun req => (req.tag.issue, req.msg)) κ prog qSign
      Qro).map Option.isSome true ≤
      (forgeForkExtract i₀ m₀ g qSign T B a xStar r H₀ h1 h1s f₁ true) := by
    rw [forgeForkExtract, ← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun opt hmem => ?_
    rcases opt with _ | ⟨j, ⟨⟨p₁, o₁⟩, qs₁⟩, ⟨⟨p₂, o₂⟩, qs₂⟩⟩
    · rfl
    · obtain ⟨_, -, hpt, hcne, ha₁, ha₂⟩ := ForkingReduction.exists_of_mem_support_fork
        (trsForkSigner (q := q) g (trsTagBase Hbase a) (trsMsgBase Hbase a)
          (trsSimSlope h1 (trsMsgBase Hbase a)) fun req => (req.tag.issue, req.msg))
        (fun _ => κ) (fun _ => hrej) _ _ hmem
      simp [extractDLogFromFork_eq_some hg.injective xStar r _ _ hpt hcne ha₁ ha₂]
  have hbd := trsRealLazy_finishGame_le_fork hnq hg0 (trsTagBase Hbase a) (trsMsgBase Hbase a)
    skOf (trsSimSlope h1 (trsMsgBase Hbase a)) (fun req => (req.tag.issue, req.msg)) hpk
    (fun req => trsSimSlope_eq_signSlope a H₀ h1 h1s req (hpk req)) κ hrej prog
    (isCostBounded_sign_forgeTwoChanLoop i₀ m₀ g a ring Hbase f₁ B qSign none)
    (isCostBounded_chal_forgeTwoChanLoop i₀ m₀ g a ring Hbase f₁ hB qSign none)
    (succ := (forgeForkExtract i₀ m₀ g qSign T B a xStar r H₀ h1 h1s f₁ true).toNNReal)
    (by simpa [ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] using hfk_le)
  exact hbd

end ForgeHelpers

end Cslib.Crypto.AIROM.SaltedTraceableRingSig
