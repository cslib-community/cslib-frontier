/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Defs
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
public import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Algebra
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Uniform

/-!
# Internal HVZK Signing-Simulation Engine for Salted TRS

Internal proof scaffolding (not re-exported from the public umbrella `SaltedTraceableRingSig.lean`)
proving the generic two-channel adaptive HVZK signing-simulation hop shared by `Forge`, `Exculp`,
and `Anon`:

* `SaltedTRSSignReq`: uniform signing request `(tag, signer, msg)` for an arbitrary two-channel
  program `ProbOracleComp ((fun _ : Req => SaltedTRSSig G q n) +_o ChalQuery -> ZMod q) alpha`.
* `trsRealLazyHandler`: real two-channel handler answering `.inl req` by honest Chaum-Pedersen
  OR-signing against the lazy challenge oracle `memoize`, and `.inr ch` via `memoize`.
* `trsSimSignHandler`: secret-key-free simulated handler sampling `SaltedTRSSimCoins q n` and
  overwriting `cache` at `ch` with `sum i, sim.chal i`.
* `closeTo_trsRealLazy_trsSimSign`: proves
  `CloseTo (runWith trsRealLazyHandler prog ([], [])) (runWith trsSimSignHandler prog ([], []))
    ((qS * (qS + qH) : Nat) * (q : ENNReal)^(-1))`
  directly via `RandomOracle.closeTo_runWith_lazyProgramHandler_overwriteProgramHandler` and the
  exact bijection `saltedTrsSimSignEquiv`.
-/

namespace Cslib.Crypto.AIROM.SaltedTraceableRingSig

open Cslib.Probability Cslib.ProbOracleComp Cslib.RandomOracle
open scoped ENNReal

/-- Generic signing request for the two-channel HVZK simulation engine. -/
@[ext] public structure SaltedTRSSignReq (Issue M G : Type) (n : ℕ) : Type where
  /-- Issue tag `L = (issue, ring)`. -/
  tag : SaltedTRSTag Issue G n
  /-- Signer index inside `tag.ring`. -/
  signer : Fin n
  /-- Message being signed. -/
  msg : M

section SimHop

variable {Issue M G Log α : Type} {q n : ℕ}
  [DecidableEq Issue] [DecidableEq M] [AddCommGroup G] [DecidableEq G]
  [Module (ZMod q) G] [Fact q.Prime]

/-- Two-channel oracle specification: `.inl req` returns a signature, `.inr ch` returns a challenge
scalar `ZMod q`. -/
public abbrev TrsTwoChan (Issue M G : Type) (q n : ℕ) :
    SaltedTRSSignReq Issue M G n ⊕ SaltedTRSChalQuery Issue M G n → Type :=
  (fun _ : SaltedTRSSignReq Issue M G n => SaltedTRSSig G q n) ⊕ₒ
    (fun _ : SaltedTRSChalQuery Issue M G n => ZMod q)

/-- Honest signing-channel handler over the lazy challenge oracle `memoize`. -/
@[expose] public noncomputable def trsRealLazyHandler (g : G)
    (tagBase : SaltedTRSTag Issue G n → G) (msgBase : SaltedTRSTag Issue G n → M → G)
    (skOf : SaltedTRSSignReq Issue M G n → ZMod q)
    (mkLog : SaltedTRSSignReq Issue M G n → Log) :
    (r : SaltedTRSSignReq Issue M G n ⊕ SaltedTRSChalQuery Issue M G n) →
      StateT (List (SaltedTRSChalQuery Issue M G n × ZMod q) × List Log) PMF
        (TrsTwoChan Issue M G q n r) :=
  lazyProgramHandler (PMF.uniformOfFintype (ZMod q)) (fun _ => true)
    (fun _ h => by cases h)
    (fun _ => PMF.uniformOfFintype (SaltedTRSSignCoins q n))
    (fun req coins =>
      let h := tagBase req.tag
      let a0 := msgBase req.tag req.msg
      let a1 := trsSignSlope h a0 req.signer (skOf req)
      ⟨req.tag, req.msg, a1, trsPreCommitG g req.tag req.signer coins,
        trsPreCommitH h a0 a1 req.signer coins⟩)
    (fun req coins c log =>
      let h := tagBase req.tag
      let a0 := msgBase req.tag req.msg
      (trsFinishSig (trsSignSlope h a0 req.signer (skOf req)) req.signer (skOf req) coins c,
        mkLog req :: log))

/-- Secret-key-free simulated signing-channel handler: draws uniform `(chal, resp)` and programs
the lazy cache at the resulting commitment query with `sum i, chal i`. -/
@[expose] public noncomputable def trsSimSignHandler (g : G)
    (tagBase : SaltedTRSTag Issue G n → G) (msgBase : SaltedTRSTag Issue G n → M → G)
    (slopeOf : SaltedTRSSignReq Issue M G n → G)
    (mkLog : SaltedTRSSignReq Issue M G n → Log) :
    (r : SaltedTRSSignReq Issue M G n ⊕ SaltedTRSChalQuery Issue M G n) →
      StateT (List (SaltedTRSChalQuery Issue M G n × ZMod q) × List Log) PMF
        (TrsTwoChan Issue M G q n r)
  | .inl req => fun (cache, log) =>
    (PMF.uniformOfFintype (SaltedTRSSimCoins q n)).map fun sim =>
      let a1 := slopeOf req
      let sig : SaltedTRSSig G q n := ⟨a1, sim.chal, sim.resp⟩
      let ch : SaltedTRSChalQuery Issue M G n :=
        ⟨req.tag, req.msg, a1, trsCommitG g req.tag sig,
          trsCommitH (tagBase req.tag) (msgBase req.tag req.msg) sig⟩
      (sig, ((ch, ∑ i : Fin n, sim.chal i) :: cache, mkLog req :: log))
  | .inr ch => fun (cache, log) =>
    (memoize (fun _ => PMF.uniformOfFintype (ZMod q)) ch cache).map fun (c, c') => (c, (c', log))

omit [DecidableEq Issue] [DecidableEq M] [DecidableEq G] in
private theorem minEntropy_preCommit {g : G} (hg : g ≠ 0) (tag : SaltedTRSTag Issue G n)
    (m : M) (h a0 a1 : G) (π : Fin n) (ch : SaltedTRSChalQuery Issue M G n) :
    ((PMF.uniformOfFintype (SaltedTRSSignCoins q n)).map fun coins =>
      (⟨tag, m, a1, trsPreCommitG g tag π coins, trsPreCommitH h a0 a1 π coins⟩ :
        SaltedTRSChalQuery Issue M G n)) ch ≤ (q : ℝ≥0∞)⁻¹ := by
  let f : SaltedTRSSignCoins q n → SaltedTRSChalQuery Issue M G n := fun coins =>
    ⟨tag, m, a1, trsPreCommitG g tag π coins, trsPreCommitH h a0 a1 π coins⟩
  have hproj : ((PMF.uniformOfFintype _).map f) ch ≤
      (((PMF.uniformOfFintype _).map f).map fun c => c.commitG π) (ch.commitG π) := by
    rw [PMF.map_apply]
    exact le_trans (by simp) (le_tsum (f := _) ch)
  refine hproj.trans ?_
  have hcomp : (fun c : SaltedTRSChalQuery Issue M G n => c.commitG π) ∘ f =
      fun coins => coins.nonce • g := funext fun _ => by simp [f, trsPreCommitG]
  have hinj : Function.Injective (fun w : ZMod q => w • g) := fun w₁ w₂ (hw : w₁ • g = w₂ • g) =>
    sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, hw, sub_self])).resolve_right hg)
  let e : ZMod q × ((Fin n → ZMod q) × (Fin n → ZMod q)) ≃ SaltedTRSSignCoins q n :=
    ⟨fun ⟨w, c, z⟩ => ⟨w, c, z⟩, fun r => (r.nonce, r.cOthers, r.zOthers),
      fun ⟨_, _, _⟩ => rfl, fun _ => rfl⟩
  have heq : (PMF.uniformOfFintype (SaltedTRSSignCoins q n)).map (·.nonce) =
      PMF.uniformOfFintype (ZMod q) := by
    rw [(Probability.PMF.uniformOfFintype_map_equiv e).symm, PMF.map_comp]
    exact Probability.PMF.uniformOfFintype_prod_map_fst
  rw [PMF.map_comp, hcomp, show (fun c : SaltedTRSSignCoins q n => c.nonce • g) =
      (fun w : ZMod q => w • g) ∘ (·.nonce) from rfl, ← PMF.map_comp, heq, PMF.map_apply]
  by_cases hex : ∃ w : ZMod q, w • g = ch.commitG π
  · obtain ⟨w, hw⟩ := hex
    rw [tsum_eq_single w fun w' hw' =>
      by simp [show ch.commitG π ≠ w' • g from fun h => hw' (hinj (h.symm.trans hw.symm))]]
    simp [hw, PMF.uniformOfFintype_apply, ZMod.card]
  · simp [show ∀ w : ZMod q, ch.commitG π ≠ w • g from fun w h => hex ⟨w, h.symm⟩]

omit [DecidableEq Issue] [DecidableEq M] [DecidableEq G] in
private theorem overwrite_step_eq_simSign (hnq : n < q) (g : G)
    (tagBase : SaltedTRSTag Issue G n → G) (msgBase : SaltedTRSTag Issue G n → M → G)
    (req : SaltedTRSSignReq Issue M G n) (sk : ZMod q) (hpk : req.tag.ring req.signer = sk • g)
    (mkLog : SaltedTRSSignReq Issue M G n → Log)
    (cache : List (SaltedTRSChalQuery Issue M G n × ZMod q)) (log : List Log) :
    ((PMF.uniformOfFintype (SaltedTRSSignCoins q n)).bind fun coins =>
      (PMF.uniformOfFintype (ZMod q)).map fun c =>
        let h := tagBase req.tag
        let a0 := msgBase req.tag req.msg
        let a1 := trsSignSlope h a0 req.signer sk
        (trsFinishSig a1 req.signer sk coins c,
          ((⟨req.tag, req.msg, a1, trsPreCommitG g req.tag req.signer coins,
            trsPreCommitH h a0 a1 req.signer coins⟩, c) :: cache, mkLog req :: log))) =
    (PMF.uniformOfFintype (SaltedTRSSimCoins q n)).map fun sim =>
      let h := tagBase req.tag
      let a0 := msgBase req.tag req.msg
      let a1 := trsSignSlope h a0 req.signer sk
      let sig : SaltedTRSSig G q n := ⟨a1, sim.chal, sim.resp⟩
      (sig, ((⟨req.tag, req.msg, a1, trsCommitG g req.tag sig, trsCommitH h a0 sig⟩,
        ∑ i : Fin n, sim.chal i) :: cache, mkLog req :: log)) := by
  let h := tagBase req.tag
  let a0 := msgBase req.tag req.msg
  let a1 := trsSignSlope h a0 req.signer sk
  let e := saltedTrsSimSignEquiv req.signer sk
  let out (sig : SaltedTRSSig G q n) (cG cH : Fin n → G) (c : ZMod q) :=
    (sig, ((⟨req.tag, req.msg, a1, cG, cH⟩, c) :: cache, mkLog req :: log))
  let f : SaltedTRSSignCoins q n × ZMod q → _ := fun p =>
    out (trsFinishSig a1 req.signer sk p.1 p.2)
      (trsPreCommitG g req.tag req.signer p.1) (trsPreCommitH h a0 a1 req.signer p.1) p.2
  have hlhs : ((PMF.uniformOfFintype (SaltedTRSSignCoins q n)).bind fun coins =>
      (PMF.uniformOfFintype (ZMod q)).map fun c => f (coins, c)) =
      (PMF.uniformOfFintype _).map f := by
    rw [(Probability.PMF.uniformOfFintype_prod _ _).symm, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def]
  have hcomp : f ∘ e.symm = (fun sim : SaltedTRSSimCoins q n =>
      let sig : SaltedTRSSig G q n := ⟨a1, sim.chal, sim.resp⟩
      out sig (trsCommitG g req.tag sig) (trsCommitH h a0 sig) (∑ i : Fin n, sim.chal i)) ∘
      (Prod.snd ∘ Prod.snd) := by
    funext ⟨c0, z0, sim⟩
    have hr := congrArg (fun | (_, _, s) => s) (e.apply_symm_apply (c0, z0, sim))
    have hfin : trsFinishSig a1 req.signer sk (e.symm (c0, z0, sim)).1 (e.symm (c0, z0, sim)).2 =
        ⟨a1, sim.chal, sim.resp⟩ := congrArg (fun s : SaltedTRSSimCoins q n =>
      (⟨a1, s.chal, s.resp⟩ : SaltedTRSSig G q n)) hr
    dsimp only [Function.comp_def, f]
    rw [← hfin, trsCommitG_finishSig g req.tag hpk,
      trsCommitH_finishSig h a0 a1 (trsTagPoint_signSlope_self hnq h a0 req.signer sk)]
    rfl
  rw [hlhs, (Probability.PMF.uniformOfFintype_map_equiv e.symm).symm, PMF.map_comp, hcomp,
    ← PMF.map_comp, ← PMF.map_comp, Probability.PMF.uniformOfFintype_prod_map_snd,
    Probability.PMF.uniformOfFintype_prod_map_snd]

/-- **Generic adaptive HVZK signing-simulation hop.** For any two-channel program making at most
`qS` signing calls (all satisfying `req.tag.ring req.signer = skOf req * g` and matching `slopeOf`)
and at most `qH` challenge queries, switching from `trsRealLazyHandler` to `trsSimSignHandler`
moves the joint `(output, (cache, log))` distribution by at most `qS * (qS + qH) / q`. -/
public theorem closeTo_trsRealLazy_trsSimSign (hnq : n < q) {g : G} (hg : g ≠ 0)
    (tagBase : SaltedTRSTag Issue G n → G) (msgBase : SaltedTRSTag Issue G n → M → G)
    (skOf : SaltedTRSSignReq Issue M G n → ZMod q)
    (slopeOf : SaltedTRSSignReq Issue M G n → G)
    (mkLog : SaltedTRSSignReq Issue M G n → Log)
    (hpk : ∀ req, req.tag.ring req.signer = skOf req • g)
    (hslope : ∀ req, slopeOf req =
      trsSignSlope (tagBase req.tag) (msgBase req.tag req.msg) req.signer (skOf req))
    {prog : ProbOracleComp (TrsTwoChan Issue M G q n) α} {qS qH : ℕ}
    (hqS : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0))) prog qS)
    (hqH : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))) prog qH)
    (cache : List (SaltedTRSChalQuery Issue M G n × ZMod q)) (log : List Log) :
    CloseTo
      (ProbOracleComp.runWith (trsRealLazyHandler g tagBase msgBase skOf mkLog) prog (cache, log))
      (ProbOracleComp.runWith (trsSimSignHandler g tagBase msgBase slopeOf mkLog) prog (cache, log))
      ((qS * (cache.length + qS + qH) : ℕ) * (q : ℝ≥0∞)⁻¹) := by
  let mkCh (req : SaltedTRSSignReq Issue M G n) (coins : SaltedTRSSignCoins q n) :
      SaltedTRSChalQuery Issue M G n :=
    let a1 := trsSignSlope (tagBase req.tag) (msgBase req.tag req.msg) req.signer (skOf req)
    ⟨req.tag, req.msg, a1, trsPreCommitG g req.tag req.signer coins,
      trsPreCommitH (tagBase req.tag) (msgBase req.tag req.msg) a1 req.signer coins⟩
  let mkOut (req : SaltedTRSSignReq Issue M G n) (coins : SaltedTRSSignCoins q n) (c : ZMod q)
      (l : List Log) :=
    let a1 := trsSignSlope (tagBase req.tag) (msgBase req.tag req.msg) req.signer (skOf req)
    (trsFinishSig a1 req.signer (skOf req) coins c, mkLog req :: l)
  have hhop := closeTo_runWith_lazyProgramHandler_overwriteProgramHandler
    (PMF.uniformOfFintype (ZMod q)) (fun _ : SaltedTRSSignReq Issue M G n => true)
    (fun _ h => by cases h) (fun _ => PMF.uniformOfFintype (SaltedTRSSignCoins q n)) mkCh mkOut
    (fun req _ ch => minEntropy_preCommit hg req.tag req.msg _ _ _ req.signer ch)
    hqS hqH cache log
  have heq_h : overwriteProgramHandler (PMF.uniformOfFintype (ZMod q))
      (fun _ : SaltedTRSSignReq Issue M G n => true) (fun _ h => by cases h)
      (fun _ => PMF.uniformOfFintype (SaltedTRSSignCoins q n)) mkCh mkOut =
      trsSimSignHandler g tagBase msgBase slopeOf mkLog := by
    funext r ⟨c, l⟩
    cases r with
    | inr _ => rfl
    | inl req =>
      simp only [overwriteProgramHandler, trsSimSignHandler, mkCh, mkOut, ↓reduceDIte, hslope req,
        PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
      exact overwrite_step_eq_simSign hnq g tagBase msgBase req (skOf req) (hpk req) mkLog c l
  rwa [← heq_h]

end SimHop

end Cslib.Crypto.AIROM.SaltedTraceableRingSig
