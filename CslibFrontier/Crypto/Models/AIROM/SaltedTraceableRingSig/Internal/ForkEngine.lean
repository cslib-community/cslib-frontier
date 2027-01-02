/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.SimEngine
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.ForkingReduction
public import CslibFrontier.Languages.Probabilistic.Oracle.CoinFixing
public import CslibFrontier.Probability.IID
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Languages.Probabilistic.Norm
import Mathlib.Tactic.Linarith

/-!
# Internal Forking-Reduction Bridge for Salted TRS

Internal helper module (not re-exported from the public umbrella `SaltedTraceableRingSig.lean`)
connecting `SimEngine.trsRealLazyHandler` to `SigmaProtocol.ForkingReduction` via
`ProbOracleComp.coinLaw_bind_runWith_fixCoins` and `IsQueryBounded.run_interpret_presample`,
shared by both `Forge` (adaptive `EUF-CMA`) and `Exculp` (adaptive exculpability).
-/

namespace Cslib.Crypto.AIROM.SaltedTraceableRingSig

open Cslib.Probability Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SigmaProtocol
open scoped ENNReal Probability

section ForkBridge

variable {Issue M G CandM CandT CandZ Log : Type} {q n : ℕ}
  [DecidableEq Issue] [DecidableEq M] [AddCommGroup G] [DecidableEq G]
  [Module (ZMod q) G] [Fact q.Prime]

/-- `Fintype` instance on the two-channel response family `TrsTwoChan Issue M G q n`. -/
public instance instFintypeTrsTwoChan [Fintype G] :
    ∀ r : SaltedTRSSignReq Issue M G n ⊕ SaltedTRSChalQuery Issue M G n,
      Fintype (TrsTwoChan Issue M G q n r)
  | .inl _ => instFintypeSaltedTRSSig
  | .inr _ => inferInstanceAs (Fintype (ZMod q))

/-- `ForkingReduction.Signer` matching `trsSimSignHandler` using presampled `SaltedTRSSimCoins`. -/
@[expose] public def trsForkSigner (g : G)
    (tagBase : SaltedTRSTag Issue G n → G) (msgBase : SaltedTRSTag Issue G n → M → G)
    (slopeOf : SaltedTRSSignReq Issue M G n → G)
    (mkLog : SaltedTRSSignReq Issue M G n → Log) :
    ForkingReduction.Signer (SaltedTRSSignReq Issue M G n) (SaltedTRSSig G q n)
      (SaltedTRSChalQuery Issue M G n) (ZMod q) Log (SaltedTRSSimCoins q n) where
  fallback := ⟨0, 0⟩
  step sim req :=
    let a1 := slopeOf req
    let sig : SaltedTRSSig G q n := ⟨a1, sim.chal, sim.resp⟩
    let ch : SaltedTRSChalQuery Issue M G n :=
      ⟨req.tag, req.msg, a1, trsCommitG g req.tag sig,
        trsCommitH (tagBase req.tag) (msgBase req.tag req.msg) sig⟩
    (sig, some (ch, ∑ i : Fin n, sim.chal i, mkLog req))

/-- Presampled coin distribution `(advCoins, simSamples)` for `Forking.fork`. -/
@[expose] public noncomputable def trsForkCoins [Fintype G]
    (prog : ProbOracleComp (TrsTwoChan Issue M G q n) (CandM × (CandT × CandZ)))
    (numCalls : ℕ) : PMF (ProbOracleComp.Coins prog × List (SaltedTRSSimCoins q n)) :=
  (ProbOracleComp.coinLaw prog).bind fun ω =>
    ((Probability.PMF.iid (PMF.uniformOfFintype (SaltedTRSSimCoins q n)) numCalls).map
      List.ofFn).map fun samples => (ω, samples)

/-- Forking probability of `trsForkSigner` and `kappa` on `prog` with `qH` challenge queries and
`qS + qH` total presampled signing coins. -/
@[expose] public noncomputable def trsForkPMF [Fintype G]
    (g : G) (tagBase : SaltedTRSTag Issue G n → G) (msgBase : SaltedTRSTag Issue G n → M → G)
    (slopeOf : SaltedTRSSignReq Issue M G n → G) (mkLog : SaltedTRSSignReq Issue M G n → Log)
    (κ : ForkingReduction.Check CandM CandT (ZMod q) CandZ (SaltedTRSChalQuery Issue M G n) Log)
    (prog : ProbOracleComp (TrsTwoChan Issue M G q n) (CandM × (CandT × CandZ)))
    (qS qH : ℕ) :
    PMF (Option (Fin (qH + 1) ×
      ((Option ℕ × ForkingReduction.Outcome CandM CandT (ZMod q) CandZ) ×
        List (SaltedTRSChalQuery Issue M G n)) ×
      ((Option ℕ × ForkingReduction.Outcome CandM CandT (ZMod q) CandZ) ×
        List (SaltedTRSChalQuery Issue M G n)))) :=
  Forking.fork (trsForkCoins prog (qS + qH))
    (OracleComp.forkingAlgorithm (0 : ZMod q) (qH + 1) fun p =>
      ForkingReduction.program (trsForkSigner g tagBase msgBase slopeOf mkLog) κ
        (ProbOracleComp.fixCoins prog p.1) p.2)

private theorem trsSimSignHandler_eq_bind_gameHandler (g : G)
    (tagBase : SaltedTRSTag Issue G n → G) (msgBase : SaltedTRSTag Issue G n → M → G)
    (slopeOf : SaltedTRSSignReq Issue M G n → G)
    (mkLog : SaltedTRSSignReq Issue M G n → Log) :
    trsSimSignHandler (q := q) g tagBase msgBase slopeOf mkLog =
      fun r st => (PMF.uniformOfFintype (SaltedTRSSimCoins q n)).bind fun s =>
        ForkingReduction.gameHandler (trsForkSigner g tagBase msgBase slopeOf mkLog) s r st := by
  funext r ⟨cache, log⟩
  cases r with
  | inl req =>
    simp only [trsSimSignHandler, ForkingReduction.gameHandler, trsForkSigner,
      ForkingReduction.recordGame]
    exact (PMF.bind_pure_comp _ _).symm
  | inr ch =>
    simp [trsSimSignHandler, ForkingReduction.gameHandler, ROMSignature.oracle]

private theorem eval_simSign_finishGame_eq [Fintype G] (g : G)
    (tagBase : SaltedTRSTag Issue G n → G) (msgBase : SaltedTRSTag Issue G n → M → G)
    (slopeOf : SaltedTRSSignReq Issue M G n → G) (mkLog : SaltedTRSSignReq Issue M G n → Log)
    (κ : ForkingReduction.Check CandM CandT (ZMod q) CandZ (SaltedTRSChalQuery Issue M G n) Log)
    (prog : ProbOracleComp (TrsTwoChan Issue M G q n) (CandM × (CandT × CandZ)))
    {qS qH : ℕ}
    (hTot : prog.IsQueryBounded (qS + qH)) :
    ((ProbOracleComp.runWith (trsSimSignHandler g tagBase msgBase slopeOf mkLog) prog ([], [])).bind
        (ForkingReduction.finishGame κ)) =
      (trsForkCoins prog (qS + qH)).bind fun p =>
        ((OracleComp.interpret OracleComp.countingUniform
          (ForkingReduction.program (trsForkSigner g tagBase msgBase slopeOf mkLog) κ
            (ProbOracleComp.fixCoins prog p.1) p.2)).run 0).map
          fun | ((_, outcome), _) => outcome.won := by
  rw [← ProbOracleComp.coinLaw_bind_runWith_fixCoins, trsForkCoins, PMF.bind_bind, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun ω => ?_)
  have hpres := (ProbOracleComp.isQueryBounded_fixCoins hTot ω).run_interpret_presample
    (PMF.uniformOfFintype (SaltedTRSSimCoins q n)) (⟨0, 0⟩ : SaltedTRSSimCoins q n)
    (ForkingReduction.gameHandler (trsForkSigner g tagBase msgBase slopeOf mkLog))
    (([], []) : List (SaltedTRSChalQuery Issue M G n × ZMod q) × List Log)
  rw [trsSimSignHandler_eq_bind_gameHandler, OracleComp.runWith_eq_run_interpret, ← hpres]
  simp only [pmf_norm]
  refine congrArg (PMF.bind _) (funext fun samples => ?_)
  exact (ForkingReduction.map_run_program (trsForkSigner g tagBase msgBase slopeOf mkLog) κ
    (prog.fixCoins ω) (List.ofFn samples)).symm

/-- **Combined HVZK + Forking bound.** Bounds the `finishGame kappa` winning probability under
`trsRealLazyHandler` by `(qS * (qS + qH) + (qH + 1)) / q + sqrt ((qH + 1) * Pr[trsForkPMF])`. -/
public theorem trsRealLazy_finishGame_le_fork [Fintype G] (hnq : n < q) {g : G} (hg : g ≠ 0)
    (tagBase : SaltedTRSTag Issue G n → G) (msgBase : SaltedTRSTag Issue G n → M → G)
    (skOf : SaltedTRSSignReq Issue M G n → ZMod q)
    (slopeOf : SaltedTRSSignReq Issue M G n → G)
    (mkLog : SaltedTRSSignReq Issue M G n → Log)
    (hpk : ∀ req, req.tag.ring req.signer = skOf req • g)
    (hslope : ∀ req, slopeOf req =
      trsSignSlope (tagBase req.tag) (msgBase req.tag req.msg) req.signer (skOf req))
    (κ : ForkingReduction.Check CandM CandT (ZMod q) CandZ (SaltedTRSChalQuery Issue M G n) Log)
    (hκ : ForkingReduction.RejectsProgrammed
      (trsForkSigner g tagBase msgBase slopeOf mkLog) κ)
    (prog : ProbOracleComp (TrsTwoChan Issue M G q n) (CandM × (CandT × CandZ)))
    {qS qH : ℕ}
    (hqS : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0))) prog qS)
    (hqH : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))) prog qH)
    {succ : ℝ}
    (hfork : Pr[(trsForkPMF g tagBase msgBase slopeOf mkLog κ prog qS qH).map Option.isSome] ≤
      succ) :
    Pr[(ProbOracleComp.runWith (trsRealLazyHandler g tagBase msgBase skOf mkLog) prog
        ([], [])).bind (ForkingReduction.finishGame κ)] ≤
      ((qS * (qS + qH) + (qH + 1) : ℕ) : ℝ) / (q : ℝ) +
        Real.sqrt (((qH + 1 : ℕ) : ℝ) * succ) := by
  have hTot : prog.IsQueryBounded (qS + qH) := by
    have hrew : (fun r : ℕ ⊕ (SaltedTRSSignReq Issue M G n ⊕ SaltedTRSChalQuery Issue M G n) =>
        Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0)) r +
          Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1)) r) =
        Sum.elim (fun _ => 0) (fun _ => 1) := by
      funext r; rcases r with _ | (_ | _) <;> simp
    change OracleComp.IsCostBounded _ prog (qS + qH)
    rw [← hrew]
    exact hqS.add hqH
  have hclose := CloseTo.bind
    (f := ForkingReduction.finishGame κ) (g := ForkingReduction.finishGame κ)
    (closeTo_trsRealLazy_trsSimSign hnq hg tagBase msgBase skOf slopeOf mkLog
      hpk hslope hqS hqH [] [])
    fun x _ => CloseTo.refl (ForkingReduction.finishGame κ x)
  rw [add_zero, eval_simSign_finishGame_eq g tagBase msgBase slopeOf mkLog κ prog hTot] at hclose
  have hp := hclose {true}
  simp only [PMF.toOuterMeasure_apply_singleton, List.length_nil, Nat.zero_add] at hp
  have hε_ne : ((qS * (qS + qH) : ℕ) * (q : ℝ≥0∞)⁻¹) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero))
  have hsucc : 0 ≤ succ := ENNReal.toReal_nonneg.trans hfork
  have hfk_en : (trsForkPMF g tagBase msgBase slopeOf mkLog κ prog qS qH).map Option.isSome true ≤
      ENNReal.ofReal succ :=
    (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) hsucc).mpr hfork
  have hfk := ForkingReduction.toReal_le_add_sqrt_fork_of_le (trsForkCoins prog (qS + qH))
    (trsForkSigner g tagBase msgBase slopeOf mkLog) (fun _ => κ) (fun _ => hκ)
    (fun p => ProbOracleComp.fixCoins prog p.1) (fun p => p.2)
    (fun p => by
      have hh : Sum.elim (fun _ : SaltedTRSSignReq Issue M G n => (0 : ℕ))
          (fun _ : SaltedTRSChalQuery Issue M G n => 1) = ROMSignature.hashCost := by
        funext r
        cases r <;> rfl
      exact hh ▸ ProbOracleComp.isCostBounded_fixCoins hqH p.1) hε_ne hp
    (fallback := (0 : ZMod q)) hfk_en ENNReal.ofReal_ne_top
  simp only [ZMod.card, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hsucc, Nat.cast_add, div_eq_mul_inv] at hfk ⊢
  linarith

end ForkBridge

end Cslib.Crypto.AIROM.SaltedTraceableRingSig
