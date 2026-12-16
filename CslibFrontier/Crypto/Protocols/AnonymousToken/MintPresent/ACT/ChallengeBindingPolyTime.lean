/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.OneWay
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.ChallengeBindingPolyTime.HopsBridge
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.ChallengeBindingPolyTime.SimExtInvHandlers
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.ChallengeBindingPolyTime.HideReduction
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.ChallengeBindingPolyTime.ZKReduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Uniform.DyadicSum
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Polynomial-Time Reduction Witnesses for Commit-and-Prove ACT Challenge Binding

Provides uniform strict-PPT and strict oracle-PPT word-level realizations, exact `PMF` law and
advantage equalities, concrete word-level bounds, and asymptotic spend challenge-binding theorems
certifying all four reductions in
`CslibFrontier/Crypto/Protocols/AnonymousToken/MintPresent/ACT/ChallengeBinding/Hops.lean` and
`CslibFrontier/Crypto/Protocols/AnonymousToken/MintPresent/ACT/ChallengeBinding.lean` over
`WordActConfig`:

1. `actChalBindZKDistWord` (`actChalBindZKDist`, in `ZKReduction`): uniform strict oracle-PPT
   `SecretOpeningZK` distinguisher against `actZKWordGame`.
2. `actChalBindHideProgWord` and `actChalBindHideDistWord` (`actChalBindHideDist`, in
   `HideReduction`): uniform strict oracle-PPT adaptive multi-commitment hiding adversary and
   saved-coin single-slot `Commitment.slotHidingReductionWord` wrapper against
   `cfg.com.toCommitmentScheme.hidingGame`.
3. `actChalBindSimExtAdvWord` (`actChalBindSimExtAdv`): uniform strict oracle-PPT fresh-statement
   simulation-extractability adversary against `simExtractFailWordGame`.
4. `actChalBindInverterWord` (`actChalBindInverter`): uniform strict-PPT dyadic-index one-way
   `deriveNf` inverter against `actDeriveNfInversionWordGame` (and `Cslib.Crypto.inversionGame`
   when `cfg.nfSecretGen = BitString.sampleList`).

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.actChalBindSimExtAdvWord`: word-level Sim-Ext adversary.
* `Cslib.Crypto.AnonymousToken.MintPresent.actDeriveNfInversionWordGame`,
  `Cslib.Crypto.AnonymousToken.MintPresent.actChalBindInverterWord`: word-level `deriveNf`
  inversion game and dyadic-index inverter.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.isOraclePPT_actChalBindSimExtAdvWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.isPPT_actChalBindInverterWord`: uniform strict-PPT
  certificates.
* `Cslib.Crypto.AnonymousToken.MintPresent.eval_simExtractFailWordGame_actChalBindSimExtAdvWord_eq`,
  `Cslib.Crypto.AnonymousToken.MintPresent.succProbability_inversionGame_actChalBindInverterWord_eq`
  exact `=` law and dyadic-scaled success-probability equalities against `actChalBindSimExtAdv` and
  `actChalBindInverter` averaged over `ck ← cfg.com.keyGen n`.
* `Cslib.Crypto.AnonymousToken.MintPresent.succProbability_actChalBindWordGame_le`: concrete
  word-level `ACT-ChalBind` bound.
* `Cslib.Crypto.AnonymousToken.MintPresent.negligible_actChalBindWordGame_of_assumptions`,
  `Cslib.Crypto.AnonymousToken.MintPresent.negligible_actChalBindWordGame_of_oneWay`: asymptotic
  `ACT-ChalBind` challenge binding under ZK, commitment hiding, simulation-extractability, and
  `deriveNf` one-wayness.

## References

* [*VOLE-ACT*][VOLEACT2026], Protocol Specification (`#spending`, `#challenge-binding`).
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 8.11–8.12.
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability Turing Turing.MultiTapeTM
open Cslib.ProbOracleComp (simulateState)
open scoped BigOperators NNReal ENNReal

/-! ### 3. Reduction 3: Simulation-extractability adversary (`actChalBindSimExtAdvWord`) -/

section SimExtAdversary

/-- Polynomial-time `Option.some` wrapper for `(ActSpendStmt × List Bool)` pairs returned by
`actChalBindSimExtAdvWord`. -/
@[fun_prop]
private theorem encActSpendPair_some_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) × List Bool}
    (hf : ComputableInPolyTime f encIn (encProd encActSpendStmt encBits)) :
    ComputableInPolyTime (fun a => some (f a)) encIn
      (encSilentOption (encProd encActSpendStmt encBits)) :=
  (ComputableInPolyTime.optionSome (encProd encActSpendStmt encBits)).comp hf

/-- Word-level fresh-statement simulation-extractability adversary realizing
`actChalBindSimExtAdv`: samples `(pk, sk) ← cfg.sig.keyGen n`, runs `A` under
`actChalBindSimExtHandlerWord`, and returns `some (stmt, out.req.proof)` whenever the `ACT-ChalBind`
structural winning conditions hold. -/
@[expose] def actChalBindSimExtAdvWord (cfg : WordActConfig) (proofBound : ℕ → ℕ → ℕ)
    (mode : ACT.VerifiabilityMode) (dummyNfSec dummyCtx : ℕ → List Bool)
    (A : WordActChalBindAdversary) (n : ℕ) (ck : List Bool) :
    FunctionOracleComp Unit
      (Option (ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) ×
        List Bool)) := do
  let kp ← ProbOracleComp.sample (cfg.sig.keyGen n)
  let vk? : Option (List Bool) := match mode with | .pub => some kp.1 | .priv => none
  let (out, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (actChalBindSimExtHandlerWord cfg proofBound dummyNfSec dummyCtx n ck kp.1 kp.2))
      (A n (encActKeyInput (ck, kp.1, vk?)))).run ⟨[], [], [], [], []⟩
  let stmt : ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
    ⟨kp.1, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩
  if decide (out.req.debit ≤ cfg.maxCredit n) &&
      decide (out.req.nf ∈ st.honestNullifiers ∧
        (⟨out.req.nf, out.ctxIss, out.chal, out.req.debit⟩ : ACT.ChalBindEntry wordActTypes) ∉
          st.logged) then
    return some (stmt, out.req.proof)
  else return none

/-- Framed encoding of an optional `(ActSpendStmt, proof)` extraction output. -/
abbrev encActSpendSimExtOut :
    Option (ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) ×
      List Bool) ↪ List Bool :=
  encSilentOption (encProd encActSpendStmt encBits)

/-- `actChalBindSimExtAdvWord` is uniform strict oracle PPT whenever `proofBound`, `dummyNfSec`,
and `dummyCtx` are polynomial-time and `A` is uniform strict oracle PPT. -/
theorem isOraclePPT_actChalBindSimExtAdvWord (cfg : WordActConfig)
    {proofBound : ℕ → ℕ → ℕ}
    (hproofBound : ComputableInPolyTime (fun p : ℕ × ℕ => proofBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (mode : ACT.VerifiabilityMode)
    {dummyNfSec dummyCtx : ℕ → List Bool}
    (hdNf : ComputableInPolyTime dummyNfSec encUnary encBits)
    (hdCtx : ComputableInPolyTime dummyCtx encUnary encBits)
    {A : WordActChalBindAdversary} (hA : IsOraclePPT encActChalBindOutput A) :
    IsOraclePPT encActSpendSimExtOut
      (actChalBindSimExtAdvWord cfg proofBound mode dummyNfSec dummyCtx A) := by
  have hrun := isOraclePPTOn_runActChalBindSimExtWord cfg hproofBound mode hdNf hdCtx hA
  have hkey : IsOraclePPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p : ℕ × List Bool =>
        (ProbOracleComp.sample (cfg.sig.keyGen p.1) :
          FunctionOracleComp Unit (List Bool × List Bool))) := by
    realize_ppt
  have hpost : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × (List Bool × List Bool)) ×
          (ACT.ChalBindOutput wordActTypes × ActChalBindSimState wordActCarriers) =>
        let stmt : ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
          ⟨q.1.2.1, q.2.1.ctxIss, q.2.1.chal, q.2.1.req.nf, q.2.1.req.debit, q.2.1.req.cNext⟩
        if decide (q.2.1.req.debit ≤ cfg.maxCredit q.1.1.1) &&
            decide (q.2.1.req.nf ∈ q.2.2.honestNullifiers ∧
              (⟨q.2.1.req.nf, q.2.1.ctxIss, q.2.1.chal, q.2.1.req.debit⟩ :
                ACT.ChalBindEntry wordActTypes) ∉ q.2.2.logged) then
          some (stmt, q.2.1.req.proof)
        else none)
      (encProd (encProd (encProd encUnary encBits) (encProd encBits encBits))
        (encProd encActChalBindOutput encActChalBindSimState))
      (encSilentOption (encProd encActSpendStmt encBits)) := by
    realize_ppt
  have hmapped := hrun.map_with
    (f := fun c (r : ACT.ChalBindOutput wordActTypes × ActChalBindSimState wordActCarriers) =>
      let stmt : ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
        ⟨c.2.1, r.1.ctxIss, r.1.chal, r.1.req.nf, r.1.req.debit, r.1.req.cNext⟩
      if decide (r.1.req.debit ≤ cfg.maxCredit c.1.1) &&
          decide (r.1.req.nf ∈ r.2.honestNullifiers ∧
            (⟨r.1.req.nf, r.1.ctxIss, r.1.chal, r.1.req.debit⟩ :
              ACT.ChalBindEntry wordActTypes) ∉ r.2.logged) then
        some (stmt, r.1.req.proof)
      else none)
    hpost
  have hbound := IsOraclePPTOn.bind_with
    (second := fun (p : ℕ × List Bool) (kp : List Bool × List Bool) =>
      (fun r : ACT.ChalBindOutput wordActTypes × ActChalBindSimState wordActCarriers =>
        let stmt : ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
          ⟨kp.1, r.1.ctxIss, r.1.chal, r.1.req.nf, r.1.req.debit, r.1.req.cNext⟩
        if decide (r.1.req.debit ≤ cfg.maxCredit p.1) &&
            decide (r.1.req.nf ∈ r.2.honestNullifiers ∧
              (⟨r.1.req.nf, r.1.ctxIss, r.1.chal, r.1.req.debit⟩ :
                ACT.ChalBindEntry wordActTypes) ∉ r.2.logged) then
          some (stmt, r.1.req.proof)
        else none) <$>
        (let vk? : Option (List Bool) := match mode with | .pub => some kp.1 | .priv => none
         (OracleComp.interpret
           (OracleComp.sumHandler
             (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
             (actChalBindSimExtHandlerWord cfg proofBound dummyNfSec dummyCtx p.1 p.2 kp.1 kp.2))
           (A p.1 (encActKeyInput (p.2, kp.1, vk?)))).run ⟨[], [], [], [], []⟩))
    hkey hmapped
  exact hbound.of_eq fun p => by
    simp only [actChalBindSimExtAdvWord, ← bind_pure_comp]
    congr 1; funext kp; congr 1; funext ⟨out, st⟩
    split_ifs <;> rfl

private lemma runWith_actChalBindSimExtHandlerWord_eq {σ : Type} (cfg : WordActConfig)
    (proofBound : ℕ → ℕ → ℕ) (dummyNfSec dummyCtx : ℕ → List Bool)
    (n : ℕ) (ck pk sk : List Bool)
    (O : ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) →
      StateT σ PMF (List Bool))
    (hOlen : ∀ stmt s, ∀ r ∈ (O stmt s).support,
      r.1.length ≤ proofBound n (ck.length + (encActSpendStmt stmt).length)) :
    ∀ {α : Type} (comp : FunctionOracleComp Unit α)
      (st : ActChalBindSimState wordActCarriers) (s : σ),
      ProbOracleComp.runWith O
        (ProbOracleComp.simulate
          (fun req : Unit × List Bool => ProbOracleComp.query (actSpendStmtDecoder.decode req.2))
          ((OracleComp.interpret
            (OracleComp.sumHandler
              (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
              (actChalBindSimExtHandlerWord cfg proofBound dummyNfSec dummyCtx n ck pk sk))
            comp).run st)) s =
      ProbOracleComp.runWith O
        ((simulateState
          (actChalBindSimExtHandler (cfg.toTyped n ck) ⟨dummyNfSec n, dummyCtx n, 0⟩ pk sk)
          (ProbOracleComp.simulate
            (fun req : Unit × List Bool =>
              let q := actChalBindQueryDecoder.decode req.2
              encodeActChalBindReply q <$> ProbOracleComp.query q)
            comp)).run st) s := by
  intro α comp
  induction comp with
  | pure a =>
    intro st s
    simp [simulateState, OracleComp.interpret, ProbOracleComp.simulate, ProbOracleComp.runWith]
  | liftBind q cont ih =>
    intro st s
    cases q with
    | inl m =>
      have hL :
          ProbOracleComp.runWith O
            (ProbOracleComp.simulate
              (fun req : Unit × List Bool =>
                ProbOracleComp.query (actSpendStmtDecoder.decode req.2))
              ((OracleComp.interpret
                (OracleComp.sumHandler
                  (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
                  (actChalBindSimExtHandlerWord cfg proofBound dummyNfSec dummyCtx n ck pk sk))
                (.liftBind (.inl m) cont)).run st)) s =
          (ProbComp.eval (ProbComp.unifFin m)).bind fun x =>
            ProbOracleComp.runWith O
              (ProbOracleComp.simulate
                (fun req : Unit × List Bool =>
                  ProbOracleComp.query (actSpendStmtDecoder.decode req.2))
                ((OracleComp.interpret
                  (OracleComp.sumHandler
                    (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
                    (actChalBindSimExtHandlerWord cfg proofBound dummyNfSec dummyCtx n ck pk sk))
                  (cont x)).run st)) s := by
        change ProbOracleComp.runWith O (ProbOracleComp.simulate _
          (ProbOracleComp.sample (ProbComp.unifFin m) >>= fun x =>
            StateT.run (OracleComp.interpret _ (cont x)) st)) s = _
        simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map,
          Function.comp_def]
      have hR :
          ProbOracleComp.runWith O
            ((simulateState
              (actChalBindSimExtHandler (cfg.toTyped n ck) ⟨dummyNfSec n, dummyCtx n, 0⟩ pk sk)
              (ProbOracleComp.simulate
                (fun req : Unit × List Bool =>
                  let q := actChalBindQueryDecoder.decode req.2
                  encodeActChalBindReply q <$> ProbOracleComp.query q)
                (.liftBind (.inl m) cont))).run st) s =
          (ProbComp.eval (ProbComp.unifFin m)).bind fun x =>
            ProbOracleComp.runWith O
              ((simulateState
                (actChalBindSimExtHandler (cfg.toTyped n ck) ⟨dummyNfSec n, dummyCtx n, 0⟩ pk sk)
                (ProbOracleComp.simulate
                  (fun req : Unit × List Bool =>
                    let q := actChalBindQueryDecoder.decode req.2
                    encodeActChalBindReply q <$> ProbOracleComp.query q)
                  (cont x))).run st) s := by
        change ProbOracleComp.runWith O
          (ProbOracleComp.sample (ProbComp.unifFin m) >>= fun x =>
            (simulateState _ (ProbOracleComp.simulate _ (cont x))).run st) s = _
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map,
          Function.comp_def]
      rw [hL, hR]
      exact congrArg _ (funext fun x => ih x st s)
    | inr req =>
      have hL :
          ProbOracleComp.runWith O
            (ProbOracleComp.simulate
              (fun r : Unit × List Bool => ProbOracleComp.query (actSpendStmtDecoder.decode r.2))
              ((OracleComp.interpret
                (OracleComp.sumHandler
                  (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
                  (actChalBindSimExtHandlerWord cfg proofBound dummyNfSec dummyCtx n ck pk sk))
                (.liftBind (.inr req) cont)).run st)) s =
          (ProbOracleComp.runWith O
            (ProbOracleComp.simulate
              (fun r : Unit × List Bool => ProbOracleComp.query (actSpendStmtDecoder.decode r.2))
              (actChalBindSimExtHandlerWord cfg proofBound dummyNfSec dummyCtx n ck pk sk req st))
            s).bind fun res =>
              ProbOracleComp.runWith O
                (ProbOracleComp.simulate
                  (fun r : Unit × List Bool =>
                    ProbOracleComp.query (actSpendStmtDecoder.decode r.2))
                  ((OracleComp.interpret
                    (OracleComp.sumHandler
                      (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
                      (actChalBindSimExtHandlerWord cfg proofBound dummyNfSec dummyCtx n ck pk sk))
                    (cont res.1.1)).run res.1.2)) res.2 := by
        change ProbOracleComp.runWith O (ProbOracleComp.simulate _
          (actChalBindSimExtHandlerWord cfg proofBound dummyNfSec dummyCtx n ck pk sk req st >>=
            fun p => StateT.run (OracleComp.interpret _ (cont p.1)) p.2)) s = _
        simp only [ProbOracleComp.simulate_bind, ProbOracleComp.runWith_bind]
      have hR :
          ProbOracleComp.runWith O
            ((simulateState
              (actChalBindSimExtHandler (cfg.toTyped n ck) ⟨dummyNfSec n, dummyCtx n, 0⟩ pk sk)
              (ProbOracleComp.simulate
                (fun r : Unit × List Bool =>
                  let q := actChalBindQueryDecoder.decode r.2
                  encodeActChalBindReply q <$> ProbOracleComp.query q)
                (.liftBind (.inr req) cont))).run st) s =
          (ProbOracleComp.runWith O
            (actChalBindSimExtHandler (cfg.toTyped n ck) ⟨dummyNfSec n, dummyCtx n, 0⟩ pk sk
              (actChalBindQueryDecoder.decode req.2) st) s).bind fun res =>
            ProbOracleComp.runWith O
              ((simulateState
                (actChalBindSimExtHandler (cfg.toTyped n ck) ⟨dummyNfSec n, dummyCtx n, 0⟩ pk sk)
                (ProbOracleComp.simulate
                  (fun r : Unit × List Bool =>
                    let q := actChalBindQueryDecoder.decode r.2
                    encodeActChalBindReply q <$> ProbOracleComp.query q)
                  (cont (encodeActChalBindReply (actChalBindQueryDecoder.decode req.2)
                    res.1.1)))).run res.1.2) res.2 := by
        change ProbOracleComp.runWith O
          ((actChalBindSimExtHandler (cfg.toTyped n ck) ⟨dummyNfSec n, dummyCtx n, 0⟩ pk sk
              (actChalBindQueryDecoder.decode req.2) st) >>= fun p =>
            (simulateState _ (ProbOracleComp.simulate _
              (cont (encodeActChalBindReply (actChalBindQueryDecoder.decode req.2) p.1)))).run
              p.2) s = _
        simp only [ProbOracleComp.runWith_bind]
      have hstep :
          ProbOracleComp.runWith O
            (ProbOracleComp.simulate
              (fun r : Unit × List Bool => ProbOracleComp.query (actSpendStmtDecoder.decode r.2))
              (actChalBindSimExtHandlerWord cfg proofBound dummyNfSec dummyCtx n ck pk sk req st))
            s =
          (ProbOracleComp.runWith O
            (actChalBindSimExtHandler (cfg.toTyped n ck) ⟨dummyNfSec n, dummyCtx n, 0⟩ pk sk
              (actChalBindQueryDecoder.decode req.2) st) s).map
            fun p => ((encodeActChalBindReply (actChalBindQueryDecoder.decode req.2) p.1.1,
              p.1.2), p.2) := by
        dsimp only [actChalBindSimExtHandlerWord, actChalBindSimExtHandler]
        cases actChalBindQueryDecoder.decode req.2 with
        | issue ireq c₀ ctxIss =>
          simp only [encodeActChalBindReply]
          by_cases hc : (!(decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit n) &&
              actValidInitCredit (cfg.toTyped n ck) c₀ &&
              cfg.issueSys.verify n ck (encActIssueStmt ⟨ctxIss, c₀, ireq.c⟩) ireq.proof)) = true
          · have hc' : (!(decide (0 < c₀ ∧ c₀ ≤ (cfg.toTyped n ck).maxCredit) &&
                actValidInitCredit (cfg.toTyped n ck) c₀ &&
                (cfg.toTyped n ck).mint.issueProof.verify ⟨ctxIss, c₀, ireq.c⟩ ireq.proof)) =
                true := hc
            rw [ite_eq_left hc, ite_eq_left hc']
            simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
          · have hc' : ¬(!(decide (0 < c₀ ∧ c₀ ≤ (cfg.toTyped n ck).maxCredit) &&
                actValidInitCredit (cfg.toTyped n ck) c₀ &&
                (cfg.toTyped n ck).mint.issueProof.verify ⟨ctxIss, c₀, ireq.c⟩ ireq.proof)) =
                true := hc
            rw [ite_eq_right hc, ite_eq_right hc']
            simp [ProbOracleComp.runWith_sample, WordActConfig.toTyped,
              WordSignatureScheme.toScheme, pmf_norm, Function.comp_def]
        | spend sreq ctxIss chal =>
          simp only [encodeActChalBindReply]
          by_cases hc : (decide (sreq.debit ≤ cfg.maxCredit n) &&
              cfg.spendSys.verify n ck
                (encActSpendStmt ⟨pk, ctxIss, chal, sreq.nf, sreq.debit, sreq.cNext⟩)
                sreq.proof) = true
          · have hc' : (decide (sreq.debit ≤ (cfg.toTyped n ck).maxCredit) &&
                (cfg.toTyped n ck).spendSys.verify
                  ⟨pk, ctxIss, chal, sreq.nf, sreq.debit, sreq.cNext⟩ sreq.proof) = true := hc
            rw [ite_eq_left hc, ite_eq_left hc']
            simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
          · have hc' : ¬(decide (sreq.debit ≤ (cfg.toTyped n ck).maxCredit) &&
                (cfg.toTyped n ck).spendSys.verify
                  ⟨pk, ctxIss, chal, sreq.nf, sreq.debit, sreq.cNext⟩ sreq.proof) = true := hc
            rw [ite_eq_right hc, ite_eq_right hc']
            simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
        | refund rid amount =>
          simp only [encodeActChalBindReply]
          rcases st.pendingRef[rid]? with _ | _ | refSt <;> dsimp only
          · simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
          · simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
          · by_cases hc : (!decide (amount ≤ cfg.maxCredit n)) = true
            · have hc' : (!decide (amount ≤ (cfg.toTyped n ck).maxCredit)) = true := hc
              rw [ite_eq_left hc, ite_eq_left hc']
              simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
            · have hc' : ¬(!decide (amount ≤ (cfg.toTyped n ck).maxCredit)) = true := hc
              rw [ite_eq_right hc, ite_eq_right hc']
              simp [ProbOracleComp.runWith_sample, WordActConfig.toTyped,
                WordSignatureScheme.toScheme, pmf_norm, Function.comp_def]
        | clientIssue c₀ ctxIss =>
          simp only [encodeActChalBindReply]
          by_cases hguard : (!(decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit n) &&
              actValidInitCredit (cfg.toTyped n ck) c₀)) = true
          · have hguard' : (!(decide (0 < c₀ ∧ c₀ ≤ (cfg.toTyped n ck).maxCredit) &&
                actValidInitCredit (cfg.toTyped n ck) c₀)) = true := hguard
            rw [ite_eq_left hguard, ite_eq_left hguard']
            simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
          · have hguard' : ¬(!(decide (0 < c₀ ∧ c₀ ≤ (cfg.toTyped n ck).maxCredit) &&
                actValidInitCredit (cfg.toTyped n ck) c₀)) = true := hguard
            rw [ite_eq_right hguard, ite_eq_right hguard']
            have hite1 : (if (cfg.toTyped n ck).proofFreeIssue then (0 : ℕ) else c₀) =
                (if cfg.proofFreeIssue then 0 else c₀) := by
              by_cases hpf : cfg.proofFreeIssue = true
              · have hpf' : (cfg.toTyped n ck).proofFreeIssue = true := hpf
                rw [ite_eq_left hpf, ite_eq_left hpf']
              · have hpf' : ¬(cfg.toTyped n ck).proofFreeIssue = true := hpf
                rw [ite_eq_right hpf, ite_eq_right hpf']
            have hite2 : (if (cfg.toTyped n ck).proofFreeIssue then c₀ else (0 : ℕ)) =
                (if cfg.proofFreeIssue then c₀ else 0) := by
              by_cases hpf : cfg.proofFreeIssue = true
              · have hpf' : (cfg.toTyped n ck).proofFreeIssue = true := hpf
                rw [ite_eq_left hpf, ite_eq_left hpf']
              · have hpf' : ¬(cfg.toTyped n ck).proofFreeIssue = true := hpf
                rw [ite_eq_right hpf, ite_eq_right hpf']
            simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
              ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
              PMF.bind_map, PMF.map_bind, Function.comp_def, hite1, hite2]
            refine congrArg _ (funext fun r => congrArg _ (funext fun pf => ?_))
            by_cases hv : (!cfg.issueSys.verify n ck (encActIssueStmt ⟨ctxIss, c₀,
                cfg.com.eval n ck (encActComMsg ⟨dummyNfSec n, dummyCtx n, 0⟩) r⟩) pf) = true
            · have hv' : (!(cfg.toTyped n ck).mint.issueProof.verify ⟨ctxIss, c₀,
                  (cfg.toTyped n ck).mint.com.eval ⟨dummyNfSec n, dummyCtx n, 0⟩ r⟩ pf) = true :=
                hv
              rw [ite_eq_left hv, ite_eq_left hv']
              simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
            · have hv' : ¬(!(cfg.toTyped n ck).mint.issueProof.verify ⟨ctxIss, c₀,
                  (cfg.toTyped n ck).mint.com.eval ⟨dummyNfSec n, dummyCtx n, 0⟩ r⟩ pf) = true :=
                hv
              rw [ite_eq_right hv, ite_eq_right hv']
              simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
                ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
                PMF.bind_map, PMF.map_bind, Function.comp_def]
              refine congrArg _ (funext fun σ => ?_)
              by_cases hsv : (!cfg.sig.verify pk (cfg.tag n ck
                  (cfg.com.eval n ck (encActComMsg ⟨dummyNfSec n, dummyCtx n, 0⟩) r)
                  (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)) σ) = true
              · have hsv' : (!(cfg.toTyped n ck).mint.sig.verify pk
                    ((cfg.toTyped n ck).mint.tag
                      ((cfg.toTyped n ck).mint.com.eval ⟨dummyNfSec n, dummyCtx n, 0⟩ r)
                      (actIssueAttr (cfg.toTyped n ck).proofFreeIssue c₀ ctxIss)) σ) = true := hsv
                rw [ite_eq_left hsv, ite_eq_left hsv']
                simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
              · have hsv' : ¬(!(cfg.toTyped n ck).mint.sig.verify pk
                    ((cfg.toTyped n ck).mint.tag
                      ((cfg.toTyped n ck).mint.com.eval ⟨dummyNfSec n, dummyCtx n, 0⟩ r)
                      (actIssueAttr (cfg.toTyped n ck).proofFreeIssue c₀ ctxIss)) σ) = true := hsv
                rw [ite_eq_right hsv, ite_eq_right hsv']
                simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure,
                  WordActConfig.toTyped, actBlindComOfWord, blindComOfWord, pmf_norm]
        | clientSpend tid chal debit =>
          simp only [encodeActChalBindReply]
          rcases st.tokens[tid]? with _ | _ | ht <;> dsimp only
          · simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
          · simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
          · by_cases hguard : (!decide (debit ≤ cfg.maxCredit n ∧ debit ≤ ht.t + ht.x ∧
                ht.t + ht.x - debit ≤ cfg.maxCredit n)) = true
            · have hguard' : (!decide (debit ≤ (cfg.toTyped n ck).maxCredit ∧
                  debit ≤ ht.t + ht.x ∧
                  ht.t + ht.x - debit ≤ (cfg.toTyped n ck).maxCredit)) = true := hguard
              rw [ite_eq_left hguard, ite_eq_left hguard']
              simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
            · have hguard' : ¬(!decide (debit ≤ (cfg.toTyped n ck).maxCredit ∧
                  debit ≤ ht.t + ht.x ∧
                  ht.t + ht.x - debit ≤ (cfg.toTyped n ck).maxCredit)) = true := hguard
              rw [ite_eq_right hguard, ite_eq_right hguard']
              simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
                ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
                ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
                ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
                actSpendStmtDecoder.decode_enc, Prod.map, id_eq,
                WordActConfig.toTyped, actBlindComOfWord, blindComOfWord, PMF.bind_map,
                PMF.map_bind, Function.comp_def]
              refine congrArg _ (funext fun nfSec => congrArg _ (funext fun rNext => ?_))
              refine Probability.PMF.bind_congr_on_support _ _ _ fun pfRes hpfRes => ?_
              have htake : List.take (proofBound n (ck.length + (encActSpendStmt
                  ⟨pk, ht.ctxIss, chal, cfg.deriveNf n nfSec, debit,
                    cfg.com.eval n ck (encActComMsg ⟨dummyNfSec n, dummyCtx n, 0⟩) rNext⟩).length))
                  pfRes.1 = pfRes.1 :=
                List.take_of_length_le (hOlen _ s pfRes hpfRes)
              rw [htake]
              simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
        | clientFinalize psid resp =>
          simp only [encodeActChalBindReply]
          rcases st.pendingSpends[psid]? with _ | _ | hpsVal <;> dsimp only
          · simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
          · simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
          · by_cases hc : (decide (resp.refund ≤ cfg.maxCredit n) &&
                cfg.sig.verify pk
                  (cfg.tag n ck hpsVal.cNext ⟨false, resp.refund, hpsVal.ctxIss⟩) resp.sig) = true
            · have hc' : (decide (resp.refund ≤ (cfg.toTyped n ck).maxCredit) &&
                  (cfg.toTyped n ck).mint.sig.verify pk
                    ((cfg.toTyped n ck).mint.tag hpsVal.cNext ⟨false, resp.refund, hpsVal.ctxIss⟩)
                    resp.sig) = true := hc
              rw [ite_eq_left hc, ite_eq_left hc']
              simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
            · have hc' : ¬(decide (resp.refund ≤ (cfg.toTyped n ck).maxCredit) &&
                  (cfg.toTyped n ck).mint.sig.verify pk
                    ((cfg.toTyped n ck).mint.tag hpsVal.cNext ⟨false, resp.refund, hpsVal.ctxIss⟩)
                    resp.sig) = true := hc
              rw [ite_eq_right hc, ite_eq_right hc']
              simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, pmf_norm]
      rw [hL, hR, hstep, PMF.bind_map]
      exact congrArg _ (funext fun res => ih _ res.1.2 res.2)

/-- Exact `PMF` law equality between `simExtractFailWordGame` on `actChalBindSimExtAdvWord` and
the `cfg.com.keyGen n`-averaged typed `simExtractFailExperiment` of `actChalBindSimExtAdv`. -/
theorem eval_simExtractFailWordGame_actChalBindSimExtAdvWord_eq (cfg : WordActConfig)
    (proofBound : ℕ → ℕ → ℕ) (mode : ACT.VerifiabilityMode)
    (dummyNfSec dummyCtx : ℕ → List Bool) (spendExtract : WordActSpendExtractor)
    (A : WordActChalBindAdversary) (n : ℕ)
    (hproofBound : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support,
      ∀ stmtWord pf, pf ∈ (ProbComp.eval (cfg.spendSys.simulate n ck stmtWord)).support →
        pf.length ≤ proofBound n (ck.length + stmtWord.length)) :
    simExtractFailWordGame actSpendStmtDecoder cfg.com.keyGen
        (fun m ck => (cfg.toTyped m ck).spendSys) spendExtract.extract
        (actChalBindSimExtAdvWord cfg proofBound mode dummyNfSec dummyCtx A) n =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval (simExtractFailExperiment (cfg.toTyped n ck).spendSys
          (spendExtract.extract n ck)
          (actChalBindSimExtAdv (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n)
            (A.toTyped n ck))) := by
  simp only [simExtractFailWordGame, simExtractFailExperiment, ProbOracleComp.runLog,
    ProbComp.eval_bind, ProbOracleComp.eval_runState]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ck hck => ?_
  have hrun :
      ProbOracleComp.runWith
        (fun q log => ProbComp.eval ((fun pf => (pf, log ++ [(q, pf)])) <$>
          (cfg.toTyped n ck).spendSys.simProve q))
        (ProbOracleComp.simulate
          (fun req : Unit × List Bool => ProbOracleComp.query (actSpendStmtDecoder.decode req.2))
          (actChalBindSimExtAdvWord cfg proofBound mode dummyNfSec dummyCtx A n ck)) [] =
      ProbOracleComp.runWith
        (fun q log => ProbComp.eval ((fun pf => (pf, log ++ [(q, pf)])) <$>
          (cfg.toTyped n ck).spendSys.simProve q))
        (actChalBindSimExtAdv (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n)
          (A.toTyped n ck)) [] := by
    simp only [actChalBindSimExtAdvWord, actChalBindSimExtAdv, WordActChalBindAdversary.toTyped,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun kp => ?_)
    have hinner := runWith_actChalBindSimExtHandlerWord_eq cfg proofBound dummyNfSec dummyCtx
      n ck kp.1 kp.2
      (fun q log => ProbComp.eval ((fun pf => (pf, log ++ [(q, pf)])) <$>
        (cfg.toTyped n ck).spendSys.simProve q))
      (fun stmt log res hres => by
        simp only [WordActConfig.toTyped, pmf_norm, PMF.mem_support_map_iff] at hres
        rcases hres with ⟨pf, hpf, rfl⟩
        exact hproofBound ck hck (encActSpendStmt stmt) pf hpf)
      (A n (encActKeyInput (ck, kp.1,
        match (generalizing := false) mode with | .pub => some kp.1 | .priv => none)))
      ⟨[], [], [], [], []⟩ []
    rw [hinner]
    refine congrArg _ (funext fun p => ?_)
    split_ifs with h1 h2 h3
    · simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      simp only [WordActConfig.toTyped] at h1 h2
      exact absurd h1 h2
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h3
      simp only [WordActConfig.toTyped] at h1 h3
      exact absurd h3 h1
    · simp [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure]
  rw [hrun]

/-- Existence of a unary polynomial-time `proofBound` covering all simulated spend proofs of
`cfg.spendSys`. -/
theorem exists_actChalBindProofBound (cfg : WordActConfig) :
    ∃ proofBound : ℕ → ℕ → ℕ,
      ComputableInPolyTime (fun p : ℕ × ℕ => proofBound p.1 p.2)
        (encProd encUnary encUnary) encUnary ∧
      ∀ n ck stmtWord pf, pf ∈ (ProbComp.eval (cfg.spendSys.simulate n ck stmtWord)).support →
        pf.length ≤ proofBound n (ck.length + stmtWord.length) := by
  obtain ⟨sc, sd, hsc⟩ := cfg.spendSys.simulate_ppt.length_le
  simp only [encUnary_apply, List.length_replicate, encBits_apply, length_encProd] at hsc
  let proofBound (n w : ℕ) : ℕ := sc * (4 * n + 4 * w + 8) ^ sd
  refine ⟨proofBound, by dsimp only [proofBound]; fun_prop, fun n ck stmtWord pf hpf => ?_⟩
  exact (hsc (n, ck, stmtWord) pf hpf).trans
    (Nat.mul_le_mul_left sc (Nat.pow_le_pow_left (by dsimp only; omega) sd))

end SimExtAdversary

/-! ### 4. Reduction 4: One-way `deriveNf` inverter (`actChalBindInverterWord`) -/

section DeriveNfInverter

/-- Word-level `deriveNf` inversion game at security parameter `n`: runs
`Cslib.Crypto.inversionExperiment (cfg.nfSecretGen n) (cfg.deriveNf n) (I n)`. -/
@[expose] def actDeriveNfInversionWordGame (cfg : WordActConfig) (I : Inverter) (n : ℕ) :
    ProbComp Bool :=
  inversionExperiment (cfg.nfSecretGen n) (cfg.deriveNf n) (I n)

/-- Word-level one-way `deriveNf` inverter realizing `actChalBindInverter`: samples a dyadic
honest-spend index `jStar ← ProbComp.sampleDyadicIndex (Q n)`, returns `dummyNfSec n` on padding
indices `jStar ≥ Q n`, and otherwise runs `actChalBindInvHandlerWord` under freshly sampled
`(ck, pk, sk)` and returns the extracted `nfSec` (or `dummyNfSec n` on extraction failure). -/
@[expose] noncomputable def actChalBindInverterWord (cfg : WordActConfig)
    (mode : ACT.VerifiabilityMode) (dummyNfSec dummyCtx : ℕ → List Bool) (Q : ℕ → ℕ)
    (spendExtract : WordActSpendExtractor) (A : WordActChalBindAdversary) : Inverter :=
  fun n nfStar => do
    let jStar ← ProbComp.sampleDyadicIndex (Q n)
    if jStar < Q n then
      let ck ← cfg.com.keyGen n
      let kp ← cfg.sig.keyGen n
      let vk? : Option (List Bool) := match mode with | .pub => some kp.1 | .priv => none
      let (out, _) ←
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (actChalBindInvHandlerWord cfg dummyNfSec dummyCtx n ck kp.1 kp.2 jStar nfStar))
          (A n (encActKeyInput (ck, kp.1, vk?)))).run ⟨[], [], [], [], []⟩
      let stmt : ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
        ⟨kp.1, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩
      match spendExtract.extract n ck stmt out.req.proof with
      | some w => return w.nfSec
      | none => return dummyNfSec n
    else
      return dummyNfSec n

private theorem isPPTOn_actChalBindInvKeys (cfg : WordActConfig) :
    IsPPTOn (encProd (encProd encUnary encBits) encUnary)
      (encProd encBits (encProd encBits encBits))
      (fun q : (ℕ × List Bool) × ℕ => do
        let ck ← cfg.com.keyGen q.1.1
        let kp ← cfg.sig.keyGen q.1.1
        return (ck, kp)) := by
  have _ := cfg.com.keyGen_ppt
  realize_ppt

private theorem actChalBindInvPost_polyTime {dummyNfSec : ℕ → List Bool}
    (hdNf : ComputableInPolyTime dummyNfSec encUnary encBits)
    (spendExtract : WordActSpendExtractor) :
    ComputableInPolyTime
      (fun r : (((ℕ × List Bool) × ℕ) × (List Bool × (List Bool × List Bool))) ×
          (ACT.ChalBindOutput wordActTypes × ActChalBindSimState wordActCarriers) =>
        match spendExtract.extract r.1.1.1.1 r.1.2.1
            ⟨r.1.2.2.1, r.2.1.ctxIss, r.2.1.chal, r.2.1.req.nf, r.2.1.req.debit, r.2.1.req.cNext⟩
            r.2.1.req.proof with
        | some w => w.nfSec
        | none => dummyNfSec r.1.1.1.1)
      (encProd encActChalBindInvCaller (encProd encActChalBindOutput encActChalBindSimState))
      encBits := by
  realize_ppt

private def actChalBindInvBody (cfg : WordActConfig) (mode : ACT.VerifiabilityMode)
    (dummyNfSec dummyCtx : ℕ → List Bool) (spendExtract : WordActSpendExtractor)
    (A : WordActChalBindAdversary)
    (q : (ℕ × List Bool) × ℕ) (ckkp : List Bool × (List Bool × List Bool)) :
    ProbComp (List Bool) :=
  (fun r : ACT.ChalBindOutput wordActTypes × ActChalBindSimState wordActCarriers =>
    match spendExtract.extract q.1.1 ckkp.1
        ⟨ckkp.2.1, r.1.ctxIss, r.1.chal, r.1.req.nf, r.1.req.debit, r.1.req.cNext⟩
        r.1.req.proof with
    | some w => w.nfSec
    | none => dummyNfSec q.1.1) <$>
  ((OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (actChalBindInvHandlerWord cfg dummyNfSec dummyCtx
        q.1.1 ckkp.1 ckkp.2.1 ckkp.2.2 q.2 q.1.2))
    (A q.1.1 (encActKeyInput (ckkp.1, ckkp.2.1,
      match mode with | .pub => some ckkp.2.1 | .priv => none)))).run
    ⟨[], [], [], [], []⟩)

/-- `actChalBindInverterWord` is uniform strict PPT whenever `Q` is unary polynomial-time,
`dummyNfSec` and `dummyCtx` are polynomial-time, and `A` is uniform strict oracle PPT. -/
theorem isPPT_actChalBindInverterWord (cfg : WordActConfig) (mode : ACT.VerifiabilityMode)
    {dummyNfSec dummyCtx : ℕ → List Bool}
    (hdNf : ComputableInPolyTime dummyNfSec encUnary encBits)
    (hdCtx : ComputableInPolyTime dummyCtx encUnary encBits)
    {Q : ℕ → ℕ} (hQ : ComputableInPolyTime Q encUnary encUnary)
    (spendExtract : WordActSpendExtractor)
    {A : WordActChalBindAdversary} (hA : IsOraclePPT encActChalBindOutput A) :
    IsPPT encBits (actChalBindInverterWord cfg mode dummyNfSec dummyCtx Q spendExtract A) := by
  have hrun := isPPTOn_runActChalBindInvWord cfg mode hdNf hdCtx hA
  have hdyad : IsPPTOn (encProd encUnary encBits) encUnary
      (fun p : ℕ × List Bool => ProbComp.sampleDyadicIndex (Q p.1)) :=
    isPPTOn_sampleDyadicIndex (hQ.comp (ComputableInPolyTime.fst _ _))
  have hmapped : IsPPTOn encActChalBindInvCaller encBits
      (fun c => actChalBindInvBody cfg mode dummyNfSec dummyCtx spendExtract A c.1 c.2) :=
    hrun.map_with (actChalBindInvPost_polyTime hdNf spendExtract)
  have hinner : IsPPTOn (encProd (encProd encUnary encBits) encUnary) encBits
      (fun q : (ℕ × List Bool) × ℕ =>
        (do
          let ck ← cfg.com.keyGen q.1.1
          let kp ← cfg.sig.keyGen q.1.1
          return (ck, kp)) >>= actChalBindInvBody cfg mode dummyNfSec dummyCtx spendExtract A q) :=
    IsPPTOn.bind_with (isPPTOn_actChalBindInvKeys cfg) hmapped
  have hcond : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => decide (q.2 < Q q.1.1))
      (encProd (encProd encUnary encBits) encUnary) encBool :=
    ComputableInPolyTime.unary_lt' (ComputableInPolyTime.snd _ _)
      (hQ.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  have helse : IsPPTOn (encProd (encProd encUnary encBits) encUnary) encBits
      (fun q : (ℕ × List Bool) × ℕ => pure (dummyNfSec q.1.1)) :=
    (hdNf.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))).isPPTOn
  have hbranch : IsPPTOn (encProd (encProd encUnary encBits) encUnary) encBits
      (fun q : (ℕ × List Bool) × ℕ =>
        if q.2 < Q q.1.1 then
          (do
            let ck ← cfg.com.keyGen q.1.1
            let kp ← cfg.sig.keyGen q.1.1
            return (ck, kp)) >>= actChalBindInvBody cfg mode dummyNfSec dummyCtx spendExtract A q
        else pure (dummyNfSec q.1.1)) :=
    IsPPTOn.ite hcond hinner helse
  have hbound : IsPPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool =>
        ProbComp.sampleDyadicIndex (Q p.1) >>= fun jStar =>
          if jStar < Q p.1 then
            (do
              let ck ← cfg.com.keyGen p.1
              let kp ← cfg.sig.keyGen p.1
              return (ck, kp)) >>=
              actChalBindInvBody cfg mode dummyNfSec dummyCtx spendExtract A (p, jStar)
          else pure (dummyNfSec p.1)) :=
    IsPPTOn.bind_with hdyad hbranch
  exact IsPPTOn.congr hbound fun p => by
    congr 1
    simp only [actChalBindInverterWord, actChalBindInvBody, ← bind_pure_comp, bind_assoc,
      pure_bind]
    congr 1; funext jStar
    by_cases hj : jStar < Q p.1
    · rw [ite_eq_left hj, ite_eq_left hj]
      congr 1; funext ck; congr 1; funext kp; congr 1; funext ⟨out, st⟩
      cases spendExtract.extract p.1 ck
          ⟨kp.1, out.ctxIss, out.chal, out.req.nf, out.req.debit, out.req.cNext⟩
          out.req.proof <;> rfl
    · rw [ite_eq_right hj, ite_eq_right hj]

private lemma eval_runActChalBindInvHandlerWord_eq (cfg : WordActConfig)
    (dummyNfSec dummyCtx : ℕ → List Bool)
    (n : ℕ) (ck pk sk : List Bool) (jStar : ℕ) (nfStar : List Bool) :
    ∀ {α : Type} (comp : FunctionOracleComp Unit α) (st : ActChalBindSimState wordActCarriers),
      ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (actChalBindInvHandlerWord cfg dummyNfSec dummyCtx n ck pk sk jStar nfStar))
        comp).run st) =
      ProbComp.eval (((ProbOracleComp.simulate
        (fun req : Unit × List Bool =>
          encodeActChalBindReply (actChalBindQueryDecoder.decode req.2) <$>
            ProbOracleComp.query (actChalBindQueryDecoder.decode req.2)) comp).runState
        (fun (qry : ACT.ChalBindQuery wordActTypes) (s : ActChalBindSimState wordActCarriers) =>
          (match qry with
          | .clientSpend tid chal debit =>
            match s.tokens[tid]? with
            | some (some ht) =>
              if !decide (debit ≤ (cfg.toTyped n ck).maxCredit ∧ debit ≤ ht.t + ht.x ∧
                  ht.t + ht.x - debit ≤ (cfg.toTyped n ck).maxCredit) then pure (none, s)
              else do
                let nf ← if s.honestNullifiers.length = jStar then pure nfStar
                         else (cfg.toTyped n ck).deriveNf <$> (cfg.toTyped n ck).nfSecretGen
                let rNext ← (cfg.toTyped n ck).mint.com.openSample
                let tNext := ht.t + ht.x - debit
                let cNext := (cfg.toTyped n ck).mint.com.eval ⟨dummyNfSec n, dummyCtx n, 0⟩ rNext
                let pf ← (cfg.toTyped n ck).spendSys.simProve
                  ⟨pk, ht.ctxIss, chal, nf, debit, cNext⟩
                let psid := s.pendingSpends.length
                return (some (psid, ⟨nf, debit, cNext, pf⟩),
                  { s with
                    tokens := s.tokens.set tid none
                    pendingSpends := s.pendingSpends ++
                      [some ⟨0, ht.ctxIss, dummyNfSec n, tNext, cNext⟩]
                    honestNullifiers := nf :: s.honestNullifiers
                    logged := ⟨nf, ht.ctxIss, chal, debit⟩ :: s.logged })
            | _ => pure (none, s)
          | other =>
            ((actChalBindSimExtHandler (cfg.toTyped n ck) ⟨dummyNfSec n, dummyCtx n, 0⟩ pk sk
              other).run s).run (cfg.toTyped n ck).spendSys.simProve :
          ProbComp (ACT.chalBindReply wordActTypes qry × ActChalBindSimState wordActCarriers)))).run
        st) := by
  let typedOracle : (qry : ACT.ChalBindQuery wordActTypes) →
      StateT (ActChalBindSimState wordActCarriers) ProbComp (ACT.chalBindReply wordActTypes qry) :=
    fun qry s => match qry with
    | .clientSpend tid chal debit =>
      match s.tokens[tid]? with
      | some (some ht) =>
        if !decide (debit ≤ (cfg.toTyped n ck).maxCredit ∧ debit ≤ ht.t + ht.x ∧
            ht.t + ht.x - debit ≤ (cfg.toTyped n ck).maxCredit) then pure (none, s)
        else do
          let nf ← if s.honestNullifiers.length = jStar then pure nfStar
                   else (cfg.toTyped n ck).deriveNf <$> (cfg.toTyped n ck).nfSecretGen
          let rNext ← (cfg.toTyped n ck).mint.com.openSample
          let tNext := ht.t + ht.x - debit
          let cNext := (cfg.toTyped n ck).mint.com.eval ⟨dummyNfSec n, dummyCtx n, 0⟩ rNext
          let pf ← (cfg.toTyped n ck).spendSys.simProve
            ⟨pk, ht.ctxIss, chal, nf, debit, cNext⟩
          let psid := s.pendingSpends.length
          return (some (psid, ⟨nf, debit, cNext, pf⟩),
            { s with
              tokens := s.tokens.set tid none
              pendingSpends := s.pendingSpends ++
                [some ⟨0, ht.ctxIss, dummyNfSec n, tNext, cNext⟩]
              honestNullifiers := nf :: s.honestNullifiers
              logged := ⟨nf, ht.ctxIss, chal, debit⟩ :: s.logged })
      | _ => pure (none, s)
    | other =>
      ((actChalBindSimExtHandler (cfg.toTyped n ck) ⟨dummyNfSec n, dummyCtx n, 0⟩ pk sk
        other).run s).run (cfg.toTyped n ck).spendSys.simProve
  intro α comp
  induction comp with
  | pure a =>
    intro st
    simp [OracleComp.interpret, ProbOracleComp.simulate, ProbOracleComp.runState]
  | liftBind q cont ih =>
    intro st
    cases q with
    | inl m =>
      have hL :
          ProbComp.eval ((OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
              (actChalBindInvHandlerWord cfg dummyNfSec dummyCtx n ck pk sk jStar nfStar))
            (.liftBind (.inl m) cont)).run st) =
          (ProbComp.eval (ProbComp.unifFin m)).bind fun x =>
            ProbComp.eval ((OracleComp.interpret
              (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
                (actChalBindInvHandlerWord cfg dummyNfSec dummyCtx n ck pk sk jStar nfStar))
              (cont x)).run st) := by
        change ProbComp.eval (ProbComp.unifFin m >>= fun x =>
          StateT.run (OracleComp.interpret _ (cont x)) st) = _
        simp only [ProbComp.eval_bind]
      have hR :
          ProbComp.eval (((ProbOracleComp.simulate
            (fun req : Unit × List Bool =>
              encodeActChalBindReply (actChalBindQueryDecoder.decode req.2) <$>
                ProbOracleComp.query (actChalBindQueryDecoder.decode req.2))
            (.liftBind (.inl m) cont)).runState typedOracle).run st) =
          (ProbComp.eval (ProbComp.unifFin m)).bind fun x =>
            ProbComp.eval (((ProbOracleComp.simulate
              (fun req : Unit × List Bool =>
                encodeActChalBindReply (actChalBindQueryDecoder.decode req.2) <$>
                  ProbOracleComp.query (actChalBindQueryDecoder.decode req.2))
              (cont x)).runState typedOracle).run st) := by
        change ProbComp.eval (ProbComp.unifFin m >>= fun x =>
          ((ProbOracleComp.simulate _ (cont x)).runState typedOracle).run st) = _
        simp only [ProbComp.eval_bind]
      rw [hL, hR]
      exact congrArg _ (funext fun x => ih x st)
    | inr req =>
      have hL :
          ProbComp.eval ((OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
              (actChalBindInvHandlerWord cfg dummyNfSec dummyCtx n ck pk sk jStar nfStar))
            (.liftBind (.inr req) cont)).run st) =
          (ProbComp.eval
            (actChalBindInvHandlerWord cfg dummyNfSec dummyCtx n ck pk sk jStar nfStar req st)).bind
            fun res =>
              ProbComp.eval ((OracleComp.interpret
                (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
                  (actChalBindInvHandlerWord cfg dummyNfSec dummyCtx n ck pk sk jStar nfStar))
                (cont res.1)).run res.2) := by
        change ProbComp.eval
          (actChalBindInvHandlerWord cfg dummyNfSec dummyCtx n ck pk sk jStar nfStar req st >>=
            fun p => StateT.run (OracleComp.interpret _ (cont p.1)) p.2) = _
        simp only [ProbComp.eval_bind]
      have hR :
          ProbComp.eval (((ProbOracleComp.simulate
            (fun r : Unit × List Bool =>
              encodeActChalBindReply (actChalBindQueryDecoder.decode r.2) <$>
                ProbOracleComp.query (actChalBindQueryDecoder.decode r.2))
            (.liftBind (.inr req) cont)).runState typedOracle).run st) =
          (ProbComp.eval (typedOracle (actChalBindQueryDecoder.decode req.2) st)).bind fun res =>
            ProbComp.eval (((ProbOracleComp.simulate
              (fun r : Unit × List Bool =>
                encodeActChalBindReply (actChalBindQueryDecoder.decode r.2) <$>
                  ProbOracleComp.query (actChalBindQueryDecoder.decode r.2))
              (cont (encodeActChalBindReply (actChalBindQueryDecoder.decode req.2)
                res.1))).runState typedOracle).run res.2) := by
        change ProbComp.eval
          ((typedOracle (actChalBindQueryDecoder.decode req.2) st) >>= fun p =>
            ((ProbOracleComp.simulate _
              (cont (encodeActChalBindReply (actChalBindQueryDecoder.decode req.2) p.1))).runState
              typedOracle).run p.2) = _
        simp only [ProbComp.eval_bind]
      have hstep :
          ProbComp.eval
            (actChalBindInvHandlerWord cfg dummyNfSec dummyCtx n ck pk sk jStar nfStar req st) =
          (ProbComp.eval (typedOracle (actChalBindQueryDecoder.decode req.2) st)).map
            fun p => (encodeActChalBindReply (actChalBindQueryDecoder.decode req.2) p.1, p.2) := by
        dsimp only [actChalBindInvHandlerWord, typedOracle]
        cases actChalBindQueryDecoder.decode req.2 with
        | issue ireq c₀ ctxIss =>
          dsimp only [StateT.run, actChalBindSimExtHandler]
          simp only [encodeActChalBindReply]
          by_cases hc : (!(decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit n) &&
              actValidInitCredit (cfg.toTyped n ck) c₀ &&
              cfg.issueSys.verify n ck (encActIssueStmt ⟨ctxIss, c₀, ireq.c⟩) ireq.proof)) = true
          · have hc' : (!(decide (0 < c₀ ∧ c₀ ≤ (cfg.toTyped n ck).maxCredit) &&
                actValidInitCredit (cfg.toTyped n ck) c₀ &&
                (cfg.toTyped n ck).mint.issueProof.verify ⟨ctxIss, c₀, ireq.c⟩ ireq.proof)) =
                true := hc
            rw [ite_eq_left hc, ite_eq_left hc']
            simp [ProbOracleComp.run_pure, pmf_norm]
          · have hc' : ¬(!(decide (0 < c₀ ∧ c₀ ≤ (cfg.toTyped n ck).maxCredit) &&
                actValidInitCredit (cfg.toTyped n ck) c₀ &&
                (cfg.toTyped n ck).mint.issueProof.verify ⟨ctxIss, c₀, ireq.c⟩ ireq.proof)) =
                true := hc
            rw [ite_eq_right hc, ite_eq_right hc']
            simp [ProbOracleComp.run_sample, WordActConfig.toTyped, WordSignatureScheme.toScheme,
              pmf_norm]
        | spend sreq ctxIss chal =>
          dsimp only [StateT.run, actChalBindSimExtHandler]
          simp only [encodeActChalBindReply]
          by_cases hc : (decide (sreq.debit ≤ cfg.maxCredit n) &&
              cfg.spendSys.verify n ck
                (encActSpendStmt ⟨pk, ctxIss, chal, sreq.nf, sreq.debit, sreq.cNext⟩)
                sreq.proof) = true
          · have hc' : (decide (sreq.debit ≤ (cfg.toTyped n ck).maxCredit) &&
                (cfg.toTyped n ck).spendSys.verify
                  ⟨pk, ctxIss, chal, sreq.nf, sreq.debit, sreq.cNext⟩ sreq.proof) = true := hc
            rw [ite_eq_left hc, ite_eq_left hc']
            simp [ProbOracleComp.run_pure, pmf_norm]
          · have hc' : ¬(decide (sreq.debit ≤ (cfg.toTyped n ck).maxCredit) &&
                (cfg.toTyped n ck).spendSys.verify
                  ⟨pk, ctxIss, chal, sreq.nf, sreq.debit, sreq.cNext⟩ sreq.proof) = true := hc
            rw [ite_eq_right hc, ite_eq_right hc']
            simp [ProbOracleComp.run_pure, pmf_norm]
        | refund rid amount =>
          dsimp only [StateT.run, actChalBindSimExtHandler]
          simp only [encodeActChalBindReply]
          rcases st.pendingRef[rid]? with _ | _ | refSt <;> dsimp only
          · simp [ProbOracleComp.run_pure, pmf_norm]
          · simp [ProbOracleComp.run_pure, pmf_norm]
          · by_cases hc : (!decide (amount ≤ cfg.maxCredit n)) = true
            · have hc' : (!decide (amount ≤ (cfg.toTyped n ck).maxCredit)) = true := hc
              rw [ite_eq_left hc, ite_eq_left hc']
              simp [ProbOracleComp.run_pure, pmf_norm]
            · have hc' : ¬(!decide (amount ≤ (cfg.toTyped n ck).maxCredit)) = true := hc
              rw [ite_eq_right hc, ite_eq_right hc']
              simp [ProbOracleComp.run_sample, WordActConfig.toTyped, WordSignatureScheme.toScheme,
                pmf_norm]
        | clientIssue c₀ ctxIss =>
          dsimp only [StateT.run, actChalBindSimExtHandler]
          simp only [encodeActChalBindReply]
          by_cases hguard : (!(decide (0 < c₀ ∧ c₀ ≤ cfg.maxCredit n) &&
              actValidInitCredit (cfg.toTyped n ck) c₀)) = true
          · have hguard' : (!(decide (0 < c₀ ∧ c₀ ≤ (cfg.toTyped n ck).maxCredit) &&
                actValidInitCredit (cfg.toTyped n ck) c₀)) = true := hguard
            rw [ite_eq_left hguard, ite_eq_left hguard']
            simp [ProbOracleComp.run_pure, pmf_norm]
          · have hguard' : ¬(!(decide (0 < c₀ ∧ c₀ ≤ (cfg.toTyped n ck).maxCredit) &&
                actValidInitCredit (cfg.toTyped n ck) c₀)) = true := hguard
            rw [ite_eq_right hguard, ite_eq_right hguard']
            have hite1 : (if (cfg.toTyped n ck).proofFreeIssue then (0 : ℕ) else c₀) =
                (if cfg.proofFreeIssue then 0 else c₀) := by
              by_cases hpf : cfg.proofFreeIssue = true
              · have hpf' : (cfg.toTyped n ck).proofFreeIssue = true := hpf
                rw [ite_eq_left hpf, ite_eq_left hpf']
              · have hpf' : ¬(cfg.toTyped n ck).proofFreeIssue = true := hpf
                rw [ite_eq_right hpf, ite_eq_right hpf']
            have hite2 : (if (cfg.toTyped n ck).proofFreeIssue then c₀ else (0 : ℕ)) =
                (if cfg.proofFreeIssue then c₀ else 0) := by
              by_cases hpf : cfg.proofFreeIssue = true
              · have hpf' : (cfg.toTyped n ck).proofFreeIssue = true := hpf
                rw [ite_eq_left hpf, ite_eq_left hpf']
              · have hpf' : ¬(cfg.toTyped n ck).proofFreeIssue = true := hpf
                rw [ite_eq_right hpf, ite_eq_right hpf']
            simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample,
              ProbComp.eval_bind, PMF.map_bind, hite1, hite2]
            refine congrArg _ (funext fun r => congrArg _ (funext fun pf => ?_))
            by_cases hv : (!cfg.issueSys.verify n ck (encActIssueStmt ⟨ctxIss, c₀,
                cfg.com.eval n ck (encActComMsg ⟨dummyNfSec n, dummyCtx n, 0⟩) r⟩) pf) = true
            · have hv' : (!(cfg.toTyped n ck).mint.issueProof.verify ⟨ctxIss, c₀,
                  (cfg.toTyped n ck).mint.com.eval ⟨dummyNfSec n, dummyCtx n, 0⟩ r⟩ pf) = true :=
                hv
              rw [ite_eq_left hv, ite_eq_left hv']
              simp [ProbOracleComp.run_pure, pmf_norm]
            · have hv' : ¬(!(cfg.toTyped n ck).mint.issueProof.verify ⟨ctxIss, c₀,
                  (cfg.toTyped n ck).mint.com.eval ⟨dummyNfSec n, dummyCtx n, 0⟩ r⟩ pf) = true :=
                hv
              rw [ite_eq_right hv, ite_eq_right hv']
              simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample,
                ProbComp.eval_bind, PMF.map_bind]
              refine congrArg _ (funext fun σ => ?_)
              by_cases hsv : (!cfg.sig.verify pk (cfg.tag n ck
                  (cfg.com.eval n ck (encActComMsg ⟨dummyNfSec n, dummyCtx n, 0⟩) r)
                  (actIssueAttr cfg.proofFreeIssue c₀ ctxIss)) σ) = true
              · have hsv' : (!(cfg.toTyped n ck).mint.sig.verify pk
                    ((cfg.toTyped n ck).mint.tag
                      ((cfg.toTyped n ck).mint.com.eval ⟨dummyNfSec n, dummyCtx n, 0⟩ r)
                      (actIssueAttr (cfg.toTyped n ck).proofFreeIssue c₀ ctxIss)) σ) = true := hsv
                rw [ite_eq_left hsv, ite_eq_left hsv']
                simp [ProbOracleComp.run_pure, pmf_norm]
              · have hsv' : ¬(!(cfg.toTyped n ck).mint.sig.verify pk
                    ((cfg.toTyped n ck).mint.tag
                      ((cfg.toTyped n ck).mint.com.eval ⟨dummyNfSec n, dummyCtx n, 0⟩ r)
                      (actIssueAttr (cfg.toTyped n ck).proofFreeIssue c₀ ctxIss)) σ) = true := hsv
                rw [ite_eq_right hsv, ite_eq_right hsv']
                simp [ProbOracleComp.run_pure, WordActConfig.toTyped, actBlindComOfWord,
                  blindComOfWord, pmf_norm]
        | clientSpend tid chal debit =>
          simp only [encodeActChalBindReply]
          rcases st.tokens[tid]? with _ | _ | ht <;> dsimp only
          · simp [pmf_norm]
          · simp [pmf_norm]
          · by_cases hguard : (!decide (debit ≤ cfg.maxCredit n ∧ debit ≤ ht.t + ht.x ∧
                ht.t + ht.x - debit ≤ cfg.maxCredit n)) = true
            · have hguard' : (!decide (debit ≤ (cfg.toTyped n ck).maxCredit ∧
                  debit ≤ ht.t + ht.x ∧
                  ht.t + ht.x - debit ≤ (cfg.toTyped n ck).maxCredit)) = true := hguard
              rw [ite_eq_left hguard, ite_eq_left hguard']
              simp [pmf_norm]
            · have hguard' : ¬(!decide (debit ≤ (cfg.toTyped n ck).maxCredit ∧
                  debit ≤ ht.t + ht.x ∧
                  ht.t + ht.x - debit ≤ (cfg.toTyped n ck).maxCredit)) = true := hguard
              rw [ite_eq_right hguard, ite_eq_right hguard']
              by_cases hj : st.honestNullifiers.length = jStar
              · rw [ite_eq_left hj, ite_eq_left hj]
                simp [WordActConfig.toTyped, actBlindComOfWord, blindComOfWord, pmf_norm,
                  Function.comp_def]
              · rw [ite_eq_right hj, ite_eq_right hj]
                simp [WordActConfig.toTyped, actBlindComOfWord, blindComOfWord, pmf_norm,
                  Function.comp_def]
        | clientFinalize psid resp =>
          dsimp only [StateT.run, actChalBindSimExtHandler]
          simp only [encodeActChalBindReply]
          rcases st.pendingSpends[psid]? with _ | _ | hpsVal <;> dsimp only
          · simp [ProbOracleComp.run_pure, pmf_norm]
          · simp [ProbOracleComp.run_pure, pmf_norm]
          · by_cases hc : (decide (resp.refund ≤ cfg.maxCredit n) &&
                cfg.sig.verify pk
                  (cfg.tag n ck hpsVal.cNext ⟨false, resp.refund, hpsVal.ctxIss⟩) resp.sig) = true
            · have hc' : (decide (resp.refund ≤ (cfg.toTyped n ck).maxCredit) &&
                  (cfg.toTyped n ck).mint.sig.verify pk
                    ((cfg.toTyped n ck).mint.tag hpsVal.cNext ⟨false, resp.refund, hpsVal.ctxIss⟩)
                    resp.sig) = true := hc
              rw [ite_eq_left hc, ite_eq_left hc']
              simp [ProbOracleComp.run_pure, pmf_norm]
            · have hc' : ¬(decide (resp.refund ≤ (cfg.toTyped n ck).maxCredit) &&
                  (cfg.toTyped n ck).mint.sig.verify pk
                    ((cfg.toTyped n ck).mint.tag hpsVal.cNext ⟨false, resp.refund, hpsVal.ctxIss⟩)
                    resp.sig) = true := hc
              rw [ite_eq_right hc, ite_eq_right hc']
              simp [ProbOracleComp.run_pure, pmf_norm]
      rw [hL, hR, hstep, PMF.bind_map]
      exact congrArg _ (funext fun res => ih _ res.2)

/-- Exact constant-padded dyadic success-probability equality between `actChalBindInverterWord`
(in `actDeriveNfInversionWordGame`) and the `cfg.com.keyGen n`-averaged typed
`inversionExperiment` of `actChalBindInverter`, holding for every `Q n : ℕ` (including `0`). -/
theorem succProbability_inversionGame_actChalBindInverterWord_eq (cfg : WordActConfig)
    (mode : ACT.VerifiabilityMode) (dummyNfSec dummyCtx : ℕ → List Bool) (Q : ℕ → ℕ)
    (spendExtract : WordActSpendExtractor) (A : WordActChalBindAdversary) (n : ℕ) :
    ((dyadicSize (Q n) : ℕ) : ℝ) *
        (Game.succProbability (ProbComp.eval (actDeriveNfInversionWordGame cfg
          (actChalBindInverterWord cfg mode dummyNfSec dummyCtx Q spendExtract A) n)) : ℝ) =
      ((Q n : ℕ) : ℝ) *
        (Game.succProbability ((ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
          ProbComp.eval (inversionExperiment (cfg.nfSecretGen n) (cfg.deriveNf n)
            (actChalBindInverter (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n) (Q n)
              (spendExtract.extract n ck) (A.toTyped n ck)))) : ℝ) +
      ((dyadicSize (Q n) - Q n : ℕ) : ℝ) *
        (Game.succProbability (ProbComp.eval
          (inversionExperiment (cfg.nfSecretGen n) (cfg.deriveNf n)
            (fun _ => pure (dummyNfSec n)))) : ℝ) := by
  let slotGame (j : ℕ) : Game :=
    (ProbComp.eval (cfg.nfSecretGen n)).bind fun x =>
      let y := cfg.deriveNf n x
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        (ProbComp.eval (cfg.sig.keyGen n)).bind fun kp =>
          let vk? : Option (List Bool) :=
            match (generalizing := false) mode with | .pub => some kp.1 | .priv => none
          (ProbComp.eval ((OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
              (actChalBindInvHandlerWord cfg dummyNfSec dummyCtx n ck kp.1 kp.2 j y))
            (A n (encActKeyInput (ck, kp.1, vk?)))).run ⟨[], [], [], [], []⟩)).bind fun outSt =>
            PMF.pure (cfg.deriveNf n (match spendExtract.extract n ck
                ⟨kp.1, outSt.1.ctxIss, outSt.1.chal, outSt.1.req.nf, outSt.1.req.debit,
                  outSt.1.req.cNext⟩ outSt.1.req.proof with
              | some w => w.nfSec
              | none => dummyNfSec n) == y)
  let padGame : Game :=
    ProbComp.eval (inversionExperiment (cfg.nfSecretGen n) (cfg.deriveNf n)
      (fun _ => pure (dummyNfSec n)))
  have hwordLaw :
      ProbComp.eval (actDeriveNfInversionWordGame cfg
        (actChalBindInverterWord cfg mode dummyNfSec dummyCtx Q spendExtract A) n) =
      (PMF.uniformOfFintype (Fin (dyadicSize (Q n)))).bind fun i =>
        if i.val < Q n then slotGame i.val else padGame := by
    simp only [actDeriveNfInversionWordGame, inversionExperiment, actChalBindInverterWord,
      ProbComp.eval_bind, ProbComp.eval_sampleDyadicIndex, PMF.bind_map, PMF.bind_bind,
      Function.comp_def]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun i => ?_)
    by_cases hi : i.val < Q n
    · simp only [hi, ↓reduceIte, slotGame, pmf_norm]
      refine congrArg _ (funext fun x => congrArg _ (funext fun ck =>
        congrArg _ (funext fun kp => congrArg _ (funext fun outSt => ?_))))
      cases spendExtract.extract n ck
          ⟨kp.1, outSt.1.ctxIss, outSt.1.chal, outSt.1.req.nf, outSt.1.req.debit,
            outSt.1.req.cNext⟩ outSt.1.req.proof <;> simp [pmf_norm]
    · simp only [hi, ↓reduceIte, padGame, inversionExperiment, pmf_norm]
  rw [hwordLaw, Game.succProbability_uniform, Fintype.card_fin]
  simp only [NNReal.coe_div, NNReal.coe_sum, NNReal.coe_natCast]
  have hMpos : 0 < dyadicSize (Q n) := Nat.lt_of_le_of_lt (Nat.zero_le _) (lt_dyadicSize (Q n))
  have hMne : ((dyadicSize (Q n) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hMpos.ne'
  rw [mul_div_cancel₀ _ hMne]
  have hsplit :
      (∑ i : Fin (dyadicSize (Q n)),
        (Game.succProbability (if i.val < Q n then slotGame i.val else padGame) : ℝ)) =
      (∑ j ∈ Finset.range (Q n), (Game.succProbability (slotGame j) : ℝ)) +
        ((dyadicSize (Q n) - Q n : ℕ) : ℝ) * (Game.succProbability padGame : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun j => (Game.succProbability (if j < Q n then slotGame j else padGame) : ℝ)),
      ← Finset.sum_range_add_sum_Ico _ (lt_dyadicSize (Q n)).le]
    have h1 :
        ∑ j ∈ Finset.range (Q n),
          (Game.succProbability (if j < Q n then slotGame j else padGame) : ℝ) =
        ∑ j ∈ Finset.range (Q n), (Game.succProbability (slotGame j) : ℝ) :=
      Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (Finset.mem_range.mp hj)]
    have h2 :
        ∑ j ∈ Finset.Ico (Q n) (dyadicSize (Q n)),
          (Game.succProbability (if j < Q n then slotGame j else padGame) : ℝ) =
        ((dyadicSize (Q n) - Q n : ℕ) : ℝ) * (Game.succProbability padGame : ℝ) := by
      have hcongr :
          ∑ j ∈ Finset.Ico (Q n) (dyadicSize (Q n)),
            (Game.succProbability (if j < Q n then slotGame j else padGame) : ℝ) =
          ∑ _ ∈ Finset.Ico (Q n) (dyadicSize (Q n)), (Game.succProbability padGame : ℝ) :=
        Finset.sum_congr rfl fun j hj => by
          rw [ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hj).1)]
      rw [hcongr, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [h1, h2]
  rw [hsplit]
  congr 1
  cases hQ : Q n with
  | zero => simp
  | succ q =>
    have htypedLaw :
        ((ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
          ProbComp.eval (inversionExperiment (cfg.nfSecretGen n) (cfg.deriveNf n)
            (actChalBindInverter (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n) (q + 1)
              (spendExtract.extract n ck) (A.toTyped n ck)))) =
        (PMF.uniformOfFintype (Fin (q + 1))).bind fun i => slotGame i.val := by
      have hLHS :
          ((ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
            ProbComp.eval (inversionExperiment (cfg.nfSecretGen n) (cfg.deriveNf n)
              (actChalBindInverter (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n) (q + 1)
                (spendExtract.extract n ck) (A.toTyped n ck)))) =
          (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
            (ProbComp.eval (cfg.nfSecretGen n)).bind fun x =>
              (PMF.uniformOfFintype (Fin (q + 1))).bind fun i =>
                (ProbComp.eval (cfg.sig.keyGen n)).bind fun kp =>
                  let vk? : Option (List Bool) :=
                    match (generalizing := false) mode with | .pub => some kp.1 | .priv => none
                  (ProbComp.eval ((OracleComp.interpret
                    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
                      (actChalBindInvHandlerWord cfg dummyNfSec dummyCtx n ck kp.1 kp.2
                        i.val (cfg.deriveNf n x)))
                    (A n (encActKeyInput (ck, kp.1, vk?)))).run ⟨[], [], [], [], []⟩)).bind
                    fun outSt =>
                      PMF.pure (cfg.deriveNf n (match spendExtract.extract n ck
                          ⟨kp.1, outSt.1.ctxIss, outSt.1.chal, outSt.1.req.nf, outSt.1.req.debit,
                            outSt.1.req.cNext⟩ outSt.1.req.proof with
                        | some w => w.nfSec
                        | none => dummyNfSec n) == cfg.deriveNf n x) := by
        refine congrArg _ (funext fun ck => ?_)
        simp only [inversionExperiment, actChalBindInverter, WordActChalBindAdversary.toTyped,
          ProbComp.eval_bind, ProbComp.eval_unifFin, PMF.bind_bind]
        refine congrArg _ (funext fun x => congrArg _ (funext fun i =>
          congrArg _ (funext fun kp => ?_)))
        refine congrArg₂ PMF.bind ?_ (funext fun outSt => ?_)
        · have heq := (eval_runActChalBindInvHandlerWord_eq cfg dummyNfSec dummyCtx n ck kp.1 kp.2
            i.val (cfg.deriveNf n x)
            (A n (encActKeyInput (ck, kp.1,
              match (generalizing := false) mode with | .pub => some kp.1 | .priv => none)))
            ⟨[], [], [], [], []⟩).symm
          refine Eq.trans ?_ heq
          congr 3
          funext qry s
          cases qry with
          | clientSpend tid chal debit =>
            rcases h : s.tokens[tid]? with _ | _ | ht <;> simp only [h]
          | _ => rfl
        cases spendExtract.extract n ck
            ⟨kp.1, outSt.1.ctxIss, outSt.1.chal, outSt.1.req.nf, outSt.1.req.debit,
              outSt.1.req.cNext⟩ outSt.1.req.proof <;>
          simp [pmf_norm]
      rw [hLHS, PMF.bind_comm]
      trans ((ProbComp.eval (cfg.nfSecretGen n)).bind fun x =>
        (PMF.uniformOfFintype (Fin (q + 1))).bind fun i =>
          (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
            (ProbComp.eval (cfg.sig.keyGen n)).bind fun kp =>
              let vk? : Option (List Bool) :=
                match (generalizing := false) mode with | .pub => some kp.1 | .priv => none
              (ProbComp.eval ((OracleComp.interpret
                (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
                  (actChalBindInvHandlerWord cfg dummyNfSec dummyCtx n ck kp.1 kp.2
                    i.val (cfg.deriveNf n x)))
                (A n (encActKeyInput (ck, kp.1, vk?)))).run ⟨[], [], [], [], []⟩)).bind
                fun outSt =>
                  PMF.pure (cfg.deriveNf n (match spendExtract.extract n ck
                      ⟨kp.1, outSt.1.ctxIss, outSt.1.chal, outSt.1.req.nf, outSt.1.req.debit,
                        outSt.1.req.cNext⟩ outSt.1.req.proof with
                    | some w => w.nfSec
                    | none => dummyNfSec n) == cfg.deriveNf n x))
      · refine congrArg _ (funext fun x => ?_)
        exact PMF.bind_comm _ _ _
      · exact PMF.bind_comm _ _ _
    rw [htypedLaw, Game.succProbability_uniform, Fintype.card_fin]
    simp only [NNReal.coe_div, NNReal.coe_sum, NNReal.coe_natCast]
    have hqne : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ hqne,
      Fin.sum_univ_eq_sum_range (fun j => (Game.succProbability (slotGame j) : ℝ))]

end DeriveNfInverter

/-! ### 5. Concrete word-level bound and asymptotic challenge-binding headlines -/

section Headlines

/-- Existence of a unary polynomial-time query-count bound `Q` covering all calls of a uniform
strict oracle-PPT `WordActChalBindAdversary` on supported `(ck, pk)` key inputs. -/
theorem exists_actChalBindQueryBound (cfg : WordActConfig) (mode : ACT.VerifiabilityMode)
    {A : WordActChalBindAdversary} (hA : IsOraclePPT encActChalBindOutput A) :
    ∃ Q : ℕ → ℕ,
      ComputableInPolyTime Q encUnary encUnary ∧
      ∀ n, ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support,
        ∀ kp ∈ (ProbComp.eval (cfg.sig.keyGen n)).support,
          (A n (encActKeyInput (ck, kp.1,
            match mode with | .pub => some kp.1 | .priv => none))).IsQueryBounded (Q n) := by
  obtain ⟨kc, kd, hkc⟩ := cfg.com.keyGen_ppt.length_le
  simp only [encUnary_apply, List.length_replicate, encBits_apply] at hkc
  obtain ⟨sc, sd, hsc⟩ := cfg.sig.keyGen_ppt.length_le
  simp only [encUnary_apply, List.length_replicate, encBits_apply, length_encProd] at hsc
  obtain ⟨ac, ad, hac⟩ := hA.query_bounds
  let Q (n : ℕ) : ℕ :=
    ac * (n + 8 * (kc * (n + 1) ^ kd) + 16 * (sc * (n + 1) ^ sd) + 32) ^ ad
  refine ⟨Q, by dsimp only [Q]; fun_prop, fun n ck hck kp hkp => ?_⟩
  have hckL : ck.length ≤ kc * (n + 1) ^ kd := hkc n ck hck
  have hpkL : kp.1.length ≤ sc * (n + 1) ^ sd := by
    have hkpL := hsc n kp hkp
    omega
  have hinL : (encActKeyInput (ck, kp.1,
      match mode with | .pub => some kp.1 | .priv => none)).length ≤
      8 * (kc * (n + 1) ^ kd) + 16 * (sc * (n + 1) ^ sd) + 30 := by
    cases mode <;> (
      simp only [encActKeyInput, length_encProd, encSilentOption_some, encSilentOption_none,
        List.length_cons, List.length_nil, encBits_apply]
      omega)
  exact (hac n _).1.mono (Nat.mul_le_mul_left ac (Nat.pow_le_pow_left (by omega) ad))

private lemma succProb_bind_le_add_mul {α : Type} (μ : PMF α) (c : ℝ≥0)
    (g g₁ g₂ : α → Game)
    (h : ∀ a ∈ μ.support,
      Game.succProbability (g a) ≤
        Game.succProbability (g₁ a) + c * Game.succProbability (g₂ a)) :
    Game.succProbability (μ.bind g) ≤
      Game.succProbability (μ.bind g₁) + c * Game.succProbability (μ.bind g₂) := by
  have htsum : (μ.bind g) true ≤ (μ.bind g₁) true + (c : ℝ≥0∞) * (μ.bind g₂) true := by
    simp only [PMF.bind_apply, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_le_tsum fun a => ?_
    by_cases ha : μ a = 0
    · simp [ha]
    · have hle := ENNReal.coe_le_coe.mpr (h a ha)
      simp only [Game.succProbability, ENNReal.coe_add, ENNReal.coe_mul,
        ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] at hle
      have hmul := mul_le_mul_right hle (μ a)
      rw [mul_add, mul_left_comm] at hmul
      exact hmul
  have hfin : (μ.bind g₁) true + (c : ℝ≥0∞) * (μ.bind g₂) true ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _,
      ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _)⟩
  simpa only [Game.succProbability,
    ENNReal.toNNReal_add (PMF.apply_ne_top _ _)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _)),
    ENNReal.toNNReal_mul, ENNReal.toNNReal_coe] using ENNReal.toNNReal_mono hfin htsum

/-- Concrete word-level `ACT-ChalBind` spend challenge-binding bound over `WordActConfig`,
combining the ZK distinguisher (`actChalBindZKDistWord`), dyadic-scaled commitment hiding
(`actChalBindHideDistWord`), fresh-statement simulation-extractability (`actChalBindSimExtAdvWord`),
and dyadic-scaled one-way `deriveNf` inversion (`actChalBindInverterWord`). -/
theorem succProbability_actChalBindWordGame_le (cfg : WordActConfig)
    (zkBound comBound proofBound : ℕ → ℕ → ℕ)
    (mode : ACT.VerifiabilityMode) (dummyNfSec dummyCtx : ℕ → List Bool)
    (Q : ℕ → ℕ) (spendExtract : WordActSpendExtractor)
    (A : WordActChalBindAdversary)
    (k : ℕ) (Control : Type) (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ)
    (hreal : ∀ (m : ℕ) (ckWord : List Bool) (Store : Type)
      (oracle : Unit × List Bool → StateT Store PMF (List Bool)) (s : Store),
      ProbOracleComp.runWith oracle
        (encBool <$> actChalBindHideProgWord cfg comBound mode dummyNfSec dummyCtx A m ckWord) s =
        (BitString.uniformList (c * ((encProd encUnary encBits (m, ckWord)).length + 1) ^ d)).bind
          fun coins => ProbOracleComp.runWith oracle
            (machine.runCoins (fun op w => ProbOracleComp.query (op, w)) coins
              (encProd encUnary encBits (m, ckWord))) s)
    (n : ℕ)
    (hSpend : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support,
      (cfg.toTyped n ck).spendSys.Complete)
    (hQ : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support,
      ∀ kp ∈ (ProbComp.eval (cfg.sig.keyGen n)).support,
        (A n (encActKeyInput (ck, kp.1,
          match (generalizing := false) mode with
          | .pub => some kp.1 | .priv => none))).IsQueryBounded (Q n))
    (hzkComLen : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support,
      ∀ (cid : ℕ) (m : ActComMsg (List Bool) (List Bool)) (r : List Bool),
        cid < Q n → r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
        (encProd encNat encBits (cid, cfg.com.eval n ck (encActComMsg m) r)).length ≤
          zkBound n (ck.length + (encActZKQuery (SecretOpeningZKQuery.commit
            (Stmt := ActZKStmt wordActCarriers) (AuxWit := ActZKAux wordActCarriers) m)).length))
    (hzkPfLen : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support,
      ∀ (useSim : Bool) (handles : List ℕ) (stmt : ActZKStmt wordActCarriers)
        (aux : ActZKAux wordActCarriers)
        (zk : List (ActComMsg (List Bool) (List Bool) × List Bool)),
        zk.length ≤ Q n → ActZKListOk cfg n zk →
        ∀ res ∈ (ProbComp.eval (secretOpeningZKOracle (cfg.toTyped n ck).mint.com
          (actCombinedSys (cfg.toTyped n ck)) actMkWit useSim
          (.prove handles stmt aux) zk)).support,
          (encSilentOption encActZKProof res.1).length ≤
            zkBound n (ck.length + (encActZKQuery (SecretOpeningZKQuery.prove
              (Msg := ActComMsg (List Bool) (List Bool)) handles stmt aux)).length))
    (hcomBound : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support,
      ∀ (m₀ m₁ : ActComMsg (List Bool) (List Bool)) (sel : Bool) (r : List Bool),
        r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
        (cfg.com.eval n ck (encActComMsg (if sel then m₁ else m₀)) r).length ≤
          comBound n (ck.length + (encProd encBits encBits
            (encActComMsg m₀, encActComMsg m₁)).length))
    (hproofBound : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support,
      ∀ stmtWord pf, pf ∈ (ProbComp.eval (cfg.spendSys.simulate n ck stmtWord)).support →
        pf.length ≤ proofBound n (ck.length + stmtWord.length)) :
    (Game.succProbability (ProbComp.eval (actChalBindWordGame cfg mode A n)) : ℝ) ≤
      (Game.advantage
        (actZKWordGame cfg (actChalBindZKDistWord cfg zkBound mode A) false n)
        (actZKWordGame cfg (actChalBindZKDistWord cfg zkBound mode A) true n) : ℝ) +
      ((dyadicSize (Q n) : ℕ) : ℝ) *
        (Game.advantage
          (cfg.com.toCommitmentScheme.hidingGame cfg.com.keyDist
            (actChalBindHideDistWord cfg Q k Control machine c d) false n)
          (cfg.com.toCommitmentScheme.hidingGame cfg.com.keyDist
            (actChalBindHideDistWord cfg Q k Control machine c d) true n) : ℝ) +
      (Game.succProbability (simExtractFailWordGame actSpendStmtDecoder cfg.com.keyGen
        (fun m ck => (cfg.toTyped m ck).spendSys) spendExtract.extract
        (actChalBindSimExtAdvWord cfg proofBound mode dummyNfSec dummyCtx A) n) : ℝ) +
      ((dyadicSize (Q n) : ℕ) : ℝ) *
        (Game.succProbability (ProbComp.eval (actDeriveNfInversionWordGame cfg
          (actChalBindInverterWord cfg mode dummyNfSec dummyCtx Q spendExtract A) n)) : ℝ) := by
  -- Bridge 0: real `actChalBindWordGame` = `actZKWordGame ... false`.
  have hG0 : ProbComp.eval (actChalBindWordGame cfg mode A n) =
      actZKWordGame cfg (actChalBindZKDistWord cfg zkBound mode A) false n := by
    rw [eval_actZKWordGame_actChalBindZKDistWord_eq cfg zkBound mode A false n (Q n) hQ hzkComLen
      (fun ck hck handles stmt aux zk hlen hzk res hres =>
        hzkPfLen ck hck false handles stmt aux zk hlen hzk res hres)]
    simp only [actChalBindWordGame, ProbComp.eval_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ck hck =>
      eval_actChalBindExperiment_eq_zk_false (cfg.toTyped n ck) (hSpend ck hck) mode
        (A.toTyped n ck)
  -- Hop 1: `ZK(false)` to `ZK(true)`.
  have hHop1 :
      (Game.succProbability (actZKWordGame cfg (actChalBindZKDistWord cfg zkBound mode A)
        false n) : ℝ) ≤
      (Game.succProbability (actZKWordGame cfg (actChalBindZKDistWord cfg zkBound mode A)
        true n) : ℝ) +
      (Game.advantage
        (actZKWordGame cfg (actChalBindZKDistWord cfg zkBound mode A) false n)
        (actZKWordGame cfg (actChalBindZKDistWord cfg zkBound mode A) true n) : ℝ) :=
    Game.coe_succProbability_le_add_of_advantage_le le_rfl
  -- Bridge 1: `actZKWordGame ... true` = `multiCommitWordGame ... false`.
  have hG1 : actZKWordGame cfg (actChalBindZKDistWord cfg zkBound mode A) true n =
      ProbComp.eval (Commitment.multiCommitWordGame cfg.com.toCommitmentScheme
        (fun m => (m, ·) <$> cfg.com.keyGen m) (wordActCommit cfg.com)
        (actChalBindHideProgWord cfg comBound mode dummyNfSec dummyCtx A) false n) := by
    rw [eval_actZKWordGame_actChalBindZKDistWord_eq cfg zkBound mode A true n (Q n) hQ hzkComLen
        (fun ck hck handles stmt aux zk hlen hzk res hres =>
          hzkPfLen ck hck true handles stmt aux zk hlen hzk res hres),
      eval_multiCommitWordGame_actChalBindHideProgWord_eq cfg comBound mode dummyNfSec dummyCtx
        A false n (fun ck hck m₀ m₁ r hr => hcomBound ck hck m₀ m₁ false r hr)]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ck _ =>
      eval_actChalBindZK_true_eq_hide_false (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n)
        (A.toTyped n ck)
  -- Hop 2: `multiCommitWordGame(false)` to `multiCommitWordGame(true)` via `actChalBindHideDist`.
  have hHideAdv :
      (Game.advantage
        (ProbComp.eval (Commitment.multiCommitWordGame cfg.com.toCommitmentScheme
          (fun m => (m, ·) <$> cfg.com.keyGen m) (wordActCommit cfg.com)
          (actChalBindHideProgWord cfg comBound mode dummyNfSec dummyCtx A) false n))
        (ProbComp.eval (Commitment.multiCommitWordGame cfg.com.toCommitmentScheme
          (fun m => (m, ·) <$> cfg.com.keyGen m) (wordActCommit cfg.com)
          (actChalBindHideProgWord cfg comBound mode dummyNfSec dummyCtx A) true n)) : ℝ) =
      ((dyadicSize (Q n) : ℕ) : ℝ) *
        (Game.advantage
          (cfg.com.toCommitmentScheme.hidingGame cfg.com.keyDist
            (actChalBindHideDistWord cfg Q k Control machine c d) false n)
          (cfg.com.toCommitmentScheme.hidingGame cfg.com.keyDist
            (actChalBindHideDistWord cfg Q k Control machine c d) true n) : ℝ) := by
    rw [advantage_multiCommitWordGame_eq_actChalBindHideDist cfg comBound mode dummyNfSec
        dummyCtx A n (Q n) hQ hcomBound,
      advantage_hidingGame_actChalBindHideDistWord_eq cfg comBound mode dummyNfSec dummyCtx Q
        A k Control machine c d hreal n hcomBound]
  have hHop2 :
      (Game.succProbability (ProbComp.eval (Commitment.multiCommitWordGame
        cfg.com.toCommitmentScheme (fun m => (m, ·) <$> cfg.com.keyGen m) (wordActCommit cfg.com)
        (actChalBindHideProgWord cfg comBound mode dummyNfSec dummyCtx A) false n)) : ℝ) ≤
      (Game.succProbability (ProbComp.eval (Commitment.multiCommitWordGame
        cfg.com.toCommitmentScheme (fun m => (m, ·) <$> cfg.com.keyGen m) (wordActCommit cfg.com)
        (actChalBindHideProgWord cfg comBound mode dummyNfSec dummyCtx A) true n)) : ℝ) +
      ((dyadicSize (Q n) : ℕ) : ℝ) *
        (Game.advantage
          (cfg.com.toCommitmentScheme.hidingGame cfg.com.keyDist
            (actChalBindHideDistWord cfg Q k Control machine c d) false n)
          (cfg.com.toCommitmentScheme.hidingGame cfg.com.keyDist
            (actChalBindHideDistWord cfg Q k Control machine c d) true n) : ℝ) :=
    Game.coe_succProbability_le_add_of_advantage_le hHideAdv.le
  -- Hop 3: `G₂'` ≤ Sim-Ext failure + `Q n` * typed `deriveNf` inversion.
  have hHop3_nn :
      Game.succProbability (ProbComp.eval (Commitment.multiCommitWordGame
        cfg.com.toCommitmentScheme (fun m => (m, ·) <$> cfg.com.keyGen m) (wordActCommit cfg.com)
        (actChalBindHideProgWord cfg comBound mode dummyNfSec dummyCtx A) true n)) ≤
      Game.succProbability ((ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval (simExtractFailExperiment (cfg.toTyped n ck).spendSys
          (spendExtract.extract n ck)
          (actChalBindSimExtAdv (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n)
            (A.toTyped n ck)))) +
      (Q n : ℝ≥0) * Game.succProbability ((ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval (inversionExperiment (cfg.nfSecretGen n) (cfg.deriveNf n)
          (actChalBindInverter (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n) (Q n)
            (spendExtract.extract n ck) (A.toTyped n ck)))) := by
    rw [eval_multiCommitWordGame_actChalBindHideProgWord_eq cfg comBound mode dummyNfSec dummyCtx
      A true n (fun ck hck m₀ m₁ r hr => hcomBound ck hck m₀ m₁ true r hr)]
    refine succProb_bind_le_add_mul (ProbComp.eval (cfg.com.keyGen n)) (Q n : ℝ≥0) _ _ _
      fun ck hck => ?_
    rw [eval_actChalBindHide_true_eq_simExt_sim (cfg.toTyped n ck) mode (dummyNfSec n)
      (dummyCtx n) (A.toTyped n ck)]
    have hQtyped : ∀ kp ∈ (cfg.toTyped n ck).mint.sig.keyGen.eval.support,
        (A.toTyped n ck kp.1
          (match (generalizing := false) mode with
          | .pub => some kp.1 | .priv => none)).IsQueryBounded (Q n) := fun kp hkp =>
      ProbOracleComp.IsQueryBounded.simulate
        (fun req : Unit × List Bool =>
          (OracleComp.isCostBounded_map_iff _ _ _).mpr
            (ProbOracleComp.IsQueryBounded.query (actChalBindQueryDecoder.decode req.2)))
        (hQ ck hck kp hkp)
    have hsim := succProb_actChalBindSimExt_sim_le (cfg.toTyped n ck) mode (dummyNfSec n)
      (dummyCtx n) (spendExtract.extract n ck) (A.toTyped n ck) hQtyped
    simp only [Experiment.succProbability] at hsim
    have hInvBEq :
        ProbComp.eval (@inversionExperiment ProbComp _ (List Bool) (List Bool)
          instBEqOfDecidableEq (cfg.toTyped n ck).nfSecretGen (cfg.toTyped n ck).deriveNf
          (actChalBindInverter (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n) (Q n)
            (spendExtract.extract n ck) (A.toTyped n ck))) =
        ProbComp.eval (@inversionExperiment ProbComp _ (List Bool) (List Bool)
          List.instBEq (cfg.nfSecretGen n) (cfg.deriveNf n)
          (actChalBindInverter (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n) (Q n)
            (spendExtract.extract n ck) (A.toTyped n ck))) := by
      simp only [inversionExperiment, ProbComp.eval_bind, WordActConfig.toTyped]
      refine congrArg _ (funext fun x => congrArg _ (funext fun x' => ?_))
      exact congrArg ProbComp.eval (congrArg pure (by simp))
    rw [hInvBEq] at hsim
    exact hsim
  have hHop3 :
      (Game.succProbability (ProbComp.eval (Commitment.multiCommitWordGame
        cfg.com.toCommitmentScheme (fun m => (m, ·) <$> cfg.com.keyGen m) (wordActCommit cfg.com)
        (actChalBindHideProgWord cfg comBound mode dummyNfSec dummyCtx A) true n)) : ℝ) ≤
      (Game.succProbability (simExtractFailWordGame actSpendStmtDecoder cfg.com.keyGen
        (fun m ck => (cfg.toTyped m ck).spendSys) spendExtract.extract
        (actChalBindSimExtAdvWord cfg proofBound mode dummyNfSec dummyCtx A) n) : ℝ) +
      ((dyadicSize (Q n) : ℕ) : ℝ) *
        (Game.succProbability (ProbComp.eval (actDeriveNfInversionWordGame cfg
          (actChalBindInverterWord cfg mode dummyNfSec dummyCtx Q spendExtract A) n)) : ℝ) := by
    have hHop3_real :
        (Game.succProbability (ProbComp.eval (Commitment.multiCommitWordGame
          cfg.com.toCommitmentScheme (fun m => (m, ·) <$> cfg.com.keyGen m) (wordActCommit cfg.com)
          (actChalBindHideProgWord cfg comBound mode dummyNfSec dummyCtx A) true n)) : ℝ) ≤
        (Game.succProbability ((ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
          ProbComp.eval (simExtractFailExperiment (cfg.toTyped n ck).spendSys
            (spendExtract.extract n ck)
            (actChalBindSimExtAdv (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n)
              (A.toTyped n ck)))) : ℝ) +
        ((Q n : ℕ) : ℝ) * (Game.succProbability ((ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
          ProbComp.eval (inversionExperiment (cfg.nfSecretGen n) (cfg.deriveNf n)
            (actChalBindInverter (cfg.toTyped n ck) mode (dummyNfSec n) (dummyCtx n) (Q n)
              (spendExtract.extract n ck) (A.toTyped n ck)))) : ℝ) := by
      exact_mod_cast hHop3_nn
    rw [← eval_simExtractFailWordGame_actChalBindSimExtAdvWord_eq cfg proofBound mode dummyNfSec
      dummyCtx spendExtract A n hproofBound] at hHop3_real
    have hInvEq := succProbability_inversionGame_actChalBindInverterWord_eq cfg mode dummyNfSec
      dummyCtx Q spendExtract A n
    have hPadNonneg :
        0 ≤ ((dyadicSize (Q n) - Q n : ℕ) : ℝ) *
          (Game.succProbability (ProbComp.eval
            (inversionExperiment (cfg.nfSecretGen n) (cfg.deriveNf n)
              (fun _ => pure (dummyNfSec n)))) : ℝ) := by
      positivity
    linarith
  rw [hG0]
  rw [← hG1] at hHop2
  linarith

/-- Asymptotic word-level `ACT-ChalBind` spend challenge binding for `commitProveACT` over
`WordActConfig`: if the combined presentation system is secret-opening zero-knowledge against
`actZKWordGame`, `cfg.com` satisfies `CommitmentScheme.ComputationalHiding`, `cfg.spendSys` is
fresh-statement simulation-extractable with `spendExtract`, and `cfg.deriveNf` is hard to invert
on `cfg.nfSecretGen` (`actDeriveNfInversionWordGame`), then every uniform strict oracle-PPT
`WordActChalBindAdversary` wins `actChalBindWordGame` with negligible probability. -/
theorem negligible_actChalBindWordGame_of_assumptions (cfg : WordActConfig)
    (hSpend : ∀ n, ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support,
      (cfg.toTyped n ck).spendSys.Complete)
    (mode : ACT.VerifiabilityMode)
    (hZK : Game.Indistinguishable
      (fun D n => actZKWordGame cfg D false n)
      (fun D n => actZKWordGame cfg D true n)
      (IsOraclePPT encBool))
    (hHide : cfg.com.toCommitmentScheme.ComputationalHiding cfg.com.keyDist)
    (spendExtract : WordActSpendExtractor)
    (hSimExt : Game.Indistinguishable
      (fun B n => simExtractFailWordGame actSpendStmtDecoder cfg.com.keyGen
        (fun m ck => (cfg.toTyped m ck).spendSys) spendExtract.extract B n)
      (fun _ _ => PMF.pure false)
      (IsOraclePPT encActSpendSimExtOut))
    (hOW : Game.Indistinguishable
      (fun I n => ProbComp.eval (actDeriveNfInversionWordGame cfg I n))
      (fun _ _ => PMF.pure false)
      (IsPPT encBits))
    (A : WordActChalBindAdversary) (hA : IsOraclePPT encActChalBindOutput A) :
    Negligible fun n =>
      Game.succProbability (ProbComp.eval (actChalBindWordGame cfg mode A n)) := by
  let dummy : ℕ → List Bool := fun _ => []
  have hdummy : ComputableInPolyTime dummy encUnary encBits := ComputableInPolyTime.const []
  obtain ⟨Q, hQ_poly, hQ⟩ := exists_actChalBindQueryBound cfg mode hA
  obtain ⟨zkBound, hzkPoly, hzkComLen, hzkPfLen⟩ := exists_actChalBindZKBound cfg hQ_poly
  obtain ⟨comBound, hcomPoly, hcomLen⟩ := exists_actChalBindComBound cfg
  obtain ⟨proofBound, hproofPoly, hproofLen⟩ := exists_actChalBindProofBound cfg
  have hHideProg := isOraclePPT_actChalBindHideProgWord cfg hcomPoly mode hdummy hdummy hA
  obtain ⟨k, Control, hfin, machine, c, d, _, hreal⟩ := hHideProg.on.exists_savedCoins
  let := hfin
  have h1 := hZK (actChalBindZKDistWord cfg zkBound mode A)
    (isOraclePPT_actChalBindZKDistWord cfg hzkPoly mode hA)
  have h2 := hHide (actChalBindHideDistWord cfg Q k Control machine c d)
    (isPPT_actChalBindHideDistWord cfg hQ_poly k Control machine c d)
  have h3 := Game.Indistinguishable.negligible_succProbability hSimExt
    (actChalBindSimExtAdvWord cfg proofBound mode dummy dummy A)
    (isOraclePPT_actChalBindSimExtAdvWord cfg hproofPoly mode hdummy hdummy hA)
  have h4 := Game.Indistinguishable.negligible_succProbability hOW
    (actChalBindInverterWord cfg mode dummy dummy Q spendExtract A)
    (isPPT_actChalBindInverterWord cfg mode hdummy hdummy hQ_poly spendExtract hA)
  have hle : ∀ n,
      (Game.succProbability (ProbComp.eval (actChalBindWordGame cfg mode A n)) : ℝ) ≤
        (Game.advantage
          (actZKWordGame cfg (actChalBindZKDistWord cfg zkBound mode A) false n)
          (actZKWordGame cfg (actChalBindZKDistWord cfg zkBound mode A) true n) : ℝ) +
        ((dyadicSize (Q n) : ℕ) : ℝ) *
          (Game.advantage
            (cfg.com.toCommitmentScheme.hidingGame cfg.com.keyDist
              (actChalBindHideDistWord cfg Q k Control machine c d) false n)
            (cfg.com.toCommitmentScheme.hidingGame cfg.com.keyDist
              (actChalBindHideDistWord cfg Q k Control machine c d) true n) : ℝ) +
        (Game.succProbability (simExtractFailWordGame actSpendStmtDecoder cfg.com.keyGen
          (fun m ck => (cfg.toTyped m ck).spendSys) spendExtract.extract
          (actChalBindSimExtAdvWord cfg proofBound mode dummy dummy A) n) : ℝ) +
        ((dyadicSize (Q n) : ℕ) : ℝ) *
          (Game.succProbability (ProbComp.eval (actDeriveNfInversionWordGame cfg
            (actChalBindInverterWord cfg mode dummy dummy Q spendExtract A) n)) : ℝ) := fun n =>
    succProbability_actChalBindWordGame_le cfg zkBound comBound proofBound mode dummy dummy Q
      spendExtract A k Control machine c d (fun m w => hreal (m, w)) n (hSpend n) (hQ n)
      (fun ck _ cid m r hcid hr => hzkComLen n ck cid m r hcid hr)
      (fun ck _ useSim handles stmt aux zk hlen hzk res hres =>
        hzkPfLen n ck useSim handles stmt aux zk hlen hzk res hres)
      (fun ck _ m₀ m₁ sel r hr => hcomLen n ck m₀ m₁ sel r hr)
      (fun ck _ stmtWord pf hpf => hproofLen n ck stmtWord pf hpf)
  negligible using hle

/-- Specialization of `negligible_actChalBindWordGame_of_assumptions` to uniform `n`-bit nullifier
secrets (`cfg.nfSecretGen = BitString.sampleList`) and a single `Cslib.Crypto.OneWay` nullifier
derivation function `f`. -/
theorem negligible_actChalBindWordGame_of_oneWay (cfg : WordActConfig)
    (hSpend : ∀ n, ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support,
      (cfg.toTyped n ck).spendSys.Complete)
    (f : List Bool → List Bool)
    (hgen : cfg.nfSecretGen = BitString.sampleList)
    (hder : cfg.deriveNf = fun _ => f)
    (mode : ACT.VerifiabilityMode)
    (hZK : Game.Indistinguishable
      (fun D n => actZKWordGame cfg D false n)
      (fun D n => actZKWordGame cfg D true n)
      (IsOraclePPT encBool))
    (hHide : cfg.com.toCommitmentScheme.ComputationalHiding cfg.com.keyDist)
    (spendExtract : WordActSpendExtractor)
    (hSimExt : Game.Indistinguishable
      (fun B n => simExtractFailWordGame actSpendStmtDecoder cfg.com.keyGen
        (fun m ck => (cfg.toTyped m ck).spendSys) spendExtract.extract B n)
      (fun _ _ => PMF.pure false)
      (IsOraclePPT encActSpendSimExtOut))
    (hOW : OneWay f)
    (A : WordActChalBindAdversary) (hA : IsOraclePPT encActChalBindOutput A) :
    Negligible fun n =>
      Game.succProbability (ProbComp.eval (actChalBindWordGame cfg mode A n)) := by
  refine negligible_actChalBindWordGame_of_assumptions cfg hSpend mode hZK hHide spendExtract
    hSimExt ?_ A hA
  have hGameEq : (fun I n => ProbComp.eval (actDeriveNfInversionWordGame cfg I n)) =
      (fun I n => ProbComp.eval (inversionGame f I n)) := by
    funext I n
    simp only [actDeriveNfInversionWordGame, inversionGame, hgen, hder]
  rw [hGameEq]
  exact hOW.secure

end Headlines

end Cslib.Crypto.AnonymousToken.MintPresent
