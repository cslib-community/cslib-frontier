/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.UnlinkabilityPolyTime.Common
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT Secret-Opening ZK Reduction for Commit-and-Prove IHAT Unlinkability

Certifies `Cslib.Crypto.AnonymousToken.MintPresent.ihatUnlinkZKDist`
(`CslibFrontier/Crypto/Protocols/AnonymousToken/MintPresent/IHAT/Unlinkability/Hops.lean`):

* `ihatSecretOpeningZKWordOracle`, `ihatSecretOpeningZKWordGame`: word-level secret-opening ZK
  oracle and game averaged over `ck ← cfg.com.keyGen n`.
* `ihatUnlinkZKHandlerWord`, `ihatUnlinkZKDistWord`: uniform word-level `OracleDistinguisher`
  certifying `ihatUnlinkZKDist`.
* `isOraclePPT_ihatUnlinkZKDistWord`: uniform strict oracle-PPT certificate.
* `eval_ihatSecretOpeningZKWordGame_ihatUnlinkZKDistWord_eq`: exact `PMF Bool` law equality with
  `ck`-averaged `secretOpeningZKExperiment ... (ihatUnlinkZKDist ...)`.
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

private lemma ihatRedeemRel_toFixedNf_iff (cfg : WordIhatConfig) (nfLen : ℕ → ℕ) (n : ℕ)
    (ck : List Bool) (hlen : ∀ k ctx idx, (cfg.deriveNf n k ctx idx).length = nfLen n)
    (params : IHAT.RedeemParams wordIhatTypes) (nf : List Bool) (hnf : nf.length = nfLen n)
    (wit : IhatRedeemWit (List Bool) (List Bool) (List Bool)) :
    (cfg.toFixedNfTyped nfLen n ck).redeemSys.rel
        (IhatRedeemStmt.ofParams
          (⟨params.anchors, params.ctxIss, params.ctxRed, params.chal, params.maxShows⟩ :
            IHAT.RedeemParams (ihatTypes (wordIhatCarriersOf (BitString (nfLen n)))))
          (BitString.ofList (nfLen n) nf)) wit ↔
      (cfg.toTyped n ck).redeemSys.rel (IhatRedeemStmt.ofParams params nf) wit := by
  simp only [WordIhatConfig.toFixedNfTyped, WordIhatConfig.toTyped,
    WordPresentationSystem.toPresentationSystem, IhatRedeemStmt.ofParams]
  constructor <;> intro h
  · refine ⟨h.validAnchors, h.maxShows_cap, h.maxAnchors_cap, h.anchorIdx_lt, h.showIndex_lt,
      ?_, h.sig_valid⟩
    have hEq := congrArg List.ofFn h.nf_eq
    simpa only [BitString.ofFn_ofList (hlen _ _ _), BitString.ofFn_ofList hnf] using hEq
  · refine ⟨h.validAnchors, h.maxShows_cap, h.maxAnchors_cap, h.anchorIdx_lt, h.showIndex_lt,
      ?_, h.sig_valid⟩
    exact congrArg (BitString.ofList (nfLen n)) h.nf_eq


/-! ### 2. Secret-opening ZK word game and certified `ihatUnlinkZKDistWord` -/

section ZKReduction

private lemma eval_ihatSecretOpeningZKWordOracle_enc (cfg : WordIhatConfig) (n : ℕ)
    (ck : List Bool) (useSim : Bool) (q : WordIhatZKQuery)
    (zkSt : List (IhatComMsg (List Bool) (List Bool) × List Bool)) :
    ProbComp.eval (ihatSecretOpeningZKWordOracle cfg useSim n ck ((), encIhatZKQuery q) zkSt) =
      (ProbComp.eval (secretOpeningZKOracle (cfg.toTyped n ck).mint.com
        (ihatCombinedSys (cfg.toTyped n ck)) ihatMkWit useSim q zkSt)).map
        (Prod.map (encIhatZKReplyFor q) id) := by
  have h1 : ihatSecretOpeningZKWordOracle cfg useSim n ck ((), encIhatZKQuery q) =
      encIhatZKReplyFor q <$>
        secretOpeningZKOracle (cfg.toTyped n ck).mint.com (ihatCombinedSys (cfg.toTyped n ck))
          ihatMkWit useSim q := by
    unfold ihatSecretOpeningZKWordOracle
    dsimp only
    rw [ihatZKQueryDecoder.decode_enc]
  rw [h1]
  change ProbComp.eval
    ((secretOpeningZKOracle (cfg.toTyped n ck).mint.com (ihatCombinedSys (cfg.toTyped n ck))
      ihatMkWit useSim q zkSt) >>= fun p => pure (encIhatZKReplyFor q p.1, p.2)) = _
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, Prod.map, id_eq, Function.comp_def]

/-- Per-query word-level handler for `ihatUnlinkZKDistWord`, truncating every secret-opening ZK
oracle reply at `2 * Q n + 1 + zkBound n (ck.length + qWord.length)` (for `.commit`) or
`zkBound n (ck.length + qWord.length)` (for `.prove`). -/
def ihatUnlinkZKHandlerWord (cfg : WordIhatConfig) (Q : ℕ → ℕ) (zkBound : ℕ → ℕ → ℕ)
    (n : ℕ) (ck : List Bool) (b : Bool) :
    Unit × List Bool → IhatUnlinkSimState wordIhatCarriers →
      FunctionOracleComp Unit (List Bool × IhatUnlinkSimState wordIhatCarriers) :=
  ihatUnlinkSimStepWord cfg n ck b
    (ProbOracleComp.sample (cfg.nfKeyGen n))
    (fun m =>
      let qWord := encIhatZKQuery (.commit m)
      let cap := 2 * Q n + 1 + zkBound n (ck.length + qWord.length)
      (Decoder.pair Decoder.nat Decoder.bits).decode <$>
        (List.take cap <$> ProbOracleComp.query ((), qWord)))
    (fun cid s => do
      let qWord := encIhatZKQuery (.prove [cid] (.inl s) (.inl ()))
      let cap := zkBound n (ck.length + qWord.length)
      let ans ← (Decoder.option ihatZKProofDecoder).decode <$>
        (List.take cap <$> ProbOracleComp.query ((), qWord))
      Option.elim ans
        (ProbOracleComp.sample (cfg.issueSys.simulate n ck (encIhatIssueStmt s)))
        (Sum.elim pure fun _ =>
          ProbOracleComp.sample (cfg.issueSys.simulate n ck (encIhatIssueStmt s))))
    (fun _ k arg => pure (cfg.deriveNf n k arg.ctxRed arg.showIndex))
    (fun cid s aux => do
      let qWord := encIhatZKQuery (.prove [cid] (.inr s) (.inr aux))
      let cap := zkBound n (ck.length + qWord.length)
      let ans ← (Decoder.option ihatZKProofDecoder).decode <$>
        (List.take cap <$> ProbOracleComp.query ((), qWord))
      pure (Option.elim ans none (Sum.elim (fun _ => none) some)))

/-- Word-level `SecretOpeningZK` distinguisher certifying `ihatUnlinkZKDist`. -/
noncomputable def ihatUnlinkZKDistWord (cfg : WordIhatConfig) (Q : ℕ → ℕ) (zkBound : ℕ → ℕ → ℕ)
    (A : WordIhatUnlinkAdversary) : OracleDistinguisher := fun n ck => do
  let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
  let res ←
    (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (ihatUnlinkZKHandlerWord cfg Q zkBound n ck b))
      (A n ck)).run ⟨[], [], [], []⟩
  return decide (res.1 = b)

private theorem isOraclePPTOn_ihatUnlinkZKHandlerWord (cfg : WordIhatConfig)
    {Q : ℕ → ℕ} (hQ : ComputableInPolyTime Q encUnary encUnary)
    {zkBound : ℕ → ℕ → ℕ}
    (hzk : ComputableInPolyTime (fun p : ℕ × ℕ => zkBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPTOn
      (encHandlerCall (encProd (encProd encUnary encBits) encBool) encUnit encIhatUnlinkSimState)
      (encProd encBits encIhatUnlinkSimState)
      (fun ⟨⟨⟨n, ck⟩, b⟩, req, st⟩ => ihatUnlinkZKHandlerWord cfg Q zkBound n ck b req st) := by
  let encC := encProd (encProd encUnary encBits) encBool
  have hdoCommit :
      IsOraclePPTOn (encProd encC encIhatComMsg) (encProd encNat encBits)
        (fun p : ((ℕ × List Bool) × Bool) × IhatComMsg (List Bool) (List Bool) =>
          let qWord := encIhatZKQuery (.commit p.2)
          let cap := 2 * Q p.1.1.1 + 1 + zkBound p.1.1.1 (p.1.1.2.length + qWord.length)
          (Decoder.pair Decoder.nat Decoder.bits).decode <$>
            (List.take cap <$> ProbOracleComp.query ((), qWord))) := by
    have hq : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × Bool) × IhatComMsg (List Bool) (List Bool) =>
          encIhatZKQuery (.commit p.2))
        (encProd encC encIhatComMsg) encBits := by
      have : ComputableInPolyTime
          (fun p : ((ℕ × List Bool) × Bool) × IhatComMsg (List Bool) (List Bool) =>
            (SecretOpeningZKQuery.commit p.2 : WordIhatZKQuery))
          (encProd encC encIhatComMsg) encIhatZKQuery := by realize_ppt
      exact this.encoding_comp
    have hcap : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × Bool) × IhatComMsg (List Bool) (List Bool) =>
          2 * Q p.1.1.1 + 1 +
            zkBound p.1.1.1 (p.1.1.2.length + (encIhatZKQuery (.commit p.2)).length))
        (encProd encC encIhatComMsg) encUnary := by
      have hn : ComputableInPolyTime
          (fun p : ((ℕ × List Bool) × Bool) × IhatComMsg (List Bool) (List Bool) => p.1.1.1)
          (encProd encC encIhatComMsg) encUnary := by realize_ppt
      have hckL : ComputableInPolyTime
          (fun p : ((ℕ × List Bool) × Bool) × IhatComMsg (List Bool) (List Bool) => p.1.1.2.length)
          (encProd encC encIhatComMsg) encUnary := by realize_ppt
      have hqL : ComputableInPolyTime
          (fun p : ((ℕ × List Bool) × Bool) × IhatComMsg (List Bool) (List Bool) =>
            (encIhatZKQuery (.commit p.2)).length)
          (encProd encC encIhatComMsg) encUnary := ComputableInPolyTime.length_bits_comp hq
      have h2Q : ComputableInPolyTime
          (fun p : ((ℕ × List Bool) × Bool) × IhatComMsg (List Bool) (List Bool) =>
            2 * Q p.1.1.1 + 1)
          (encProd encC encIhatComMsg) encUnary :=
        ((ComputableInPolyTime.const 2).unary_mul' (hQ.comp hn)).unary_add'
          (ComputableInPolyTime.const 1)
      exact h2Q.unary_add' (hzk.comp (hn.prod (hckL.unary_add' hqL)))
    exact (IsOraclePPTOn.query_take () hq hcap).map
      (Decoder.pair Decoder.nat Decoder.bits).computableInPolyTime
  have hdoIssue :
      IsOraclePPTOn (encProd encC (encProd encNat encIhatIssueStmt)) encBits
        (fun p : ((ℕ × List Bool) × Bool) × ℕ × IhatIssueStmt (List Bool) (List Bool) => do
          let qWord := encIhatZKQuery (.prove [p.2.1] (.inl p.2.2) (.inl ()))
          let cap := zkBound p.1.1.1 (p.1.1.2.length + qWord.length)
          let ans ← (Decoder.option ihatZKProofDecoder).decode <$>
            (List.take cap <$> ProbOracleComp.query ((), qWord))
          Option.elim ans
            (ProbOracleComp.sample (cfg.issueSys.simulate p.1.1.1 p.1.1.2 (encIhatIssueStmt p.2.2)))
            (Sum.elim pure fun _ =>
              ProbOracleComp.sample
                (cfg.issueSys.simulate p.1.1.1 p.1.1.2 (encIhatIssueStmt p.2.2)))) := by
    let encIn := encProd encC (encProd encNat encIhatIssueStmt)
    have hq : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × Bool) × ℕ × IhatIssueStmt (List Bool) (List Bool) =>
          encIhatZKQuery (.prove [p.2.1] (.inl p.2.2) (.inl ())))
        encIn encBits := by
      have : ComputableInPolyTime
          (fun p : ((ℕ × List Bool) × Bool) × ℕ × IhatIssueStmt (List Bool) (List Bool) =>
            (SecretOpeningZKQuery.prove [p.2.1] (.inl p.2.2) (.inl ()) : WordIhatZKQuery))
          encIn encIhatZKQuery := by realize_ppt
      exact this.encoding_comp
    have hcap : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × Bool) × ℕ × IhatIssueStmt (List Bool) (List Bool) =>
          zkBound p.1.1.1
            (p.1.1.2.length + (encIhatZKQuery (.prove [p.2.1] (.inl p.2.2) (.inl ()))).length))
        encIn encUnary := by
      have hn : ComputableInPolyTime
          (fun p : ((ℕ × List Bool) × Bool) × ℕ × IhatIssueStmt (List Bool) (List Bool) =>
            p.1.1.1) encIn encUnary := by realize_ppt
      have hckL : ComputableInPolyTime
          (fun p : ((ℕ × List Bool) × Bool) × ℕ × IhatIssueStmt (List Bool) (List Bool) =>
            p.1.1.2.length) encIn encUnary := by realize_ppt
      exact hzk.comp (hn.prod (hckL.unary_add' (ComputableInPolyTime.length_bits_comp hq)))
    have hans : IsOraclePPTOn encIn (encSilentOption encIhatZKProof)
        (fun p => (Decoder.option ihatZKProofDecoder).decode <$>
          (List.take (zkBound p.1.1.1 (p.1.1.2.length +
            (encIhatZKQuery (.prove [p.2.1] (.inl p.2.2) (.inl ()))).length)) <$>
            ProbOracleComp.query ((), encIhatZKQuery (.prove [p.2.1] (.inl p.2.2) (.inl ()))))) :=
      (IsOraclePPTOn.query_take () hq hcap).map
        (Decoder.option ihatZKProofDecoder).computableInPolyTime
    have hsim1 : IsOraclePPTOn (Operation := Unit) encIn encBits
        (fun p => ProbOracleComp.sample
          (cfg.issueSys.simulate p.1.1.1 p.1.1.2 (encIhatIssueStmt p.2.2))) :=
      (by realize_ppt : IsPPTOn encIn encBits
        (fun p => cfg.issueSys.simulate p.1.1.1 p.1.1.2 (encIhatIssueStmt p.2.2))).isOraclePPTOn
    have hsim2 : IsOraclePPTOn (Operation := Unit) (encProd encIn encBits) encBits
        (fun p => ProbOracleComp.sample
          (cfg.issueSys.simulate p.1.1.1.1 p.1.1.1.2 (encIhatIssueStmt p.1.2.2))) :=
      (by realize_ppt : IsPPTOn (encProd encIn encBits) encBits
        (fun p => cfg.issueSys.simulate p.1.1.1.1 p.1.1.1.2
          (encIhatIssueStmt p.1.2.2))).isOraclePPTOn
    have hpure : IsOraclePPTOn (Operation := Unit) (encProd encIn encBits) encBits
        (fun p : (((ℕ × List Bool) × Bool) × ℕ × IhatIssueStmt (List Bool) (List Bool)) ×
            List Bool => pure p.2) :=
      (ComputableInPolyTime.snd encIn encBits).isOraclePPTOn
    have hcont : IsOraclePPTOn (encProd encIn (encSilentOption encIhatZKProof)) encBits
        (fun p => Option.elim p.2
          (ProbOracleComp.sample
            (cfg.issueSys.simulate p.1.1.1.1 p.1.1.1.2 (encIhatIssueStmt p.1.2.2)))
          (Sum.elim (fun pf => (pure pf : FunctionOracleComp Unit (List Bool))) fun _ =>
            ProbOracleComp.sample
              (cfg.issueSys.simulate p.1.1.1.1 p.1.1.1.2 (encIhatIssueStmt p.1.2.2)))) :=
      IsOraclePPTOn.optionElim
        (ComputableInPolyTime.snd encIn (encSilentOption encIhatZKProof))
        (hsim1.preprocess (ComputableInPolyTime.fst encIn (encSilentOption encIhatZKProof)))
        ((IsOraclePPTOn.sumElimSnd hpure hsim2).preprocess (by
          exact ((ComputableInPolyTime.fst encIn (encSilentOption encIhatZKProof)).comp
            (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
    exact IsOraclePPTOn.bind_with (middle := encSilentOption encIhatZKProof) hans hcont
  have hdoRedeem :
      IsOraclePPTOn
        (encProd encC (encProd encNat (encProd encIhatRedeemStmt encIhatRedeemAux)))
        (encSilentOption encBits)
        (fun p : ((ℕ × List Bool) × Bool) × ℕ ×
            IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) ×
            IhatRedeemAux wordIhatCarriers => do
          let qWord := encIhatZKQuery (.prove [p.2.1] (.inr p.2.2.1) (.inr p.2.2.2))
          let cap := zkBound p.1.1.1 (p.1.1.2.length + qWord.length)
          let ans ← (Decoder.option ihatZKProofDecoder).decode <$>
            (List.take cap <$> ProbOracleComp.query ((), qWord))
          pure (Option.elim ans none (Sum.elim (fun _ => none) some))) := by
    let encIn := encProd encC (encProd encNat (encProd encIhatRedeemStmt encIhatRedeemAux))
    have hq : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × Bool) × ℕ ×
            IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) ×
            IhatRedeemAux wordIhatCarriers =>
          encIhatZKQuery (.prove [p.2.1] (.inr p.2.2.1) (.inr p.2.2.2)))
        encIn encBits := by
      have : ComputableInPolyTime
          (fun p : ((ℕ × List Bool) × Bool) × ℕ ×
              IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) ×
              IhatRedeemAux wordIhatCarriers =>
            (SecretOpeningZKQuery.prove [p.2.1] (.inr p.2.2.1) (.inr p.2.2.2) : WordIhatZKQuery))
          encIn encIhatZKQuery := by realize_ppt
      exact this.encoding_comp
    have hcap : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × Bool) × ℕ ×
            IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) ×
            IhatRedeemAux wordIhatCarriers =>
          zkBound p.1.1.1 (p.1.1.2.length +
            (encIhatZKQuery (.prove [p.2.1] (.inr p.2.2.1) (.inr p.2.2.2))).length))
        encIn encUnary := by
      have hn : ComputableInPolyTime
          (fun p : ((ℕ × List Bool) × Bool) × ℕ ×
              IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) ×
              IhatRedeemAux wordIhatCarriers => p.1.1.1) encIn encUnary := by realize_ppt
      have hckL : ComputableInPolyTime
          (fun p : ((ℕ × List Bool) × Bool) × ℕ ×
              IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) ×
              IhatRedeemAux wordIhatCarriers => p.1.1.2.length) encIn encUnary := by realize_ppt
      exact hzk.comp (hn.prod (hckL.unary_add' (ComputableInPolyTime.length_bits_comp hq)))
    have hpost : ComputableInPolyTime
        (fun ans : Option (IhatZKProof wordIhatCarriers) =>
          Option.elim ans (none : Option (List Bool)) (Sum.elim (fun _ => none) some))
        (encSilentOption encIhatZKProof) (encSilentOption encBits) := by
      have hsum : ComputableInPolyTime
          (fun p : Option (IhatZKProof wordIhatCarriers) × IhatZKProof wordIhatCarriers =>
            Sum.elim (fun _ => (none : Option (List Bool))) some p.2)
          (encProd (encSilentOption encIhatZKProof) encIhatZKProof) (encSilentOption encBits) :=
        (ComputableInPolyTime.sumElim (ComputableInPolyTime.const none)
          (ComputableInPolyTime.optionSome encBits)).comp
          (ComputableInPolyTime.snd (encSilentOption encIhatZKProof) encIhatZKProof)
      exact ComputableInPolyTime.optionElimWithInput
        (ComputableInPolyTime.id' (encIn := encSilentOption encIhatZKProof))
        (ComputableInPolyTime.const none) hsum
    have hbase := ((IsOraclePPTOn.query_take () hq hcap).map
      (Decoder.option ihatZKProofDecoder).computableInPolyTime).map hpost
    exact hbase.congr fun p _ oracle s => by
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.map, Function.comp_def,
        Prod.map, id_eq]
  have hsk : IsOraclePPTOn (Operation := Unit) encC encBits
      (fun c => ProbOracleComp.sample (cfg.nfKeyGen c.1.1)) :=
    (by realize_ppt : IsPPTOn encC encBits (fun c => cfg.nfKeyGen c.1.1)).isOraclePPTOn
  have hdd : IsOraclePPTOn (Operation := Unit)
      (encProd encC (encProd encNat (encProd encBits encIhatDeriveArg))) encBits
      (fun p => pure (cfg.deriveNf p.1.1.1 p.2.2.1 p.2.2.2.ctxRed p.2.2.2.showIndex)) :=
    (by realize_ppt : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × Bool) × ℕ × List Bool × IhatDeriveArg (List Bool) =>
        cfg.deriveNf p.1.1.1 p.2.2.1 p.2.2.2.ctxRed p.2.2.2.showIndex)
      (encProd encC (encProd encNat (encProd encBits encIhatDeriveArg))) encBits).isOraclePPTOn
  exact isOraclePPTOn_ihatUnlinkSimStepWord cfg
    (n := fun c : (ℕ × List Bool) × Bool => c.1.1)
    (ck := fun c : (ℕ × List Bool) × Bool => c.1.2)
    (b := fun c : (ℕ × List Bool) × Bool => c.2)
    (sampleKey := fun c => ProbOracleComp.sample (cfg.nfKeyGen c.1.1))
    (doCommit := fun c m =>
      let qWord := encIhatZKQuery (.commit m)
      let cap := 2 * Q c.1.1 + 1 + zkBound c.1.1 (c.1.2.length + qWord.length)
      (Decoder.pair Decoder.nat Decoder.bits).decode <$>
        (List.take cap <$> ProbOracleComp.query ((), qWord)))
    (doIssueProve := fun c cid s => do
      let qWord := encIhatZKQuery (.prove [cid] (.inl s) (.inl ()))
      let cap := zkBound c.1.1 (c.1.2.length + qWord.length)
      let ans ← (Decoder.option ihatZKProofDecoder).decode <$>
        (List.take cap <$> ProbOracleComp.query ((), qWord))
      Option.elim ans
        (ProbOracleComp.sample (cfg.issueSys.simulate c.1.1 c.1.2 (encIhatIssueStmt s)))
        (Sum.elim pure fun _ =>
          ProbOracleComp.sample (cfg.issueSys.simulate c.1.1 c.1.2 (encIhatIssueStmt s))))
    (doDerive := fun c _ k arg => pure (cfg.deriveNf c.1.1 k arg.ctxRed arg.showIndex))
    (doRedeemProve := fun c cid s aux => do
      let qWord := encIhatZKQuery (.prove [cid] (.inr s) (.inr aux))
      let cap := zkBound c.1.1 (c.1.2.length + qWord.length)
      let ans ← (Decoder.option ihatZKProofDecoder).decode <$>
        (List.take cap <$> ProbOracleComp.query ((), qWord))
      pure (Option.elim ans none (Sum.elim (fun _ => none) some)))
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    hsk hdoCommit hdoIssue hdd hdoRedeem

/-- Uniform strict oracle-PPT certificate for `ihatUnlinkZKDistWord`. -/
theorem isOraclePPT_ihatUnlinkZKDistWord (cfg : WordIhatConfig)
    {Q : ℕ → ℕ} (hQ : ComputableInPolyTime Q encUnary encUnary)
    {zkBound : ℕ → ℕ → ℕ}
    (hzk : ComputableInPolyTime (fun p : ℕ × ℕ => zkBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hzkMono : ∀ n L₁ L₂, L₁ ≤ L₂ → zkBound n L₁ ≤ zkBound n L₂)
    {A : WordIhatUnlinkAdversary} (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (ihatUnlinkZKDistWord cfg Q zkBound A) := by
  let encP := encProd encUnary encBits
  let encC := encProd encP encBool
  obtain ⟨cq, dq, hqDec⟩ := exists_ihatUnlinkQuery_decode_bound
  obtain ⟨cnf, dnf, hnfLen⟩ := cfg.nfKeyGen_ppt.length_le
  obtain ⟨cd, dd, hdecLen⟩ :=
    (Decoder.pair Decoder.nat Decoder.bits).computableInPolyTime.polyBounded_length.exists_le
  let qCap (w : List Bool) : ℕ := cq * (w.length + 1) ^ dq
  let nfCap (n : ℕ) : ℕ := cnf * (n + 1) ^ dnf
  let commitCap (c : (ℕ × List Bool) × Bool) (w : List Bool) : ℕ :=
    2 * Q c.1.1 + 1 + zkBound c.1.1 (c.1.2.length + (2 * nfCap c.1.1 + 1 + qCap w) + 1)
  let decCap (c : (ℕ × List Bool) × Bool) (w : List Bool) : ℕ :=
    cd * (commitCap c w + 1) ^ dd
  let growth (c : (ℕ × List Bool) × Bool) (w : List Bool) : ℕ :=
    8 * qCap w + 8 * nfCap c.1.1 + 8 * decCap c w + 4 * decCap c w + 48
  have hgrowthPoly : PolyBounded
      (fun pair : ((ℕ × List Bool) × Bool) × List Bool => (encProd encC encBits pair).length)
      (fun ⟨a, w⟩ => growth a w) := by
    have hcomp : ComputableInPolyTime
        (fun pair : ((ℕ × List Bool) × Bool) × List Bool => growth pair.1 pair.2)
        (encProd encC encBits) encUnary := by
      have hn : ComputableInPolyTime
          (fun pair : ((ℕ × List Bool) × Bool) × List Bool => pair.1.1.1)
          (encProd encC encBits) encUnary := by realize_ppt
      have hckL : ComputableInPolyTime
          (fun pair : ((ℕ × List Bool) × Bool) × List Bool => pair.1.1.2.length)
          (encProd encC encBits) encUnary := by realize_ppt
      have hwL : ComputableInPolyTime
          (fun pair : ((ℕ × List Bool) × Bool) × List Bool => pair.2.length)
          (encProd encC encBits) encUnary := by realize_ppt
      have hqP : ComputableInPolyTime
          (fun pair : ((ℕ × List Bool) × Bool) × List Bool => qCap pair.2)
          (encProd encC encBits) encUnary := by dsimp only [qCap]; fun_prop
      have hnfP : ComputableInPolyTime
          (fun pair : ((ℕ × List Bool) × Bool) × List Bool => nfCap pair.1.1.1)
          (encProd encC encBits) encUnary := by dsimp only [nfCap]; fun_prop
      have hQ' : ComputableInPolyTime
          (fun pair : ((ℕ × List Bool) × Bool) × List Bool => Q pair.1.1.1)
          (encProd encC encBits) encUnary := hQ.comp hn
      have harg : ComputableInPolyTime
          (fun pair : ((ℕ × List Bool) × Bool) × List Bool =>
            pair.1.1.2.length + (2 * nfCap pair.1.1.1 + 1 + qCap pair.2) + 1)
          (encProd encC encBits) encUnary := by fun_prop
      have hzk' : ComputableInPolyTime
          (fun pair : ((ℕ × List Bool) × Bool) × List Bool =>
            zkBound pair.1.1.1 (pair.1.1.2.length + (2 * nfCap pair.1.1.1 + 1 + qCap pair.2) + 1))
          (encProd encC encBits) encUnary := hzk.comp (hn.prod harg)
      have hcc : ComputableInPolyTime
          (fun pair : ((ℕ × List Bool) × Bool) × List Bool => commitCap pair.1 pair.2)
          (encProd encC encBits) encUnary := by dsimp only [commitCap]; fun_prop
      have hdc : ComputableInPolyTime
          (fun pair : ((ℕ × List Bool) × Bool) × List Bool => decCap pair.1 pair.2)
          (encProd encC encBits) encUnary := by dsimp only [decCap]; fun_prop
      dsimp only [growth]; fun_prop
    exact hcomp.polyBounded
  have hsim : IsOraclePPTOn encC (encProd encBool encIhatUnlinkSimState)
      (fun c => (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (ihatUnlinkZKHandlerWord cfg Q zkBound c.1.1 c.1.2 c.2))
        (A c.1.1 c.1.2)).run ⟨[], [], [], []⟩) := by
    refine hA.on.run_interpret_preprocess_open_of_bounded_growth
      (input := encC) (prepare := Prod.fst) (growth := growth) (by realize_ppt)
      (isOraclePPTOn_ihatUnlinkZKHandlerWord cfg hQ hzk)
      (ComputableInPolyTime.const (⟨[], [], [], []⟩ : IhatUnlinkSimState wordIhatCarriers))
      (fun _ _ => True) (fun _ => trivial) hgrowthPoly ?_
    intro ⟨⟨n, ck⟩, b⟩ req st _ res hres
    refine ⟨trivial, le_trans
      (ihatUnlinkSimStepWord_state_growth_of_bounded_commit cfg n ck b req st
      (nfCap := nfCap n) (cidCap := decCap ((n, ck), b) req.2)
      (comCap := decCap ((n, ck), b) req.2) (qCap := qCap req.2)
      (hqDec req.2)
      (fun nfKey hnf => by
        rw [ProbOracleComp.support_sample] at hnf
        have h := hnfLen n nfKey hnf
        simpa only [encUnary_apply, List.length_replicate, encBits_apply] using h)
      (fun m hm cidc hcidc => ?_) hres) (by dsimp only [growth]; omega)⟩
    simp only [OracleComp.mem_supportWith_map_iff] at hcidc
    obtain ⟨raw, ⟨w, _, rfl⟩, rfl⟩ := hcidc
    have hqLen : (encIhatZKQuery (.commit m)).length ≤ (2 * nfCap n + 1 + qCap req.2) + 1 := by
      enc_len [encIhatZKQuery, encOfEquiv_apply, ihatZKQueryEquivSum, Equiv.coe_fn_mk]
    have hcapLe : 2 * Q n + 1 + zkBound n (ck.length + (encIhatZKQuery (.commit m)).length) ≤
        commitCap ((n, ck), b) req.2 := by
      have hmon := hzkMono n _ _ (show ck.length + (encIhatZKQuery (.commit m)).length ≤
        ck.length + (2 * nfCap n + 1 + qCap req.2) + 1 by omega)
      dsimp only [commitCap]; omega
    have htakeLe : (List.take
        (2 * Q n + 1 + zkBound n (ck.length + (encIhatZKQuery (.commit m)).length)) w).length ≤
        commitCap ((n, ck), b) req.2 := (List.length_take_le _ _).trans hcapLe
    have hpairLe : (encProd encNat encBits
        ((Decoder.pair Decoder.nat Decoder.bits).decode
          (List.take (2 * Q n + 1 + zkBound n (ck.length + (encIhatZKQuery (.commit m)).length))
            w))).length ≤ decCap ((n, ck), b) req.2 := by
      have h := hdecLen (List.take
        (2 * Q n + 1 + zkBound n (ck.length + (encIhatZKQuery (.commit m)).length)) w)
      simp only [encBits_apply] at h
      exact h.trans (Nat.mul_le_mul_left cd (Nat.pow_le_pow_left (by omega) dd))
    constructor <;> enc_len at hpairLe
  have hbit : IsOraclePPTOn (Operation := Unit) encP encBool
      (fun _ => ProbOracleComp.sample (ProbComp.uniform Bool)) :=
    (isPPTOn_uniform_bool encP).isOraclePPTOn
  have hcont : IsOraclePPTOn (Operation := Unit) encC encBool
      (fun c => do
        let res ←
          (OracleComp.interpret
            (OracleComp.sumHandler
              (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
              (ihatUnlinkZKHandlerWord cfg Q zkBound c.1.1 c.1.2 c.2))
            (A c.1.1 c.1.2)).run ⟨[], [], [], []⟩
        return decide (res.1 = c.2)) := by
    have hpure : IsOraclePPTOn (Operation := Unit)
        (encProd encC (encProd encBool encIhatUnlinkSimState)) encBool
        (fun p => pure (decide (p.2.1 = p.1.2))) :=
      (by realize_ppt : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × Bool) × Bool × IhatUnlinkSimState wordIhatCarriers =>
          decide (p.2.1 = p.1.2))
        (encProd encC (encProd encBool encIhatUnlinkSimState)) encBool).isOraclePPTOn
    exact IsOraclePPTOn.bind_with (middle := encProd encBool encIhatUnlinkSimState) hsim hpure
  refine (IsOraclePPTOn.bind_with (middle := encBool)
    (second := fun p b => do
      let res ←
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (ihatUnlinkZKHandlerWord cfg Q zkBound p.1 p.2 b))
          (A p.1 p.2)).run ⟨[], [], [], []⟩
      return decide (res.1 = b))
    hbit hcont).of_eq fun p => ?_
  unfold ihatUnlinkZKDistWord
  dsimp only

private lemma list_mapM_singleton_option {α β : Type} (f : α → Option β) (a : α) :
    [a].mapM f = (f a).map (· :: []) := by
  simp only [List.mapM_cons, List.mapM_nil, Option.pure_def, Bind.bind, Option.bind]
  cases f a <;> rfl

private lemma eval_take_decode_zkCommit (cid Q : ℕ) (c : List Bool) (cap : ℕ)
    (hcid : cid < Q) (hc : c.length ≤ cap) :
    (Decoder.pair Decoder.nat Decoder.bits).decode
      ((encProd encNat encBits (cid, c)).take (2 * Q + 1 + cap)) = (cid, c) := by
  have hnat : (encNat cid).length ≤ Q :=
    length_encNat_le_of_lt_two_pow (Nat.lt_of_lt_of_le hcid (Nat.le_of_lt Nat.lt_two_pow_self))
  have hlen : (encProd encNat encBits (cid, c)).length ≤ 2 * Q + 1 + cap := by enc_len
  rw [List.take_of_length_le hlen, (Decoder.pair Decoder.nat Decoder.bits).decode_enc]

private lemma eval_take_decode_zkProve_none (cap : ℕ) :
    (Decoder.option ihatZKProofDecoder).decode
      ((encSilentOption encIhatZKProof none).take cap) = none := by
  simp only [encSilentOption_none, List.take_nil]
  exact (Decoder.option ihatZKProofDecoder).decode_enc none

private lemma eval_take_decode_zkProve_inl (pf : List Bool) (cap : ℕ) (hpf : pf.length + 2 ≤ cap) :
    (Decoder.option ihatZKProofDecoder).decode
      ((encSilentOption encIhatZKProof (some (.inl pf))).take cap) = some (.inl pf) := by
  have hlen : (encSilentOption encIhatZKProof (some (.inl pf))).length ≤ cap := by
    enc_len [encSilentOption_some, encIhatZKProof]
  rw [List.take_of_length_le hlen, (Decoder.option ihatZKProofDecoder).decode_enc]

private lemma eval_take_decode_zkProve_inr (pf : List Bool) (cap : ℕ) (hpf : pf.length + 2 ≤ cap) :
    (Decoder.option ihatZKProofDecoder).decode
      ((encSilentOption encIhatZKProof (some (.inr pf))).take cap) = some (.inr pf) := by
  have hlen : (encSilentOption encIhatZKProof (some (.inr pf))).length ≤ cap := by
    enc_len [encSilentOption_some, encIhatZKProof]
  rw [List.take_of_length_le hlen, (Decoder.option ihatZKProofDecoder).decode_enc]

/-- Exact `PMF Bool` law equality between `ihatSecretOpeningZKWordGame` on `ihatUnlinkZKDistWord`
and the `ck`-averaged `secretOpeningZKExperiment` on `ihatUnlinkZKDist` at `cfg.toFixedNfTyped`
and `A.toFixedNfTyped`, for both `useSim = false` and `useSim = true`. -/
theorem eval_ihatSecretOpeningZKWordGame_ihatUnlinkZKDistWord_eq
    (cfg : WordIhatConfig) (nfLen Q : ℕ → ℕ) (zkBound : ℕ → ℕ → ℕ)
    (A : WordIhatUnlinkAdversary) (useSim : Bool) (n : ℕ)
    (hlen : ∀ k ctx idx, (cfg.deriveNf n k ctx idx).length = nfLen n)
    (hQ : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support, (A n ck).IsQueryBounded (Q n))
    (hzkCom : ∀ ck m r, r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
      (cfg.com.eval n ck (encIhatComMsg m) r).length ≤
        zkBound n (ck.length + (encIhatZKQuery (.commit m)).length))
    (hzkIssP : ∀ ck cid stmt nfKey r pf,
      nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support →
      r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
      pf ∈ (ProbComp.eval (cfg.issueSys.prove n ck (encIhatIssueStmt stmt)
        (encIhatIssueWit ⟨nfKey, r⟩))).support →
      pf.length + 2 ≤
        zkBound n (ck.length + (encIhatZKQuery (.prove [cid] (.inl stmt) (.inl ()))).length))
    (hzkIssS : ∀ ck cid stmt pf,
      pf ∈ (ProbComp.eval (cfg.issueSys.simulate n ck (encIhatIssueStmt stmt))).support →
      pf.length + 2 ≤
        zkBound n (ck.length + (encIhatZKQuery (.prove [cid] (.inl stmt) (.inl ()))).length))
    (hzkRedP : ∀ ck cid stmt aux nfKey r pf,
      nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support →
      r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
      pf ∈ (ProbComp.eval (cfg.redeemSys.prove n ck (encIhatRedeemStmt stmt)
        (encIhatRedeemWit ⟨aux.anchorIdx, nfKey, r, aux.showIndex, aux.sig⟩))).support →
      pf.length + 2 ≤
        zkBound n (ck.length + (encIhatZKQuery (.prove [cid] (.inr stmt) (.inr aux))).length))
    (hzkRedS : ∀ ck cid stmt aux pf,
      pf ∈ (ProbComp.eval (cfg.redeemSys.simulate n ck (encIhatRedeemStmt stmt))).support →
      pf.length + 2 ≤
        zkBound n (ck.length + (encIhatZKQuery (.prove [cid] (.inr stmt) (.inr aux))).length)) :
    ProbComp.eval (ihatSecretOpeningZKWordGame cfg
        (ihatUnlinkZKDistWord cfg Q zkBound A) useSim n) =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval (secretOpeningZKExperiment
          (cfg.toFixedNfTyped nfLen n ck).mint.com
          (ihatCombinedSys (cfg.toFixedNfTyped nfLen n ck)) ihatMkWit
          (ihatUnlinkZKDist (cfg.toFixedNfTyped nfLen n ck)
            (A.toFixedNfTyped nfLen n ck)) useSim) := by
  simp only [ihatSecretOpeningZKWordGame, ProbComp.eval_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ck hck => ?_
  have hQck := hQ ck hck
  -- Express both sides as `bitGame` over uniform `b : Bool`.
  have hL :
      ProbComp.eval (Prod.fst <$>
        ((ihatUnlinkZKDistWord cfg Q zkBound A n ck).runState
          (ihatSecretOpeningZKWordOracle cfg useSim n ck)).run []) =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbOracleComp.runWith
          (fun req st =>
            (ProbOracleComp.runWith
              (fun wq zkSt => ProbComp.eval (ihatSecretOpeningZKWordOracle cfg useSim n ck wq zkSt))
              (ihatUnlinkZKHandlerWord cfg Q zkBound n ck b req st.1) st.2).map
              fun ⟨⟨r, s'⟩, z'⟩ => (r, (s', z')))
          (A n ck) (⟨[], [], [], []⟩, [])).map fun x => decide (x.1 = b) := by
    simp only [ihatUnlinkZKDistWord, ProbComp.eval_map, ProbOracleComp.eval_runState,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
      ProbComp.eval_uniform, ProbOracleComp.runWith_run_interpret]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, StateT.run, Function.comp_def]
  let doIss : ℕ → IhatIssueStmt (List Bool) (List Bool) →
      ProbOracleComp (IhatZKSpec (wordIhatCarriersOf (BitString (nfLen n)))) (List Bool) :=
    fun cid s => do
      let pf? ← ProbOracleComp.query
        (spec := IhatZKSpec (wordIhatCarriersOf (BitString (nfLen n))))
        (SecretOpeningZKQuery.prove [cid] (.inl s) (.inl ()))
      Option.elim pf?
        (ProbOracleComp.sample ((cfg.toFixedNfTyped nfLen n ck).mint.issueProof.simProve s))
        (Sum.elim pure fun _ =>
          ProbOracleComp.sample ((cfg.toFixedNfTyped nfLen n ck).mint.issueProof.simProve s))
  let doRed : ℕ →
      IhatRedeemStmt (List Bool) (List Bool) (List Bool) (BitString (nfLen n)) →
      IhatRedeemAux (wordIhatCarriersOf (BitString (nfLen n))) →
      ProbOracleComp (IhatZKSpec (wordIhatCarriersOf (BitString (nfLen n))))
        (Option (List Bool)) :=
    fun cid s aux => do
      let pf? ← ProbOracleComp.query
        (spec := IhatZKSpec (wordIhatCarriersOf (BitString (nfLen n))))
        (SecretOpeningZKQuery.prove [cid] (.inr s) (.inr aux))
      pure (Option.elim pf? none (Sum.elim (fun _ => none) some))
  have hR :
      ProbComp.eval (secretOpeningZKExperiment
        (cfg.toFixedNfTyped nfLen n ck).mint.com
        (ihatCombinedSys (cfg.toFixedNfTyped nfLen n ck)) ihatMkWit
        (ihatUnlinkZKDist (cfg.toFixedNfTyped nfLen n ck)
          (A.toFixedNfTyped nfLen n ck)) useSim) =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbOracleComp.runWith
          (fun req st =>
            let q := ihatUnlinkQueryToFixedNf (nfLen n) (ihatUnlinkQueryDecoder.decode req.2)
            (ProbOracleComp.runWith
              (fun zq zkSt => ProbComp.eval (secretOpeningZKOracle
                (cfg.toFixedNfTyped nfLen n ck).mint.com
                (ihatCombinedSys (cfg.toFixedNfTyped nfLen n ck)) ihatMkWit useSim zq zkSt))
              (ihatUnlinkSimStep (cfg.toFixedNfTyped nfLen n ck) b
                (ProbOracleComp.sample (cfg.nfKeyGen n))
                (fun m => ProbOracleComp.query (SecretOpeningZKQuery.commit m))
                doIss
                (fun _ k arg => pure ((cfg.toFixedNfTyped nfLen n ck).deriveEval k arg))
                doRed
                q st.1) st.2).map
              fun ⟨⟨r, s'⟩, z'⟩ => (encIhatUnlinkFixedNfReplyFor (nfLen n) q r, (s', z')))
          (A n ck) (⟨[], [], [], []⟩, [])).map fun x => decide (x.1 = b) := by
    let oExt := fun zq zkSt => ProbComp.eval (secretOpeningZKOracle
      (cfg.toFixedNfTyped nfLen n ck).mint.com
      (ihatCombinedSys (cfg.toFixedNfTyped nfLen n ck)) ihatMkWit useSim zq zkSt)
    let oStepOf (b : Bool)
        (fIss : ℕ → IhatIssueStmt (List Bool) (List Bool) →
          ProbOracleComp (IhatZKSpec (wordIhatCarriersOf (BitString (nfLen n)))) (List Bool))
        (fRed : ℕ →
          IhatRedeemStmt (List Bool) (List Bool) (List Bool) (BitString (nfLen n)) →
          IhatRedeemAux (wordIhatCarriersOf (BitString (nfLen n))) →
          ProbOracleComp (IhatZKSpec (wordIhatCarriersOf (BitString (nfLen n))))
            (Option (List Bool))) :=
      fun (req : Unit × List Bool)
          (st : IhatUnlinkSimState (wordIhatCarriersOf (BitString (nfLen n))) ×
            List (IhatComMsg (List Bool) (List Bool) × List Bool)) =>
        let q := ihatUnlinkQueryToFixedNf (nfLen n) (ihatUnlinkQueryDecoder.decode req.2)
        (ProbOracleComp.runWith oExt
          (ihatUnlinkSimStep (cfg.toFixedNfTyped nfLen n ck) b
            (ProbOracleComp.sample (cfg.nfKeyGen n))
            (fun m => ProbOracleComp.query (SecretOpeningZKQuery.commit m))
            fIss
            (fun _ k arg => pure ((cfg.toFixedNfTyped nfLen n ck).deriveEval k arg))
            fRed
            q st.1) st.2).map
          fun ⟨⟨r, s'⟩, z'⟩ => (encIhatUnlinkFixedNfReplyFor (nfLen n) q r, (s', z'))
    have hInner (b : Bool)
        (fIss : ℕ → IhatIssueStmt (List Bool) (List Bool) →
          ProbOracleComp (IhatZKSpec (wordIhatCarriersOf (BitString (nfLen n)))) (List Bool))
        (fRed : ℕ →
          IhatRedeemStmt (List Bool) (List Bool) (List Bool) (BitString (nfLen n)) →
          IhatRedeemAux (wordIhatCarriersOf (BitString (nfLen n))) →
          ProbOracleComp (IhatZKSpec (wordIhatCarriersOf (BitString (nfLen n))))
            (Option (List Bool))) :
        (ProbOracleComp.runWith oExt
          ((ProbOracleComp.simulateState
            (ihatUnlinkSimStep (cfg.toFixedNfTyped nfLen n ck) b
              (ProbOracleComp.sample (cfg.toFixedNfTyped nfLen n ck).nfKeyGen)
              (fun m => ProbOracleComp.query (SecretOpeningZKQuery.commit m))
              fIss
              (fun _ k arg => pure ((cfg.toFixedNfTyped nfLen n ck).deriveEval k arg))
              fRed)
            (A.toFixedNfTyped nfLen n ck)).run ⟨[], [], [], []⟩) []).map (fun x => x.1.1) =
        (ProbOracleComp.runWith (oStepOf b fIss fRed) (A n ck)
          (⟨[], [], [], []⟩, [])).map Prod.fst := by
      rw [ProbOracleComp.simulateState, ProbOracleComp.runWith_run_interpret,
        WordIhatUnlinkAdversary.toFixedNfTyped, ProbOracleComp.runWith_simulate]
      have hO :
          (fun req : Unit × List Bool =>
            ProbOracleComp.runWith
              (fun q state =>
                (ProbOracleComp.runWith oExt
                  (StateT.run (ihatUnlinkSimStep (cfg.toFixedNfTyped nfLen n ck) b
                    (ProbOracleComp.sample (cfg.toFixedNfTyped nfLen n ck).nfKeyGen)
                    (fun m => ProbOracleComp.query
                      (spec := IhatZKSpec (wordIhatCarriersOf (BitString (nfLen n))))
                      (SecretOpeningZKQuery.commit m))
                    fIss
                    (fun _ k arg => pure ((cfg.toFixedNfTyped nfLen n ck).deriveEval k arg))
                    fRed
                    q) state.1) state.2).map
                  fun x => (x.1.1, x.1.2, x.2))
              (encIhatUnlinkFixedNfReplyFor (nfLen n)
                (ihatUnlinkQueryToFixedNf (nfLen n) (ihatUnlinkQueryDecoder.decode req.2)) <$>
                ProbOracleComp.query
                  (ihatUnlinkQueryToFixedNf (nfLen n) (ihatUnlinkQueryDecoder.decode req.2)))) =
          oStepOf b fIss fRed := by
        funext req st
        have hnf : (cfg.toFixedNfTyped nfLen n ck).nfKeyGen = cfg.nfKeyGen n := rfl
        simp only [oStepOf, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, StateT.run,
          PMF.map_comp, Prod.map_apply, id_eq, Function.comp_def, hnf]
      rw [hO, PMF.map_comp]
      rfl
    have hdec (a b : Bool) : (a == b) = decide (a = b) := by cases a <;> cases b <;> rfl
    have hcf := IhatUnlink.eval_coinFlip_eq_bitGame fun b =>
      (ProbOracleComp.runWith (oStepOf b doIss doRed) (A n ck) (⟨[], [], [], []⟩, [])).map Prod.fst
    refine Eq.trans ?_ (hcf.trans (by
      simp only [IhatUnlink.bitGame, hdec, oStepOf, oExt, PMF.map_comp, Function.comp_def]))
    dsimp only [secretOpeningZKExperiment, ihatUnlinkZKDist]
    simp only [ProbComp.eval_map, ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map,
      PMF.pure_map, Function.comp_def]
    refine congrArg _ (funext fun coin => ?_)
    have hmapL
        (fIss : ℕ → IhatIssueStmt (List Bool) (List Bool) →
          ProbOracleComp (IhatZKSpec (wordIhatCarriersOf (BitString (nfLen n)))) (List Bool))
        (fRed : ℕ →
          IhatRedeemStmt (List Bool) (List Bool) (List Bool) (BitString (nfLen n)) →
          IhatRedeemAux (wordIhatCarriersOf (BitString (nfLen n))) →
          ProbOracleComp (IhatZKSpec (wordIhatCarriersOf (BitString (nfLen n))))
            (Option (List Bool))) :
        ((ProbOracleComp.runWith oExt
            ((ProbOracleComp.simulateState
              (ihatUnlinkSimStep (cfg.toFixedNfTyped nfLen n ck) (decide (coin.val = 1))
                (ProbOracleComp.sample (cfg.toFixedNfTyped nfLen n ck).nfKeyGen)
                (fun m => ProbOracleComp.query (SecretOpeningZKQuery.commit m)) fIss
                (fun _ k arg => pure ((cfg.toFixedNfTyped nfLen n ck).deriveEval k arg)) fRed)
              (A.toFixedNfTyped nfLen n ck)).run ⟨[], [], [], []⟩) []).bind
          fun a => PMF.pure (decide (a.1.1 = decide (coin.val = 1)))) =
        PMF.map (fun guess => decide (guess = decide (coin.val = 1)))
          (PMF.map (fun x => x.1.1)
            (ProbOracleComp.runWith oExt
              ((ProbOracleComp.simulateState
                (ihatUnlinkSimStep (cfg.toFixedNfTyped nfLen n ck) (decide (coin.val = 1))
                  (ProbOracleComp.sample (cfg.toFixedNfTyped nfLen n ck).nfKeyGen)
                  (fun m => ProbOracleComp.query (SecretOpeningZKQuery.commit m)) fIss
                  (fun _ k arg => pure ((cfg.toFixedNfTyped nfLen n ck).deriveEval k arg)) fRed)
                (A.toFixedNfTyped nfLen n ck)).run ⟨[], [], [], []⟩) [])) := by
      simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine Eq.trans (hmapL _ _) ?_
    refine (congrArg (PMF.map fun guess => decide (guess = decide (coin.val = 1)))
      (hInner (decide (coin.val = 1)) _ _)).trans ?_
    have hsimEq : ∀ fIss₁ fIss₂ fRed₁ fRed₂, fIss₁ = fIss₂ → fRed₁ = fRed₂ →
        oStepOf (decide (coin.val = 1)) fIss₁ fRed₁ =
          oStepOf (decide (coin.val = 1)) fIss₂ fRed₂ := by
      rintro _ _ _ _ rfl rfl; rfl
    refine congrArg (PMF.map _) (congrArg (PMF.map Prod.fst)
      (congrArg (fun o => ProbOracleComp.runWith o (A n ck)
        ((⟨[], [], [], []⟩ : IhatUnlinkSimState (wordIhatCarriersOf (BitString (nfLen n)))),
          ([] : List (IhatComMsg (List Bool) (List Bool) × List Bool))))
        (hsimEq _ _ _ _ ?_ ?_)))
    · funext cid s
      refine congrArg (Bind.bind _) (funext fun x => ?_)
      rcases x with _ | (p | p) <;> rfl
    · funext cid s aux
      refine congrArg (Bind.bind _) (funext fun x => ?_)
      rcases x with _ | (p | p) <;> rfl
  rw [hL, hR]
  refine congrArg _ (funext fun b => ?_)
  let O_L := fun (req : Unit × List Bool) (st : IhatUnlinkSimState wordIhatCarriers ×
      List (IhatComMsg (List Bool) (List Bool) × List Bool)) =>
    (ProbOracleComp.runWith
      (fun wq zkSt => ProbComp.eval (ihatSecretOpeningZKWordOracle cfg useSim n ck wq zkSt))
      (ihatUnlinkZKHandlerWord cfg Q zkBound n ck b req st.1) st.2).map
      fun ⟨⟨r, s'⟩, z'⟩ => (r, (s', z'))
  let O_R := fun (_ : Unit) (req : Unit × List Bool)
      (st : IhatUnlinkSimState (wordIhatCarriersOf (BitString (nfLen n))) ×
      List (IhatComMsg (List Bool) (List Bool) × List Bool)) =>
    let q := ihatUnlinkQueryToFixedNf (nfLen n) (ihatUnlinkQueryDecoder.decode req.2)
    (ProbOracleComp.runWith
      (fun zq zkSt => ProbComp.eval (secretOpeningZKOracle
        (cfg.toFixedNfTyped nfLen n ck).mint.com
        (ihatCombinedSys (cfg.toFixedNfTyped nfLen n ck)) ihatMkWit useSim zq zkSt))
      (ihatUnlinkSimStep (cfg.toFixedNfTyped nfLen n ck) b
        (ProbOracleComp.sample (cfg.nfKeyGen n))
        (fun m => ProbOracleComp.query (SecretOpeningZKQuery.commit m))
        doIss
        (fun _ k arg => pure ((cfg.toFixedNfTyped nfLen n ck).deriveEval k arg))
        doRed
        q st.1) st.2).map
      fun ⟨⟨r, s'⟩, z'⟩ => (encIhatUnlinkFixedNfReplyFor (nfLen n) q r, (s', z'))
  let rep : IhatUnlinkSimState wordIhatCarriers ×
      List (IhatComMsg (List Bool) (List Bool) × List Bool) →
      IhatUnlinkSimState (wordIhatCarriersOf (BitString (nfLen n))) ×
      List (IhatComMsg (List Bool) (List Bool) × List Bool) :=
    fun st => (ihatSimStateToFixedNf (nfLen n) st.1, st.2)
  let inv : ℕ → IhatUnlinkSimState wordIhatCarriers ×
      List (IhatComMsg (List Bool) (List Bool) × List Bool) → Prop :=
    fun rem st =>
      st.2.length + rem ≤ Q n ∧
      ∀ e ∈ st.2, e.1.nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support ∧
        e.2 ∈ (ProbComp.eval (cfg.com.openSample n)).support
  have hstep : ∀ rem req st, inv (rem + 1) st →
      ((O_L req st).bind fun x => (PMF.pure ()).map fun k => (k, x.1, rep x.2)) =
        ((PMF.pure ()).bind fun k => (O_R k req (rep st)).map fun y => (k, y.1, y.2)) ∧
      ∀ ans st', (ans, st') ∈ (O_L req st).support → inv rem st' := by
    intro rem req ⟨s, z⟩ ⟨hzLen, hzSupp⟩
    dsimp only at hzLen hzSupp
    -- Prove equality `O_L req (s, z) |>.map (Prod.map id rep) = O_R () req (rep (s, z))`
    -- and invariant preservation case-by-case on the decoded query.
    have hzkIss : ∀ cid stmt (z' : List (IhatComMsg (List Bool) (List Bool) × List Bool)),
        (∀ e ∈ z', e.1.nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support ∧
          e.2 ∈ (ProbComp.eval (cfg.com.openSample n)).support) →
        ProbOracleComp.runWith
          (fun wq zkSt => ProbComp.eval (ihatSecretOpeningZKWordOracle cfg useSim n ck wq zkSt))
          (do
            let ans ← (Decoder.option ihatZKProofDecoder).decode <$>
              (List.take (zkBound n (ck.length +
                (encIhatZKQuery (.prove [cid] (.inl stmt) (.inl ()))).length)) <$>
                ProbOracleComp.query ((), encIhatZKQuery (.prove [cid] (.inl stmt) (.inl ()))))
            Option.elim ans
              (ProbOracleComp.sample (cfg.issueSys.simulate n ck (encIhatIssueStmt stmt)))
              (Sum.elim pure fun _ =>
                ProbOracleComp.sample (cfg.issueSys.simulate n ck (encIhatIssueStmt stmt)))) z' =
        ProbOracleComp.runWith
          (fun zq zkSt => ProbComp.eval (secretOpeningZKOracle
            (cfg.toFixedNfTyped nfLen n ck).mint.com
            (ihatCombinedSys (cfg.toFixedNfTyped nfLen n ck)) ihatMkWit useSim zq zkSt))
          (doIss cid stmt) z' := by
      intro cid stmt z' hz'
      dsimp only [doIss]
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, eval_ihatSecretOpeningZKWordOracle_enc,
        secretOpeningZKOracle, PMF.bind_map, Function.comp_def]
      cases hzget : z'[cid]? with
      | none =>
        simp only [list_mapM_singleton_option, hzget, Option.map_none, Option.bind_none,
          ProbComp.eval_pure, PMF.pure_bind, Prod.map_apply, id_eq, encIhatZKReplyFor,
          eval_take_decode_zkProve_none, Option.elim_none, ProbOracleComp.runWith_sample,
          WordIhatConfig.toFixedNfTyped, WordPresentationSystem.toPresentationSystem]
      | some entry =>
        obtain ⟨hnfE, hrE⟩ := hz' entry (List.mem_of_getElem? hzget)
        simp only [list_mapM_singleton_option, hzget, Option.map_some, Option.bind_some, ihatMkWit]
        have hrelIff :
            (ihatCombinedSys (cfg.toFixedNfTyped nfLen n ck)).rel (.inl stmt)
              (.inl ⟨entry.1.nfKey, entry.2⟩) ↔
            (ihatCombinedSys (cfg.toTyped n ck)).rel (.inl stmt)
              (.inl ⟨entry.1.nfKey, entry.2⟩) := Iff.rfl
        by_cases hrel : (ihatCombinedSys (cfg.toTyped n ck)).rel (.inl stmt)
            (.inl ⟨entry.1.nfKey, entry.2⟩)
        · have hrelF := hrelIff.mpr hrel
          simp only [hrel, hrelF, ↓reduceIte]
          simp only [ihatCombinedSys, PresentationSystem.sum, WordIhatConfig.toTyped,
            WordIhatConfig.toFixedNfTyped, WordPresentationSystem.toPresentationSystem]
          cases useSim with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_map, PMF.map_comp,
              PMF.bind_map, Prod.map_apply, id_eq, Function.comp_def, encIhatZKReplyFor]
            refine Probability.PMF.bind_congr_on_support _ _ _ fun pf hpf => ?_
            rw [eval_take_decode_zkProve_inl pf _ (hzkIssP ck cid stmt entry.1.nfKey entry.2 pf
              hnfE hrE hpf)]
            simp only [Option.elim_some, Sum.elim_inl, ProbOracleComp.runWith_pure]
          | true =>
            simp only [↓reduceIte, ProbComp.eval_map, PMF.map_comp, PMF.bind_map, Prod.map_apply,
              id_eq, Function.comp_def, encIhatZKReplyFor]
            refine Probability.PMF.bind_congr_on_support _ _ _ fun pf hpf => ?_
            rw [eval_take_decode_zkProve_inl pf _ (hzkIssS ck cid stmt pf hpf)]
            simp only [Option.elim_some, Sum.elim_inl, ProbOracleComp.runWith_pure]
        · have hrelF : ¬ (ihatCombinedSys (cfg.toFixedNfTyped nfLen n ck)).rel (.inl stmt)
              (.inl ⟨entry.1.nfKey, entry.2⟩) := fun h => hrel (hrelIff.mp h)
          simp only [hrel, hrelF, ↓reduceIte]
          simp only [ProbComp.eval_pure, PMF.pure_bind, Prod.map_apply,
            id_eq, encIhatZKReplyFor, eval_take_decode_zkProve_none, Option.elim_none,
            ProbOracleComp.runWith_sample, WordIhatConfig.toFixedNfTyped,
            WordPresentationSystem.toPresentationSystem]
    have hzkRed : ∀ cid (params : IHAT.RedeemParams wordIhatTypes) (nf : List Bool)
        (hnf : nf.length = nfLen n) (aux : IhatRedeemAux wordIhatCarriers),
        ProbOracleComp.runWith
          (fun wq zkSt => ProbComp.eval (ihatSecretOpeningZKWordOracle cfg useSim n ck wq zkSt))
          (do
            let ans ← (Decoder.option ihatZKProofDecoder).decode <$>
              (List.take (zkBound n (ck.length +
                (encIhatZKQuery (.prove [cid] (.inr (IhatRedeemStmt.ofParams params nf))
                  (.inr aux))).length)) <$>
                ProbOracleComp.query ((), encIhatZKQuery (.prove [cid]
                  (.inr (IhatRedeemStmt.ofParams params nf)) (.inr aux))))
            pure (Option.elim ans none (Sum.elim (fun _ => none) some))) z =
        ProbOracleComp.runWith
          (fun zq zkSt => ProbComp.eval (secretOpeningZKOracle
            (cfg.toFixedNfTyped nfLen n ck).mint.com
            (ihatCombinedSys (cfg.toFixedNfTyped nfLen n ck)) ihatMkWit useSim zq zkSt))
          (doRed cid (IhatRedeemStmt.ofParams
            (⟨params.anchors, params.ctxIss, params.ctxRed, params.chal, params.maxShows⟩ :
              IHAT.RedeemParams (ihatTypes (wordIhatCarriersOf (BitString (nfLen n)))))
            (BitString.ofList (nfLen n) nf))
            ⟨aux.anchorIdx, aux.showIndex, aux.sig⟩) z := by
      intro cid params nf hnf aux
      dsimp only [doRed]
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, eval_ihatSecretOpeningZKWordOracle_enc,
        secretOpeningZKOracle, PMF.bind_map, Function.comp_def]
      cases hzget : z[cid]? with
      | none =>
        simp only [list_mapM_singleton_option, hzget, Option.map_none, Option.bind_none,
          ProbComp.eval_pure, PMF.pure_bind, Prod.map_apply, id_eq, encIhatZKReplyFor,
          eval_take_decode_zkProve_none, Option.elim_none, ProbOracleComp.runWith_pure]
      | some entry =>
        obtain ⟨hnfE, hrE⟩ := hzSupp entry (List.mem_of_getElem? hzget)
        simp only [list_mapM_singleton_option, hzget, Option.map_some, Option.bind_some, ihatMkWit]
        have hrelIff :
            (ihatCombinedSys (cfg.toFixedNfTyped nfLen n ck)).rel
              (.inr (IhatRedeemStmt.ofParams
                (⟨params.anchors, params.ctxIss, params.ctxRed, params.chal, params.maxShows⟩ :
                  IHAT.RedeemParams (ihatTypes (wordIhatCarriersOf (BitString (nfLen n)))))
                (BitString.ofList (nfLen n) nf)))
              (.inr ⟨aux.anchorIdx, entry.1.nfKey, entry.2, aux.showIndex, aux.sig⟩) ↔
            (ihatCombinedSys (cfg.toTyped n ck)).rel
              (.inr (IhatRedeemStmt.ofParams params nf))
              (.inr ⟨aux.anchorIdx, entry.1.nfKey, entry.2, aux.showIndex, aux.sig⟩) :=
          ihatRedeemRel_toFixedNf_iff cfg nfLen n ck hlen params nf hnf
            ⟨aux.anchorIdx, entry.1.nfKey, entry.2, aux.showIndex, aux.sig⟩
        have hstmtEq :
            encIhatRedeemStmt ⟨params.anchors, params.ctxIss, params.ctxRed, params.chal,
              params.maxShows, List.ofFn (BitString.ofList (nfLen n) nf)⟩ =
            encIhatRedeemStmt (IhatRedeemStmt.ofParams params nf) := by
          rw [BitString.ofFn_ofList hnf]; rfl
        by_cases hrel : (ihatCombinedSys (cfg.toTyped n ck)).rel
            (.inr (IhatRedeemStmt.ofParams params nf))
            (.inr ⟨aux.anchorIdx, entry.1.nfKey, entry.2, aux.showIndex, aux.sig⟩)
        · have hrelF := hrelIff.mpr hrel
          simp only [hrel, hrelF, ↓reduceIte]
          simp only [ihatCombinedSys, PresentationSystem.sum, WordIhatConfig.toTyped,
            WordIhatConfig.toFixedNfTyped, WordPresentationSystem.toPresentationSystem,
            IhatRedeemStmt.ofParams, hstmtEq]
          cases useSim with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_map, PMF.map_comp,
              PMF.bind_map, Prod.map_apply, id_eq, Function.comp_def, encIhatZKReplyFor]
            refine Probability.PMF.bind_congr_on_support _ _ _ fun pf hpf => ?_
            have hcap := hzkRedP ck cid (IhatRedeemStmt.ofParams params nf)
              aux entry.1.nfKey entry.2 pf hnfE hrE hpf
            dsimp only [IhatRedeemStmt.ofParams] at hcap
            rw [eval_take_decode_zkProve_inr pf _ hcap]
            simp only [Option.elim_some, Sum.elim_inr, ProbOracleComp.runWith_pure]
          | true =>
            simp only [↓reduceIte, ProbComp.eval_map, PMF.map_comp, PMF.bind_map, Prod.map_apply,
              id_eq, Function.comp_def, encIhatZKReplyFor]
            refine Probability.PMF.bind_congr_on_support _ _ _ fun pf hpf => ?_
            have hcap := hzkRedS ck cid (IhatRedeemStmt.ofParams params nf) aux pf hpf
            dsimp only [IhatRedeemStmt.ofParams] at hcap
            rw [eval_take_decode_zkProve_inr pf _ hcap]
            simp only [Option.elim_some, Sum.elim_inr, ProbOracleComp.runWith_pure]
        · have hrelF : ¬ (ihatCombinedSys (cfg.toFixedNfTyped nfLen n ck)).rel
              (.inr (IhatRedeemStmt.ofParams
                (⟨params.anchors, params.ctxIss, params.ctxRed, params.chal, params.maxShows⟩ :
                  IHAT.RedeemParams (ihatTypes (wordIhatCarriersOf (BitString (nfLen n)))))
                (BitString.ofList (nfLen n) nf)))
              (.inr ⟨aux.anchorIdx, entry.1.nfKey, entry.2, aux.showIndex, aux.sig⟩) :=
            fun h => hrel (hrelIff.mp h)
          simp only [hrel, hrelF, ↓reduceIte]
          simp only [ProbComp.eval_pure, PMF.pure_bind, Prod.map_apply,
            id_eq, encIhatZKReplyFor, eval_take_decode_zkProve_none, Option.elim_none,
            ProbOracleComp.runWith_pure]
    have hzkRed_supp : ∀ cid (params : IHAT.RedeemParams wordIhatTypes) (nf : List Bool)
        (aux : IhatRedeemAux wordIhatCarriers) ans z',
        (ans, z') ∈ (ProbOracleComp.runWith
          (fun wq zkSt => ProbComp.eval (ihatSecretOpeningZKWordOracle cfg useSim n ck wq zkSt))
          (do
            let ans ← (Decoder.option ihatZKProofDecoder).decode <$>
              (List.take (zkBound n (ck.length +
                (encIhatZKQuery (.prove [cid] (.inr (IhatRedeemStmt.ofParams params nf))
                  (.inr aux))).length)) <$>
                ProbOracleComp.query ((), encIhatZKQuery (.prove [cid]
                  (.inr (IhatRedeemStmt.ofParams params nf)) (.inr aux))))
            pure (Option.elim ans none (Sum.elim (fun _ => none) some))) z).support →
        z' = z := by
      intro cid params nf aux ans z' hm
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
        eval_ihatSecretOpeningZKWordOracle_enc, secretOpeningZKOracle,
        PMF.bind_map, Function.comp_def] at hm
      cases hget : z[cid]? with
      | none =>
        simp only [list_mapM_singleton_option, hget, Option.map_none, Option.bind_none,
          ProbComp.eval_pure, PMF.pure_bind, Prod.map_apply, id_eq] at hm
        supp_cases hm; rfl
      | some entry =>
        simp only [list_mapM_singleton_option, hget, Option.map_some, Option.bind_some,
          ihatMkWit] at hm
        by_cases hrel : (ihatCombinedSys (cfg.toTyped n ck)).rel
            (.inr (IhatRedeemStmt.ofParams params nf))
            (.inr ⟨aux.anchorIdx, entry.1.nfKey, entry.2, aux.showIndex, aux.sig⟩)
        · simp only [hrel, ↓reduceIte] at hm
          cases useSim <;>
            simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_map, PMF.bind_map,
              Prod.map_apply, id_eq, Function.comp_def] at hm <;>
            (supp_cases hm; rfl)
        · simp only [hrel, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind, Prod.map_apply,
            id_eq] at hm
          supp_cases hm; rfl
    have hzkIss_supp : ∀ cid stmt (z₁ : List (IhatComMsg (List Bool) (List Bool) × List Bool))
        pf z₂,
        (pf, z₂) ∈ (ProbOracleComp.runWith
          (fun wq zkSt => ProbComp.eval (ihatSecretOpeningZKWordOracle cfg useSim n ck wq zkSt))
          (do
            let ans ← (Decoder.option ihatZKProofDecoder).decode <$>
              (List.take (zkBound n (ck.length +
                (encIhatZKQuery (.prove [cid] (.inl stmt) (.inl ()))).length)) <$>
                ProbOracleComp.query ((), encIhatZKQuery (.prove [cid] (.inl stmt) (.inl ()))))
            Option.elim ans
              (ProbOracleComp.sample (cfg.issueSys.simulate n ck (encIhatIssueStmt stmt)))
              (Sum.elim pure fun _ =>
                ProbOracleComp.sample
                  (cfg.issueSys.simulate n ck (encIhatIssueStmt stmt)))) z₁).support →
        z₂ = z₁ := by
      intro cid stmt z₁ pf z₂ hm
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, eval_ihatSecretOpeningZKWordOracle_enc,
        secretOpeningZKOracle, PMF.bind_map, Function.comp_def] at hm
      cases hget : z₁[cid]? with
      | none =>
        simp only [list_mapM_singleton_option, hget, Option.map_none, Option.bind_none,
          ProbComp.eval_pure, PMF.pure_bind, Prod.map_apply, id_eq, encIhatZKReplyFor,
          eval_take_decode_zkProve_none, Option.elim_none, ProbOracleComp.runWith_sample] at hm
        supp_cases hm; rfl
      | some entry =>
        simp only [list_mapM_singleton_option, hget, Option.map_some, Option.bind_some,
          ihatMkWit] at hm
        by_cases hrel : (ihatCombinedSys (cfg.toTyped n ck)).rel (.inl stmt)
            (.inl ⟨entry.1.nfKey, entry.2⟩)
        · simp only [hrel, ↓reduceIte] at hm
          cases useSim <;>
            simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_map, PMF.bind_map,
              Prod.map_apply, id_eq, Function.comp_def] at hm <;>
            · supp_cases hm with ⟨pf', _, hm⟩
              cases hdec : (Decoder.option ihatZKProofDecoder).decode
                  (List.take (zkBound n (ck.length +
                    (encIhatZKQuery (.prove [cid] (.inl stmt) (.inl ()))).length))
                    (encIhatZKReplyFor (.prove [cid] (.inl stmt) (.inl ())) (some pf'))) with
              | none =>
                simp only [hdec, Option.elim_none, ProbOracleComp.runWith_sample] at hm
                supp_cases hm; rfl
              | some x =>
                cases x with
                | inl _ =>
                  simp only [hdec, Option.elim_some, Sum.elim_inl,
                    ProbOracleComp.runWith_pure] at hm
                  supp_cases hm; rfl
                | inr _ =>
                  simp only [hdec, Option.elim_some, Sum.elim_inr,
                    ProbOracleComp.runWith_sample] at hm
                  supp_cases hm; rfl
        · simp only [hrel, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind, Prod.map_apply, id_eq,
            encIhatZKReplyFor, eval_take_decode_zkProve_none, Option.elim_none,
            ProbOracleComp.runWith_sample] at hm
          supp_cases hm; rfl
    -- Now dispatch by decoded query constructor.
    dsimp only [O_L, O_R, ihatUnlinkZKHandlerWord, ihatUnlinkSimStepWord]
    cases hq : ihatUnlinkQueryDecoder.decode req.2 with
    | issueStart pk ctxIss =>
      simp only [ihatUnlinkQueryToFixedNf, ihatUnlinkSimStep, encIhatUnlinkReplyFor,
        encIhatUnlinkFixedNfReplyFor]
      constructor
      · conv_lhs =>
          rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_sample]
        conv_rhs =>
          rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample]
        simp only [PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, PMF.map_comp,
          Function.comp_def]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun nfKey hnfKey => ?_
        conv_lhs =>
          rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_query]
        conv_rhs =>
          rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
        have hcomL : ProbComp.eval (ihatSecretOpeningZKWordOracle cfg useSim n ck
            ((), encIhatZKQuery (.commit ⟨nfKey, ctxIss⟩)) z) =
          (ProbComp.eval (cfg.com.openSample n)).map fun r =>
            (encProd encNat encBits (z.length, cfg.com.eval n ck (encIhatComMsg ⟨nfKey, ctxIss⟩) r),
              z ++ [(⟨nfKey, ctxIss⟩, r)]) := by
          rw [eval_ihatSecretOpeningZKWordOracle_enc]
          simp only [secretOpeningZKOracle, WordIhatConfig.toTyped, ihatBlindComOfWord,
            blindComOfWord, ProbComp.eval_map, PMF.map_comp, Function.comp_def, Prod.map_apply,
            id_eq, encIhatZKReplyFor]
        have hcomR : ProbComp.eval (secretOpeningZKOracle
            (cfg.toFixedNfTyped nfLen n ck).mint.com
            (ihatCombinedSys (cfg.toFixedNfTyped nfLen n ck)) ihatMkWit useSim
            (.commit ⟨nfKey, ctxIss⟩) z) =
          (ProbComp.eval (cfg.com.openSample n)).map fun r =>
            ((z.length, cfg.com.eval n ck (encIhatComMsg ⟨nfKey, ctxIss⟩) r),
              z ++ [(⟨nfKey, ctxIss⟩, r)]) := by
          simp only [secretOpeningZKOracle, WordIhatConfig.toFixedNfTyped, ihatBlindComOfWord,
            blindComOfWord, ProbComp.eval_map]
        rw [hcomL, hcomR]
        simp only [PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.map_comp,
          Prod.map_apply, id_eq, Function.comp_def]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
        have hcidLt : z.length < Q n := by omega
        have hcLe := hzkCom ck ⟨nfKey, ctxIss⟩ r hr
        rw [eval_take_decode_zkCommit z.length (Q n) _ _ hcidLt hcLe]
        dsimp only
        have hzSupp' : ∀ e ∈ z ++ [(⟨nfKey, ctxIss⟩, r)],
            e.1.nfKey ∈ (ProbComp.eval (cfg.nfKeyGen n)).support ∧
            e.2 ∈ (ProbComp.eval (cfg.com.openSample n)).support := by
          intro e he
          rcases List.mem_append.mp he with he | he
          · exact hzSupp e he
          · obtain rfl := List.mem_singleton.mp he; exact ⟨hnfKey, hr⟩
        conv_lhs => rw [ProbOracleComp.runWith_bind]
        conv_rhs => rw [ProbOracleComp.runWith_bind]
        have hIssEq := hzkIss z.length
          ⟨ctxIss, cfg.com.eval n ck (encIhatComMsg ⟨nfKey, ctxIss⟩) r⟩
          (z ++ [(⟨nfKey, ctxIss⟩, r)]) hzSupp'
        simp only [ProbOracleComp.runWith_pure, PMF.bind_bind, PMF.pure_bind, PMF.pure_map,
          Prod.map_apply, id_eq]
        refine Eq.trans (congrArg (PMF.bind · _) hIssEq) ?_
        simp only [PMF.map_bind, PMF.pure_map, rep, ihatSimStateToFixedNf, List.map_append,
          List.map_singleton, List.length_map, Option.map_some]
      · intro ans st' hm
        simp only [PMF.mem_support_map_iff] at hm
        obtain ⟨⟨⟨rOut, sOut⟩, zOut⟩, hm, hEq⟩ := hm
        rcases Prod.mk.inj hEq with ⟨rfl, hstEq⟩
        rcases Prod.mk.inj hstEq with ⟨rfl, rfl⟩
        rw [ProbOracleComp.runWith_map] at hm
        simp only [PMF.mem_support_map_iff] at hm
        obtain ⟨⟨⟨rOut', sOut'⟩, zOut'⟩, hm, hEq'⟩ := hm
        rcases Prod.mk.inj hEq' with ⟨_, rfl⟩
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample] at hm
        simp only [PMF.bind_map, Function.comp_def] at hm
        supp_cases hm with ⟨nfKey, hnfKey, hm⟩
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_query] at hm
        have hcomL : ProbComp.eval (ihatSecretOpeningZKWordOracle cfg useSim n ck
            ((), encIhatZKQuery (.commit ⟨nfKey, ctxIss⟩)) z) =
          (ProbComp.eval (cfg.com.openSample n)).map fun r =>
            (encProd encNat encBits (z.length, cfg.com.eval n ck (encIhatComMsg ⟨nfKey, ctxIss⟩) r),
              z ++ [(⟨nfKey, ctxIss⟩, r)]) := by
          rw [eval_ihatSecretOpeningZKWordOracle_enc]
          simp only [secretOpeningZKOracle, WordIhatConfig.toTyped, ihatBlindComOfWord,
            blindComOfWord, ProbComp.eval_map, PMF.map_comp, Function.comp_def, Prod.map_apply,
            id_eq, encIhatZKReplyFor]
        rw [hcomL] at hm
        simp only [PMF.bind_map, Prod.map_apply, id_eq, Function.comp_def] at hm
        supp_cases hm with ⟨r, hr, hm⟩
        rw [ProbOracleComp.runWith_bind] at hm
        supp_cases hm with ⟨⟨pf, z₂⟩, hpf, hpair⟩
        simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hpair
        obtain ⟨_, rfl⟩ := hpair
        have hz2 := hzkIss_supp _ _ _ pf _ hpf
        dsimp only [inv]
        rw [hz2]
        refine ⟨by simp only [List.length_append, List.length_singleton]; omega, fun e he => ?_⟩
        rcases List.mem_append.mp he with he | he
        · exact hzSupp e he
        · obtain rfl := List.mem_singleton.mp he; exact ⟨hnfKey, hr⟩
    | issueFinish pid resp =>
      simp only [ihatUnlinkQueryToFixedNf, ihatUnlinkSimStep, encIhatUnlinkReplyFor,
        encIhatUnlinkFixedNfReplyFor, rep, ihatSimStateToFixedNf, List.getElem?_map,
        WordIhatConfig.toTyped, WordIhatConfig.toFixedNfTyped, WordSignatureScheme.toScheme]
      cases hget : s.pending[pid]? with
      | none =>
        simp only [Option.map_none, ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
          Prod.map_apply, id_eq, pmf_norm]
        exact ⟨trivial, fun _ _ h => by supp_cases h; exact ⟨by dsimp only; omega, hzSupp⟩⟩
      | some o => cases o with
        | none =>
          simp only [Option.map_some, Option.map_none, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_pure, Prod.map_apply, id_eq, pmf_norm]
          exact ⟨trivial, fun _ _ h => by supp_cases h; exact ⟨by dsimp only; omega, hzSupp⟩⟩
        | some pend =>
          simp only [Option.map_some]
          by_cases hv : cfg.sig.verify pend.pk (cfg.tag n ck pend.c pend.ctxIss) resp = true
          · simp only [hv, ↓reduceIte, ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
              Prod.map_apply, id_eq, pmf_norm, List.length_map, List.map_set, List.map_append,
              List.map_singleton, Option.map_none]
            exact ⟨trivial, fun _ _ h => by supp_cases h; exact ⟨by dsimp only; omega, hzSupp⟩⟩
          · simp only [Bool.not_eq_true] at hv
            simp only [hv, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_map,
              ProbOracleComp.runWith_pure, Prod.map_apply, id_eq, pmf_norm, List.map_set,
              Option.map_none]
            exact ⟨trivial, fun _ _ h => by supp_cases h; exact ⟨by dsimp only; omega, hzSupp⟩⟩
    | redeem tid anchors ctxRed chal showIndex maxShows =>
      simp only [ihatUnlinkQueryToFixedNf, ihatUnlinkSimStep, encIhatUnlinkReplyFor,
        encIhatUnlinkFixedNfReplyFor, rep, ihatSimStateToFixedNf, List.getElem?_map,
        IhatConfig.withinCaps, WordIhatConfig.toTyped, WordIhatConfig.toFixedNfTyped,
        WordSignatureScheme.toScheme]
      cases htok : s.tokens[tid]? with
      | none =>
        simp only [Option.map_none, ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
          Prod.map_apply, id_eq, pmf_norm]
        exact ⟨trivial, fun _ _ h => by supp_cases h; exact ⟨by dsimp only; omega, hzSupp⟩⟩
      | some ht =>
        simp only [Option.map_some, ihatSimStateToFixedNf_collides]
        by_cases hcol : IHAT.collidesWithChallenge s.chalQueries tid ctxRed showIndex = true
        · simp only [hcol, ↓reduceIte, Option.map_none, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_pure, Prod.map_apply, id_eq, pmf_norm]
          exact ⟨trivial, fun _ _ h => by supp_cases h; exact ⟨by dsimp only; omega, hzSupp⟩⟩
        · simp only [Bool.not_eq_true] at hcol
          simp only [hcol, Bool.false_eq_true, ↓reduceIte]
          by_cases hok : (IHAT.validAnchorSet anchors &&
              (withinCap (cfg.maxShowsCap n) maxShows &&
                withinCap (cfg.maxAnchorsCap n) anchors.length) &&
              decide (showIndex < maxShows)) = true
          · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases hidx : List.findLastMatchIdx? (fun pk =>
                cfg.sig.verify pk (cfg.tag n ck ht.c ht.ctxIss) ht.sig) anchors with
            | none =>
              simp only [Option.map_none, ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
                Prod.map_apply, id_eq, pmf_norm]
              exact ⟨trivial, fun _ _ h => by supp_cases h; exact ⟨by dsimp only; omega, hzSupp⟩⟩
            | some idx =>
              have hnfL := hlen ht.nfKey ctxRed showIndex
              constructor
              · simp only [pure_bind, IhatConfig.deriveEval]
                conv_lhs => rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind]
                conv_rhs => rw [ProbOracleComp.runWith_bind]
                rw [hzkRed ht.cid ⟨anchors, ht.ctxIss, ctxRed, chal, maxShows⟩
                    (cfg.deriveNf n ht.nfKey ctxRed showIndex) hnfL ⟨idx, showIndex, ht.sig⟩]
                simp only [PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, PMF.map_comp,
                  Function.comp_def]
                refine congrArg (PMF.bind _) (funext fun p => ?_)
                rcases p with ⟨pf?, z'⟩
                cases pf? with
                | none =>
                  simp only [Option.map_none, ProbOracleComp.runWith_pure, Prod.map_apply, id_eq,
                    pmf_norm]
                | some pf =>
                  simp only [Option.map_some, ProbOracleComp.runWith_pure, Prod.map_apply, id_eq,
                    pmf_norm, BitString.ofFn_ofList hnfL, List.map_cons]
              · intro ans st' hm
                simp only [pure_bind] at hm
                rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind] at hm
                simp only [PMF.map_bind] at hm
                supp_cases hm with ⟨⟨pf?, z'⟩, hpf, hpost⟩
                have hz' := hzkRed_supp _ _ _ _ pf? z' hpf
                subst hz'
                cases pf? <;>
                  simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hpost <;>
                  obtain ⟨_, ⟨_, rfl, rfl⟩, _, rfl⟩ := hpost <;>
                  exact ⟨by simp only [Prod.map_apply, id_eq]; omega,
                    by simpa only [Prod.map_apply, id_eq] using hzSupp⟩
          · simp only [Bool.not_eq_true] at hok
            simp only [hok, Bool.not_false, ↓reduceIte, Option.map_none, ProbOracleComp.runWith_map,
              ProbOracleComp.runWith_pure, Prod.map_apply, id_eq, pmf_norm]
            exact ⟨trivial, fun _ _ h => by supp_cases h; exact ⟨by dsimp only; omega, hzSupp⟩⟩
    | challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows =>
      dsimp only [rep]
      simp only [ihatUnlinkQueryToFixedNf, ihatUnlinkSimStep, encIhatUnlinkReplyFor,
        encIhatUnlinkFixedNfReplyFor]
      have htok0 : (ihatSimStateToFixedNf (nfLen n) s).tokens[tid0]? =
          s.tokens[tid0]?.map fun t =>
            (⟨t.cid, t.pk, t.ctxIss, t.nfKey, t.c, t.sig⟩ :
              IhatSimToken (wordIhatCarriersOf (BitString (nfLen n)))) :=
        List.getElem?_map
      have htok1 : (ihatSimStateToFixedNf (nfLen n) s).tokens[tid1]? =
          s.tokens[tid1]?.map fun t =>
            (⟨t.cid, t.pk, t.ctxIss, t.nfKey, t.c, t.sig⟩ :
              IhatSimToken (wordIhatCarriersOf (BitString (nfLen n)))) :=
        List.getElem?_map
      rw [htok0]
      cases h0 : s.tokens[tid0]? with
      | none =>
        simp only [Option.map_none, ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
          Prod.map_apply, id_eq, pmf_norm]
        exact ⟨trivial, fun _ _ h => by supp_cases h; exact ⟨by dsimp only; omega, hzSupp⟩⟩
      | some ht0 =>
        rw [htok1]
        cases h1 : s.tokens[tid1]? with
        | none =>
          simp only [Option.map_some, Option.map_none, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_pure, Prod.map_apply, id_eq, pmf_norm]
          exact ⟨trivial, fun _ _ h => by supp_cases h; exact ⟨by dsimp only; omega, hzSupp⟩⟩
        | some ht1 =>
          have hn0 {d : Decidable _} :
              @decide ((⟨tid0, ctxRed, showIndex0⟩ :
                  IHAT.UnlinkNormRecord
                    (ihatTypes (wordIhatCarriersOf (BitString (nfLen n))))) ∉
                (ihatSimStateToFixedNf (nfLen n) s).normQueries) d =
              decide ((⟨tid0, ctxRed, showIndex0⟩ : IHAT.UnlinkNormRecord wordIhatTypes) ∉
                s.normQueries) :=
            decide_eq_decide.mpr (not_congr
              (ihatSimStateToFixedNf_mem_norm (nfLen n) s.normQueries tid0 ctxRed showIndex0))
          have hn1 {d : Decidable _} :
              @decide ((⟨tid1, ctxRed, showIndex1⟩ :
                  IHAT.UnlinkNormRecord
                    (ihatTypes (wordIhatCarriersOf (BitString (nfLen n))))) ∉
                (ihatSimStateToFixedNf (nfLen n) s).normQueries) d =
              decide ((⟨tid1, ctxRed, showIndex1⟩ : IHAT.UnlinkNormRecord wordIhatTypes) ∉
                s.normQueries) :=
            decide_eq_decide.mpr (not_congr
              (ihatSimStateToFixedNf_mem_norm (nfLen n) s.normQueries tid1 ctxRed showIndex1))
          have hpat : IHAT.preservesChallengePattern
              (ihatSimStateToFixedNf (nfLen n) s).chalQueries
              tid0 tid1 ctxRed showIndex0 showIndex1 =
              IHAT.preservesChallengePattern s.chalQueries
              tid0 tid1 ctxRed showIndex0 showIndex1 :=
            ihatSimStateToFixedNf_pattern (nfLen n) s.chalQueries
              tid0 tid1 ctxRed showIndex0 showIndex1
          simp only [Option.map_some, hn0, hn1, hpat]
          by_cases hadm :
              ht0.ctxIss = ht1.ctxIss ∧ IHAT.validAnchorSet anchors = true ∧
              (ht0.pk ∈ anchors ∧ ht1.pk ∈ anchors) ∧
              showIndex0 < maxShows ∧ showIndex1 < maxShows ∧
              (⟨tid0, ctxRed, showIndex0⟩ : IHAT.UnlinkNormRecord wordIhatTypes) ∉
                s.normQueries ∧
              (⟨tid1, ctxRed, showIndex1⟩ : IHAT.UnlinkNormRecord wordIhatTypes) ∉
                s.normQueries ∧
              IHAT.preservesChallengePattern s.chalQueries tid0 tid1 ctxRed
                showIndex0 showIndex1 = true
          · have hadmT {d₁ d₂ d₃ d₄ d₅ d₆} :
                (@decide (ht0.ctxIss = ht1.ctxIss) d₁ && IHAT.validAnchorSet anchors &&
                  @decide (ht0.pk ∈ anchors ∧ ht1.pk ∈ anchors) d₂ &&
                  @decide (showIndex0 < maxShows) d₃ &&
                  @decide (showIndex1 < maxShows) d₄ &&
                  @decide ((⟨tid0, ctxRed, showIndex0⟩ : IHAT.UnlinkNormRecord wordIhatTypes) ∉
                    s.normQueries) d₅ &&
                  @decide ((⟨tid1, ctxRed, showIndex1⟩ : IHAT.UnlinkNormRecord wordIhatTypes) ∉
                    s.normQueries) d₆ &&
                  IHAT.preservesChallengePattern s.chalQueries tid0 tid1 ctxRed
                    showIndex0 showIndex1) = true := by
              rcases hadm with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
            simp only [hadmT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hcapsEq :
                (cfg.toFixedNfTyped nfLen n ck).withinCaps
                  ⟨anchors, ht0.ctxIss, ctxRed, chal, maxShows⟩ =
                (cfg.toTyped n ck).withinCaps
                  ⟨anchors, ht0.ctxIss, ctxRed, chal, maxShows⟩ := rfl
            rw [hcapsEq]
            cases hcaps : (cfg.toTyped n ck).withinCaps
                ⟨anchors, ht0.ctxIss, ctxRed, chal, maxShows⟩ with
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, WordIhatConfig.toTyped,
                WordIhatConfig.toFixedNfTyped, WordSignatureScheme.toScheme]
              have htokIf :
                  (if b then (IhatSimToken.mk ht1.cid ht1.pk ht1.ctxIss ht1.nfKey ht1.c ht1.sig :
                      IhatSimToken (wordIhatCarriersOf (BitString (nfLen n))))
                    else IhatSimToken.mk ht0.cid ht0.pk ht0.ctxIss ht0.nfKey ht0.c ht0.sig) =
                  IhatSimToken.mk (C := wordIhatCarriersOf (BitString (nfLen n)))
                    (if b then ht1 else ht0).cid (if b then ht1 else ht0).pk
                    (if b then ht1 else ht0).ctxIss (if b then ht1 else ht0).nfKey
                    (if b then ht1 else ht0).c (if b then ht1 else ht0).sig := by
                cases b <;> rfl
              rw [htokIf]
              cases hidx : List.findLastMatchIdx? (fun pk =>
                  cfg.sig.verify pk (cfg.tag n ck (if b then ht1 else ht0).c
                    (if b then ht1 else ht0).ctxIss) (if b then ht1 else ht0).sig) anchors with
              | none =>
                simp only [Option.map_none, ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
                  Prod.map_apply, id_eq, pmf_norm, ihatSimStateToFixedNf, List.map_cons]
                exact ⟨trivial, fun _ _ h => by supp_cases h; exact ⟨by dsimp only; omega, hzSupp⟩⟩
              | some idx =>
                have hnfL := hlen (if b then ht1 else ht0).nfKey ctxRed
                  (if b then showIndex1 else showIndex0)
                constructor
                · simp only [pure_bind, IhatConfig.deriveEval]
                  conv_lhs => rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind]
                  conv_rhs => rw [ProbOracleComp.runWith_bind]
                  rw [hzkRed (if b then ht1 else ht0).cid
                      ⟨anchors, ht0.ctxIss, ctxRed, chal, maxShows⟩
                      (cfg.deriveNf n (if b then ht1 else ht0).nfKey ctxRed
                        (if b then showIndex1 else showIndex0)) hnfL
                      ⟨idx, if b then showIndex1 else showIndex0, (if b then ht1 else ht0).sig⟩]
                  simp only [PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, PMF.map_comp,
                    Function.comp_def]
                  refine congrArg (PMF.bind _) (funext fun p => ?_)
                  rcases p with ⟨pf?, z'⟩
                  cases pf? with
                  | none =>
                    simp only [Option.map_none, ProbOracleComp.runWith_pure, Prod.map_apply, id_eq,
                      pmf_norm, ihatSimStateToFixedNf, List.map_cons]
                  | some pf =>
                    simp only [Option.map_some, ProbOracleComp.runWith_pure, Prod.map_apply, id_eq,
                      pmf_norm, BitString.ofFn_ofList hnfL, ihatSimStateToFixedNf, List.map_cons]
                · intro ans st' hm
                  simp only [pure_bind] at hm
                  rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind] at hm
                  simp only [PMF.map_bind] at hm
                  supp_cases hm with ⟨⟨pf?, z'⟩, hpf, hpost⟩
                  have hz' := hzkRed_supp _ _ _ _ pf? z' hpf
                  subst hz'
                  cases pf? <;>
                    simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hpost <;>
                    obtain ⟨_, ⟨_, rfl, rfl⟩, _, rfl⟩ := hpost <;>
                    exact ⟨by simp only [Prod.map_apply, id_eq]; omega,
                      by simpa only [Prod.map_apply, id_eq] using hzSupp⟩
            | false =>
              simp only [Bool.not_false, ↓reduceIte, Option.map_none,
                ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, Prod.map_apply, id_eq,
                pmf_norm, ihatSimStateToFixedNf, List.map_cons]
              exact ⟨trivial, fun _ _ h => by supp_cases h; exact ⟨by dsimp only; omega, hzSupp⟩⟩
          · have hadmF {d₁ d₂ d₃ d₄ d₅ d₆} :
                (@decide (ht0.ctxIss = ht1.ctxIss) d₁ && IHAT.validAnchorSet anchors &&
                  @decide (ht0.pk ∈ anchors ∧ ht1.pk ∈ anchors) d₂ &&
                  @decide (showIndex0 < maxShows) d₃ &&
                  @decide (showIndex1 < maxShows) d₄ &&
                  @decide ((⟨tid0, ctxRed, showIndex0⟩ : IHAT.UnlinkNormRecord wordIhatTypes) ∉
                    s.normQueries) d₅ &&
                  @decide ((⟨tid1, ctxRed, showIndex1⟩ : IHAT.UnlinkNormRecord wordIhatTypes) ∉
                    s.normQueries) d₆ &&
                  IHAT.preservesChallengePattern s.chalQueries tid0 tid1 ctxRed
                    showIndex0 showIndex1) = false := by
              rw [Bool.eq_false_iff]
              intro h
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h
              rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
              exact hadm ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
            simp only [hadmF, Bool.not_false, ↓reduceIte, Option.map_none,
              ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, Prod.map_apply, id_eq,
              pmf_norm]
            exact ⟨trivial, fun _ _ h => by supp_cases h; exact ⟨by dsimp only; omega, hzSupp⟩⟩
  have hsim := (ProbOracleComp.IsQueryBounded.run_interpret_bind_comm_of_invariant
    O_L O_R (fun _ => PMF.pure ()) rep inv
    (fun _ _ ⟨h1, h2⟩ => ⟨by omega, h2⟩) hstep hQck
    (s := (⟨[], [], [], []⟩, []))
    ⟨by simp only [List.length_nil, Nat.zero_add, le_refl], fun _ h => nomatch h⟩).1
  rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret]
  have hmap := congrArg (PMF.map fun x => decide (x.2.1 = b)) hsim
  dsimp only [O_L, O_R] at hmap
  simpa only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, rep,
    ihatSimStateToFixedNf, List.map_nil] using hmap

end ZKReduction

end Cslib.Crypto.AnonymousToken.MintPresent
