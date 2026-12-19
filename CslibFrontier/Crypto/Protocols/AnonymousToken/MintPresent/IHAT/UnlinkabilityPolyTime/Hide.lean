/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Commitment.MultiHidingPolyTime
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.UnlinkabilityPolyTime.Common
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.Encoding
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Commitment-Hiding Reduction for Commit-and-Prove IHAT Unlinkability

Certifies `Cslib.Crypto.AnonymousToken.MintPresent.ihatUnlinkHideDist`
(`CslibFrontier/Crypto/Protocols/AnonymousToken/MintPresent/IHAT/Unlinkability/Hops.lean`) by
reusing `MultiHidingPolyTime.lean`:

* `ihatWordKeyGen`, `ihatWordCommit`, `isPPTOn_ihatWordCommit`, `eval_ihatWordCommit_eq`:
  `MultiHidingPolyTime`-compatible word commitment sampler for `cfg.com.toCommitmentScheme`.
* `ihatUnlinkHideHandlerWord`, `ihatUnlinkHideProgWord`, `isOraclePPT_ihatUnlinkHideProgWord`,
  `isQueryBounded_ihatUnlinkHideProgWord`: adaptive `WordMultiCommitAdversary`.
* `ihatUnlinkHideDistWord`, `isPPT_ihatUnlinkHideDistWord`: single-slot hiding reduction reusing
  `Commitment.slotHidingReductionWord` and `Commitment.isPPT_slotHidingReductionWord`.
* `eval_multiCommitWordGame_ihatUnlinkHideProgWord_eq`,
  `eval_hidingExperiment_ihatUnlinkHideDist_eq_typed`, and
  `advantage_hidingGame_ihatUnlinkHideDistWord_eq`: exact law and dyadic-scaled advantage
  equalities against `ihatUnlinkHideProg` and `ihatUnlinkHideDist`.
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### 3. Commitment-hiding reduction `ihatUnlinkHideDistWord` via `MultiHidingPolyTime` -/

section HideReduction

/-- Setup key sampler for `Com.toCommitmentScheme`, pairing unary `n` with `ck ← Com.keyGen n`. -/
def ihatWordKeyGen (Com : Unlinkability.WordOpeningCommitment) (n : ℕ) :
    ProbComp (ℕ × List Bool) :=
  (n, ·) <$> Com.keyGen n

/-- `ihatWordKeyGen` evaluates to `Com.keyDist`. -/
@[simp]
theorem eval_ihatWordKeyGen (Com : Unlinkability.WordOpeningCommitment) (n : ℕ) :
    ProbComp.eval (ihatWordKeyGen Com n) = Com.keyDist n :=
  ProbComp.eval_map _ _

/-- Word-level commitment sampler for `Com.toCommitmentScheme`, decoding `ckWord` as `(k₁, k₂)`
and running `Com.openSample k₁` + `Com.eval k₁ k₂ m r`. -/
def ihatWordCommit (Com : Unlinkability.WordOpeningCommitment) (_ : ℕ)
    (ckWord m : List Bool) : ProbComp (List Bool × List Bool) :=
  let k := (Decoder.pair Decoder.unary Decoder.bits).decode ckWord
  (fun r => (Com.eval k.1 k.2 m r, r)) <$> Com.openSample k.1

/-- `ihatWordCommit` matches `Com.toCommitmentScheme.commitDist` on every encoded key. -/
theorem eval_ihatWordCommit_eq (Com : Unlinkability.WordOpeningCommitment)
    (n : ℕ) (k : ℕ × List Bool) (m : List Bool) :
    ProbComp.eval (ihatWordCommit Com n (Com.toCommitmentScheme.encodeKey k) m) =
      Com.toCommitmentScheme.commitDist n k m := by
  simp only [ihatWordCommit, Unlinkability.WordOpeningCommitment.toCommitmentScheme,
    (Decoder.pair Decoder.unary Decoder.bits).decode_enc, ProbComp.eval_map]

/-- Uniform strict-PPT certificate for `ihatWordCommit`. -/
@[program_certificate]
theorem isPPTOn_ihatWordCommit (Com : Unlinkability.WordOpeningCommitment) :
    IsPPTOn Commitment.encWordCommitInput (encProd encBits encBits)
      (fun p => ihatWordCommit Com p.1 p.2.1 p.2.2) := by
  have hk : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        (Decoder.pair Decoder.unary Decoder.bits).decode p.2.1)
      Commitment.encWordCommitInput (encProd encUnary encBits) := by realize_ppt
  have hopen : IsPPTOn Commitment.encWordCommitInput encBits
      (fun p => Com.openSample ((Decoder.pair Decoder.unary Decoder.bits).decode p.2.1).1) :=
    Com.openSample_ppt.preprocess ((ComputableInPolyTime.fst encUnary encBits).comp hk)
  have hpost : ComputableInPolyTime
      (fun p : (ℕ × List Bool × List Bool) × List Bool =>
        let k := (Decoder.pair Decoder.unary Decoder.bits).decode p.1.2.1
        (Com.eval k.1 k.2 p.1.2.2 p.2, p.2))
      (encProd Commitment.encWordCommitInput encBits) (encProd encBits encBits) := by
    have hk' : ComputableInPolyTime
        (fun p : (ℕ × List Bool × List Bool) × List Bool =>
          (Decoder.pair Decoder.unary Decoder.bits).decode p.1.2.1)
        (encProd Commitment.encWordCommitInput encBits) (encProd encUnary encBits) := by realize_ppt
    have hmr : ComputableInPolyTime
        (fun p : (ℕ × List Bool × List Bool) × List Bool => (p.1.2.2, p.2))
        (encProd Commitment.encWordCommitInput encBits) (encProd encBits encBits) := by realize_ppt
    have hev : ComputableInPolyTime
        (fun p : (ℕ × List Bool × List Bool) × List Bool =>
          let k := (Decoder.pair Decoder.unary Decoder.bits).decode p.1.2.1
          Com.eval k.1 k.2 p.1.2.2 p.2)
        (encProd Commitment.encWordCommitInput encBits) encBits :=
      Com.eval_polyTime.comp (((ComputableInPolyTime.fst encUnary encBits).comp hk').prod
        (((ComputableInPolyTime.snd encUnary encBits).comp hk').prod hmr))
    exact hev.prod (ComputableInPolyTime.snd _ _)
  exact hopen.map_with (right := encProd encBits encBits) hpost

/-- Per-query word-level handler for `ihatUnlinkHideProgWord`. Each `.issueStart` forwards
`(encIhatComMsg m, encIhatComMsg (dummyMsg n))` to the multi-commitment oracle and truncates the
returned commitment digest to `comBound n (ck.length + max m₀.length m₁.length)`. -/
def ihatUnlinkHideHandlerWord (cfg : WordIhatConfig) (comBound : ℕ → ℕ → ℕ)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)) (n : ℕ) (ck : List Bool) (b : Bool) :
    Unit × List Bool → IhatUnlinkSimState wordIhatCarriers →
      FunctionOracleComp Unit (List Bool × IhatUnlinkSimState wordIhatCarriers) :=
  ihatUnlinkSimStepWord cfg n ck b
    (ProbOracleComp.sample (cfg.nfKeyGen n))
    (fun m =>
      let m0 := encIhatComMsg m
      let m1 := encIhatComMsg (dummyMsg n)
      let cap := comBound n (ck.length + max m0.length m1.length)
      (0, ·) <$> (List.take cap <$> ProbOracleComp.query ((), encProd encBits encBits (m0, m1))))
    (fun _ s => ProbOracleComp.sample (cfg.issueSys.simulate n ck (encIhatIssueStmt s)))
    (fun _ k arg => pure (cfg.deriveNf n k arg.ctxRed arg.showIndex))
    (fun _ s _ => some <$>
      ProbOracleComp.sample (cfg.redeemSys.simulate n ck (encIhatRedeemStmt s)))

/-- Adaptive word-level multi-commitment adversary certifying `ihatUnlinkHideProg`. -/
noncomputable def ihatUnlinkHideProgWord (cfg : WordIhatConfig) (comBound : ℕ → ℕ → ℕ)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool))
    (A : WordIhatUnlinkAdversary) : Commitment.WordMultiCommitAdversary := fun n ckWord => do
  let ck := ((Decoder.pair Decoder.unary Decoder.bits).decode ckWord).2
  let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
  let res ←
    (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (ihatUnlinkHideHandlerWord cfg comBound dummyMsg n ck b))
      (A n ck)).run ⟨[], [], [], []⟩
  return decide (res.1 = b)

/-- Single-slot word-level commitment-hiding reduction certifying `ihatUnlinkHideDist`,
instantiated directly from `Commitment.slotHidingReductionWord`. -/
noncomputable def ihatUnlinkHideDistWord (cfg : WordIhatConfig) (Q : ℕ → ℕ)
    (k : ℕ) (Control : Type) (machine : Turing.MultiTapePTM k Bool Control Unit) (c d : ℕ) :
    Encryption.WordAdversary :=
  Commitment.slotHidingReductionWord (ihatWordCommit cfg.com) Q k Control machine c d

/-- Uniform strict-PPT certificate for `ihatUnlinkHideDistWord`. -/
theorem isPPT_ihatUnlinkHideDistWord (cfg : WordIhatConfig)
    {Q : ℕ → ℕ} (hQ : ComputableInPolyTime Q encUnary encUnary)
    (k : ℕ) (Control : Type) [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Unit) (c d : ℕ) :
    (ihatUnlinkHideDistWord cfg Q k Control machine c d).IsPPT :=
  Commitment.isPPT_slotHidingReductionWord (isPPTOn_ihatWordCommit cfg.com) hQ k Control
    machine c d

/-- `ihatUnlinkHideProgWord` preserves any query budget `Q` on `A n key.2`. -/
theorem isQueryBounded_ihatUnlinkHideProgWord (cfg : WordIhatConfig) (comBound : ℕ → ℕ → ℕ)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)) (A : WordIhatUnlinkAdversary)
    {n Q : ℕ} {key : ℕ × List Bool} (hQ : (A n key.2).IsQueryBounded Q) :
    (ihatUnlinkHideProgWord cfg comBound dummyMsg A n
      (cfg.com.toCommitmentScheme.encodeKey key)).IsQueryBounded Q := by
  simp only [ihatUnlinkHideProgWord, Unlinkability.WordOpeningCommitment.toCommitmentScheme,
    (Decoder.pair Decoder.unary Decoder.bits).decode_enc]
  have h0b : (ProbOracleComp.sample (ProbComp.uniform Bool) :
      FunctionOracleComp Unit Bool).IsQueryBounded 0 :=
    ProbOracleComp.IsQueryBounded.sample (ProbComp.uniform Bool)
  rw [← Nat.zero_add Q]
  refine h0b.bind fun b => ?_
  have hstep : ∀ req st,
      (ihatUnlinkHideHandlerWord cfg comBound dummyMsg n key.2 b req st).IsQueryBounded 1 := by
    intro req st
    rw [ihatUnlinkHideHandlerWord, ihatUnlinkSimStepWord]
    refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    cases ihatUnlinkQueryDecoder.decode req.2 with
    | issueStart pk ctxIss =>
      simp only [ihatUnlinkSimStep]
      have hsk0 : (ProbOracleComp.sample (cfg.nfKeyGen n) :
          FunctionOracleComp Unit (List Bool)).IsQueryBounded 0 :=
        ProbOracleComp.IsQueryBounded.sample (cfg.nfKeyGen n)
      rw [← Nat.zero_add 1]
      refine hsk0.bind fun nfKey => ?_
      let cap := comBound n (key.2.length +
        max (encIhatComMsg ⟨nfKey, ctxIss⟩).length (encIhatComMsg (dummyMsg n)).length)
      have hq1 : ((0, ·) <$> (List.take cap <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), encProd encBits encBits (encIhatComMsg ⟨nfKey, ctxIss⟩,
              encIhatComMsg (dummyMsg n))))).IsQueryBounded 1 :=
        (OracleComp.isCostBounded_map_iff _ _ _).mpr
          ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
      have hbound := hq1.bind (m := 0) fun c => by
        have hiss0 : (ProbOracleComp.sample
            (spec := fun _ : Unit × List Bool => List Bool)
            (cfg.issueSys.simulate n key.2 (encIhatIssueStmt ⟨ctxIss, c.2⟩))).IsQueryBounded 0 :=
          ProbOracleComp.IsQueryBounded.sample _
        rw [← Nat.zero_add 0]
        exact hiss0.bind fun pf => OracleComp.IsCostBounded.pure
          (((st.pending.length, (⟨c.2, pf⟩ : IhatIssueRequest (List Bool) (List Bool))),
            { st with
              pending := st.pending ++
                [some (⟨c.1, pk, ctxIss, nfKey, c.2⟩ :
                  IhatUnlinkSimPending wordIhatCarriers)] }) :
            (ℕ × IhatIssueRequest (List Bool) (List Bool)) ×
              IhatUnlinkSimState wordIhatCarriers) 0
      simpa only [Nat.add_zero] using hbound
    | issueFinish pid resp =>
      simp only [ihatUnlinkSimStep]
      cases st.pending[pid]? with
      | none => exact OracleComp.IsCostBounded.pure _ 1
      | some o => cases o with
        | none => exact OracleComp.IsCostBounded.pure _ 1
        | some pend =>
          dsimp only; split <;> exact OracleComp.IsCostBounded.pure _ 1
    | redeem tid anchors ctxRed chal showIndex maxShows =>
      simp only [ihatUnlinkSimStep]
      cases st.tokens[tid]? with
      | none => exact OracleComp.IsCostBounded.pure _ 1
      | some ht =>
        dsimp only; split
        · exact OracleComp.IsCostBounded.pure _ 1
        · split
          · exact OracleComp.IsCostBounded.pure _ 1
          · cases List.findLastMatchIdx? _ anchors with
            | none => exact OracleComp.IsCostBounded.pure _ 1
            | some idx =>
              simp only [pure_bind]
              refine (((OracleComp.isCostBounded_map_iff _ _ _).mpr
                (ProbOracleComp.IsQueryBounded.sample _)).bind (m := 0) fun pf? => ?_).mono
                (Nat.zero_le 1)
              cases pf? <;> exact OracleComp.IsCostBounded.pure _ 0
    | challenge tid0 tid1 anchors ctxRed chal showIndex0 showIndex1 maxShows =>
      simp only [ihatUnlinkSimStep]
      cases st.tokens[tid0]? with
      | none => exact OracleComp.IsCostBounded.pure _ 1
      | some ht0 => cases st.tokens[tid1]? with
        | none => exact OracleComp.IsCostBounded.pure _ 1
        | some ht1 =>
          dsimp only; split
          · exact OracleComp.IsCostBounded.pure _ 1
          · split
            · exact OracleComp.IsCostBounded.pure _ 1
            · cases List.findLastMatchIdx? _ anchors with
              | none => exact OracleComp.IsCostBounded.pure _ 1
              | some idx =>
                simp only [pure_bind]
                refine (((OracleComp.isCostBounded_map_iff _ _ _).mpr
                  (ProbOracleComp.IsQueryBounded.sample _)).bind (m := 0) fun pf? => ?_).mono
                  (Nat.zero_le 1)
                cases pf? <;> exact OracleComp.IsCostBounded.pure _ 0
  have hinterp := ProbOracleComp.IsCostBounded.run_interpret hstep hQ ⟨[], [], [], []⟩
  refine (hinterp.bind (m := 0) fun x =>
    show ProbOracleComp.IsQueryBounded (pure (decide (x.1 = b))) 0 from .pure _ 0).mono
    (by omega)

private theorem isOraclePPTOn_ihatUnlinkHideHandlerWord (cfg : WordIhatConfig)
    {comBound : ℕ → ℕ → ℕ}
    (hcom : ComputableInPolyTime (fun p : ℕ × ℕ => comBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)}
    (hdummy : ComputableInPolyTime dummyMsg encUnary encIhatComMsg) :
    IsOraclePPTOn
      (encHandlerCall (encProd (encProd encUnary encBits) encBool) encUnit encIhatUnlinkSimState)
      (encProd encBits encIhatUnlinkSimState)
      (fun ⟨⟨⟨n, ck⟩, b⟩, req, st⟩ =>
        ihatUnlinkHideHandlerWord cfg comBound dummyMsg n ck b req st) := by
  let encC := encProd (encProd encUnary encBits) encBool
  have hdoCommit :
      IsOraclePPTOn (encProd encC encIhatComMsg) (encProd encNat encBits)
        (fun p : ((ℕ × List Bool) × Bool) × IhatComMsg (List Bool) (List Bool) =>
          let m0 := encIhatComMsg p.2
          let m1 := encIhatComMsg (dummyMsg p.1.1.1)
          let cap := comBound p.1.1.1 (p.1.1.2.length + max m0.length m1.length)
          (0, ·) <$> (List.take cap <$>
            ProbOracleComp.query ((), encProd encBits encBits (m0, m1)))) := by
    let encIn := encProd encC encIhatComMsg
    have hm0 : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × Bool) × IhatComMsg (List Bool) (List Bool) =>
          encIhatComMsg p.2) encIn encBits :=
      (ComputableInPolyTime.snd encC encIhatComMsg).encoding_comp
    have hm1 : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × Bool) × IhatComMsg (List Bool) (List Bool) =>
          encIhatComMsg (dummyMsg p.1.1.1)) encIn encBits :=
      (hdummy.comp (by realize_ppt : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × Bool) × IhatComMsg (List Bool) (List Bool) => p.1.1.1)
        encIn encUnary)).encoding_comp
    have hq : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × Bool) × IhatComMsg (List Bool) (List Bool) =>
          encProd encBits encBits (encIhatComMsg p.2, encIhatComMsg (dummyMsg p.1.1.1)))
        encIn encBits := (hm0.prod hm1).encoding_comp
    have hcap : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × Bool) × IhatComMsg (List Bool) (List Bool) =>
          comBound p.1.1.1 (p.1.1.2.length +
            max (encIhatComMsg p.2).length (encIhatComMsg (dummyMsg p.1.1.1)).length))
        encIn encUnary := by
      have hn : ComputableInPolyTime
          (fun p : ((ℕ × List Bool) × Bool) × IhatComMsg (List Bool) (List Bool) => p.1.1.1)
          encIn encUnary := by realize_ppt
      have hckL : ComputableInPolyTime
          (fun p : ((ℕ × List Bool) × Bool) × IhatComMsg (List Bool) (List Bool) => p.1.1.2.length)
          encIn encUnary := by realize_ppt
      have hm0L := ComputableInPolyTime.length_bits_comp hm0
      have hm1L := ComputableInPolyTime.length_bits_comp hm1
      exact hcom.comp (hn.prod (hckL.unary_add' (hm0L.unary_max' hm1L)))
    exact (IsOraclePPTOn.query_take () hq hcap).map
      ((ComputableInPolyTime.const 0).prod (ComputableInPolyTime.id' (encIn := encBits)))
  have hsk : IsOraclePPTOn (Operation := Unit) encC encBits
      (fun c => ProbOracleComp.sample (cfg.nfKeyGen c.1.1)) :=
    (by realize_ppt : IsPPTOn encC encBits (fun c => cfg.nfKeyGen c.1.1)).isOraclePPTOn
  have hdi : IsOraclePPTOn (Operation := Unit) (encProd encC (encProd encNat encIhatIssueStmt))
      encBits
      (fun p => ProbOracleComp.sample
        (cfg.issueSys.simulate p.1.1.1 p.1.1.2 (encIhatIssueStmt p.2.2))) :=
    (by realize_ppt : IsPPTOn (encProd encC (encProd encNat encIhatIssueStmt)) encBits
      (fun p => cfg.issueSys.simulate p.1.1.1 p.1.1.2 (encIhatIssueStmt p.2.2))).isOraclePPTOn
  have hdd : IsOraclePPTOn (Operation := Unit)
      (encProd encC (encProd encNat (encProd encBits encIhatDeriveArg))) encBits
      (fun p => pure (cfg.deriveNf p.1.1.1 p.2.2.1 p.2.2.2.ctxRed p.2.2.2.showIndex)) :=
    (by realize_ppt : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × Bool) × ℕ × List Bool × IhatDeriveArg (List Bool) =>
        cfg.deriveNf p.1.1.1 p.2.2.1 p.2.2.2.ctxRed p.2.2.2.showIndex)
      (encProd encC (encProd encNat (encProd encBits encIhatDeriveArg))) encBits).isOraclePPTOn
  have hdr : IsOraclePPTOn (Operation := Unit)
      (encProd encC (encProd encNat (encProd encIhatRedeemStmt encIhatRedeemAux)))
      (encSilentOption encBits)
      (fun p => some <$> ProbOracleComp.sample
        (cfg.redeemSys.simulate p.1.1.1 p.1.1.2 (encIhatRedeemStmt p.2.2.1))) :=
    ((by realize_ppt : IsPPTOn
        (encProd encC (encProd encNat (encProd encIhatRedeemStmt encIhatRedeemAux))) encBits
        (fun p => cfg.redeemSys.simulate p.1.1.1 p.1.1.2
          (encIhatRedeemStmt p.2.2.1))).isOraclePPTOn).map
      (ComputableInPolyTime.optionSome encBits)
  exact isOraclePPTOn_ihatUnlinkSimStepWord cfg
    (n := fun c : (ℕ × List Bool) × Bool => c.1.1)
    (ck := fun c : (ℕ × List Bool) × Bool => c.1.2)
    (b := fun c : (ℕ × List Bool) × Bool => c.2)
    (sampleKey := fun c => ProbOracleComp.sample (cfg.nfKeyGen c.1.1))
    (doCommit := fun c m =>
      let m0 := encIhatComMsg m
      let m1 := encIhatComMsg (dummyMsg c.1.1)
      let cap := comBound c.1.1 (c.1.2.length + max m0.length m1.length)
      (0, ·) <$> (List.take cap <$> ProbOracleComp.query ((), encProd encBits encBits (m0, m1))))
    (doIssueProve := fun c _ s =>
      ProbOracleComp.sample (cfg.issueSys.simulate c.1.1 c.1.2 (encIhatIssueStmt s)))
    (doDerive := fun c _ k arg => pure (cfg.deriveNf c.1.1 k arg.ctxRed arg.showIndex))
    (doRedeemProve := fun c _ s _ =>
      some <$> ProbOracleComp.sample (cfg.redeemSys.simulate c.1.1 c.1.2 (encIhatRedeemStmt s)))
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    hsk hdoCommit hdi hdd hdr

/-- Uniform strict oracle-PPT certificate for `ihatUnlinkHideProgWord`. -/
theorem isOraclePPT_ihatUnlinkHideProgWord (cfg : WordIhatConfig)
    {comBound : ℕ → ℕ → ℕ}
    (hcom : ComputableInPolyTime (fun p : ℕ × ℕ => comBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hcomMono : ∀ n L₁ L₂, L₁ ≤ L₂ → comBound n L₁ ≤ comBound n L₂)
    {dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)}
    (hdummy : ComputableInPolyTime dummyMsg encUnary encIhatComMsg)
    {A : WordIhatUnlinkAdversary} (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (ihatUnlinkHideProgWord cfg comBound dummyMsg A) := by
  let encP := encProd encUnary encBits
  let encC := encProd encP encBool
  obtain ⟨cq, dq, hqDec⟩ := exists_ihatUnlinkQuery_decode_bound
  obtain ⟨cnf, dnf, hnfLen⟩ := cfg.nfKeyGen_ppt.length_le
  let qCap (w : List Bool) : ℕ := cq * (w.length + 1) ^ dq
  let nfCap (n : ℕ) : ℕ := cnf * (n + 1) ^ dnf
  let comCap (c : (ℕ × List Bool) × Bool) (w : List Bool) : ℕ :=
    comBound c.1.1
      (c.1.2.length + max (2 * nfCap c.1.1 + 1 + qCap w) (encIhatComMsg (dummyMsg c.1.1)).length)
  let growth (c : (ℕ × List Bool) × Bool) (w : List Bool) : ℕ :=
    8 * qCap w + 8 * nfCap c.1.1 + 8 * 0 + 4 * comCap c w + 48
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
      have hdmL : ComputableInPolyTime
          (fun pair : ((ℕ × List Bool) × Bool) × List Bool =>
            (encIhatComMsg (dummyMsg pair.1.1.1)).length)
          (encProd encC encBits) encUnary :=
        ComputableInPolyTime.length_bits_comp (hdummy.comp hn).encoding_comp
      have harg : ComputableInPolyTime
          (fun pair : ((ℕ × List Bool) × Bool) × List Bool =>
            pair.1.1.2.length +
              max (2 * nfCap pair.1.1.1 + 1 + qCap pair.2)
                (encIhatComMsg (dummyMsg pair.1.1.1)).length)
          (encProd encC encBits) encUnary :=
        hckL.unary_add' ((by fun_prop : ComputableInPolyTime
          (fun pair : ((ℕ × List Bool) × Bool) × List Bool =>
            2 * nfCap pair.1.1.1 + 1 + qCap pair.2)
          (encProd encC encBits) encUnary).unary_max' hdmL)
      have hcc : ComputableInPolyTime
          (fun pair : ((ℕ × List Bool) × Bool) × List Bool => comCap pair.1 pair.2)
          (encProd encC encBits) encUnary := hcom.comp (hn.prod harg)
      dsimp only [growth]; fun_prop
    exact hcomp.polyBounded
  have hsim : IsOraclePPTOn encC (encProd encBool encIhatUnlinkSimState)
      (fun c => (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (ihatUnlinkHideHandlerWord cfg comBound dummyMsg c.1.1 c.1.2 c.2))
        (A c.1.1 c.1.2)).run ⟨[], [], [], []⟩) := by
    refine hA.on.run_interpret_preprocess_open_of_bounded_growth
      (input := encC) (prepare := Prod.fst) (growth := growth) (by realize_ppt)
      (isOraclePPTOn_ihatUnlinkHideHandlerWord cfg hcom hdummy)
      (ComputableInPolyTime.const (⟨[], [], [], []⟩ : IhatUnlinkSimState wordIhatCarriers))
      (fun _ _ => True) (fun _ => trivial) hgrowthPoly ?_
    intro ⟨⟨n, ck⟩, b⟩ req st _ res hres
    refine ⟨trivial, le_trans
      (ihatUnlinkSimStepWord_state_growth_of_bounded_commit cfg n ck b req st
      (nfCap := nfCap n) (cidCap := 0) (comCap := comCap ((n, ck), b) req.2) (qCap := qCap req.2)
      (hqDec req.2)
      (fun nfKey hnf => by
        rw [ProbOracleComp.support_sample] at hnf
        have h := hnfLen n nfKey hnf
        simpa only [encUnary_apply, List.length_replicate, encBits_apply] using h)
      (fun m hm cidc hcidc => ?_) hres) (by dsimp only [growth]; omega)⟩
    simp only [OracleComp.mem_supportWith_map_iff] at hcidc
    obtain ⟨raw, ⟨w, _, rfl⟩, rfl⟩ := hcidc
    refine ⟨by simp [encNat], ?_⟩
    have hmon := hcomMono n _ _
      (Nat.add_le_add_left (max_le_max_right (encIhatComMsg (dummyMsg n)).length hm) ck.length)
    exact (List.length_take_le _ _).trans hmon
  have hbit : IsOraclePPTOn (Operation := Unit) encP encBool
      (fun _ => ProbOracleComp.sample (ProbComp.uniform Bool)) :=
    (isPPTOn_uniform_bool encP).isOraclePPTOn
  have hcont : IsOraclePPTOn (Operation := Unit) encC encBool
      (fun c => do
        let res ←
          (OracleComp.interpret
            (OracleComp.sumHandler
              (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
              (ihatUnlinkHideHandlerWord cfg comBound dummyMsg c.1.1 c.1.2 c.2))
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
  have hpre : ComputableInPolyTime
      (fun p : ℕ × List Bool => (p.1, ((Decoder.pair Decoder.unary Decoder.bits).decode p.2).2))
      encP encP := by realize_ppt
  refine ((IsOraclePPTOn.bind_with (middle := encBool)
    (second := fun p b => do
      let res ←
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (ihatUnlinkHideHandlerWord cfg comBound dummyMsg p.1 p.2 b))
          (A p.1 p.2)).run ⟨[], [], [], []⟩
      return decide (res.1 = b))
    hbit hcont).preprocess hpre).of_eq fun p => ?_
  unfold ihatUnlinkHideProgWord
  dsimp only

private theorem runWith_liftBind_inl {Query σ α : Type} {spec : Query → Type}
    (O : (q : Query) → StateT σ PMF (spec q)) (m : ℕ)
    (cont : Fin (m + 1) → ProbOracleComp spec α) (s : σ) :
    ProbOracleComp.runWith O (.liftBind (.inl m) cont) s =
      (ProbComp.eval (ProbComp.unifFin m)).bind fun x =>
        ProbOracleComp.runWith O (cont x) s := by
  simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret, PFunctor.FreeM.liftM,
    StateT.run_bind, StateT.run_lift, PMF.monad_bind_eq_bind,
    PMF.bind_bind, PMF.monad_pure_eq_pure, PMF.pure_bind, ProbComp.eval_unifFin]
  rfl

private theorem runWith_liftBind_inr {Query σ α : Type} {spec : Query → Type}
    (O : (q : Query) → StateT σ PMF (spec q)) (q : Query)
    (cont : spec q → ProbOracleComp spec α) (s : σ) :
    ProbOracleComp.runWith O (.liftBind (.inr q) cont) s =
      (O q s).bind fun r => ProbOracleComp.runWith O (cont r.1) r.2 := by
  simp only [ProbOracleComp.runWith_eq_run_interpret]
  rfl

private theorem eval_run_eq_runWith_nat {Query α : Type} {spec : Query → Type}
    (O : (q : Query) → ProbComp (spec q)) (prog : ProbOracleComp spec α) :
    ∀ idx : ℕ, ProbComp.eval (prog.run O) =
      (ProbOracleComp.runWith (fun q i => (ProbComp.eval (O q)).map (·, i + 1)) prog idx).map
        Prod.fst := by
  induction prog with
  | pure a => intro idx; exact (PMF.pure_map Prod.fst (a, idx)).symm
  | liftBind q cont ih =>
    intro idx
    cases q with
    | inl m =>
      simp only [ProbOracleComp.run, OracleComp.interpret, PFunctor.FreeM.liftM, ProbComp.eval_bind,
        runWith_liftBind_inl, PMF.map_bind]
      exact congrArg _ (funext fun x => ih x idx)
    | inr q =>
      simp only [ProbOracleComp.run, OracleComp.interpret, PFunctor.FreeM.liftM, ProbComp.eval_bind,
        runWith_liftBind_inr, PMF.bind_map, PMF.map_bind, Function.comp_def]
      exact congrArg _ (funext fun r => ih r (idx + 1))

/-- Shared continuation dispatcher for `Commitment.MultiCommitCont`. -/
private def resumeMultiCommitCont {Com : Type} (cont : Commitment.MultiCommitCont Com)
    (c : Com) : ProbComp Bool :=
  match cont with
  | .done res => pure res
  | .paused resume => resume c

/-- Generic `pauseAtSlot` evaluation lemma for any `Commitment.Scheme`, matching
`MultiHidingPolyTime.eval_pauseAtSlot_eq_runWith_hybrid` for arbitrary message/key types. -/
private theorem eval_pauseAtSlot_eq_runWith_sel {K Msg Com Opening : Type}
    (T : Commitment.Scheme K Msg Com Opening) (key : K) (defaultMsg : Msg)
    (prog : ProbOracleComp (fun _ : MessagePair Msg => Com) Bool) (b : Bool) :
    ∀ (idx slot : ℕ), idx ≤ slot →
      (ProbComp.eval (Commitment.pauseAtSlot T key defaultMsg prog (slot - idx))).bind
        (fun x => (ProbComp.eval (T.commitment key (x.1.select b))).bind fun c =>
          ProbComp.eval (resumeMultiCommitCont x.2 c)) =
      (ProbOracleComp.runWith
        (fun (p : MessagePair Msg) (i : ℕ) =>
          (ProbComp.eval (T.commitment key
            (if i < (if b then slot + 1 else slot) then p.msg₁ else p.msg₀))).map (·, i + 1))
        prog idx).map Prod.fst := by
  induction prog with
  | pure res =>
    intro idx slot _
    simp only [Commitment.pauseAtSlot, resumeMultiCommitCont, pmf_norm, PMF.bind_const]
    exact (PMF.pure_map Prod.fst (res, idx)).symm
  | liftBind q cont ih =>
    intro idx slot hle
    cases q with
    | inl m =>
      simp only [Commitment.pauseAtSlot, ProbComp.eval_bind,
        runWith_liftBind_inl, PMF.map_bind, PMF.bind_bind]
      exact congrArg _ (funext fun x => ih x idx slot hle)
    | inr p =>
      by_cases hlt : idx < slot
      · have hsub : slot - idx = (slot - (idx + 1)) + 1 := by omega
        have hcut : idx < (if b then slot + 1 else slot) := by
          cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
        simp only [hsub, Commitment.pauseAtSlot, ProbComp.eval_bind,
          runWith_liftBind_inr, hcut, ↓reduceIte, PMF.bind_map, PMF.map_bind,
          PMF.bind_bind, Function.comp_def]
        exact congrArg _ (funext fun c => ih c (idx + 1) slot (by omega))
      · have heq : idx = slot := by omega
        subst heq
        have hsel : (if idx < (if b then idx + 1 else idx) then p.msg₁ else p.msg₀) =
            p.select b := by cases b <;> simp
        simp only [Nat.sub_self, Commitment.pauseAtSlot, resumeMultiCommitCont, ProbComp.eval_pure,
          PMF.pure_bind, runWith_liftBind_inr, hsel, PMF.bind_map, PMF.map_bind,
          Function.comp_def]
        refine congrArg _ (funext fun c => ?_)
        have htail : ∀ (q' : ProbOracleComp (fun _ : MessagePair Msg => Com) Bool)
            (j : ℕ), idx < j →
            ProbComp.eval (ProbOracleComp.run q' fun r => T.commitment key r.msg₀) =
              (ProbOracleComp.runWith
                (fun (r : MessagePair Msg) (i : ℕ) =>
                  (ProbComp.eval (T.commitment key
                    (if i < (if b then idx + 1 else idx) then r.msg₁ else r.msg₀))).map
                    (·, i + 1)) q' j).map Prod.fst := by
          intro q'
          induction q' with
          | pure r =>
            intro j _
            exact (PMF.pure_map Prod.fst (r, j)).symm
          | liftBind qq cc ihq =>
            intro j hj
            cases qq with
            | inl m =>
              simp only [ProbOracleComp.run, OracleComp.interpret, PFunctor.FreeM.liftM,
                ProbComp.eval_bind, runWith_liftBind_inl, PMF.map_bind]
              exact congrArg _ (funext fun x => ihq x j hj)
            | inr r =>
              have hnc : ¬ j < (if b then idx + 1 else idx) := by
                cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
              simp only [ProbOracleComp.run, OracleComp.interpret, PFunctor.FreeM.liftM,
                ProbComp.eval_bind, runWith_liftBind_inr, hnc,
                ↓reduceIte, PMF.bind_map, PMF.map_bind, Function.comp_def]
              exact congrArg _ (funext fun z => ihq z (j + 1) (by omega))
        exact htail (cont c) (idx + 1) (Nat.lt_succ_self idx)

/-- Unified `sel`-indexed hybrid simulation bridging `ihatUnlinkHideProgWord` and
`ihatUnlinkHideProg` at fixed `(n, ck)` for any slot selector `sel : ℕ → Bool`. -/
private theorem eval_ihatUnlinkHideProgWord_sel_eq
    (cfg : WordIhatConfig) (nfLen : ℕ → ℕ) (comBound : ℕ → ℕ → ℕ)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)) (A : WordIhatUnlinkAdversary)
    (n : ℕ) (ck : List Bool) (sel : ℕ → Bool)
    (hlen : ∀ k ctx idx, (cfg.deriveNf n k ctx idx).length = nfLen n)
    (hcomMono : ∀ L₁ L₂, L₁ ≤ L₂ → comBound n L₁ ≤ comBound n L₂)
    (hcomB : ∀ m r, r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
      (cfg.com.eval n ck m r).length ≤ comBound n (ck.length + m.length)) :
    (ProbOracleComp.runWith
        (fun (req : Unit × List Bool) (i : ℕ) =>
          (ProbComp.eval (cfg.com.openSample n)).map fun r =>
            (cfg.com.eval n ck
              (if sel i then Cslib.Encoding.dropDelimited req.2
               else Cslib.Encoding.undelimit req.2) r, i + 1))
        (ihatUnlinkHideProgWord cfg comBound dummyMsg A n
          (cfg.com.toCommitmentScheme.encodeKey (n, ck))) 0).map Prod.fst =
      (ProbOracleComp.runWith
        (fun (p : MessagePair (IhatComMsg (List Bool) (List Bool))) (i : ℕ) =>
          (ProbComp.eval (cfg.com.openSample n)).map fun r =>
            (cfg.com.eval n ck (encIhatComMsg (if sel i then p.msg₁ else p.msg₀)) r, i + 1))
        (ihatUnlinkHideProg (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n)
          (A.toFixedNfTyped nfLen n ck)) 0).map Prod.fst := by
  have hL :
      (ProbOracleComp.runWith
        (fun (req : Unit × List Bool) (i : ℕ) =>
          (ProbComp.eval (cfg.com.openSample n)).map fun r =>
            (cfg.com.eval n ck
              (if sel i then Cslib.Encoding.dropDelimited req.2
               else Cslib.Encoding.undelimit req.2) r, i + 1))
        (ihatUnlinkHideProgWord cfg comBound dummyMsg A n
          (cfg.com.toCommitmentScheme.encodeKey (n, ck))) 0).map Prod.fst =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbOracleComp.runWith
          (fun req st =>
            (ProbOracleComp.runWith
              (fun (cq : Unit × List Bool) (i : ℕ) =>
                (ProbComp.eval (cfg.com.openSample n)).map fun r =>
                  (cfg.com.eval n ck
                    (if sel i then Cslib.Encoding.dropDelimited cq.2
                     else Cslib.Encoding.undelimit cq.2) r, i + 1))
              (ihatUnlinkHideHandlerWord cfg comBound dummyMsg n ck b req st.1) st.2).map
              fun ⟨⟨r, s'⟩, i'⟩ => (r, (s', i')))
          (A n ck) (⟨[], [], [], []⟩, 0)).map fun x => decide (x.1 = b) := by
    simp only [ihatUnlinkHideProgWord, Unlinkability.WordOpeningCommitment.toCommitmentScheme,
      (Decoder.pair Decoder.unary Decoder.bits).decode_enc, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, ProbComp.eval_uniform,
      ProbOracleComp.runWith_run_interpret]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, StateT.run, Function.comp_def]
  have hR :
      (ProbOracleComp.runWith
        (fun (p : MessagePair (IhatComMsg (List Bool) (List Bool))) (i : ℕ) =>
          (ProbComp.eval (cfg.com.openSample n)).map fun r =>
            (cfg.com.eval n ck (encIhatComMsg (if sel i then p.msg₁ else p.msg₀)) r, i + 1))
        (ihatUnlinkHideProg (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n)
          (A.toFixedNfTyped nfLen n ck)) 0).map Prod.fst =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (ProbOracleComp.runWith
          (fun req st =>
            let q := ihatUnlinkQueryToFixedNf (nfLen n) (ihatUnlinkQueryDecoder.decode req.2)
            (ProbOracleComp.runWith
              (fun (p : MessagePair (IhatComMsg (List Bool) (List Bool))) (i : ℕ) =>
                (ProbComp.eval (cfg.com.openSample n)).map fun r =>
                  (cfg.com.eval n ck (encIhatComMsg (if sel i then p.msg₁ else p.msg₀)) r, i + 1))
              (ihatUnlinkSimStep (cfg.toFixedNfTyped nfLen n ck) b
                (ProbOracleComp.sample (cfg.nfKeyGen n))
                (fun m => (0, ·) <$> ProbOracleComp.query ⟨m, dummyMsg n⟩)
                (fun _ s => ProbOracleComp.sample
                  ((cfg.toFixedNfTyped nfLen n ck).mint.issueProof.simProve s))
                (fun _ k arg => pure ((cfg.toFixedNfTyped nfLen n ck).deriveEval k arg))
                (fun _ s _ => some <$> ProbOracleComp.sample
                  ((cfg.toFixedNfTyped nfLen n ck).redeemSys.simProve s))
                q st.1) st.2).map
              fun ⟨⟨r, s'⟩, i'⟩ => (encIhatUnlinkFixedNfReplyFor (nfLen n) q r, (s', i')))
          (A n ck) (⟨[], [], [], []⟩, 0)).map fun x => decide (x.1 = b) := by
    let oExt := fun (p : MessagePair (IhatComMsg (List Bool) (List Bool))) (i : ℕ) =>
      (ProbComp.eval (cfg.com.openSample n)).map fun r =>
        (cfg.com.eval n ck (encIhatComMsg (if sel i then p.msg₁ else p.msg₀)) r, i + 1)
    let oStep (b : Bool) := fun (req : Unit × List Bool)
        (st : IhatUnlinkSimState (wordIhatCarriersOf (BitString (nfLen n))) × ℕ) =>
      let q := ihatUnlinkQueryToFixedNf (nfLen n) (ihatUnlinkQueryDecoder.decode req.2)
      (ProbOracleComp.runWith oExt
        (ihatUnlinkSimStep (cfg.toFixedNfTyped nfLen n ck) b
          (ProbOracleComp.sample (cfg.nfKeyGen n))
          (fun m => (0, ·) <$> ProbOracleComp.query ⟨m, dummyMsg n⟩)
          (fun _ s => ProbOracleComp.sample
            ((cfg.toFixedNfTyped nfLen n ck).mint.issueProof.simProve s))
          (fun _ k arg => pure ((cfg.toFixedNfTyped nfLen n ck).deriveEval k arg))
          (fun _ s _ => some <$> ProbOracleComp.sample
            ((cfg.toFixedNfTyped nfLen n ck).redeemSys.simProve s))
          q st.1) st.2).map
        fun ⟨⟨r, s'⟩, i'⟩ => (encIhatUnlinkFixedNfReplyFor (nfLen n) q r, (s', i'))
    have hInner (b : Bool) :
        (ProbOracleComp.runWith oExt
          ((ProbOracleComp.simulateState
            (ihatUnlinkSimStep (cfg.toFixedNfTyped nfLen n ck) b
              (ProbOracleComp.sample (cfg.toFixedNfTyped nfLen n ck).nfKeyGen)
              (fun m => (0, ·) <$> ProbOracleComp.query ⟨m, dummyMsg n⟩)
              (fun _ s => ProbOracleComp.sample
                ((cfg.toFixedNfTyped nfLen n ck).mint.issueProof.simProve s))
              (fun _ k arg => pure ((cfg.toFixedNfTyped nfLen n ck).deriveEval k arg))
              (fun _ s _ => some <$> ProbOracleComp.sample
                ((cfg.toFixedNfTyped nfLen n ck).redeemSys.simProve s)))
            (A.toFixedNfTyped nfLen n ck)).run ⟨[], [], [], []⟩) 0).map (fun x => x.1.1) =
        (ProbOracleComp.runWith (oStep b) (A n ck) (⟨[], [], [], []⟩, 0)).map Prod.fst := by
      rw [ProbOracleComp.simulateState, ProbOracleComp.runWith_run_interpret,
        WordIhatUnlinkAdversary.toFixedNfTyped, ProbOracleComp.runWith_simulate]
      have hO :
          (fun req : Unit × List Bool =>
            ProbOracleComp.runWith
              (fun q state =>
                (ProbOracleComp.runWith oExt
                  (StateT.run (ihatUnlinkSimStep (cfg.toFixedNfTyped nfLen n ck) b
                    (ProbOracleComp.sample (cfg.toFixedNfTyped nfLen n ck).nfKeyGen)
                    (fun m => (0, ·) <$>
                      ProbOracleComp.query
                        (spec := fun _ : MessagePair (IhatComMsg (List Bool) (List Bool)) =>
                          List Bool) ⟨m, dummyMsg n⟩)
                    (fun _ s => ProbOracleComp.sample
                      ((cfg.toFixedNfTyped nfLen n ck).mint.issueProof.simProve s))
                    (fun _ k arg => pure ((cfg.toFixedNfTyped nfLen n ck).deriveEval k arg))
                    (fun _ s _ => some <$> ProbOracleComp.sample
                      ((cfg.toFixedNfTyped nfLen n ck).redeemSys.simProve s))
                    q) state.1) state.2).map
                  fun x => (x.1.1, x.1.2, x.2))
              (encIhatUnlinkFixedNfReplyFor (nfLen n)
                (ihatUnlinkQueryToFixedNf (nfLen n) (ihatUnlinkQueryDecoder.decode req.2)) <$>
                ProbOracleComp.query
                  (ihatUnlinkQueryToFixedNf (nfLen n) (ihatUnlinkQueryDecoder.decode req.2)))) =
          oStep b := by
        funext req st
        simp only [oStep, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, StateT.run,
          PMF.map_comp, Prod.map_apply, id_eq, Function.comp_def, WordIhatConfig.toFixedNfTyped]
      rw [hO, PMF.map_comp]
      rfl
    have hdec (a b : Bool) : (a == b) = decide (a = b) := by cases a <;> cases b <;> rfl
    have hcf := IhatUnlink.eval_coinFlip_eq_bitGame fun b =>
      (ProbOracleComp.runWith (oStep b) (A n ck) (⟨[], [], [], []⟩, 0)).map Prod.fst
    refine Eq.trans ?_ (hcf.trans (by
      simp only [IhatUnlink.bitGame, hdec, oStep, oExt, PMF.map_comp, Function.comp_def]))
    simp only [ihatUnlinkHideProg, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def]
    refine congrArg _ (funext fun coin => ?_)
    have hI := congrArg (PMF.map fun guess => decide (guess = decide (coin.val = 1)))
      (hInner (decide (coin.val = 1)))
    dsimp only [oExt] at hI
    simpa only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using hI
  rw [hL, hR]
  refine congrArg _ (funext fun b => ?_)
  let rep : IhatUnlinkSimState wordIhatCarriers × ℕ →
      IhatUnlinkSimState (wordIhatCarriersOf (BitString (nfLen n))) × ℕ :=
    fun st => (ihatSimStateToFixedNf (nfLen n) st.1, st.2)
  have hmap := congrArg (PMF.map fun guess => decide (guess = b))
    (ProbOracleComp.runWith_map_fst_of_invariant
      (fun req st =>
        (ProbOracleComp.runWith
          (fun (cq : Unit × List Bool) (i : ℕ) =>
            (ProbComp.eval (cfg.com.openSample n)).map fun r =>
              (cfg.com.eval n ck
                (if sel i then Cslib.Encoding.dropDelimited cq.2
                 else Cslib.Encoding.undelimit cq.2) r, i + 1))
          (ihatUnlinkHideHandlerWord cfg comBound dummyMsg n ck b req st.1) st.2).map
          fun ⟨⟨r, s'⟩, i'⟩ => (r, (s', i')))
      (fun req st =>
        let q := ihatUnlinkQueryToFixedNf (nfLen n) (ihatUnlinkQueryDecoder.decode req.2)
        (ProbOracleComp.runWith
          (fun (p : MessagePair (IhatComMsg (List Bool) (List Bool))) (i : ℕ) =>
            (ProbComp.eval (cfg.com.openSample n)).map fun r =>
              (cfg.com.eval n ck (encIhatComMsg (if sel i then p.msg₁ else p.msg₀)) r, i + 1))
          (ihatUnlinkSimStep (cfg.toFixedNfTyped nfLen n ck) b
            (ProbOracleComp.sample (cfg.nfKeyGen n))
            (fun m => (0, ·) <$> ProbOracleComp.query ⟨m, dummyMsg n⟩)
            (fun _ s => ProbOracleComp.sample
              ((cfg.toFixedNfTyped nfLen n ck).mint.issueProof.simProve s))
            (fun _ k arg => pure ((cfg.toFixedNfTyped nfLen n ck).deriveEval k arg))
            (fun _ s _ => some <$> ProbOracleComp.sample
              ((cfg.toFixedNfTyped nfLen n ck).redeemSys.simProve s))
            q st.1) st.2).map
          fun ⟨⟨r, s'⟩, i'⟩ => (encIhatUnlinkFixedNfReplyFor (nfLen n) q r, (s', i')))
      rep (fun _ => True) (fun _ _ _ _ _ _ => trivial)
      (fun req ⟨s, idx⟩ _ => by
        dsimp only [ihatUnlinkHideHandlerWord, ihatUnlinkSimStepWord]
        cases hq : ihatUnlinkQueryDecoder.decode req.2 with
        | issueStart pk ctxIss =>
          simp only [ihatUnlinkQueryToFixedNf, ihatUnlinkSimStep, encIhatUnlinkReplyFor,
            encIhatUnlinkFixedNfReplyFor, ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_sample, ProbOracleComp.runWith_query,
            ProbOracleComp.runWith_pure, WordIhatConfig.toFixedNfTyped,
            WordPresentationSystem.toPresentationSystem, encProd_apply, encBits_apply,
            Cslib.Encoding.undelimit_delimit_append, Cslib.Encoding.dropDelimited_delimit_append,
            PMF.map_bind, PMF.bind_map, PMF.pure_map, PMF.map_comp,
            Function.comp_def, Prod.map_apply, id_eq, rep, ihatSimStateToFixedNf, List.map_append,
            List.map_singleton, List.length_map, Option.map_some]
          refine congrArg _ (funext fun nfKey =>
            Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_)
          have hselMsg :
              (if sel idx then encIhatComMsg (dummyMsg n) else encIhatComMsg ⟨nfKey, ctxIss⟩) =
              encIhatComMsg (if sel idx then dummyMsg n else ⟨nfKey, ctxIss⟩) := by
            cases sel idx <;> rfl
          have hmax : (if sel idx then encIhatComMsg (dummyMsg n)
                else encIhatComMsg ⟨nfKey, ctxIss⟩).length ≤
              max (encIhatComMsg ⟨nfKey, ctxIss⟩).length (encIhatComMsg (dummyMsg n)).length := by
            cases sel idx
            · exact Nat.le_max_left _ _
            · exact Nat.le_max_right _ _
          have htake : List.take
              (comBound n (ck.length +
                max (encIhatComMsg ⟨nfKey, ctxIss⟩).length (encIhatComMsg (dummyMsg n)).length))
              (cfg.com.eval n ck
                (if sel idx then encIhatComMsg (dummyMsg n) else encIhatComMsg ⟨nfKey, ctxIss⟩) r) =
              cfg.com.eval n ck
                (if sel idx then encIhatComMsg (dummyMsg n) else encIhatComMsg ⟨nfKey, ctxIss⟩) r :=
            List.take_of_length_le ((hcomB _ r hr).trans
              (hcomMono _ _ (Nat.add_le_add_left hmax ck.length)))
          rw [htake, hselMsg]
        | issueFinish pid resp =>
          simp only [ihatUnlinkQueryToFixedNf, ihatUnlinkSimStep, encIhatUnlinkReplyFor,
            encIhatUnlinkFixedNfReplyFor, rep, ihatSimStateToFixedNf, List.getElem?_map,
            WordIhatConfig.toTyped, WordIhatConfig.toFixedNfTyped, WordSignatureScheme.toScheme]
          cases s.pending[pid]? with
          | none =>
            simp only [Option.map_none, ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
              Prod.map_apply, id_eq, pmf_norm]
          | some o => cases o with
            | none =>
              simp only [Option.map_some, Option.map_none, ProbOracleComp.runWith_map,
                ProbOracleComp.runWith_pure, Prod.map_apply, id_eq, pmf_norm]
            | some pend =>
              simp only [Option.map_some]
              by_cases hv : cfg.sig.verify pend.pk (cfg.tag n ck pend.c pend.ctxIss) resp = true
              · simp only [hv, ↓reduceIte, ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
                  Prod.map_apply, id_eq, pmf_norm, List.length_map, List.map_set, List.map_append,
                  List.map_singleton, Option.map_none]
              · simp only [Bool.not_eq_true] at hv
                simp only [hv, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_map,
                  ProbOracleComp.runWith_pure, Prod.map_apply, id_eq, pmf_norm, List.map_set,
                  Option.map_none]
        | redeem tid anchors ctxRed chal showIndex maxShows =>
          simp only [ihatUnlinkQueryToFixedNf, ihatUnlinkSimStep, encIhatUnlinkReplyFor,
            encIhatUnlinkFixedNfReplyFor, rep, ihatSimStateToFixedNf, List.getElem?_map,
            IhatConfig.withinCaps, WordIhatConfig.toTyped, WordIhatConfig.toFixedNfTyped,
            WordSignatureScheme.toScheme, WordPresentationSystem.toPresentationSystem]
          cases s.tokens[tid]? with
          | none =>
            simp only [Option.map_none, ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
              Prod.map_apply, id_eq, pmf_norm]
          | some ht =>
            simp only [Option.map_some, ihatSimStateToFixedNf_collides]
            by_cases hcol : IHAT.collidesWithChallenge s.chalQueries tid ctxRed showIndex = true
            · simp only [hcol, ↓reduceIte, ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
                Prod.map_apply, id_eq, Option.map_none, pmf_norm]
            · simp only [Bool.not_eq_true] at hcol
              simp only [hcol, Bool.false_eq_true, ↓reduceIte]
              by_cases hok : (IHAT.validAnchorSet anchors &&
                  (withinCap (cfg.maxShowsCap n) maxShows &&
                    withinCap (cfg.maxAnchorsCap n) anchors.length) &&
                  decide (showIndex < maxShows)) = true
              · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                cases List.findLastMatchIdx? (fun pk =>
                    cfg.sig.verify pk (cfg.tag n ck ht.c ht.ctxIss) ht.sig) anchors with
                | none =>
                  simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
                    Prod.map_apply, id_eq, Option.map_none, pmf_norm]
                | some idx' =>
                  have hnfL := hlen ht.nfKey ctxRed showIndex
                  simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
                    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
                    IhatConfig.deriveEval, IhatRedeemStmt.ofParams, BitString.ofFn_ofList hnfL,
                    Option.map_some, List.map_cons, Prod.map_apply, id_eq, pmf_norm]
              · simp only [Bool.not_eq_true] at hok
                simp only [hok, Bool.not_false, ↓reduceIte, ProbOracleComp.runWith_map,
                  ProbOracleComp.runWith_pure, Prod.map_apply, id_eq, Option.map_none, pmf_norm]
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
          cases s.tokens[tid0]? with
          | none =>
            simp only [Option.map_none, ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
              Prod.map_apply, id_eq, pmf_norm]
          | some ht0 =>
            rw [htok1]
            cases s.tokens[tid1]? with
            | none =>
              simp only [Option.map_some, Option.map_none, ProbOracleComp.runWith_map,
                ProbOracleComp.runWith_pure, Prod.map_apply, id_eq, pmf_norm]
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
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                    WordIhatConfig.toTyped, WordIhatConfig.toFixedNfTyped,
                    WordSignatureScheme.toScheme, WordPresentationSystem.toPresentationSystem]
                  have htokIf :
                      (if b then
                          (IhatSimToken.mk ht1.cid ht1.pk ht1.ctxIss ht1.nfKey ht1.c ht1.sig :
                            IhatSimToken (wordIhatCarriersOf (BitString (nfLen n))))
                        else IhatSimToken.mk ht0.cid ht0.pk ht0.ctxIss ht0.nfKey ht0.c ht0.sig) =
                      IhatSimToken.mk (C := wordIhatCarriersOf (BitString (nfLen n)))
                        (if b then ht1 else ht0).cid (if b then ht1 else ht0).pk
                        (if b then ht1 else ht0).ctxIss (if b then ht1 else ht0).nfKey
                        (if b then ht1 else ht0).c (if b then ht1 else ht0).sig := by
                    cases b <;> rfl
                  rw [htokIf]
                  cases List.findLastMatchIdx? (fun pk =>
                      cfg.sig.verify pk (cfg.tag n ck (if b then ht1 else ht0).c
                        (if b then ht1 else ht0).ctxIss) (if b then ht1 else ht0).sig) anchors with
                  | none =>
                    simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
                      Prod.map_apply, id_eq, Option.map_none, pmf_norm, ihatSimStateToFixedNf,
                      List.map_cons]
                  | some idx' =>
                    have hnfL := hlen (if b then ht1 else ht0).nfKey ctxRed
                      (if b then showIndex1 else showIndex0)
                    simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
                      ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
                      IhatConfig.deriveEval, IhatRedeemStmt.ofParams,
                      BitString.ofFn_ofList hnfL, Option.map_some, ihatSimStateToFixedNf,
                      List.map_cons, Prod.map_apply, id_eq, pmf_norm]
                | false =>
                  simp only [Bool.not_false, ↓reduceIte, ProbOracleComp.runWith_map,
                    ProbOracleComp.runWith_pure, Prod.map_apply, id_eq, Option.map_none, pmf_norm,
                    ihatSimStateToFixedNf, List.map_cons]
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
                simp only [hadmF, Bool.not_false, ↓reduceIte, ProbOracleComp.runWith_map,
                  ProbOracleComp.runWith_pure, Prod.map_apply, id_eq, Option.map_none, pmf_norm]
      ) (A n ck) (⟨[], [], [], []⟩, 0) trivial)
  simpa only [PMF.map_comp, Function.comp_def, rep, ihatSimStateToFixedNf, List.map_nil] using hmap

/-- Exact `PMF Bool` equality between `Commitment.multiCommitWordGame` on `ihatUnlinkHideProgWord`
and the `ck`-averaged `Commitment.multiCommitExperiment` on `ihatUnlinkHideProg`. -/
theorem eval_multiCommitWordGame_ihatUnlinkHideProgWord_eq
    (cfg : WordIhatConfig) (nfLen : ℕ → ℕ) (comBound : ℕ → ℕ → ℕ)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)) (A : WordIhatUnlinkAdversary)
    (b : Bool) (n : ℕ)
    (hlen : ∀ k ctx idx, (cfg.deriveNf n k ctx idx).length = nfLen n)
    (hcomMono : ∀ L₁ L₂, L₁ ≤ L₂ → comBound n L₁ ≤ comBound n L₂)
    (hcomB : ∀ ck m r, r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
      (cfg.com.eval n ck m r).length ≤ comBound n (ck.length + m.length)) :
    ProbComp.eval (Commitment.multiCommitWordGame cfg.com.toCommitmentScheme
        (ihatWordKeyGen cfg.com) (ihatWordCommit cfg.com)
        (ihatUnlinkHideProgWord cfg comBound dummyMsg A) b n) =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval (Commitment.multiCommitExperiment
          (cfg.toFixedNfTyped nfLen n ck).mint.com.toCommitmentScheme
          (fun _ => ihatUnlinkHideProg (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n)
            (A.toFixedNfTyped nfLen n ck)) b) := by
  simp only [Commitment.multiCommitWordGame, Commitment.multiCommitExperiment, ihatWordKeyGen,
    ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun ck => ?_)
  have hsel := eval_ihatUnlinkHideProgWord_sel_eq cfg nfLen comBound dummyMsg A n ck
    (fun _ => b) hlen hcomMono (hcomB ck)
  have hL :
      ProbComp.eval ((ihatUnlinkHideProgWord cfg comBound dummyMsg A n
        (cfg.com.toCommitmentScheme.encodeKey (n, ck))).run fun req =>
          Prod.fst <$> ihatWordCommit cfg.com n (cfg.com.toCommitmentScheme.encodeKey (n, ck))
            (if b then Cslib.Encoding.dropDelimited req.2
             else Cslib.Encoding.undelimit req.2)) =
      (ProbOracleComp.runWith
        (fun (req : Unit × List Bool) (i : ℕ) =>
          (ProbComp.eval (cfg.com.openSample n)).map fun r =>
            (cfg.com.eval n ck
              (if b then Cslib.Encoding.dropDelimited req.2
               else Cslib.Encoding.undelimit req.2) r, i + 1))
        (ihatUnlinkHideProgWord cfg comBound dummyMsg A n
          (cfg.com.toCommitmentScheme.encodeKey (n, ck))) 0).map Prod.fst := by
    have hrun := eval_run_eq_runWith_nat
      (fun (req : Unit × List Bool) =>
        Prod.fst <$> ihatWordCommit cfg.com n (cfg.com.toCommitmentScheme.encodeKey (n, ck))
          (if b then Cslib.Encoding.dropDelimited req.2 else Cslib.Encoding.undelimit req.2))
      (ihatUnlinkHideProgWord cfg comBound dummyMsg A n
        (cfg.com.toCommitmentScheme.encodeKey (n, ck))) 0
    simpa only [ihatWordCommit, Unlinkability.WordOpeningCommitment.toCommitmentScheme,
      (Decoder.pair Decoder.unary Decoder.bits).decode_enc, ProbComp.eval_map, PMF.map_comp,
      Function.comp_def] using hrun
  have hR :
      (ProbComp.eval (cfg.toFixedNfTyped nfLen n ck).mint.com.toCommitmentScheme.keyGen).bind
        (fun k => ProbComp.eval ((ihatUnlinkHideProg (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n)
          (A.toFixedNfTyped nfLen n ck)).run fun p =>
            (cfg.toFixedNfTyped nfLen n ck).mint.com.toCommitmentScheme.commitment k
              (p.select b))) =
      (ProbOracleComp.runWith
        (fun (p : MessagePair (IhatComMsg (List Bool) (List Bool))) (i : ℕ) =>
          (ProbComp.eval (cfg.com.openSample n)).map fun r =>
            (cfg.com.eval n ck (encIhatComMsg (if b then p.msg₁ else p.msg₀)) r, i + 1))
        (ihatUnlinkHideProg (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n)
          (A.toFixedNfTyped nfLen n ck)) 0).map Prod.fst := by
    have hrun := eval_run_eq_runWith_nat
      (fun (p : MessagePair (IhatComMsg (List Bool) (List Bool))) =>
        (cfg.toFixedNfTyped nfLen n ck).mint.com.toCommitmentScheme.commitment () (p.select b))
      (ihatUnlinkHideProg (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n)
        (A.toFixedNfTyped nfLen n ck)) 0
    have hselB : ∀ p : MessagePair (IhatComMsg (List Bool) (List Bool)),
        p.select b = if b then p.msg₁ else p.msg₀ := fun p => by cases b <;> rfl
    have hkg : (cfg.toFixedNfTyped nfLen n ck).mint.com.toCommitmentScheme.keyGen = pure () := rfl
    rw [hkg, ProbComp.eval_pure, PMF.pure_bind]
    simpa only [WordIhatConfig.toFixedNfTyped, ihatBlindComOfWord, blindComOfWord,
      BlindCom.toCommitmentScheme, Commitment.Scheme.commitment, hselB, ProbComp.eval_map,
      PMF.map_comp, Function.comp_def] using hrun
  exact (hL.trans hsel).trans hR.symm

/-- Exact `PMF Bool` equality equating the `ck`-averaged single-slot hiding experiment of
`ihatUnlinkHideDist` with `Commitment.slotHidingReduction` applied to
`(ihatUnlinkHideProgWord ...).toTyped` under `Commitment.typedCommitmentScheme`. -/
theorem eval_hidingExperiment_ihatUnlinkHideDist_eq_typed
    (cfg : WordIhatConfig) (nfLen : ℕ → ℕ) (comBound : ℕ → ℕ → ℕ)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)) (Q : ℕ → ℕ)
    (A : WordIhatUnlinkAdversary) (b : Bool) (n : ℕ)
    (hlen : ∀ k ctx idx, (cfg.deriveNf n k ctx idx).length = nfLen n)
    (hcomMono : ∀ L₁ L₂, L₁ ≤ L₂ → comBound n L₁ ≤ comBound n L₂)
    (hcomB : ∀ ck m r, r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
      (cfg.com.eval n ck m r).length ≤ comBound n (ck.length + m.length)) :
    (ProbComp.eval (cfg.com.keyGen n)).bind (fun ck =>
        ProbComp.eval ((cfg.toFixedNfTyped nfLen n ck).mint.com.toCommitmentScheme.hidingExperiment
          (ihatUnlinkHideDist (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n) (Q n)
            (A.toFixedNfTyped nfLen n ck)) b)) =
      ProbComp.eval ((Commitment.typedCommitmentScheme cfg.com.toCommitmentScheme
          (ihatWordKeyGen cfg.com) (ihatWordCommit cfg.com) n).hidingExperiment
        (Commitment.slotHidingReduction
          (Commitment.typedCommitmentScheme cfg.com.toCommitmentScheme
            (ihatWordKeyGen cfg.com) (ihatWordCommit cfg.com) n) [] (Q n)
          ((ihatUnlinkHideProgWord cfg comBound dummyMsg A).toTyped
            cfg.com.toCommitmentScheme n)) b) := by
  cases hQ : Q n with
  | zero =>
    simp only [ihatUnlinkHideDist, Commitment.Scheme.hidingExperiment, lrExperiment,
      Commitment.slotHidingReduction_choose_zero, Commitment.slotHidingReduction_guess_done,
      ↓reduceIte, pmf_norm, PMF.bind_const]
  | succ q =>
    have hLstep (ck : List Bool) :
        ProbComp.eval ((cfg.toFixedNfTyped nfLen n ck).mint.com.toCommitmentScheme.hidingExperiment
          (ihatUnlinkHideDist (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n) (q + 1)
            (A.toFixedNfTyped nfLen n ck)) b) =
        (ProbComp.eval (ProbComp.unifFin q)).bind fun slot =>
          (ProbOracleComp.runWith
            (fun (p : MessagePair (IhatComMsg (List Bool) (List Bool))) (i : ℕ) =>
              (ProbComp.eval (cfg.com.openSample n)).map fun r =>
                (cfg.com.eval n ck (encIhatComMsg
                  (if decide (i < if b then slot.val + 1 else slot.val) then p.msg₁ else p.msg₀)) r,
                  i + 1))
            (ihatUnlinkHideProg (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n)
              (A.toFixedNfTyped nfLen n ck)) 0).map Prod.fst := by
      let T := (cfg.toFixedNfTyped nfLen n ck).mint.com.toCommitmentScheme
      change ProbComp.eval (T.hidingExperiment
        (Commitment.slotHidingReduction T (dummyMsg n) (q + 1)
          (fun _ => ihatUnlinkHideProg (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n)
            (A.toFixedNfTyped nfLen n ck))) b) = _
      simp only [Commitment.Scheme.hidingExperiment, lrExperiment,
        Commitment.slotHidingReduction_choose_succ, ↓reduceIte, pmf_norm]
      have hkg : T.keyGen = pure () := rfl
      rw [hkg, ProbComp.eval_pure, PMF.pure_bind]
      refine congrArg _ (funext fun slot => ?_)
      have hL := eval_pauseAtSlot_eq_runWith_sel T () (dummyMsg n)
        (ihatUnlinkHideProg (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n)
          (A.toFixedNfTyped nfLen n ck)) b 0 slot.val (Nat.zero_le _)
      simp only [Nat.sub_zero] at hL
      have hguess :
          (ProbComp.eval (Commitment.pauseAtSlot T () (dummyMsg n)
            (ihatUnlinkHideProg (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n)
              (A.toFixedNfTyped nfLen n ck)) slot.val)).bind
            (fun x =>
              (ProbComp.eval (T.commitment () (x.1.select b))).bind fun c =>
                ProbComp.eval ((Commitment.slotHidingReduction T (dummyMsg n) (q + 1)
                  (fun _ => ihatUnlinkHideProg (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n)
                    (A.toFixedNfTyped nfLen n ck))).guess x.2 c)) =
          (ProbComp.eval (Commitment.pauseAtSlot T () (dummyMsg n)
            (ihatUnlinkHideProg (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n)
              (A.toFixedNfTyped nfLen n ck)) slot.val)).bind
            (fun x =>
              (ProbComp.eval (T.commitment () (x.1.select b))).bind fun c =>
                ProbComp.eval (resumeMultiCommitCont x.2 c)) := by
        refine congrArg _ (funext fun ⟨_, cont⟩ => congrArg _ (funext fun c => ?_))
        cases cont <;> simp [resumeMultiCommitCont, Commitment.slotHidingReduction_guess_done,
          Commitment.slotHidingReduction_guess_paused]
      refine hguess.trans (hL.trans ?_)
      simp only [T, WordIhatConfig.toFixedNfTyped, ihatBlindComOfWord, blindComOfWord,
        BlindCom.toCommitmentScheme, Commitment.Scheme.commitment, ProbComp.eval_map,
        PMF.map_comp, Function.comp_def, decide_eq_true_eq]
    have hRstep :
        ProbComp.eval ((Commitment.typedCommitmentScheme cfg.com.toCommitmentScheme
            (ihatWordKeyGen cfg.com) (ihatWordCommit cfg.com) n).hidingExperiment
          (Commitment.slotHidingReduction
            (Commitment.typedCommitmentScheme cfg.com.toCommitmentScheme
              (ihatWordKeyGen cfg.com) (ihatWordCommit cfg.com) n) [] (q + 1)
            ((ihatUnlinkHideProgWord cfg comBound dummyMsg A).toTyped
              cfg.com.toCommitmentScheme n)) b) =
        (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
          (ProbComp.eval (ProbComp.unifFin q)).bind fun slot =>
            (ProbOracleComp.runWith
              (fun (req : Unit × List Bool) (i : ℕ) =>
                (ProbComp.eval (cfg.com.openSample n)).map fun r =>
                  (cfg.com.eval n ck
                    (if decide (i < if b then slot.val + 1 else slot.val) then
                        Cslib.Encoding.dropDelimited req.2
                     else Cslib.Encoding.undelimit req.2) r, i + 1))
              (ihatUnlinkHideProgWord cfg comBound dummyMsg A n
                (cfg.com.toCommitmentScheme.encodeKey (n, ck))) 0).map Prod.fst := by
      let T := Commitment.typedCommitmentScheme cfg.com.toCommitmentScheme
        (ihatWordKeyGen cfg.com) (ihatWordCommit cfg.com) n
      change ProbComp.eval (T.hidingExperiment
        (Commitment.slotHidingReduction T [] (q + 1)
          ((ihatUnlinkHideProgWord cfg comBound dummyMsg A).toTyped
            cfg.com.toCommitmentScheme n)) b) = _
      simp only [Commitment.Scheme.hidingExperiment, lrExperiment,
        Commitment.slotHidingReduction_choose_succ, ↓reduceIte, pmf_norm]
      have hkg : ProbComp.eval T.keyGen = (ProbComp.eval (cfg.com.keyGen n)).map (n, ·) :=
        ProbComp.eval_map _ _
      rw [hkg, PMF.bind_map]
      refine congrArg _ (funext fun ck => congrArg _ (funext fun slot => ?_))
      have hR := eval_pauseAtSlot_eq_runWith_sel T (n, ck) []
        ((ihatUnlinkHideProgWord cfg comBound dummyMsg A).toTyped
          cfg.com.toCommitmentScheme n (n, ck)) b 0 slot.val (Nat.zero_le _)
      simp only [Nat.sub_zero] at hR
      have hguess :
          (ProbComp.eval (Commitment.pauseAtSlot T (n, ck) []
            ((ihatUnlinkHideProgWord cfg comBound dummyMsg A).toTyped
              cfg.com.toCommitmentScheme n (n, ck)) slot.val)).bind
            (fun x =>
              (ProbComp.eval (T.commitment (n, ck) (x.1.select b))).bind fun c =>
                ProbComp.eval ((Commitment.slotHidingReduction T [] (q + 1)
                  ((ihatUnlinkHideProgWord cfg comBound dummyMsg A).toTyped
                    cfg.com.toCommitmentScheme n)).guess x.2 c)) =
          (ProbComp.eval (Commitment.pauseAtSlot T (n, ck) []
            ((ihatUnlinkHideProgWord cfg comBound dummyMsg A).toTyped
              cfg.com.toCommitmentScheme n (n, ck)) slot.val)).bind
            (fun x =>
              (ProbComp.eval (T.commitment (n, ck) (x.1.select b))).bind fun c =>
                ProbComp.eval (resumeMultiCommitCont x.2 c)) := by
        refine congrArg _ (funext fun ⟨_, cont⟩ => congrArg _ (funext fun c => ?_))
        cases cont <;> simp [resumeMultiCommitCont, Commitment.slotHidingReduction_guess_done,
          Commitment.slotHidingReduction_guess_paused]
      refine hguess.trans (hR.trans ?_)
      simp only [T, Commitment.WordMultiCommitAdversary.toTyped, ProbOracleComp.runWith_simulate]
      refine congrArg (PMF.map Prod.fst) (congrArg (fun o =>
        ProbOracleComp.runWith o (ihatUnlinkHideProgWord cfg comBound dummyMsg A n
          (cfg.com.toCommitmentScheme.encodeKey (n, ck))) 0) (funext fun req => funext fun i => ?_))
      simp only [ProbOracleComp.runWith_query, Commitment.typedCommitmentScheme,
        Commitment.Scheme.commitment, ihatWordCommit,
        Unlinkability.WordOpeningCommitment.toCommitmentScheme,
        (Decoder.pair Decoder.unary Decoder.bits).decode_enc, ProbComp.eval_map, PMF.map_comp,
        Function.comp_def, decide_eq_true_eq]
    rw [hRstep]
    refine congrArg _ (funext fun ck => ?_)
    rw [hLstep ck]
    refine congrArg _ (funext fun slot => ?_)
    exact (eval_ihatUnlinkHideProgWord_sel_eq cfg nfLen comBound dummyMsg A n ck
      (fun i => decide (i < if b then slot.val + 1 else slot.val)) hlen hcomMono (hcomB ck)).symm

/-- Exact dyadic-scaled commitment-hiding advantage equality between the `ck`-averaged
`ihatUnlinkHideDist` experiment and `cfg.com.toCommitmentScheme.hidingGame` on
`ihatUnlinkHideDistWord`, whenever `(machine, c, d)` is a saved-coin realization of
`ihatUnlinkHideProgWord`. -/
theorem advantage_hidingGame_ihatUnlinkHideDistWord_eq
    (cfg : WordIhatConfig) (nfLen : ℕ → ℕ) (comBound : ℕ → ℕ → ℕ)
    (dummyMsg : ℕ → IhatComMsg (List Bool) (List Bool)) (Q : ℕ → ℕ)
    (A : WordIhatUnlinkAdversary)
    (k : ℕ) (Control : Type) (machine : Turing.MultiTapePTM k Bool Control Unit) (c d : ℕ)
    (hreal : ∀ (m : ℕ) (ckWord : List Bool) (Store : Type)
      (oracle : Unit × List Bool → StateT Store PMF (List Bool)) (s : Store),
      ProbOracleComp.runWith oracle
        (encBool <$> ihatUnlinkHideProgWord cfg comBound dummyMsg A m ckWord) s =
      (BitString.uniformList (c * ((encProd encUnary encBits (m, ckWord)).length + 1) ^ d)).bind
        fun coins => ProbOracleComp.runWith oracle
          (machine.runCoins (fun op w => ProbOracleComp.query (op, w)) coins
            (encProd encUnary encBits (m, ckWord))) s)
    (n : ℕ)
    (hlen : ∀ k' ctx idx, (cfg.deriveNf n k' ctx idx).length = nfLen n)
    (hcomMono : ∀ L₁ L₂, L₁ ≤ L₂ → comBound n L₁ ≤ comBound n L₂)
    (hcomB : ∀ ck m r, r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
      (cfg.com.eval n ck m r).length ≤ comBound n (ck.length + m.length)) :
    ((Q n : ℕ) : ℝ) *
        (Game.advantage
          ((ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
            ProbComp.eval
              ((cfg.toFixedNfTyped nfLen n ck).mint.com.toCommitmentScheme.hidingExperiment
              (ihatUnlinkHideDist (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n) (Q n)
                (A.toFixedNfTyped nfLen n ck)) false))
          ((ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
            ProbComp.eval
              ((cfg.toFixedNfTyped nfLen n ck).mint.com.toCommitmentScheme.hidingExperiment
              (ihatUnlinkHideDist (cfg.toFixedNfTyped nfLen n ck) (dummyMsg n) (Q n)
                (A.toFixedNfTyped nfLen n ck)) true)) : ℝ) =
      ((dyadicSize (Q n) : ℕ) : ℝ) *
        (Game.advantage
          (cfg.com.toCommitmentScheme.hidingGame cfg.com.keyDist
            (ihatUnlinkHideDistWord cfg Q k Control machine c d) false n)
          (cfg.com.toCommitmentScheme.hidingGame cfg.com.keyDist
            (ihatUnlinkHideDistWord cfg Q k Control machine c d) true n) : ℝ) := by
  rw [eval_hidingExperiment_ihatUnlinkHideDist_eq_typed cfg nfLen comBound dummyMsg Q A false n
      hlen hcomMono hcomB,
    eval_hidingExperiment_ihatUnlinkHideDist_eq_typed cfg nfLen comBound dummyMsg Q A true n
      hlen hcomMono hcomB]
  have hslot := Commitment.advantage_hidingGame_slotHidingReductionWord_eq
    cfg.com.toCommitmentScheme (ihatWordKeyGen cfg.com) (ihatWordCommit cfg.com)
    (eval_ihatWordCommit_eq cfg.com) (fun _ _ => trivial) [] Q
    (ihatUnlinkHideProgWord cfg comBound dummyMsg A) k Control machine c d hreal n
  simpa only [ihatUnlinkHideDistWord, Experiment.advantage, eval_ihatWordKeyGen] using hslot

end HideReduction

end Cslib.Crypto.AnonymousToken.MintPresent
