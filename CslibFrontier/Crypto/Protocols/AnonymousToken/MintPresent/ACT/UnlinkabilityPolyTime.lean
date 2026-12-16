/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Commitment.MultiHidingPolyTime
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.ACT.UnlinkabilityPolyTime.ZKHybrids
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT Unlinkability and Balance-Hiding Reductions for Commit-and-Prove ACT

Certifies both reductions from
`CslibFrontier/Crypto/Protocols/AnonymousToken/MintPresent/ACT/Unlinkability/Hops.lean` in uniform
strict polynomial time (`IsOraclePPT` / `Encryption.WordAdversary.IsPPT`), proving exact
`PMF` / advantage equalities against the typed reductions and the concrete and asymptotic
`ACT-UNLINK` security theorems for `actUnlinkWordGame`:

1. **`actUnlinkZKDist` (`H₀ → H₁`):** certified via `actUnlinkZKDistWord`
   (`isOraclePPT_actUnlinkZKDistWord`) with exact `PMF` law equality
   `eval_actZKWordGame_actUnlinkZKDistWord_eq` in both real (`useSim = false`) and simulated
   (`useSim = true`) worlds.
2. **`actUnlinkHideDist` (`H₁ → H₂`):** certified via `actUnlinkHideProgWord`
   (`isOraclePPT_actUnlinkHideProgWord`) and the saved-coin two-stage reduction
   `actUnlinkHideDistWord` (`isPPT_actUnlinkHideDistWord`, reusing
   `Commitment.slotHidingReductionWord`), with exact dyadic-scaled hiding-advantage equality
   `advantage_hidingGame_actUnlinkHideDistWord_eq`.

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.wordOpenCommit`: strict-PPT word-level commitment
  sampler matching `WordOpeningCommitment.toCommitmentScheme.commitDist`.
* `Cslib.Crypto.AnonymousToken.MintPresent.actUnlinkZKDistWord`: uniform strict oracle-PPT
  word-level `SecretOpeningZK` distinguisher realizing `actUnlinkZKDist`.
* `Cslib.Crypto.AnonymousToken.MintPresent.actUnlinkHideProgWord`: uniform strict oracle-PPT
  word-level adaptive multi-commitment adversary realizing `actUnlinkHideProg`.
* `Cslib.Crypto.AnonymousToken.MintPresent.actUnlinkHideDistWord`: uniform strict-PPT two-stage
  commitment-hiding reduction realizing `actUnlinkHideDist`.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.isPPTOn_wordOpenCommit`,
  `Cslib.Crypto.AnonymousToken.MintPresent.eval_wordOpenCommit_eq`: efficiency and exact
  distribution agreement for `wordOpenCommit`.
* `Cslib.Crypto.AnonymousToken.MintPresent.isOraclePPT_actUnlinkZKDistWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.eval_actZKWordGame_actUnlinkZKDistWord_eq`:
  oracle-PPT certificate and exact `PMF` law equality for `actUnlinkZKDistWord`.
* `Cslib.Crypto.AnonymousToken.MintPresent.isOraclePPT_actUnlinkHideProgWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.isPPT_actUnlinkHideDistWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.advantage_hidingGame_actUnlinkHideDistWord_eq`:
  PPT certificates and exact dyadic-scaled hiding-advantage equality for `actUnlinkHideDistWord`.
* `Cslib.Crypto.AnonymousToken.MintPresent.advantage_actUnlinkWordGame_le`: concrete word-level
  malicious-Moderator unlinkability and balance-hiding advantage bound.
* `Cslib.Crypto.AnonymousToken.MintPresent.negligible_actUnlinkWordGame_of_assumptions`:
  asymptotic malicious-Moderator unlinkability and balance-hiding from secret-opening ZK on
  `actZKWordGame` and `CommitmentScheme.ComputationalHiding` on `cfg.com.toCommitmentScheme`.
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Crypto.Commitment Cslib.Probability Turing Turing.MultiTapeTM
open Cslib.Crypto.AnonymousToken.Unlinkability (WordOpeningCommitment encSecWordTriple)
open scoped NNReal Encryption

/-! ### 1. Strict-PPT commitment adapter for `MultiHidingPolyTime` -/

section CommitmentAdapter

private def wordOpenKeyGen (Com : WordOpeningCommitment) (n : ℕ) : ProbComp (ℕ × List Bool) :=
  (n, ·) <$> Com.keyGen n

private lemma eval_wordOpenKeyGen (Com : WordOpeningCommitment) (n : ℕ) :
    ProbComp.eval (wordOpenKeyGen Com n) = Com.keyDist n :=
  ProbComp.eval_map _ _

/-- Word-level commitment sampler compatible with `Commitment.slotHidingReductionWord` and
`WordOpeningCommitment.toCommitmentScheme`. Decodes `(k₁, ck)` from `ckWord` via
`Decoder.pair Decoder.unary Decoder.bits` so `ProbComp.eval` matches
`Com.toCommitmentScheme.commitDist` for every key `k : ℕ × List Bool`. -/
@[expose] def wordOpenCommit (Com : WordOpeningCommitment) (_ : ℕ)
    (ckWord msg : List Bool) : ProbComp (List Bool × List Bool) :=
  let k := (Decoder.pair Decoder.unary Decoder.bits).decode ckWord
  (fun r => (Com.eval k.1 k.2 msg r, r)) <$> Com.openSample k.1

/-- `wordOpenCommit` is uniform strict PPT on `Commitment.encWordCommitInput`. -/
@[program_certificate]
theorem isPPTOn_wordOpenCommit (Com : WordOpeningCommitment) :
    IsPPTOn Commitment.encWordCommitInput (encProd encBits encBits)
      (fun p => wordOpenCommit Com p.1 p.2.1 p.2.2) := by
  have hdec : ComputableInPolyTime (Decoder.pair Decoder.unary Decoder.bits).decode
      encBits (encProd encUnary encBits) :=
    (Decoder.pair Decoder.unary Decoder.bits).computableInPolyTime
  have _ := Com.openSample_ppt
  have hfst : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        ((Decoder.pair Decoder.unary Decoder.bits).decode p.2.1).1)
      Commitment.encWordCommitInput encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp (hdec.comp (by fun_prop))
  have hsnd : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        ((Decoder.pair Decoder.unary Decoder.bits).decode p.2.1).2)
      Commitment.encWordCommitInput encBits :=
    (ComputableInPolyTime.snd encUnary encBits).comp (hdec.comp (by fun_prop))
  have hres : IsPPTOn Commitment.encWordCommitInput (encProd encBits encBits)
      (fun p => do
        let r ← Com.openSample ((Decoder.pair Decoder.unary Decoder.bits).decode p.2.1).1
        pure (Com.eval ((Decoder.pair Decoder.unary Decoder.bits).decode p.2.1).1
          ((Decoder.pair Decoder.unary Decoder.bits).decode p.2.1).2 p.2.2 r, r)) := by
    refine (Com.openSample_ppt.preprocess hfst).bind_with ?_
    realize_ppt
  exact hres.congr fun p => by simp only [wordOpenCommit, pmf_norm, PMF.map]

/-- `wordOpenCommit` matches `Com.toCommitmentScheme.commitDist` on every encoded key. -/
theorem eval_wordOpenCommit_eq (Com : WordOpeningCommitment) (n : ℕ)
    (k : ℕ × List Bool) (msg : List Bool) :
    ProbComp.eval (wordOpenCommit Com n (Com.toCommitmentScheme.encodeKey k) msg) =
      Com.toCommitmentScheme.commitDist n k msg := by
  simp only [wordOpenCommit, WordOpeningCommitment.toCommitmentScheme, Decoder.decode_enc,
    ProbComp.eval_map]

end CommitmentAdapter

/-! ### 2. Certified word-level ZK distinguisher `actUnlinkZKDistWord` -/

section ZKDistinguisher

/-- Uniform strict oracle-PPT word-level `SecretOpeningZK` distinguisher realizing
`actUnlinkZKDist`: runs `runActUnlinkSimWord` with prefix-truncated word-level `.commit` and
`.prove` queries against `ActZKSpec`. -/
@[expose] def actUnlinkZKDistWord (cfg : WordActConfig) (zkReplyBound : ℕ → ℕ → ℕ)
    (A : WordActUnlinkAdversary) : WordActZKDistinguisher :=
  runActUnlinkSimWord cfg
    (queryActZKCommitWord zkReplyBound)
    (fun n ck cid s =>
      (fun r => match r with | some (.inl pf) => some pf | _ => none) <$>
        queryActZKProveWord zkReplyBound n ck [cid] (.inl s) (.inl ()))
    (fun n ck c1 c2 s aux =>
      (fun r => match r with | some (.inr pf) => some pf | _ => none) <$>
        queryActZKProveWord zkReplyBound n ck [c1, c2] (.inr s) (.inr aux))
    A

private theorem isOraclePPTOn_queryActZKCommitWord {zkReplyBound : ℕ → ℕ → ℕ}
    (hzkPoly : ComputableInPolyTime (fun p : ℕ × ℕ => zkReplyBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPTOn (encProd (encProd encUnary encBits) encActComMsg)
      (encProd encNat encBits)
      (fun p => queryActZKCommitWord zkReplyBound p.1.1 p.1.2 p.2) := by
  let encIn := encProd (encProd encUnary encBits) encActComMsg
  let encSumZK := encSum encActComMsg
    (encProd (encList encNat) (encProd encActZKStmt encActZKAux))
  have hq : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ActComMsg (List Bool) (List Bool) =>
        encActZKQuery (.commit p.2))
      encIn encBits := by
    have h1 : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × ActComMsg (List Bool) (List Bool) =>
          (Sum.inl p.2 : ActComMsg (List Bool) (List Bool) ⊕
            List ℕ × ActZKStmt wordActCarriers × ActZKAux wordActCarriers))
        encIn encSumZK := by
      dsimp only [encIn, encSumZK]; realize_ppt
    exact (ComputableInPolyTime.of_eq (f := encSumZK) (encIn := encSumZK)
      (encOut := encBits) fun _ => rfl).comp h1
  have hlim : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ActComMsg (List Bool) (List Bool) =>
        zkReplyBound p.1.1 (p.1.2.length + (encActZKQuery (.commit p.2)).length))
      encIn encUnary := by
    have hlen1 : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × ActComMsg (List Bool) (List Bool) => p.1.2.length)
        encIn encUnary :=
      ComputableInPolyTime.length_bits.comp (by fun_prop)
    have hlen2 : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × ActComMsg (List Bool) (List Bool) =>
          (encActZKQuery (.commit p.2)).length)
        encIn encUnary :=
      ComputableInPolyTime.length_bits.comp hq
    have hsum : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × ActComMsg (List Bool) (List Bool) =>
          p.1.2.length + (encActZKQuery (.commit p.2)).length)
        encIn encUnary := by fun_prop
    exact hzkPoly.comp ((by fun_prop : ComputableInPolyTime (fun p => p.1.1) encIn encUnary).prod
      hsum)
  have hqt := IsOraclePPTOn.query_take () hq hlim
  have hdec : ComputableInPolyTime (Decoder.pair Decoder.nat Decoder.bits).decode
      encBits (encProd encNat encBits) :=
    (Decoder.pair Decoder.nat Decoder.bits).computableInPolyTime
  exact (hqt.map hdec).congr fun p _ oracle s => by
    simp only [queryActZKCommitWord, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_pure, pmf_norm, PMF.map, Prod.map, id_eq]

private theorem isOraclePPTOn_queryActZKProveWord_issue {zkReplyBound : ℕ → ℕ → ℕ}
    (hzkPoly : ComputableInPolyTime (fun p : ℕ × ℕ => zkReplyBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPTOn (encProd (encProd encUnary encBits) (encProd encNat encActIssueStmt))
      (encSilentOption encBits)
      (fun p =>
        (fun r => match r with | some (.inl pf) => some pf | _ => none) <$>
          queryActZKProveWord zkReplyBound p.1.1 p.1.2 [p.2.1] (.inl p.2.2) (.inl ())) := by
  let encIn := encProd (encProd encUnary encBits) (encProd encNat encActIssueStmt)
  let encSumZK := encSum encActComMsg
    (encProd (encList encNat) (encProd encActZKStmt encActZKAux))
  have hq : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ℕ × ActIssueStmt (List Bool) (List Bool) =>
        encActZKQuery (.prove [p.2.1] (.inl p.2.2) (.inl ())))
      encIn encBits := by
    have h1 : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × ℕ × ActIssueStmt (List Bool) (List Bool) =>
          (Sum.inr ([p.2.1], Sum.inl p.2.2, Sum.inl ()) :
            ActComMsg (List Bool) (List Bool) ⊕
              List ℕ × ActZKStmt wordActCarriers × ActZKAux wordActCarriers))
        encIn encSumZK := by
      dsimp only [encIn, encSumZK]; realize_ppt
    exact (ComputableInPolyTime.of_eq (f := encSumZK) (encIn := encSumZK)
      (encOut := encBits) fun _ => rfl).comp h1
  have hlim : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ℕ × ActIssueStmt (List Bool) (List Bool) =>
        zkReplyBound p.1.1
          (p.1.2.length + (encActZKQuery (.prove [p.2.1] (.inl p.2.2) (.inl ()))).length))
      encIn encUnary := by
    have hlen1 : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × ℕ × ActIssueStmt (List Bool) (List Bool) => p.1.2.length)
        encIn encUnary :=
      ComputableInPolyTime.length_bits.comp (by fun_prop)
    have hlen2 : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × ℕ × ActIssueStmt (List Bool) (List Bool) =>
          (encActZKQuery (.prove [p.2.1] (.inl p.2.2) (.inl ()))).length)
        encIn encUnary :=
      ComputableInPolyTime.length_bits.comp hq
    have hsum : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × ℕ × ActIssueStmt (List Bool) (List Bool) =>
          p.1.2.length + (encActZKQuery (.prove [p.2.1] (.inl p.2.2) (.inl ()))).length)
        encIn encUnary := by fun_prop
    exact hzkPoly.comp ((by fun_prop : ComputableInPolyTime (fun p => p.1.1) encIn encUnary).prod
      hsum)
  have hqt := IsOraclePPTOn.query_take () hq hlim
  have hpost : ComputableInPolyTime
      (fun raw : List Bool =>
        match (Decoder.option actZKProofDecoder).decode raw with
        | some (.inl pf) => some pf
        | _ => none)
      encBits (encSilentOption encBits) := by
    have hdec : ComputableInPolyTime (Decoder.option actZKProofDecoder).decode
        encBits (encSilentOption encActZKProof) :=
      (Decoder.option actZKProofDecoder).computableInPolyTime
    have hproj : ComputableInPolyTime
        (fun r : Option (ActZKProof wordActCarriers) =>
          Option.elim r none (Sum.elim some (fun _ => none)))
        (encSilentOption encActZKProof) (encSilentOption encBits) := by
      realize_ppt
    convert hproj.comp hdec using 1
    funext raw
    dsimp only [Function.comp_def]
    cases (Decoder.option actZKProofDecoder).decode raw with
    | none => rfl
    | some x => cases x <;> rfl
  exact (hqt.map hpost).congr fun p _ oracle s => by
    simp only [queryActZKProveWord, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_pure, pmf_norm, PMF.map, Prod.map, id_eq]

private theorem isOraclePPTOn_queryActZKProveWord_spend {zkReplyBound : ℕ → ℕ → ℕ}
    (hzkPoly : ComputableInPolyTime (fun p : ℕ × ℕ => zkReplyBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPTOn
      (encProd (encProd encUnary encBits)
        (encProd encNat (encProd encNat (encProd encActSpendStmt encActSpendAux))))
      (encSilentOption encBits)
      (fun p =>
        (fun r => match r with | some (.inr pf) => some pf | _ => none) <$>
          queryActZKProveWord zkReplyBound p.1.1 p.1.2 [p.2.1, p.2.2.1]
            (.inr p.2.2.2.1) (.inr p.2.2.2.2)) := by
  let encIn := encProd (encProd encUnary encBits)
    (encProd encNat (encProd encNat (encProd encActSpendStmt encActSpendAux)))
  let encSumZK := encSum encActComMsg
    (encProd (encList encNat) (encProd encActZKStmt encActZKAux))
  have hq : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ℕ × ℕ ×
          ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) ×
          ActSpendAux wordActCarriers =>
        encActZKQuery (.prove [p.2.1, p.2.2.1] (.inr p.2.2.2.1) (.inr p.2.2.2.2)))
      encIn encBits := by
    have h1 : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × ℕ × ℕ ×
            ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) ×
            ActSpendAux wordActCarriers =>
          (Sum.inr ([p.2.1, p.2.2.1], Sum.inr p.2.2.2.1, Sum.inr p.2.2.2.2) :
            ActComMsg (List Bool) (List Bool) ⊕
              List ℕ × ActZKStmt wordActCarriers × ActZKAux wordActCarriers))
        encIn encSumZK := by
      dsimp only [encIn, encSumZK]; realize_ppt
    exact (ComputableInPolyTime.of_eq (f := encSumZK) (encIn := encSumZK)
      (encOut := encBits) fun _ => rfl).comp h1
  have hlim : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × ℕ × ℕ ×
          ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) ×
          ActSpendAux wordActCarriers =>
        zkReplyBound p.1.1 (p.1.2.length +
          (encActZKQuery (.prove [p.2.1, p.2.2.1] (.inr p.2.2.2.1) (.inr p.2.2.2.2))).length))
      encIn encUnary := by
    have hlen1 : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × ℕ × ℕ ×
            ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) ×
            ActSpendAux wordActCarriers => p.1.2.length)
        encIn encUnary :=
      ComputableInPolyTime.length_bits.comp (by fun_prop)
    have hlen2 : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × ℕ × ℕ ×
            ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) ×
            ActSpendAux wordActCarriers =>
          (encActZKQuery (.prove [p.2.1, p.2.2.1] (.inr p.2.2.2.1) (.inr p.2.2.2.2))).length)
        encIn encUnary :=
      ComputableInPolyTime.length_bits.comp hq
    have hsum : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × ℕ × ℕ ×
            ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) ×
            ActSpendAux wordActCarriers =>
          p.1.2.length +
            (encActZKQuery (.prove [p.2.1, p.2.2.1] (.inr p.2.2.2.1) (.inr p.2.2.2.2))).length)
        encIn encUnary := by fun_prop
    exact hzkPoly.comp ((by fun_prop : ComputableInPolyTime (fun p => p.1.1) encIn encUnary).prod
      hsum)
  have hqt := IsOraclePPTOn.query_take () hq hlim
  have hpost : ComputableInPolyTime
      (fun raw : List Bool =>
        match (Decoder.option actZKProofDecoder).decode raw with
        | some (.inr pf) => some pf
        | _ => none)
      encBits (encSilentOption encBits) := by
    have hdec : ComputableInPolyTime (Decoder.option actZKProofDecoder).decode
        encBits (encSilentOption encActZKProof) :=
      (Decoder.option actZKProofDecoder).computableInPolyTime
    have hproj : ComputableInPolyTime
        (fun r : Option (ActZKProof wordActCarriers) =>
          Option.elim r none (Sum.elim (fun _ => none) some))
        (encSilentOption encActZKProof) (encSilentOption encBits) := by
      realize_ppt
    convert hproj.comp hdec using 1
    funext raw
    dsimp only [Function.comp_def]
    cases (Decoder.option actZKProofDecoder).decode raw with
    | none => rfl
    | some x => cases x <;> rfl
  exact (hqt.map hpost).congr fun p _ oracle s => by
    simp only [queryActZKProveWord, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_pure, pmf_norm, PMF.map, Prod.map, id_eq]

private theorem queryActZKCommitWord_support_length_le {zkReplyBound : ℕ → ℕ → ℕ}
    (hzkPoly : ComputableInPolyTime (fun p : ℕ × ℕ => zkReplyBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    ∃ c d : ℕ, ∀ (n : ℕ) (ck : List Bool) (m : ActComMsg (List Bool) (List Bool))
      (r : ℕ × List Bool),
      r ∈ OracleComp.support (queryActZKCommitWord zkReplyBound n ck m) →
      (encNat r.1).length ≤ c * (n + ck.length + (encActComMsg m).length + 1) ^ d ∧
      r.2.length ≤ c * (n + ck.length + (encActComMsg m).length + 1) ^ d := by
  obtain ⟨cB, dB, hB⟩ := hzkPoly.polyBounded.exists_le
  obtain ⟨cD, dD, hD⟩ :=
    (Decoder.pair Decoder.nat Decoder.bits).computableInPolyTime.polyBounded_length.exists_le
  simp only [encBits_apply] at hD
  let base (n : ℕ) (ck : List Bool) (m : ActComMsg (List Bool) (List Bool)) : ℕ :=
    n + ck.length + (encActComMsg m).length + 1
  refine ⟨cD * (cB * 4 ^ dB + 1) ^ dD, dB * dD, fun n ck m r hr => ?_⟩
  dsimp only [queryActZKCommitWord] at hr
  supp_cases hr [OracleComp.support] with ⟨raw, hraw, rfl⟩
  obtain ⟨w, _, rfl⟩ := hraw
  have hqLen : (encActZKQuery (.commit m)).length = (encActComMsg m).length + 1 := by
    dsimp only [encActZKQuery, encOfEquiv_apply, actZKQueryEquiv, Equiv.coe_fn_mk]
    enc_len
  have hEncIn : (encProd encUnary encUnary
      (n, ck.length + (encActZKQuery (.commit m)).length)).length + 1 ≤
      4 * base n ck m := by
    have : (encProd encUnary encUnary
        (n, ck.length + (encActZKQuery (.commit m)).length)).length ≤
        2 * n + 2 + (ck.length + (encActZKQuery (.commit m)).length) := by enc_len
    dsimp only [base]; omega
  have hTake :
      (List.take (zkReplyBound n (ck.length + (encActZKQuery (.commit m)).length)) w).length ≤
      cB * (4 * base n ck m) ^ dB := by
    refine (List.length_take_le _ _).trans ?_
    exact (hB (n, _)).trans (Nat.mul_le_mul_left cB (Nat.pow_le_pow_left hEncIn dB))
  have hBasePos : 1 ≤ base n ck m := by dsimp only [base]; omega
  have hTakePlus :
      (List.take (zkReplyBound n (ck.length + (encActZKQuery (.commit m)).length)) w).length + 1 ≤
      (cB * 4 ^ dB + 1) * (base n ck m) ^ dB := by
    calc _ ≤ cB * (4 * base n ck m) ^ dB + 1 := Nat.add_le_add_right hTake 1
      _ = cB * 4 ^ dB * (base n ck m) ^ dB + 1 := by rw [Nat.mul_pow, Nat.mul_assoc]
      _ ≤ cB * 4 ^ dB * (base n ck m) ^ dB + 1 * (base n ck m) ^ dB := by
          gcongr
          rw [one_mul]
          exact Nat.one_le_pow _ _ hBasePos
      _ = (cB * 4 ^ dB + 1) * (base n ck m) ^ dB := by rw [← Nat.add_mul]
  have hDec : (encProd encNat encBits ((Decoder.pair Decoder.nat Decoder.bits).decode
      (List.take (zkReplyBound n (ck.length + (encActZKQuery (.commit m)).length)) w))).length ≤
      cD * (cB * 4 ^ dB + 1) ^ dD * (base n ck m) ^ (dB * dD) := by
    calc _ ≤ cD * ((List.take _ w).length + 1) ^ dD := hD _
      _ ≤ cD * ((cB * 4 ^ dB + 1) * (base n ck m) ^ dB) ^ dD :=
          Nat.mul_le_mul_left cD (Nat.pow_le_pow_left hTakePlus dD)
      _ = cD * (cB * 4 ^ dB + 1) ^ dD * (base n ck m) ^ (dB * dD) := by
          rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
  have hProdLen :
      (encNat ((Decoder.pair Decoder.nat Decoder.bits).decode
        (List.take (zkReplyBound n (ck.length + (encActZKQuery (.commit m)).length)) w)).1).length +
      ((Decoder.pair Decoder.nat Decoder.bits).decode
        (List.take (zkReplyBound n (ck.length + (encActZKQuery (.commit m)).length)) w)).2.length ≤
      (encProd encNat encBits ((Decoder.pair Decoder.nat Decoder.bits).decode
        (List.take (zkReplyBound n (ck.length + (encActZKQuery (.commit m)).length)) w))).length :=
    by enc_len
  dsimp only [base] at hDec
  exact ⟨by omega, by omega⟩

/-- `actUnlinkZKDistWord` is uniform strict oracle PPT whenever `zkReplyBound` is unary
polynomial-time computable and `A` is uniform strict oracle PPT. -/
theorem isOraclePPT_actUnlinkZKDistWord (cfg : WordActConfig)
    {zkReplyBound : ℕ → ℕ → ℕ}
    (hzkPoly : ComputableInPolyTime (fun p : ℕ × ℕ => zkReplyBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {A : WordActUnlinkAdversary} (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (actUnlinkZKDistWord cfg zkReplyBound A) := by
  obtain ⟨cCom, dCom, hComLen⟩ := queryActZKCommitWord_support_length_le hzkPoly
  exact isOraclePPTOn_runActUnlinkSimWord cfg
    (isOraclePPTOn_queryActZKCommitWord hzkPoly)
    (isOraclePPTOn_queryActZKProveWord_issue hzkPoly)
    (isOraclePPTOn_queryActZKProveWord_spend hzkPoly)
    hComLen hA

private lemma eval_actUnlinkZKDist_eq_runWith (cfg : WordActConfig) (n : ℕ) (ck : List Bool)
    (A : WordActUnlinkAdversary) (useSim : Bool) :
    ProbComp.eval (secretOpeningZKExperiment (cfg.toTyped n ck).mint.com
      (actCombinedSys (cfg.toTyped n ck)) actMkWit
      (actUnlinkZKDist (cfg.toTyped n ck) (A.toTyped n ck)) useSim) =
    (ProbComp.eval (ProbComp.unifFin 1)).bind fun coin =>
      ((ProbOracleComp.runWith (actUnlinkZKJoint (cfg.toTyped n ck) (decide (coin.val = 1)) useSim)
        (A.toTyped n ck) (⟨[], [], [], []⟩, [])).map Prod.fst).map
        fun guess => decide (guess = decide (coin.val = 1)) := by
  simp only [secretOpeningZKExperiment, actUnlinkZKDist, ProbComp.eval_map,
    ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_pure, ProbOracleComp.simulateState,
    ProbOracleComp.runWith_run_interpret, pmf_norm, PMF.map]
  refine congrArg _ (funext fun coin => ?_)
  refine congrArg (fun p =>
    PMF.bind p fun (a : Bool × _) => PMF.pure (decide (a.1 = decide (coin.val = 1)))) ?_
  refine congrArg
    (fun (h : (q : ACT.UnlinkQuery wordActTypes) →
      StateT (ActUnlinkSimState wordActCarriers × ActZKStore wordActCarriers) PMF
        (ACT.unlinkReply wordActTypes q)) =>
      ProbOracleComp.runWith h (A.toTyped n ck) (⟨[], [], [], []⟩, [])) ?_
  funext q st
  dsimp only [actUnlinkZKJoint]
  rw [ProbOracleComp.eval_runState]
  dsimp only [StateT.run]
  simp only [PMF.map]
  refine congrArg (fun p => PMF.bind p fun (x : (_ × _) × _) => PMF.pure (x.1.1, x.1.2, x.2))
    (congrArg (fun p => ProbOracleComp.runWith _ p st.2) ?_)
  refine congrFun (congrFun (congr (congrArg
    (actUnlinkSimStep (cfg.toTyped n ck) (decide (coin.val = 1))
      (ProbOracleComp.sample (cfg.toTyped n ck).nfSecretGen)
      (fun m => ProbOracleComp.query (spec := ActZKSpec wordActCarriers)
        (SecretOpeningZKQuery.commit m))) ?_) ?_) q) st.1
  · funext cid s
    exact congrArg _ (funext fun r => by rcases r with _ | (pf | pf) <;> rfl)
  · funext cidOld cidNew s aux
    exact congrArg _ (funext fun r => by rcases r with _ | (pf | pf) <;> rfl)

/-- Exact `PMF` law equality between `actZKWordGame` on `actUnlinkZKDistWord` and the
`cfg.com.keyGen n`-averaged typed `secretOpeningZKExperiment` on `actUnlinkZKDist`, in both the
real (`useSim = false`) and simulated (`useSim = true`) worlds. -/
theorem eval_actZKWordGame_actUnlinkZKDistWord_eq (cfg : WordActConfig)
    (zkReplyBound : ℕ → ℕ → ℕ) (A : WordActUnlinkAdversary) (useSim : Bool) (n qCap : ℕ)
    (hQ : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support,
      (A n ck).IsQueryBounded qCap)
    (hComCap : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support, ∀ cid < qCap,
      ∀ (m : ActComMsg (List Bool) (List Bool)) (r : List Bool),
        r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
        (encProd encNat encBits (cid, cfg.com.eval n ck (encActComMsg m) r)).length ≤
          zkReplyBound n (ck.length + (encActZKQuery (.commit m)).length))
    (hIssCap : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support,
      ∀ (cid : ℕ) (stmt : ActIssueStmt (List Bool) (List Bool)) (nfSec r pf : List Bool),
        nfSec ∈ (ProbComp.eval (cfg.nfSecretGen n)).support →
        r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
        (pf ∈ (ProbComp.eval (cfg.issueSys.prove n ck (encActIssueStmt stmt)
            (encActIssueWit ⟨nfSec, r⟩))).support ∨
         pf ∈ (ProbComp.eval (cfg.issueSys.simulate n ck (encActIssueStmt stmt))).support) →
        (encSilentOption encActZKProof (some (.inl pf))).length ≤
          zkReplyBound n (ck.length +
            (encActZKQuery (.prove [cid] (.inl stmt) (.inl ()))).length))
    (hSpCap : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support,
      ∀ (cidOld cidNew : ℕ)
        (stmt : ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
        (aux : ActSpendAux wordActCarriers)
        (nfOld rOld nfNew rNew pf : List Bool) (tOld tNew : ℕ),
        nfOld ∈ (ProbComp.eval (cfg.nfSecretGen n)).support →
        rOld ∈ (ProbComp.eval (cfg.com.openSample n)).support →
        tOld ≤ cfg.maxCredit n →
        nfNew ∈ (ProbComp.eval (cfg.nfSecretGen n)).support →
        rNew ∈ (ProbComp.eval (cfg.com.openSample n)).support →
        tNew ≤ cfg.maxCredit n →
        (pf ∈ (ProbComp.eval (cfg.spendSys.prove n ck (encActSpendStmt stmt)
            (encActSpendWit ⟨nfOld, tOld, rOld, aux.x, aux.isInit, aux.c, aux.s,
              nfNew, tNew, rNew⟩))).support ∨
         pf ∈ (ProbComp.eval (cfg.spendSys.simulate n ck (encActSpendStmt stmt))).support) →
        (encSilentOption encActZKProof (some (.inr pf))).length ≤
          zkReplyBound n (ck.length +
            (encActZKQuery (.prove [cidOld, cidNew] (.inr stmt) (.inr aux))).length)) :
    actZKWordGame cfg (actUnlinkZKDistWord cfg zkReplyBound A) useSim n =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        ProbComp.eval (secretOpeningZKExperiment (cfg.toTyped n ck).mint.com
          (actCombinedSys (cfg.toTyped n ck)) actMkWit
          (actUnlinkZKDist (cfg.toTyped n ck) (A.toTyped n ck)) useSim) := by
  dsimp only [actZKWordGame]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ck hck => ?_
  rw [eval_actUnlinkZKDist_eq_runWith]
  simp only [secretOpeningZKExperiment, WordActZKDistinguisher.toTyped, actUnlinkZKDistWord,
    runActUnlinkSimWord, ProbComp.eval_map, ProbOracleComp.eval_runState,
    ProbOracleComp.runWith_simulate_eta, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_pure, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_run_interpret, pmf_norm, PMF.map, Prod.map, id_eq]
  refine congrArg _ (funext fun coin => ?_)
  have hcore := runWith_actUnlinkZKWord_eq_typed cfg zkReplyBound n ck (decide (coin.val = 1))
    useSim qCap A (hQ ck hck) (hComCap ck hck) (hIssCap ck hck) (hSpCap ck hck)
  have hmap := congrArg (PMF.map fun guess : Bool => decide (guess = decide (coin.val = 1))) hcore
  simp only [pmf_norm, PMF.map] at hmap
  refine Eq.trans ?_ hmap
  refine congrArg (fun p =>
    PMF.bind p fun (a : Bool × _) => PMF.pure (decide (a.1 = decide (coin.val = 1)))) ?_
  refine congrArg
    (fun (h : Unit × List Bool →
      StateT (ActUnlinkSimState wordActCarriers × ActZKStore wordActCarriers) PMF (List Bool)) =>
      ProbOracleComp.runWith h (A n ck) (⟨[], [], [], []⟩, [])) ?_
  funext req st
  refine congrArg (fun p => PMF.bind p fun (x : (_ × _) × _) => PMF.pure (x.1.1, x.1.2, x.2)) ?_
  refine congrArg (fun p => ProbOracleComp.runWith _ p st.2) ?_
  dsimp only [StateT.run]
  refine congrFun (congrFun (congr (congrArg
    (actUnlinkSimHandlerWord cfg n ck (decide (coin.val = 1))
      (queryActZKCommitWord zkReplyBound n ck)) ?_) ?_) req) st.1
  · funext cid s
    exact congrArg (fun f => f <$> _) (funext fun r => by rcases r with _ | (pf | pf) <;> rfl)
  · funext c1 c2 s aux
    exact congrArg (fun f => f <$> _) (funext fun r => by rcases r with _ | (pf | pf) <;> rfl)

end ZKDistinguisher

/-! ### 3. Certified word-level hiding program and `actUnlinkHideDistWord` -/

section HidingReduction

/-- Uniform strict oracle-PPT word-level adaptive multi-commitment adversary realizing
`actUnlinkHideProg`: extracts `ck := dropDelimited ckWord`, queries encoded real/dummy
`ActComMsg` pairs truncated to `comBound`, and runs the issuance/spend ZK simulators directly. -/
@[expose] def actUnlinkHideProgWord (cfg : WordActConfig) (comBound : ℕ → ℕ → ℕ)
    (dummyNfSec dummyCtx : ℕ → List Bool) (A : WordActUnlinkAdversary) :
    Commitment.WordMultiCommitAdversary :=
  fun n ckWord =>
    let ck := dropDelimited ckWord
    runActUnlinkSimWord cfg
      (fun n ck m =>
        let qWord := encProd encBits encBits
          (encActComMsg m, encActComMsg ⟨dummyNfSec n, dummyCtx n, 0⟩)
        (fun c => (0, c)) <$> List.take (comBound n (ck.length + qWord.length)) <$>
          ProbOracleComp.query ((), qWord))
      (fun n ck _ s =>
        some <$> ProbOracleComp.sample (cfg.issueSys.simulate n ck (encActIssueStmt s)))
      (fun n ck _ _ s _ =>
        some <$> ProbOracleComp.sample (cfg.spendSys.simulate n ck (encActSpendStmt s)))
      A n ck

private theorem actUnlinkHideCommit_support_length_le {comBound : ℕ → ℕ → ℕ}
    (hcomPoly : ComputableInPolyTime (fun p : ℕ × ℕ => comBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {dummyNfSec dummyCtx : ℕ → List Bool}
    (hdummyNf : ComputableInPolyTime dummyNfSec encUnary encBits)
    (hdummyCtx : ComputableInPolyTime dummyCtx encUnary encBits) :
    ∃ c d : ℕ, ∀ (n : ℕ) (ck : List Bool) (m : ActComMsg (List Bool) (List Bool))
      (r : ℕ × List Bool),
      r ∈ OracleComp.support (
        let qWord := encProd encBits encBits
          (encActComMsg m, encActComMsg ⟨dummyNfSec n, dummyCtx n, 0⟩)
        (fun c => (0, c)) <$> List.take (comBound n (ck.length + qWord.length)) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), qWord)) →
      (encNat r.1).length ≤ c * (n + ck.length + (encActComMsg m).length + 1) ^ d ∧
      r.2.length ≤ c * (n + ck.length + (encActComMsg m).length + 1) ^ d := by
  obtain ⟨cB, dB, hB⟩ := hcomPoly.polyBounded.exists_le
  obtain ⟨cN, dN, hN⟩ := hdummyNf.polyBounded_length.exists_le
  obtain ⟨cC, dC, hC⟩ := hdummyCtx.polyBounded_length.exists_le
  simp only [encUnary_apply, List.length_replicate, encBits_apply] at hN hC
  let dM := max dN dC + 1
  let cM := 2 * cN + 2 * cC + 12
  refine ⟨cB * cM ^ dB + 1, dM * dB, fun n ck m r hr => ?_⟩
  supp_cases hr [OracleComp.support] with ⟨raw, hraw, rfl⟩
  obtain ⟨w, _, rfl⟩ := hraw
  let base := n + ck.length + (encActComMsg m).length + 1
  have hBasePos : 1 ≤ base := by dsimp only [base]; omega
  have hNfLe : (dummyNfSec n).length ≤ cN * base ^ dM := by
    refine (hN n).trans ?_
    exact Nat.mul_le_mul_left cN ((Nat.pow_le_pow_left (by dsimp only [base]; omega) dN).trans
      (Nat.pow_le_pow_right hBasePos (by dsimp only [dM]; omega)))
  have hCtxLe : (dummyCtx n).length ≤ cC * base ^ dM := by
    refine (hC n).trans ?_
    exact Nat.mul_le_mul_left cC ((Nat.pow_le_pow_left (by dsimp only [base]; omega) dC).trans
      (Nat.pow_le_pow_right hBasePos (by dsimp only [dM]; omega)))
  have hZeroLen : (encNat 0).length = 0 := rfl
  have hDmLen : (encActComMsg ⟨dummyNfSec n, dummyCtx n, 0⟩).length ≤
      2 * (dummyNfSec n).length + 2 * (dummyCtx n).length + 5 := by
    enc_len [encActComMsg_apply]
  have hQlen : (encProd encBits encBits
      (encActComMsg m, encActComMsg ⟨dummyNfSec n, dummyCtx n, 0⟩)).length ≤
      2 * (encActComMsg m).length + 2 + (encActComMsg ⟨dummyNfSec n, dummyCtx n, 0⟩).length := by
    enc_len
  have hEncIn : (encProd encUnary encUnary
      (n, ck.length + (encProd encBits encBits
        (encActComMsg m, encActComMsg ⟨dummyNfSec n, dummyCtx n, 0⟩)).length)).length + 1 ≤
      cM * base ^ dM := by
    have hEL : (encProd encUnary encUnary
        (n, ck.length + (encProd encBits encBits
          (encActComMsg m, encActComMsg ⟨dummyNfSec n, dummyCtx n, 0⟩)).length)).length ≤
        2 * n + 2 + (ck.length + (encProd encBits encBits
          (encActComMsg m, encActComMsg ⟨dummyNfSec n, dummyCtx n, 0⟩)).length) := by enc_len
    have hBasePow : base ≤ base ^ dM :=
      Nat.le_self_pow (by dsimp only [dM]; omega) base
    have h1Pow : 1 ≤ base ^ dM := Nat.one_le_pow _ _ hBasePos
    dsimp only [cM]
    calc _ ≤ 2 * base + 2 * (dummyNfSec n).length + 2 * (dummyCtx n).length + 10 := by
            dsimp only [base]; omega
      _ ≤ 2 * base ^ dM + 2 * (cN * base ^ dM) + 2 * (cC * base ^ dM) + 10 * base ^ dM := by
            omega
      _ = (2 * cN + 2 * cC + 12) * base ^ dM := by ring
  have hTake : (List.take (comBound n (ck.length + (encProd encBits encBits
      (encActComMsg m, encActComMsg ⟨dummyNfSec n, dummyCtx n, 0⟩)).length)) w).length ≤
      (cB * cM ^ dB + 1) * base ^ (dM * dB) := by
    calc _ ≤ comBound n _ := List.length_take_le _ _
      _ ≤ cB * ((encProd encUnary encUnary (n, _)).length + 1) ^ dB := hB (n, _)
      _ ≤ cB * (cM * base ^ dM) ^ dB :=
          Nat.mul_le_mul_left cB (Nat.pow_le_pow_left hEncIn dB)
      _ = cB * cM ^ dB * base ^ (dM * dB) := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
      _ ≤ (cB * cM ^ dB + 1) * base ^ (dM * dB) :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
  exact ⟨by rw [hZeroLen]; exact Nat.zero_le _, hTake⟩

/-- `actUnlinkHideProgWord` is uniform strict oracle PPT whenever `comBound`, `dummyNfSec`,
`dummyCtx` are polynomial-time computable and `A` is uniform strict oracle PPT. -/
theorem isOraclePPT_actUnlinkHideProgWord (cfg : WordActConfig)
    {comBound : ℕ → ℕ → ℕ}
    (hcomPoly : ComputableInPolyTime (fun p : ℕ × ℕ => comBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {dummyNfSec dummyCtx : ℕ → List Bool}
    (hdummyNf : ComputableInPolyTime dummyNfSec encUnary encBits)
    (hdummyCtx : ComputableInPolyTime dummyCtx encUnary encBits)
    {A : WordActUnlinkAdversary} (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (actUnlinkHideProgWord cfg comBound dummyNfSec dummyCtx A) := by
  have hCom : IsOraclePPTOn (encProd (encProd encUnary encBits) encActComMsg)
      (encProd encNat encBits)
      (fun p =>
        let qWord := encProd encBits encBits
          (encActComMsg p.2, encActComMsg ⟨dummyNfSec p.1.1, dummyCtx p.1.1, 0⟩)
        (fun c => (0, c)) <$> List.take (comBound p.1.1 (p.1.2.length + qWord.length)) <$>
          ProbOracleComp.query ((), qWord)) := by
    let encIn := encProd (encProd encUnary encBits) encActComMsg
    have hq : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × ActComMsg (List Bool) (List Bool) =>
          encProd encBits encBits
            (encActComMsg p.2, encActComMsg ⟨dummyNfSec p.1.1, dummyCtx p.1.1, 0⟩))
        encIn encBits := by
      have h1 : ComputableInPolyTime
          (fun p : (ℕ × List Bool) × ActComMsg (List Bool) (List Bool) =>
            (encActComMsg p.2, encActComMsg ⟨dummyNfSec p.1.1, dummyCtx p.1.1, 0⟩))
          encIn (encProd encBits encBits) := by
        have hm1 : ComputableInPolyTime
            (fun p : (ℕ × List Bool) × ActComMsg (List Bool) (List Bool) => encActComMsg p.2)
            encIn encBits :=
          (ComputableInPolyTime.of_eq (f := encActComMsg) (encIn := encActComMsg)
            (encOut := encBits) fun _ => rfl).comp (by fun_prop)
        have hdm : ComputableInPolyTime
            (fun p : (ℕ × List Bool) × ActComMsg (List Bool) (List Bool) =>
              (⟨dummyNfSec p.1.1, dummyCtx p.1.1, 0⟩ : ActComMsg (List Bool) (List Bool)))
            encIn encActComMsg := by
          dsimp only [encIn]; realize_ppt
        have hm2 : ComputableInPolyTime
            (fun p : (ℕ × List Bool) × ActComMsg (List Bool) (List Bool) =>
              encActComMsg ⟨dummyNfSec p.1.1, dummyCtx p.1.1, 0⟩)
            encIn encBits :=
          (ComputableInPolyTime.of_eq (f := encActComMsg) (encIn := encActComMsg)
            (encOut := encBits) fun _ => rfl).comp hdm
        exact hm1.prod hm2
      exact (ComputableInPolyTime.of_eq (f := encProd encBits encBits)
        (encIn := encProd encBits encBits) (encOut := encBits) fun _ => rfl).comp h1
    have hlim : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × ActComMsg (List Bool) (List Bool) =>
          comBound p.1.1 (p.1.2.length + (encProd encBits encBits
            (encActComMsg p.2, encActComMsg ⟨dummyNfSec p.1.1, dummyCtx p.1.1, 0⟩)).length))
        encIn encUnary := by
      have hlen1 : ComputableInPolyTime
          (fun p : (ℕ × List Bool) × ActComMsg (List Bool) (List Bool) => p.1.2.length)
          encIn encUnary :=
        ComputableInPolyTime.length_bits.comp (by fun_prop)
      have hlen2 : ComputableInPolyTime
          (fun p : (ℕ × List Bool) × ActComMsg (List Bool) (List Bool) =>
            (encProd encBits encBits
              (encActComMsg p.2, encActComMsg ⟨dummyNfSec p.1.1, dummyCtx p.1.1, 0⟩)).length)
          encIn encUnary :=
        ComputableInPolyTime.length_bits.comp hq
      have hsum : ComputableInPolyTime
          (fun p : (ℕ × List Bool) × ActComMsg (List Bool) (List Bool) =>
            p.1.2.length + (encProd encBits encBits
              (encActComMsg p.2, encActComMsg ⟨dummyNfSec p.1.1, dummyCtx p.1.1, 0⟩)).length)
          encIn encUnary := by fun_prop
      exact hcomPoly.comp ((by fun_prop : ComputableInPolyTime (fun p => p.1.1) encIn encUnary).prod
        hsum)
    have hqt := IsOraclePPTOn.query_take () hq hlim
    have hpair : ComputableInPolyTime (fun c : List Bool => ((0 : ℕ), c))
        encBits (encProd encNat encBits) := by
      realize_ppt
    exact (hqt.map hpair).congr fun p _ oracle s => by
      simp only [ProbOracleComp.runWith_map, PMF.map_comp, Function.comp_def]
  have hIss : IsOraclePPTOn (Operation := Unit)
      (encProd (encProd encUnary encBits) (encProd encNat encActIssueStmt))
      (encSilentOption encBits)
      (fun p => some <$> ProbOracleComp.sample
        (cfg.issueSys.simulate p.1.1 p.1.2 (encActIssueStmt p.2.2))) := by
    have hstmt : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × ℕ × ActIssueStmt (List Bool) (List Bool) =>
          encActIssueStmt p.2.2)
        (encProd (encProd encUnary encBits) (encProd encNat encActIssueStmt)) encBits :=
      (ComputableInPolyTime.of_eq (f := encActIssueStmt) (encIn := encActIssueStmt)
        (encOut := encBits) fun _ => rfl).comp (by fun_prop)
    have hsim := cfg.issueSys.isPPTOn_simulate_comp
      (by fun_prop : ComputableInPolyTime (fun p => p.1.1) _ encUnary)
      (by fun_prop : ComputableInPolyTime (fun p => p.1.2) _ encBits) hstmt
    exact ((hsim.isOraclePPTOn (Operation := Unit)).map (by realize_ppt)).congr fun _ _ _ _ => rfl
  have hSp : IsOraclePPTOn (Operation := Unit)
      (encProd (encProd encUnary encBits)
        (encProd encNat (encProd encNat (encProd encActSpendStmt encActSpendAux))))
      (encSilentOption encBits)
      (fun p => some <$> ProbOracleComp.sample
        (cfg.spendSys.simulate p.1.1 p.1.2 (encActSpendStmt p.2.2.2.1))) := by
    have hstmt : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × ℕ × ℕ ×
            ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) ×
            ActSpendAux wordActCarriers =>
          encActSpendStmt p.2.2.2.1)
        (encProd (encProd encUnary encBits)
          (encProd encNat (encProd encNat (encProd encActSpendStmt encActSpendAux)))) encBits :=
      (ComputableInPolyTime.of_eq (f := encActSpendStmt) (encIn := encActSpendStmt)
        (encOut := encBits) fun _ => rfl).comp (by fun_prop)
    have hsim := cfg.spendSys.isPPTOn_simulate_comp
      (by fun_prop : ComputableInPolyTime (fun p => p.1.1) _ encUnary)
      (by fun_prop : ComputableInPolyTime (fun p => p.1.2) _ encBits) hstmt
    exact ((hsim.isOraclePPTOn (Operation := Unit)).map (by realize_ppt)).congr fun _ _ _ _ => rfl
  obtain ⟨cCom, dCom, hComLen⟩ := actUnlinkHideCommit_support_length_le hcomPoly hdummyNf hdummyCtx
  have hbase := isOraclePPTOn_runActUnlinkSimWord cfg
    (doIssueProve := fun n ck _ s =>
      some <$> ProbOracleComp.sample (cfg.issueSys.simulate n ck (encActIssueStmt s)))
    (doSpendProve := fun n ck _ _ s _ =>
      some <$> ProbOracleComp.sample (cfg.spendSys.simulate n ck (encActSpendStmt s)))
    hCom hIss hSp hComLen hA
  exact (hbase.on.preprocess
    ((ComputableInPolyTime.fst encUnary encBits).prod
      (ComputableInPolyTime.dropDelimited.comp
        (ComputableInPolyTime.snd encUnary encBits)))).isOraclePPT

/-- `actUnlinkHideProgWord` makes at most `Q` commitment queries whenever `A n ck` makes at most
`Q` queries. -/
theorem actUnlinkHideProgWord_isQueryBounded (cfg : WordActConfig) (comBound : ℕ → ℕ → ℕ)
    (dummyNfSec dummyCtx : ℕ → List Bool) (A : WordActUnlinkAdversary)
    (n : ℕ) (ck : List Bool) {Q : ℕ} (hQ : (A n ck).IsQueryBounded Q) :
    (actUnlinkHideProgWord cfg comBound dummyNfSec dummyCtx A n
      (cfg.com.toCommitmentScheme.encodeKey (n, ck))).IsQueryBounded Q := by
  have hdrop : dropDelimited (cfg.com.toCommitmentScheme.encodeKey (n, ck)) = ck := by
    simp only [WordOpeningCommitment.toCommitmentScheme, dropDelimited_encProd_encBits]
  dsimp only [actUnlinkHideProgWord]
  rw [hdrop]
  simpa only [Nat.add_zero, Nat.one_mul] using
    runActUnlinkSimWord_isQueryBounded cfg (kc := 1) (kp := 0)
      (fun _ _ _ => (OracleComp.isCostBounded_map_iff ..).mpr
        ((OracleComp.isCostBounded_map_iff ..).mpr (ProbOracleComp.IsQueryBounded.query _)))
      (fun _ _ _ _ => (OracleComp.isCostBounded_map_iff ..).mpr
        (ProbOracleComp.isCostBounded_sample _ _))
      (fun _ _ _ _ _ _ => (OracleComp.isCostBounded_map_iff ..).mpr
        (ProbOracleComp.isCostBounded_sample _ _))
      A n ck hQ

/-- Uniform strict-PPT two-stage commitment-hiding reduction realizing `actUnlinkHideDist` via
`Commitment.slotHidingReductionWord` over `wordOpenCommit cfg.com`. -/
@[expose] noncomputable def actUnlinkHideDistWord (cfg : WordActConfig) (Q : ℕ → ℕ)
    (k : ℕ) (Control : Type)
    (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ) : Encryption.WordAdversary :=
  Commitment.slotHidingReductionWord (wordOpenCommit cfg.com) Q k Control machine c d

/-- `actUnlinkHideDistWord` is a uniform strict-PPT `Encryption.WordAdversary` whenever `Q` is
unary polynomial-time computable. -/
theorem isPPT_actUnlinkHideDistWord (cfg : WordActConfig) {Q : ℕ → ℕ}
    (hQ_poly : ComputableInPolyTime Q encUnary encUnary)
    (k : ℕ) (Control : Type) [Finite Control]
    (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ) :
    Encryption.WordAdversary.IsPPT (actUnlinkHideDistWord cfg Q k Control machine c d) :=
  Commitment.isPPT_slotHidingReductionWord (isPPTOn_wordOpenCommit cfg.com) hQ_poly
    k Control machine c d

private lemma runWith_liftBind_inl_act {Query State α : Type} {spec : Query → Type}
    (oracle : (q : Query) → StateT State PMF (spec q))
    (m : ℕ) (cont : Fin (m + 1) → ProbOracleComp spec α) (s : State) :
    ProbOracleComp.runWith oracle
      (PFunctor.FreeM.liftBind (Sum.inl m) cont) s =
      (ProbComp.unifOracle m).bind fun x => ProbOracleComp.runWith oracle (cont x) s := by
  simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret, PFunctor.FreeM.liftM,
    OracleComp.sumHandler, StateT.run_bind, StateT.run_lift, PMF.monad_bind_eq_bind,
    PMF.bind_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]

private lemma runWith_liftBind_inr_act {Query State α : Type} {spec : Query → Type}
    (oracle : (q : Query) → StateT State PMF (spec q))
    (q : Query) (cont : spec q → ProbOracleComp spec α) (s : State) :
    ProbOracleComp.runWith oracle
      (PFunctor.FreeM.liftBind (Sum.inr q) cont) s =
      (oracle q s).bind fun p => ProbOracleComp.runWith oracle (cont p.1) p.2 := by
  simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret, PFunctor.FreeM.liftM,
    OracleComp.sumHandler, StateT.run_bind, PMF.monad_bind_eq_bind]
  rfl

private theorem eval_pauseAtSlot_eq_runWith_hybrid_gen {K Msg Com Open : Type}
    (T : Commitment.Scheme K Msg Com Open) (key : K) (defaultMsg : Msg)
    (prog : ProbOracleComp (fun _ : MessagePair Msg => Com) Bool) (b : Bool) :
    ∀ (idx slot : ℕ), idx ≤ slot →
      ProbComp.eval (do
        let (p, cont) ← pauseAtSlot T key defaultMsg prog (slot - idx)
        let c ← T.commitment key (p.select b)
        match cont with
        | .done res => pure res
        | .paused resume => resume c) =
      (ProbOracleComp.runWith
        (fun (p : MessagePair Msg) (i : ℕ) =>
          (ProbComp.eval (T.commitment key
            (if i < (if b then slot + 1 else slot) then p.msg₁ else p.msg₀))).map (·, i + 1))
        prog idx).map Prod.fst := by
  induction prog with
  | pure res =>
    intro idx slot _
    simp only [pauseAtSlot, pmf_norm, PMF.bind_const]
    exact (PMF.pure_map Prod.fst (res, idx)).symm
  | liftBind q cont ih =>
    intro idx slot hle
    cases q with
    | inl m =>
      simp only [pauseAtSlot, bind_assoc, ProbComp.eval_bind, ProbComp.eval_unifFin,
        runWith_liftBind_inl_act, PMF.map_bind]
      exact congrArg _ (funext fun x => by
        simpa only [ProbComp.eval_bind] using ih x idx slot hle)
    | inr p =>
      by_cases hlt : idx < slot
      · have hsub : slot - idx = (slot - (idx + 1)) + 1 := by omega
        have hcut : idx < (if b then slot + 1 else slot) := by
          cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
        simp only [hsub, pauseAtSlot, bind_assoc, ProbComp.eval_bind, runWith_liftBind_inr_act,
          hcut, ↓reduceIte, PMF.bind_map, PMF.map_bind, Function.comp_def]
        exact congrArg _ (funext fun c => by
          simpa only [ProbComp.eval_bind] using ih c (idx + 1) slot (by omega))
      · have heq : idx = slot := by omega
        subst heq
        have hsel : (if idx < (if b then idx + 1 else idx) then p.msg₁ else p.msg₀) =
            p.select b := by cases b <;> simp
        simp only [Nat.sub_self, pauseAtSlot, pure_bind, ProbComp.eval_bind,
          runWith_liftBind_inr_act, hsel, PMF.bind_map, PMF.map_bind, Function.comp_def]
        refine congrArg _ (funext fun c => ?_)
        have htail : ∀ (q' : ProbOracleComp (fun _ : MessagePair Msg => Com) Bool) (j : ℕ),
            idx < j →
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
                OracleComp.sumHandler, ProbComp.eval_bind, ProbComp.eval_unifFin,
                runWith_liftBind_inl_act, PMF.map_bind]
              exact congrArg _ (funext fun x => ihq x j hj)
            | inr r =>
              have hnc : ¬ j < (if b then idx + 1 else idx) := by
                cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
              simp only [ProbOracleComp.run, OracleComp.interpret, PFunctor.FreeM.liftM,
                OracleComp.sumHandler, ProbComp.eval_bind, runWith_liftBind_inr_act, hnc,
                ↓reduceIte, PMF.bind_map, PMF.map_bind, Function.comp_def]
              exact congrArg _ (funext fun z => ihq z (j + 1) (by omega))
        exact htail (cont c) (idx + 1) (Nat.lt_succ_self idx)

private lemma runWith_actUnlinkHide_eq_typed (cfg : WordActConfig) (comBound : ℕ → ℕ → ℕ)
    (dummyNfSec dummyCtx : ℕ → List Bool) (A : WordActUnlinkAdversary)
    (n : ℕ) (ck : List Bool) (cutoff : ℕ)
    (hComCap : ∀ (m : ActComMsg (List Bool) (List Bool)) (r : List Bool),
      r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
      let dm : ActComMsg (List Bool) (List Bool) := ⟨dummyNfSec n, dummyCtx n, 0⟩
      let qLen := (encProd encBits encBits (encActComMsg m, encActComMsg dm)).length
      (cfg.com.eval n ck (encActComMsg m) r).length ≤ comBound n (ck.length + qLen) ∧
      (cfg.com.eval n ck (encActComMsg dm) r).length ≤ comBound n (ck.length + qLen)) :
    let T := Commitment.typedCommitmentScheme cfg.com.toCommitmentScheme
      (wordOpenKeyGen cfg.com) (wordOpenCommit cfg.com) n
    (ProbOracleComp.runWith
      (fun (p : MessagePair (List Bool)) (i : ℕ) =>
        (ProbComp.eval (T.commitment (n, ck)
          (if i < cutoff then p.msg₁ else p.msg₀))).map (·, i + 1))
      ((actUnlinkHideProgWord cfg comBound dummyNfSec dummyCtx A).toTyped
        cfg.com.toCommitmentScheme n (n, ck)) 0).map Prod.fst =
    (ProbOracleComp.runWith
      (fun (p : MessagePair (ActComMsg (List Bool) (List Bool))) (i : ℕ) =>
        (ProbComp.eval ((cfg.toTyped n ck).mint.com.toCommitmentScheme.commitment ()
          (if i < cutoff then p.msg₁ else p.msg₀))).map (·, i + 1))
      (actUnlinkHideProg (cfg.toTyped n ck) (dummyNfSec n) (dummyCtx n)
        (A.toTyped n ck)) 0).map Prod.fst := by
  intro T
  have hdrop : dropDelimited (cfg.com.toCommitmentScheme.encodeKey (n, ck)) = ck := by
    simp only [WordOpeningCommitment.toCommitmentScheme, dropDelimited_encProd_encBits]
  simp only [Commitment.WordMultiCommitAdversary.toTyped, actUnlinkHideProgWord, hdrop,
    runActUnlinkSimWord, actUnlinkHideProg, WordActUnlinkAdversary.toTyped,
    ProbOracleComp.runWith_simulate_eta, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_pure, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ProbOracleComp.simulateState, ProbOracleComp.runWith_run_interpret, pmf_norm,
    Prod.map_apply, id_eq]
  refine congrArg _ (funext fun coin => ?_)
  refine congrArg (PMF.map _) ?_
  refine congrArg
    (fun (h : Unit × List Bool → StateT (ActUnlinkSimState wordActCarriers × ℕ) PMF (List Bool)) =>
      ProbOracleComp.runWith h (A n ck) (⟨[], [], [], []⟩, 0))
    (funext fun req => funext fun ⟨sim, idx⟩ => ?_)
  dsimp only [StateT.run, actUnlinkSimHandlerWord]
  generalize actUnlinkQueryDecoder.decode req.2 = q
  have hComStep (m : ActComMsg (List Bool) (List Bool)) (j : ℕ) :
      ProbOracleComp.runWith
        (fun (req : Unit × List Bool) (i : ℕ) =>
          (ProbComp.eval (T.commitment (n, ck)
            (if i < cutoff then dropDelimited req.2 else undelimit req.2))).map (·, i + 1))
        ((fun c => (0, c)) <$>
          List.take (comBound n (ck.length + (encProd encBits encBits
            (encActComMsg m, encActComMsg ⟨dummyNfSec n, dummyCtx n, 0⟩)).length)) <$>
          ProbOracleComp.query ((), encProd encBits encBits
            (encActComMsg m, encActComMsg ⟨dummyNfSec n, dummyCtx n, 0⟩))) j =
      ProbOracleComp.runWith
        (fun (p : MessagePair (ActComMsg (List Bool) (List Bool))) (i : ℕ) =>
          (ProbComp.eval ((cfg.toTyped n ck).mint.com.toCommitmentScheme.commitment ()
            (if i < cutoff then p.msg₁ else p.msg₀))).map (·, i + 1))
        ((0, ·) <$> ProbOracleComp.query ⟨m, ⟨dummyNfSec n, dummyCtx n, 0⟩⟩) j := by
    simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, T,
      Commitment.typedCommitmentScheme, Commitment.Scheme.commitment, wordOpenCommit,
      WordOpeningCommitment.toCommitmentScheme, WordActConfig.toTyped, actBlindComOfWord,
      blindComOfWord, BlindCom.toCommitmentScheme, Decoder.decode_enc,
      undelimit_encProd_encBits, dropDelimited_encProd_encBits, pmf_norm, PMF.map,
      Prod.map_apply, id_eq]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
    obtain ⟨h0, h1⟩ := hComCap m r hr
    by_cases hlt : j < cutoff
    · simp only [hlt, ↓reduceIte, List.take_of_length_le h1]
    · simp only [hlt, ↓reduceIte, List.take_of_length_le h0]
  cases q with
  | issueStart pk c₀ ctxIss =>
    dsimp only [actUnlinkSimStep]
    by_cases hc : 0 < c₀ ∧ c₀ ≤ (cfg.toTyped n ck).maxCredit
    · simp only [decide_eq_true hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [ProbOracleComp.runWith_map]
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, pmf_norm]
      refine congrArg _ (funext fun nfSec => ?_)
      rw [hComStep]
      simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample,
        ProbOracleComp.runWith_pure, pmf_norm, Prod.map, id_eq]
      rfl
    · simp only [decide_eq_false hc, Bool.not_false, ↓reduceIte, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_pure, pmf_norm, Prod.map, id_eq]
  | issueFinish iid resp =>
    dsimp only [actUnlinkSimStep]
    rcases sim.issPending[iid]? with _ | _ | pi <;> dsimp only <;>
      try (simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, pmf_norm,
        Prod.map, id_eq]; done)
    split_ifs <;> simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, pmf_norm,
      Prod.map, id_eq]
  | spend tid chal debit =>
    dsimp only [actUnlinkSimStep]
    rcases sim.pool[tid]? with _ | _ | pt <;> dsimp only <;>
      try (simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, pmf_norm,
        Prod.map, id_eq]; done)
    by_cases hc : 0 < debit ∧ debit ≤ pt.bal
    · simp only [decide_eq_true hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [ProbOracleComp.runWith_map]
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, pmf_norm]
      refine congrArg _ (funext fun nfSecNext => ?_)
      rw [hComStep]
      simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample,
        ProbOracleComp.runWith_pure, pmf_norm, Prod.map, id_eq]
      rfl
    · simp only [decide_eq_false hc, Bool.not_false, ↓reduceIte, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_pure, pmf_norm, Prod.map, id_eq]
  | finalizeSpend psid resp =>
    dsimp only [actUnlinkSimStep]
    rcases sim.spendPending[psid]? with _ | _ | pps <;> dsimp only <;>
      try (simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, pmf_norm,
        Prod.map, id_eq]; done)
    split_ifs <;> simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, pmf_norm,
      Prod.map, id_eq]
  | pair tid0 tid1 =>
    dsimp only [actUnlinkSimStep]
    by_cases htid : tid0 = tid1
    · simp only [decide_eq_true htid, ↓reduceIte, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_pure, pmf_norm, Prod.map, id_eq]
    · simp only [decide_eq_false htid, Bool.false_eq_true, ↓reduceIte]
      rcases sim.pool[tid0]? with _ | _ | pt0 <;> rcases sim.pool[tid1]? with _ | _ | pt1 <;>
        dsimp only <;>
        try (simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, pmf_norm,
          Prod.map, id_eq]; done)
      by_cases hcond : pt0.pk = pt1.pk ∧ pt0.tok.ctxIss = pt1.tok.ctxIss
      · simp only [decide_eq_true hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, pmf_norm, Prod.map, id_eq]
      · simp only [decide_eq_false hcond, Bool.not_false, ↓reduceIte,
          ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, pmf_norm, Prod.map, id_eq]
  | pairSpend pid slot chal debit =>
    dsimp only [actUnlinkSimStep]
    rcases sim.pairs[pid]? with _ | cp <;> dsimp only
    · simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, pmf_norm,
        Prod.map, id_eq]
    · simp only [ActUnlinkSimPair.match_slot]
      rcases (cp.getSlot slot).status with tok | p <;> dsimp only
      · by_cases hc : 0 < debit ∧ debit ≤ (cp.getSlot slot).bal0 ∧ debit ≤ (cp.getSlot slot).bal1
        · simp only [decide_eq_true hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [ProbOracleComp.runWith_map]
          simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, pmf_norm]
          refine congrArg _ (funext fun nfSecNext => ?_)
          rw [hComStep]
          simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample,
            ProbOracleComp.runWith_pure, pmf_norm, Prod.map, id_eq]
          rfl
        · simp only [decide_eq_false hc, Bool.not_false, ↓reduceIte, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_pure, pmf_norm, Prod.map, id_eq]
      · simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, pmf_norm,
          Prod.map, id_eq]
  | pairFinalize pid slot resp =>
    dsimp only [actUnlinkSimStep]
    rcases sim.pairs[pid]? with _ | cp <;> dsimp only
    · simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, pmf_norm,
        Prod.map, id_eq]
    · simp only [ActUnlinkSimPair.match_slot]
      rcases (cp.getSlot slot).status with tok | psp <;> dsimp only
      · simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, pmf_norm,
          Prod.map, id_eq]
      · split_ifs <;> simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
          pmf_norm, Prod.map, id_eq]

private lemma eval_actUnlinkHideDist_eq_slotHiding (cfg : WordActConfig) (comBound : ℕ → ℕ → ℕ)
    (dummyNfSec dummyCtx : ℕ → List Bool) (Q : ℕ → ℕ) (A : WordActUnlinkAdversary)
    (n : ℕ) (b : Bool)
    (hComCap : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support,
      ∀ (m : ActComMsg (List Bool) (List Bool)) (r : List Bool),
        r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
        let dm : ActComMsg (List Bool) (List Bool) := ⟨dummyNfSec n, dummyCtx n, 0⟩
        let qLen := (encProd encBits encBits (encActComMsg m, encActComMsg dm)).length
        (cfg.com.eval n ck (encActComMsg m) r).length ≤ comBound n (ck.length + qLen) ∧
        (cfg.com.eval n ck (encActComMsg dm) r).length ≤ comBound n (ck.length + qLen)) :
    let T := Commitment.typedCommitmentScheme cfg.com.toCommitmentScheme
      (wordOpenKeyGen cfg.com) (wordOpenCommit cfg.com) n
    ((ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
      ProbComp.eval ((cfg.toTyped n ck).mint.com.toCommitmentScheme.hidingExperiment
        (actUnlinkHideDist (cfg.toTyped n ck) (dummyNfSec n) (dummyCtx n) (Q n)
          (A.toTyped n ck)) b)) =
    ProbComp.eval (T.hidingExperiment
      (slotHidingReduction T [] (Q n)
        ((actUnlinkHideProgWord cfg comBound dummyNfSec dummyCtx A).toTyped
          cfg.com.toCommitmentScheme n)) b) := by
  intro T
  cases hQ : Q n with
  | zero =>
    simp only [Commitment.Scheme.hidingExperiment, lrExperiment, actUnlinkHideDist,
      slotHidingReduction_choose_zero, slotHidingReduction_guess_done, ↓reduceIte,
      pmf_norm, PMF.bind_const]
  | succ q =>
    have hTkey : ProbComp.eval T.keyGen = (ProbComp.eval (cfg.com.keyGen n)).map (n, ·) := by
      simp only [T, Commitment.typedCommitmentScheme, wordOpenKeyGen, ProbComp.eval_map]
    have hCkey (ck : List Bool) :
        ProbComp.eval (cfg.toTyped n ck).mint.com.toCommitmentScheme.keyGen = PMF.pure () := by
      simp only [WordActConfig.toTyped, BlindCom.toCommitmentScheme, ProbComp.eval_pure]
    simp only [Commitment.Scheme.hidingExperiment, lrExperiment, actUnlinkHideDist,
      slotHidingReduction_choose_succ, ↓reduceIte, hTkey, hCkey, pmf_norm, ProbComp.eval_unifFin]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ck hck => ?_
    refine congrArg _ (funext fun i => ?_)
    have hL := eval_pauseAtSlot_eq_runWith_hybrid_gen
      (cfg.toTyped n ck).mint.com.toCommitmentScheme () ⟨dummyNfSec n, dummyCtx n, 0⟩
      (actUnlinkHideProg (cfg.toTyped n ck) (dummyNfSec n) (dummyCtx n) (A.toTyped n ck))
      b 0 i.val (Nat.zero_le _)
    have hR := eval_pauseAtSlot_eq_runWith_hybrid_gen T (n, ck) []
      ((actUnlinkHideProgWord cfg comBound dummyNfSec dummyCtx A).toTyped
        cfg.com.toCommitmentScheme n (n, ck))
      b 0 i.val (Nat.zero_le _)
    simp only [Nat.sub_zero, pmf_norm] at hL hR
    have hguess (K Msg Com Open : Type) (S : Commitment.Scheme K Msg Com Open) (key : K)
        (dmsg : Msg) (P : K → ProbOracleComp (fun _ : MessagePair Msg => Com) Bool) :
        ((ProbComp.eval (pauseAtSlot S key dmsg (P key) i.val)).bind fun x =>
          (ProbComp.eval (S.commitment key (x.1.select b))).bind fun c =>
            ProbComp.eval ((slotHidingReduction S dmsg (q + 1) P).guess x.2 c)) =
        ((ProbComp.eval (pauseAtSlot S key dmsg (P key) i.val)).bind fun x =>
          (ProbComp.eval (S.commitment key (x.1.select b))).bind fun c =>
            ProbComp.eval (match x.2 with | .done res => pure res | .paused resume => resume c)) :=
      congrArg _ (funext fun ⟨_, cont⟩ => congrArg _ (funext fun c => by
        cases cont <;> simp [slotHidingReduction_guess_done, slotHidingReduction_guess_paused]))
    rw [hguess _ _ _ _ (cfg.toTyped n ck).mint.com.toCommitmentScheme ()
        ⟨dummyNfSec n, dummyCtx n, 0⟩
        (fun _ => actUnlinkHideProg (cfg.toTyped n ck) (dummyNfSec n) (dummyCtx n)
          (A.toTyped n ck)),
      hguess _ _ _ _ T (n, ck) []
        ((actUnlinkHideProgWord cfg comBound dummyNfSec dummyCtx A).toTyped
          cfg.com.toCommitmentScheme n),
      hL, hR]
    exact (runWith_actUnlinkHide_eq_typed cfg comBound dummyNfSec dummyCtx A n ck
      (if b then i.val + 1 else i.val) (hComCap ck hck)).symm

/-- Exact dyadic-scaled hiding-advantage equality between the `cfg.com.keyGen n`-averaged typed
`actUnlinkHideDist` hiding experiment and `cfg.com.toCommitmentScheme.hidingGame` on
`actUnlinkHideDistWord`, whenever `(machine, c, d)` is a saved-coin realization of
`actUnlinkHideProgWord` and `comBound` covers all commitment lengths. -/
theorem advantage_hidingGame_actUnlinkHideDistWord_eq (cfg : WordActConfig)
    (comBound : ℕ → ℕ → ℕ) (dummyNfSec dummyCtx : ℕ → List Bool)
    (Q : ℕ → ℕ) (A : WordActUnlinkAdversary)
    (k : ℕ) (Control : Type)
    (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ)
    (hreal : ∀ (n : ℕ) (ckWord : List Bool) (Store : Type)
      (oracle : Unit × List Bool → StateT Store PMF (List Bool)) (s : Store),
      ProbOracleComp.runWith oracle
          (encBool <$> actUnlinkHideProgWord cfg comBound dummyNfSec dummyCtx A n ckWord) s =
        (BitString.uniformList (c * ((encProd encUnary encBits (n, ckWord)).length + 1) ^ d)).bind
          fun coins => ProbOracleComp.runWith oracle
            (machine.runCoins (fun op w => ProbOracleComp.query (op, w)) coins
              (encProd encUnary encBits (n, ckWord))) s)
    (n : ℕ)
    (hComCap : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support,
      ∀ (m : ActComMsg (List Bool) (List Bool)) (r : List Bool),
        r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
        let dm : ActComMsg (List Bool) (List Bool) := ⟨dummyNfSec n, dummyCtx n, 0⟩
        let qLen := (encProd encBits encBits (encActComMsg m, encActComMsg dm)).length
        (cfg.com.eval n ck (encActComMsg m) r).length ≤ comBound n (ck.length + qLen) ∧
        (cfg.com.eval n ck (encActComMsg dm) r).length ≤ comBound n (ck.length + qLen)) :
    ((Q n : ℕ) : ℝ) *
      (Game.advantage
        ((ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
          ProbComp.eval ((cfg.toTyped n ck).mint.com.toCommitmentScheme.hidingExperiment
            (actUnlinkHideDist (cfg.toTyped n ck) (dummyNfSec n) (dummyCtx n) (Q n)
              (A.toTyped n ck)) false))
        ((ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
          ProbComp.eval ((cfg.toTyped n ck).mint.com.toCommitmentScheme.hidingExperiment
            (actUnlinkHideDist (cfg.toTyped n ck) (dummyNfSec n) (dummyCtx n) (Q n)
              (A.toTyped n ck)) true)) : ℝ) =
    ((dyadicSize (Q n) : ℕ) : ℝ) *
      (Game.advantage
        (cfg.com.toCommitmentScheme.hidingGame cfg.com.keyDist
          (actUnlinkHideDistWord cfg Q k Control machine c d) false n)
        (cfg.com.toCommitmentScheme.hidingGame cfg.com.keyDist
          (actUnlinkHideDistWord cfg Q k Control machine c d) true n) : ℝ) := by
  rw [eval_actUnlinkHideDist_eq_slotHiding cfg comBound dummyNfSec dummyCtx Q A n false hComCap,
    eval_actUnlinkHideDist_eq_slotHiding cfg comBound dummyNfSec dummyCtx Q A n true hComCap]
  simpa only [Experiment.advantage, actUnlinkHideDistWord, eval_wordOpenKeyGen] using
    Commitment.advantage_hidingGame_slotHidingReductionWord_eq
      cfg.com.toCommitmentScheme (wordOpenKeyGen cfg.com) (wordOpenCommit cfg.com)
      (eval_wordOpenCommit_eq cfg.com) (fun _ _ => trivial) [] Q
      (actUnlinkHideProgWord cfg comBound dummyNfSec dummyCtx A)
      k Control machine c d hreal n

private lemma eval_multiCommit_actUnlinkHideProgWord_eq (cfg : WordActConfig)
    (comBound : ℕ → ℕ → ℕ) (dummyNfSec dummyCtx : ℕ → List Bool) (A : WordActUnlinkAdversary)
    (n : ℕ) (b : Bool) (Q : ℕ)
    (hQ : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support, (A n ck).IsQueryBounded Q)
    (hComCap : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support,
      ∀ (m : ActComMsg (List Bool) (List Bool)) (r : List Bool),
        r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
        let dm : ActComMsg (List Bool) (List Bool) := ⟨dummyNfSec n, dummyCtx n, 0⟩
        let qLen := (encProd encBits encBits (encActComMsg m, encActComMsg dm)).length
        (cfg.com.eval n ck (encActComMsg m) r).length ≤ comBound n (ck.length + qLen) ∧
        (cfg.com.eval n ck (encActComMsg dm) r).length ≤ comBound n (ck.length + qLen)) :
    ProbComp.eval (multiCommitExperiment
      (Commitment.typedCommitmentScheme cfg.com.toCommitmentScheme
        (wordOpenKeyGen cfg.com) (wordOpenCommit cfg.com) n)
      ((actUnlinkHideProgWord cfg comBound dummyNfSec dummyCtx A).toTyped
        cfg.com.toCommitmentScheme n) b) =
    (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
      ProbComp.eval (multiCommitExperiment (cfg.toTyped n ck).mint.com.toCommitmentScheme
        (fun _ => actUnlinkHideProg (cfg.toTyped n ck) (dummyNfSec n) (dummyCtx n)
          (A.toTyped n ck)) b) := by
  let T := Commitment.typedCommitmentScheme cfg.com.toCommitmentScheme
    (wordOpenKeyGen cfg.com) (wordOpenCommit cfg.com) n
  change ProbComp.eval (multiCommitExperiment T _ b) = _
  have hrun_eq (K Msg Com Open : Type) (S : Commitment.Scheme K Msg Com Open) (key : K)
      (P : ProbOracleComp (fun _ : MessagePair Msg => Com) Bool) (cutoff : ℕ)
      (hcut : b = false ∧ cutoff = 0 ∨ b = true ∧ P.IsQueryBounded cutoff) :
      ProbComp.eval (ProbOracleComp.run P fun p => S.commitment key (p.select b)) =
        (ProbOracleComp.runWith
          (fun (p : MessagePair Msg) (i : ℕ) =>
            (ProbComp.eval (S.commitment key (if i < cutoff then p.msg₁ else p.msg₀))).map
              (·, i + 1)) P 0).map Prod.fst := by
    have hgen : ∀ (q : ProbOracleComp (fun _ : MessagePair Msg => Com) Bool) (idx : ℕ),
        (b = false ∧ cutoff ≤ idx ∨ b = true ∧ ∃ r, q.IsQueryBounded r ∧ idx + r ≤ cutoff) →
        ProbComp.eval (ProbOracleComp.run q fun p => S.commitment key (p.select b)) =
          (ProbOracleComp.runWith
            (fun (p : MessagePair Msg) (i : ℕ) =>
              (ProbComp.eval (S.commitment key (if i < cutoff then p.msg₁ else p.msg₀))).map
                (·, i + 1)) q idx).map Prod.fst := by
      intro q
      induction q with
      | pure a =>
        intro idx _
        exact (PMF.pure_map Prod.fst (a, idx)).symm
      | liftBind op cont ih =>
        intro idx hcond
        cases op with
        | inl m =>
          simp only [ProbOracleComp.run, OracleComp.interpret, PFunctor.FreeM.liftM,
            OracleComp.sumHandler, ProbComp.eval_bind, ProbComp.eval_unifFin,
            runWith_liftBind_inl_act, PMF.map_bind]
          refine congrArg _ (funext fun x => ih x idx ?_)
          rcases hcond with h0 | ⟨hb, r, hQr, hle⟩
          · exact Or.inl h0
          · exact Or.inr ⟨hb, r, (OracleComp.IsCostBounded.liftBind_iff.mp hQr).2 x, hle⟩
        | inr p =>
          have hsel : (if idx < cutoff then p.msg₁ else p.msg₀) = p.select b := by
            rcases hcond with ⟨rfl, hle⟩ | ⟨rfl, r, hQr, hle⟩
            · have hnc : ¬ idx < cutoff := by omega
              simp [hnc]
            · have hpos := (OracleComp.IsCostBounded.liftBind_iff.mp hQr).1
              simp only [Sum.elim_inr] at hpos
              have hlt : idx < cutoff := by omega
              simp [hlt]
          simp only [ProbOracleComp.run, OracleComp.interpret, PFunctor.FreeM.liftM,
            OracleComp.sumHandler, ProbComp.eval_bind, runWith_liftBind_inr_act, hsel,
            PMF.bind_map, PMF.map_bind, Function.comp_def]
          refine congrArg _ (funext fun c => ih c (idx + 1) ?_)
          rcases hcond with ⟨hb, hle⟩ | ⟨hb, r, hQr, hle⟩
          · exact Or.inl ⟨hb, by omega⟩
          · obtain ⟨hpos, hsub⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hQr
            simp only [Sum.elim_inr] at hpos hsub
            exact Or.inr ⟨hb, r - 1, hsub c, by omega⟩
    exact hgen P 0 (hcut.elim (fun ⟨hb, hc⟩ => Or.inl ⟨hb, by omega⟩)
      (fun ⟨hb, hq⟩ => Or.inr ⟨hb, cutoff, hq, by omega⟩))
  have hTkey : ProbComp.eval T.keyGen = (ProbComp.eval (cfg.com.keyGen n)).map (n, ·) := by
    simp only [T, Commitment.typedCommitmentScheme, wordOpenKeyGen, ProbComp.eval_map]
  have hCkey (ck : List Bool) :
      ProbComp.eval (cfg.toTyped n ck).mint.com.toCommitmentScheme.keyGen = PMF.pure () := by
    simp only [WordActConfig.toTyped, BlindCom.toCommitmentScheme, ProbComp.eval_pure]
  simp only [multiCommitExperiment, hTkey, hCkey, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ck hck => ?_
  have hQword : ((actUnlinkHideProgWord cfg comBound dummyNfSec dummyCtx A).toTyped
      cfg.com.toCommitmentScheme n (n, ck)).IsQueryBounded Q :=
    ProbOracleComp.IsQueryBounded.simulate
      (fun req : Unit × List Bool => ProbOracleComp.IsQueryBounded.query
        (spec := fun _ : MessagePair (List Bool) => List Bool)
        ⟨undelimit req.2, dropDelimited req.2⟩)
      (actUnlinkHideProgWord_isQueryBounded cfg comBound dummyNfSec dummyCtx A n ck (hQ ck hck))
  have hQtyped : (actUnlinkHideProg (cfg.toTyped n ck) (dummyNfSec n) (dummyCtx n)
      (A.toTyped n ck)).IsQueryBounded Q :=
    actUnlinkHideProg_queryBound (cfg.toTyped n ck) (dummyNfSec n) (dummyCtx n) (A.toTyped n ck)
      (ProbOracleComp.IsQueryBounded.simulate
        (fun req : Unit × List Bool =>
          (OracleComp.isCostBounded_map_iff ..).mpr (ProbOracleComp.IsQueryBounded.query _))
        (hQ ck hck))
  let cutoff := if b then Q else 0
  have hL := hrun_eq _ _ _ _ T (n, ck)
    ((actUnlinkHideProgWord cfg comBound dummyNfSec dummyCtx A).toTyped
      cfg.com.toCommitmentScheme n (n, ck)) cutoff
    (by cases b <;> [exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, hQword⟩])
  have hR := hrun_eq _ _ _ _ (cfg.toTyped n ck).mint.com.toCommitmentScheme ()
    (actUnlinkHideProg (cfg.toTyped n ck) (dummyNfSec n) (dummyCtx n) (A.toTyped n ck)) cutoff
    (by cases b <;> [exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, hQtyped⟩])
  rw [hL, hR]
  exact runWith_actUnlinkHide_eq_typed cfg comBound dummyNfSec dummyCtx A n ck cutoff
    (hComCap ck hck)

end HidingReduction

/-! ### 4. Polynomial bound existence, concrete bound, and asymptotic `ACT-UNLINK` theorem -/

section Security

private theorem exists_actUnlinkQueryBound (cfg : WordActConfig)
    {A : WordActUnlinkAdversary} (hA : IsOraclePPT encBool A) :
    ∃ Q : ℕ → ℕ, ComputableInPolyTime Q encUnary encUnary ∧
      ∀ n, ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support, (A n ck).IsQueryBounded (Q n) := by
  obtain ⟨cK, dK, hK⟩ := cfg.com.keyGen_ppt.length_le
  obtain ⟨cQ, dQ, hQ⟩ := hA.query_bounds
  simp only [encUnary_apply, List.length_replicate, encBits_apply] at hK
  let Q (n : ℕ) : ℕ := cQ * ((cK + 3) * (n + 1) ^ (dK + 1)) ^ dQ
  refine ⟨Q, ?_, fun n ck hck => ?_⟩
  · dsimp only [Q]; realize_ppt
  · have hckLen : ck.length ≤ cK * (n + 1) ^ dK := hK n ck hck
    have hpow : n + ck.length + 2 ≤ (cK + 3) * (n + 1) ^ (dK + 1) := by
      have h1 : (n + 1) ^ dK ≤ (n + 1) ^ (dK + 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ dK)
      have h2 : n + 1 ≤ (n + 1) ^ (dK + 1) :=
        Nat.le_self_pow (Nat.succ_ne_zero dK) (n + 1)
      have h3 : 1 ≤ (n + 1) ^ (dK + 1) := Nat.one_le_pow _ _ (Nat.succ_pos n)
      calc n + ck.length + 2 ≤ (n + 1) + cK * (n + 1) ^ dK + 1 := by omega
        _ ≤ (n + 1) ^ (dK + 1) + cK * (n + 1) ^ (dK + 1) + 1 * (n + 1) ^ (dK + 1) := by
            have := Nat.mul_le_mul_left cK h1; omega
        _ ≤ (cK + 3) * (n + 1) ^ (dK + 1) := by nlinarith
    exact (hQ n ck).1.mono (Nat.mul_le_mul_left cQ (Nat.pow_le_pow_left hpow dQ))

private theorem exists_actComBound (cfg : WordActConfig) :
    ∃ comBound : ℕ → ℕ → ℕ,
      ComputableInPolyTime (fun p : ℕ × ℕ => comBound p.1 p.2)
        (encProd encUnary encUnary) encUnary ∧
      ∀ n ck (m₀ m₁ : ActComMsg (List Bool) (List Bool)) (r : List Bool),
        r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
        let qLen := (encProd encBits encBits (encActComMsg m₀, encActComMsg m₁)).length
        (cfg.com.eval n ck (encActComMsg m₀) r).length ≤ comBound n (ck.length + qLen) ∧
        (cfg.com.eval n ck (encActComMsg m₁) r).length ≤ comBound n (ck.length + qLen) := by
  obtain ⟨cR, dR, hR⟩ := cfg.com.openSample_ppt.length_le
  obtain ⟨cE, dE, hE⟩ := cfg.com.eval_polyTime.polyBounded_length.exists_le
  simp only [encUnary_apply, List.length_replicate, encBits_apply] at hR hE
  let d1 := dR + 1
  let c1 := cR + 12
  let comBound (n L : ℕ) : ℕ := cE * (c1 * (n + L + 1) ^ d1) ^ dE
  refine ⟨comBound, ?_, fun n ck m₀ m₁ r hr => ?_⟩
  · dsimp only [comBound]; realize_ppt
  · have hq0 : (encActComMsg m₀).length ≤
        (encProd encBits encBits (encActComMsg m₀, encActComMsg m₁)).length := by enc_len
    have hq1 : (encActComMsg m₁).length ≤
        (encProd encBits encBits (encActComMsg m₀, encActComMsg m₁)).length := by enc_len
    have hrLen : r.length ≤ cR * (n + 1) ^ dR := hR n r hr
    have hbound_msg (msg : List Bool) (hmsg : msg.length ≤
        (encProd encBits encBits (encActComMsg m₀, encActComMsg m₁)).length) :
        (cfg.com.eval n ck msg r).length ≤
          comBound n (ck.length +
            (encProd encBits encBits (encActComMsg m₀, encActComMsg m₁)).length) := by
      let B := n + (ck.length +
        (encProd encBits encBits (encActComMsg m₀, encActComMsg m₁)).length) + 1
      have hBpos : 1 ≤ B := by dsimp only [B]; omega
      have hBPow : B ≤ B ^ d1 := Nat.le_self_pow (Nat.succ_ne_zero dR) B
      have hRPow : (n + 1) ^ dR ≤ B ^ d1 :=
        (Nat.pow_le_pow_left (by dsimp only [B]; omega) dR).trans
          (Nat.pow_le_pow_right hBpos (Nat.le_succ dR))
      have hInLen : (encSecWordTriple (n, ck, msg, r)).length + 1 ≤ c1 * B ^ d1 := by
        have hTL : (encSecWordTriple (n, ck, msg, r)).length ≤
            2 * n + 2 * ck.length + 2 * msg.length + r.length + 6 := by
          enc_len [encSecWordTriple]
        have h1Pow : 1 ≤ B ^ d1 := Nat.one_le_pow _ _ hBpos
        have := Nat.mul_le_mul_left cR hRPow
        dsimp only [c1]
        calc _ ≤ 2 * B + 2 * B + cR * (n + 1) ^ dR + 7 := by dsimp only [B]; omega
          _ ≤ 4 * B ^ d1 + cR * B ^ d1 + 8 * B ^ d1 := by omega
          _ = (cR + 12) * B ^ d1 := by ring
      exact (hE (n, ck, msg, r)).trans
        (Nat.mul_le_mul_left cE (Nat.pow_le_pow_left hInLen dE))
    exact ⟨hbound_msg _ hq0, hbound_msg _ hq1⟩

private theorem exists_actZKReplyBound (cfg : WordActConfig) {Q : ℕ → ℕ}
    (hQ_poly : ComputableInPolyTime Q encUnary encUnary) :
    ∃ zkReplyBound : ℕ → ℕ → ℕ,
      ComputableInPolyTime (fun p : ℕ × ℕ => zkReplyBound p.1 p.2)
        (encProd encUnary encUnary) encUnary ∧
      (∀ n ck cid, cid < Q n →
        ∀ (m : ActComMsg (List Bool) (List Bool)) (r : List Bool),
          r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
          (encProd encNat encBits (cid, cfg.com.eval n ck (encActComMsg m) r)).length ≤
            zkReplyBound n (ck.length + (encActZKQuery (.commit m)).length)) ∧
      (∀ n ck (cid : ℕ) (stmt : ActIssueStmt (List Bool) (List Bool)) (nfSec r pf : List Bool),
        nfSec ∈ (ProbComp.eval (cfg.nfSecretGen n)).support →
        r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
        (pf ∈ (ProbComp.eval (cfg.issueSys.prove n ck (encActIssueStmt stmt)
            (encActIssueWit ⟨nfSec, r⟩))).support ∨
         pf ∈ (ProbComp.eval (cfg.issueSys.simulate n ck (encActIssueStmt stmt))).support) →
        (encSilentOption encActZKProof (some (.inl pf))).length ≤
          zkReplyBound n (ck.length +
            (encActZKQuery (.prove [cid] (.inl stmt) (.inl ()))).length)) ∧
      (∀ n ck (cidOld cidNew : ℕ)
        (stmt : ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
        (aux : ActSpendAux wordActCarriers)
        (nfOld rOld nfNew rNew pf : List Bool) (tOld tNew : ℕ),
        nfOld ∈ (ProbComp.eval (cfg.nfSecretGen n)).support →
        rOld ∈ (ProbComp.eval (cfg.com.openSample n)).support →
        tOld ≤ cfg.maxCredit n →
        nfNew ∈ (ProbComp.eval (cfg.nfSecretGen n)).support →
        rNew ∈ (ProbComp.eval (cfg.com.openSample n)).support →
        tNew ≤ cfg.maxCredit n →
        (pf ∈ (ProbComp.eval (cfg.spendSys.prove n ck (encActSpendStmt stmt)
            (encActSpendWit ⟨nfOld, tOld, rOld, aux.x, aux.isInit, aux.c, aux.s,
              nfNew, tNew, rNew⟩))).support ∨
         pf ∈ (ProbComp.eval (cfg.spendSys.simulate n ck (encActSpendStmt stmt))).support) →
        (encSilentOption encActZKProof (some (.inr pf))).length ≤
          zkReplyBound n (ck.length +
            (encActZKQuery (.prove [cidOld, cidNew] (.inr stmt) (.inr aux))).length)) := by
  obtain ⟨cQ, dQ, hQ⟩ := hQ_poly.polyBounded.exists_le
  obtain ⟨cN, dN, hN⟩ := cfg.nfSecretGen_ppt.length_le
  obtain ⟨cR, dR, hR⟩ := cfg.com.openSample_ppt.length_le
  obtain ⟨cM, dM, hM⟩ := cfg.maxCredit_polyTime.polyBounded_length.exists_le
  obtain ⟨cE, dE, hE⟩ := cfg.com.eval_polyTime.polyBounded_length.exists_le
  obtain ⟨cIP, dIP, hIP⟩ := cfg.issueSys.prove_ppt.length_le
  obtain ⟨cIS, dIS, hIS⟩ := cfg.issueSys.simulate_ppt.length_le
  obtain ⟨cSP, dSP, hSP⟩ := cfg.spendSys.prove_ppt.length_le
  obtain ⟨cSS, dSS, hSS⟩ := cfg.spendSys.simulate_ppt.length_le
  simp only [encUnary_apply, List.length_replicate, encBits_apply] at hQ hN hR hM hE hIP hIS hSP hSS
  let d1 := max (max dQ dN) (max dR dM) + 1
  let c1 := 2 * cQ + 4 * cN + 4 * cR + 4 * cM + 50
  let d2 := max (max dE dIP) (max dIS (max dSP dSS)) + 1
  let c2 := 2 * cQ + cE + cIP + cIS + cSP + cSS + 20
  let zkReplyBound (n L : ℕ) : ℕ := c2 * (c1 * (n + L + 1) ^ d1) ^ d2
  have hAuxPow (n L : ℕ) :
      let B := n + L + 1
      1 ≤ B ^ d1 ∧ B ≤ B ^ d1 ∧ (n + 1) ^ dQ ≤ B ^ d1 ∧ (n + 1) ^ dN ≤ B ^ d1 ∧
      (n + 1) ^ dR ≤ B ^ d1 ∧ (n + 1) ^ dM ≤ B ^ d1 := by
    intro B
    have hBp : 1 ≤ B := by dsimp only [B]; omega
    have hnB : n + 1 ≤ B := by dsimp only [B]; omega
    refine ⟨Nat.one_le_pow _ _ hBp, Nat.le_self_pow (by dsimp only [d1]; omega) B,
      (Nat.pow_le_pow_left hnB dQ).trans (Nat.pow_le_pow_right hBp (by dsimp only [d1]; omega)),
      (Nat.pow_le_pow_left hnB dN).trans (Nat.pow_le_pow_right hBp (by dsimp only [d1]; omega)),
      (Nat.pow_le_pow_left hnB dR).trans (Nat.pow_le_pow_right hBp (by dsimp only [d1]; omega)),
      (Nat.pow_le_pow_left hnB dM).trans (Nat.pow_le_pow_right hBp (by dsimp only [d1]; omega))⟩
  have hBaseGe (n L : ℕ) : 1 ≤ c1 * (n + L + 1) ^ d1 :=
    Nat.succ_le_of_lt (Nat.mul_pos (by dsimp only [c1]; omega)
      (Nat.pos_of_ne_zero (Nat.ne_of_gt (Nat.one_le_pow _ _ (by omega)))))
  have hFinish (n L a c d : ℕ) (hc : c + 4 ≤ c2) (hd : d ≤ d2)
      (ha : a ≤ c * (c1 * (n + L + 1) ^ d1) ^ d) :
      a + 4 ≤ zkReplyBound n L := by
    have hbase := hBaseGe n L
    have h1pow : 1 ≤ (c1 * (n + L + 1) ^ d1) ^ d2 := Nat.one_le_pow _ _ hbase
    have hpow : (c1 * (n + L + 1) ^ d1) ^ d ≤ (c1 * (n + L + 1) ^ d1) ^ d2 :=
      Nat.pow_le_pow_right hbase hd
    calc a + 4 ≤ c * (c1 * (n + L + 1) ^ d1) ^ d + 4 := Nat.add_le_add_right ha 4
      _ ≤ c * (c1 * (n + L + 1) ^ d1) ^ d2 + 4 * (c1 * (n + L + 1) ^ d1) ^ d2 := by
          have := Nat.mul_le_mul_left c hpow; omega
      _ = (c + 4) * (c1 * (n + L + 1) ^ d1) ^ d2 := by rw [← Nat.add_mul]
      _ ≤ c2 * (c1 * (n + L + 1) ^ d1) ^ d2 := Nat.mul_le_mul_right _ hc
  refine ⟨zkReplyBound, by dsimp only [zkReplyBound]; realize_ppt, ?_, ?_, ?_⟩
  · intro n ck cid hcid m r hr
    let L := ck.length + (encActZKQuery (.commit m)).length
    let B := n + L + 1
    obtain ⟨h1, hB, hPQ, _, hPR, _⟩ := hAuxPow n L
    change 1 ≤ B ^ d1 at h1
    change B ≤ B ^ d1 at hB
    have hqLen : (encActComMsg m).length ≤ (encActZKQuery (.commit m)).length := by
      dsimp only [encActZKQuery, encOfEquiv_apply, actZKQueryEquiv, Equiv.coe_fn_mk]
      enc_len
    have hcidLen : (encNat cid).length ≤ Q n :=
      (length_encNat_le_self cid).trans (Nat.le_of_lt hcid)
    have hQle : Q n ≤ cQ * B ^ d1 := (hQ n).trans (Nat.mul_le_mul_left cQ hPQ)
    have hrLe : r.length ≤ cR * B ^ d1 := (hR n r hr).trans (Nat.mul_le_mul_left cR hPR)
    have hIn : (encSecWordTriple (n, ck, encActComMsg m, r)).length + 1 ≤ c1 * B ^ d1 := by
      have hTL : (encSecWordTriple (n, ck, encActComMsg m, r)).length ≤
          2 * n + 2 * ck.length + 2 * (encActComMsg m).length + r.length + 6 := by
        enc_len [encSecWordTriple]
      have hA : 2 * B + r.length + 7 ≤ (cR + 9) * B ^ d1 := by
        calc _ ≤ 2 * B ^ d1 + cR * B ^ d1 + 7 * B ^ d1 := by omega
          _ = (cR + 9) * B ^ d1 := by ring
      have hC : cR + 9 ≤ c1 := by dsimp only [c1]; omega
      exact (show _ ≤ 2 * B + r.length + 7 by dsimp only [B, L]; omega).trans
        (hA.trans (Nat.mul_le_mul_right _ hC))
    have hEval : (cfg.com.eval n ck (encActComMsg m) r).length ≤ cE * (c1 * B ^ d1) ^ dE :=
      (hE (n, ck, encActComMsg m, r)).trans (Nat.mul_le_mul_left cE (Nat.pow_le_pow_left hIn dE))
    have hProd : (encProd encNat encBits (cid, cfg.com.eval n ck (encActComMsg m) r)).length ≤
        2 * (encNat cid).length + 2 + (cfg.com.eval n ck (encActComMsg m) r).length := by enc_len
    have hbase := hBaseGe n L
    have hBd1 : B ^ d1 ≤ (c1 * B ^ d1) ^ d2 :=
      (Nat.le_mul_of_pos_left _ (by dsimp only [c1]; omega)).trans
        (Nat.le_self_pow (by dsimp only [d2]; omega) _)
    have hEval2 : (cfg.com.eval n ck (encActComMsg m) r).length ≤ cE * (c1 * B ^ d1) ^ d2 :=
      hEval.trans (Nat.mul_le_mul_left cE (Nat.pow_le_pow_right hbase (by dsimp only [d2]; omega)))
    have h1pow : 1 ≤ (c1 * B ^ d1) ^ d2 := Nat.one_le_pow _ _ hbase
    have hQ2 : 2 * (cQ * B ^ d1) ≤ 2 * cQ * (c1 * B ^ d1) ^ d2 := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left (2 * cQ) hBd1
    have hSum : 2 * cQ + cE + 2 ≤ c2 := by dsimp only [c2]; omega
    calc _ ≤ 2 * (cQ * B ^ d1) + 2 + cE * (c1 * B ^ d1) ^ d2 := by omega
      _ ≤ 2 * cQ * (c1 * B ^ d1) ^ d2 + 2 * (c1 * B ^ d1) ^ d2 + cE * (c1 * B ^ d1) ^ d2 := by
          omega
      _ = (2 * cQ + cE + 2) * (c1 * B ^ d1) ^ d2 := by ring
      _ ≤ zkReplyBound n L := Nat.mul_le_mul_right _ hSum
  · intro n ck cid stmt nfSec r pf hnf hr hpf
    let L := ck.length + (encActZKQuery (.prove [cid] (.inl stmt) (.inl ()))).length
    let B := n + L + 1
    obtain ⟨h1, hB, _, hPN, hPR, _⟩ := hAuxPow n L
    change 1 ≤ B ^ d1 at h1
    change B ≤ B ^ d1 at hB
    have hstmtLe : (encActIssueStmt stmt).length ≤ L := by
      have : (encActIssueStmt stmt).length ≤
          (encActZKQuery (.prove [cid] (.inl stmt) (.inl ()))).length := by
        dsimp only [encActZKQuery, encOfEquiv_apply, actZKQueryEquiv, Equiv.coe_fn_mk]
        enc_len [encActZKStmt]
      dsimp only [L]; omega
    have hpfLen : (encSilentOption encActZKProof (some (.inl pf))).length ≤ pf.length + 4 := by
      enc_len [encActZKProof]
    rcases hpf with hp | hs
    · have hnfLe : nfSec.length ≤ cN * B ^ d1 :=
        (hN n nfSec hnf).trans (Nat.mul_le_mul_left cN hPN)
      have hrLe : r.length ≤ cR * B ^ d1 :=
        (hR n r hr).trans (Nat.mul_le_mul_left cR hPR)
      have hIn : (encSecWordTriple (n, ck, encActIssueStmt stmt,
          encActIssueWit ⟨nfSec, r⟩)).length + 1 ≤ c1 * B ^ d1 := by
        have hTL : (encSecWordTriple (n, ck, encActIssueStmt stmt,
            encActIssueWit ⟨nfSec, r⟩)).length ≤
            2 * n + 2 * ck.length + 2 * (encActIssueStmt stmt).length +
              (encActIssueWit ⟨nfSec, r⟩).length + 6 := by enc_len [encSecWordTriple]
        have hWL : (encActIssueWit ⟨nfSec, r⟩).length ≤ 2 * nfSec.length + 2 + r.length := by
          enc_len [encActIssueWit_apply]
        have hA : 4 * B + 2 * nfSec.length + r.length + 9 ≤ (2 * cN + cR + 13) * B ^ d1 := by
          calc _ ≤ 4 * B ^ d1 + 2 * (cN * B ^ d1) + cR * B ^ d1 + 9 * B ^ d1 := by omega
            _ = (2 * cN + cR + 13) * B ^ d1 := by ring
        have hC : 2 * cN + cR + 13 ≤ c1 := by dsimp only [c1]; omega
        exact (show _ ≤ 4 * B + 2 * nfSec.length + r.length + 9 by dsimp only [B, L]; omega).trans
          (hA.trans (Nat.mul_le_mul_right _ hC))
      have hP := (hIP (n, ck, encActIssueStmt stmt, encActIssueWit ⟨nfSec, r⟩) pf hp).trans
        (Nat.mul_le_mul_left cIP (Nat.pow_le_pow_left hIn dIP))
      exact hpfLen.trans (hFinish n L pf.length cIP dIP (by dsimp only [c2]; omega)
        (by dsimp only [d2]; omega) hP)
    · have hIn : (encProd encUnary (encProd encBits encBits)
          (n, ck, encActIssueStmt stmt)).length + 1 ≤ c1 * B ^ d1 := by
        have hTL : (encProd encUnary (encProd encBits encBits)
            (n, ck, encActIssueStmt stmt)).length ≤
            2 * n + 2 * ck.length + (encActIssueStmt stmt).length + 4 := by enc_len
        have hA : 3 * B + 5 ≤ 8 * B ^ d1 := by omega
        have hC : 8 ≤ c1 := by dsimp only [c1]; omega
        exact (show _ ≤ 3 * B + 5 by dsimp only [B, L]; omega).trans
          (hA.trans (Nat.mul_le_mul_right _ hC))
      have hS := (hIS (n, ck, encActIssueStmt stmt) pf hs).trans
        (Nat.mul_le_mul_left cIS (Nat.pow_le_pow_left hIn dIS))
      exact hpfLen.trans (hFinish n L pf.length cIS dIS (by dsimp only [c2]; omega)
        (by dsimp only [d2]; omega) hS)
  · intro n ck cidOld cidNew stmt aux nfOld rOld nfNew rNew pf tOld tNew
      hnfO hrO htO hnfN hrN htN hpf
    let L := ck.length + (encActZKQuery (.prove [cidOld, cidNew] (.inr stmt) (.inr aux))).length
    let B := n + L + 1
    obtain ⟨h1, hB, _, hPN, hPR, hPM⟩ := hAuxPow n L
    change 1 ≤ B ^ d1 at h1
    change B ≤ B ^ d1 at hB
    have hstmtLe : (encActSpendStmt stmt).length ≤ L := by
      have : (encActSpendStmt stmt).length ≤
          (encActZKQuery (.prove [cidOld, cidNew] (.inr stmt) (.inr aux))).length := by
        dsimp only [encActZKQuery, encOfEquiv_apply, actZKQueryEquiv, Equiv.coe_fn_mk]
        enc_len [encActZKStmt]
      dsimp only [L]; omega
    have hauxSub : 2 * (encNat aux.x).length + 2 * aux.c.length + aux.s.length ≤ L := by
      have : 2 * (encNat aux.x).length + 2 * aux.c.length + aux.s.length ≤
          (encActZKQuery (.prove [cidOld, cidNew] (.inr stmt) (.inr aux))).length := by
        dsimp only [encActZKQuery, encOfEquiv_apply, actZKQueryEquiv, Equiv.coe_fn_mk]
        enc_len [encActZKAux, encActSpendAux_apply]
      dsimp only [L]; omega
    have hpfLen : (encSilentOption encActZKProof (some (.inr pf))).length ≤ pf.length + 4 := by
      enc_len [encActZKProof]
    rcases hpf with hp | hs
    · have hnfOLe : nfOld.length ≤ cN * B ^ d1 :=
        (hN n nfOld hnfO).trans (Nat.mul_le_mul_left cN hPN)
      have hnfNLe : nfNew.length ≤ cN * B ^ d1 :=
        (hN n nfNew hnfN).trans (Nat.mul_le_mul_left cN hPN)
      have hrOLe : rOld.length ≤ cR * B ^ d1 :=
        (hR n rOld hrO).trans (Nat.mul_le_mul_left cR hPR)
      have hrNLe : rNew.length ≤ cR * B ^ d1 :=
        (hR n rNew hrN).trans (Nat.mul_le_mul_left cR hPR)
      have htOLe : (encNat tOld).length ≤ cM * B ^ d1 :=
        (length_encNat_mono htO).trans ((hM n).trans (Nat.mul_le_mul_left cM hPM))
      have htNLe : (encNat tNew).length ≤ cM * B ^ d1 :=
        (length_encNat_mono htN).trans ((hM n).trans (Nat.mul_le_mul_left cM hPM))
      have hIn : (encSecWordTriple (n, ck, encActSpendStmt stmt,
          encActSpendWit ⟨nfOld, tOld, rOld, aux.x, aux.isInit, aux.c, aux.s,
            nfNew, tNew, rNew⟩)).length + 1 ≤ c1 * B ^ d1 := by
        have hTL : (encSecWordTriple (n, ck, encActSpendStmt stmt,
            encActSpendWit ⟨nfOld, tOld, rOld, aux.x, aux.isInit, aux.c, aux.s,
              nfNew, tNew, rNew⟩)).length ≤
            2 * n + 2 * ck.length + 2 * (encActSpendStmt stmt).length +
              (encActSpendWit ⟨nfOld, tOld, rOld, aux.x, aux.isInit, aux.c, aux.s,
                nfNew, tNew, rNew⟩).length + 6 := by enc_len [encSecWordTriple]
        have hWL : (encActSpendWit ⟨nfOld, tOld, rOld, aux.x, aux.isInit, aux.c, aux.s,
            nfNew, tNew, rNew⟩).length ≤
            2 * nfOld.length + 2 * (encNat tOld).length + 2 * rOld.length +
              2 * (encNat aux.x).length + 2 * aux.c.length + 2 * aux.s.length +
              2 * nfNew.length + 2 * (encNat tNew).length + rNew.length + 24 := by
          enc_len [encActSpendWit_apply]
        have hA : 6 * B + 2 * nfOld.length + 2 * nfNew.length + 2 * rOld.length + rNew.length +
            2 * (encNat tOld).length + 2 * (encNat tNew).length + 31 ≤
            (4 * cN + 3 * cR + 4 * cM + 37) * B ^ d1 := by
          calc _ ≤ 6 * B ^ d1 + 4 * (cN * B ^ d1) + 3 * (cR * B ^ d1) +
                4 * (cM * B ^ d1) + 31 * B ^ d1 := by omega
            _ = (4 * cN + 3 * cR + 4 * cM + 37) * B ^ d1 := by ring
        have hC : 4 * cN + 3 * cR + 4 * cM + 37 ≤ c1 := by dsimp only [c1]; omega
        exact (show _ ≤ 6 * B + 2 * nfOld.length + 2 * nfNew.length + 2 * rOld.length +
            rNew.length + 2 * (encNat tOld).length + 2 * (encNat tNew).length + 31 by
              dsimp only [B, L]; omega).trans (hA.trans (Nat.mul_le_mul_right _ hC))
      have hP := (hSP (n, ck, encActSpendStmt stmt,
          encActSpendWit ⟨nfOld, tOld, rOld, aux.x, aux.isInit, aux.c, aux.s,
            nfNew, tNew, rNew⟩) pf hp).trans
        (Nat.mul_le_mul_left cSP (Nat.pow_le_pow_left hIn dSP))
      exact hpfLen.trans (hFinish n L pf.length cSP dSP (by dsimp only [c2]; omega)
        (by dsimp only [d2]; omega) hP)
    · have hIn : (encProd encUnary (encProd encBits encBits)
          (n, ck, encActSpendStmt stmt)).length + 1 ≤ c1 * B ^ d1 := by
        have hTL : (encProd encUnary (encProd encBits encBits)
            (n, ck, encActSpendStmt stmt)).length ≤
            2 * n + 2 * ck.length + (encActSpendStmt stmt).length + 4 := by enc_len
        have hA : 3 * B + 5 ≤ 8 * B ^ d1 := by omega
        have hC : 8 ≤ c1 := by dsimp only [c1]; omega
        exact (show _ ≤ 3 * B + 5 by dsimp only [B, L]; omega).trans
          (hA.trans (Nat.mul_le_mul_right _ hC))
      have hS := (hSS (n, ck, encActSpendStmt stmt) pf hs).trans
        (Nat.mul_le_mul_left cSS (Nat.pow_le_pow_left hIn dSS))
      exact hpfLen.trans (hFinish n L pf.length cSS dSS (by dsimp only [c2]; omega)
        (by dsimp only [d2]; omega) hS)

/-- Concrete word-level malicious-Moderator unlinkability and balance-hiding advantage bound for
`actUnlinkWordGame`, reducing directly to `actZKWordGame` on `actUnlinkZKDistWord` and
`cfg.com.toCommitmentScheme.hidingGame` on `actUnlinkHideDistWord`. -/
theorem advantage_actUnlinkWordGame_le (cfg : WordActConfig)
    (zkReplyBound comBound : ℕ → ℕ → ℕ) (dummyNfSec dummyCtx : ℕ → List Bool)
    (Q : ℕ → ℕ) (A : WordActUnlinkAdversary)
    (k : ℕ) (Control : Type)
    (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ)
    (hreal : ∀ (n : ℕ) (ckWord : List Bool) (Store : Type)
      (oracle : Unit × List Bool → StateT Store PMF (List Bool)) (s : Store),
      ProbOracleComp.runWith oracle
          (encBool <$> actUnlinkHideProgWord cfg comBound dummyNfSec dummyCtx A n ckWord) s =
        (BitString.uniformList (c * ((encProd encUnary encBits (n, ckWord)).length + 1) ^ d)).bind
          fun coins => ProbOracleComp.runWith oracle
            (machine.runCoins (fun op w => ProbOracleComp.query (op, w)) coins
              (encProd encUnary encBits (n, ckWord))) s)
    (n : ℕ)
    (hQ : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support,
      (A n ck).IsQueryBounded (Q n))
    (hComZKCap : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support, ∀ cid < Q n,
      ∀ (m : ActComMsg (List Bool) (List Bool)) (r : List Bool),
        r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
        (encProd encNat encBits (cid, cfg.com.eval n ck (encActComMsg m) r)).length ≤
          zkReplyBound n (ck.length + (encActZKQuery (.commit m)).length))
    (hIssZKCap : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support,
      ∀ (cid : ℕ) (stmt : ActIssueStmt (List Bool) (List Bool)) (nfSec r pf : List Bool),
        nfSec ∈ (ProbComp.eval (cfg.nfSecretGen n)).support →
        r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
        (pf ∈ (ProbComp.eval (cfg.issueSys.prove n ck (encActIssueStmt stmt)
            (encActIssueWit ⟨nfSec, r⟩))).support ∨
         pf ∈ (ProbComp.eval (cfg.issueSys.simulate n ck (encActIssueStmt stmt))).support) →
        (encSilentOption encActZKProof (some (.inl pf))).length ≤
          zkReplyBound n (ck.length +
            (encActZKQuery (.prove [cid] (.inl stmt) (.inl ()))).length))
    (hSpZKCap : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support,
      ∀ (cidOld cidNew : ℕ)
        (stmt : ActSpendStmt (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
        (aux : ActSpendAux wordActCarriers)
        (nfOld rOld nfNew rNew pf : List Bool) (tOld tNew : ℕ),
        nfOld ∈ (ProbComp.eval (cfg.nfSecretGen n)).support →
        rOld ∈ (ProbComp.eval (cfg.com.openSample n)).support →
        tOld ≤ cfg.maxCredit n →
        nfNew ∈ (ProbComp.eval (cfg.nfSecretGen n)).support →
        rNew ∈ (ProbComp.eval (cfg.com.openSample n)).support →
        tNew ≤ cfg.maxCredit n →
        (pf ∈ (ProbComp.eval (cfg.spendSys.prove n ck (encActSpendStmt stmt)
            (encActSpendWit ⟨nfOld, tOld, rOld, aux.x, aux.isInit, aux.c, aux.s,
              nfNew, tNew, rNew⟩))).support ∨
         pf ∈ (ProbComp.eval (cfg.spendSys.simulate n ck (encActSpendStmt stmt))).support) →
        (encSilentOption encActZKProof (some (.inr pf))).length ≤
          zkReplyBound n (ck.length +
            (encActZKQuery (.prove [cidOld, cidNew] (.inr stmt) (.inr aux))).length))
    (hComHideCap : ∀ ck ∈ (ProbComp.eval (cfg.com.keyGen n)).support,
      ∀ (m : ActComMsg (List Bool) (List Bool)) (r : List Bool),
        r ∈ (ProbComp.eval (cfg.com.openSample n)).support →
        let dm : ActComMsg (List Bool) (List Bool) := ⟨dummyNfSec n, dummyCtx n, 0⟩
        let qLen := (encProd encBits encBits (encActComMsg m, encActComMsg dm)).length
        (cfg.com.eval n ck (encActComMsg m) r).length ≤ comBound n (ck.length + qLen) ∧
        (cfg.com.eval n ck (encActComMsg dm) r).length ≤ comBound n (ck.length + qLen)) :
    (Game.advantage
        (ProbComp.eval (actUnlinkWordGame cfg A false n))
        (ProbComp.eval (actUnlinkWordGame cfg A true n)) : ℝ) ≤
      2 * (Game.advantage
        (actZKWordGame cfg (actUnlinkZKDistWord cfg zkReplyBound A) false n)
        (actZKWordGame cfg (actUnlinkZKDistWord cfg zkReplyBound A) true n) : ℝ) +
      2 * ((dyadicSize (Q n) : ℕ) : ℝ) * (Game.advantage
        (cfg.com.toCommitmentScheme.hidingGame cfg.com.keyDist
          (actUnlinkHideDistWord cfg Q k Control machine c d) false n)
        (cfg.com.toCommitmentScheme.hidingGame cfg.com.keyDist
          (actUnlinkHideDistWord cfg Q k Control machine c d) true n) : ℝ) := by
  let T := Commitment.typedCommitmentScheme cfg.com.toCommitmentScheme
    (wordOpenKeyGen cfg.com) (wordOpenCommit cfg.com) n
  have hbeq (x b : Bool) : decide (x = b) = (x == b) := by cases x <;> cases b <;> rfl
  have hzkEval (ck : List Bool) (useSim : Bool) :
      ProbComp.eval (secretOpeningZKExperiment (cfg.toTyped n ck).mint.com
        (actCombinedSys (cfg.toTyped n ck)) actMkWit
        (actUnlinkZKDist (cfg.toTyped n ck) (A.toTyped n ck)) useSim) =
      (PMF.uniformOfFintype Bool).bind fun b =>
        ((ProbOracleComp.runWith (actUnlinkZKJoint (cfg.toTyped n ck) b useSim)
          (A.toTyped n ck) (⟨[], [], [], []⟩, [])).map Prod.fst).map (· == b) := by
    rw [eval_actUnlinkZKDist_eq_runWith, ← eval_unifFin_one_map_decide, PMF.bind_map]
    refine congrArg _ (funext fun coin => ?_)
    simp only [Function.comp_def, hbeq]
  have hH0 :
      ((PMF.uniformOfFintype Bool).bind fun b =>
        (ProbComp.eval (actUnlinkWordGame cfg A b n)).map (· == b)) =
      actZKWordGame cfg (actUnlinkZKDistWord cfg zkReplyBound A) false n := by
    rw [eval_actZKWordGame_actUnlinkZKDistWord_eq cfg zkReplyBound A false n (Q n)
      hQ hComZKCap hIssZKCap hSpZKCap]
    simp only [actUnlinkWordGame, ProbComp.eval_bind, PMF.map_bind]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun ck => ?_)
    rw [hzkEval ck false]
    refine congrArg _ (funext fun b => ?_)
    rw [runWith_actUnlinkZKJoint_real (cfg.toTyped n ck) b (A.toTyped n ck)]
  have hH1 :
      actZKWordGame cfg (actUnlinkZKDistWord cfg zkReplyBound A) true n =
      ProbComp.eval (multiCommitExperiment T
        ((actUnlinkHideProgWord cfg comBound dummyNfSec dummyCtx A).toTyped
          cfg.com.toCommitmentScheme n) false) := by
    rw [eval_actZKWordGame_actUnlinkZKDistWord_eq cfg zkReplyBound A true n (Q n)
        hQ hComZKCap hIssZKCap hSpZKCap,
      eval_multiCommit_actUnlinkHideProgWord_eq cfg comBound dummyNfSec dummyCtx A n false (Q n)
        hQ hComHideCap]
    refine congrArg _ (funext fun ck => ?_)
    rw [hzkEval ck true, eval_actUnlinkMultiCommit (C := wordActCarriers)]
    refine congrArg _ (funext fun b => ?_)
    rw [runWith_actUnlinkZKJoint_sim (cfg.toTyped n ck) (dummyNfSec n) (dummyCtx n) b
      (A.toTyped n ck)]
  have hH2 :
      ProbComp.eval (multiCommitExperiment T
        ((actUnlinkHideProgWord cfg comBound dummyNfSec dummyCtx A).toTyped
          cfg.com.toCommitmentScheme n) true) =
      PMF.uniformOfFintype Bool := by
    rw [eval_multiCommit_actUnlinkHideProgWord_eq cfg comBound dummyNfSec dummyCtx A n true (Q n)
      hQ hComHideCap]
    have hconst : (fun ck => ProbComp.eval (multiCommitExperiment
        (cfg.toTyped n ck).mint.com.toCommitmentScheme
        (fun _ => actUnlinkHideProg (cfg.toTyped n ck) (dummyNfSec n) (dummyCtx n)
          (A.toTyped n ck)) true)) = fun _ => PMF.uniformOfFintype Bool :=
      funext fun ck => eval_actUnlinkMultiCommit_dummy (C := wordActCarriers)
        (cfg.toTyped n ck) (dummyNfSec n) (dummyCtx n) (A.toTyped n ck)
    rw [hconst, PMF.bind_const]
  have hQt : ∀ key ∈ T.keyGen.eval.support,
      ((actUnlinkHideProgWord cfg comBound dummyNfSec dummyCtx A).toTyped
        cfg.com.toCommitmentScheme n key).IsQueryBounded (Q n) := by
    intro key hkey
    simp only [T, Commitment.typedCommitmentScheme, wordOpenKeyGen, ProbComp.eval_map,
      PMF.mem_support_map_iff] at hkey
    obtain ⟨ck, hck, rfl⟩ := hkey
    exact ProbOracleComp.IsQueryBounded.simulate
      (fun req : Unit × List Bool => ProbOracleComp.IsQueryBounded.query
        (spec := fun _ : MessagePair (List Bool) => List Bool)
        ⟨undelimit req.2, dropDelimited req.2⟩)
      (actUnlinkHideProgWord_isQueryBounded cfg comBound dummyNfSec dummyCtx A n ck (hQ ck hck))
  have hMulti :
      (Game.advantage
        (ProbComp.eval (multiCommitExperiment T
          ((actUnlinkHideProgWord cfg comBound dummyNfSec dummyCtx A).toTyped
            cfg.com.toCommitmentScheme n) false))
        (ProbComp.eval (multiCommitExperiment T
          ((actUnlinkHideProgWord cfg comBound dummyNfSec dummyCtx A).toTyped
            cfg.com.toCommitmentScheme n) true)) : ℝ) =
      ((dyadicSize (Q n) : ℕ) : ℝ) * (Game.advantage
        (cfg.com.toCommitmentScheme.hidingGame cfg.com.keyDist
          (actUnlinkHideDistWord cfg Q k Control machine c d) false n)
        (cfg.com.toCommitmentScheme.hidingGame cfg.com.keyDist
          (actUnlinkHideDistWord cfg Q k Control machine c d) true n) : ℝ) := by
    have hbase :
        (Experiment.advantage
          (multiCommitExperiment T
            ((actUnlinkHideProgWord cfg comBound dummyNfSec dummyCtx A).toTyped
              cfg.com.toCommitmentScheme n) false)
          (multiCommitExperiment T
            ((actUnlinkHideProgWord cfg comBound dummyNfSec dummyCtx A).toTyped
              cfg.com.toCommitmentScheme n) true) : ℝ) =
        ((Q n : ℕ) : ℝ) *
          (Experiment.advantage
            (T.hidingExperiment (slotHidingReduction T [] (Q n)
              ((actUnlinkHideProgWord cfg comBound dummyNfSec dummyCtx A).toTyped
                cfg.com.toCommitmentScheme n)) false)
            (T.hidingExperiment (slotHidingReduction T [] (Q n)
              ((actUnlinkHideProgWord cfg comBound dummyNfSec dummyCtx A).toTyped
                cfg.com.toCommitmentScheme n)) true) : ℝ) := by
      exact_mod_cast adaptiveMultiCommit_hiding_eq T []
        ((actUnlinkHideProgWord cfg comBound dummyNfSec dummyCtx A).toTyped
          cfg.com.toCommitmentScheme n) hQt
    rw [Experiment.advantage, Experiment.advantage,
      ← eval_actUnlinkHideDist_eq_slotHiding cfg comBound dummyNfSec dummyCtx Q A n false
        hComHideCap,
      ← eval_actUnlinkHideDist_eq_slotHiding cfg comBound dummyNfSec dummyCtx Q A n true
        hComHideCap] at hbase
    exact hbase.trans (advantage_hidingGame_actUnlinkHideDistWord_eq cfg comBound dummyNfSec
      dummyCtx Q A k Control machine c d hreal n hComHideCap)
  have hGuess :
      (Game.advantage
        (ProbComp.eval (actUnlinkWordGame cfg A false n))
        (ProbComp.eval (actUnlinkWordGame cfg A true n)) : ℝ) =
      2 * (Game.advantage
        (actZKWordGame cfg (actUnlinkZKDistWord cfg zkReplyBound A) false n)
        (ProbComp.eval (multiCommitExperiment T
          ((actUnlinkHideProgWord cfg comBound dummyNfSec dummyCtx A).toTyped
            cfg.com.toCommitmentScheme n) true)) : ℝ) := by
    have h1 := Game.advantage_eq_two_mul_guessingAdvantage_uniform_bool_beq
      (fun b => ProbComp.eval (actUnlinkWordGame cfg A b n))
    rw [Game.guessingAdvantage, hH0, ← hH2] at h1
    exact_mod_cast h1
  have hTri :
      (Game.advantage
        (actZKWordGame cfg (actUnlinkZKDistWord cfg zkReplyBound A) false n)
        (ProbComp.eval (multiCommitExperiment T
          ((actUnlinkHideProgWord cfg comBound dummyNfSec dummyCtx A).toTyped
            cfg.com.toCommitmentScheme n) true)) : ℝ) ≤
      (Game.advantage
        (actZKWordGame cfg (actUnlinkZKDistWord cfg zkReplyBound A) false n)
        (actZKWordGame cfg (actUnlinkZKDistWord cfg zkReplyBound A) true n) : ℝ) +
      (Game.advantage
        (ProbComp.eval (multiCommitExperiment T
          ((actUnlinkHideProgWord cfg comBound dummyNfSec dummyCtx A).toTyped
            cfg.com.toCommitmentScheme n) false))
        (ProbComp.eval (multiCommitExperiment T
          ((actUnlinkHideProgWord cfg comBound dummyNfSec dummyCtx A).toTyped
            cfg.com.toCommitmentScheme n) true)) : ℝ) := by
    rw [← hH1]
    exact_mod_cast Game.advantage_triangle _ _ _
  rw [hGuess, mul_assoc (2 : ℝ), ← hMulti]
  linarith

/-- Asymptotic malicious-Moderator unlinkability and balance-hiding for `actUnlinkWordGame`:
assuming secret-opening zero-knowledge (`Game.Indistinguishable` on `actZKWordGame` for uniform
strict oracle-PPT distinguishers) and computational commitment hiding
(`CommitmentScheme.ComputationalHiding` on `cfg.com.toCommitmentScheme`), every uniform strict
oracle-PPT `WordActUnlinkAdversary` has negligible distinguishing advantage. -/
theorem negligible_actUnlinkWordGame_of_assumptions (cfg : WordActConfig)
    (hZK : Game.Indistinguishable
      (fun D n => actZKWordGame cfg D false n)
      (fun D n => actZKWordGame cfg D true n)
      (IsOraclePPT encBool))
    (hHide : cfg.com.toCommitmentScheme.ComputationalHiding cfg.com.keyDist)
    {dummyNfSec dummyCtx : ℕ → List Bool}
    (hdummyNf : ComputableInPolyTime dummyNfSec encUnary encBits)
    (hdummyCtx : ComputableInPolyTime dummyCtx encUnary encBits)
    (A : WordActUnlinkAdversary) (hA : IsOraclePPT encBool A) :
    Negligible fun n =>
      Game.advantage
        (ProbComp.eval (actUnlinkWordGame cfg A false n))
        (ProbComp.eval (actUnlinkWordGame cfg A true n)) := by
  obtain ⟨Q, hQ_poly, hQ_bound⟩ := exists_actUnlinkQueryBound cfg hA
  obtain ⟨zkReplyBound, hzkPoly, hComZKCap, hIssZKCap, hSpZKCap⟩ :=
    exists_actZKReplyBound cfg hQ_poly
  obtain ⟨comBound, hcomPoly, hComHideCap⟩ := exists_actComBound cfg
  have hProgPPT := isOraclePPT_actUnlinkHideProgWord cfg hcomPoly hdummyNf hdummyCtx hA
  obtain ⟨k, Control, hfin, machine, c, d, _, hreal⟩ := hProgPPT.on.exists_savedCoins
  let := hfin
  have hZKNeg := hZK
    (actUnlinkZKDistWord cfg zkReplyBound A)
    (isOraclePPT_actUnlinkZKDistWord cfg hzkPoly hA)
  have hHideNeg := hHide
    (actUnlinkHideDistWord cfg Q k Control machine c d)
    (isPPT_actUnlinkHideDistWord cfg hQ_poly k Control machine c d)
  have hle : ∀ n,
      (Game.advantage
        (ProbComp.eval (actUnlinkWordGame cfg A false n))
        (ProbComp.eval (actUnlinkWordGame cfg A true n)) : ℝ) ≤
      2 * (Game.advantage
        (actZKWordGame cfg (actUnlinkZKDistWord cfg zkReplyBound A) false n)
        (actZKWordGame cfg (actUnlinkZKDistWord cfg zkReplyBound A) true n) : ℝ) +
      2 * ((dyadicSize (Q n) : ℕ) : ℝ) * (Game.advantage
        (cfg.com.toCommitmentScheme.hidingGame cfg.com.keyDist
          (actUnlinkHideDistWord cfg Q k Control machine c d) false n)
        (cfg.com.toCommitmentScheme.hidingGame cfg.com.keyDist
          (actUnlinkHideDistWord cfg Q k Control machine c d) true n) : ℝ) :=
    fun n => advantage_actUnlinkWordGame_le cfg zkReplyBound comBound dummyNfSec dummyCtx Q A
      k Control machine c d (fun m w => hreal (m, w)) n
      (hQ_bound n)
      (fun ck _ cid hcid m r hr => hComZKCap n ck cid hcid m r hr)
      (fun ck _ cid stmt nfSec r pf hnf hr hpf => hIssZKCap n ck cid stmt nfSec r pf hnf hr hpf)
      (fun ck _ c1 c2 stmt aux nfO rO nfN rN pf tO tN h1 h2 h3 h4 h5 h6 h7 =>
        hSpZKCap n ck c1 c2 stmt aux nfO rO nfN rN pf tO tN h1 h2 h3 h4 h5 h6 h7)
      (fun ck _ m r hr => hComHideCap n ck m ⟨dummyNfSec n, dummyCtx n, 0⟩ r hr)
  negligible using hle

end Security

end Cslib.Crypto.AnonymousToken.MintPresent
