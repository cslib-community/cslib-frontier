/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridgePolyTime.Core
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.Signature.Bridge
public import CslibFrontier.Crypto.Protocols.AnonymousToken.PolyTime
-- `import all Core`: reads private `memoizeLeafWord_support`, `memoizeFSWord_support`,
--   `eval_voleithVerifyWord_eq`, `eval_memoizeLeafWord_eq`, `eval_memoizeFSWord_eq`,
--   `extractWitnessBitsFromTrace_eq`, and `eval_runState_simulate`, plus unexposed
--   `repWordLeafTrace`, `repWordFSTrace`, `repWordVOLETraceState`, `wordProofToTyped`,
--   `extractWitnessBitsFromTrace`, `convertExpandedRowsWord`, and `wordFSQueryToTyped`.
-- `import all ROBridge`: unfolds private `romToExtractedInner` and unexposed
--   `extractedForgerOfROM`, `runROMUnextractedToken`, and `romUnextractedTokenExperiment`
--   without modifying `ROBridge.lean`.
-- `import all PolyTime`: uses private `eval_eufCmaGame_sampledTargetForger_eq` without modifying
--   `PolyTime.lean`.
import all CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridgePolyTime.Core
import all CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridge
import all CslibFrontier.Crypto.Protocols.AnonymousToken.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.PPT
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT ROM Bridge for `AnonymousToken.Basic`

Realizes the straight-line `AnonymousToken.Basic` VOLEitH token extraction reduction
(`extractedForgerWordOfROM`) in word-level strict oracle PPT
(`isOraclePPT_extractedForgerWordOfROM`), proves exact `PMF` equivalence with
`ROBridge.extractedForgerOfROM` (`eval_runWith_romToExtracted_eq`), and derives the conditional
single-repetition bound
`romUnextractedTokenWordGame_succProbability_le_negligible_add_of_soundnessError` (not the
cited end-to-end VOLE-ACT security theorem: as `accept_le_of_soundnessError` shows, at constant
`d`, any statement with a non-witness in the image of `decWit` is accepted with probability at most
`2 ^ d * ε_rel n` for every prover; multi-repetition soundness remains open under #7068).
-/

namespace Cslib.Crypto.AnonymousToken

open Cslib.Crypto.Protocols.VOLE
open Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

@[expose] public section

/-- Word-level issuance request paired with a VOLE-in-the-head proof of opening knowledge. -/
structure WordROMTokenRequest where
  /-- Requested token message word. -/
  message : List Bool
  /-- Target digest word for the blind/unextracted issuance query. -/
  target : List Bool
  /-- Word-level VOLEitH opening proof attached to the issuance query. -/
  proof : WordVOLEITHProof

/-- Binary encoding of `WordROMTokenRequest`. -/
enc_structure encWordROMTokenRequest : WordROMTokenRequest where
  message : encBits,
  target : encBits,
  proof : encWordVOLEITHProof

/-- Total binary decoder for `WordROMTokenRequest`. -/
def wordROMTokenRequestDecoder : Decoder encWordROMTokenRequest :=
  (Decoder.bits.pair (Decoder.bits.pair wordVOLEITHProofDecoder)).map
    (fun p => match p with | (m, t, prf) => ⟨m, t, prf⟩)
    (fun r => (r.message, r.target, r.proof))
    (fun _ => rfl)
    (fun _ => rfl)

/-- Statement word `(message, target)` associated to a word-level token issuance request. -/
def wordTokenStmt (r : WordROMTokenRequest) : List Bool :=
  encWordPair (r.message, r.target)

/-- Typed `ROMTokenRequest` view of a word-level token issuance request. -/
def wordROMTokenRequestToTyped (d comLen rowLen : ℕ) (r : WordROMTokenRequest) :
    ROMTokenRequest (List Bool) (List Bool)
      d comLen rowLen (List Bool) (List Bool) (List Bool) where
  message := r.message
  target := r.target
  proof := wordProofToTyped d comLen rowLen r.proof

/-- Word-level oracle-PPT adversary against the VOLE-in-the-head unextracted token experiment,
taking `(n, encWordPair (pk, ck))` and issuing `ROMWordOp` queries (`sign`, `leaf`, `fs`). -/
abbrev WordROMTokenAdversary :=
  ℕ → List Bool →
    Probability.WordOracleComp ROMWordOp (Token (List Bool) (List Bool) (List Bool))

/-- Fix the commitment key `ck` in a word-level unextracted token adversary's input. -/
def WordROMTokenAdversary.atKey (A : WordROMTokenAdversary) (ck : List Bool) :
    WordROMTokenAdversary :=
  fun n spk => A n (encWordPair (spk, ck))

end

public section

/-- Simulate a single `ROMWordOp` query into the typed `ROMTokenSpec` interface. -/
private noncomputable def romWordToTypedHandler (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (n : ℕ) (q : ROMWordOp × List Bool) :
    ProbOracleComp
      (ROMTokenSpec (List Bool) (List Bool) d (sdLen n) (comLen n) (rowLen n)
        (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) (List Bool))
      (List Bool) :=
  match q.1 with
  | .sign =>
      let r := wordROMTokenRequestDecoder.decode q.2
      encOption encBits <$>
        ProbOracleComp.query (Sum.inl (wordROMTokenRequestToTyped d (comLen n) (rowLen n) r))
  | .leaf =>
      let ql := (wordLeafQueryDecoder d).decode q.2
      (fun out : Protocols.VOLE.LeafOutput (sdLen n) (comLen n) =>
        encProd encBits encBits
          (encBitString (sdLen n) out.seedOut, encBitString (comLen n) out.com)) <$>
        ProbOracleComp.query (Sum.inr (Sum.inl ql))
  | .fs =>
      let qfs := wordFSQueryDecoder.decode q.2
      let qTyped := wordFSQueryToTyped d (comLen n) (rowLen n)
        (Decoder.pair Decoder.bits Decoder.bits).decode qfs
      encBitString (chalLen n) <$> ProbOracleComp.query (Sum.inr (Sum.inr qTyped))

/-- Convert a `WordROMTokenAdversary` to a typed `ROMTokenSpec` adversary at parameter `(n, ck)`. -/
private noncomputable def romTokenAdversaryToTyped (d : ℕ)
    (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (A : WordROMTokenAdversary) (n : ℕ) (ck pk : List Bool) :
    ProbOracleComp
      (ROMTokenSpec (List Bool) (List Bool) d (sdLen n) (comLen n) (rowLen n)
        (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) (List Bool))
      (Token (List Bool) (List Bool) (List Bool)) :=
  ProbOracleComp.simulate (romWordToTypedHandler d sdLen comLen rowLen chalLen n)
    (A n (encWordPair (pk, ck)))

/-- Bounded-key wrapper around `romTokenAdversaryToTyped` yielding uniform `∀ pk` query costs
for `ROBridge.unextractedTokenExperiment_succProbability_le`. -/
noncomputable def romTokenAdversaryToTypedBounded (d : ℕ)
    (sdLen comLen rowLen chalLen pkBound : ℕ → ℕ)
    (A : WordROMTokenAdversary) (n : ℕ) (ck pk : List Bool) :
    ProbOracleComp
      (ROMTokenSpec (List Bool) (List Bool) d (sdLen n) (comLen n) (rowLen n)
        (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) (List Bool))
      (Token (List Bool) (List Bool) (List Bool)) :=
  if pk.length ≤ pkBound n ∧ ck.length ≤ n then
    romTokenAdversaryToTyped d sdLen comLen rowLen chalLen A n ck pk
  else pure { payload := { message := [], opening := [] }, signature := [] }

private theorem isCostBounded_romTokenAdversaryToTypedBounded (d : ℕ)
    (sdLen comLen rowLen chalLen pkBound : ℕ → ℕ)
    {A : WordROMTokenAdversary} {m Q_leaf Q_FS : ℕ → ℕ}
    (hm : ∀ n pk ck, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (romWordOpCost .sign)) (A n (encWordPair (pk, ck))) (m n))
    (hleaf : ∀ n pk ck, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (romWordOpCost .leaf)) (A n (encWordPair (pk, ck))) (Q_leaf n))
    (hfs : ∀ n pk ck, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (romWordOpCost .fs)) (A n (encWordPair (pk, ck))) (Q_FS n)) :
    ∀ n ck pk,
      (OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => 0))
        (romTokenAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck pk)
        (m n)) ∧
      (OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) Protocols.VOLE.voleithLeafCost))
        (romTokenAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck pk)
        (Q_leaf n)) ∧
      (OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) Protocols.VOLE.voleithFSCost))
        (romTokenAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck pk)
        (Q_FS n)) := by
  intro n ck pk
  by_cases hlen : pk.length ≤ pkBound n ∧ ck.length ≤ n
  · simp only [romTokenAdversaryToTypedBounded, ite_eq_left_iff.mpr fun h => (h hlen).elim,
      romTokenAdversaryToTyped]
    refine ⟨?_, ?_, ?_⟩
    · refine ProbOracleComp.isCostBounded_simulate (fun ⟨op, arg⟩ => by
        cases op <;> simpa [romWordToTypedHandler, romWordOpCost,
          OracleComp.isCostBounded_map_iff] using
          (ProbOracleComp.isCostBounded_query _ _).mono (by simp)) (hm n pk ck)
    · refine ProbOracleComp.isCostBounded_simulate (fun ⟨op, arg⟩ => by
        cases op <;> simpa [romWordToTypedHandler, romWordOpCost,
          OracleComp.isCostBounded_map_iff, Protocols.VOLE.voleithLeafCost] using
          (ProbOracleComp.isCostBounded_query _ _).mono
            (by simp [Protocols.VOLE.voleithLeafCost])) (hleaf n pk ck)
    · refine ProbOracleComp.isCostBounded_simulate (fun ⟨op, arg⟩ => by
        cases op <;> simpa [romWordToTypedHandler, romWordOpCost,
          OracleComp.isCostBounded_map_iff, Protocols.VOLE.voleithFSCost] using
          (ProbOracleComp.isCostBounded_query _ _).mono
            (by simp [Protocols.VOLE.voleithFSCost])) (hfs n pk ck)
  · simp only [romTokenAdversaryToTypedBounded, ite_eq_right_iff.mpr fun h => (hlen h).elim]
    exact ⟨OracleComp.IsCostBounded.pure _ _, OracleComp.IsCostBounded.pure _ _,
      OracleComp.IsCostBounded.pure _ _⟩

/-- Signature branch of the word-level VOLEitH token handler `romVOLEHandlerWord`. -/
private noncomputable def tokenSignBranchWord (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (decWit : ℕ → List Bool → List Bool)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (sigCap : ℕ → List Bool → List Bool → List Bool → ℕ)
    (caller : ℕ × List Bool) (reqWord : List Bool) (roSt : WordVOLETraceState d) :
    Probability.WordOracleComp Unit (List Bool × WordVOLETraceState d) :=
  let r := wordROMTokenRequestDecoder.decode reqWord
  let normStmt := fun w => encWordPair ((Decoder.pair Decoder.bits Decoder.bits).decode w)
  let ck := ((Decoder.pair Decoder.bits Decoder.bits).decode caller.2).2
  do
    let vRes ← ProbOracleComp.sample
      (voleithVerifyWord d sdLen comLen rowLen chalLen expand chalToIdx normStmt checkRel
        caller.1 ck (wordTokenStmt r) r.proof roSt)
    if vRes.1 = true then do
      let openStar :=
        extractWitnessBitsFromTrace d sdLen comLen rowLen expand decWit caller.1 roSt.1 r.proof
      let cap := sigCap caller.1 ck r.message openStar
      let payload := encWordPayload { message := r.message, opening := openStar }
      let sig ← List.take cap <$> ProbOracleComp.query
        (spec := fun _ : Unit × List Bool => List Bool) ((), payload)
      pure (encOption encBits (some sig), vRes.2)
    else
      pure (encOption encBits none, vRes.2)

/-- Word-level straight-line VOLE-in-the-head extractor translating a `WordROMTokenAdversary`
into a `WordExtractedForgerOf (List Bool)` over signing oracle `Unit`. -/
noncomputable def extractedForgerWordOfROM (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (decWit : ℕ → List Bool → List Bool)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (sigCap : ℕ → List Bool → List Bool → List Bool → ℕ)
    (A : WordROMTokenAdversary) : WordExtractedForgerOf (List Bool) :=
  let normStmt := fun w => encWordPair ((Decoder.pair Decoder.bits Decoder.bits).decode w)
  fun n inp =>
    Prod.fst <$>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (romVOLEHandlerWord d sdLen comLen rowLen chalLen normStmt
            (tokenSignBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
              sigCap) (n, inp)))
        (A n inp)).run ([], [])

end

@[expose] public section

/-- Straight-line extraction of any efficient `WordROMTokenAdversary` preserves `IsOraclePPT`
into `WordExtractedForgerOf (List Bool)`. -/
theorem isOraclePPT_extractedForgerWordOfROM (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (hsdLen : ComputableInPolyTime sdLen encUnary encUnary)
    (hcomLen : ComputableInPolyTime comLen encUnary encUnary)
    (hrowLen : ComputableInPolyTime rowLen encUnary encUnary)
    (hchalLen : ComputableInPolyTime chalLen encUnary encUnary)
    (expand : ℕ → List Bool → List Bool)
    (hexpand : ComputableInPolyTime (fun p : ℕ × List Bool => expand p.1 p.2)
      encParamInput encBits)
    (decWit : ℕ → List Bool → List Bool)
    (hdecWit : ComputableInPolyTime (fun p : ℕ × List Bool => decWit p.1 p.2)
      encParamInput encBits)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (hchalToIdx : ComputableInPolyTime (fun p : ℕ × List Bool => chalToIdx p.1 p.2)
      encParamInput (encFinEnum (Fin (2 ^ d))))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (hcheckRel :
      ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool × (Fin d → List Bool) ×
            List Bool × List Bool × List Bool =>
          checkRel p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
        (encProd encUnary (encProd encBits (encProd encBits
          (encProd (encPi encBits) encVOLECheckTail)))) encBool)
    (sigCap : ℕ → List Bool → List Bool → List Bool → ℕ)
    (hsigCap :
      ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool × List Bool => sigCap p.1 p.2.1 p.2.2.1 p.2.2.2)
        encTargetArgs encUnary)
    {A : WordROMTokenAdversary} (hA : Probability.IsOraclePPT encWordToken A) :
    Probability.IsOraclePPT encWordToken
      (extractedForgerWordOfROM d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
        sigCap A) := by
  let encPairBB := Decoder.pair Decoder.bits Decoder.bits
  let normStmt := fun w => encWordPair (encPairBB.decode w)
  have hnormStmt : ComputableInPolyTime normStmt encBits encBits := by
    polytime [normStmt, encPairBB]
  let signBranch :=
    tokenSignBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel sigCap
  let encSignIn := encProd encParamInput (encProd encBits (encWordVOLETraceState d))
  let encOut := encProd encBits (encWordVOLETraceState d)
  have hcheckRelAssoc :
      ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool × (Fin d → List Bool) ×
            List Bool × List Bool × List Bool =>
          checkRel p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
        (encProd encParamInput (encProd encBits
          (encProd (encWordCols d) (encProd encBits (encProd encBits encBits))))) encBool := by
    polytime
  have hsignBranch :
      IsOraclePPTOn encSignIn encOut fun x => signBranch x.1 x.2.1 x.2.2 := by
    have _ := isPPTOn_voleithVerifyWord d hsdLen hcomLen hrowLen hchalLen hexpand hchalToIdx
      hnormStmt hcheckRelAssoc
    have _ := computableInPolyTime_extractWitnessBitsFromTrace d hsdLen hcomLen hrowLen hexpand
      hdecWit
    ppt [signBranch, tokenSignBranchWord, wordTokenStmt]
  let signGrowth : (ℕ × List Bool) → List Bool → ℕ := fun caller reqWord =>
    let r := wordROMTokenRequestDecoder.decode reqWord
    let prf := r.proof
    let qfs : WordFSQuery :=
      { stmt := wordTokenStmt r, iv := prf.iv, coms := prf.coms, dCorr := prf.dCorr,
        preMsg := prf.preMsg }
    2 ^ d *
        (2 *
            (2 * (2 * (encList encBits prf.openKeys).length + 2 * prf.iv.length +
              4 * 2 ^ d + 12) +
                2 * (2 * sdLen caller.1 + 2 * comLen caller.1 + 2) +
              2) +
          1) * 2 +
      (2 * (2 * (encWordFSQuery (canonicalizeFSQuery d (comLen caller.1) (rowLen caller.1)
        normStmt qfs)).length + 2 * chalLen caller.1 + 2) + 1) * 2
  have hsignGrowth :
      PolyBounded (fun p : (ℕ × List Bool) × List Bool => (encProd encParamInput encBits p).length)
        fun p => signGrowth p.1 p.2 := by
    let encIn := encProd encParamInput encBits
    have hqCanon : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool =>
          canonicalizeFSQuery d (comLen p.1.1) (rowLen p.1.1) normStmt
            { stmt := wordTokenStmt (wordROMTokenRequestDecoder.decode p.2),
              iv := (wordROMTokenRequestDecoder.decode p.2).proof.iv,
              coms := (wordROMTokenRequestDecoder.decode p.2).proof.coms,
              dCorr := (wordROMTokenRequestDecoder.decode p.2).proof.dCorr,
              preMsg := (wordROMTokenRequestDecoder.decode p.2).proof.preMsg })
        encIn encWordFSQuery :=
      computableInPolyTime_canonicalizeFSQuery (d := d)
        (by polytime) (by polytime) hnormStmt (by polytime [wordTokenStmt])
    have _ : PolyBounded (fun p => (encIn p).length)
        fun p => (encList encBits
          (wordROMTokenRequestDecoder.decode p.2).proof.openKeys).length :=
      (show ComputableInPolyTime _ encIn (encList encBits) by polytime).polyBounded_length
    have _ : PolyBounded (fun p => (encIn p).length)
        fun p => (wordROMTokenRequestDecoder.decode p.2).proof.iv.length := by
      simpa only [encBits_apply] using
        (show ComputableInPolyTime _ encIn encBits by polytime).polyBounded_length
    have _ : PolyBounded (fun p => (encIn p).length)
        fun p => (encWordFSQuery (canonicalizeFSQuery d (comLen p.1.1) (rowLen p.1.1)
          normStmt {
            stmt := wordTokenStmt (wordROMTokenRequestDecoder.decode p.2),
            iv := (wordROMTokenRequestDecoder.decode p.2).proof.iv,
            coms := (wordROMTokenRequestDecoder.decode p.2).proof.coms,
            dCorr := (wordROMTokenRequestDecoder.decode p.2).proof.dCorr,
            preMsg := (wordROMTokenRequestDecoder.decode p.2).proof.preMsg })).length :=
      hqCanon.polyBounded_length
    have _ : PolyBounded (fun p => (encIn p).length) fun p => sdLen p.1.1 := by
      simpa only [encUnary_apply, List.length_replicate] using
        (show ComputableInPolyTime _ encIn encUnary by polytime).polyBounded_length
    have _ : PolyBounded (fun p => (encIn p).length) fun p => comLen p.1.1 := by
      simpa only [encUnary_apply, List.length_replicate] using
        (show ComputableInPolyTime _ encIn encUnary by polytime).polyBounded_length
    have _ : PolyBounded (fun p => (encIn p).length) fun p => chalLen p.1.1 := by
      simpa only [encUnary_apply, List.length_replicate] using
        (show ComputableInPolyTime _ encIn encUnary by polytime).polyBounded_length
    dsimp only [signGrowth]
    growth_poly
  have hsignPreserve :
      ∀ caller reqWord roSt,
        WordTraceLenInv d sdLen comLen rowLen chalLen normStmt caller.1 roSt →
        ∀ res ∈ OracleComp.support (signBranch caller reqWord roSt),
          WordTraceLenInv d sdLen comLen rowLen chalLen normStmt caller.1 res.2 ∧
            (encWordVOLETraceState d res.2).length ≤
              (encWordVOLETraceState d roSt).length + signGrowth caller reqWord := by
    intro caller reqWord roSt hInv res hres
    supp_cases hres [signBranch, tokenSignBranchWord, OracleComp.support,
      ProbOracleComp.support_sample] <;>
    · obtain ⟨hInv', hlen'⟩ := voleithVerifyWord_support d sdLen comLen rowLen chalLen expand
        chalToIdx normStmt (fun w => congrArg encWordPair (encPairBB.decode_enc _)) checkRel
        caller.1 ((encPairBB.decode caller.2).2)
        (wordTokenStmt (wordROMTokenRequestDecoder.decode reqWord))
        (wordROMTokenRequestDecoder.decode reqWord).proof roSt hInv ‹_›
      exact ⟨hInv', hlen'.trans (by dsimp only [signGrowth]; omega)⟩
  exact isOraclePPT_run_romVOLEHandlerWord d sdLen comLen rowLen chalLen
    hsdLen hcomLen hrowLen hchalLen hnormStmt
    (fun w => congrArg encWordPair (encPairBB.decode_enc _))
    hsignBranch signGrowth hsignGrowth hsignPreserve hA

/-!
### 3b. `AnonymousToken.Basic` PMF correspondence and unextracted ROM security
-/


/-- Word-level stateful oracle handler for the unextracted anonymous-token issuance game,
answering `.sign`, `.leaf`, and `.fs` queries against `WordVOLETraceState d × List (List Bool)`. -/
noncomputable def romUnextractedTokenHandlerWord (d : ℕ)
    (sdLen comLen rowLen chalLen : ℕ → ℕ) (expand : ℕ → List Bool → List Bool)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme) (n : ℕ) (ck sk : List Bool)
    (q : ROMWordOp × List Bool) :
    StateT (WordVOLETraceState d × List (List Bool)) ProbComp (List Bool) :=
  fun (roSt, msgs) =>
    let normStmt := fun w => encWordPair ((Decoder.bits.pair Decoder.bits).decode w)
    match q.1 with
    | .sign => do
        let r := wordROMTokenRequestDecoder.decode q.2
        let vRes ← voleithVerifyWord d sdLen comLen rowLen chalLen expand chalToIdx
          normStmt checkRel n ck (wordTokenStmt r) r.proof roSt
        if vRes.1 = true then do
          let sig ← S.sign sk r.target
          pure (encOption encBits (some sig), (vRes.2, msgs ++ [r.message]))
        else
          pure (encOption encBits none, (vRes.2, msgs))
    | .leaf => do
        let outSt ← memoizeLeafWord d sdLen comLen n
          ((wordLeafQueryDecoder d).decode q.2) roSt.1
        pure (encProd encBits encBits outSt.1, ((outSt.2, roSt.2), msgs))
    | .fs => do
        let outSt ← memoizeFSWord d comLen rowLen chalLen normStmt n
          (wordFSQueryDecoder.decode q.2) roSt.2
        pure (outSt.1, ((roSt.1, outSt.2), msgs))

/-- Execute a word-level adversary `A` against `romUnextractedTokenHandlerWord` at commitment key
`ck` and security parameter `n`. -/
noncomputable def runROMUnextractedTokenWord (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme) (A : WordROMTokenAdversary) (n : ℕ) (ck : List Bool) :
    ProbComp (ROMTokenExecution (List Bool) (List Bool) (List Bool) (List Bool)) := do
  let keys ← S.keyGen n
  let ⟨output, _, signedMessages⟩ ←
    ((A n (encWordPair (keys.1, ck))).runState
      (romUnextractedTokenHandlerWord d sdLen comLen rowLen chalLen expand chalToIdx
        checkRel S n ck keys.2)).run (([], []), [])
  pure { publicKey := keys.1, output := output, signedMessages := signedMessages }

/-- Word-level unextracted anonymous-token unforgeability game in the random oracle model:
samples commitment key `ck ← BitString.sampleList n`, runs `runROMUnextractedTokenWord`, and
checks `romTokenAccept` against `wordPayloadTarget H n ck`. -/
noncomputable def romUnextractedTokenWordGame (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (A : WordROMTokenAdversary) (n : ℕ) : ProbComp Bool := do
  let ck ← BitString.sampleList n
  let run ← runROMUnextractedTokenWord d sdLen comLen rowLen chalLen expand chalToIdx
    checkRel S A n ck
  pure (romTokenAccept (S.toScheme n) (wordPayloadTarget H n ck) run)


private theorem eval_runROMUnextractedToken_eq (d : ℕ)
    (sdLen comLen rowLen chalLen pkBound : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (S : WordSignatureScheme) (A : WordROMTokenAdversary) (n : ℕ) (ck : List Bool)
    (hck : ck.length ≤ n)
    (hpk : ∀ pk sk, (pk, sk) ∈ (S.keyGen n).eval.support → pk.length ≤ pkBound n) :
    (runROMUnextractedTokenWord d sdLen comLen rowLen chalLen expand chalToIdx
        checkRel S A n ck).eval =
      (runROMUnextractedToken
        (wordExpandBit sdLen rowLen expand n) (wordChalToIdxBit d chalLen chalToIdx n)
        (wordVOLECheckRelBit d rowLen chalLen encWordPair checkRel n ck)
        (S.toScheme n)
        (romTokenAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck)).eval := by
  let encPairBB := Decoder.bits.pair Decoder.bits
  let normStmt : List Bool → List Bool := fun w => encWordPair (encPairBB.decode w)
  have hnormIdem : ∀ w, encWordPair (encPairBB.decode (normStmt w)) = normStmt w := fun w =>
    congrArg encWordPair (encPairBB.decode_enc _)
  dsimp only [runROMUnextractedTokenWord, runROMUnextractedToken]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  have hpkLen : keys.1.length ≤ pkBound n := hpk keys.1 keys.2 hkeys
  rw [romTokenAdversaryToTypedBounded]
  simp only [hpkLen, hck, and_self, ↓reduceIte]
  dsimp only [romTokenAdversaryToTyped, WordSignatureScheme.toScheme]
  rw [ProbOracleComp.eval_runState, eval_runState_simulate]
  let rep : WordVOLETraceState d × List (List Bool) →
      Protocols.VOLE.VOLEITHTraceState d (sdLen n) (comLen n) (rowLen n)
        (List Bool × List Bool) (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) ×
      List (List Bool) :=
    fun s => (repWordVOLETraceState d sdLen comLen rowLen chalLen encPairBB.decode n s.1, s.2)
  let inv : WordVOLETraceState d × List (List Bool) → Prop :=
    fun s => WordTraceLenInv d sdLen comLen rowLen chalLen normStmt n s.1
  have hInv0 : inv (([], []), []) := by simp [inv, WordTraceLenInv]
  have hBisim := ProbOracleComp.runWith_map_state_of_invariant
    (oracle := fun q st => (romUnextractedTokenHandlerWord d sdLen comLen rowLen chalLen expand
      chalToIdx checkRel S n ck keys.2 q st).eval)
    (oracle' := fun q st =>
      (((romWordToTypedHandler d sdLen comLen rowLen chalLen n q).runState
        (Protocols.VOLE.verifyGatedHandlerProg
          (wordExpandBit sdLen rowLen expand n) (wordChalToIdxBit d chalLen chalToIdx n)
          ROMTokenRequest.stmt ROMTokenRequest.proof
          (wordVOLECheckRelBit d rowLen chalLen encWordPair checkRel n ck) none
          (romTokenAcceptReal (S.toScheme n) keys))).run st).eval)
    rep inv
    (fun ⟨op, arg⟩ ⟨roSt, msgs⟩ hs a s' ha => by
      cases op
      · supp_cases ha [romUnextractedTokenHandlerWord] with ⟨vRes, hvRes, ha'⟩
        have hsup := (voleithVerifyWord_support d sdLen comLen rowLen chalLen expand chalToIdx
          normStmt hnormIdem checkRel n ck
          (wordTokenStmt (wordROMTokenRequestDecoder.decode arg))
          (wordROMTokenRequestDecoder.decode arg).proof roSt hs hvRes).1
        by_cases hok : vRes.1 = true
        · supp_cases ha' [hok]; exact hsup
        · supp_cases ha' [eq_false hok]; exact hsup
      · supp_cases ha [romUnextractedTokenHandlerWord]
        exact ⟨(memoizeLeafWord_support d sdLen comLen n
          ((wordLeafQueryDecoder d).decode arg) roSt.1 hs.1 ‹_›).1, hs.2⟩
      · supp_cases ha [romUnextractedTokenHandlerWord]
        exact ⟨hs.1, (memoizeFSWord_support d comLen rowLen chalLen normStmt hnormIdem n
          (wordFSQueryDecoder.decode arg) roSt.2 hs.2 ‹_›).1⟩)
    (fun ⟨op, arg⟩ ⟨roSt, msgs⟩ hs => by
      cases op
      · dsimp only [romUnextractedTokenHandlerWord, romWordToTypedHandler]
        simp only [ProbOracleComp.eval_runState, runWith_norm, pmf_norm]
        simp only [Protocols.VOLE.verifyGatedHandlerProg, StateT.run, rep, repWordVOLETraceState,
          pmf_norm]
        have hv := eval_voleithVerifyWord_eq encPairBB d sdLen comLen rowLen chalLen expand
          chalToIdx checkRel n ck (wordTokenStmt (wordROMTokenRequestDecoder.decode arg))
          (wordROMTokenRequestDecoder.decode arg).proof roSt hs
        simp only [wordTokenStmt, encPairBB.decode_enc] at hv
        dsimp only [normStmt, encPairBB, StateT.run, rep, repWordVOLETraceState,
          wordROMTokenRequestToTyped, ROMTokenRequest.stmt] at hv ⊢
        rw [← hv]
        simp only [pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun vRes _ => ?_
        by_cases hok : vRes.1 = true
        · simp only [hok, ↓reduceIte, romTokenAcceptReal, WordSignatureScheme.toScheme,
            ProbComp.eval_freeMMap, pmf_norm, Prod.map]
          rfl
        · simp only [eq_false hok, ite_false, pmf_norm, Prod.map]
          rfl
      · dsimp only [romUnextractedTokenHandlerWord, romWordToTypedHandler]
        simp only [ProbOracleComp.eval_runState, runWith_norm, pmf_norm]
        simp only [Protocols.VOLE.verifyGatedHandlerProg, Protocols.VOLE.voleithMemoizeProg,
          StateT.run, OracleComp.sumHandler, RandomOracle.zoomStateT, rep, repWordVOLETraceState,
          pmf_norm]
        rw [← eval_memoizeLeafWord_eq d sdLen comLen n ((wordLeafQueryDecoder d).decode arg) roSt.1]
        simp only [← PMF.bind_pure_comp, pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun outSt houtSt => ?_
        have hlen := memoizeLeafWord_support d sdLen comLen n
          ((wordLeafQueryDecoder d).decode arg) roSt.1 hs.1 houtSt
        dsimp only [Prod.map]
        rw [encBitString_apply, encBitString_apply, BitString.ofFn_ofList hlen.2.1,
          BitString.ofFn_ofList hlen.2.2.1]
        rfl
      · dsimp only [romUnextractedTokenHandlerWord, romWordToTypedHandler]
        simp only [ProbOracleComp.eval_runState, runWith_norm, pmf_norm]
        simp only [Protocols.VOLE.verifyGatedHandlerProg, Protocols.VOLE.voleithMemoizeProg,
          StateT.run, OracleComp.sumHandler, RandomOracle.zoomStateT, rep, repWordVOLETraceState,
          pmf_norm]
        rw [← eval_memoizeFSWord_eq encPairBB d comLen rowLen chalLen n
          (wordFSQueryDecoder.decode arg) roSt.2 (fun q0 d0 hmem => (hs.2 q0 d0 hmem).1)]
        simp only [← PMF.bind_pure_comp, pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun outSt houtSt => ?_
        have hlen := memoizeFSWord_support d comLen rowLen chalLen normStmt hnormIdem n
          (wordFSQueryDecoder.decode arg) roSt.2 hs.2 houtSt
        dsimp only [Prod.map]
        rw [encBitString_apply, BitString.ofFn_ofList hlen.2.1]
        rfl)
    (A n (encWordPair (keys.1, ck))) (([], []), []) hInv0
  have hBisim' := congrArg (fun m => m.bind fun res : Token (List Bool) (List Bool) (List Bool) ×
      Protocols.VOLE.VOLEITHTraceState d (sdLen n) (comLen n) (rowLen n)
        (List Bool × List Bool) (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) ×
      List (List Bool) =>
    PMF.pure ({ publicKey := keys.1,
                output := res.1,
                signedMessages := res.2.2 } :
      ROMTokenExecution (List Bool) (List Bool) (List Bool) (List Bool))) hBisim
  simp only [PMF.bind_map, Function.comp_def] at hBisim'
  simpa only [rep, repWordVOLETraceState, repWordLeafTrace, repWordFSTrace, List.map_nil,
    WordSignatureScheme.toScheme] using hBisim'

private theorem eval_runWith_romToExtracted_eq {State : Type}
    (oracle : Payload (List Bool) (List Bool) → StateT State PMF (List Bool))
    (d : ℕ) (sdLen comLen rowLen chalLen pkBound : ℕ → ℕ)
    (expand : ℕ → List Bool → List Bool) (decWit : ℕ → List Bool → List Bool)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (sigCap : ℕ → List Bool → List Bool → List Bool → ℕ)
    (A : WordROMTokenAdversary) (n : ℕ) (ck pk : List Bool) (s0 : State)
    (hpk : pk.length ≤ pkBound n) (hck : ck.length ≤ n)
    (hsigBound : ∀ p st sig st', (sig, st') ∈ (oracle p st).support →
      sig.length ≤ sigCap n ck p.message p.opening) :
    ProbOracleComp.runWith oracle
      (WordExtractedForgerOf.toTyped Decoder.bits
        ((extractedForgerWordOfROM d sdLen comLen rowLen chalLen expand decWit chalToIdx
          checkRel sigCap A).atKey ck) n pk) s0 =
    ProbOracleComp.runWith oracle
      (extractedForgerOfROM
        (wordExpandBit sdLen rowLen expand n) (wordDecWitBit rowLen decWit n)
        (wordChalToIdxBit d chalLen chalToIdx n)
        (wordVOLECheckRelBit d rowLen chalLen encWordPair checkRel n ck)
        (romTokenAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck) pk)
      s0 := by
  let encPairBB := Decoder.bits.pair Decoder.bits
  let normStmt : List Bool → List Bool := fun w => encWordPair (encPairBB.decode w)
  have hnormIdem : ∀ w, encWordPair (encPairBB.decode (normStmt w)) = normStmt w := fun w =>
    congrArg encWordPair (encPairBB.decode_enc _)
  dsimp only [WordExtractedForgerOf.toTyped, WordExtractedForgerOf.atKey,
    extractedForgerWordOfROM, extractedForgerOfROM]
  rw [romTokenAdversaryToTypedBounded]
  simp only [hpk, hck, and_self, ↓reduceIte, romTokenAdversaryToTyped, runWith_norm]
  let rep : WordVOLETraceState d × State →
      Protocols.VOLE.VOLEITHTraceState d (sdLen n) (comLen n) (rowLen n)
        (List Bool × List Bool) (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) ×
      State :=
    fun s => (repWordVOLETraceState d sdLen comLen rowLen chalLen encPairBB.decode n s.1, s.2)
  let inv : WordVOLETraceState d × State → Prop :=
    fun s => WordTraceLenInv d sdLen comLen rowLen chalLen normStmt n s.1
  have hInv0 : inv (([], []), s0) := by simp [inv, WordTraceLenInv]
  let lhsStep : ROMWordOp × List Bool →
      StateT (WordVOLETraceState d × State) PMF (List Bool) :=
    fun q st =>
      (ProbOracleComp.runWith
        (fun req sExt => oracle ((payloadDecoderOf Decoder.bits).decode req.2) sExt)
        (romVOLEHandlerWord d sdLen comLen rowLen chalLen normStmt
          (tokenSignBranchWord d sdLen comLen rowLen chalLen expand decWit chalToIdx
            checkRel sigCap) (n, encWordPair (pk, ck)) q st.1) st.2).map
        fun ⟨⟨a, b⟩, c⟩ => (a, b, c)
  let rhsStep : ROMWordOp × List Bool →
      StateT (Protocols.VOLE.VOLEITHTraceState d (sdLen n) (comLen n) (rowLen n)
        (List Bool × List Bool) (List Bool) (List Bool) (List Bool) (BitString (chalLen n)) ×
        State) PMF (List Bool) :=
    fun q st =>
      ProbOracleComp.runWith
        (fun qT stT =>
          (ProbOracleComp.runWith oracle
            ((romToExtractedInner
              (wordExpandBit sdLen rowLen expand n) (wordDecWitBit rowLen decWit n)
              (wordChalToIdxBit d chalLen chalToIdx n)
              (wordVOLECheckRelBit d rowLen chalLen encWordPair checkRel n ck) qT).run
              stT.1) stT.2).map
            fun ⟨⟨a, b⟩, c⟩ => (a, b, c))
        (romWordToTypedHandler d sdLen comLen rowLen chalLen n q) st
  have hBisim := ProbOracleComp.runWith_map_state_of_invariant lhsStep rhsStep rep inv
    (fun ⟨op, arg⟩ ⟨roSt, extSt⟩ hs a s' ha => by
      cases op
      · supp_cases ha [lhsStep, romVOLEHandlerWord, tokenSignBranchWord, runWith_norm] with
          ⟨⟨⟨_, _⟩, _⟩, ⟨vRes, hvRes, hcont⟩, heq⟩
        have hsup := (voleithVerifyWord_support d sdLen comLen rowLen chalLen expand chalToIdx
          normStmt hnormIdem checkRel n _ _ _ roSt hs hvRes).1
        by_cases hok : vRes.1 = true
        · supp_cases hcont [hok, runWith_norm]; rw [← heq.2]; exact hsup
        · supp_cases hcont [eq_false hok, runWith_norm]; rw [← heq.2]; exact hsup
      · supp_cases ha [lhsStep, romVOLEHandlerWord, runWith_norm]
        exact ⟨(memoizeLeafWord_support d sdLen comLen n
          ((wordLeafQueryDecoder d).decode arg) roSt.1 hs.1 ‹_›).1, hs.2⟩
      · supp_cases ha [lhsStep, romVOLEHandlerWord, runWith_norm]
        exact ⟨hs.1, (memoizeFSWord_support d comLen rowLen chalLen normStmt hnormIdem n
          (wordFSQueryDecoder.decode arg) roSt.2 hs.2 ‹_›).1⟩)
    (fun ⟨op, arg⟩ ⟨roSt, extSt⟩ hs => by
      cases op
      · dsimp only [lhsStep, rhsStep, romVOLEHandlerWord, tokenSignBranchWord,
          romWordToTypedHandler, romToExtractedInner, StateT.run, rep, repWordVOLETraceState]
        simp only [runWith_norm, pmf_norm, (Decoder.bits.pair Decoder.bits).decode_enc]
        have hv := eval_voleithVerifyWord_eq encPairBB d sdLen comLen rowLen chalLen expand
          chalToIdx checkRel n ck (wordTokenStmt (wordROMTokenRequestDecoder.decode arg))
          (wordROMTokenRequestDecoder.decode arg).proof roSt hs
        simp only [wordTokenStmt, encPairBB.decode_enc] at hv
        dsimp only [normStmt, encPairBB, StateT.run, repWordVOLETraceState,
          wordROMTokenRequestToTyped, ROMTokenRequest.stmt] at hv ⊢
        rw [← hv]
        simp only [pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun vRes _ => ?_
        by_cases hok : vRes.1 = true
        · simp only [hok, ↓reduceIte, runWith_norm, pmf_norm,
            (payloadDecoderOf Decoder.bits).decode_enc]
          rw [← extractWitnessBitsFromTrace_eq d sdLen comLen rowLen expand decWit n roSt.1
            (wordROMTokenRequestDecoder.decode arg).proof]
          refine PMF.bind_congr_on_support _ _ _ fun p hp => ?_
          rw [List.take_of_length_le (hsigBound _ extSt p.1 p.2 hp)]
        · simp only [eq_false hok, ite_false, runWith_norm, pmf_norm]
      · simp only [lhsStep, rhsStep, romVOLEHandlerWord, romWordToTypedHandler, rep,
          repWordVOLETraceState, StateT.run, romToExtractedInner, Protocols.VOLE.voleithMemoizeProg,
          OracleComp.sumHandler, RandomOracle.zoomStateT, runWith_norm, pmf_norm]
        rw [← eval_memoizeLeafWord_eq d sdLen comLen n ((wordLeafQueryDecoder d).decode arg) roSt.1]
        simp only [← PMF.bind_pure_comp, pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun outSt houtSt => ?_
        have hlen := memoizeLeafWord_support d sdLen comLen n
          ((wordLeafQueryDecoder d).decode arg) roSt.1 hs.1 houtSt
        rw [encBitString_apply, encBitString_apply, BitString.ofFn_ofList hlen.2.1,
          BitString.ofFn_ofList hlen.2.2.1]
      · simp only [lhsStep, rhsStep, romVOLEHandlerWord, romWordToTypedHandler, rep,
          repWordVOLETraceState, StateT.run, romToExtractedInner, Protocols.VOLE.voleithMemoizeProg,
          OracleComp.sumHandler, RandomOracle.zoomStateT, runWith_norm, pmf_norm]
        rw [← eval_memoizeFSWord_eq encPairBB d comLen rowLen chalLen n
          (wordFSQueryDecoder.decode arg) roSt.2 (fun q0 d0 hmem => (hs.2 q0 d0 hmem).1)]
        simp only [← PMF.bind_pure_comp, pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun outSt houtSt => ?_
        have hlen := memoizeFSWord_support d comLen rowLen chalLen normStmt hnormIdem n
          (wordFSQueryDecoder.decode arg) roSt.2 hs.2 houtSt
        rw [encBitString_apply, BitString.ofFn_ofList hlen.2.1])
    (A n (encWordPair (pk, ck))) (([], []), s0) hInv0
  have hBisim' := congrArg (PMF.map fun ⟨a, _, c⟩ => (a, c)) hBisim
  simp only [pmf_norm, Prod.map] at hBisim' ⊢
  simpa only [pmf_norm, rep, repWordVOLETraceState, repWordLeafTrace, repWordFSTrace,
    List.map_nil, id_eq, lhsStep, rhsStep, StateT.run] using hBisim'


private theorem eval_eufCmaExperiment_romToExtracted_eq
    (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (sigBound : ℕ → ℕ → ℕ)
    (hsigBound : ∀ n pk sk, (pk, sk) ∈ (S.keyGen n).eval.support →
      ∀ msg sig, sig ∈ (S.sign sk msg).eval.support → sig.length ≤ sigBound n msg.length)
    (d : ℕ) (sdLen comLen rowLen chalLen pkBound : ℕ → ℕ)
    (hpkBound : ∀ n pk sk, (pk, sk) ∈ (S.keyGen n).eval.support → pk.length ≤ pkBound n)
    (expand : ℕ → List Bool → List Bool) (decWit : ℕ → List Bool → List Bool)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (A : WordROMTokenAdversary) (n : ℕ) (ck : List Bool) (hck : ck.length ≤ n) :
    ((S.toScheme n).eufCmaExperiment
      (targetForger (wordPayloadTarget H n ck)
        (extractedForgerOfROM (wordExpandBit sdLen rowLen expand n)
          (wordDecWitBit rowLen decWit n) (wordChalToIdxBit d chalLen chalToIdx n)
          (wordVOLECheckRelBit d rowLen chalLen encWordPair checkRel n ck)
          (romTokenAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck)))).eval =
      (S.eufCmaGame
        (fun m spk => targetForgerWord sigBound (wordPayloadTarget H)
          (extractedForgerWordOfROM d sdLen comLen rowLen chalLen expand decWit chalToIdx
            checkRel
            (fun n' ck' msg' op' => sigBound n' (wordPayloadTarget H n' ck' msg' op').length)
            A) m (spk, ck)) n).eval := by
  let sigCap : ℕ → List Bool → List Bool → List Bool → ℕ :=
    fun n' ck' msg' op' => sigBound n' (wordPayloadTarget H n' ck' msg' op').length
  let F := extractedForgerWordOfROM d sdLen comLen rowLen chalLen expand decWit chalToIdx
    checkRel sigCap A
  rw [eval_eufCmaGame_targetForgerWord_eq S (wordPayloadTarget H) sigBound hsigBound F n ck]
  dsimp only [Signature.Scheme.eufCmaExperiment, Crypto.forgeExperiment, targetForger,
    WordSignatureScheme.toScheme]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  have hpkLen := hpkBound n keys.1 keys.2 hkeys
  simp only [ProbOracleComp.runLogWith, ProbOracleComp.eval_runState,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_simulate]
  have hEq := eval_runWith_romToExtracted_eq
    (fun payload st => (ProbOracleComp.runWith
      (fun q state => ProbComp.eval ((ProbOracleComp.logOracle
        (Crypto.Signer.ofSign S.sign keys.2) q state)))
      (ProbOracleComp.query (wordPayloadTarget H n ck payload.message payload.opening)) st))
    d sdLen comLen rowLen chalLen pkBound expand decWit chalToIdx checkRel sigCap A n ck
    keys.1 [] hpkLen hck (fun p st sig st' hs => by
      supp_cases hs [runWith_norm, ProbOracleComp.logOracle, Crypto.Signer.ofSign]
      exact hsigBound n keys.1 keys.2 hkeys _ _ ‹_›)
  rw [← hEq]

private theorem eval_bindingReduction_romToExtracted_eq
    (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (sigBound : ℕ → ℕ → ℕ)
    (hsigBound : ∀ n pk sk, (pk, sk) ∈ (S.keyGen n).eval.support →
      ∀ msg sig, sig ∈ (S.sign sk msg).eval.support → sig.length ≤ sigBound n msg.length)
    (d : ℕ) (sdLen comLen rowLen chalLen pkBound : ℕ → ℕ)
    (hpkBound : ∀ n pk sk, (pk, sk) ∈ (S.keyGen n).eval.support → pk.length ≤ pkBound n)
    (expand : ℕ → List Bool → List Bool) (decWit : ℕ → List Bool → List Bool)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (A : WordROMTokenAdversary) (n : ℕ) (ck : List Bool) (hck : ck.length ≤ n) :
    (bindingReduction (S.toScheme n) (wordPayloadTarget H n ck)
      (extractedForgerOfROM (wordExpandBit sdLen rowLen expand n)
        (wordDecWitBit rowLen decWit n) (wordChalToIdxBit d chalLen chalToIdx n)
        (wordVOLECheckRelBit d rowLen chalLen encWordPair checkRel n ck)
        (romTokenAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck))).eval =
      (bindingReductionWord S (wordPayloadTarget H) Decoder.bits
        (extractedForgerWordOfROM d sdLen comLen rowLen chalLen expand decWit chalToIdx checkRel
          (fun n' ck' msg' op' => sigBound n' (wordPayloadTarget H n' ck' msg' op').length)
          A) n ck).eval := by
  let sigCap : ℕ → List Bool → List Bool → List Bool → ℕ :=
    fun n' ck' msg' op' => sigBound n' (wordPayloadTarget H n' ck' msg' op').length
  let F := extractedForgerWordOfROM d sdLen comLen rowLen chalLen expand decWit chalToIdx
    checkRel sigCap A
  rw [eval_bindingReductionWord_eq S (wordPayloadTarget H) Decoder.bits F n ck]
  dsimp only [bindingReduction, runExtracted, WordSignatureScheme.toScheme]
  simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure]
  refine congrArg (PMF.map _) (PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_)
  have hpkLen := hpkBound n keys.1 keys.2 hkeys
  simp only [ProbOracleComp.runLog, ProbOracleComp.eval_runState]
  have hEq := eval_runWith_romToExtracted_eq
    (fun q state => ((fun r => (r, state ++ [(q, r)])) <$>
      S.sign keys.2 (wordPayloadTarget H n ck q.message q.opening)).eval)
    d sdLen comLen rowLen chalLen pkBound expand decWit chalToIdx checkRel sigCap A n ck
    keys.1 [] hpkLen hck (fun p st sig st' hs => by
      supp_cases hs
      exact hsigBound n keys.1 keys.2 hkeys _ _ ‹_›)
  exact congrArg (PMF.bind · fun a => PMF.pure ({ publicKey := keys.1, output := a.1, log := a.2 } :
    Execution (List Bool) (List Bool) (List Bool) (List Bool))) hEq.symm

/-- Conditional single-repetition transfer bound (not the cited end-to-end VOLE-ACT security
theorem): if `S` is EUF-CMA, `H` is collision resistant and poly-time, the VOLE parameters are
poly-time with negligible `2 ^ (-comLen n)`, the single-repetition check has
`VOLEITHSoundnessError` `ε_rel`, and the `IsOraclePPT` word-level ROM adversary `A` makes at most
`m n` signing queries, `Q_leaf n` leaf queries, and `Q_FS n` Fiat–Shamir queries (each
polynomially bounded), then `romUnextractedTokenWordGame` advantage is bounded by
`neg n + ((Q_FS n + m n : ℕ) : ℝ≥0) * ε_rel n` for a negligible function `neg`. The bound is
informative when `((Q_FS n + m n : ℕ) : ℝ≥0) * ε_rel n < 1`; as `accept_le_of_soundnessError`
shows, at constant depth `d`, any statement with a non-witness in the image of `decWit` is
accepted with probability at most `2 ^ d * ε_rel n` for every prover. Multi-repetition soundness
remains open under #7068. -/
theorem romUnextractedTokenWordGame_succProbability_le_negligible_add_of_soundnessError
    (S : WordSignatureScheme) (hS : S.EUFCMA)
    (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hHCR : CollisionResistant H)
    (d : ℕ) (sdLen comLen rowLen chalLen : ℕ → ℕ)
    (hsdLen : ComputableInPolyTime sdLen encUnary encUnary)
    (hcomLen : ComputableInPolyTime comLen encUnary encUnary)
    (hrowLen : ComputableInPolyTime rowLen encUnary encUnary)
    (hchalLen : ComputableInPolyTime chalLen encUnary encUnary)
    (hcomNeg : Negligible (fun n => ((2 : ℝ≥0) ^ comLen n)⁻¹))
    (expand : ℕ → List Bool → List Bool)
    (hexpand : ComputableInPolyTime (fun p : ℕ × List Bool => expand p.1 p.2)
      encParamInput encBits)
    (decWit : ℕ → List Bool → List Bool)
    (hdecWit : ComputableInPolyTime (fun p : ℕ × List Bool => decWit p.1 p.2)
      encParamInput encBits)
    (chalToIdx : ℕ → List Bool → Fin (2 ^ d))
    (hchalToIdx : ComputableInPolyTime (fun p : ℕ × List Bool => chalToIdx p.1 p.2)
      encParamInput (encFinEnum (Fin (2 ^ d))))
    (checkRel : ℕ → List Bool → List Bool → (Fin d → List Bool) →
      List Bool → List Bool → List Bool → Bool)
    (hcheckRel :
      ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool × (Fin d → List Bool) ×
            List Bool × List Bool × List Bool =>
          checkRel p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
        (encProd encUnary (encProd encBits (encProd encBits
          (encProd (encPi encBits) encVOLECheckTail)))) encBool)
    {ε_rel : ℕ → ℝ≥0}
    (hSound : ∀ n ck, Protocols.VOLE.VOLEITHSoundnessError
      (wordDecWitBit rowLen decWit n) (wordChalToIdxBit d chalLen chalToIdx n)
      (romTokenRel (wordPayloadTarget H n ck))
      (wordVOLECheckRelBit d rowLen chalLen encWordPair checkRel n ck) (ε_rel n))
    (A : WordROMTokenAdversary) (hA : Probability.IsOraclePPT encWordToken A)
    (m Q_leaf Q_FS : ℕ → ℕ)
    (hmPoly : PolynomiallyBounded m) (hQleafPoly : PolynomiallyBounded Q_leaf)
    (hQFSPoly : PolynomiallyBounded Q_FS)
    (hm : ∀ n pk ck, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (romWordOpCost .sign)) (A n (encWordPair (pk, ck))) (m n))
    (hleaf : ∀ n pk ck, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (romWordOpCost .leaf)) (A n (encWordPair (pk, ck))) (Q_leaf n))
    (hfs : ∀ n pk ck, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (romWordOpCost .fs)) (A n (encWordPair (pk, ck))) (Q_FS n)) :
    ∃ neg : ℕ → ℝ≥0, Negligible neg ∧
      ∀ n, Game.succProbability
        (romUnextractedTokenWordGame d sdLen comLen rowLen chalLen expand chalToIdx checkRel
          S H A n).eval ≤ neg n + ((Q_FS n + m n : ℕ) : ℝ≥0) * ε_rel n := by
  obtain ⟨sigBound, hsigPoly, hsigBound⟩ := S.toSignatureScheme.exists_sign_length_bound
  obtain ⟨cpk, dpk, hpkRaw⟩ := S.keyGen_ppt.length_le
  let pkBound : ℕ → ℕ := fun n => cpk * (n + 1) ^ dpk
  have hpkBound : ∀ n pk sk, (pk, sk) ∈ (S.keyGen n).eval.support → pk.length ≤ pkBound n := by
    intro n pk sk hkeys
    have hp := hpkRaw n (pk, sk) hkeys
    dsimp only [pkBound]
    enc_len at hp ⊢
  let sigCap : ℕ → List Bool → List Bool → List Bool → ℕ :=
    fun n ck msg op => sigBound n (wordPayloadTarget H n ck msg op).length
  have hsigCap : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × List Bool => sigCap p.1 p.2.1 p.2.2.1 p.2.2.2)
      encTargetArgs encUnary := by
    polytime [sigCap, wordPayloadTarget, encTargetArgs, encTargetArgsOf]
  let F := extractedForgerWordOfROM d sdLen comLen rowLen chalLen expand decWit chalToIdx
    checkRel sigCap A
  have hFPPT : Probability.IsOraclePPT encWordToken F :=
    isOraclePPT_extractedForgerWordOfROM d sdLen comLen rowLen chalLen hsdLen hcomLen hrowLen
      hchalLen expand hexpand decWit hdecWit chalToIdx hchalToIdx checkRel hcheckRel sigCap
      hsigCap hA
  have hforgeNeg := WordSignatureScheme.EUFCMA.negligible hS
    (sampledTargetForger sigBound H F) (isOraclePPT_sampledTargetForger hsigPoly hH hFPPT)
  have hcollNeg := CollisionResistantOn.negligible hHCR (targetCollisionFinder S H F)
    (isPPT_targetCollisionFinder S hH hFPPT)
  have hqCost := isCostBounded_romTokenAdversaryToTypedBounded d sdLen comLen rowLen chalLen
    pkBound hm hleaf hfs
  let numPoly : ℕ → ℕ := fun n =>
    (Q_leaf n + m n * (2 ^ d - 1)) *
      ((Q_leaf n + m n * (2 ^ d - 1)) + 2 ^ d * (Q_FS n + m n))
  have hnumPoly : PolynomiallyBounded numPoly := by
    dsimp [numPoly]
    fun_prop
  let comSlack : ℕ → ℝ≥0 := fun n => (numPoly n : ℝ≥0) / (2 : ℝ≥0) ^ comLen n
  have hcomSlackNeg : Negligible comSlack := Negligible.polynomiallyBounded_div hnumPoly hcomNeg
  let ksBound : ℕ → ℝ≥0 := fun n =>
    Protocols.VOLE.voleithKSBound d (comLen n) (Q_leaf n + m n * (2 ^ d - 1))
      (Q_FS n + m n) (ε_rel n)
  have hksEq : ∀ n, ksBound n = comSlack n + ((Q_FS n + m n : ℕ) : ℝ≥0) * ε_rel n :=
    fun n => voleithKSBound_eq_slack_add d (comLen n) (Q_leaf n) (Q_FS n) (m n) (ε_rel n)
  refine ⟨fun n =>
      Game.succProbability (S.eufCmaGame (sampledTargetForger sigBound H F) n).eval +
        Game.succProbability
          (collisionGame H (fun _ _ => true) (targetCollisionFinder S H F) n).eval +
        comSlack n,
    (hforgeNeg.add hcollNeg).add hcomSlackNeg, fun n => ?_⟩
  have hle :
      (romUnextractedTokenWordGame d sdLen comLen rowLen chalLen expand chalToIdx checkRel
          S H A n).eval true ≤
        (S.eufCmaGame (sampledTargetForger sigBound H F) n).eval true +
          (collisionGame H (fun _ _ => true) (targetCollisionFinder S H F) n).eval true +
            (ksBound n : ENNReal) := by
    dsimp only [romUnextractedTokenWordGame, collisionGame]
    rw [ProbComp.eval_bind, eval_eufCmaGame_sampledTargetForger_eq S sigBound H F n,
      ProbComp.eval_bind]
    simp only [PMF.bind_apply]
    calc ∑' ck, (ProbComp.eval (BitString.sampleList n)) ck *
            (ProbComp.eval (runROMUnextractedTokenWord d sdLen comLen rowLen chalLen expand
              chalToIdx checkRel S A n ck >>= fun run =>
              pure (romTokenAccept (S.toScheme n) (wordPayloadTarget H n ck) run))) true
        ≤ ∑' ck, (ProbComp.eval (BitString.sampleList n)) ck *
            ((S.eufCmaGame (fun m spk =>
                targetForgerWord sigBound (wordPayloadTarget H) F m (spk, ck)) n).eval true +
              (ProbComp.eval (targetCollisionFinder S H F n ck >>= fun pair =>
                pure (isCollision H (fun _ _ => true) n ck pair.1 pair.2))) true +
              (ksBound n : ENNReal)) := by
          refine tsum_le_tsum fun ck => ?_
          by_cases hckMem : ck ∈ (ProbComp.eval (BitString.sampleList n)).support
          · refine mul_le_mul_of_nonneg_left ?_ bot_le
            have hckLen : ck.length ≤ n := by
              rw [BitString.eval_sampleList, BitString.mem_support_uniformList_iff] at hckMem
              exact hckMem.le
            rw [ProbComp.eval_bind, eval_runROMUnextractedToken_eq d sdLen comLen rowLen chalLen
              pkBound expand chalToIdx checkRel S A n ck hckLen (hpkBound n)]
            have hUnext := ENNReal.coe_le_coe.mpr (unextractedTokenExperiment_succProbability_le
              (wordExpandBit sdLen rowLen expand n) (wordDecWitBit rowLen decWit n)
              (wordChalToIdxBit d chalLen chalToIdx n) (S.toScheme n) (wordPayloadTarget H n ck)
              (wordVOLECheckRelBit d rowLen chalLen encWordPair checkRel n ck) (hSound n ck)
              (romTokenAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n ck)
              (m := m n) (Q_leaf := Q_leaf n) (Q_FS := Q_FS n)
              (fun pk => (hqCost n ck pk).1) (fun pk => (hqCost n ck pk).2.1)
              (fun pk => (hqCost n ck pk).2.2))
            simp only [Experiment.succProbability, Game.succProbability, ENNReal.coe_add,
              ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), romUnextractedTokenExperiment,
              ProbComp.eval_map, PMF.map] at hUnext
            rw [eval_eufCmaExperiment_romToExtracted_eq S H sigBound
              (fun m pk sk hk => hsigBound m (pk, sk) hk) d sdLen comLen rowLen chalLen pkBound
              hpkBound expand decWit chalToIdx checkRel A n ck hckLen] at hUnext
            have hbindLe :
                (bindingExperiment (S.toScheme n) (wordPayloadTarget H n ck)
                  (extractedForgerOfROM (wordExpandBit sdLen rowLen expand n)
                    (wordDecWitBit rowLen decWit n) (wordChalToIdxBit d chalLen chalToIdx n)
                    (wordVOLECheckRelBit d rowLen chalLen encWordPair checkRel n ck)
                    (romTokenAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n
                      ck))).eval true ≤
                (ProbComp.eval (targetCollisionFinder S H F n ck >>= fun pair =>
                  pure (isCollision H (fun _ _ => true) n ck pair.1 pair.2))) true := by
              have hEq : (bindingExperiment (S.toScheme n) (wordPayloadTarget H n ck)
                  (extractedForgerOfROM (wordExpandBit sdLen rowLen expand n)
                    (wordDecWitBit rowLen decWit n) (wordChalToIdxBit d chalLen chalToIdx n)
                    (wordVOLECheckRelBit d rowLen chalLen encWordPair checkRel n ck)
                    (romTokenAdversaryToTypedBounded d sdLen comLen rowLen chalLen pkBound A n
                      ck))).eval =
                (bindingExperiment (S.toScheme n) (wordPayloadTarget H n ck)
                  (WordExtractedForgerOf.toTyped Decoder.bits (F.atKey ck) n)).eval := by
                simp only [bindingExperiment, ProbComp.eval_map]
                rw [eval_bindingReduction_romToExtracted_eq S H sigBound
                  (fun m pk sk hk => hsigBound m (pk, sk) hk) d sdLen comLen rowLen chalLen
                  pkBound hpkBound expand decWit chalToIdx checkRel A n ck hckLen,
                  eval_bindingReductionWord_eq]
              rw [hEq]
              exact bindingExperiment_le_collision S H F n ck
            simpa only [ProbComp.eval_pure, Function.comp_def] using
              hUnext.trans (add_le_add (add_le_add le_rfl hbindLe) le_rfl)
          · rw [(PMF.apply_eq_zero_iff _ _).mpr hckMem, zero_mul, zero_mul]
      _ = _ := by simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hle' :
      (romUnextractedTokenWordGame d sdLen comLen rowLen chalLen expand chalToIdx checkRel
          S H A n).eval true ≤
        ((S.eufCmaGame (sampledTargetForger sigBound H F) n).eval true +
          (collisionGame H (fun _ _ => true) (targetCollisionFinder S H F) n).eval true) +
          ((comSlack n + ((Q_FS n + m n : ℕ) : ℝ≥0) * ε_rel n : ℝ≥0) : ENNReal) := by
    simpa only [hksEq, ENNReal.coe_add, add_assoc] using hle
  have hnn := succProbability_le_add_of_ennreal
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) hle'
  rw [ENNReal.toNNReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at hnn
  simpa only [Game.succProbability] using hnn


end

end Cslib.Crypto.AnonymousToken
