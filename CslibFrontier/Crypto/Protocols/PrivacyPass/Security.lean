/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.OPRF.Security
public import CslibFrontier.Crypto.Protocols.PrivacyPass.Spec
public import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Security of RFC 9578 Privacy Pass VOPRF: One-More Unforgeability and Unlinkability

This module formalizes the two core security properties of RFC 9578 Privacy Pass VOPRF tokens
(S. Celi, A. Davidson, S. Valdez, and C. A. Wood, *Privacy Pass Issuance Protocols*, IETF RFC
9578, June 2024; Section 5, locator not verified) on top of the merged RFC 9497 VOPRF
specification (`CslibFrontier.Crypto.Protocols.OPRF.RFC9497.Spec`) and the merged word-level
ROM Diffie–Hellman OPRF security framework (`CslibFrontier.Crypto.Protocols.OPRF.Scheme`,
`CslibFrontier.Crypto.Protocols.OPRF.Security`):

1. **One-More Token Unforgeability (`oneMoreForgeGame`, `OneMoreTokenUnforgeable`):** in the
   random-oracle direct-evaluation issuance model (`OPRFOp`: `.hashIn`, `.hashOut`, and `.eval`),
   an oracle adversary given `(n, d, pk)` (`pk = F.encode d (k • g)` in VOPRF mode
   `includePK = true`, or `[]` in base OPRF mode `includePK = false`) makes adaptive `.eval`
   issuance queries and outputs a `TokenForgeryAttempt` of candidate `(tokenInput, authenticator)`
   `TokenClaim`s, winning iff all claimed `tokenInput`s are pairwise distinct, strictly outnumber
   the `.eval` issuance queries, and every claim verifies against the server's VOPRF evaluation.
   * **Certified strict-PPT reduction to `OPRFWordPRF` and standard `CDH` (zero novel hardness
     assumptions):** `omufToOPRFDistinguisher` (certified `IsOraclePPTOn` in
     `isOraclePPTOn_omufToOPRFDistinguisher`) logs `.eval` queries, selects the first unqueried
     claim via the pigeonhole principle, and checks it with a single `.eval` query.
     `oneMoreForgeGame_prob_le` and `succProbability_oneMoreForgeGame_le` establish the exact
     concrete bound `Pr[oneMoreForgeGame] ≤ Game.advantage ... + 1 / 2 ^ (outLen n)`.
   * **Asymptotic unforgeability:** `OPRFWordPRF.oneMoreTokenUnforgeable`,
     `WordCDH.oneMoreTokenUnforgeable`, and `CDH.oneMoreTokenUnforgeable` derive asymptotic
     `OneMoreTokenUnforgeable` whenever `outLen` is polynomial-time computable in unary and
     eventually satisfies `n ≤ outLen n`.
   * **Non-vacuity:** `zeroOutLenForger` achieves `Pr[oneMoreForgeGame] = 1` when `outLen = 0`
     (`oneMoreForgeGame_zeroOutLen_prob_eq_one`, `not_oneMoreTokenUnforgeable_zeroOutLen`),
     showing that super-logarithmic output length is load-bearing.
2. **Token Unlinkability (exact group-level, fair-coin word-level, and negative attack witness):**
   * **Exact information-theoretic unlinkability (`unlinkabilityGame`,
     `unlinkability_advantage_eq_zero`):** for any two valid `(nonce, challengeDigest)` pairs
     sharing the issuer's `tokenKeyId` whose `tokenInput`s hash away from `0`, any (even
     unbounded and randomized) adversarial issuer inspecting the blinded `BlindTokenRequest`
     has exact distinguishing advantage `0`, proved directly from
     `Cslib.Crypto.Protocols.OPRF.RFC9497.blind_distrib_eq_of_ne_zero`.
   * **Fair-coin word-level statistical unlinkability (`wordUnlinkabilityGame`,
     `wordUnlinkability_advantage_le`, `wordUnlinkability_negligible`):** replacing exact uniform
     unit sampling with `PrimeOrderGroupFamily.sampleNonzeroExp` via `oprfBlind1Word` bounds
     any issuer's advantage by `2 / 2 ^ n`, proved directly from
     `Cslib.Crypto.Protocols.OPRF.oprf1_receiver_blindness`.
   * **Negative attack witness (`unblindedTokenRequest`, `unblindedDistinguisher`,
     `unblinded_unlinkability_advantage_eq_one`):** removing scalar blinding lets an explicit
     distinguishing issuer achieve exact advantage `1` whenever `H1 ti₀ ≠ H1 ti₁`.

## Scope and model boundaries

* **Direct-evaluation issuance oracle vs. blind issuance:** `oneMoreForgeGame` grants adaptive
  access to the direct evaluation oracle `x ↦ H'(x, k • H(x))` of `OPRFOp` (matching
  `OPRFWordPRF` in `CslibFrontier.Crypto.Protocols.OPRF.Security`), so standard
  `PrimeOrderGroupFamily.CDH` suffices without one-more gap Diffie–Hellman (`OneMoreGapDH`).
  Full blind-element issuance (`B ↦ k • B` on arbitrary adversarially chosen group elements `B`)
  is outside the scope of `OPRFWordPRF` and requires interactive one-more DH assumptions.
* **Single-key unlinkability:** `unlinkabilityGame` and `wordUnlinkabilityGame` fix a common
  `tokenKeyId` across both worlds so `truncatedTokenKeyId` does not trivially distinguish two
  different issuer keys.

## Main definitions

* `Cslib.Crypto.Protocols.PrivacyPass.TokenClaim`,
  `Cslib.Crypto.Protocols.PrivacyPass.encTokenClaim`,
  `Cslib.Crypto.Protocols.PrivacyPass.TokenForgeryAttempt`,
  `Cslib.Crypto.Protocols.PrivacyPass.encTokenForgeryAttempt`: forgery-claim records and encodings.
* `Cslib.Crypto.Protocols.PrivacyPass.oneMoreForgeGame`,
  `Cslib.Crypto.Protocols.PrivacyPass.OneMoreTokenUnforgeable`: ROM one-more token
  unforgeability game and asymptotic security predicate.
* `Cslib.Crypto.Protocols.PrivacyPass.omufToOPRFDistinguisher`,
  `Cslib.Crypto.Protocols.PrivacyPass.zeroOutLenForger`: certified `OPRFWordPRF` reduction
  distinguisher and degenerate-length non-vacuity forger.
* `Cslib.Crypto.Protocols.PrivacyPass.TokenMintParams`,
  `Cslib.Crypto.Protocols.PrivacyPass.WordTokenRequest`,
  `Cslib.Crypto.Protocols.PrivacyPass.unlinkabilityGame`,
  `Cslib.Crypto.Protocols.PrivacyPass.wordCreateTokenRequest`,
  `Cslib.Crypto.Protocols.PrivacyPass.wordUnlinkabilityGame`,
  `Cslib.Crypto.Protocols.PrivacyPass.unblindedTokenRequest`,
  `Cslib.Crypto.Protocols.PrivacyPass.unblindedUnlinkabilityGame`,
  `Cslib.Crypto.Protocols.PrivacyPass.unblindedDistinguisher`: exact, fair-coin word-level, and
  unblinded negative-control issuer unlinkability games.

## Main results

* `Cslib.Crypto.Protocols.PrivacyPass.isOraclePPTOn_omufToOPRFDistinguisher`: uniform strict
  oracle-PPT certificate for `omufToOPRFDistinguisher`.
* `Cslib.Crypto.Protocols.PrivacyPass.succProbability_oneMoreForgeGame_le`,
  `Cslib.Crypto.Protocols.PrivacyPass.oneMoreForgeGame_prob_le`: concrete one-more forgery
  bounds in `ℝ≥0` and `Pr[e] : ℝ`.
* `Cslib.Crypto.Protocols.PrivacyPass.OPRFWordPRF.oneMoreTokenUnforgeable`,
  `Cslib.Crypto.Protocols.PrivacyPass.WordCDH.oneMoreTokenUnforgeable`,
  `Cslib.Crypto.Protocols.PrivacyPass.CDH.oneMoreTokenUnforgeable`: asymptotic one-more token
  unforgeability from `OPRFWordPRF`, `WordCDH`, and standard `CDH`.
* `Cslib.Crypto.Protocols.PrivacyPass.oneMoreForgeGame_zeroOutLen_prob_eq_one`,
  `Cslib.Crypto.Protocols.PrivacyPass.not_oneMoreTokenUnforgeable_zeroOutLen`: non-vacuity
  witness for `oneMoreForgeGame`.
* `Cslib.Crypto.Protocols.PrivacyPass.unlinkability_advantage_eq_zero`,
  `Cslib.Crypto.Protocols.PrivacyPass.unlinkability_prob_eq`: exact information-theoretic issuer
  unlinkability (`advantage = 0`).
* `Cslib.Crypto.Protocols.PrivacyPass.wordUnlinkability_advantage_le`,
  `Cslib.Crypto.Protocols.PrivacyPass.wordUnlinkability_negligible`: fair-coin word-level
  statistical unlinkability (`advantage ≤ 2 / 2 ^ n`).
* `Cslib.Crypto.Protocols.PrivacyPass.unblinded_unlinkability_advantage_eq_one`: negative attack
  witness achieving exact advantage `1` without blinding.

## References

* S. Celi, A. Davidson, S. Valdez, and C. A. Wood, *Privacy Pass Issuance Protocols*, IETF RFC
  9578, June 2024 (locator not verified).
* [A. Davidson, A. Faz-Hernandez, N. Sullivan, and C. A. Wood, *Oblivious Pseudorandom Functions
  (OPRFs) Using Prime-Order Groups*, IETF RFC 9497, December 2023]
  [DavidsonFazHernandezSullivanWood2023] (locator not verified).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 11.6.3 (eq. (11.21), pp. 454–456) and Exercise 11.3
  (p. 458).
-/

public section

namespace Cslib.Crypto.Protocols.PrivacyPass

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.OPRF
open Cslib.Crypto.Protocols.OPRF.RFC9497
open Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Part 1: One-More Token Unforgeability (OMUF) -/

/-- A candidate `(tokenInput, authenticator)` pair submitted in the Privacy Pass one-more token
unforgeability game. -/
@[ext] structure TokenClaim where
  /-- Serialized token input bitstring (modeling the canonical `tokenInput`). -/
  tokenInput : List Bool
  /-- Claimed VOPRF authenticator bitstring. -/
  authenticator : List Bool
  deriving DecidableEq, Repr

/-- Encoding of `TokenClaim`: delimited `tokenInput` followed by `authenticator`. -/
enc_structure encTokenClaim : TokenClaim where
  tokenInput : encBits, authenticator : encBits

/-- Output of a Privacy Pass one-more token unforgeability adversary: a list of candidate
`TokenClaim`s. -/
@[ext] structure TokenForgeryAttempt where
  /-- Candidate `(tokenInput, authenticator)` claims produced by the adversary. -/
  claims : List TokenClaim
  deriving DecidableEq, Repr

/-- Encoding of `TokenForgeryAttempt`: framed list of `TokenClaim`s. -/
enc_structure encTokenForgeryAttempt : TokenForgeryAttempt where
  claims : (encList encTokenClaim)

/-- Real-world OMUF oracle handler: delegates `.hashIn`, `.hashOut`, and `.eval` identically to
`oprfPRFRealHandler`, while recording every `.eval` token input onto the issuance log `issued`. -/
@[expose] noncomputable def omufRealHandler (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (outLen k : ℕ) (req : OPRFOp × List Bool) :
    StateT ((List (List Bool × List Bool) × List (List Bool × List Bool)) × List (List Bool))
      ProbComp (List Bool) :=
  fun (st, issued) => do
    let (reply, st') ← oprfPRFRealHandler F n d outLen k req st
    let issued' := match req.1 with
      | .eval => req.2 :: issued
      | _ => issued
    return (reply, (st', issued'))

/-- Evaluate a single `TokenClaim` against `oprfPRFRealHandler`, returning `true` iff the real
VOPRF evaluation on `c.tokenInput` equals `c.authenticator`. -/
@[expose] noncomputable def evalRealTokenClaim (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (outLen k : ℕ) (c : TokenClaim) :
    StateT (List (List Bool × List Bool) × List (List Bool × List Bool)) ProbComp Bool :=
  fun st => do
    let (expected, st') ← oprfPRFRealHandler F n d outLen k (.eval, c.tokenInput) st
    return (expected == c.authenticator, st')

/-- Sequentially verify every `TokenClaim` in `claims` against `oprfPRFRealHandler`, returning
`true` iff every claim matches the issuer's real VOPRF evaluation. -/
@[expose] noncomputable def verifyRealTokenClaims (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (outLen k : ℕ) : List TokenClaim →
    StateT (List (List Bool × List Bool) × List (List Bool × List Bool)) ProbComp Bool
  | [] => fun st => pure (true, st)
  | c :: cs => fun st => do
      let (ok, st₁) ← evalRealTokenClaim F n d outLen k c st
      if ok then
        verifyRealTokenClaims F n d outLen k cs st₁
      else
        pure (false, st₁)

/-- Privacy Pass One-More Token Unforgeability (OMUF) game in the ROM direct-evaluation issuance
model: samples `d ← setup n` and key pair `kp ← oprfKeyGenWord F n d`, runs `adversary (n, d, pk)`
(`pk = kp.publicKey` when `includePK = true` for VOPRF mode; `[]` when `includePK = false`) with
oracle access to `OPRFOp`, and outputs `true` iff all claimed `tokenInput`s are pairwise distinct,
strictly outnumber the `.eval` issuance queries, and every claim verifies against the issuer's
real VOPRF evaluation. -/
@[expose] noncomputable def oneMoreForgeGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (includePK : Bool) (outLen : ℕ → ℕ)
    (adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp TokenForgeryAttempt)
    (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let kp ← oprfKeyGenWord F n d
    let pk := if includePK then kp.publicKey else []
    let (attempt, (st, issued)) ←
      ((adversary (n, d, pk)).runState fun q =>
        omufRealHandler F n d (outLen n) kp.secretKey q).run (([], []), [])
    if (attempt.claims.map TokenClaim.tokenInput).Nodup ∧
        issued.length < attempt.claims.length then
      Prod.fst <$> verifyRealTokenClaims F n d (outLen n) kp.secretKey attempt.claims st
    else
      pure false

/-- Asymptotic One-More Token Unforgeability in the ROM direct-evaluation issuance model: every
uniform strict oracle-PPT adversary wins `oneMoreForgeGame` with negligible probability. -/
@[expose] def OneMoreTokenUnforgeable (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (includePK : Bool) (outLen : ℕ → ℕ) : Prop :=
  ∀ adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp TokenForgeryAttempt,
    IsOraclePPTOn (encOPRFPRFInput F) encTokenForgeryAttempt adversary →
      Negligible fun n =>
        Game.succProbability (oneMoreForgeGame F setup includePK outLen adversary n)

/-! ### Certified `OPRFWordPRF` reduction distinguisher -/

private noncomputable def oprfReplyLimit (F : PrimeOrderGroupFamily) (outLen : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) : OPRFOp → ℕ
  | .hashIn => F.elemLenBound d
  | .hashOut => outLen n
  | .eval => outLen n

private noncomputable def omufLogHandler (F : PrimeOrderGroupFamily) (outLen : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) (req : OPRFOp × List Bool) :
    StateT (List (List Bool)) (FunctionOracleComp OPRFOp) (List Bool) :=
  fun issued =>
    (fun reply => (reply, match req.1 with | .eval => req.2 :: issued | _ => issued)) <$>
      (List.take (oprfReplyLimit F outLen n d req.1) <$>
        ProbOracleComp.query (spec := fun _ : OPRFOp × List Bool => List Bool) req)

private noncomputable def runWithIssuanceLog (F : PrimeOrderGroupFamily) (outLen : ℕ → ℕ)
    (adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp TokenForgeryAttempt)
    (input : ℕ × F.Desc × List Bool) :
    FunctionOracleComp OPRFOp (TokenForgeryAttempt × List (List Bool)) :=
  (OracleComp.interpret
    (OracleComp.sumHandler
      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (omufLogHandler F outLen input.1 input.2.1))
    (adversary input)).run []

private def selectFreshClaim (attempt : TokenForgeryAttempt) (issued : List (List Bool)) :
    Option TokenClaim :=
  if decide ((attempt.claims.map TokenClaim.tokenInput).Nodup) &&
      decide (issued.length < attempt.claims.length) then
    attempt.claims.find? fun c => !issued.contains c.tokenInput
  else
    none

/-- Explicit `OPRFWordPRF` distinguisher reducing One-More Token Unforgeability to `OPRFWordPRF`:
runs `adversary` while logging all `.eval` issuance queries, selects the first unqueried forged
claim via the pigeonhole principle, and verifies that single claim with one external `.eval`
query. -/
noncomputable def omufToOPRFDistinguisher (F : PrimeOrderGroupFamily)
    (outLen : ℕ → ℕ)
    (adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp TokenForgeryAttempt)
    (input : ℕ × F.Desc × List Bool) : FunctionOracleComp OPRFOp Bool := do
  let (attempt, issued) ← runWithIssuanceLog F outLen adversary input
  (selectFreshClaim attempt issued).elim (pure false) fun freshClaim =>
    (· == freshClaim.authenticator) <$>
      (List.take (outLen input.1) <$>
        ProbOracleComp.query (spec := fun _ : OPRFOp × List Bool => List Bool)
          (.eval, freshClaim.tokenInput))

/-! #### Pigeonhole lemma and PPT certification -/

private theorem selectFreshClaim_isSome_of_valid {attempt : TokenForgeryAttempt}
    {issued : List (List Bool)}
    (hnodup : (attempt.claims.map TokenClaim.tokenInput).Nodup)
    (hlt : issued.length < attempt.claims.length) :
    ∃ c, selectFreshClaim attempt issued = some c ∧
      c ∈ attempt.claims ∧ c.tokenInput ∉ issued := by
  have hex : ∃ c ∈ attempt.claims, (!issued.contains c.tokenInput) = true := by
    by_contra hall
    push Not at hall
    have hsub : (attempt.claims.map TokenClaim.tokenInput).toFinset ⊆ issued.toFinset := by
      intro x hx
      rw [List.mem_toFinset, List.mem_map] at hx
      obtain ⟨c, hc, rfl⟩ := hx
      have hmem : issued.contains c.tokenInput = true := by
        have hne := hall c hc
        cases hb : issued.contains c.tokenInput
        · exact absurd (by rw [hb]; rfl) hne
        · rfl
      exact List.mem_toFinset.mpr (List.contains_iff_mem.mp hmem)
    have hcard : (attempt.claims.map TokenClaim.tokenInput).toFinset.card =
        attempt.claims.length := by
      rw [List.toFinset_card_of_nodup hnodup, List.length_map]
    have hle : attempt.claims.length ≤ issued.length := by
      calc attempt.claims.length
          = (attempt.claims.map TokenClaim.tokenInput).toFinset.card := hcard.symm
        _ ≤ issued.toFinset.card := Finset.card_le_card hsub
        _ ≤ issued.length := List.toFinset_card_le issued
    omega
  have hsome : (attempt.claims.find? fun c => !issued.contains c.tokenInput).isSome := by
    rw [List.find?_isSome]
    exact hex
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
  refine ⟨c, ?_, List.mem_of_find?_eq_some hc, ?_⟩
  · simp only [selectFreshClaim, decide_eq_true hnodup, decide_eq_true hlt, Bool.and_self,
      ↓reduceIte, hc]
  · have hpred := List.find?_some hc
    simp only [Bool.not_eq_true'] at hpred
    intro hm
    have ht := List.contains_iff_mem.mpr hm
    rw [hpred] at ht
    cases ht

private theorem selectFreshClaim_eq_some_not_mem {attempt : TokenForgeryAttempt}
    {issued : List (List Bool)} {c : TokenClaim}
    (h : selectFreshClaim attempt issued = some c) : c.tokenInput ∉ issued := by
  unfold selectFreshClaim at h
  split_ifs at h
  have hpred := List.find?_some h
  simp only [Bool.not_eq_true'] at hpred
  intro hm
  have ht := List.contains_iff_mem.mpr hm
  rw [hpred] at ht
  cases ht

private theorem computableInPolyTime_oprfReplyLimit {F : PrimeOrderGroupFamily}
    {outLen : ℕ → ℕ} (hout : ComputableInPolyTime outLen encUnary encUnary)
    {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → F.Desc} {op : γ → OPRFOp}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hop : ComputableInPolyTime op encIn (encFinEnum OPRFOp)) :
    ComputableInPolyTime (fun a => oprfReplyLimit F outLen (n a) (d a) (op a)) encIn encUnary := by
  have hcond : ComputableInPolyTime (fun a => decide (op a = OPRFOp.hashIn)) encIn encBool :=
    ComputableInPolyTime.decide_eq' hop (.const OPRFOp.hashIn)
  have helem : ComputableInPolyTime (fun a => F.elemLenBound (d a)) encIn encUnary :=
    F.computableInPolyTime_elemLenBound hd
  have hout' : ComputableInPolyTime (fun a => outLen (n a)) encIn encUnary := hout.comp hn
  refine (ComputableInPolyTime.ite' hcond helem hout').of_enc_eq fun a => ?_
  cases op a <;> rfl

private theorem isOraclePPTOn_omufLogHandlerStep {F : PrimeOrderGroupFamily}
    {outLen : ℕ → ℕ} (hout : ComputableInPolyTime outLen encUnary encUnary) :
    IsOraclePPTOn
      (encHandlerCall (encOPRFPRFInput F) (encFinEnum OPRFOp) (encList encBits))
      (encProd encBits (encList encBits))
      fun ⟨caller, req, issued⟩ => omufLogHandler F outLen caller.1 caller.2.1 req issued := by
  have hlim : ComputableInPolyTime
      (fun p : (ℕ × F.Desc × List Bool) × (OPRFOp × List Bool) × List (List Bool) =>
        oprfReplyLimit F outLen p.1.1 p.1.2.1 p.2.1.1)
      (encHandlerCall (encOPRFPRFInput F) (encFinEnum OPRFOp) (encList encBits)) encUnary :=
    computableInPolyTime_oprfReplyLimit hout (by polytime) (by polytime) (by polytime)
  have hq : IsOraclePPTOn
      (encHandlerCall (encOPRFPRFInput F) (encFinEnum OPRFOp) (encList encBits)) encBits
      fun p : (ℕ × F.Desc × List Bool) × (OPRFOp × List Bool) × List (List Bool) =>
        List.take (oprfReplyLimit F outLen p.1.1 p.1.2.1 p.2.1.1) <$>
          ProbOracleComp.query (spec := fun _ : OPRFOp × List Bool => List Bool) p.2.1 :=
    IsOraclePPTOn.query_take_with (opEncoding := encFinEnum OPRFOp)
      (by polytime) (by polytime) hlim
  have hpost : ComputableInPolyTime
      (fun q : ((ℕ × F.Desc × List Bool) × (OPRFOp × List Bool) × List (List Bool)) × List Bool =>
        (q.2, if q.1.2.1.1 == OPRFOp.eval then q.1.2.1.2 :: q.1.2.2 else q.1.2.2))
      (encProd (encHandlerCall (encOPRFPRFInput F) (encFinEnum OPRFOp) (encList encBits)) encBits)
      (encProd encBits (encList encBits)) := by
    polytime
  refine (hq.map_with
      (f := fun p reply => (reply, if p.2.1.1 == OPRFOp.eval then p.2.1.2 :: p.2.2 else p.2.2))
      hpost).of_eq fun ⟨caller, req, issued⟩ => ?_
  rcases req with ⟨op, w⟩
  cases op <;> rfl

private theorem isOraclePPTOn_runWithIssuanceLog {F : PrimeOrderGroupFamily}
    {outLen : ℕ → ℕ} (hout : ComputableInPolyTime outLen encUnary encUnary)
    {adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp TokenForgeryAttempt}
    (hA : IsOraclePPTOn (encOPRFPRFInput F) encTokenForgeryAttempt adversary) :
    IsOraclePPTOn (encOPRFPRFInput F) (encProd encTokenForgeryAttempt (encList encBits))
      (runWithIssuanceLog F outLen adversary) := by
  refine hA.run_interpret_preprocess_open_of_cons_le
    (operationEncoding := encFinEnum OPRFOp) (entryEncoding := encBits)
    (handler := fun caller => omufLogHandler F outLen caller.1 caller.2.1)
    (prepare := id) (initial := fun _ => [])
    (entryBound := fun _ w => w.length)
    (by polytime) (isOraclePPTOn_omufLogHandlerStep hout) (by polytime) (by growth_poly) ?_
  intro caller req issued result hresult
  obtain ⟨reply, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
  cases req.1
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨req.2, rfl, le_rfl⟩

private theorem computableInPolyTime_selectFreshClaim {γ : Type} {encIn : γ ↪ List Bool}
    {attempt : γ → TokenForgeryAttempt} {issued : γ → List (List Bool)}
    (hatt : ComputableInPolyTime attempt encIn encTokenForgeryAttempt)
    (hiss : ComputableInPolyTime issued encIn (encList encBits)) :
    ComputableInPolyTime (fun a => selectFreshClaim (attempt a) (issued a))
      encIn (encSilentOption encTokenClaim) := by
  have hclaims : ComputableInPolyTime (fun a => (attempt a).claims) encIn
      (encList encTokenClaim) := by
    fun_prop
  have hinputs : ComputableInPolyTime
      (fun a => (attempt a).claims.map TokenClaim.tokenInput) encIn (encList encBits) :=
    ComputableInPolyTime.mapWith (encP := encBool)
      (f := fun p : Bool × TokenClaim => p.2.tokenInput)
      (by polytime) (.const false) hclaims
  have hnodup : ComputableInPolyTime
      (fun a => decide ((attempt a).claims.map TokenClaim.tokenInput).Nodup) encIn encBool :=
    ComputableInPolyTime.decide_nodup_bits hinputs
  have hlt : ComputableInPolyTime
      (fun a => decide ((issued a).length < (attempt a).claims.length)) encIn encBool := by
    have hl1 : ComputableInPolyTime (fun a => (issued a).length) encIn encUnary :=
      ComputableInPolyTime.length_list' hiss
    have hl2 : ComputableInPolyTime (fun a => (attempt a).claims.length) encIn encUnary :=
      ComputableInPolyTime.length_list' hclaims
    exact ComputableInPolyTime.unary_lt' hl1 hl2
  have hcond : ComputableInPolyTime
      (fun a => decide ((attempt a).claims.map TokenClaim.tokenInput).Nodup &&
        decide ((issued a).length < (attempt a).claims.length)) encIn encBool := by
    fun_prop
  have hfind : ComputableInPolyTime
      (fun a => (attempt a).claims.find? fun c => !(issued a).contains c.tokenInput)
      encIn (encSilentOption encTokenClaim) := by
    refine ComputableInPolyTime.findWithInput hclaims ?_
    have hmem : ComputableInPolyTime
        (fun p : γ × TokenClaim => (issued p.1).contains p.2.tokenInput)
        (encProd encIn encTokenClaim) encBool :=
      ComputableInPolyTime.contains (hiss.comp (.fst _ _)) (by fun_prop)
    have hnot : ComputableInPolyTime Bool.not encBool encBool :=
      ComputableInPolyTime.of_finite Bool.not
    exact hnot.comp hmem
  have hnone : ComputableInPolyTime (fun _ : γ => (none : Option TokenClaim))
      encIn (encSilentOption encTokenClaim) :=
    ComputableInPolyTime.const none
  exact ComputableInPolyTime.ite' hcond hfind hnone

/-- `omufToOPRFDistinguisher` is uniform strict oracle-PPT whenever `outLen` is computable in
polynomial time (in unary) and `adversary` is uniform strict oracle-PPT. -/
theorem isOraclePPTOn_omufToOPRFDistinguisher {F : PrimeOrderGroupFamily}
    {outLen : ℕ → ℕ} (hout : ComputableInPolyTime outLen encUnary encUnary)
    {adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp TokenForgeryAttempt}
    (hA : IsOraclePPTOn (encOPRFPRFInput F) encTokenForgeryAttempt adversary) :
    IsOraclePPTOn (encOPRFPRFInput F) encBool
      (omufToOPRFDistinguisher F outLen adversary) := by
  have hrun := isOraclePPTOn_runWithIssuanceLog hout hA
  refine hrun.bind_with ?_
  have hsel : ComputableInPolyTime
      (fun p : (ℕ × F.Desc × List Bool) × (TokenForgeryAttempt × List (List Bool)) =>
        selectFreshClaim p.2.1 p.2.2)
      (encProd (encOPRFPRFInput F) (encProd encTokenForgeryAttempt (encList encBits)))
      (encSilentOption encTokenClaim) :=
    computableInPolyTime_selectFreshClaim (by polytime) (by polytime)
  refine IsOraclePPTOn.optionElim hsel (by realize_ppt) ?_
  have hq : IsOraclePPTOn
      (encProd (encProd (encOPRFPRFInput F) (encProd encTokenForgeryAttempt (encList encBits)))
        encTokenClaim) encBits
      fun q => List.take (outLen q.1.1.1) <$>
        ProbOracleComp.query (spec := fun _ : OPRFOp × List Bool => List Bool)
          (OPRFOp.eval, q.2.tokenInput) :=
    IsOraclePPTOn.query_take OPRFOp.eval (by polytime)
      (hout.comp (ComputableInPolyTime.fst _ _ |>.comp
        (ComputableInPolyTime.fst _ _ |>.comp (ComputableInPolyTime.fst _ _))))
  exact hq.map_with (by polytime)

/-! #### Real-world and ideal-world probability bounds -/

private theorem lookup_memoize_of_ne {Key Value : Type} [BEq Key] [LawfulBEq Key]
    (compute : Key → ProbComp Value) {k₁ k₂ : Key} (hne : k₁ ≠ k₂)
    (cache : List (Key × Value)) {v : Value} {cache' : List (Key × Value)}
    (hmem : (v, cache') ∈ (ProbComp.eval (memoize compute k₁ cache)).support) :
    cache'.lookup k₂ = cache.lookup k₂ := by
  rw [ProbComp.eval_memoize] at hmem
  rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp hmem with
    ⟨_, hEq⟩ | ⟨_, _, hEq⟩
  · dsimp only at hEq
    rw [hEq]
  · dsimp only at hEq
    rw [hEq]
    simp [List.lookup, beq_false_of_ne hne.symm]

private theorem eval_memoize_fst_eq_of_lookup_eq {Key Value : Type} [BEq Key]
    (compute : Key → ProbComp Value) (k : Key) {c₁ c₂ : List (Key × Value)}
    (hlook : c₁.lookup k = c₂.lookup k) :
    (ProbComp.eval (memoize compute k c₁)).map Prod.fst =
      (ProbComp.eval (memoize compute k c₂)).map Prod.fst := by
  simp only [memoize, hlook]
  cases c₂.lookup k with
  | none => simp [pmf_norm]
  | some v => simp [pmf_norm]

private theorem evalRealTokenClaim_after_ne (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (outLen k : ℕ) {x₀ : List Bool} {c : TokenClaim} (hne : x₀ ≠ c.tokenInput)
    (st : List (List Bool × List Bool) × List (List Bool × List Bool)) :
    ProbComp.eval (do
      let (_, st₁) ← oprfPRFRealHandler F n d outLen k (.eval, x₀) st
      Prod.fst <$> evalRealTokenClaim F n d outLen k c st₁) =
    ProbComp.eval (Prod.fst <$> evalRealTokenClaim F n d outLen k c st) := by
  rcases st with ⟨cH, cH'⟩
  have hstep : ∀ (r₁ : List Bool × List (List Bool × List Bool)),
      r₁ ∈ (ProbComp.eval (memoize (fun _ => oprfSampleGroupWord F n d) x₀ cH)).support →
      ∀ (r₂ : List Bool × List (List Bool × List Bool)),
      r₂ ∈ (ProbComp.eval (memoize (fun _ => BitString.sampleList outLen)
        (encProd encBits encBits (x₀, F.smul (d, k, r₁.1))) cH')).support →
      ProbComp.eval (Prod.fst <$> evalRealTokenClaim F n d outLen k c (r₁.2, r₂.2)) =
        ProbComp.eval (Prod.fst <$> evalRealTokenClaim F n d outLen k c (cH, cH')) := by
    intro r₁ hr₁ r₂ hr₂
    have hlookH : r₁.2.lookup c.tokenInput = cH.lookup c.tokenInput :=
      lookup_memoize_of_ne _ hne cH hr₁
    have hlookH' : ∀ hWord : List Bool,
        r₂.2.lookup (encProd encBits encBits (c.tokenInput, F.smul (d, k, hWord))) =
          cH'.lookup (encProd encBits encBits (c.tokenInput, F.smul (d, k, hWord))) := by
      intro hWord
      have hqne : encProd encBits encBits (x₀, F.smul (d, k, r₁.1)) ≠
          encProd encBits encBits (c.tokenInput, F.smul (d, k, hWord)) := fun heq =>
        hne (Prod.mk.inj ((encProd encBits encBits).injective heq)).1
      exact lookup_memoize_of_ne _ hqne cH' hr₂
    have h1 : (ProbComp.eval (memoize (fun _ => oprfSampleGroupWord F n d) c.tokenInput r₁.2)).map
        Prod.fst =
        (ProbComp.eval (memoize (fun _ => oprfSampleGroupWord F n d) c.tokenInput cH)).map
          Prod.fst :=
      eval_memoize_fst_eq_of_lookup_eq _ c.tokenInput hlookH
    have h2 : ∀ hWord : List Bool,
        (ProbComp.eval (memoize (fun _ => BitString.sampleList outLen)
          (encProd encBits encBits (c.tokenInput, F.smul (d, k, hWord))) r₂.2)).map Prod.fst =
        (ProbComp.eval (memoize (fun _ => BitString.sampleList outLen)
          (encProd encBits encBits (c.tokenInput, F.smul (d, k, hWord))) cH')).map Prod.fst :=
      fun hWord => eval_memoize_fst_eq_of_lookup_eq _ _ (hlookH' hWord)
    have hrewrite (cA cB : List (List Bool × List Bool)) :
        ProbComp.eval (Prod.fst <$> evalRealTokenClaim F n d outLen k c (cA, cB)) =
          ((ProbComp.eval (memoize (fun _ => oprfSampleGroupWord F n d) c.tokenInput cA)).map
            Prod.fst).bind fun hWord =>
            ((ProbComp.eval (memoize (fun _ => BitString.sampleList outLen)
              (encProd encBits encBits (c.tokenInput, F.smul (d, k, hWord))) cB)).map
              Prod.fst).map (· == c.authenticator) := by
      simp [evalRealTokenClaim, oprfPRFRealHandler, pmf_norm]
    rw [hrewrite r₁.2 r₂.2, hrewrite cH cH', h1]
    exact congrArg (PMF.bind _) (funext fun hWord => congrArg (PMF.map _) (h2 hWord))
  simp only [oprfPRFRealHandler, pmf_norm]
  have hinner : ∀ r₁ ∈ (ProbComp.eval (memoize (fun _ => oprfSampleGroupWord F n d) x₀ cH)).support,
      ((ProbComp.eval (memoize (fun _ => BitString.sampleList outLen)
        (encProd encBits encBits (x₀, F.smul (d, k, r₁.1))) cH')).bind fun r₂ =>
        PMF.map Prod.fst (ProbComp.eval (evalRealTokenClaim F n d outLen k c (r₁.2, r₂.2)))) =
      PMF.map Prod.fst (ProbComp.eval (evalRealTokenClaim F n d outLen k c (cH, cH'))) :=
    fun r₁ hr₁ => by
      rw [PMF.bind_congr_on_support _ _
        (fun _ => PMF.map Prod.fst
          (ProbComp.eval (evalRealTokenClaim F n d outLen k c (cH, cH'))))
        (fun r₂ hr₂ => by simpa only [ProbComp.eval_map] using hstep r₁ hr₁ r₂ hr₂),
        PMF.bind_const]
  rw [PMF.bind_congr_on_support _ _
    (fun _ => PMF.map Prod.fst (ProbComp.eval (evalRealTokenClaim F n d outLen k c (cH, cH'))))
    hinner, PMF.bind_const]

private theorem verifyRealTokenClaims_prob_le_mem (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (outLen k : ℕ) (claims : List TokenClaim)
    (hnodup : (claims.map TokenClaim.tokenInput).Nodup) {c : TokenClaim} (hc : c ∈ claims)
    (st : List (List Bool × List Bool) × List (List Bool × List Bool)) :
    (ProbComp.eval (Prod.fst <$> verifyRealTokenClaims F n d outLen k claims st)) true ≤
      (ProbComp.eval (Prod.fst <$> evalRealTokenClaim F n d outLen k c st)) true := by
  induction claims generalizing st with
  | nil => cases hc
  | cons c₀ cs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨hnotmem, hnodup_cs⟩ := hnodup
    rcases List.mem_cons.mp hc with rfl | hcs
    · simp only [verifyRealTokenClaims, pmf_norm, PMF.bind_apply]
      refine tsum_le_tsum fun r => ?_
      rcases r with ⟨ok, st₁⟩
      cases ok
      · simp
      · simp only [↓reduceIte, Function.comp_apply, PMF.pure_apply, mul_one]
        exact mul_le_of_le_one_right zero_le (PMF.coe_le_one _ true)
    · have hne : c₀.tokenInput ≠ c.tokenInput := fun heq =>
        hnotmem (List.mem_map.mpr ⟨c, hcs, heq.symm⟩)
      have h1 : (ProbComp.eval (Prod.fst <$> verifyRealTokenClaims F n d outLen k (c₀ :: cs) st))
            true ≤
          (ProbComp.eval (do
            let (_, st₁) ← oprfPRFRealHandler F n d outLen k (.eval, c₀.tokenInput) st
            Prod.fst <$> evalRealTokenClaim F n d outLen k c st₁)) true := by
        simp only [verifyRealTokenClaims, evalRealTokenClaim, pmf_norm, PMF.bind_apply]
        refine tsum_le_tsum fun r => ?_
        rcases r with ⟨expected, st₁⟩
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        cases expected == c₀.authenticator
        · simp
        · simpa only [↓reduceIte, evalRealTokenClaim, pmf_norm, PMF.bind_apply] using
            ih hnodup_cs hcs st₁
      exact h1.trans_eq (congrFun (congrArg DFunLike.coe
        (evalRealTokenClaim_after_ne F n d outLen k hne st)) true)

private def RealCacheLenBounded (F : PrimeOrderGroupFamily) (d : F.Desc) (outLen : ℕ)
    (st : List (List Bool × List Bool) × List (List Bool × List Bool)) : Prop :=
  (∀ p ∈ st.1, p.2.length ≤ F.elemLenBound d) ∧ (∀ p ∈ st.2, p.2.length ≤ outLen)

private theorem mem_of_lookup_eq_some {Key Value : Type} [BEq Key] [LawfulBEq Key]
    {k : Key} {v : Value} {l : List (Key × Value)} (h : l.lookup k = some v) :
    (k, v) ∈ l := by
  induction l with
  | nil => cases h
  | cons p ps ih =>
    rcases p with ⟨k', v'⟩
    simp only [List.lookup] at h
    cases hbeq : (k == k')
    · rw [hbeq] at h
      exact List.mem_cons_of_mem _ (ih h)
    · rw [hbeq] at h
      cases h
      have hk : k = k' := eq_of_beq hbeq
      subst hk
      exact List.mem_cons_self

private theorem memoize_len_step {compute : List Bool → ProbComp (List Bool)}
    {bound : ℕ} (hval : ∀ q, ∀ y ∈ (ProbComp.eval (compute q)).support, y.length ≤ bound)
    {q : List Bool} {cache : List (List Bool × List Bool)}
    (hcache : ∀ p ∈ cache, p.2.length ≤ bound)
    {y : List Bool} {cache' : List (List Bool × List Bool)}
    (hmem : (y, cache') ∈ (ProbComp.eval (memoize compute q cache)).support) :
    y.length ≤ bound ∧ ∀ p ∈ cache', p.2.length ≤ bound := by
  rw [ProbComp.eval_memoize] at hmem
  rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp hmem with
    ⟨hlook, hEq⟩ | ⟨_, hy, hEq⟩
  · dsimp only at hlook hEq
    rw [hEq]
    exact ⟨hcache (q, y) (mem_of_lookup_eq_some hlook), hcache⟩
  · dsimp only at hy hEq
    rw [hEq]
    refine ⟨hval q y hy, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hval q y hy
    · exact hcache p hp'

private theorem oprfPRFRealHandler_len_preserved (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (outLen : ℕ → ℕ) (k : ℕ) (req : OPRFOp × List Bool)
    {st : List (List Bool × List Bool) × List (List Bool × List Bool)}
    (hst : RealCacheLenBounded F d (outLen n) st)
    {reply : List Bool} {st' : List (List Bool × List Bool) × List (List Bool × List Bool)}
    (hmem : (reply, st') ∈ (ProbComp.eval (oprfPRFRealHandler F n d (outLen n) k req st)).support) :
    reply.length ≤ oprfReplyLimit F outLen n d req.1 ∧ RealCacheLenBounded F d (outLen n) st' := by
  have hH_val : ∀ _ : List Bool, ∀ y ∈ (ProbComp.eval (oprfSampleGroupWord F n d)).support,
      y.length ≤ F.elemLenBound d := by
    intro _ y hy
    supp_cases hy [oprfSampleGroupWord] with ⟨e, _, rfl⟩
    exact F.length_smul_encode_le_elemLenBound d e (F.generator d)
  have hB_val : ∀ _ : List Bool, ∀ y ∈ (ProbComp.eval (BitString.sampleList (outLen n))).support,
      y.length ≤ outLen n := by
    intro _ y hy
    rw [BitString.eval_sampleList] at hy
    exact le_of_eq (BitString.length_of_mem_support_uniformList hy)
  rcases st with ⟨cH, cH'⟩
  rcases hst with ⟨hcH, hcH'⟩
  rcases hop : req.1 with _ | _ | _
  · supp_cases hmem [oprfPRFRealHandler, hop] with ⟨⟨hWord, cH₁⟩, hmr, rfl, rfl⟩
    obtain ⟨hlen, hcH₁⟩ := memoize_len_step hH_val hcH hmr
    exact ⟨hlen, hcH₁, hcH'⟩
  · supp_cases hmem [oprfPRFRealHandler, hop] with ⟨⟨y, cH₁'⟩, hmr, rfl, rfl⟩
    obtain ⟨hlen, hcH₁'⟩ := memoize_len_step hB_val hcH' hmr
    exact ⟨hlen, hcH, hcH₁'⟩
  · supp_cases hmem [oprfPRFRealHandler, hop] with ⟨⟨hWord, cH₁⟩, hmr1, ⟨y, cH₁'⟩, hmr2, rfl, rfl⟩
    obtain ⟨_, hcH₁⟩ := memoize_len_step hH_val hcH hmr1
    obtain ⟨hlen, hcH₁'⟩ := memoize_len_step hB_val hcH' hmr2
    exact ⟨hlen, hcH₁, hcH₁'⟩

private theorem runWith_runWithIssuanceLog_real_eq {α : Type} (F : PrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (outLen : ℕ → ℕ) (k : ℕ)
    (prog : FunctionOracleComp OPRFOp α)
    (st : List (List Bool × List Bool) × List (List Bool × List Bool))
    (hst : RealCacheLenBounded F d (outLen n) st) (issued : List (List Bool)) :
    ProbOracleComp.runWith
        (fun req s => ProbComp.eval (oprfPRFRealHandler F n d (outLen n) k req s))
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (omufLogHandler F outLen n d))
          prog).run issued) st =
      (ProbOracleComp.runWith
        (fun req s => ProbComp.eval (omufRealHandler F n d (outLen n) k req s))
        prog (st, issued)).map fun (a, (st', iss')) => ((a, iss'), st') := by
  rw [ProbOracleComp.runWith_run_interpret]
  induction prog using ProbOracleComp.induction generalizing st issued with
  | pure a =>
    simp only [runWith_norm, pmf_norm]
  | sample_bind m cont ih =>
    simp only [runWith_norm, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun x => ih x st hst issued)
  | query_bind req cont ih =>
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    have hstepL :
        ProbOracleComp.runWith
          (fun req s => ProbComp.eval (oprfPRFRealHandler F n d (outLen n) k req s))
          ((omufLogHandler F outLen n d req).run issued) st =
        (ProbComp.eval (oprfPRFRealHandler F n d (outLen n) k req st)).map fun r =>
          ((List.take (oprfReplyLimit F outLen n d req.1) r.1,
            match req.1 with | .eval => req.2 :: issued | _ => issued), r.2) := by
      simp only [StateT.run, omufLogHandler, runWith_norm, pmf_norm]
      rfl
    have hstepR :
        ProbComp.eval (omufRealHandler F n d (outLen n) k req (st, issued)) =
        (ProbComp.eval (oprfPRFRealHandler F n d (outLen n) k req st)).map fun r =>
          (r.1, (r.2, match req.1 with | .eval => req.2 :: issued | _ => issued)) := by
      simp only [omufRealHandler, pmf_norm]
      rfl
    rw [hstepL, hstepR]
    simp only [pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun r hr => ?_
    rcases r with ⟨reply, st₁⟩
    obtain ⟨hlen, hst₁⟩ := oprfPRFRealHandler_len_preserved F n d outLen k req hst hr
    rw [List.take_of_length_le hlen]
    exact ih reply st₁ hst₁ _

private theorem runWith_omufRealHandler_support_lenBounded {α : Type} (F : PrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (outLen : ℕ → ℕ) (k : ℕ) (prog : FunctionOracleComp OPRFOp α)
    (st : List (List Bool × List Bool) × List (List Bool × List Bool))
    (hst : RealCacheLenBounded F d (outLen n) st) (issued : List (List Bool))
    {a : α} {st' : List (List Bool × List Bool) × List (List Bool × List Bool)}
    {issued' : List (List Bool)}
    (hmem : (a, (st', issued')) ∈
      (ProbOracleComp.runWith
        (fun req s => ProbComp.eval (omufRealHandler F n d (outLen n) k req s))
        prog (st, issued)).support) :
    RealCacheLenBounded F d (outLen n) st' := by
  induction prog using ProbOracleComp.induction generalizing st issued with
  | pure x =>
    simp only [runWith_norm, pmf_norm, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    obtain ⟨_, rfl, _⟩ := hmem
    exact hst
  | sample_bind m cont ih =>
    simp only [runWith_norm, pmf_norm, PMF.mem_support_bind_iff] at hmem
    obtain ⟨x, _, hx⟩ := hmem
    exact ih x st hst issued hx
  | query_bind req cont ih =>
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query] at hmem
    have hstep : ProbComp.eval (omufRealHandler F n d (outLen n) k req (st, issued)) =
        (ProbComp.eval (oprfPRFRealHandler F n d (outLen n) k req st)).map fun r =>
          (r.1, (r.2, match req.1 with | .eval => req.2 :: issued | _ => issued)) := by
      simp only [omufRealHandler, pmf_norm]
      rfl
    rw [hstep, PMF.bind_map, PMF.mem_support_bind_iff] at hmem
    obtain ⟨⟨reply, st₁⟩, hr, hcont⟩ := hmem
    have hst₁ := (oprfPRFRealHandler_len_preserved F n d outLen k req hst hr).2
    exact ih reply st₁ hst₁ _ hcont

private theorem oneMoreForgeGame_true_le_realDistinguisher (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (includePK : Bool) (outLen : ℕ → ℕ)
    (adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp TokenForgeryAttempt)
    (n : ℕ) :
    oneMoreForgeGame F setup includePK outLen adversary n true ≤
      oprfPRFWordRealGame F setup includePK outLen
        (omufToOPRFDistinguisher F outLen adversary) n true := by
  simp only [oneMoreForgeGame, oprfPRFWordRealGame, Game.withSetup, omufToOPRFDistinguisher,
    runWithIssuanceLog, ProbOracleComp.eval_runState, pmf_norm, PMF.bind_apply]
  refine tsum_le_tsum fun d => mul_le_mul_of_nonneg_left ?_ zero_le
  refine tsum_le_tsum fun kp => mul_le_mul_of_nonneg_left ?_ zero_le
  set pk := if includePK then kp.publicKey else []
  rw [ProbOracleComp.runWith_bind]
  have hrun := runWith_runWithIssuanceLog_real_eq F n d outLen kp.secretKey
    (adversary (n, d, pk)) ([], []) ⟨by simp, by simp⟩ []
  rw [hrun]
  simp only [pmf_norm, PMF.bind_apply]
  refine tsum_le_tsum fun r => ?_
  rcases r with ⟨attempt, ⟨st, issued⟩⟩
  by_cases hr : (attempt, (st, issued)) ∈
      (ProbOracleComp.runWith
        (fun req s => ProbComp.eval (omufRealHandler F n d (outLen n) kp.secretKey req s))
        (adversary (n, d, pk)) (([], []), [])).support
  · refine mul_le_mul_of_nonneg_left ?_ zero_le
    have hst : RealCacheLenBounded F d (outLen n) st :=
      runWith_omufRealHandler_support_lenBounded F n d outLen kp.secretKey
        (adversary (n, d, pk)) ([], []) ⟨by simp, by simp⟩ [] hr
    by_cases hvalid : (attempt.claims.map TokenClaim.tokenInput).Nodup ∧
        issued.length < attempt.claims.length
    · obtain ⟨c, hsel, hmem, _⟩ := selectFreshClaim_isSome_of_valid hvalid.1 hvalid.2
      simp only [hvalid, hsel, Option.elim_some, runWith_norm, pmf_norm]
      have hle := verifyRealTokenClaims_prob_le_mem F n d (outLen n) kp.secretKey
        attempt.claims hvalid.1 hmem st
      refine hle.trans_eq ?_
      simp only [evalRealTokenClaim, pmf_norm, PMF.bind_apply]
      refine tsum_congr fun q => ?_
      rcases q with ⟨y, st'⟩
      by_cases hy : (y, st') ∈
          (ProbComp.eval (oprfPRFRealHandler F n d (outLen n) kp.secretKey
            (.eval, c.tokenInput) st)).support
      · have hyLen : y.length ≤ outLen n :=
          (oprfPRFRealHandler_len_preserved F n d outLen kp.secretKey
            (.eval, c.tokenInput) hst hy).1
        simp only [Function.comp_apply, List.take_of_length_le hyLen]
      · have hzero : ProbComp.eval
            (oprfPRFRealHandler F n d (outLen n) kp.secretKey (.eval, c.tokenInput) st) (y, st') =
            0 := by
          simpa [PMF.mem_support_iff] using hy
        simp [hzero]
    · simp [hvalid]
  · have hzero : (ProbOracleComp.runWith
        (fun req s => ProbComp.eval (omufRealHandler F n d (outLen n) kp.secretKey req s))
        (adversary (n, d, pk)) (([], []), [])) (attempt, (st, issued)) = 0 := by
      simpa [PMF.mem_support_iff] using hr
    simp [hzero]

/-! #### Ideal-world upper bound (`≤ 1 / 2 ^ outLen n`) -/

private def IdealEvalSubset (issued : List (List Bool))
    (st : List (List Bool × List Bool) × List (List Bool × List Bool) ×
      List (List Bool × List Bool)) : Prop :=
  ∀ p ∈ st.2.2, p.1 ∈ issued

private theorem oprfPRFIdealHandler_eval_subset (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (outLen : ℕ) (req : OPRFOp × List Bool)
    {st : List (List Bool × List Bool) × List (List Bool × List Bool) ×
      List (List Bool × List Bool)}
    {issued : List (List Bool)} (hsub : IdealEvalSubset issued st)
    {reply : List Bool}
    {st' : List (List Bool × List Bool) × List (List Bool × List Bool) ×
      List (List Bool × List Bool)}
    (hmem : (reply, st') ∈ (ProbComp.eval (oprfPRFIdealHandler F n d outLen req st)).support) :
    IdealEvalSubset (match req.1 with | .eval => req.2 :: issued | _ => issued) st' := by
  rcases st with ⟨cH, cH', cEval⟩
  rcases hop : req.1 with _ | _ | _
  · supp_cases hmem [oprfPRFIdealHandler, hop] with ⟨⟨_, _⟩, _, rfl, rfl⟩
    exact hsub
  · supp_cases hmem [oprfPRFIdealHandler, hop] with ⟨⟨_, _⟩, _, rfl, rfl⟩
    exact hsub
  · supp_cases hmem [oprfPRFIdealHandler, hop] with ⟨⟨y, cEval₁⟩, hmr, rfl, rfl⟩
    rw [ProbComp.eval_memoize] at hmr
    intro p hp
    rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp hmr with
      ⟨_, hEq⟩ | ⟨_, _, hEq⟩
    · rw [hEq] at hp
      exact List.mem_cons_of_mem _ (hsub p hp)
    · rw [hEq] at hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hsub p hp')

private theorem runWith_runWithIssuanceLog_ideal_support {α : Type} (F : PrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (outLen : ℕ → ℕ)
    (prog : FunctionOracleComp OPRFOp α)
    (st : List (List Bool × List Bool) × List (List Bool × List Bool) ×
      List (List Bool × List Bool))
    (issued : List (List Bool)) (hsub : IdealEvalSubset issued st)
    {a : α} {issued' : List (List Bool)}
    {st' : List (List Bool × List Bool) × List (List Bool × List Bool) ×
      List (List Bool × List Bool)}
    (hmem : ((a, issued'), st') ∈
      (ProbOracleComp.runWith
        (fun req s => ProbComp.eval (oprfPRFIdealHandler F n d (outLen n) req s))
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (omufLogHandler F outLen n d))
          prog).run issued) st).support) :
    IdealEvalSubset issued' st' := by
  rw [ProbOracleComp.runWith_run_interpret] at hmem
  induction prog using ProbOracleComp.induction generalizing st issued with
  | pure x =>
    simp only [runWith_norm, pmf_norm, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    obtain ⟨⟨_, rfl⟩, rfl⟩ := hmem
    exact hsub
  | sample_bind m cont ih =>
    rw [ProbOracleComp.runWith_sample_bind, PMF.map_bind, PMF.mem_support_bind_iff] at hmem
    obtain ⟨y, _, hy⟩ := hmem
    exact ih y st issued hsub hy
  | query_bind req cont ih =>
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query] at hmem
    have hstep :
        ProbOracleComp.runWith
          (fun req s => ProbComp.eval (oprfPRFIdealHandler F n d (outLen n) req s))
          ((omufLogHandler F outLen n d req).run issued) st =
        (ProbComp.eval (oprfPRFIdealHandler F n d (outLen n) req st)).map fun r =>
          ((List.take (oprfReplyLimit F outLen n d req.1) r.1,
            match req.1 with | .eval => req.2 :: issued | _ => issued), r.2) := by
      simp only [StateT.run, omufLogHandler, runWith_norm, pmf_norm]
      rfl
    rw [hstep] at hmem
    simp only [pmf_norm, PMF.mem_support_bind_iff] at hmem
    obtain ⟨⟨reply, st₁⟩, hr, hcont⟩ := hmem
    have hsub₁ := oprfPRFIdealHandler_eval_subset F n d (outLen n) req hsub hr
    exact ih (List.take (oprfReplyLimit F outLen n d req.1) reply) st₁ _ hsub₁ hcont

private theorem idealDistinguisher_true_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (includePK : Bool) (outLen : ℕ → ℕ)
    (adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp TokenForgeryAttempt)
    (n : ℕ) :
    oprfPRFWordIdealGame F setup includePK outLen
        (omufToOPRFDistinguisher F outLen adversary) n true ≤
      ((1 / 2 ^ outLen n : ℝ≥0) : ℝ≥0∞) := by
  have hbound_le : ∀ (d : F.Desc) (kp : OPRFKeyPair),
      (ProbOracleComp.runWith
        (fun q s => ProbComp.eval (oprfPRFIdealHandler F n d (outLen n) q s))
        (omufToOPRFDistinguisher F outLen adversary
          (n, d, if includePK then kp.publicKey else []))
        ([], [], [])).map Prod.fst true ≤ ((1 / 2 ^ outLen n : ℝ≥0) : ℝ≥0∞) := by
    intro d kp
    set pk := if includePK then kp.publicKey else []
    unfold omufToOPRFDistinguisher runWithIssuanceLog
    rw [ProbOracleComp.runWith_bind]
    simp only [pmf_norm, PMF.bind_apply]
    set dist := ProbOracleComp.runWith
      (fun q s => ProbComp.eval (oprfPRFIdealHandler F n d (outLen n) q s))
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (omufLogHandler F outLen n d))
        (adversary (n, d, pk))).run [])
      ([], [], [])
    have hpt : ∀ r,
        dist r *
        ((ProbOracleComp.runWith
          (fun q s => ProbComp.eval (oprfPRFIdealHandler F n d (outLen n) q s))
          ((selectFreshClaim r.1.1 r.1.2).elim (pure false) fun freshClaim =>
            (· == freshClaim.authenticator) <$>
              (List.take (outLen n) <$>
                ProbOracleComp.query (spec := fun _ : OPRFOp × List Bool => List Bool)
                  (.eval, freshClaim.tokenInput)))
          r.2).map Prod.fst true) ≤
        dist r * ((1 / 2 ^ outLen n : ℝ≥0) : ℝ≥0∞) := by
      intro r
      rcases r with ⟨⟨attempt, issued⟩, ⟨cH, cH', cEval⟩⟩
      by_cases hmem : ((attempt, issued), (cH, cH', cEval)) ∈ dist.support
      · refine mul_le_mul_of_nonneg_left ?_ zero_le
        have hsub := runWith_runWithIssuanceLog_ideal_support F n d outLen
          (adversary (n, d, pk)) ([], [], []) [] (by simp [IdealEvalSubset]) hmem
        cases hsel : selectFreshClaim attempt issued with
        | none =>
          simp only [Option.elim_none, runWith_norm, pmf_norm, PMF.pure_apply, reduceCtorEq,
            ↓reduceIte]
          exact bot_le
        | some freshClaim =>
          have hnotmem : freshClaim.tokenInput ∉ issued := selectFreshClaim_eq_some_not_mem hsel
          have hlookup : cEval.lookup freshClaim.tokenInput = none :=
            List.lookup_eq_none_iff.mpr fun p hp =>
              bne_iff_ne.mpr fun heq => hnotmem (heq ▸ hsub p hp)
          simp only [Option.elim_some, runWith_norm, pmf_norm, oprfPRFIdealHandler, memoize,
            hlookup, BitString.eval_sampleList]
          change ((BitString.uniformList (outLen n)).bind
            (PMF.pure ∘ fun y => List.take (outLen n) y == freshClaim.authenticator)) true ≤ _
          rw [PMF.bind_pure_comp]
          have hmap : ((BitString.uniformList (outLen n)).map
              fun y => List.take (outLen n) y == freshClaim.authenticator) =
              (BitString.uniformList (outLen n)).map fun y => y == freshClaim.authenticator :=
            Cslib.Probability.PMF.map_congr_on_support _ _ _ fun y hy => by
              have hlen : y.length ≤ outLen n :=
                le_of_eq (BitString.length_of_mem_support_uniformList hy)
              rw [List.take_of_length_le hlen]
          rw [hmap]
          have heq_apply :
              ((BitString.uniformList (outLen n)).map fun y => y == freshClaim.authenticator) true =
                BitString.uniformList (outLen n) freshClaim.authenticator := by
            rw [PMF.map_apply]
            rw [tsum_eq_single freshClaim.authenticator (fun y hy => by simp [hy])]
            simp
          rw [heq_apply]
          have hle := BitString.uniformList_apply_le (outLen n) freshClaim.authenticator
          simpa only [ENNReal.coe_div (pow_ne_zero (outLen n) two_ne_zero), ENNReal.coe_one,
            ENNReal.coe_pow, ENNReal.coe_ofNat] using hle
      · have hzero : dist ((attempt, issued), (cH, cH', cEval)) = 0 := by
          simpa [PMF.mem_support_iff] using hmem
        simp [hzero]
    calc ∑' r, dist r *
          ((ProbOracleComp.runWith
            (fun q s => ProbComp.eval (oprfPRFIdealHandler F n d (outLen n) q s))
            ((selectFreshClaim r.1.1 r.1.2).elim (pure false) fun freshClaim =>
              (· == freshClaim.authenticator) <$>
                (List.take (outLen n) <$>
                  ProbOracleComp.query (spec := fun _ : OPRFOp × List Bool => List Bool)
                    (.eval, freshClaim.tokenInput)))
            r.2).map Prod.fst true)
        ≤ ∑' r, dist r * ((1 / 2 ^ outLen n : ℝ≥0) : ℝ≥0∞) := tsum_le_tsum hpt
      _ = ((1 / 2 ^ outLen n : ℝ≥0) : ℝ≥0∞) := by
            rw [ENNReal.tsum_mul_right, dist.tsum_coe, one_mul]
  simp only [oprfPRFWordIdealGame, Game.withSetup, ProbOracleComp.eval_runState, pmf_norm,
    PMF.bind_apply]
  calc ∑' d, setup n d *
        ∑' kp, ProbComp.eval (oprfKeyGenWord F n d) kp *
          (ProbOracleComp.runWith
            (fun q s => ProbComp.eval (oprfPRFIdealHandler F n d (outLen n) q s))
            (omufToOPRFDistinguisher F outLen adversary
              (n, d, if includePK then kp.publicKey else []))
            ([], [], [])).map Prod.fst true
      ≤ ∑' d, setup n d *
          ∑' kp, ProbComp.eval (oprfKeyGenWord F n d) kp *
            ((1 / 2 ^ outLen n : ℝ≥0) : ℝ≥0∞) :=
        tsum_le_tsum fun d => mul_le_mul_of_nonneg_left
          (tsum_le_tsum fun kp => mul_le_mul_of_nonneg_left (hbound_le d kp) zero_le) zero_le
    _ = ((1 / 2 ^ outLen n : ℝ≥0) : ℝ≥0∞) := by
        simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-! ### Concrete and asymptotic One-More Token Unforgeability theorems -/

/-- **Concrete One-More Token Unforgeability bound in `ℝ≥0`**: for every adversary (without any
runtime assumption), the success probability in `oneMoreForgeGame` is bounded by the
`OPRFWordPRF` distinguishing advantage of `omufToOPRFDistinguisher` plus `1 / 2 ^ outLen n`. -/
theorem succProbability_oneMoreForgeGame_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (includePK : Bool) (outLen : ℕ → ℕ)
    (adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp TokenForgeryAttempt)
    (n : ℕ) :
    Game.succProbability (oneMoreForgeGame F setup includePK outLen adversary n) ≤
      Game.advantage
        (oprfPRFWordRealGame F setup includePK outLen
          (omufToOPRFDistinguisher F outLen adversary) n)
        (oprfPRFWordIdealGame F setup includePK outLen
          (omufToOPRFDistinguisher F outLen adversary) n) +
      (1 / 2 ^ outLen n : ℝ≥0) := by
  have h1 : Game.succProbability (oneMoreForgeGame F setup includePK outLen adversary n) ≤
      Game.succProbability
        (oprfPRFWordRealGame F setup includePK outLen
          (omufToOPRFDistinguisher F outLen adversary) n) := by
    rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, Game.coe_succProbability_ennreal]
    exact oneMoreForgeGame_true_le_realDistinguisher F setup includePK outLen adversary n
  have h2 : Game.succProbability
      (oprfPRFWordIdealGame F setup includePK outLen
        (omufToOPRFDistinguisher F outLen adversary) n) ≤
      (1 / 2 ^ outLen n : ℝ≥0) := by
    rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal]
    exact idealDistinguisher_true_le F setup includePK outLen adversary n
  have htri : Game.succProbability
        (oprfPRFWordRealGame F setup includePK outLen
          (omufToOPRFDistinguisher F outLen adversary) n) ≤
      Game.advantage
        (oprfPRFWordRealGame F setup includePK outLen
          (omufToOPRFDistinguisher F outLen adversary) n)
        (oprfPRFWordIdealGame F setup includePK outLen
          (omufToOPRFDistinguisher F outLen adversary) n) +
      Game.succProbability
        (oprfPRFWordIdealGame F setup includePK outLen
          (omufToOPRFDistinguisher F outLen adversary) n) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_add, Game.coe_advantage]
    linarith [le_abs_self ((Game.succProbability
        (oprfPRFWordRealGame F setup includePK outLen
          (omufToOPRFDistinguisher F outLen adversary) n) : ℝ) -
      Game.succProbability
        (oprfPRFWordIdealGame F setup includePK outLen
          (omufToOPRFDistinguisher F outLen adversary) n))]
  exact h1.trans (htri.trans (add_le_add le_rfl h2))

/-- **Concrete One-More Token Unforgeability bound in `Pr[e] : ℝ`**: for every adversary,
`Pr[oneMoreForgeGame] ≤ Game.advantage ... + 1 / 2 ^ outLen n`. -/
theorem oneMoreForgeGame_prob_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (includePK : Bool) (outLen : ℕ → ℕ)
    (adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp TokenForgeryAttempt)
    (n : ℕ) :
    Pr[oneMoreForgeGame F setup includePK outLen adversary n] ≤
      (Game.advantage
        (oprfPRFWordRealGame F setup includePK outLen
          (omufToOPRFDistinguisher F outLen adversary) n)
        (oprfPRFWordIdealGame F setup includePK outLen
          (omufToOPRFDistinguisher F outLen adversary) n) : ℝ) +
      1 / (2 : ℝ) ^ outLen n := by
  have h := NNReal.coe_le_coe.mpr
    (succProbability_oneMoreForgeGame_le F setup includePK outLen adversary n)
  simpa only [Game.coe_succProbability, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_pow, NNReal.coe_ofNat] using h

private theorem negligible_inv_two_pow_of_eventually_le {outLen : ℕ → ℕ}
    (hgrow : ∀ᶠ n in Filter.atTop, n ≤ outLen n) :
    Negligible (fun n => (1 / 2 ^ outLen n : ℝ≥0)) := by
  have hle : ∀ᶠ n in Filter.atTop, (1 / 2 ^ outLen n : ℝ≥0) ≤ 1 / (2 : ℝ≥0) ^ n := by
    filter_upwards [hgrow] with n hn
    rw [one_div, one_div]
    exact inv_anti₀ (pow_pos two_pos n) (pow_le_pow_right₀ (by norm_num) hn)
  negligible eventually hle

/-- **Asymptotic One-More Token Unforgeability from `OPRFWordPRF`**: whenever `OPRFWordPRF`
holds, `outLen` is unary polynomial-time computable, and `n ≤ outLen n` eventually, RFC 9578
Privacy Pass tokens are one-more unforgeable in the ROM direct-evaluation issuance model. -/
theorem OPRFWordPRF.oneMoreTokenUnforgeable {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {includePK : Bool} {outLen : ℕ → ℕ}
    (hPRF : OPRFWordPRF F setup includePK outLen)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hgrow : ∀ᶠ n in Filter.atTop, n ≤ outLen n) :
    OneMoreTokenUnforgeable F setup includePK outLen := by
  intro adversary hA
  have hdist : Negligible fun n =>
      Game.advantage
        (oprfPRFWordRealGame F setup includePK outLen
          (omufToOPRFDistinguisher F outLen adversary) n)
        (oprfPRFWordIdealGame F setup includePK outLen
          (omufToOPRFDistinguisher F outLen adversary) n) :=
    hPRF (omufToOPRFDistinguisher F outLen adversary)
      (isOraclePPTOn_omufToOPRFDistinguisher hout hA)
  have htail := negligible_inv_two_pow_of_eventually_le hgrow
  negligible using succProbability_oneMoreForgeGame_le F setup includePK outLen adversary

/-- **Asymptotic One-More Token Unforgeability from `WordCDH`**: under `WordCDH`, polynomially
bounded group descriptions, and unary polynomial-time `outLen` with `n ≤ outLen n` eventually,
RFC 9578 Privacy Pass tokens are one-more unforgeable (zero novel hardness assumptions). -/
theorem WordCDH.oneMoreTokenUnforgeable {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {includePK : Bool} {outLen : ℕ → ℕ}
    (hCDH : F.WordCDH setup)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hdesc : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (F.encDesc d).length ≤ c * (n + 1) ^ k)
    (hgrow : ∀ᶠ n in Filter.atTop, n ≤ outLen n) :
    OneMoreTokenUnforgeable F setup includePK outLen :=
  OPRFWordPRF.oneMoreTokenUnforgeable (WordCDH.oprfWordPRF hCDH hout hdesc) hout hgrow

/-- **Asymptotic One-More Token Unforgeability from standard `CDH`**: over any
`DecodablePrimeOrderGroupFamily`, standard `PrimeOrderGroupFamily.CDH` implies asymptotic
one-more token unforgeability in the ROM direct-evaluation issuance model for both VOPRF mode
(`includePK = true`) and base OPRF mode (`includePK = false`). -/
theorem CDH.oneMoreTokenUnforgeable {F : DecodablePrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {includePK : Bool} {outLen : ℕ → ℕ}
    (hCDH : F.toPrimeOrderGroupFamily.CDH setup)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hdesc : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (F.encDesc d).length ≤ c * (n + 1) ^ k)
    (hgrow : ∀ᶠ n in Filter.atTop, n ≤ outLen n) :
    OneMoreTokenUnforgeable F.toPrimeOrderGroupFamily setup includePK outLen :=
  OPRFWordPRF.oneMoreTokenUnforgeable (CDH.oprfWordPRF hCDH hout hdesc) hout hgrow

/-! ### Non-vacuity witness for `oneMoreForgeGame` -/

/-- Zero-query PPT adversary outputting a single empty claim `⟨[], []⟩`, winning with exact
probability `1` when `outLen = 0` (confirming `oneMoreForgeGame` is satisfiable and output-length
growth is load-bearing). -/
@[expose] noncomputable def zeroOutLenForger {F : PrimeOrderGroupFamily} :
    ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp TokenForgeryAttempt :=
  fun _ => pure ⟨[⟨[], []⟩]⟩

/-- `zeroOutLenForger` is uniform strict oracle-PPT. -/
theorem isOraclePPTOn_zeroOutLenForger {F : PrimeOrderGroupFamily} :
    IsOraclePPTOn (encOPRFPRFInput F) encTokenForgeryAttempt (zeroOutLenForger (F := F)) := by
  realize_ppt [zeroOutLenForger]

/-- **Non-vacuity of `oneMoreForgeGame`**: when `outLen = 0`, `zeroOutLenForger` wins with exact
probability `1` for every group family, setup law, and security parameter. -/
theorem oneMoreForgeGame_zeroOutLen_prob_eq_one (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (includePK : Bool) (n : ℕ) :
    Pr[oneMoreForgeGame F setup includePK (fun _ => 0) zeroOutLenForger n] = 1 := by
  have hgame : oneMoreForgeGame F setup includePK (fun _ => 0) zeroOutLenForger n =
      PMF.pure true := by
    have hinner : ∀ (d : F.Desc) (kp : OPRFKeyPair),
        PMF.map Prod.fst (ProbComp.eval (verifyRealTokenClaims F n d 0 kp.secretKey [⟨[], []⟩]
          ([], []))) = PMF.pure true := fun d kp => by
      simp [verifyRealTokenClaims, evalRealTokenClaim, oprfPRFRealHandler, memoize,
        BitString.eval_sampleList, BitString.uniformList_zero, pmf_norm]
    simp only [oneMoreForgeGame, Game.withSetup, zeroOutLenForger, ProbOracleComp.eval_runState,
      runWith_norm, pmf_norm, List.map_cons, List.map_nil, List.nodup_cons, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_self, List.length_nil, List.length_cons,
      Nat.zero_lt_succ, ↓reduceIte, hinner, PMF.bind_const]
  rw [hgame]
  simp

/-- **Non-vacuity of `OneMoreTokenUnforgeable`**: `OneMoreTokenUnforgeable` fails unconditionally
when `outLen = 0`. -/
theorem not_oneMoreTokenUnforgeable_zeroOutLen (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (includePK : Bool) :
    ¬ OneMoreTokenUnforgeable F setup includePK (fun _ => 0) := by
  intro hunf
  have hneg := hunf zeroOutLenForger isOraclePPTOn_zeroOutLenForger
  have hev := (hneg 0).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0) < 1))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  have h1 : Game.succProbability
      (oneMoreForgeGame F setup includePK (fun _ => 0) zeroOutLenForger N) = 1 := by
    apply NNReal.eq
    simpa only [Game.coe_succProbability, NNReal.coe_one] using
      oneMoreForgeGame_zeroOutLen_prob_eq_one F setup includePK N
  have hlt := hN N le_rfl
  simp only [pow_zero, one_mul, h1] at hlt
  exact lt_irrefl (1 : ℝ≥0) hlt

/-! ### Part 2: Issuer Token Unlinkability and Unblinded Negative Attack Witness -/

/-- Client-side `(nonce, challengeDigest)` pair for minting a Privacy Pass token under a fixed
issuer `tokenKeyId`. -/
@[ext] structure TokenMintParams where
  /-- Client's 32-byte nonce. -/
  nonce : List Byte
  /-- 32-byte digest of the `TokenChallenge`. -/
  challengeDigest : List Byte
  deriving DecidableEq, Repr

/-- Word-level Privacy Pass token request pairing `tokenType` and `truncatedTokenKeyId` with an
encoded blinded group-element bitstring. -/
@[ext] structure WordTokenRequest where
  /-- Two-byte token type identifier (`tokenTypeVOPRF`). -/
  tokenType : ℕ
  /-- Single-byte truncated token key identifier. -/
  truncatedTokenKeyId : Byte
  /-- Encoded blinded group-element bitstring. -/
  blindedWord : List Bool
  deriving DecidableEq, Repr

/-- Canonical RFC 9578 Issuer Unlinkability experiment over a prime-order group `G`: draws a
uniform unit blinding scalar `r ← PMF.uniformOfFintype (ZMod q)ˣ`, forms
`createTokenRequest H1 p.nonce p.challengeDigest tokenKeyId r`, and passes the resulting request
to any (even unbounded and randomized) adversarial issuer `issuer`. -/
@[expose] noncomputable def unlinkabilityGame (q : ℕ) [NeZero q] {G : Type} [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G]
    (H1 : List Byte → G) (tokenKeyId : List Byte) (p : TokenMintParams)
    (issuer : Option (BlindTokenRequest G) → Game) : Game :=
  (PMF.uniformOfFintype (ZMod q)ˣ).bind fun r =>
    issuer (createTokenRequest H1 p.nonce p.challengeDigest tokenKeyId r)

/-- **Exact information-theoretic Token Unlinkability** (RFC 9578 Section 5,
locator not verified): in a prime-order group `G` generated by `g`, for any two valid
`(nonce, challengeDigest)` pairs `p₀, p₁` sharing `tokenKeyId` whose `tokenInput`s hash away from
the identity (`H1 ti₀ ≠ 0`, `H1 ti₁ ≠ 0`), EVERY (even unbounded) adversarial issuer has exact
distinguishing advantage `0`. Reduces directly to `RFC9497.blind_distrib_eq_of_ne_zero`. -/
theorem unlinkability_advantage_eq_zero {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G] {g : G}
    (hg : Function.Surjective fun c : ZMod q => c • g)
    (H1 : List Byte → G) (tokenKeyId : List Byte) (p₀ p₁ : TokenMintParams)
    {ti₀ ti₁ : List Byte}
    (hti₀ : tokenInput tokenTypeVOPRF p₀.nonce p₀.challengeDigest tokenKeyId = some ti₀)
    (hti₁ : tokenInput tokenTypeVOPRF p₁.nonce p₁.challengeDigest tokenKeyId = some ti₁)
    (hH₀ : H1 ti₀ ≠ 0) (hH₁ : H1 ti₁ ≠ 0)
    (issuer : Option (BlindTokenRequest G) → Game) :
    Game.advantage
      (unlinkabilityGame q H1 tokenKeyId p₀ issuer)
      (unlinkabilityGame q H1 tokenKeyId p₁ issuer) = 0 := by
  have hreq (p : TokenMintParams) {ti : List Byte}
      (hti : tokenInput tokenTypeVOPRF p.nonce p.challengeDigest tokenKeyId = some ti) :
      unlinkabilityGame q H1 tokenKeyId p issuer =
        ((PMF.uniformOfFintype (ZMod q)ˣ).map (RFC9497.blind H1 ti)).bind fun ob =>
          issuer (ob.map (BlindTokenRequest.mk tokenTypeVOPRF (truncatedKeyId tokenKeyId))) := by
    simp only [unlinkabilityGame, createTokenRequest, blindTokenInput, hti, Option.bind_eq_bind,
      Option.bind_some, PMF.bind_map, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun r => ?_)
    cases RFC9497.blind H1 ti r <;> rfl
  rw [hreq p₀ hti₀, hreq p₁ hti₁, RFC9497.blind_distrib_eq_of_ne_zero hg H1 hH₀ hH₁,
    Game.advantage_self]

/-- Real-probability form of exact information-theoretic Token Unlinkability: any issuer outputs
`true` with identical probability on `p₀` and `p₁`. -/
theorem unlinkability_prob_eq {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G] {g : G}
    (hg : Function.Surjective fun c : ZMod q => c • g)
    (H1 : List Byte → G) (tokenKeyId : List Byte) (p₀ p₁ : TokenMintParams)
    {ti₀ ti₁ : List Byte}
    (hti₀ : tokenInput tokenTypeVOPRF p₀.nonce p₀.challengeDigest tokenKeyId = some ti₀)
    (hti₁ : tokenInput tokenTypeVOPRF p₁.nonce p₁.challengeDigest tokenKeyId = some ti₁)
    (hH₀ : H1 ti₀ ≠ 0) (hH₁ : H1 ti₁ ≠ 0)
    (issuer : Option (BlindTokenRequest G) → Game) :
    Pr[unlinkabilityGame q H1 tokenKeyId p₀ issuer] =
      Pr[unlinkabilityGame q H1 tokenKeyId p₁ issuer] := by
  have hadv := congrArg (fun x : ℝ≥0 => (x : ℝ))
    (unlinkability_advantage_eq_zero hg H1 tokenKeyId p₀ p₁ hti₀ hti₁ hH₀ hH₁ issuer)
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, NNReal.coe_zero,
    abs_eq_zero, sub_eq_zero] at hadv
  exact hadv

/-! #### Fair-coin word-level statistical Token Unlinkability -/

/-- Fair-coin word-level Privacy Pass token request generator using `oprfBlind1Word`: validates
`tokenInput`, rejects `H1 ti = 0`, and blinds `F.encode d (H1 ti)` with a fair-coin nonzero
exponent drawn via `F.sampleNonzeroExp n d`. -/
@[expose] noncomputable def wordCreateTokenRequest (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (H1 : List Byte → F.Carrier d) (tokenKeyId : List Byte)
    (p : TokenMintParams) : ProbComp (Option WordTokenRequest) :=
  match tokenInput tokenTypeVOPRF p.nonce p.challengeDigest tokenKeyId with
  | none => pure none
  | some ti =>
      if H1 ti = 0 then
        pure none
      else
        (fun st => some ⟨tokenTypeVOPRF, truncatedKeyId tokenKeyId, st.requestWord⟩) <$>
          oprfBlind1Word F n d (F.encode d (H1 ti))

/-- Fair-coin word-level Privacy Pass Issuer Unlinkability game: generates a word-level blinded
request via `wordCreateTokenRequest` and feeds it to any adversarial issuer. -/
@[expose] noncomputable def wordUnlinkabilityGame (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (H1 : List Byte → F.Carrier d) (tokenKeyId : List Byte)
    (p : TokenMintParams) (issuer : Option WordTokenRequest → Game) : Game :=
  (ProbComp.eval (wordCreateTokenRequest F n d H1 tokenKeyId p)).bind issuer

/-- **Fair-coin word-level statistical Token Unlinkability**: for any two valid
`(nonce, challengeDigest)` pairs `p₀, p₁` sharing `tokenKeyId` with `H1 ti₀ ≠ 0` and `H1 ti₁ ≠ 0`,
every (even unbounded) adversarial issuer has distinguishing advantage at most `2 / 2 ^ n`.
Reduces directly to `Cslib.Crypto.Protocols.OPRF.oprf1_receiver_blindness`. -/
theorem wordUnlinkability_advantage_le (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (H1 : List Byte → F.Carrier d) (tokenKeyId : List Byte)
    (p₀ p₁ : TokenMintParams) {ti₀ ti₁ : List Byte}
    (hti₀ : tokenInput tokenTypeVOPRF p₀.nonce p₀.challengeDigest tokenKeyId = some ti₀)
    (hti₁ : tokenInput tokenTypeVOPRF p₁.nonce p₁.challengeDigest tokenKeyId = some ti₁)
    (hH₀ : H1 ti₀ ≠ 0) (hH₁ : H1 ti₁ ≠ 0)
    (issuer : Option WordTokenRequest → Game) :
    Game.advantage
      (wordUnlinkabilityGame F n d H1 tokenKeyId p₀ issuer)
      (wordUnlinkabilityGame F n d H1 tokenKeyId p₁ issuer) ≤ (2 / 2 ^ n : ℝ≥0) := by
  have hlaw (p : TokenMintParams) {ti : List Byte}
      (hti : tokenInput tokenTypeVOPRF p.nonce p.challengeDigest tokenKeyId = some ti)
      (hH : H1 ti ≠ 0) :
      wordUnlinkabilityGame F n d H1 tokenKeyId p issuer =
        ((ProbComp.eval (oprfBlind1Word F n d (F.encode d (H1 ti)))).map
          OPRF1BlindState.requestWord).bind fun w =>
          issuer (some ⟨tokenTypeVOPRF, truncatedKeyId tokenKeyId, w⟩) := by
    simp only [wordUnlinkabilityGame, wordCreateTokenRequest, hti, hH, ↓reduceIte,
      ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  rw [hlaw p₀ hti₀ hH₀, hlaw p₁ hti₁ hH₁]
  exact Game.advantage_bind_le_of_closeTo (oprf1_receiver_blindness F n d hH₀ hH₁) _

/-- **Asymptotic word-level Token Unlinkability**: the fair-coin issuer distinguishing advantage is
negligible in the security parameter `n` for every (even unbounded) issuer family. -/
theorem wordUnlinkability_negligible (F : PrimeOrderGroupFamily) (d : F.Desc)
    (H1 : List Byte → F.Carrier d) (tokenKeyId : List Byte)
    (p₀ p₁ : TokenMintParams) {ti₀ ti₁ : List Byte}
    (hti₀ : tokenInput tokenTypeVOPRF p₀.nonce p₀.challengeDigest tokenKeyId = some ti₀)
    (hti₁ : tokenInput tokenTypeVOPRF p₁.nonce p₁.challengeDigest tokenKeyId = some ti₁)
    (hH₀ : H1 ti₀ ≠ 0) (hH₁ : H1 ti₁ ≠ 0)
    (issuer : ℕ → Option WordTokenRequest → Game) :
    Negligible fun n =>
      Game.advantage
        (wordUnlinkabilityGame F n d H1 tokenKeyId p₀ (issuer n))
        (wordUnlinkabilityGame F n d H1 tokenKeyId p₁ (issuer n)) := by
  have hle : ∀ n, Game.advantage
      (wordUnlinkabilityGame F n d H1 tokenKeyId p₀ (issuer n))
      (wordUnlinkabilityGame F n d H1 tokenKeyId p₁ (issuer n)) ≤
      (2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ := fun n => by
    simpa only [div_eq_mul_inv] using
      wordUnlinkability_advantage_le F n d H1 tokenKeyId p₀ p₁ hti₀ hti₁ hH₀ hH₁ (issuer n)
  negligible using hle

/-! #### Negative attack witness: broken unblinded token request (`advantage = 1`) -/

/-- Broken **unblinded** token request variant (negative control): sends raw `H1 (tokenInput ...)`
without multiplying by a random blinding scalar `r`. -/
@[expose] def unblindedTokenRequest {G : Type} [Zero G] [DecidableEq G]
    (H1 : List Byte → G) (nonce challengeDigest tokenKeyId : List Byte) :
    Option (BlindTokenRequest G) := do
  let ti ← tokenInput tokenTypeVOPRF nonce challengeDigest tokenKeyId
  if H1 ti = 0 then
    none
  else
    some ⟨tokenTypeVOPRF, truncatedKeyId tokenKeyId, H1 ti⟩

/-- Issuer unlinkability game for the broken unblinded token request variant. -/
@[expose] noncomputable def unblindedUnlinkabilityGame {G : Type} [Zero G] [DecidableEq G]
    (H1 : List Byte → G) (tokenKeyId : List Byte) (p : TokenMintParams)
    (issuer : Option (BlindTokenRequest G) → Game) : Game :=
  issuer (unblindedTokenRequest H1 p.nonce p.challengeDigest tokenKeyId)

/-- Explicit distinguishing issuer for the unblinded negative attack witness: outputs `true` iff
the request carries the target element `target`. -/
@[expose] noncomputable def unblindedDistinguisher {G : Type} [DecidableEq G] (target : G)
    (req : Option (BlindTokenRequest G)) : Game :=
  PMF.pure <| match req with
    | some r => decide (r.blindedElement = target)
    | none => false

/-- **Negative Attack Witness for Token Unlinkability**: removing scalar blinding breaks
unlinkability completely — `unblindedDistinguisher (H1 ti₀)` distinguishes `p₀` from `p₁` with
exact advantage `1` whenever `H1 ti₀ ≠ H1 ti₁` (and both are nonzero). -/
theorem unblinded_unlinkability_advantage_eq_one {G : Type} [Zero G] [DecidableEq G]
    (H1 : List Byte → G) (tokenKeyId : List Byte) (p₀ p₁ : TokenMintParams)
    {ti₀ ti₁ : List Byte}
    (hti₀ : tokenInput tokenTypeVOPRF p₀.nonce p₀.challengeDigest tokenKeyId = some ti₀)
    (hti₁ : tokenInput tokenTypeVOPRF p₁.nonce p₁.challengeDigest tokenKeyId = some ti₁)
    (hH₀ : H1 ti₀ ≠ 0) (hH₁ : H1 ti₁ ≠ 0) (hne : H1 ti₀ ≠ H1 ti₁) :
    Game.advantage
      (unblindedUnlinkabilityGame H1 tokenKeyId p₀ (unblindedDistinguisher (H1 ti₀)))
      (unblindedUnlinkabilityGame H1 tokenKeyId p₁ (unblindedDistinguisher (H1 ti₀))) = 1 := by
  have h0 : unblindedUnlinkabilityGame H1 tokenKeyId p₀ (unblindedDistinguisher (H1 ti₀)) =
      PMF.pure true := by
    simp only [unblindedUnlinkabilityGame, unblindedTokenRequest, unblindedDistinguisher,
      hti₀, hH₀, Option.bind_eq_bind, Option.bind_some, ↓reduceIte, decide_true]
  have h1 : unblindedUnlinkabilityGame H1 tokenKeyId p₁ (unblindedDistinguisher (H1 ti₀)) =
      PMF.pure false := by
    simp only [unblindedUnlinkabilityGame, unblindedTokenRequest, unblindedDistinguisher,
      hti₁, hH₁, Option.bind_eq_bind, Option.bind_some, ↓reduceIte,
      decide_eq_false_iff_not.mpr hne.symm]
  rw [h0, h1, Game.advantage_pure_false]
  simp [Game.succProbability]

/-! ### Concrete security and negative-control witnesses -/

/- Concrete `ZMod 7` witness contrasting blinded RFC 9578 unlinkability (`advantage = 0`) against
the broken unblinded variant (`advantage = 1`) on the same two valid token inputs and the same
distinguishing issuer. -/
private example :
    let H1 : List Byte → ZMod 7 := fun bs => ((bs.getD 2 0x00).val : ZMod 7)
    let cd : List Byte := List.replicate 32 0x10
    let kid : List Byte := List.replicate 32 0x21
    let p₀ : TokenMintParams := ⟨List.replicate 32 0x01, cd⟩
    let p₁ : TokenMintParams := ⟨List.replicate 32 0x02, cd⟩
    Game.advantage
      (unlinkabilityGame 7 H1 kid p₀ (unblindedDistinguisher 1))
      (unlinkabilityGame 7 H1 kid p₁ (unblindedDistinguisher 1)) = 0 ∧
    Game.advantage
      (unblindedUnlinkabilityGame H1 kid p₀ (unblindedDistinguisher 1))
      (unblindedUnlinkabilityGame H1 kid p₁ (unblindedDistinguisher 1)) = 1 := by
  let H1 : List Byte → ZMod 7 := fun bs => ((bs.getD 2 0x00).val : ZMod 7)
  let cd : List Byte := List.replicate 32 0x10
  let kid : List Byte := List.replicate 32 0x21
  let p₀ : TokenMintParams := ⟨List.replicate 32 0x01, cd⟩
  let p₁ : TokenMintParams := ⟨List.replicate 32 0x02, cd⟩
  let ti₀ : List Byte := [0x00, 0x01] ++ p₀.nonce ++ cd ++ kid
  let ti₁ : List Byte := [0x00, 0x01] ++ p₁.nonce ++ cd ++ kid
  have hti₀ : tokenInput tokenTypeVOPRF p₀.nonce p₀.challengeDigest kid = some ti₀ := by decide
  have hti₁ : tokenInput tokenTypeVOPRF p₁.nonce p₁.challengeDigest kid = some ti₁ := by decide
  have hH₀ : H1 ti₀ = 1 := rfl
  have hH₁ : H1 ti₁ = 2 := rfl
  have hH₀_ne : H1 ti₀ ≠ 0 := by rw [hH₀]; decide
  have hH₁_ne : H1 ti₁ ≠ 0 := by rw [hH₁]; decide
  have hne : H1 ti₀ ≠ H1 ti₁ := by rw [hH₀, hH₁]; decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hg : Function.Surjective fun c : ZMod 7 => c • (1 : ZMod 7) :=
    fun x => ⟨x, by simp⟩
  refine ⟨unlinkability_advantage_eq_zero hg H1 kid p₀ p₁ hti₀ hti₁ hH₀_ne hH₁_ne _, ?_⟩
  simpa only [hH₀] using
    unblinded_unlinkability_advantage_eq_one H1 kid p₀ p₁ hti₀ hti₁ hH₀_ne hH₁_ne hne

end Cslib.Crypto.Protocols.PrivacyPass
