/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Ciphertext integrity (`INT-CTXT`) and Boneh–Shoup nonce-based AEAD

This module defines ciphertext integrity for deterministic nonce-based ciphers with associated data
(`NonceCipher`), in two canonical forms:

1. **Multi-verification-query ciphertext integrity (`intCtxtOracle`, `intCtxtExperiment`,
   `intCtxtGame`, `INTCTXT`):** the adversary has adaptive access to both an encryption channel
   (`EncQuery ↦ Option C`, enforcing `validMsg`, `validNonce`, and pairwise distinct nonces) and a
   verification channel (`DecQuery ↦ Bool`, accepting a fresh valid-nonce triple `(c, d, N)` not
   previously returned by the encryption oracle when `E.decrypt k c d N` returns `some _`). Any
   out-of-domain or repeated-nonce encryption query sets `ok := false` and returns `none`;
   verification queries on replayed triples, invalid nonces, or once `ok = false` return `false`
   without latching `forged`. The experiment outputs `ok && forged`.
2. **Single-forgery ciphertext integrity (`ciEncOracle`, `ciExperiment`, `ciGame`,
   `CiphertextIntegrity`, [BonehShoup2023], Section 9.5, Attack Game 9.3 and Definition 9.8,
   printed p. 379):** the adversary queries only the encryption oracle via `encQueryCodec` and
   outputs a typed candidate `DecQuery` (certified against the fixed canonical encoding
   `encDecQuery`, guaranteeing full round-trip coverage of all legitimate word forgeries), winning
   iff `ok`, `validNonce cand.nonce`, `cand ∉ log`, and
   `(E.decrypt k cand.ct cand.ad cand.nonce).isSome`.

Together with `NonceCipher.INDCPAAD`, single-forgery `CiphertextIntegrity` gives Boneh–Shoup's
nonce-based AEAD notion (`NonceCipher.AEAD`, [BonehShoup2023], Section 9.5, Definition 9.9,
printed p. 379). The explicit uniform strict oracle-PPT reduction `ciToIntCtxtAdversary` proves
that multi-query `INTCTXT` implies single-forgery `CiphertextIntegrity` with exact winning
probability equality (`succProbability_ciGame_eq_intCtxtGame`, `INTCTXT.ciphertextIntegrity`).

## Main definitions

* `Cslib.Crypto.NonceCipher.IntCtxtState`, `Cslib.Crypto.NonceCipher.intCtxtOracle`,
  `Cslib.Crypto.NonceCipher.intCtxtExperiment`, `Cslib.Crypto.NonceCipher.intCtxtGame`,
  `Cslib.Crypto.NonceCipher.INTCTXT`: multi-verification-query nonce-based ciphertext integrity.
* `Cslib.Crypto.NonceCipher.CIState`, `Cslib.Crypto.NonceCipher.ciEncOracle`,
  `Cslib.Crypto.NonceCipher.ciExperiment`, `Cslib.Crypto.NonceCipher.ciGame`,
  `Cslib.Crypto.NonceCipher.CiphertextIntegrity`, `Cslib.Crypto.NonceCipher.AEAD`:
  Boneh–Shoup Attack Game 9.3 and Definitions 9.8–9.9.
* `Cslib.Crypto.NonceCipher.ciToIntCtxtHandler`, `Cslib.Crypto.NonceCipher.ciToIntCtxtAdversary`:
  explicit reduction from single-forgery `CiphertextIntegrity` to multi-query `INTCTXT`.

## Main results

* `Cslib.Crypto.NonceCipher.eval_intCtxtExperiment`, `Cslib.Crypto.NonceCipher.eval_ciExperiment`:
  `ProbOracleComp.runWith` output-distribution equations.
* `Cslib.Crypto.NonceCipher.isOraclePPT_ciToIntCtxtAdversary`: strict oracle-PPT certificate for
  `ciToIntCtxtAdversary`.
* `Cslib.Crypto.NonceCipher.eval_intCtxtGame_ciToIntCtxtAdversary`,
  `Cslib.Crypto.NonceCipher.succProbability_ciGame_eq_intCtxtGame`,
  `Cslib.Crypto.NonceCipher.INTCTXT.ciphertextIntegrity`: multi-query `INTCTXT` implies
  single-forgery `CiphertextIntegrity`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 6.2 (Attack Game 6.2, printed p. 221, verification-query integrity analogue) and
  Section 9.5 (Attack Game 9.3 and Definitions 9.7–9.9, printed pp. 378–379).
-/

public section

namespace Cslib.Crypto.NonceCipher

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Multi-verification-query `INT-CTXT` -/

section Typed

variable {K M D C N : Type}

/-- State of the two-channel `INT-CTXT` challenger: `ok` tracks nonce-respecting and domain
admissibility of encryption queries, `forged` latches whether a fresh valid-nonce verification
query succeeded while `ok = true`, `seenNonces` records used encryption nonces, and `log` records
all returned `(ct, ad, nonce)` triples. -/
structure IntCtxtState (C D N : Type) where
  /-- Whether all encryption queries so far satisfied domain and unique-nonce rules. -/
  ok : Bool
  /-- Whether a fresh valid-nonce verification query has succeeded while `ok = true`. -/
  forged : Bool
  /-- Nonces already used in encryption queries. -/
  seenNonces : List N
  /-- `(ct, ad, nonce)` triples returned by earlier encryption queries. -/
  log : List (DecQuery C D N)

/-- Stateful two-channel oracle for `NonceCipher.intCtxtExperiment`:
* `Sum.inl q` (encryption): if `st.ok`, `validMsg q.msg`, `validNonce q.nonce`, and
  `q.nonce ∉ st.seenNonces`, encrypt `ct := E.encrypt k q.msg q.ad q.nonce`, log
  `⟨ct, q.ad, q.nonce⟩`, and return `some ct`; otherwise set `ok := false` and return `none`.
* `Sum.inr q` (verification): if `st.ok`, `validNonce q.nonce`, and `q ∉ st.log`, compute
  `accepted := (E.decrypt k q.ct q.ad q.nonce).isSome`, latch `forged := st.forged || accepted`,
  and return `accepted`; otherwise return `false` without altering `st`. -/
@[expose]
def intCtxtOracle [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (validMsg : M → Bool) (validNonce : N → Bool) (k : K)
    (query : EncQuery M D N ⊕ DecQuery C D N) :
    StateT (IntCtxtState C D N) ProbComp
      (Sum.elim (fun _ => Option C) (fun _ => Bool) query) :=
  fun st =>
    match query with
    | Sum.inl q =>
      if st.ok && validMsg q.msg && validNonce q.nonce && decide (q.nonce ∉ st.seenNonces) then
        let ct := E.encrypt k q.msg q.ad q.nonce
        pure (some ct,
          ⟨true, st.forged, q.nonce :: st.seenNonces, ⟨ct, q.ad, q.nonce⟩ :: st.log⟩)
      else
        pure (none, ⟨false, st.forged, st.seenNonces, st.log⟩)
    | Sum.inr q =>
      if st.ok && validNonce q.nonce && decide (q ∉ st.log) then
        let accepted := (E.decrypt k q.ct q.ad q.nonce).isSome
        pure (accepted, ⟨true, st.forged || accepted, st.seenNonces, st.log⟩)
      else
        pure (false, st)

/-- Typed multi-verification-query `INT-CTXT` experiment: sample `k ← sampleKey`, run `adversary`
from `⟨true, false, [], []⟩` against `E.intCtxtOracle validMsg validNonce k`, and output
`st.ok && st.forged`. -/
@[expose]
noncomputable def intCtxtExperiment [DecidableEq C] [DecidableEq D] [DecidableEq N]
    {α : Type} (E : NonceCipher K M D C N) (sampleKey : ProbComp K)
    (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp (Sum.elim (fun _ : EncQuery M D N => Option C)
      (fun _ : DecQuery C D N => Bool)) α) : ProbComp Bool := do
  let k ← sampleKey
  let (_, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (E.intCtxtOracle validMsg validNonce k))
      adversary).run ⟨true, false, [], []⟩
  return (st.ok && st.forged)

/-- Output distribution of `NonceCipher.intCtxtExperiment` via `ProbOracleComp.runWith`. -/
theorem eval_intCtxtExperiment [DecidableEq C] [DecidableEq D] [DecidableEq N]
    {α : Type} (E : NonceCipher K M D C N) (sampleKey : ProbComp K)
    (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp (Sum.elim (fun _ : EncQuery M D N => Option C)
      (fun _ : DecQuery C D N => Bool)) α) :
    ProbComp.eval (E.intCtxtExperiment sampleKey validMsg validNonce adversary) =
      (ProbComp.eval sampleKey).bind fun k =>
        (ProbOracleComp.runWith
          (fun q st => ProbComp.eval (E.intCtxtOracle validMsg validNonce k q st))
          adversary ⟨true, false, [], []⟩).map fun (_, st) => st.ok && st.forged := by
  simp only [intCtxtExperiment, ProbComp.eval_bind, ProbComp.eval_pure]
  refine congrArg (PMF.bind (ProbComp.eval sampleKey)) (funext fun k => ?_)
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, PMF.map]
  rfl

/-! ### Single-forgery Boneh–Shoup Attack Game 9.3 (`CiphertextIntegrity`) -/

/-- State of the single-forgery encryption oracle for Attack Game 9.3 ([BonehShoup2023],
Section 9.5, printed p. 379): tracks admissibility `ok`, used encryption nonces `seenNonces`, and
returned `(ct, ad, nonce)` triples `log`. -/
structure CIState (C D N : Type) where
  /-- Whether all encryption queries so far satisfied domain and unique-nonce rules. -/
  ok : Bool
  /-- Nonces already used in encryption queries. -/
  seenNonces : List N
  /-- `(ct, ad, nonce)` triples returned by earlier encryption queries. -/
  log : List (DecQuery C D N)

/-- Stateful encryption oracle for `NonceCipher.ciExperiment` ([BonehShoup2023], Section 9.5,
Attack Game 9.3, printed p. 379). -/
@[expose]
def ciEncOracle [DecidableEq N] (E : NonceCipher K M D C N)
    (validMsg : M → Bool) (validNonce : N → Bool) (k : K)
    (q : EncQuery M D N) : StateT (CIState C D N) ProbComp (Option C) :=
  fun st =>
    if st.ok && validMsg q.msg && validNonce q.nonce && decide (q.nonce ∉ st.seenNonces) then
      let ct := E.encrypt k q.msg q.ad q.nonce
      pure (some ct, ⟨true, q.nonce :: st.seenNonces, ⟨ct, q.ad, q.nonce⟩ :: st.log⟩)
    else
      pure (none, ⟨false, st.seenNonces, st.log⟩)

/-- Typed single-forgery ciphertext-integrity experiment totalizing [BonehShoup2023], Section 9.5,
Attack Game 9.3 (printed p. 379): sample `k ← sampleKey`, run `adversary` against `E.ciEncOracle`
to obtain a candidate `DecQuery`, and accept iff `st.ok`, `validNonce cand.nonce`, `cand ∉ st.log`,
and `(E.decrypt k cand.ct cand.ad cand.nonce).isSome`. -/
@[expose]
noncomputable def ciExperiment [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (sampleKey : ProbComp K)
    (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp (fun _ : EncQuery M D N => Option C) (DecQuery C D N)) :
    ProbComp Bool := do
  let k ← sampleKey
  let (cand, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (E.ciEncOracle validMsg validNonce k))
      adversary).run ⟨true, [], []⟩
  return (st.ok && validNonce cand.nonce && decide (cand ∉ st.log) &&
    (E.decrypt k cand.ct cand.ad cand.nonce).isSome)

/-- Output distribution of `NonceCipher.ciExperiment` via `ProbOracleComp.runWith`. -/
theorem eval_ciExperiment [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (sampleKey : ProbComp K)
    (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp (fun _ : EncQuery M D N => Option C) (DecQuery C D N)) :
    ProbComp.eval (E.ciExperiment sampleKey validMsg validNonce adversary) =
      (ProbComp.eval sampleKey).bind fun k =>
        (ProbOracleComp.runWith
          (fun q st => ProbComp.eval (E.ciEncOracle validMsg validNonce k q st))
          adversary ⟨true, [], []⟩).map fun (cand, st) =>
            st.ok && validNonce cand.nonce && decide (cand ∉ st.log) &&
              (E.decrypt k cand.ct cand.ad cand.nonce).isSome := by
  simp only [ciExperiment, ProbComp.eval_bind, ProbComp.eval_pure]
  refine congrArg (PMF.bind (ProbComp.eval sampleKey)) (funext fun k => ?_)
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, PMF.map]
  rfl

end Typed

/-! ### Word-level games and asymptotic security predicates -/

/-- Word-level multi-verification-query `INT-CTXT` game, adapting a two-channel adversary via
`intCtxtTwoChannelCodec`. -/
@[expose]
noncomputable def intCtxtGame
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (validMsg validNonce : List Bool → Bool)
    (adversary : FunctionOracleComp Bool Bool) : ProbComp Bool :=
  E.intCtxtExperiment sampleKey validMsg validNonce (intCtxtTwoChannelCodec.adapt adversary)

/-- Asymptotic multi-verification-query ciphertext integrity (`INT-CTXT`) for a family of
word-level nonce-based ciphers with associated data: every uniform strict `IsOraclePPT encBool`
two-channel adversary has negligible probability of forging a fresh valid-nonce ciphertext. This
multi-verification-query word-level totalization (adapted via `intCtxtTwoChannelCodec`) is novel to
this library; it extends single-forgery `CiphertextIntegrity` ([BonehShoup2023], Section 9.5,
Attack Game 9.3 and Definition 9.8, printed p. 379) with adaptive verification queries as in
Section 6.2 (Attack Game 6.2, printed p. 221) and implies `CiphertextIntegrity`
(`INTCTXT.ciphertextIntegrity`). -/
@[expose]
def INTCTXT (E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ℕ → ProbComp (List Bool))
    (validMsg validNonce : ℕ → List Bool → Bool) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval ((E n).intCtxtGame (sampleKey n) (validMsg n) (validNonce n)
      (A n [])))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT encBool)

/-- `INTCTXT` yields negligible forging probability in `intCtxtGame`. -/
theorem INTCTXT.negligible
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)} {validMsg validNonce : ℕ → List Bool → Bool}
    (h : INTCTXT E sampleKey validMsg validNonce)
    (A : ℕ → List Bool → FunctionOracleComp Bool Bool) (hA : IsOraclePPT encBool A) :
    Negligible (fun n => Game.succProbability (ProbComp.eval
      ((E n).intCtxtGame (sampleKey n) (validMsg n) (validNonce n) (A n [])))) := by
  simpa only [Game.advantage_pure_false] using h A hA

/-- Establish `INTCTXT` from negligible forging probability for every oracle-PPT adversary. -/
theorem INTCTXT.of_negligible
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)} {validMsg validNonce : ℕ → List Bool → Bool}
    (h : ∀ A : ℕ → List Bool → FunctionOracleComp Bool Bool, IsOraclePPT encBool A →
      Negligible (fun n => Game.succProbability (ProbComp.eval
        ((E n).intCtxtGame (sampleKey n) (validMsg n) (validNonce n) (A n []))))) :
    INTCTXT E sampleKey validMsg validNonce := by
  intro A hA
  simpa only [Game.advantage_pure_false] using h A hA

/-- Word-level single-forgery ciphertext-integrity game ([BonehShoup2023], Section 9.5, Attack
Game 9.3, printed p. 379), adapting an encryption-channel forger via `encQueryCodec`. -/
@[expose]
noncomputable def ciGame
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (validMsg validNonce : List Bool → Bool)
    (adversary : FunctionOracleComp Unit (DecQuery (List Bool) (List Bool) (List Bool))) :
    ProbComp Bool :=
  E.ciExperiment sampleKey validMsg validNonce (encQueryCodec.adapt adversary)

/-- Asymptotic single-forgery ciphertext integrity for a family of word-level nonce-based ciphers
with associated data ([BonehShoup2023], Section 9.5, Attack Game 9.3 and Definition 9.8, printed
p. 379): every uniform strict `IsOraclePPT encDecQuery` forger has negligible winning probability
in `ciGame`. Fixing both `encQueryCodec` and `encDecQuery` avoids free codec/decoder parameters
and guarantees full coverage of all valid bit-string forgeries. -/
@[expose]
def CiphertextIntegrity
    (E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ℕ → ProbComp (List Bool))
    (validMsg validNonce : ℕ → List Bool → Bool) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval ((E n).ciGame (sampleKey n) (validMsg n) (validNonce n) (A n [])))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT encDecQuery)

/-- `CiphertextIntegrity` yields negligible winning probability in `ciGame`. -/
theorem CiphertextIntegrity.negligible
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)} {validMsg validNonce : ℕ → List Bool → Bool}
    (h : CiphertextIntegrity E sampleKey validMsg validNonce)
    (A : ℕ → List Bool → FunctionOracleComp Unit (DecQuery (List Bool) (List Bool) (List Bool)))
    (hA : IsOraclePPT encDecQuery A) :
    Negligible (fun n => Game.succProbability (ProbComp.eval
      ((E n).ciGame (sampleKey n) (validMsg n) (validNonce n) (A n [])))) := by
  simpa only [Game.advantage_pure_false] using h A hA

/-- Establish `CiphertextIntegrity` from negligible winning probability for every oracle-PPT
forger. -/
theorem CiphertextIntegrity.of_negligible
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)} {validMsg validNonce : ℕ → List Bool → Bool}
    (h : ∀ A : ℕ → List Bool →
        FunctionOracleComp Unit (DecQuery (List Bool) (List Bool) (List Bool)),
      IsOraclePPT encDecQuery A →
      Negligible (fun n => Game.succProbability (ProbComp.eval
        ((E n).ciGame (sampleKey n) (validMsg n) (validNonce n) (A n []))))) :
    CiphertextIntegrity E sampleKey validMsg validNonce := by
  intro A hA
  simpa only [Game.advantage_pure_false] using h A hA

/-- Nonce-based authenticated encryption with associated data ([BonehShoup2023], Section 9.5,
Definition 9.9, printed p. 379): the cipher satisfies both `INDCPAAD` (Definition 9.7) and
`CiphertextIntegrity` (Definition 9.8). -/
@[expose]
def AEAD (E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ℕ → ProbComp (List Bool))
    (valid : ℕ → List Bool → List Bool → Bool)
    (validMsg validNonce : ℕ → List Bool → Bool) : Prop :=
  INDCPAAD E sampleKey valid validNonce ∧ CiphertextIntegrity E sampleKey validMsg validNonce

/-! ### Multi-query `INTCTXT` implies single-forgery `CiphertextIntegrity` -/

/-- Stateless handler forwarding decodable `EncQuery` requests to channel `false` of an
`INT-CTXT` oracle, truncating replies to `ctBound q.msg.length + 1`. -/
@[expose]
noncomputable def ciToIntCtxtHandler (ctBound : ℕ → ℕ) (request : Unit × List Bool) :
    StateT Unit (FunctionOracleComp Bool) (List Bool) :=
  fun _ =>
    match decodeEncQuery request.2 with
    | none => pure ([], ())
    | some q =>
      (fun ct => (ct, ())) <$>
        (List.take (ctBound q.msg.length + 1) <$> ProbOracleComp.query (false, request.2))

/-- Reduction from single-forgery `ciGame` to multi-query `intCtxtGame`: run `adversary n []`
against `ciToIntCtxtHandler (ctBound n)`, then submit its output candidate `DecQuery` to the
verification channel `true`. -/
@[expose]
noncomputable def ciToIntCtxtAdversary (ctBound : ℕ → ℕ → ℕ)
    (adversary : ℕ → List Bool →
      FunctionOracleComp Unit (DecQuery (List Bool) (List Bool) (List Bool))) :
    ℕ → List Bool → FunctionOracleComp Bool Bool :=
  fun n _ => do
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (ciToIntCtxtHandler (ctBound n)))
      (adversary n [])).run ()
    let _ ← List.take 1 <$> ProbOracleComp.query (true, encDecQuery out.1)
    return false

private theorem ciToIntCtxtHandler_eq_ite (ctBound : ℕ → ℕ) (request : Unit × List Bool)
    (u : Unit) :
    ciToIntCtxtHandler ctBound request u =
      let msg := undelimit request.2
      let rest := dropDelimited request.2
      let ad := undelimit rest
      let nonce := dropDelimited rest
      if delimit msg ++ delimit ad ++ nonce == request.2 then
        (fun ct => (ct, ())) <$>
          (List.take (ctBound msg.length + 1) <$> ProbOracleComp.query (false, request.2))
      else
        pure ([], ()) := by
  unfold ciToIntCtxtHandler
  rw [decodeEncQuery_eq_ite]
  dsimp only
  split_ifs <;> rfl

/-- `ciToIntCtxtAdversary` preserves uniform strict oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_ciToIntCtxtAdversary {ctBound : ℕ → ℕ → ℕ}
    (hctBound : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : ℕ → List Bool →
      FunctionOracleComp Unit (DecQuery (List Bool) (List Bool) (List Bool))}
    (hadversary : IsOraclePPT encDecQuery adversary) :
    IsOraclePPT encBool (ciToIntCtxtAdversary ctBound adversary) := by
  have hhandler : IsOraclePPTOn
      (encHandlerCall (encProd encUnary encBits) (encFinEnum Unit) (encFinEnum Unit))
      (encProd encBits (encFinEnum Unit))
      (fun ((caller, req, st) : (ℕ × List Bool) × (Unit × List Bool) × Unit) =>
        ciToIntCtxtHandler (ctBound caller.1) req st) := by
    simp_rw [ciToIntCtxtHandler_eq_ite]
    realize_ppt [encHandlerCall]
  have _ := hadversary.run_interpret_preprocess_open_of_finite
    (input := encProd encUnary encBits) (operationEncoding := encFinEnum Unit)
    (stateEncoding := encFinEnum Unit)
    (handler := fun caller : ℕ × List Bool => ciToIntCtxtHandler (ctBound caller.1))
    (prepare := fun caller : ℕ × List Bool => (caller.1, ([] : List Bool)))
    (initial := fun _ => ()) (by realize_ppt) hhandler (.const ())
  realize_ppt [ciToIntCtxtAdversary]

/-- Running `ciToIntCtxtAdversary` in `intCtxtGame` has the exact same output distribution as
running `adversary` in `ciGame`, whenever `ctBound n` bounds ciphertext lengths on supported keys
and valid queries. -/
theorem eval_intCtxtGame_ciToIntCtxtAdversary
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (validMsg validNonce : List Bool → Bool)
    (ctBound : ℕ → ℕ → ℕ)
    (adversary : ℕ → List Bool →
      FunctionOracleComp Unit (DecQuery (List Bool) (List Bool) (List Bool)))
    (n : ℕ) (hct : E.CiphertextLengthLE sampleKey validMsg validNonce (ctBound n)) :
    ProbComp.eval (E.intCtxtGame sampleKey validMsg validNonce
        (ciToIntCtxtAdversary ctBound adversary n [])) =
      ProbComp.eval (E.ciGame sampleKey validMsg validNonce (adversary n [])) := by
  simp only [intCtxtGame, ciGame, eval_intCtxtExperiment, eval_ciExperiment, ciToIntCtxtAdversary]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  rw [intCtxtTwoChannelCodec.runWith_adapt, encQueryCodec.runWith_adapt]
  let oOuter : Bool × List Bool →
      StateT (IntCtxtState (List Bool) (List Bool) (List Bool)) PMF (List Bool) :=
    intCtxtTwoChannelCodec.functionOracle (fun q st =>
      ProbComp.eval (E.intCtxtOracle validMsg validNonce k q st))
  let oTarget : Unit × List Bool →
      StateT (CIState (List Bool) (List Bool) (List Bool)) PMF (List Bool) :=
    encQueryCodec.functionOracle (fun q st =>
      ProbComp.eval (E.ciEncOracle validMsg validNonce k q st))
  let rep : Unit → IntCtxtState (List Bool) (List Bool) (List Bool) →
      CIState (List Bool) (List Bool) (List Bool) :=
    fun _ st => ⟨st.ok, st.seenNonces, st.log⟩
  let inv : Unit → IntCtxtState (List Bool) (List Bool) (List Bool) → Prop :=
    fun _ st => st.forged = false
  let st₀ : IntCtxtState (List Bool) (List Bool) (List Bool) := ⟨true, false, [], []⟩
  let joint : Unit × List Bool →
      StateT (Unit × IntCtxtState (List Bool) (List Bool) (List Bool)) PMF (List Bool) :=
    fun req st =>
      (ProbOracleComp.runWith oOuter
        ((ciToIntCtxtHandler (ctBound n) req).run st.1) st.2).map fun ((a, s'), e') => (a, s', e')
  have hpres : ∀ req (u : Unit) (st : IntCtxtState (List Bool) (List Bool) (List Bool)),
      inv u st → ∀ a u' st',
        ((a, u'), st') ∈ (ProbOracleComp.runWith oOuter
          ((ciToIntCtxtHandler (ctBound n) req).run u) st).support → inv u' st' := by
    intro req _ st hst a _ st' hmem
    dsimp only [ciToIntCtxtHandler, StateT.run, inv] at hmem hst ⊢
    cases hdec : decodeEncQuery req.2 with
    | none =>
      simp only [hdec, runWith_norm, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl⟩
      exact hst
    | some q =>
      have hq : intCtxtTwoChannelCodec.decodeQuery (false, req.2) = some (Sum.inl q) := by
        simp [intCtxtTwoChannelCodec, hdec]
      simp only [hdec, Functor.map_map, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query] at hmem
      dsimp only [oOuter] at hmem
      rw [functionOracle_stateT_of_some _ _ hq] at hmem
      dsimp only [intCtxtOracle] at hmem
      split_ifs at hmem with hcond
      · simp only [ProbComp.eval_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hmem
        rcases hmem with ⟨_, rfl⟩
        exact hst
      · simp only [ProbComp.eval_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hmem
        rcases hmem with ⟨_, rfl⟩
        exact hst
  have hstep : ∀ req (u : Unit) (st : IntCtxtState (List Bool) (List Bool) (List Bool)),
      inv u st →
        (ProbOracleComp.runWith oOuter
          ((ciToIntCtxtHandler (ctBound n) req).run u) st).map
            (fun ((a, s'), e') => (a, rep s' e')) = oTarget req (rep u st) := by
    intro req _ st _
    dsimp only [ciToIntCtxtHandler, StateT.run, rep]
    cases hdec : decodeEncQuery req.2 with
    | none =>
      have hq : encQueryCodec.decodeQuery req = none := hdec
      dsimp only [oTarget]
      rw [ProbOracleComp.runWith_pure, PMF.pure_map, functionOracle_stateT_of_none _ _ hq]
    | some q =>
      have hqOut : intCtxtTwoChannelCodec.decodeQuery (false, req.2) = some (Sum.inl q) := by
        simp [intCtxtTwoChannelCodec, hdec]
      have hqTar : encQueryCodec.decodeQuery req = some q := hdec
      simp only [Functor.map_map, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
      dsimp only [oOuter, oTarget]
      rw [functionOracle_stateT_of_some _ _ hqOut, functionOracle_stateT_of_some _ _ hqTar]
      dsimp only [intCtxtOracle, ciEncOracle]
      split_ifs with hcond
      · simp only [ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
          intCtxtTwoChannelCodec_encodeReply_inl, encQueryCodec_encodeReply]
        simp only [Bool.and_eq_true] at hcond
        rcases hcond with ⟨⟨⟨_, hvm⟩, hvn⟩, _⟩
        rw [take_encSilentOption_some_of_le (hct k hk q.msg q.ad q.nonce hvm hvn)]
      · simp only [ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
          intCtxtTwoChannelCodec_encodeReply_inl, encQueryCodec_encodeReply,
          encSilentOption_none, List.take_nil]
  have hsim := ProbOracleComp.runWith_run_interpret_map_state_of_invariant
    (ciToIntCtxtHandler (ctBound n)) oOuter oTarget rep inv hpres hstep (adversary n []) () st₀ rfl
  have hsupp_forged : ∀ x ∈ (ProbOracleComp.runWith oOuter
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (ciToIntCtxtHandler (ctBound n)))
        (adversary n [])).run ()) st₀).support,
      x.2.forged = false := by
    intro x hx
    have hrun_eq := ProbOracleComp.runWith_run_interpret
      (ciToIntCtxtHandler (ctBound n)) oOuter (adversary n []) () st₀
    rw [hrun_eq] at hx
    rcases (PMF.mem_support_map_iff _ _ _).mp hx with ⟨⟨cand, u, st⟩, hmem, rfl⟩
    exact ProbOracleComp.runWith_invariant joint (fun s => s.2.forged = false)
      (fun req s hs a s' hmem' => by
        rcases (PMF.mem_support_map_iff _ _ _).mp hmem' with ⟨⟨⟨_, _⟩, e'⟩, hsupp', heq⟩
        cases heq
        exact hpres req s.1 s.2 hs _ _ e' hsupp')
      (adversary n []) ((), st₀) rfl cand (u, st) hmem
  change ((ProbOracleComp.runWith oOuter
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (ciToIntCtxtHandler (ctBound n)))
        (adversary n [])).run () >>= fun out =>
        (List.take 1 <$> ProbOracleComp.query (true, encDecQuery out.1)) >>= fun _ =>
          pure false) st₀).map fun (_, st) => st.ok && st.forged) =
    (ProbOracleComp.runWith oTarget (adversary n []) (rep () st₀)).map fun (cand, st) =>
      st.ok && validNonce cand.nonce && decide (cand ∉ st.log) &&
        (E.decrypt k cand.ct cand.ad cand.nonce).isSome
  rw [← hsim, ProbOracleComp.runWith_bind, PMF.map_bind, PMF.map_comp]
  rw [PMF.map]
  refine PMF.bind_congr_on_support _ _ _ fun x hx => ?_
  have hf : x.2.forged = false := hsupp_forged x hx
  rcases x with ⟨⟨cand, ⟨⟩⟩, st⟩
  dsimp only at hf
  have hqDec :
      intCtxtTwoChannelCodec.decodeQuery (true, encDecQuery cand) = some (Sum.inr cand) := by
    simp [intCtxtTwoChannelCodec]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure]
  dsimp only [oOuter, rep]
  rw [functionOracle_stateT_of_some _ _ hqDec]
  simp only [intCtxtOracle, pmf_norm, Function.comp_def]
  by_cases hcond : (st.ok && validNonce cand.nonce && decide (cand ∉ st.log)) = true
  · simp only [hcond, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind, Prod.map, id_eq, hf,
      Bool.false_or, Bool.true_and]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
    by_cases h1 : st.ok = true <;> by_cases h2 : validNonce cand.nonce = true <;>
      by_cases h3 : decide (cand ∉ st.log) = true <;> simp_all

/-- Exact concrete winning-probability equality between single-forgery `ciGame` and multi-query
`intCtxtGame` via `ciToIntCtxtAdversary`. -/
theorem succProbability_ciGame_eq_intCtxtGame
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (validMsg validNonce : List Bool → Bool)
    (ctBound : ℕ → ℕ → ℕ)
    (adversary : ℕ → List Bool →
      FunctionOracleComp Unit (DecQuery (List Bool) (List Bool) (List Bool)))
    (n : ℕ) (hct : E.CiphertextLengthLE sampleKey validMsg validNonce (ctBound n)) :
    Game.succProbability (ProbComp.eval (E.ciGame sampleKey validMsg validNonce (adversary n []))) =
      Game.succProbability (ProbComp.eval (E.intCtxtGame sampleKey validMsg validNonce
        (ciToIntCtxtAdversary ctBound adversary n []))) := by
  rw [eval_intCtxtGame_ciToIntCtxtAdversary E sampleKey validMsg validNonce ctBound adversary n hct]

/-- Multi-verification-query `INTCTXT` implies single-forgery `CiphertextIntegrity` whenever
ciphertext lengths are bounded by a polynomial-time schedule `ctBound`. -/
theorem INTCTXT.ciphertextIntegrity
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)} {validMsg validNonce : ℕ → List Bool → Bool}
    {ctBound : ℕ → ℕ → ℕ}
    (hctPoly : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hct : ∀ n, (E n).CiphertextLengthLE (sampleKey n) (validMsg n) (validNonce n) (ctBound n))
    (hint : INTCTXT E sampleKey validMsg validNonce) :
    CiphertextIntegrity E sampleKey validMsg validNonce := by
  apply CiphertextIntegrity.of_negligible
  intro adversary hadversary
  have hneg := hint.negligible (ciToIntCtxtAdversary ctBound adversary)
    (isOraclePPT_ciToIntCtxtAdversary hctPoly hadversary)
  refine hneg.congr fun n => ?_
  exact (succProbability_ciGame_eq_intCtxtGame (E n) (sampleKey n) (validMsg n) (validNonce n)
    ctBound adversary n (hct n)).symm

end Cslib.Crypto.NonceCipher
