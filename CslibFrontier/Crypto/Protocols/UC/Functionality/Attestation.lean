/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.WordSignature
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Attestation.Core
public import Mathlib.Data.FinEnum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Hardware Attestation Realization (`EUF-CMA` + `CRHF`), UC Protocol, and Rollback Witness

This module re-exports the ideal hardware attestation functionality `fatt` and its non-monotonic
variant `fattNoCounter` (`CslibFrontier.Crypto.Protocols.UC.Functionality.Attestation.Core`), and
establishes:

1. **Measured-attestation quote unforgeability from `WordSignatureScheme.EUFCMA` and
   `CollisionResistant`:** tight concrete bound `succProbability_quoteForgeGame_le` and asymptotic
   theorem `quoteUnforgeable_of_eufCma_collisionResistant` via certified reductions
   `quoteSigForger` (`isOraclePPT_quoteSigForger`) and `quoteCollisionFinder`
   (`isPPT_quoteCollisionFinder`), plus CRHF necessity
   (`not_indistinguishable_quoteForgeGame_of_collision`).
2. **Real UC attestation protocol `piAttest` and simulator `attestSim`:** exact `0`-error
   corrupted-host UC equivalence (`0 ∈ C`, `eval_exec_piAttest_of_mem`), honest-run completeness
   `1` in both worlds (`eval_exec_piAttest_honest_complete`, `eval_exec_fatt_honest_complete`),
   and honest-host verification dichotomy (`piAttest_honest_verdict_eq_or_forge`). Full word-port
   `UC.Computational.EmulatesOn` with reply caps is not claimed here.
3. **Checked state-rollback attack witness (`adv = 1` vs. `adv = 0`):** certified oracle-PPT
   `rollbackAdversary` achieves exact rollback advantage `1` on `fattNoCounter`
   (`not_rollbackSecure_noCounter`), every adversary achieves exact advantage `0` on `fatt`
   (`rollbackSecure_fatt`), and `rollbackEnv` separates `fattNoCounter` from `fatt` against every
   adversary `A` and every simulator `S` with exact UC advantage `1`
   (`advantage_fattNoCounter_fatt_rollbackEnv`).

## Corruption scope (`0 ∈ C`)

Static corruption `0 ∈ C` in `piAttest` is routed through `corruptRouter C`: it grants the
adversary control of party `0`'s inputs and outputs (via `.inl (0, x)` on the network port)
without directly exposing `keys.sk` or modifying `piAttest`'s internal transition on `C`
(matching `sigProtocol` in `CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature.lean`),
while `fatt` sets `hostCorrupt := decide (0 ∈ C)` and disables unforgeability rule 2 of
`AttestState.verdict` when `hostCorrupt = true`. Strong Byzantine corruption exposing `keys.sk`
directly is not modeled here.

## Main definitions

* `measure`, `quoteMsg`, `attestKeyGen`, `attestSign`, `attestVerify`: measured-attestation
  algorithms backed by a `WordSignatureScheme` and a keyed hash function `H`.
* `QuoteForger`, `attestQuoteOracle`, `quoteForgeGame`, `QuoteUnforgeable`: adaptive
  quote-unforgeability game and security predicate against uniform strict oracle-PPT forgers.
* `quoteCollisionOf`, `quoteCollisionFinder`, `quoteSigForger`, `fixedQuoteCollisionForger`:
  explicit CRHF and EUF-CMA reductions and collision forger.
* `AttestNetQ`, `AttestNetR`, `RealAttestState`, `piAttest`, `attestSim`, `attestHonestEnv`: real
  two-party UC attestation protocol, black-box simulator, and honest completeness environment.
* `StorageOp`, `storageOracle`, `RollbackAdversary`, `rollbackGame`, `rollbackAdversary`,
  `rollbackEnv`: sealed-storage rollback experiment, oracle-PPT attacker, and universal-simulator
  UC separating environment.

## Main results

* `attestVerify_attestSign`, `computableInPolyTime_quoteMsg`,
  `computableInPolyTime_quoteCollisionOf`, `quoteMsg_collision_of_ne`,
  `isCollision_quoteCollisionOf_of_isSome`: completeness, complexity, and collision extraction.
* `isPPTOn_run_attestQuoteOracle`, `isPPT_quoteCollisionFinder`, `isOraclePPT_quoteSigForger`:
  uniform strict-PPT and oracle-PPT reduction witnesses.
* `succProbability_quoteForgeGame_le`, `quoteUnforgeable_of_eufCma_collisionResistant`: concrete
  and asymptotic quote unforgeability from `WordSignatureScheme.EUFCMA` and `CollisionResistant`.
* `isOraclePPT_fixedQuoteCollisionForger`, `succProbability_quoteForgeGame_fixedCollisionForger`,
  `not_indistinguishable_quoteForgeGame_of_collision`: CRHF necessity witness.
* `eval_exec_piAttest_of_mem`, `advantage_piAttest_of_mem_eq_zero`,
  `eval_exec_piAttest_honest_complete`, `eval_exec_fatt_honest_complete`,
  `piAttest_honest_verdict_eq_or_forge`: UC corrupted-host equivalence, honest completeness, and
  honest-host verification dichotomy.
* `isOraclePPT_rollbackAdversary`, `eval_rollbackGame_noCounter`,
  `succProbability_rollbackGame_noCounter`, `not_rollbackSecure_noCounter`,
  `eval_rollbackGame_fatt`, `succProbability_rollbackGame_fatt`, `rollbackSecure_fatt`,
  `eval_exec_fattWith_rollbackEnv`, `advantage_fattNoCounter_fatt_rollbackEnv`: exact rollback
  advantage `1` on `fattNoCounter` vs. `0` on `fatt` and universal-simulator UC separation `1`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC ideal functionalities.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 8.1 (collision resistance) and Section 13.1 (signature EUF-CMA).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 6.1 and Section 13.3 (hash-and-sign paradigm).
* [S. Goldwasser, S. Micali, R. L. Rivest, *A Digital Signature Scheme Secure Against Adaptive
  Chosen-Message Attacks*][GoldwasserMicaliRivest1988]: existential unforgeability.
* Background context: R. Pass, E. Shi, and F. Tramèr, *Formal Abstractions for Attested Execution
  Secure Processors*, EUROCRYPT 2017.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Attestation

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open Cslib.ForMathlib.List (upsertAssoc)
open scoped ENNReal NNReal

/-! ### Measured-attestation realization and quote-unforgeability from EUF-CMA + CRHF -/

/-- Program measurement `H hk (encEnclaveIdProg (eid, prog))` binding enclave identity and code. -/
@[expose] def measure (H : List Bool → List Bool → List Bool) (hk eid prog : List Bool) :
    List Bool :=
  H hk (encEnclaveIdProg (eid, prog))

/-- Hardware-signed quote payload `(measure H hk eid prog, inp, out)`. -/
@[expose] def quoteMsg (H : List Bool → List Bool → List Bool) (hk : List Bool)
    (stmt : QuoteStatement) : List Bool :=
  encQuotePayload (measure H hk stmt.eid stmt.prog, stmt.inp, stmt.out)

/-- Measured-attestation key generation: sample `(pk, sk) ← S.keyGen n` and `hk ← {0, 1}^n`. -/
@[expose] noncomputable def attestKeyGen (S : WordSignatureScheme) (n : ℕ) :
    ProbComp AttestKeys := do
  let keys ← S.keyGen n
  let hk ← BitString.sampleList n
  return { pk := keys.1, hk := hk, sk := keys.2 }

/-- Hardware quote signing on `stmt`: signs `quoteMsg H hk stmt` under `sk`. -/
@[expose] def attestSign (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (hk sk : List Bool) (stmt : QuoteStatement) : ProbComp (List Bool) :=
  S.sign sk (quoteMsg H hk stmt)

/-- Deterministic quote verification on `stmt` and `sig` under `(pk, hk)`. -/
@[expose] def attestVerify (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (hk pk : List Bool) (stmt : QuoteStatement) (sig : List Bool) : Bool :=
  S.verify pk (quoteMsg H hk stmt) sig

/-- **Completeness of measured attestation:** every honestly generated quote verifies. -/
theorem attestVerify_attestSign (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    {n : ℕ} {keys : AttestKeys}
    (hkeys : keys ∈ (ProbComp.eval (attestKeyGen S n)).support)
    (stmt : QuoteStatement) {sig : List Bool}
    (hsig : sig ∈ (ProbComp.eval (attestSign S H keys.hk keys.sk stmt)).support) :
    attestVerify S H keys.hk keys.pk stmt sig = true := by
  supp_cases hkeys [attestKeyGen] with ⟨⟨pk₀, sk₀⟩, hkeys₀, hk₀, _, rfl⟩
  exact S.verify_sign n pk₀ sk₀ hkeys₀ (quoteMsg H hk₀ stmt) sig hsig

/-- `quoteMsg` is computable in deterministic polynomial time when `H` is polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_quoteMsg {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime (fun p : List Bool × QuoteStatement => quoteMsg H p.1 p.2)
      (encProd encBits encQuoteStatement) encBits := by
  realize_ppt [quoteMsg, measure]

/-- Adaptive quote forger receiving `(n, encAttestPubKey (pk, hk))` with oracle access to
`attestQuoteOracle` and outputting a candidate forgery `(stmt*, sig*)`. -/
abbrev QuoteForger := ℕ → List Bool → FunctionOracleComp Unit (QuoteStatement × List Bool)

/-- Stateful quote-issuance oracle: decodes each raw query to a `QuoteStatement`, signs its
measured `quoteMsg`, and logs the raw query. -/
@[expose] def attestQuoteOracle (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (hk sk : List Bool) (request : Unit × List Bool) :
    StateT (List (List Bool)) ProbComp (List Bool) := fun queried => do
  let stmt := decQuoteStatement.decode request.2
  let sig ← attestSign S H hk sk stmt
  return (sig, request.2 :: queried)

/-- Adaptive quote-unforgeability game for measured attestation `(S, H)`. -/
@[expose] noncomputable def quoteForgeGame (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (adversary : QuoteForger) (n : ℕ) : ProbComp Bool := do
  let keys ← attestKeyGen S n
  let ((stmtStar, sigStar), queried) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (attestQuoteOracle S H keys.hk keys.sk))
    (adversary n (encAttestPubKey (keys.pk, keys.hk)))).run []
  return !queried.any (fun raw => decQuoteStatement.decode raw == stmtStar) &&
    attestVerify S H keys.hk keys.pk stmtStar sigStar

/-- Adaptive quote unforgeability against all uniform strict oracle-PPT quote forgers. -/
abbrev QuoteUnforgeable (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (quoteForgeGame S H adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT encQuoteForgery)

/-! ### CRHF reduction `quoteCollisionFinder` and EUF-CMA reduction `quoteSigForger` -/

/-- Extract a colliding `(eid, prog)` encoding pair from a quote-forgery run log. -/
def quoteCollisionOf (H : List Bool → List Bool → List Bool) (hk : List Bool) :
    ((QuoteStatement × List Bool) × List (List Bool)) → List Bool × List Bool
  | ((stmtStar, _), queried) =>
    let rawHit := (queried.find? fun raw =>
      quoteMsg H hk (decQuoteStatement.decode raw) == quoteMsg H hk stmtStar).getD []
    let stmtHit := decQuoteStatement.decode rawHit
    (encEnclaveIdProg (stmtStar.eid, stmtStar.prog), encEnclaveIdProg (stmtHit.eid, stmtHit.prog))

/-- `quoteCollisionOf` is polynomial-time whenever `H` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_quoteCollisionOf {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime
      (fun p : List Bool × ((QuoteStatement × List Bool) × List (List Bool)) =>
        quoteCollisionOf H p.1 p.2)
      (encProd encBits encQuoteRunLog) (encProd encBits encBits) := by
  have := computableInPolyTime_quoteMsg hH
  realize_ppt [quoteCollisionOf]

/-- Distinct statements with equal `quoteMsg` produce a collision for `H hk` on
`encEnclaveIdProg`. -/
theorem quoteMsg_collision_of_ne (H : List Bool → List Bool → List Bool) {hk : List Bool}
    {st₁ st₂ : QuoteStatement} (hne : st₁ ≠ st₂) (heq : quoteMsg H hk st₁ = quoteMsg H hk st₂) :
    encEnclaveIdProg (st₁.eid, st₁.prog) ≠ encEnclaveIdProg (st₂.eid, st₂.prog) ∧
      H hk (encEnclaveIdProg (st₁.eid, st₁.prog)) =
        H hk (encEnclaveIdProg (st₂.eid, st₂.prog)) := by
  obtain ⟨hmeas, hinp, hout⟩ := by simpa [Prod.mk.injEq] using encQuotePayload.injective heq
  refine ⟨fun he => hne ?_, hmeas⟩
  obtain ⟨heid, hprog⟩ := Prod.mk.inj (encEnclaveIdProg.injective he)
  rcases st₁ with ⟨e1, p1, i1, o1⟩
  rcases st₂ with ⟨e2, p2, i2, o2⟩
  simp only at heid hprog hinp hout
  subst heid
  subst hprog
  subst hinp
  subst hout
  rfl

/-- Whenever `stmtStar` was never queried and some queried statement matches `quoteMsg`,
`quoteCollisionOf` extracts a genuine collision for `H hk`. -/
theorem isCollision_quoteCollisionOf_of_isSome (H : List Bool → List Bool → List Bool)
    {n : ℕ} {hk sig : List Bool} {stmtStar : QuoteStatement} {queried : List (List Bool)}
    (hfresh : !queried.any (fun raw => decQuoteStatement.decode raw == stmtStar) = true)
    (hfind : (queried.find? fun raw =>
      quoteMsg H hk (decQuoteStatement.decode raw) == quoteMsg H hk stmtStar).isSome = true) :
    isCollision H (fun _ _ => true) n hk
      (quoteCollisionOf H hk ((stmtStar, sig), queried)).1
      (quoteCollisionOf H hk ((stmtStar, sig), queried)).2 = true := by
  obtain ⟨raw, hraw⟩ := Option.isSome_iff_exists.mp hfind
  have hmem : raw ∈ queried := List.mem_of_find?_eq_some hraw
  have hqeq : quoteMsg H hk (decQuoteStatement.decode raw) = quoteMsg H hk stmtStar :=
    beq_iff_eq.mp (List.find?_some (p := fun r =>
      quoteMsg H hk (decQuoteStatement.decode r) == quoteMsg H hk stmtStar) hraw)
  have hneStmt : stmtStar ≠ decQuoteStatement.decode raw := fun heq => by
    have hany : queried.any (fun r => decQuoteStatement.decode r == stmtStar) = true :=
      List.any_eq_true.mpr ⟨raw, hmem, beq_iff_eq.mpr heq.symm⟩
    simp [hany] at hfresh
  obtain ⟨hneEnc, hmeas⟩ := quoteMsg_collision_of_ne H hneStmt hqeq.symm
  simp only [quoteCollisionOf, hraw, Option.getD_some]
  exact isCollision_eq_true_iff.mpr ⟨rfl, rfl, hneEnc, hmeas⟩

/-- Running an oracle-PPT quote forger against `attestQuoteOracle` is uniformly strict PPT. -/
@[program_certificate]
theorem isPPTOn_run_attestQuoteOracle (S : WordSignatureScheme)
    {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {adversary : QuoteForger} (hadversary : IsOraclePPT encQuoteForgery adversary) :
    IsPPTOn encAttestKeyInput encQuoteRunLog
      (fun caller =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (attestQuoteOracle S H caller.2.hk caller.2.sk))
          (adversary caller.1 (encAttestPubKey (caller.2.pk, caller.2.hk)))).run []) := by
  have := computableInPolyTime_quoteMsg hH
  apply hadversary.on.run_interpret_preprocess_of_cons_le (operationEncoding := encFinEnum Unit)
    (prepare := fun caller : ℕ × AttestKeys =>
      (caller.1, encAttestPubKey (caller.2.pk, caller.2.hk)))
    (initial := fun _ => ([] : List (List Bool)))
    (entryBound := fun _ query => query.length)
    (by realize_ppt) (by realize_ppt [attestQuoteOracle, attestSign])
    (by realize_ppt) (by growth_poly)
  intro _ request _ _ hresult
  supp_cases hresult [attestQuoteOracle, attestSign] with ⟨_, _, rfl⟩
  exact Or.inr ⟨request.2, rfl, le_rfl⟩

/-- **CRHF collision-finding reduction (`B_hash`):** simulates `attestQuoteOracle` under a fresh
signature key pair and extracts a measurement hash collision via `quoteCollisionOf`. -/
def quoteCollisionFinder (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (adversary : QuoteForger) : CollisionFinder :=
  fun n hk => do
    let keys ← S.keyGen n
    let ak : AttestKeys := { pk := keys.1, hk := hk, sk := keys.2 }
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (attestQuoteOracle S H ak.hk ak.sk))
      (adversary n (encAttestPubKey (ak.pk, ak.hk)))).run []
    return quoteCollisionOf H hk out

/-- Uniform strict-PPT witness for `quoteCollisionFinder` (`B_hash`). -/
@[program_certificate]
theorem isPPT_quoteCollisionFinder (S : WordSignatureScheme)
    {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {adversary : QuoteForger} (hadversary : IsOraclePPT encQuoteForgery adversary) :
    IsPPT (encProd encBits encBits) (quoteCollisionFinder S H adversary) := by
  have := S.keyGen_ppt
  have := isPPTOn_run_attestQuoteOracle S hH hadversary
  have := computableInPolyTime_quoteCollisionOf hH
  realize_ppt [quoteCollisionFinder]

/-- Stateless open oracle handler forwarding measured `quoteMsg` queries to the external signature
oracle and clamping signature replies to `bound n msg.length` bits. -/
private def quoteSigHandler (H : List Bool → List Bool → List Bool) (hk : List Bool)
    (bound : ℕ → ℕ → ℕ) (n : ℕ) (request : Unit × List Bool) :
    StateT Unit (FunctionOracleComp Unit) (List Bool) := fun _ => do
  let msg := quoteMsg H hk (decQuoteStatement.decode request.2)
  let sig ← List.take (bound n msg.length) <$> ProbOracleComp.query ((), msg)
  return (sig, ())

/-- **Signature EUF-CMA reduction (`B_sig`):** samples a fresh `n`-bit hash key `hk`, forwards
measured quote queries to the external signing oracle, and outputs
`(quoteMsg H hk stmt*, sig*)`. -/
noncomputable def quoteSigForger (H : List Bool → List Bool → List Bool)
    (bound : ℕ → ℕ → ℕ) (adversary : QuoteForger) : Forger := fun n pk => do
  let hk ← ProbOracleComp.sample (BitString.sampleList n)
  let (forgery, _) ← (OracleComp.interpret
    (OracleComp.sumHandler
      (fun j => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
      (quoteSigHandler H hk bound n))
    (adversary n (encAttestPubKey (pk, hk)))).run ()
  return (quoteMsg H hk forgery.1, forgery.2)

private theorem isOraclePPTOn_quoteSigHandler {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {bound : ℕ → ℕ → ℕ}
    (hboundPoly : ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encProd (encProd (encProd encUnary encBits) encBits)
        (encProd (encProd (encFinEnum Unit) encBits) (encFinEnum Unit)))
      (encProd encBits (encFinEnum Unit))
      (fun ⟨⟨⟨n, _⟩, hk⟩, req, st⟩ => quoteSigHandler H hk bound n req st) := by
  have := computableInPolyTime_quoteMsg hH
  realize_ppt [quoteSigHandler]

/-- Uniform strict oracle-PPT witness for `quoteSigForger` (`B_sig`). -/
theorem isOraclePPT_quoteSigForger {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {bound : ℕ → ℕ → ℕ}
    (hboundPoly : ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : QuoteForger} (hadversary : IsOraclePPT encQuoteForgery adversary) :
    IsOraclePPT (encProd encBits encBits) (quoteSigForger H bound adversary) := by
  have := computableInPolyTime_quoteMsg hH
  have hrun := hadversary.run_interpret_preprocess_open_of_finite
    (prepare := fun (⟨⟨n, pk⟩, hk⟩ : (ℕ × List Bool) × List Bool) =>
      (n, encAttestPubKey (pk, hk)))
    (handler := fun (⟨⟨n, _⟩, hk⟩ : (ℕ × List Bool) × List Bool) req st =>
      quoteSigHandler H hk bound n req st)
    (initial := fun _ => ())
    (by realize_ppt) (isOraclePPTOn_quoteSigHandler hH hboundPoly) (.const ())
  realize_ppt [quoteSigForger]

private theorem eval_run_quoteSigHandler (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) {n : ℕ} {sk hk : List Bool} {bound : ℕ → ℕ → ℕ}
    (hbound : ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
      sig.length ≤ bound n msg.length)
    {α : Type} (program : FunctionOracleComp Unit α) :
    (OracleComp.interpret
      (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifOracle j))
        (fun q state => ProbComp.eval (S.signingOracle sk q state)))
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun j => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
          (quoteSigHandler H hk bound n))
        program).run ())).run [] =
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
          (attestQuoteOracle S H hk sk))
        program).run [])).map (fun r =>
          ((r.1, ()), r.2.map fun raw => quoteMsg H hk (decQuoteStatement.decode raw))) := by
  rw [ProbOracleComp.eval_run_interpret, ProbOracleComp.run_interpret_run_interpret]
  have hsim := ProbOracleComp.run_interpret_map_state
    (oracle := fun (q : Unit × List Bool) (queried : List (List Bool)) =>
      ProbComp.eval (attestQuoteOracle S H hk sk q queried))
    (oracle' := fun (q : Unit × List Bool) (state : Unit × List (List Bool)) =>
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifOracle j))
          (fun q state => ProbComp.eval (S.signingOracle sk q state)))
        ((quoteSigHandler H hk bound n q).run state.1)).run state.2).map
          (fun ⟨⟨sig, u⟩, log⟩ => (sig, u, log)))
    (represent := fun queried =>
      ((), queried.map fun raw => quoteMsg H hk (decQuoteStatement.decode raw)))
    (step := by
      rintro ⟨⟨⟩, raw⟩ queried
      let msg := quoteMsg H hk (decQuoteStatement.decode raw)
      change PMF.map
          (fun x => (x.1, (), List.map (fun r => quoteMsg H hk (decQuoteStatement.decode r)) x.2))
          (ProbComp.eval (attestQuoteOracle S H hk sk ((), raw) queried)) =
        PMF.map (fun ⟨⟨sig, u⟩, log⟩ => (sig, u, log))
          ((OracleComp.interpret
            (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifOracle j))
              (fun q state => ProbComp.eval (S.signingOracle sk q state)))
            (do let sig ← List.take (bound n msg.length) <$> ProbOracleComp.query ((), msg)
                return (sig, ()))).run
            (queried.map fun r => quoteMsg H hk (decQuoteStatement.decode r)))
      simp only [OracleComp.interpret_bind, OracleComp.interpret_map,
        ProbOracleComp.interpret_query, OracleComp.interpret_pure, StateT.run_bind,
        StateT.run_map, StateT.run_pure]
      simp only [StateT.run, WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
        SignatureScheme.signingOracleOn, ↓reduceIte, attestQuoteOracle, attestSign,
        List.map_cons, pmf_norm, msg]
      refine PMF.bind_congr_on_support _ _ _ fun sig hsig => ?_
      rw [List.take_of_length_le (hbound _ sig hsig)])
    program []
  rw [show ((), ([] : List (List Bool)).map fun raw =>
    quoteMsg H hk (decQuoteStatement.decode raw)) = ((), []) from rfl] at hsim
  rw [← hsim, PMF.map_comp]
  rfl

/-! ### Concrete and asymptotic quote-unforgeability theorems -/

/-- **Concrete quote-unforgeability bound:** forging a measured attestation quote succeeds at most
as often as `quoteSigForger` (`B_sig`) breaks `S.eufCmaGame` plus `quoteCollisionFinder` (`B_hash`)
finds a collision in `H`. -/
theorem succProbability_quoteForgeGame_le (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) {bound : ℕ → ℕ → ℕ}
    (adversary : QuoteForger) (n : ℕ)
    (hbound : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support →
        sig.length ≤ bound n msg.length) :
    Game.succProbability (ProbComp.eval (quoteForgeGame S H adversary n)) ≤
      Game.succProbability (ProbComp.eval (S.eufCmaGame (quoteSigForger H bound adversary) n)) +
        Game.succProbability (ProbComp.eval (collisionGame H (fun _ _ => true)
          (quoteCollisionFinder S H adversary) n)) := by
  let runDist (keys : List Bool × List Bool) (hk : List Bool) :=
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
        (attestQuoteOracle S H hk keys.2))
      (adversary n (encAttestPubKey (keys.1, hk)))).run [])
  have hsig : ProbComp.eval (S.eufCmaGame (quoteSigForger H bound adversary) n) =
      (ProbComp.eval (S.keyGen n)).bind fun keys =>
        (BitString.uniformList n).bind fun hk =>
          (runDist keys hk).bind fun ⟨⟨stmtStar, sigStar⟩, queried⟩ =>
            PMF.pure (!(queried.map fun raw =>
                  quoteMsg H hk (decQuoteStatement.decode raw)).contains
                (quoteMsg H hk stmtStar) &&
              S.verify keys.1 (quoteMsg H hk stmtStar) sigStar) := by
    simp only [WordSignatureScheme.eufCmaGame, quoteSigForger, ProbOracleComp.eval_run_interpret,
      OracleComp.interpret_bind, StateT.run_bind, ProbOracleComp.run_interpret_sample,
      OracleComp.interpret_pure, StateT.run_pure, BitString.eval_sampleList, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun keys hkeys =>
      PMF.bind_congr_on_support _ _ _ fun hk _ => ?_
    rw [eval_run_quoteSigHandler S H (hbound keys hkeys), PMF.bind_map]
    rfl
  have hcol : ProbComp.eval (collisionGame H (fun _ _ => true)
        (quoteCollisionFinder S H adversary) n) =
      (ProbComp.eval (S.keyGen n)).bind fun keys =>
        (BitString.uniformList n).bind fun hk =>
          (runDist keys hk).bind fun out =>
            PMF.pure (isCollision H (fun _ _ => true) n hk
              (quoteCollisionOf H hk out).1 (quoteCollisionOf H hk out).2) := by
    simp only [collisionGame, quoteCollisionFinder, BitString.eval_sampleList, pmf_norm]
    rw [PMF.bind_comm]
  have hgame : ProbComp.eval (quoteForgeGame S H adversary n) =
      (ProbComp.eval (S.keyGen n)).bind fun keys =>
        (BitString.uniformList n).bind fun hk =>
          (runDist keys hk).bind fun ⟨⟨stmtStar, sigStar⟩, queried⟩ =>
            PMF.pure (!queried.any (fun raw => decQuoteStatement.decode raw == stmtStar) &&
              attestVerify S H hk keys.1 stmtStar sigStar) := by
    simp only [quoteForgeGame, attestKeyGen, BitString.eval_sampleList, pmf_norm]
    rfl
  rw [hgame, hsig, hcol]
  refine Game.succProbability_bind_le_add_on_support _ fun keys _ =>
    Game.succProbability_bind_le_add_on_support _ fun hk _ =>
      Game.succProbability_bind_le_add_on_support _ fun ⟨⟨stmtStar, sigStar⟩, queried⟩ _ => ?_
  dsimp only
  cases hwin : (!queried.any (fun raw => decQuoteStatement.decode raw == stmtStar) &&
      attestVerify S H hk keys.1 stmtStar sigStar)
  · simp [Game.succProbability]
  · obtain ⟨hfresh, hver⟩ := Bool.and_eq_true_iff.mp hwin
    cases hfind : (queried.find? fun raw =>
        quoteMsg H hk (decQuoteStatement.decode raw) == quoteMsg H hk stmtStar).isSome
    · have hnotmem : (queried.map fun raw =>
          quoteMsg H hk (decQuoteStatement.decode raw)).contains (quoteMsg H hk stmtStar) = false :=
        Bool.eq_false_iff.mpr fun hmem => by
          obtain ⟨raw, hraw, hcoll⟩ := List.mem_map.mp (List.contains_iff_mem.mp hmem)
          exact Bool.false_ne_true
            (hfind.symm.trans (List.find?_isSome.mpr ⟨raw, hraw, beq_iff_eq.mpr hcoll⟩))
      have hver' : S.verify keys.1 (quoteMsg H hk stmtStar) sigStar = true := hver
      simp only [hnotmem, hver', Bool.not_false, Bool.and_self]
      exact le_add_right le_rfl
    · rw [isCollision_quoteCollisionOf_of_isSome H hfresh hfind]
      exact le_add_left le_rfl

/-- **Asymptotic quote unforgeability from `WordSignatureScheme.EUFCMA` + `CollisionResistant`:**
under signature `EUFCMA` and polynomial-time collision resistance of `H`, measured attestation is
`QuoteUnforgeable` against all uniform strict oracle-PPT adversaries. -/
theorem quoteUnforgeable_of_eufCma_collisionResistant
    {S : WordSignatureScheme} (hS : S.EUFCMA)
    {H : List Bool → List Bool → List Bool} (hCR : CollisionResistant H)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) :
    QuoteUnforgeable S H := by
  obtain ⟨bound, hboundPoly, hbound_le⟩ := S.toSignatureScheme.exists_sign_length_bound
  apply Game.Indistinguishable.of_negligible_succProbability
  intro adversary hadversary
  have hsig := hS.negligible (quoteSigForger H bound adversary)
    (isOraclePPT_quoteSigForger hH hboundPoly hadversary)
  have hcol := hCR.negligible (quoteCollisionFinder S H adversary)
    (isPPT_quoteCollisionFinder S hH hadversary)
  negligible using fun n => succProbability_quoteForgeGame_le S H adversary n (hbound_le n)

/-! ### CRHF necessity witness -/

/-- Explicit 1-query oracle-PPT quote forger exploiting a key-independent measurement collision. -/
def fixedQuoteCollisionForger (bound : ℕ → ℕ) (stmt₀ stmt₁ : QuoteStatement) : QuoteForger :=
  fun n _ => do
    let sig ← List.take (bound n) <$> ProbOracleComp.query ((), encQuoteStatement stmt₀)
    return (stmt₁, sig)

/-- `fixedQuoteCollisionForger` is uniformly strict oracle-PPT when `bound` is polynomial-time. -/
theorem isOraclePPT_fixedQuoteCollisionForger {bound : ℕ → ℕ}
    (hbound : ComputableInPolyTime bound encUnary encUnary)
    (stmt₀ stmt₁ : QuoteStatement) :
    IsOraclePPT encQuoteForgery (fixedQuoteCollisionForger bound stmt₀ stmt₁) := by
  realize_ppt [fixedQuoteCollisionForger]

/-- Under a key-independent `quoteMsg` collision `stmt₀ ≠ stmt₁`, `fixedQuoteCollisionForger` wins
`quoteForgeGame` with exact probability `1`. -/
theorem succProbability_quoteForgeGame_fixedCollisionForger (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) {n : ℕ} {bound : ℕ → ℕ}
    {stmt₀ stmt₁ : QuoteStatement} (hne : stmt₀ ≠ stmt₁)
    (hcoll : ∀ hk : List Bool, hk.length = n → quoteMsg H hk stmt₀ = quoteMsg H hk stmt₁)
    (hbound : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ hk : List Bool, hk.length = n →
      ∀ sig ∈ (ProbComp.eval (S.sign keys.2 (quoteMsg H hk stmt₀))).support,
        sig.length ≤ bound n) :
    Game.succProbability (ProbComp.eval
      (quoteForgeGame S H (fixedQuoteCollisionForger bound stmt₀ stmt₁) n)) = 1 := by
  have heval : ProbComp.eval
      (quoteForgeGame S H (fixedQuoteCollisionForger bound stmt₀ stmt₁) n) = PMF.pure true := by
    simp only [quoteForgeGame, attestKeyGen, fixedQuoteCollisionForger,
      OracleComp.interpret_bind, OracleComp.interpret_map, ProbOracleComp.interpret_query,
      OracleComp.interpret_pure, StateT.run_bind, StateT.run_map, StateT.run_pure]
    simp only [StateT.run, attestQuoteOracle, attestSign, BitString.eval_sampleList, pmf_norm]
    refine (PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_).trans (PMF.bind_const _ _)
    refine (PMF.bind_congr_on_support _ _ _ fun hk hhk => ?_).trans (PMF.bind_const _ _)
    have hlen : hk.length = n := BitString.length_of_mem_support_uniformList hhk
    rw [decQuoteStatement.decode_enc]
    refine (PMF.bind_congr_on_support _ _ _ fun sig hsig => ?_).trans (PMF.bind_const _ _)
    rw [List.take_of_length_le (hbound keys hkeys hk hlen sig hsig)]
    have hver : attestVerify S H hk keys.1 stmt₁ sig = true := by
      unfold attestVerify
      rw [← hcoll hk hlen]
      exact S.verify_sign n keys.1 keys.2 hkeys (quoteMsg H hk stmt₀) sig hsig
    simp only [List.any_cons, List.any_nil, Bool.or_false, decQuoteStatement.decode_enc,
      beq_false_of_ne hne, hver, Bool.not_false, Bool.and_self]
  simp only [heval, Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

/-- **CRHF necessity:** a key-independent measurement collision breaks quote unforgeability for
every signature scheme `S`. -/
theorem not_indistinguishable_quoteForgeGame_of_collision (S : WordSignatureScheme)
    {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {eid₀ prog₀ eid₁ prog₁ : List Bool} (hne : (eid₀, prog₀) ≠ (eid₁, prog₁))
    (hcoll : ∀ hk, measure H hk eid₀ prog₀ = measure H hk eid₁ prog₁) :
    ¬ Game.Indistinguishable
        (fun adversary n => ProbComp.eval (quoteForgeGame S H adversary n))
        (fun _ _ => PMF.pure false) (IsOraclePPT encQuoteForgery) := by
  intro hsec
  let stmt₀ : QuoteStatement := { eid := eid₀, prog := prog₀, inp := [], out := [] }
  let stmt₁ : QuoteStatement := { eid := eid₁, prog := prog₁, inp := [], out := [] }
  have hneStmt : stmt₀ ≠ stmt₁ := fun h =>
    hne (Prod.ext (congrArg QuoteStatement.eid h) (congrArg QuoteStatement.prog h))
  obtain ⟨ck, dk, hlenk⟩ := S.keyGen_ppt.length_le
  obtain ⟨cs, ds, hlens⟩ := S.sign_ppt.length_le
  obtain ⟨cH, dH, hHlen⟩ := hH.isPPTOn.length_le
  let qLen : ℕ → ℕ := fun n =>
    2 * (cH * (2 * n + 1 + (2 * eid₀.length + 1 + prog₀.length) + 1) ^ dH) + 6
  let bound : ℕ → ℕ := fun n => cs * (2 * (ck * (n + 1) ^ dk) + qLen n + 2) ^ ds
  have hboundPoly : ComputableInPolyTime bound encUnary encUnary := by
    dsimp only [bound, qLen]
    fun_prop
  have hbound : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ hk : List Bool, hk.length = n →
      ∀ sig ∈ (ProbComp.eval (S.sign keys.2 (quoteMsg H hk stmt₀))).support,
        sig.length ≤ bound n := by
    intro n keys hkeys hk hhk sig hsig
    have hkeyLen := hlenk n keys hkeys
    simp only [encUnary_apply, List.length_replicate, length_encProd, encBits_apply] at hkeyLen
    have hml : (measure H hk eid₀ prog₀).length ≤
        cH * (2 * n + 1 + (2 * eid₀.length + 1 + prog₀.length) + 1) ^ dH := by
      have h1 := hHlen (hk, encEnclaveIdProg (eid₀, prog₀)) (measure H hk eid₀ prog₀)
        (by simp [measure])
      simp only [encBits_apply, length_encProd, hhk] at h1
      exact h1
    have hql : (quoteMsg H hk stmt₀).length ≤ qLen n := by
      simp only [quoteMsg, encQuotePayload, stmt₀, length_encProd, encBits_apply,
        List.length_nil, qLen]
      omega
    have hsigLen := hlens (keys.2, quoteMsg H hk stmt₀) sig hsig
    simp only [length_encProd, encBits_apply] at hsigLen
    exact hsigLen.trans (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by omega) ds))
  have hqColl : ∀ n (hk : List Bool), hk.length = n → quoteMsg H hk stmt₀ = quoteMsg H hk stmt₁ :=
    fun _ hk _ => by simp only [quoteMsg, stmt₀, stmt₁, hcoll hk]
  exact not_negligible_const one_ne_zero
    ((hsec (fixedQuoteCollisionForger bound stmt₀ stmt₁)
      (isOraclePPT_fixedQuoteCollisionForger hboundPoly stmt₀ stmt₁)).congr fun n => by
      simpa only [Game.advantage_pure_false] using
        succProbability_quoteForgeGame_fixedCollisionForger S H hneStmt (hqColl n) (hbound n))

/-! ### Real UC attestation protocol `piAttest`, simulator `attestSim`, and UC properties -/

/-- Network queries of the real UC attestation protocol `piAttest`. -/
inductive AttestNetQ : Type
  | getParams
  | listEnclaves
  | tickAttest
  | tickVerify
  deriving DecidableEq, Repr

/-- Network replies of `piAttest`. -/
inductive AttestNetR : Type
  | params (pk hk : List Bool)
  | enclaveList (views : List (List Bool × EnclaveView))
  | ack
  deriving DecidableEq, Repr

/-- Private state of `piAttest S H`, extending `AttestSlots` with hardware keys `(pk, hk, sk)`. -/
structure RealAttestState extends AttestSlots where
  /-- Hardware attestation keys `(pk, hk, sk)`. -/
  keys : AttestKeys
  deriving DecidableEq, Repr

/-- Party-port transition of `piAttest`: reuses `AttestSlots.onInput true` verbatim. -/
private def piAttestOnInput (i : Fin 2) (x : AttestInput) (r : RealAttestState) :
    Option AttestOutput × RealAttestState :=
  let res := r.toAttestSlots.onInput true i x
  (res.1, { r with toAttestSlots := res.2 })

/-- Network-port transition of `piAttest S H`. -/
private def piAttestOnNet (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (q : AttestNetQ) (r : RealAttestState) : ProbComp (AttestNetR × RealAttestState) :=
  match q with
  | .getParams => pure (.params r.keys.pk r.keys.hk, r)
  | .listEnclaves => pure (.enclaveList r.enclaveViews, r)
  | .tickAttest =>
    match r.pendingAttest with
    | none => pure (.ack, r)
    | some stmt => do
      let sig ← attestSign S H r.keys.hk r.keys.sk stmt
      return (.ack, { r with pendingAttest := none, quoteOut := some sig })
  | .tickVerify =>
    match r.pendingVerify with
    | none => pure (.ack, r)
    | some (stmt, quote) =>
      let ok := attestVerify S H r.keys.hk r.keys.pk stmt quote
      pure (.ack, { r with pendingVerify := none, verifyOut := some ok })

/-- Real two-party UC hardware-attestation protocol `piAttest S H`. -/
noncomputable def piAttest (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool) :
    Protocol 2 AttestInput AttestOutput AttestNetQ AttestNetR := fun κ _ =>
  { State := RealAttestState
    init := do
      let keys ← attestKeyGen S κ
      return { keys := keys }
    handle
      | .inl (i, x) => fun r => pure (piAttestOnInput i x r)
      | .inr q => fun r => ProbOracleComp.sample (piAttestOnNet S H q r) }

/-- Black-box UC simulator `attestSim S H` for the dummy adversary against `fatt`. -/
noncomputable def attestSim (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool) :
    ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR
      (RoutedNetQ 2 AttestInput AttestNetQ) (RoutedNetR AttestOutput AttestNetR) := fun κ _ =>
  { State := AttestKeys
    init := attestKeyGen S κ
    handle
      | .inl p => fun keys => do
        let r ← queryNet (.inl p)
        return (match r with | .inl out => .inl out | .inr _ => .inl none, keys)
      | .inr .getParams => fun keys => pure (.inr (.params keys.pk keys.hk), keys)
      | .inr .listEnclaves => fun keys => do
        let r ← queryNet (.inr .listEnclaves)
        return (match r with | .inr (.enclaveList v) => .inr (.enclaveList v) | _ => .inr .ack,
          keys)
      | .inr .tickAttest => fun keys => do
        let r ← queryNet (.inr .pollAttest)
        match r with
        | .inr (.attestPending (some stmt)) =>
          let sig ← ProbOracleComp.sample (attestSign S H keys.hk keys.sk stmt)
          let _ ← queryNet (.inr (.deliverQuote sig))
          return (.inr .ack, keys)
        | _ => return (.inr .ack, keys)
      | .inr .tickVerify => fun keys => do
        let r ← queryNet (.inr .pollVerify)
        match r with
        | .inr (.verifyPending (some (stmt, quote))) =>
          let _ ← queryNet (.inr (.deliverVerify (attestVerify S H keys.hk keys.pk stmt quote)))
          return (.inr .ack, keys)
        | _ => return (.inr .ack, keys) }

private def projRealState (st : AttestKeys × AttestState) : RealAttestState :=
  { keys := st.1, toAttestSlots := st.2.toAttestSlots }

private structure CorruptIdealInv (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (κ : ℕ) (st : AttestKeys × AttestState) : Prop where
  keySupp : st.1 ∈ (ProbComp.eval (attestKeyGen S κ)).support
  corrupt : st.2.hostCorrupt = true
  logged : ∀ stmt sig, (stmt, sig) ∈ st.2.quoteLog →
    attestVerify S H st.1.hk st.1.pk stmt sig = true
  table : ∀ ok stmt sig, (ok, stmt, sig) ∈ st.2.verifyTable →
    ok = attestVerify S H st.1.hk st.1.pk stmt sig

private theorem corruptIdealInv_verdict (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) {κ : ℕ} {st : AttestKeys × AttestState}
    (hinv : CorruptIdealInv S H κ st) (stmt : QuoteStatement) (quote : List Bool) :
    (st.2.verdict stmt quote (attestVerify S H st.1.hk st.1.pk stmt quote)).1 =
      attestVerify S H st.1.hk st.1.pk stmt quote ∧
    ∀ ok st' q', (ok, st', q') ∈
      (st.2.verdict stmt quote (attestVerify S H st.1.hk st.1.pk stmt quote)).2 →
      ok = attestVerify S H st.1.hk st.1.pk st' q' := by
  obtain ⟨keys, s⟩ := st
  rcases s.verdict_spec stmt quote (attestVerify S H keys.hk keys.pk stmt quote) with
    ⟨hm, he⟩ | ⟨hc, -, -⟩ | ⟨-, -, ⟨b, hl, he⟩ | ⟨-, he⟩⟩
  · rw [he]
    exact ⟨(hinv.logged stmt quote hm).symm, hinv.table⟩
  · exact absurd (hinv.corrupt.symm.trans hc) (by decide)
  · rw [he]
    exact ⟨hinv.table b stmt quote (mem_of_lookupAttestVerify hl), hinv.table⟩
  · rw [he]
    refine ⟨rfl, fun ok st' q' hm => ?_⟩
    rcases List.mem_cons.1 hm with h0 | hold
    · obtain ⟨rfl, rfl, rfl⟩ := by simpa [Prod.mk.injEq] using h0
      rfl
    · exact hinv.table ok st' q' hold

private theorem stateT_pure_apply {σ α : Type} {m : Type → Type} [Monad m] (a : α) (s : σ) :
    (pure a : StateT σ m α) s = pure (a, s) := rfl

private theorem stateT_map_apply {σ α β : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : α → β) (x : StateT σ m α) (s : σ) : (f <$> x) s = (fun p => (f p.1, p.2)) <$> x s :=
  StateT.run_map f x s

local macro "attest_step" : tactic => `(tactic|
  simp only [Machine.comp, routeCorrupt, corruptRouter, routeNet, liftAdversary, liftNet,
    Machine.liftRight, execMachine, IdealFunctionality.toProtocol, fatt, fattWith, fattNoCounter,
    piAttest, attestSim, fattOnInputWith, fattOnBackdoor, piAttestOnInput, piAttestOnNet,
    projRealState, queryParty, queryAdv, queryNet, StateT.run, StateT.lift, stateT_pure_apply,
    stateT_map_apply, Equiv.prodAssoc_apply, uc_norm, pmf_norm, Bool.false_eq_true,
    Bool.true_and, Bool.false_and, ↓reduceIte, *])

private theorem corrupt_step_party_direct (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) {κ : ℕ} {C : Finset (Fin 2)}
    (i : Fin 2) (x : AttestInput) (st : AttestKeys × AttestState)
    (hinv : CorruptIdealInv S H κ st) :
    (∀ a st', (a, st') ∈ (Machine.closeEval
        (((execMachine fatt.toProtocol (attestSim S H) κ C).handle (.inl (i, x))).run
          st)).support → CorruptIdealInv S H κ st') ∧
    (Machine.closeEval
        (((execMachine fatt.toProtocol (attestSim S H) κ C).handle (.inl (i, x))).run st)).map
      (fun (a, st') => (a, projRealState st')) =
      Machine.closeEval
        (((corruptRouter C (piAttest S H κ C)).handle (.inl (i, x))).run (projRealState st)) := by
  obtain ⟨keys, s⟩ := st
  by_cases hi : i ∈ C <;>
  · attest_step
    refine ⟨fun _ _ hmem => ?_, rfl⟩
    obtain ⟨-, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hmem)
    exact ⟨hinv.keySupp, hinv.corrupt, hinv.logged, hinv.table⟩

private theorem corrupt_step_party_routed (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) {κ : ℕ} {C : Finset (Fin 2)}
    (i : Fin 2) (x : AttestInput) (st : AttestKeys × AttestState)
    (hinv : CorruptIdealInv S H κ st) :
    (∀ a st', (a, st') ∈ (Machine.closeEval
        (((execMachine fatt.toProtocol (attestSim S H) κ C).handle (.inr (.inl (i, x)))).run
          st)).support → CorruptIdealInv S H κ st') ∧
    (Machine.closeEval
        (((execMachine fatt.toProtocol (attestSim S H) κ C).handle (.inr (.inl (i, x)))).run
          st)).map (fun (a, st') => (a, projRealState st')) =
      Machine.closeEval
        (((corruptRouter C (piAttest S H κ C)).handle (.inr (.inl (i, x)))).run
          (projRealState st)) := by
  obtain ⟨keys, s⟩ := st
  by_cases hi : i ∈ C <;>
  · attest_step
    refine ⟨fun _ _ hmem => ?_, rfl⟩
    obtain ⟨-, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hmem)
    exact ⟨hinv.keySupp, hinv.corrupt, hinv.logged, hinv.table⟩

private theorem corrupt_step_tickAttest (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) {κ : ℕ} {C : Finset (Fin 2)}
    (st : AttestKeys × AttestState) (hinv : CorruptIdealInv S H κ st) :
    (∀ a st', (a, st') ∈ (Machine.closeEval
        (((execMachine fatt.toProtocol (attestSim S H) κ C).handle (.inr (.inr .tickAttest))).run
          st)).support → CorruptIdealInv S H κ st') ∧
    (Machine.closeEval
        (((execMachine fatt.toProtocol (attestSim S H) κ C).handle (.inr (.inr .tickAttest))).run
          st)).map (fun (a, st') => (a, projRealState st')) =
      Machine.closeEval
        (((corruptRouter C (piAttest S H κ C)).handle (.inr (.inr .tickAttest))).run
          (projRealState st)) := by
  obtain ⟨keys, s⟩ := st
  cases hp : s.pendingAttest with
  | none =>
    attest_step
    exact ⟨fun _ _ hmem => (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hmem)).2 ▸ hinv, rfl⟩
  | some stmt =>
    attest_step
    have hacc : ∀ sig ∈ (ProbComp.eval (attestSign S H keys.hk keys.sk stmt)).support,
        s.acceptsQuote stmt sig = true := fun sig hsig => by
      rw [AttestState.acceptsQuote_iff]
      intro hfalse
      have ht := hinv.table false stmt sig (mem_of_lookupAttestVerify hfalse)
      rw [attestVerify_attestSign S H hinv.keySupp stmt hsig] at ht
      cases ht
    refine ⟨fun _ _ hmem => ?_, ?_⟩
    · supp_cases hmem with ⟨sig, hsig, heq⟩
      obtain ⟨-, rfl⟩ := Prod.mk.inj heq
      simp only [hacc sig hsig, ↓reduceIte]
      refine ⟨hinv.keySupp, hinv.corrupt, fun st0 sg0 hm => ?_, hinv.table⟩
      rcases List.mem_cons.1 hm with h0 | hold
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
        exact attestVerify_attestSign S H hinv.keySupp st0 hsig
      · exact hinv.logged st0 sg0 hold
    · refine PMF.bind_congr_on_support _ _ _ fun sig hsig => ?_
      simp only [hacc sig hsig, ↓reduceIte]
      rfl

private theorem corrupt_step_net (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) {κ : ℕ} {C : Finset (Fin 2)}
    (nq : AttestNetQ) (st : AttestKeys × AttestState) (hinv : CorruptIdealInv S H κ st) :
    (∀ a st', (a, st') ∈ (Machine.closeEval
        (((execMachine fatt.toProtocol (attestSim S H) κ C).handle (.inr (.inr nq))).run
          st)).support → CorruptIdealInv S H κ st') ∧
    (Machine.closeEval
        (((execMachine fatt.toProtocol (attestSim S H) κ C).handle (.inr (.inr nq))).run st)).map
      (fun (a, st') => (a, projRealState st')) =
      Machine.closeEval
        (((corruptRouter C (piAttest S H κ C)).handle (.inr (.inr nq))).run
          (projRealState st)) := by
  cases nq with
  | tickAttest => exact corrupt_step_tickAttest S H st hinv
  | getParams | listEnclaves =>
    obtain ⟨keys, s⟩ := st
    attest_step
    exact ⟨fun _ _ hmem => (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hmem)).2 ▸ hinv, rfl⟩
  | tickVerify =>
    obtain ⟨keys, s⟩ := st
    cases hp : s.pendingVerify with
    | none =>
      attest_step
      exact ⟨fun _ _ hmem => (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hmem)).2 ▸ hinv, rfl⟩
    | some req =>
      obtain ⟨stmt, quote⟩ := req
      obtain ⟨hver, htbl⟩ := corruptIdealInv_verdict S H hinv stmt quote
      attest_step
      refine ⟨fun _ _ hmem => ?_, rfl⟩
      obtain ⟨-, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hmem)
      exact ⟨hinv.keySupp, hinv.corrupt, hinv.logged, htbl⟩

/-- **Corrupted-host exact UC equivalence (`0 ∈ C`):** `piAttest S H` with any adversary `A` and
`fatt` with `compSim (attestSim S H) A` induce identical output distributions for every `Z`. -/
theorem eval_exec_piAttest_of_mem (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 AttestInput AttestOutput AttestNetQ AttestNetR AdvQ AdvR)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (Z : Environment 2 AttestInput AttestOutput AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (exec (piAttest S H) A C Z κ z).eval =
      (exec fatt.toProtocol (compSim (attestSim S H) A) C Z κ z).eval := by
  rw [exec_eq_exec_dummy, exec_compSim, exec_dummyAdversary]
  symm
  rw [exec, SSP.eval_run_eq_runWith, SSP.eval_run_eq_runWith]
  have hinitL : (execMachine fatt.toProtocol (attestSim S H) κ C).init.eval =
      (attestKeyGen S κ).eval.bind fun keys =>
        PMF.pure ((keys, { hostCorrupt := decide ((0 : Fin 2) ∈ C) }) :
          (execMachine fatt.toProtocol (attestSim S H) κ C).State) := by
    attest_step
  have hinitR : (corruptRouter C (piAttest S H κ C)).init.eval =
      (attestKeyGen S κ).eval.bind fun keys =>
        PMF.pure ({ keys := keys } : (corruptRouter C (piAttest S H κ C)).State) := by
    attest_step
  rw [hinitL, hinitR]
  uc_norm
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  have hstep : ∀ q st, CorruptIdealInv S H κ st →
      (∀ a st', (a, st') ∈ (Machine.closeEval
          (((execMachine fatt.toProtocol (attestSim S H) κ C).handle q).run st)).support →
          CorruptIdealInv S H κ st') ∧
      (Machine.closeEval (((execMachine fatt.toProtocol (attestSim S H) κ C).handle q).run st)).map
        (fun (a, st') => (a, projRealState st')) =
        Machine.closeEval
          (((corruptRouter C (piAttest S H κ C)).handle q).run (projRealState st)) := by
    rintro (⟨i, x⟩ | (⟨i, x⟩ | nq)) st hinv
    · exact corrupt_step_party_direct S H i x st hinv
    · exact corrupt_step_party_routed S H i x st hinv
    · exact corrupt_step_net S H nq st hinv
  exact ProbOracleComp.runWith_map_fst_of_invariant
    (fun q st => Machine.closeEval
      (((execMachine fatt.toProtocol (attestSim S H) κ C).handle q).run st))
    (fun q r => Machine.closeEval (((corruptRouter C (piAttest S H κ C)).handle q).run r))
    projRealState (CorruptIdealInv S H κ)
    (fun q st hinv a st' hm => (hstep q st hinv).1 a st' hm)
    (fun q st hinv => (hstep q st hinv).2)
    (absorbAdversary C A Z κ z) (keys, { hostCorrupt := decide ((0 : Fin 2) ∈ C) })
    ⟨hkeys, decide_eq_true h0, fun _ _ h => (List.not_mem_nil h).elim,
      fun _ _ _ h => (List.not_mem_nil h).elim⟩

/-- Corrupted-host UC distinguishing advantage is identically `0`. -/
theorem advantage_piAttest_of_mem_eq_zero (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 AttestInput AttestOutput AttestNetQ AttestNetR AdvQ AdvR)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (Z : Environment 2 AttestInput AttestOutput AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    UC.advantage (piAttest S H) fatt.toProtocol A (compSim (attestSim S H) A) C Z κ z = 0 := by
  rw [UC.advantage, eval_exec_piAttest_of_mem S H A h0 Z κ z, Game.advantage_self]

/-- Honest UC environment exercising `install → attest → tickAttest → pollQuote → verify →
tickVerify → pollVerify → sealState → unsealState`. -/
def attestHonestEnv :
    Environment 2 AttestInput AttestOutput
      (RoutedNetQ 2 AttestInput AttestNetQ) (RoutedNetR AttestOutput AttestNetR) := fun _ _ => do
  let rInst ← queryParty (0 : Fin 2) (.install [true] [false])
  let _ ← queryParty (0 : Fin 2) (.attest [true] [true, false] [false, true])
  let _ ← queryAdv (.inr .tickAttest)
  let rQuote ← queryParty (0 : Fin 2) .pollQuote
  match rQuote with
  | some (.quote sig) =>
    let stmt : QuoteStatement :=
      { eid := [true], prog := [false], inp := [true, false], out := [false, true] }
    let _ ← queryParty (1 : Fin 2) (.verify stmt sig)
    let _ ← queryAdv (.inr .tickVerify)
    let rVer ← queryParty (1 : Fin 2) .pollVerify
    let rSeal ← queryParty (0 : Fin 2) (.sealState [true] [true, true])
    match rSeal with
    | some (.sealed (some blob)) =>
      let rUnseal ← queryParty (0 : Fin 2) (.unsealState [true] blob)
      return (rInst == some (.installed true)) &&
        (rVer == some (.verified true)) &&
        (rUnseal == some (.unsealed (some [true, true])))
    | _ => return false
  | _ => return false

/-- Real-world honest-execution completeness of `piAttest S H`. -/
theorem eval_exec_piAttest_honest_complete (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (κ : ℕ) (z : List Bool) :
    (exec (piAttest S H) (dummyAdversary 2 _ _) ∅ attestHonestEnv κ z).eval = PMF.pure true := by
  rw [exec_dummyAdversary, SSP.eval_run_eq_runWith]
  uc_norm [attestHonestEnv, piAttest, corruptRouter, routeNet, piAttestOnInput, piAttestOnNet,
    queryParty, queryAdv, StateT.run, stateT_map_apply, AttestSlots.onInput_zero,
    AttestSlots.onInput_one, AttestSlots.onHost, AttestSlots.onVerifier, AttestSlots.getEnclave,
    AttestSlots.setEnclave, upsertAssoc, List.lookup, Option.map_some, Option.isNone,
    List.contains, List.elem, BEq.rfl, Bool.not_true, Bool.false_or, Bool.and_true, Bool.true_and,
    Finset.notMem_empty, ↓reduceIte,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
  refine (PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_).trans (PMF.bind_const _ _)
  refine (PMF.bind_congr_on_support _ _ _ fun sig hsig => ?_).trans (PMF.bind_const _ _)
  have hver := attestVerify_attestSign S H hkeys
    { eid := [true], prog := [false], inp := [true, false], out := [false, true] } hsig
  simp only [hver, BEq.rfl]

private noncomputable def fattHonestStep (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (κ : ℕ)
    (q : (Fin 2 × AttestInput) ⊕ RoutedNetQ 2 AttestInput AttestNetQ)
    (st : AttestKeys × AttestState) :
    PMF (execSpec 2 AttestInput AttestOutput (RoutedNetQ 2 AttestInput AttestNetQ)
      (RoutedNetR AttestOutput AttestNetR) q × (AttestKeys × AttestState)) :=
  Machine.closeEval (((execMachine fatt.toProtocol (attestSim S H) κ ∅).handle q).run st)

private theorem eval_fatt_step_party (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (κ : ℕ) (i : Fin 2) (x : AttestInput)
    (keys : AttestKeys) (s : AttestState) :
    fattHonestStep S H κ (.inl (i, x)) (keys, s) =
      PMF.pure ((fattOnInput i x s).1, (keys, (fattOnInput i x s).2)) := by
  unfold fattHonestStep
  have hi : i ∉ (∅ : Finset (Fin 2)) := Finset.notMem_empty i
  attest_step
  rfl

private theorem eval_fatt_step_tickAttest (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (κ : ℕ) (keys : AttestKeys) (s : AttestState)
    (stmt : QuoteStatement) (hp : s.pendingAttest = some stmt) (hvt : s.verifyTable = []) :
    fattHonestStep S H κ (.inr (.inr .tickAttest)) (keys, s) =
      (attestSign S H keys.hk keys.sk stmt).eval.bind fun sig =>
        PMF.pure (.inr .ack, (keys,
          { s with pendingAttest := none, quoteOut := some sig,
                   quoteLog := (stmt, sig) :: s.quoteLog })) := by
  unfold fattHonestStep
  attest_step
  simp only [AttestState.acceptsQuote, hvt, lookupAttestVerify]
  rfl

private theorem eval_fatt_step_tickVerify (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (κ : ℕ) (keys : AttestKeys) (s : AttestState)
    (stmt : QuoteStatement) (quote : List Bool)
    (hp : s.pendingVerify = some (stmt, quote)) (hm : (stmt, quote) ∈ s.quoteLog) :
    fattHonestStep S H κ (.inr (.inr .tickVerify)) (keys, s) =
      PMF.pure (.inr .ack, (keys, { s with pendingVerify := none, verifyOut := some true })) := by
  unfold fattHonestStep
  have hq : hasQuotedPair s.quoteLog stmt quote = true := hasQuotedPair_iff.2 hm
  attest_step
  simp only [AttestState.verdict, hq, ↓reduceIte]
  rfl

/-- Ideal-world honest-execution completeness of `(fatt, attestSim S H)`. -/
theorem eval_exec_fatt_honest_complete (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (κ : ℕ) (z : List Bool) :
    (exec fatt.toProtocol (attestSim S H) ∅ attestHonestEnv κ z).eval = PMF.pure true := by
  rw [exec, SSP.eval_run_eq_runWith]
  have hinit : (execMachine fatt.toProtocol (attestSim S H) κ ∅).init.eval =
      (attestKeyGen S κ).eval.bind fun keys =>
        PMF.pure ((keys, { hostCorrupt := decide ((0 : Fin 2) ∈ (∅ : Finset (Fin 2))) }) :
          (execMachine fatt.toProtocol (attestSim S H) κ ∅).State) := by
    attest_step
  rw [hinit]
  uc_norm
  refine (PMF.bind_congr_on_support _ _ _ fun keys _ => ?_).trans (PMF.bind_const _ _)
  change (ProbOracleComp.runWith (fattHonestStep S H κ)
    (attestHonestEnv κ z) (keys, { hostCorrupt := false })).map Prod.fst = PMF.pure true
  simp only [attestHonestEnv, queryParty, queryAdv, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, eval_fatt_step_party, fattOnInput, fattOnInputWith,
    AttestSlots.onInput_zero, AttestSlots.onHost, AttestSlots.getEnclave, AttestSlots.setEnclave,
    upsertAssoc, List.lookup, Option.isNone, BEq.rfl, PMF.pure_bind, ↓reduceIte]
  rw [eval_fatt_step_tickAttest S H κ keys _ _ rfl rfl]
  simp only [PMF.bind_bind, PMF.pure_bind, PMF.map_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun sig _ => ?_).trans (PMF.bind_const _ _)
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, eval_fatt_step_party,
    fattOnInput, fattOnInputWith, AttestSlots.onInput_zero, AttestSlots.onInput_one,
    AttestSlots.onHost, AttestSlots.onVerifier, Option.isNone, Option.map_some, PMF.pure_bind,
    ↓reduceIte]
  rw [eval_fatt_step_tickVerify S H κ keys _ _ sig rfl (List.mem_cons_self ..)]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    eval_fatt_step_party, fattOnInput, fattOnInputWith, AttestSlots.onInput_zero,
    AttestSlots.onInput_one, AttestSlots.onHost, AttestSlots.onVerifier, AttestSlots.getEnclave,
    AttestSlots.setEnclave, upsertAssoc, List.lookup, Option.map_some, BEq.rfl, PMF.pure_bind,
    PMF.pure_map, List.contains_cons, Bool.true_or, Bool.not_true, Bool.false_or, Bool.and_self,
    ↓reduceIte]

/-- **Honest-host (`0 ∉ C`) verification dichotomy:** ideal `fatt` verification agrees with real
`attestVerify S H hk pk stmt quote` unless `(stmt, quote)` is a quote forgery, which exhaustively
yields either a fresh `S`-signature forgery on `quoteMsg H hk stmt` or an `H hk` collision on
`encEnclaveIdProg`. -/
theorem piAttest_honest_verdict_eq_or_forge (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) {pk hk : List Bool} {s : AttestState}
    (hlogged : ∀ st sg, (st, sg) ∈ s.quoteLog → attestVerify S H hk pk st sg = true)
    (htable : ∀ ok st sg, (ok, st, sg) ∈ s.verifyTable → ok = attestVerify S H hk pk st sg)
    (stmt : QuoteStatement) (quote : List Bool) :
    (s.verdict stmt quote (attestVerify S H hk pk stmt quote)).1 =
      attestVerify S H hk pk stmt quote ∨
    (attestVerify S H hk pk stmt quote = true ∧ (∀ q', (stmt, q') ∉ s.quoteLog) ∧
      ((∀ st q', (st, q') ∈ s.quoteLog → quoteMsg H hk st ≠ quoteMsg H hk stmt) ∨
        ∃ st q', (st, q') ∈ s.quoteLog ∧
          encEnclaveIdProg (stmt.eid, stmt.prog) ≠ encEnclaveIdProg (st.eid, st.prog) ∧
          H hk (encEnclaveIdProg (stmt.eid, stmt.prog)) =
            H hk (encEnclaveIdProg (st.eid, st.prog)))) := by
  rcases s.verdict_spec stmt quote (attestVerify S H hk pk stmt quote) with
    ⟨hm, he⟩ | ⟨-, hno, he⟩ | ⟨-, -, ⟨b, hl, he⟩ | ⟨-, he⟩⟩
  · rw [he]
    exact Or.inl (hlogged stmt quote hm).symm
  · rw [he]
    cases hv : attestVerify S H hk pk stmt quote
    · exact Or.inl rfl
    · right
      refine ⟨rfl, hno, ?_⟩
      by_cases hcoll : ∃ st q', (st, q') ∈ s.quoteLog ∧ quoteMsg H hk st = quoteMsg H hk stmt
      · right
        obtain ⟨st, q', hmem, hqeq⟩ := hcoll
        have hneStmt : stmt ≠ st := fun h => hno q' (h ▸ hmem)
        obtain ⟨hneEnc, hmeas⟩ := quoteMsg_collision_of_ne H hneStmt hqeq.symm
        exact ⟨st, q', hmem, hneEnc, hmeas⟩
      · left
        push Not at hcoll
        exact hcoll
  · rw [he]
    exact Or.inl (htable b stmt quote (mem_of_lookupAttestVerify hl))
  · rw [he]
    exact Or.inl rfl

/-! ### Checked state-rollback attack witness (`adv = 1` vs `adv = 0`) -/

/-- Finite operation set for the sealed-storage rollback oracle. -/
inductive StorageOp : Type
  | install
  | sealState
  | unsealState
  deriving DecidableEq, Repr

instance : FinEnum StorageOp :=
  FinEnum.ofList [.install, .sealState, .unsealState] (by rintro (_ | _ | _) <;> decide)

/-- Stateful sealed-storage oracle exposing party `0`'s `install`, `sealState`, and `unsealState`
transitions of `fattOnInputWith checkEpoch`. -/
@[expose] def storageOracle (checkEpoch : Bool) (req : StorageOp × List Bool) :
    StateT AttestState ProbComp (List Bool) := fun s =>
  let inp : AttestInput := match req.1 with
    | .install =>
      let (eid, prog) := (Decoder.bits.pair Decoder.bits).decode req.2
      .install eid prog
    | .sealState =>
      let (eid, payload) := (Decoder.bits.pair Decoder.bits).decode req.2
      .sealState eid payload
    | .unsealState =>
      let (eid, blob) := (Decoder.bits.pair decSealedBlob).decode req.2
      .unsealState eid blob
  let (out, s') := fattOnInputWith checkEpoch 0 inp s
  let reply := match out with
    | some (.installed ok) => encBool ok
    | some (.sealed blob?) => encSilentOption encSealedBlob blob?
    | some (.unsealed payload?) => encSilentOption encBits payload?
    | _ => []
  pure (reply, s')

/-- Adaptive sealed-storage rollback adversary outputting a candidate `(eid, blob)`. -/
abbrev RollbackAdversary :=
  ℕ → List Bool → FunctionOracleComp StorageOp (List Bool × SealedBlob)

/-- Sealed-storage state-rollback experiment (`checkEpoch = true` for `fatt`, `false` for
`fattNoCounter`): wins iff `unsealState eid blob` accepts a payload strictly different from the
enclave's current sealed payload. -/
@[expose] def rollbackGame (checkEpoch : Bool) (adversary : RollbackAdversary) (n : ℕ) :
    ProbComp Bool := do
  let ((eid, blob), finalState) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (storageOracle checkEpoch))
      (adversary n [])).run { hostCorrupt := false }
  return match finalState.getEnclave eid with
    | none => false
    | some rec =>
      match rec.sealed with
      | none => false
      | some currentPayload =>
        match (fattOnInputWith checkEpoch 0 (.unsealState eid blob) finalState).1 with
        | some (.unsealed (some rolledBack)) => rolledBack != currentPayload
        | _ => false

/-- Explicit 4-step rollback adversary: (1) installs enclave `[]`, (2) seals `s₀ = [false]`
obtaining `b₀`, (3) seals `s₁ = [true] ≠ s₀`, (4) replays `b₀` into `unsealState` and outputs
`([], b₀)`. -/
def rollbackAdversary : RollbackAdversary := fun _ _ => do
  let _ ← List.take 0 <$>
    ProbOracleComp.query (StorageOp.install, encProd encBits encBits ([], []))
  let rawB0 ← List.take 32 <$>
    ProbOracleComp.query (StorageOp.sealState, encProd encBits encBits ([], [false]))
  let b0 := ((Decoder.option decSealedBlob).decode rawB0).getD
    { eid := [], prog := [], epoch := 0, payload := [] }
  let _ ← List.take 0 <$>
    ProbOracleComp.query (StorageOp.sealState, encProd encBits encBits ([], [true]))
  let _ ← List.take 0 <$>
    ProbOracleComp.query (StorageOp.unsealState, encProd encBits encSealedBlob ([], b0))
  return ([], b0)

/-- `rollbackAdversary` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_rollbackAdversary : IsOraclePPT encRollbackOutput rollbackAdversary := by
  realize_ppt [rollbackAdversary]

/-- On `fattNoCounter` (`checkEpoch = false`), `rollbackGame false rollbackAdversary n` evaluates
to `PMF.pure true`. -/
theorem eval_rollbackGame_noCounter (n : ℕ) :
    ProbComp.eval (rollbackGame false rollbackAdversary n) = PMF.pure true := by
  simp only [rollbackGame, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbOracleComp.eval_run_interpret]
  simp only [rollbackAdversary, OracleComp.interpret_bind, OracleComp.interpret_map,
    ProbOracleComp.interpret_query, OracleComp.interpret_pure, StateT.run_bind, StateT.run_map,
    StateT.run_pure]
  simp only [StateT.run, storageOracle, (Decoder.bits.pair Decoder.bits).decode_enc]
  simp only [fattOnInputWith, AttestSlots.onInput_zero, AttestSlots.onHost, AttestSlots.getEnclave,
    AttestSlots.setEnclave, upsertAssoc, List.lookup, BEq.rfl, ↓reduceIte, pmf_norm]
  have htake : List.take 32 (encSilentOption encSealedBlob
      (some { eid := [], prog := [], epoch := 1, payload := [false] })) =
      encSilentOption encSealedBlob
        (some { eid := [], prog := [], epoch := 1, payload := [false] }) :=
    List.take_of_length_le (by simp [encSilentOption, encSealedBlob_apply, delimit, encNat])
  rw [htake, (Decoder.option decSealedBlob).decode_enc]
  simp only [Option.getD_some, (Decoder.bits.pair decSealedBlob).decode_enc, pmf_norm,
    List.lookup, List.contains_cons, Nat.zero_add, BEq.rfl, Bool.not_false, Bool.true_or,
    Bool.or_true, Bool.and_self, ↓reduceIte]
  rfl

/-- **Exact rollback advantage `1` without monotonic counter binding.** -/
theorem succProbability_rollbackGame_noCounter (n : ℕ) :
    Game.succProbability (ProbComp.eval (rollbackGame false rollbackAdversary n)) = 1 := by
  simp [eval_rollbackGame_noCounter, Game.succProbability]

/-- Non-monotonic sealed storage (`fattNoCounter`) is NOT rollback-secure against oracle-PPT
adversaries. -/
theorem not_rollbackSecure_noCounter :
    ¬ Game.Indistinguishable
        (fun A n => ProbComp.eval (rollbackGame false A n))
        (fun _ _ => PMF.pure false) (IsOraclePPT encRollbackOutput) := by
  intro hsec
  exact not_negligible_const one_ne_zero
    ((hsec rollbackAdversary isOraclePPT_rollbackAdversary).congr fun n => by
      simp [succProbability_rollbackGame_noCounter])

private theorem storageOracle_preserves_inv (checkEpoch : Bool) (req : StorageOp × List Bool)
    (s : AttestState) (hinv : s.Inv) :
    ∀ res ∈ (ProbComp.eval (storageOracle checkEpoch req s)).support, res.2.Inv := by
  intro res hmem
  simp only [storageOracle, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
  rw [hmem]
  exact hinv.onInputWith checkEpoch 0 _

/-- **Unconditional rollback failure on `fatt` (`checkEpoch = true`):** every adversary (even
unbounded) has `rollbackGame true adversary n` identically `PMF.pure false`. -/
theorem eval_rollbackGame_fatt (adversary : RollbackAdversary) (n : ℕ) :
    ProbComp.eval (rollbackGame true adversary n) = PMF.pure false := by
  simp only [rollbackGame, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbOracleComp.eval_run_interpret]
  refine (PMF.bind_congr_on_support _ _ _ fun ⟨⟨eid, blob⟩, finalState⟩ hsupp => ?_).trans
    (PMF.bind_const _ _)
  dsimp only
  have hinv : finalState.Inv := ProbOracleComp.run_interpret_invariant
    (fun req s => ProbComp.eval (storageOracle true req s)) AttestState.Inv
    (fun req s hs a s' hm => storageOracle_preserves_inv true req s hs (a, s') hm)
    (adversary n []) { hostCorrupt := false } (AttestState.inv_init false)
    (eid, blob) finalState hsupp
  split
  · rfl
  · rename_i rec hget
    split
    · rfl
    · rename_i cur hseal
      split
      · rename_i p hun
        obtain ⟨r', hr', hcur⟩ := unseal_fatt_eq_current hinv hun
        obtain rfl := Option.some.inj (hget.symm.trans hr')
        obtain rfl := Option.some.inj (hseal.symm.trans hcur)
        simp
      · rfl

/-- **Exact rollback advantage `0` on monotonic-counter-bound `fatt`.** -/
theorem succProbability_rollbackGame_fatt (adversary : RollbackAdversary) (n : ℕ) :
    Game.succProbability (ProbComp.eval (rollbackGame true adversary n)) = 0 := by
  simp [eval_rollbackGame_fatt, Game.succProbability]

/-- Unconditional rollback resistance of monotonic-counter-bound `fatt`. -/
theorem rollbackSecure_fatt :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (rollbackGame true A n))
      (fun _ _ => PMF.pure false) (fun _ => True) := by
  intro adversary _
  have h0 : (fun n => Game.advantage (ProbComp.eval (rollbackGame true adversary n))
      (PMF.pure false)) = fun _ => 0 := funext fun n => by
    simp [succProbability_rollbackGame_fatt]
  rw [h0]
  exact negligible_zero

/-- Explicit UC environment executing the 4-step rollback attack directly on party `0` of
`fattWith checkEpoch` without invoking the adversary port. -/
def rollbackEnv {AdvQ AdvR : Type} :
    Environment 2 AttestInput AttestOutput AdvQ AdvR := fun _ _ => do
  let _ ← queryParty (0 : Fin 2) (.install [] [])
  let r0 ← queryParty (0 : Fin 2) (.sealState [] [false])
  match r0 with
  | some (.sealed (some b0)) =>
    let _ ← queryParty (0 : Fin 2) (.sealState [] [true])
    let rUnseal ← queryParty (0 : Fin 2) (.unsealState [] b0)
    return rUnseal == some (.unsealed (some [false]))
  | _ => return false

private noncomputable def fattRollbackStep (checkEpoch : Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR AdvQ AdvR) (κ : ℕ)
    (q : (Fin 2 × AttestInput) ⊕ AdvQ) (st : (A κ ∅).State × AttestState) :
    PMF (execSpec 2 AttestInput AttestOutput AdvQ AdvR q × ((A κ ∅).State × AttestState)) :=
  Machine.closeEval (((execMachine (fattWith checkEpoch).toProtocol A κ ∅).handle q).run st)

private theorem eval_fattRollbackStep_party (checkEpoch : Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR AdvQ AdvR) (κ : ℕ)
    (i : Fin 2) (x : AttestInput) (a : (A κ ∅).State) (s : AttestState) :
    fattRollbackStep checkEpoch A κ (.inl (i, x)) (a, s) =
      PMF.pure ((fattOnInputWith checkEpoch i x s).1,
        (a, (fattOnInputWith checkEpoch i x s).2)) := by
  unfold fattRollbackStep
  have hi : i ∉ (∅ : Finset (Fin 2)) := Finset.notMem_empty i
  attest_step
  rfl

/-- For every adversary `A`, `rollbackEnv` evaluates to `PMF.pure (!checkEpoch)` against
`fattWith checkEpoch` (so `PMF.pure true` on `fattNoCounter` and `PMF.pure false` on `fatt`,
independent of `A`). -/
theorem eval_exec_fattWith_rollbackEnv (checkEpoch : Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (fattWith checkEpoch).toProtocol A ∅ rollbackEnv κ z).eval = PMF.pure (!checkEpoch) := by
  rw [exec, SSP.eval_run_eq_runWith]
  have hinit : (execMachine (fattWith checkEpoch).toProtocol A κ ∅).init.eval =
      (A κ ∅).init.eval.bind fun a =>
        PMF.pure ((a, { hostCorrupt := decide ((0 : Fin 2) ∈ (∅ : Finset (Fin 2))) }) :
          (execMachine (fattWith checkEpoch).toProtocol A κ ∅).State) := by
    attest_step
  rw [hinit]
  uc_norm
  refine (PMF.bind_congr_on_support _ _ _ fun a _ => ?_).trans (PMF.bind_const _ _)
  change (ProbOracleComp.runWith (fattRollbackStep checkEpoch A κ)
    (rollbackEnv κ z) (a, { hostCorrupt := false })).map Prod.fst = PMF.pure (!checkEpoch)
  simp only [rollbackEnv, queryParty, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, eval_fattRollbackStep_party, fattOnInputWith,
    AttestSlots.onInput_zero, AttestSlots.onHost, AttestSlots.getEnclave, AttestSlots.setEnclave,
    upsertAssoc, List.lookup, BEq.rfl, PMF.pure_bind, PMF.pure_map, ↓reduceIte]
  cases checkEpoch
  · simp only [List.contains_cons, BEq.rfl, Bool.not_false, Bool.true_or, Bool.or_true,
      Bool.and_self, ↓reduceIte]
  · have hne : (some (.unsealed none) : Option AttestOutput) ≠ some (.unsealed (some [false])) :=
      fun h => by cases h
    simp only [Bool.not_true, Bool.false_or, Nat.reduceAdd, Nat.reduceBEq, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hne]

/-- **Universal-simulator UC execution rollback separation:** `rollbackEnv` distinguishes
`fattNoCounter` from `fatt` with exact advantage `1` for every adversary `A` and every simulator
`S`. -/
theorem advantage_fattNoCounter_fatt_rollbackEnv {AdvQ AdvR : Type}
    (A S : ExecAdversary 2 AttestInput AttestOutput AttestBackQ AttestBackR AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    UC.advantage fattNoCounter.toProtocol fatt.toProtocol A S ∅ rollbackEnv κ z = 1 := by
  rw [UC.advantage, eval_exec_fattWith_rollbackEnv false A κ z,
    eval_exec_fattWith_rollbackEnv true S κ z]
  simp [Game.advantage, Game.succProbability]

/-! ### Executable collision-extraction and CRHF-necessity witnesses -/

/-- `quoteCollisionOf` extracts a genuine collision for a constant hash function on a colliding
quote log. -/
private example :
    let constHash : List Bool → List Bool → List Bool := fun _ _ => []
    let stmt0 : QuoteStatement := { eid := [false], prog := [], inp := [], out := [] }
    let stmt1 : QuoteStatement := { eid := [true], prog := [], inp := [], out := [] }
    let pair := quoteCollisionOf constHash [] ((stmt1, []), [encQuoteStatement stmt0])
    isCollision constHash (fun _ _ => true) 0 [] pair.1 pair.2 = true := by
  decide

/-- Concrete CRHF-necessity and `WordSignatureScheme` non-vacuity witness: the constant hash
breaks `quoteForgeGame` against an explicit echo `WordSignatureScheme` (and every `S`). -/
private example :
    let echoSig : WordSignatureScheme :=
      { keyGen := fun _ => pure ([], [])
        sign := fun _ msg => pure msg
        verify := fun _ msg sig => msg == sig
        keyGen_ppt := by realize_ppt
        sign_ppt := by realize_ppt
        verify_polyTime := by realize_ppt
        verify_sign := fun _ _ _ _ _ _ hsig => by
          simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig
          subst hsig
          simp }
    let constHash : List Bool → List Bool → List Bool := fun _ _ => []
    ¬ Game.Indistinguishable
        (fun adversary n => ProbComp.eval (quoteForgeGame echoSig constHash adversary n))
        (fun _ _ => PMF.pure false) (IsOraclePPT encQuoteForgery) := by
  intro echoSig constHash
  have hH : ComputableInPolyTime (fun p : List Bool × List Bool => constHash p.1 p.2)
      (encProd encBits encBits) encBits := by
    realize_ppt [constHash]
  exact not_indistinguishable_quoteForgeGame_of_collision echoSig hH
    (eid₀ := [false]) (prog₀ := []) (eid₁ := [true]) (prog₁ := [])
    (by decide) (fun _ => rfl)

end Cslib.Crypto.Protocols.UC.Attestation
