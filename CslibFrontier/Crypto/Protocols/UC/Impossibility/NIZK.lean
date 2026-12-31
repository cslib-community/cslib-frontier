/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.NIZK
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Crypto.Protocols.UC.Functionality.NIZKConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Plain-Model Impossibility Trade-Off for UC NIZK (`fnizk`)

This module formalizes an original concrete quantitative trade-off and asymptotic impossibility
corollary for plain-model one-message non-interactive zero-knowledge schemes (`PlainNIZKScheme`)
targeting the two-party specialization (`n = 1`, prover `0`, verifier `1`) of the ideal
concurrent prover-anonymous NIZK functionality `fnizk`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/NIZK.lean`).

## Mathematical structure and model caveats

Unlike Canetti-Fischlin bit commitment (`fcom`), where hiding and binding both hold against
computationally unbounded simulators, the unbounded-computation call-bounded UC model
(`Realizes` / `PolyBounded`) does **not** refute plain-model NIZK: an unbounded simulator can
decide language membership and find bounded witnesses on true statements. On any false statement
(`forall w, w.length <= witBound kappa -> R kappa stmt w = false`), however, `fnizk` never
accepts (`PMF.pure false`) for **any** simulator `S_0`, even unbounded, because `NIZKState.Inv`
requires a bounded witness whenever `(stmt, proof)` was not delivered via honest `prove`
(`eval_exec_fnizk_corruptProverEnv_eq_pure_false`).

Accordingly, for any plain-model 1-message scheme `scheme` and any pair of distributions `(D_yes,
D_no)` where `D_yes kappa` is supported on valid `(stmt, wit)` pairs and `D_no kappa` is supported
on false statements:

1. **Corrupted verifier (`C = {1}`, `corruptVerifierEnv`):** honest prover `0` submits
   `prove stmt wit` on `(stmt, wit) <- D_yes kappa`, the environment reads the proof via
   `readProof`, checks `stmt.length <= stmtBound kappa` and `proof.length <= proofBound kappa`,
   and runs `scheme.verify kappa stmt proof`. In the real world with `dummyAdversary`, acceptance
   equals `scheme.acceptProbOn stmtBound proofBound (D_yes kappa)`. In the ideal world with
   simulator `S_1`, `fnizk` discards `wit` before `S_1` runs, so acceptance equals
   `simAcceptGame ... S_1 (Prod.fst <$> D_yes) kappa` (error `eps_1`).
2. **Decision gap (`simAcceptGame`):** comparing `simAcceptGame ... S_1` on `Prod.fst <$> D_yes`
   against `D_no` yields the language-distinguishing term `eps_lang`.
3. **Corrupted prover (`C = {0}`, `corruptProverEnv`):** the environment samples
   `stmt <- D_no kappa`, runs `S_1`'s extracted single-activation prover `simProve ... S_1 kappa
   stmt`, submits `verify stmt proof` to honest verifier `1`, triggers `deliverVerify`, and polls
   `pollVerify h`. In the real world with `dummyAdversary`, acceptance equals
   `simAcceptGame ... S_1 D_no kappa`. In the ideal world with **any** simulator `S_0`, the
   output distribution is identically `PMF.pure false` (error `eps_0`).

Combining (1)-(3) via the triangle inequality yields
`acceptProbOn <= eps_1 + eps_lang + eps_0` (`acceptProbOn_le_add_advantages`), its
`Game.IndistinguishableWithin` specialization (`acceptProbOn_le_of_indistinguishableWithin`), and
an asymptotic impossibility corollary for `Computational.EmulatesOn` under a hard-decision
hypothesis on `simAcceptGame` (`not_emulatesOn_fnizk_of_hardDecision`).

Scope caveats:
- `PlainNIZKScheme` models a single non-interactive proof message (no CRS, no random oracle, no
  interaction between prover and verifier) and a single prove/verify slot per party.
- The simulator family `S kappa C` is fixed before the environment is chosen (it receives only the
  static corruption set `C`); environment-dependent simulators are not covered.
- `PolyBounded` and `OracleComp.IsQueryBounded` count oracle and private-coin calls only, with
  unbounded local computation.
- In `not_emulatesOn_fnizk_of_hardDecision`, the premise `hhard` states directly that
  `simAcceptGame` has negligible advantage between `Prod.fst <$> D_yes` and `D_no` for every
  `t`-eligible simulator `S_1`; deriving `hhard` from standalone language indistinguishability
  against `IsPPTOn (encProd encUnary encBits) encBool` additionally requires certifying strict-PPT
  execution and a reply cap for `simProve` on both `D_yes` and `D_no`.
- `unboundedDecideScheme_separates_lang` shows why `eps_lang` is indispensable: for every relation
  `R`, valid `D_yes`, and false `D_no` (with `0 <= proofBound kappa`), a 0-call scheme with a
  0-call `S_1` and a 2-call unbounded `S_0` achieves `acceptProbOn = 1`, `eps_1 = 0`, `eps_0 = 0`,
  and `eps_lang = 1` (exact equality `1 = 0 + 1 + 0`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.PlainNIZKNetQ`, `PlainNIZKNetR`, `PlainProverState`,
  `PlainVerifierState`, `PlainNIZKSim`, `PlainNIZKScheme`: plain-model 1-message NIZK interface
  and UC protocol compilation `PlainNIZKScheme.toProtocol`.
* `Cslib.Crypto.Protocols.UC.IsValidYesDist`, `IsFalseNoDist`: support predicates on yes/no
  statement distributions.
* `Cslib.Crypto.Protocols.UC.fnizkPendingProveState`, `simProve`, `simAcceptDist`,
  `simAcceptGame`: simulator-extracted single-activation prover and decision distinguisher.
* `Cslib.Crypto.Protocols.UC.honestNIZKEnv`, `corruptVerifierEnv`, `corruptProverEnv`:
  completeness, corrupted-verifier (`C = {1}`), and corrupted-prover (`C = {0}`) environments.
* `Cslib.Crypto.Protocols.UC.unboundedDecideScheme`, `constProofSim`, `noneProofSim`,
  `unboundedDecideSim`, `alwaysAcceptScheme`: explicit separation and tightness witnesses.

## Main results

* `Cslib.Crypto.Protocols.UC.PlainNIZKScheme.toProtocol_polyBounded`: call budget `pP + pV`.
* `Cslib.Crypto.Protocols.UC.eval_exec_honestNIZKEnv`,
  `eval_exec_real_corruptVerifierEnv`, `exec_fnizk_corruptVerifierEnv_eq`,
  `exec_real_corruptProverEnv_eq`, `eval_exec_fnizk_corruptProverEnv_eq_pure_false`:
  exact execution identities and unconditional ideal soundness on false statements.
* `Cslib.Crypto.Protocols.UC.isQueryBounded_simProve`, `isQueryBounded_simAcceptDist`,
  `isQueryBounded_corruptVerifierEnv`, `isExtQueryBounded_corruptVerifierEnv`,
  `corruptVerifierEnv_polyBounded`, `isQueryBounded_corruptProverEnv`,
  `isExtQueryBounded_corruptProverEnv`, `corruptProverEnv_polyBounded`: total and external call
  budgets.
* `Cslib.Crypto.Protocols.UC.acceptProbOn_le_add_advantages`: concrete quantitative trade-off
  `acceptProbOn <= adv_1 + adv_lang + adv_0`.
* `Cslib.Crypto.Protocols.UC.acceptProbOn_le_of_indistinguishableWithin`: concrete
  `Game.IndistinguishableWithin` lower bound.
* `Cslib.Crypto.Protocols.UC.not_emulatesOn_fnizk_of_hardDecision`: asymptotic impossibility
  corollary for `Computational.EmulatesOn` under `hhard` and non-negligible completeness.
* `Cslib.Crypto.Protocols.UC.unboundedDecideScheme_separates_lang`: exact `1 = 0 + 1 + 0`
  separation proving necessity of `eps_lang` against unbounded simulators.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and static corruption.
* [R. Canetti and M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]:
  background for plain-model UC impossibility proofs.
* J. Groth, R. Ostrovsky, and A. Sahai, *Perfect Non-interactive Zero Knowledge for NP*,
  EUROCRYPT 2006 / J. ACM 59(3), 2012: multi-instance ideal NIZK background.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped NNReal

/-! ### Plain-model 1-message NIZK schemes and UC protocol compilation -/

/-- Network queries for a two-party plain-model 1-message NIZK protocol: read the proof posted by
honest prover `0` (`readProof`), release it to prover `0`'s poll handle (`deliverProof`), or
trigger honest verifier `1` to evaluate its pending verification (`deliverVerify`). -/
inductive PlainNIZKNetQ : Type
  | readProof
  | deliverProof
  | deliverVerify
  deriving DecidableEq, Repr

/-- Network replies for a two-party plain-model 1-message NIZK protocol. -/
inductive PlainNIZKNetR : Type
  | proofMsg (pf : Option (List Bool))
  | ack
  deriving DecidableEq, Repr

/-- Local state of honest prover `0` in a single-slot plain-model NIZK protocol. -/
inductive PlainProverState : Type
  | idle
  | proved (stmt proof : List Bool)
  | delivered (stmt proof : List Bool)
  deriving DecidableEq, Repr

/-- Local state of honest verifier `1` in a single-slot plain-model NIZK protocol. -/
inductive PlainVerifierState : Type
  | idle
  | pending (stmt proof : List Bool)
  | settled (ok : Bool)
  deriving DecidableEq, Repr

/-- Dummy-adversary simulator facing two-party `fnizk` and presenting the `PlainNIZKNetQ` /
`PlainNIZKNetR` control interface. -/
abbrev PlainNIZKSim : Type 1 :=
  ExecAdversary 2 NIZKInput NIZKOutput NIZKBackQ NIZKBackR
    (RoutedNetQ 2 NIZKInput PlainNIZKNetQ) (RoutedNetR NIZKOutput PlainNIZKNetR)

/-- A plain-model one-message NIZK scheme over binary words (`stmt`, `wit`, `proof : List Bool`).
There is no CRS or shared secret state between prover and verifier. -/
structure PlainNIZKScheme : Type where
  /-- Proving algorithm taking `(secParam, stmt, wit)` and returning a proof word. -/
  prove : ℕ → List Bool → List Bool → ProbComp (List Bool)
  /-- Verification algorithm taking `(secParam, stmt, proof)` and returning a Boolean verdict. -/
  verify : ℕ → List Bool → List Bool → ProbComp Bool

namespace PlainNIZKScheme

/-- Polynomial call budgets `pP` and `pV` for `scheme.prove` and `scheme.verify`. -/
structure IsPolyBounded (scheme : PlainNIZKScheme) (pP pV : Polynomial ℕ) : Prop where
  /-- Every proving invocation at security parameter `kappa` makes at most `pP.eval kappa` calls. -/
  prove : ∀ κ stmt wit, (scheme.prove κ stmt wit).IsQueryBounded (pP.eval κ)
  /-- Every verification at security parameter `kappa` makes at most `pV.eval kappa` calls. -/
  verify : ∀ κ stmt proof, (scheme.verify κ stmt proof).IsQueryBounded (pV.eval κ)

/-- Standalone completeness game on a `(stmt, wit)` distribution `D_yes`, checking the same
`stmtBound` and `proofBound` length guards enforced by `fnizk`. -/
@[expose] noncomputable def acceptGameOn (scheme : PlainNIZKScheme)
    (stmtBound proofBound : ℕ → ℕ)
    (D_yes : ℕ → ProbComp (List Bool × List Bool)) (κ : ℕ) : ProbComp Bool := do
  let (stmt, wit) ← D_yes κ
  let π ← scheme.prove κ stmt wit
  if decide (stmt.length ≤ stmtBound κ) && decide (π.length ≤ proofBound κ) then
    scheme.verify κ stmt π
  else
    return false

/-- Completeness probability of `scheme` on `D_yes` under `stmtBound` and `proofBound`. -/
@[expose] noncomputable def acceptProbOn (scheme : PlainNIZKScheme)
    (stmtBound proofBound : ℕ → ℕ)
    (D_yes : ℕ → ProbComp (List Bool × List Bool)) (κ : ℕ) : ℝ≥0 :=
  Game.succProbability (scheme.acceptGameOn stmtBound proofBound D_yes κ).eval

/-- Pure party-port step for honest prover `0` and honest verifier `1` in the single-slot plain
model, matching `fnizk` handle values (`proveHandle 0`, `verifyHandle 0`) and length guards. -/
@[expose] def handleParty (scheme : PlainNIZKScheme)
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : NIZKInput)
    (s : PlainProverState × PlainVerifierState) :
    ProbComp (Option NIZKOutput × (PlainProverState × PlainVerifierState)) :=
  if i = 0 then
    if (0 : Fin 2) ∈ C then pure (none, s)
    else match x, s.1 with
      | .prove stmt wit, .idle =>
        if decide (stmt.length ≤ stmtBound κ) &&
            decide (wit.length ≤ witBound κ) && R κ stmt wit then do
          let π ← scheme.prove κ stmt wit
          return (some (.proveHandle 0), (.proved stmt π, s.2))
        else pure (none, s)
      | .pollProof 0, .delivered _ π => pure (some (.proof π), s)
      | _, _ => pure (none, s)
  else
    if (1 : Fin 2) ∈ C then pure (none, s)
    else match x, s.2 with
      | .verify stmt pf, .idle =>
        if decide (stmt.length ≤ stmtBound κ) && decide (pf.length ≤ proofBound κ) then
          pure (some (.verifyHandle 0), (s.1, .pending stmt pf))
        else pure (none, s)
      | .pollVerify 0, .settled ok => pure (some (.verified ok), s)
      | _, _ => pure (none, s)

/-- Pure network-port step for the single-slot plain-model NIZK protocol. -/
@[expose] def handleNet (scheme : PlainNIZKScheme) (κ : ℕ) (q : PlainNIZKNetQ)
    (s : PlainProverState × PlainVerifierState) :
    ProbComp (PlainNIZKNetR × (PlainProverState × PlainVerifierState)) :=
  match q with
  | .readProof =>
    match s.1 with
    | .idle => pure (.proofMsg none, s)
    | .proved _ π => pure (.proofMsg (some π), s)
    | .delivered _ π => pure (.proofMsg (some π), s)
  | .deliverProof =>
    match s.1 with
    | .proved stmt π => pure (.ack, (.delivered stmt π, s.2))
    | _ => pure (.ack, s)
  | .deliverVerify =>
    match s.2 with
    | .pending stmt pf => do
      let ok ← scheme.verify κ stmt pf
      return (.ack, (s.1, .settled ok))
    | _ => pure (.ack, s)

/-- Compile a `PlainNIZKScheme` into a two-party plain-model UC `Protocol` matching `fnizk`'s
`NIZKInput` / `NIZKOutput` interface, length guards, and adversary-scheduled delayed delivery. -/
@[expose] def toProtocol (scheme : PlainNIZKScheme)
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ) :
    Protocol 2 NIZKInput NIZKOutput PlainNIZKNetQ PlainNIZKNetR := fun κ C => {
  State := PlainProverState × PlainVerifierState
  init := pure (.idle, .idle)
  handle q s :=
    match q with
    | .inl (i, x) => ProbOracleComp.sample (handleParty scheme R stmtBound witBound proofBound
        κ C i x s)
    | .inr nq => ProbOracleComp.sample (handleNet scheme κ nq s) }

/-- If `scheme` has polynomial call budgets `pP` and `pV`, then `scheme.toProtocol` has polynomial
call budget `pP + pV`. -/
theorem toProtocol_polyBounded {scheme : PlainNIZKScheme}
    {R : ℕ → List Bool → List Bool → Bool} {stmtBound witBound proofBound : ℕ → ℕ}
    {pP pV : Polynomial ℕ} (h : scheme.IsPolyBounded pP pV) :
    (scheme.toProtocol R stmtBound witBound proofBound).PolyBounded (pP + pV) := fun κ C => by
  rw [Polynomial.eval_add]
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q ⟨s₁, s₂⟩ => ?_⟩
  rcases q with ⟨i, x⟩ | nq
  · refine Machine.isQueryBounded_sample ?_
    dsimp only [handleParty]
    split_ifs
    · exact .pure _ _
    · cases x with
      | prove stmt wit =>
        cases s₁ with
        | idle =>
          dsimp only
          split_ifs
          · exact ((h.prove κ stmt wit).bind_pure).mono (Nat.le_add_right _ _)
          · exact .pure _ _
        | proved _ _ | delivered _ _ => exact .pure _ _
      | pollProof hIdx => cases s₁ <;> cases hIdx <;> exact .pure _ _
      | verify _ _ | pollVerify _ => exact .pure _ _
    · exact .pure _ _
    · cases x with
      | verify stmt pf =>
        cases s₂ with
        | idle =>
          dsimp only
          split_ifs <;> exact .pure _ _
        | pending _ _ | settled _ => exact .pure _ _
      | pollVerify hIdx => cases s₂ <;> cases hIdx <;> exact .pure _ _
      | prove _ _ | pollProof _ => exact .pure _ _
  · refine Machine.isQueryBounded_sample ?_
    cases nq with
    | readProof => cases s₁ <;> exact .pure _ _
    | deliverProof => cases s₁ <;> exact .pure _ _
    | deliverVerify =>
      cases s₂ with
      | pending stmt pf => exact ((h.verify κ stmt pf).bind_pure).mono (Nat.le_add_left _ _)
      | idle | settled _ => exact .pure _ _

end PlainNIZKScheme

/-! ### Statement distributions and simulator-extracted prover -/

/-- Support predicate: every `(stmt, wit)` drawn from `D_yes kappa` satisfies the `stmtBound`,
`witBound`, and relation `R` checks of `fnizk`. -/
@[expose] def IsValidYesDist (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound : ℕ → ℕ)
    (D_yes : ℕ → ProbComp (List Bool × List Bool)) (κ : ℕ) : Prop :=
  ∀ p ∈ (D_yes κ).eval.support,
    p.1.length ≤ stmtBound κ ∧ p.2.length ≤ witBound κ ∧ R κ p.1 p.2 = true

/-- Support predicate: every `stmt` drawn from `D_no kappa` has no witness of length at most
`witBound kappa` satisfying `R kappa stmt w = true`. -/
@[expose] def IsFalseNoDist (R : ℕ → List Bool → List Bool → Bool)
    (witBound : ℕ → ℕ) (D_no : ℕ → ProbComp (List Bool)) (κ : ℕ) : Prop :=
  ∀ stmt ∈ (D_no κ).eval.support, ∀ w, w.length ≤ witBound κ → R κ stmt w = false

/-- Ideal `fnizk` state immediately after honest prover `0` submits a valid `.prove stmt wit`
request (witness discarded). -/
@[expose] def fnizkPendingProveState (κ : ℕ) (stmt : List Bool) : NIZKState 1 :=
  { secParam := κ, proveEntries := [{ owner := 0, phase := .pending stmt }] }

/-- Single-activation proof extraction from a corrupted-verifier simulator `S_1` (`C = {1}`):
initialize `S_1 kappa {1}` and run its `.inr .readProof` handler against `corruptRouter {1} fnizk`
in state `fnizkPendingProveState kappa stmt` (which never contains a witness). -/
@[expose] def simProve (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound proofBound : ℕ → ℕ) (S₁ : PlainNIZKSim)
    (κ : ℕ) (stmt : List Bool) : ProbComp (Option (List Bool)) := do
  let st₀ ← (S₁ κ {1}).init
  let ((r₁, _), _) ← Machine.closeProgram
    ((corruptRouter ({1} : Finset (Fin 2))
      ((fnizk 1 R stmtBound witBound proofBound).toProtocol κ {1})).runFrom
      (liftNet (((S₁ κ {1}).handle (.inr .readProof)).run st₀))
      (fnizkPendingProveState κ stmt))
  match r₁ with
  | .inr (.proofMsg (some π)) => return some π
  | _ => return none

/-- If `S_1 kappa {1}` has per-activation call budget `tS`, then `simProve ... S_1 kappa stmt`
makes at most `2 * tS` total calls (`fnizk` makes `0` calls per activation). -/
theorem isQueryBounded_simProve {R : ℕ → List Bool → List Bool → Bool}
    {stmtBound witBound proofBound : ℕ → ℕ} {S₁ : PlainNIZKSim} {κ tS : ℕ}
    (hS : (S₁ κ {1}).IsBounded tS) (stmt : List Bool) :
    (simProve R stmtBound witBound proofBound S₁ κ stmt).IsQueryBounded (2 * tS) := by
  have hF : (corruptRouter ({1} : Finset (Fin 2))
      ((fnizk 1 R stmtBound witBound proofBound).toProtocol κ {1})).IsBounded 0 :=
    isBounded_routeCorrupt {1} (by
      simpa only [Polynomial.eval_zero] using fnizk_polyBounded 1 R stmtBound witBound proofBound
        κ {1})
  refine (hS.1.bind fun st₀ => ?_).mono (by rw [Nat.two_mul])
  have hrun := Machine.isQueryBounded_closeProgram
    (Machine.isQueryBounded_runFrom hF
      (Machine.isQueryBounded_liftRightProgram _ (hS.2 (.inr .readProof) st₀))
      (fnizkPendingProveState κ stmt))
  rw [Nat.zero_add, Nat.mul_one] at hrun
  refine (hrun.bind fun x => ?_).mono (Nat.add_zero _).le
  rcases x with ⟨⟨r₁, _⟩, _⟩
  rcases r₁ with _ | ⟨(_ | π) | _⟩ <;> exact .pure _ 0

/-- Decision distinguisher induced by `S_1` and `scheme.verify`: run `simProve` on `stmt`, check
`stmtBound` and `proofBound`, and verify the returned proof. -/
@[expose] def simAcceptDist (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound proofBound : ℕ → ℕ) (scheme : PlainNIZKScheme)
    (S₁ : PlainNIZKSim) (κ : ℕ) (stmt : List Bool) : ProbComp Bool := do
  let pf? ← simProve R stmtBound witBound proofBound S₁ κ stmt
  match pf? with
  | some π =>
    if decide (stmt.length ≤ stmtBound κ) && decide (π.length ≤ proofBound κ) then
      scheme.verify κ stmt π
    else
      return false
  | none => return false

/-- Call budget of `simAcceptDist`: at most `2 * tS + pV` total calls. -/
theorem isQueryBounded_simAcceptDist {R : ℕ → List Bool → List Bool → Bool}
    {stmtBound witBound proofBound : ℕ → ℕ} {scheme : PlainNIZKScheme}
    {S₁ : PlainNIZKSim} {κ tS pV : ℕ}
    (hS : (S₁ κ {1}).IsBounded tS)
    (hV : ∀ stmt pf, (scheme.verify κ stmt pf).IsQueryBounded pV) (stmt : List Bool) :
    (simAcceptDist R stmtBound witBound proofBound scheme S₁ κ stmt).IsQueryBounded
      (2 * tS + pV) := by
  refine (isQueryBounded_simProve hS stmt).bind fun pf? => ?_
  rcases pf? with _ | π
  · exact .pure _ _
  · dsimp only
    split_ifs
    · exact hV stmt π
    · exact .pure _ _

/-- Composed simulator-plus-verifier decision experiment on a statement distribution `D`. -/
@[expose] def simAcceptGame (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound proofBound : ℕ → ℕ) (scheme : PlainNIZKScheme)
    (S₁ : PlainNIZKSim) (D : ℕ → ProbComp (List Bool)) (κ : ℕ) : ProbComp Bool := do
  let stmt ← D κ
  simAcceptDist R stmtBound witBound proofBound scheme S₁ κ stmt

/-! ### Honest, corrupted-verifier (`C = {1}`), and corrupted-prover (`C = {0}`) environments -/

/-- Honest-execution environment (`C = empty`) checking completeness of `scheme.toProtocol` via
prover `0` and verifier `1` with delayed delivery. -/
@[expose] def honestNIZKEnv (D_yes : ℕ → ProbComp (List Bool × List Bool)) :
    Environment 2 NIZKInput NIZKOutput
      (RoutedNetQ 2 NIZKInput PlainNIZKNetQ)
      (RoutedNetR NIZKOutput PlainNIZKNetR) := fun κ _ => do
  let (stmt, wit) ← ProbOracleComp.sample (D_yes κ)
  let _ ← queryParty 0 (.prove stmt wit)
  let r₁ ← queryAdv (.inr .readProof)
  match r₁ with
  | .inr (.proofMsg (some _)) =>
    let _ ← queryAdv (.inr .deliverProof)
    let pOut ← queryParty 0 (.pollProof 0)
    match pOut with
    | some (.proof π') =>
      let hOut ← queryParty 1 (.verify stmt π')
      match hOut with
      | some (.verifyHandle h) =>
        let _ ← queryAdv (.inr .deliverVerify)
        let vOut ← queryParty 1 (.pollVerify h)
        return decide (vOut = some (.verified true))
      | _ => return false
    | _ => return false
  | _ => return false

/-- Corrupted-verifier environment (`C = {1}`): honest prover `0` proves `(stmt, wit)` drawn from
`D_yes kappa`, the environment reads the proof via `readProof`, checks `stmtBound` and
`proofBound`, and runs `scheme.verify` locally. -/
@[expose] def corruptVerifierEnv (stmtBound proofBound : ℕ → ℕ) (scheme : PlainNIZKScheme)
    (D_yes : ℕ → ProbComp (List Bool × List Bool)) :
    Environment 2 NIZKInput NIZKOutput
      (RoutedNetQ 2 NIZKInput PlainNIZKNetQ)
      (RoutedNetR NIZKOutput PlainNIZKNetR) := fun κ _ => do
  let (stmt, wit) ← ProbOracleComp.sample (D_yes κ)
  let _ ← queryParty 0 (.prove stmt wit)
  let r₁ ← queryAdv (.inr .readProof)
  match r₁ with
  | .inr (.proofMsg (some π)) =>
    if decide (stmt.length ≤ stmtBound κ) && decide (π.length ≤ proofBound κ) then
      ProbOracleComp.sample (scheme.verify κ stmt π)
    else
      return false
  | _ => return false

/-- Corrupted-prover environment (`C = {0}`): sample a false statement `stmt <- D_no kappa`, run
`S_1`'s single-activation prover `simProve`, submit `verify stmt pi` to honest verifier `1`,
trigger `deliverVerify`, and check whether verifier `1` accepts. -/
@[expose] def corruptProverEnv (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound proofBound : ℕ → ℕ) (S₁ : PlainNIZKSim)
    (D_no : ℕ → ProbComp (List Bool)) :
    Environment 2 NIZKInput NIZKOutput
      (RoutedNetQ 2 NIZKInput PlainNIZKNetQ)
      (RoutedNetR NIZKOutput PlainNIZKNetR) := fun κ _ => do
  let stmt ← ProbOracleComp.sample (D_no κ)
  let pf? ← ProbOracleComp.sample (simProve R stmtBound witBound proofBound S₁ κ stmt)
  match pf? with
  | some π =>
    let hOut ← queryParty 1 (.verify stmt π)
    match hOut with
    | some (.verifyHandle h) =>
      let _ ← queryAdv (.inr .deliverVerify)
      let vOut ← queryParty 1 (.pollVerify h)
      return decide (vOut = some (.verified true))
    | _ => return false
  | none => return false

/-- Total call budget (including private samples) of `corruptVerifierEnv`: `pDY + pV + 2`. -/
theorem isQueryBounded_corruptVerifierEnv {stmtBound proofBound : ℕ → ℕ}
    {scheme : PlainNIZKScheme} {D_yes : ℕ → ProbComp (List Bool × List Bool)}
    {κ pDY pV : ℕ} (hD : (D_yes κ).IsQueryBounded pDY)
    (hV : ∀ stmt pf, (scheme.verify κ stmt pf).IsQueryBounded pV) (z : List Bool) :
    OracleComp.IsQueryBounded (corruptVerifierEnv stmtBound proofBound scheme D_yes κ z)
      (pDY + pV + 2) := by
  simp only [corruptVerifierEnv]
  rw [show pDY + pV + 2 = pDY + (1 + (1 + pV)) by omega]
  refine (Machine.isQueryBounded_sample hD).bind fun ⟨stmt, _⟩ => ?_
  refine (OracleComp.IsCostBounded.query _).bind fun _ => ?_
  refine (OracleComp.IsCostBounded.query _).bind fun r₁ => ?_
  rcases r₁ with _ | ⟨(_ | π) | _⟩ <;> try exact .pure _ _
  dsimp only
  split_ifs
  · exact Machine.isQueryBounded_sample (hV stmt π)
  · exact .pure _ _

/-- External-query budget (charging `0` for private samples) of `corruptVerifierEnv`: `2`. -/
theorem isExtQueryBounded_corruptVerifierEnv (stmtBound proofBound : ℕ → ℕ)
    (scheme : PlainNIZKScheme) (D_yes : ℕ → ProbComp (List Bool × List Bool))
    (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (corruptVerifierEnv stmtBound proofBound scheme D_yes κ z) 2 := by
  simp only [corruptVerifierEnv]
  refine ProbOracleComp.isCostBounded_sample_bind fun ⟨stmt, _⟩ => ?_
  refine OracleComp.IsCostBounded.mono ?_ (le_refl 2)
  change OracleComp.IsCostBounded (Sum.elim (fun _ => 0) fun _ => 1) _ (1 + 1)
  refine (OracleComp.IsCostBounded.query _).bind fun _ => ?_
  change OracleComp.IsCostBounded (Sum.elim (fun _ => 0) fun _ => 1) _ (1 + 0)
  refine (OracleComp.IsCostBounded.query _).bind fun r₁ => ?_
  rcases r₁ with _ | ⟨(_ | π) | _⟩ <;> try exact .pure _ _
  dsimp only
  split_ifs
  · have hsb := ProbOracleComp.isCostBounded_sample_bind
      (spec := execSpec 2 NIZKInput NIZKOutput
        (RoutedNetQ 2 NIZKInput PlainNIZKNetQ) (RoutedNetR NIZKOutput PlainNIZKNetR))
      (cost := fun _ => 1)
      (s := scheme.verify κ stmt π) (next := fun b : Bool => pure b) (fun b => .pure b 0)
    rwa [bind_pure] at hsb
  · exact .pure _ _

/-- Polynomial total call budget for `corruptVerifierEnv`. -/
theorem corruptVerifierEnv_polyBounded {stmtBound proofBound : ℕ → ℕ}
    {scheme : PlainNIZKScheme} {D_yes : ℕ → ProbComp (List Bool × List Bool)}
    {pDY pV : Polynomial ℕ} (hD : ∀ κ, (D_yes κ).IsQueryBounded (pDY.eval κ))
    (hV : ∀ κ stmt pf, (scheme.verify κ stmt pf).IsQueryBounded (pV.eval κ)) :
    (corruptVerifierEnv stmtBound proofBound scheme D_yes).PolyBounded (pDY + pV + 2) :=
  fun κ z => by
    simpa only [Polynomial.eval_add, Polynomial.eval_ofNat] using
      isQueryBounded_corruptVerifierEnv (hD κ) (hV κ) z

/-- Total call budget (including private samples) of `corruptProverEnv`: `pDN + 2 * tS + 3`. -/
theorem isQueryBounded_corruptProverEnv {R : ℕ → List Bool → List Bool → Bool}
    {stmtBound witBound proofBound : ℕ → ℕ} {S₁ : PlainNIZKSim}
    {D_no : ℕ → ProbComp (List Bool)} {κ pDN tS : ℕ}
    (hD : (D_no κ).IsQueryBounded pDN) (hS : (S₁ κ {1}).IsBounded tS) (z : List Bool) :
    OracleComp.IsQueryBounded (corruptProverEnv R stmtBound witBound proofBound S₁ D_no κ z)
      (pDN + 2 * tS + 3) := by
  simp only [corruptProverEnv]
  rw [show pDN + 2 * tS + 3 = pDN + (2 * tS + (1 + (1 + 1))) by omega]
  refine (Machine.isQueryBounded_sample hD).bind fun stmt => ?_
  refine (Machine.isQueryBounded_sample (isQueryBounded_simProve hS stmt)).bind fun pf? => ?_
  rcases pf? with _ | _
  · exact .pure _ _
  · refine (OracleComp.IsCostBounded.query _).bind fun hOut => ?_
    rcases hOut with _ | ⟨_ | _ | _ | _⟩ <;> try exact .pure _ _
    refine (OracleComp.IsCostBounded.query _).bind fun _ => ?_
    exact (OracleComp.IsCostBounded.query _).bind_pure

/-- External-query budget (charging `0` for private samples) of `corruptProverEnv`: `3`. -/
theorem isExtQueryBounded_corruptProverEnv (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound proofBound : ℕ → ℕ) (S₁ : PlainNIZKSim)
    (D_no : ℕ → ProbComp (List Bool)) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded
      (corruptProverEnv R stmtBound witBound proofBound S₁ D_no κ z) 3 := by
  simp only [corruptProverEnv]
  refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
  refine ProbOracleComp.isCostBounded_sample_bind fun pf? => ?_
  rcases pf? with _ | _
  · exact .pure _ _
  · dsimp only
    rw [show (3 : ℕ) = 1 + (1 + 1) from rfl]
    refine (OracleComp.IsCostBounded.query _).bind fun hOut => ?_
    rcases hOut with _ | ⟨_ | _ | _ | _⟩ <;> try exact .pure _ _
    refine (OracleComp.IsCostBounded.query _).bind fun _ => ?_
    exact (OracleComp.IsCostBounded.query _).bind_pure

/-- Polynomial total call budget for `corruptProverEnv`. -/
theorem corruptProverEnv_polyBounded {R : ℕ → List Bool → List Bool → Bool}
    {stmtBound witBound proofBound : ℕ → ℕ} {S₁ : PlainNIZKSim}
    {D_no : ℕ → ProbComp (List Bool)} {pDN pS : Polynomial ℕ}
    (hD : ∀ κ, (D_no κ).IsQueryBounded (pDN.eval κ))
    (hS : ∀ κ, (S₁ κ {1}).IsBounded (pS.eval κ)) :
    (corruptProverEnv R stmtBound witBound proofBound S₁ D_no).PolyBounded
      (pDN + 2 * pS + 3) := fun κ z => by
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat] using
    isQueryBounded_corruptProverEnv (hD κ) (hS κ) z

/-! ### Exact execution laws for the three environments -/

private theorem init_plain_router (scheme : PlainNIZKScheme)
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (corruptRouter C ((scheme.toProtocol R stmtBound witBound proofBound) κ C)).init =
      pure (PlainProverState.idle, PlainVerifierState.idle) := rfl

private theorem handle_plain_prove_idle (scheme : PlainNIZKScheme)
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (h0 : (0 : Fin 2) ∉ C)
    (stmt wit : List Bool) (hs : stmt.length ≤ stmtBound κ) (hw : wit.length ≤ witBound κ)
    (hR : R κ stmt wit = true) (s₂ : PlainVerifierState) :
    ((corruptRouter C ((scheme.toProtocol R stmtBound witBound proofBound) κ C)).handle
      (.inl (0, .prove stmt wit))).run (PlainProverState.idle, s₂) =
      (fun π => (some (.proveHandle 0), (PlainProverState.proved stmt π, s₂))) <$>
        ProbOracleComp.sample (scheme.prove κ stmt wit) := by
  rw [corruptRouter_handle_inl_of_notMem C _ h0]
  dsimp only [PlainNIZKScheme.toProtocol, PlainNIZKScheme.handleParty, StateT.run]
  simp only [↓reduceIte, h0, hs, hw, hR, decide_true, Bool.and_self, bind_pure_comp,
    map_eq_bind_pure_comp]
  rw [ProbOracleComp.sample_bind]
  rfl

private theorem handle_plain_readProof (scheme : PlainNIZKScheme)
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (stmt π : List Bool) (s₂ : PlainVerifierState) :
    ((corruptRouter C ((scheme.toProtocol R stmtBound witBound proofBound) κ C)).handle
      (.inr (.inr .readProof))).run (PlainProverState.proved stmt π, s₂) =
      pure (.inr (.proofMsg (some π)), (PlainProverState.proved stmt π, s₂)) := by
  uc_norm [corruptRouter_handle_inr_inr, PlainNIZKScheme.toProtocol, PlainNIZKScheme.handleNet]

private theorem handle_plain_deliverProof (scheme : PlainNIZKScheme)
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (stmt π : List Bool) (s₂ : PlainVerifierState) :
    ((corruptRouter C ((scheme.toProtocol R stmtBound witBound proofBound) κ C)).handle
      (.inr (.inr .deliverProof))).run (PlainProverState.proved stmt π, s₂) =
      pure (.inr .ack, (PlainProverState.delivered stmt π, s₂)) := by
  uc_norm [corruptRouter_handle_inr_inr, PlainNIZKScheme.toProtocol, PlainNIZKScheme.handleNet]

private theorem handle_plain_pollProof (scheme : PlainNIZKScheme)
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (h0 : (0 : Fin 2) ∉ C)
    (stmt π : List Bool) (s₂ : PlainVerifierState) :
    ((corruptRouter C ((scheme.toProtocol R stmtBound witBound proofBound) κ C)).handle
      (.inl (0, .pollProof 0))).run (PlainProverState.delivered stmt π, s₂) =
      pure (some (.proof π), (PlainProverState.delivered stmt π, s₂)) := by
  uc_norm [corruptRouter_handle_inl_of_notMem C _ h0, PlainNIZKScheme.toProtocol,
    PlainNIZKScheme.handleParty, h0]

private theorem handle_plain_verify_idle (scheme : PlainNIZKScheme)
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2))
    (s₁ : PlainProverState) (stmt π : List Bool) (h1 : (1 : Fin 2) ∉ C) :
    ((corruptRouter C ((scheme.toProtocol R stmtBound witBound proofBound) κ C)).handle
      (.inl (1, .verify stmt π))).run (s₁, PlainVerifierState.idle) =
      if decide (stmt.length ≤ stmtBound κ) && decide (π.length ≤ proofBound κ) then
        pure (some (.verifyHandle 0), (s₁, PlainVerifierState.pending stmt π))
      else pure (none, (s₁, PlainVerifierState.idle)) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [corruptRouter_handle_inl_of_notMem C _ h1]
  change ProbOracleComp.sample
    (PlainNIZKScheme.handleParty scheme R stmtBound witBound proofBound κ C 1 (.verify stmt π)
      (s₁, PlainVerifierState.idle)) = _
  simp only [PlainNIZKScheme.handleParty, h10, h1, ↓reduceIte]
  split_ifs <;> simp only [ProbOracleComp.sample_pure]

private theorem handle_plain_deliverVerify (scheme : PlainNIZKScheme)
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (s₁ : PlainProverState) (stmt π : List Bool) :
    ((corruptRouter C ((scheme.toProtocol R stmtBound witBound proofBound) κ C)).handle
      (.inr (.inr .deliverVerify))).run (s₁, PlainVerifierState.pending stmt π) =
      (fun ok => (.inr .ack, (s₁, PlainVerifierState.settled ok))) <$>
        ProbOracleComp.sample (scheme.verify κ stmt π) := by
  rw [corruptRouter_handle_inr_inr]
  change (ProbOracleComp.sample (do
    let ok ← scheme.verify κ stmt π
    pure (PlainNIZKNetR.ack, (s₁, PlainVerifierState.settled ok))) >>=
      fun p => pure (Sum.inr p.1, p.2)) = _
  simp only [ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc, pure_bind]
  rw [map_eq_bind_pure_comp]
  rfl

private theorem handle_plain_pollVerify (scheme : PlainNIZKScheme)
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (h1 : (1 : Fin 2) ∉ C)
    (s₁ : PlainProverState) (ok : Bool) :
    ((corruptRouter C ((scheme.toProtocol R stmtBound witBound proofBound) κ C)).handle
      (.inl (1, .pollVerify 0))).run (s₁, PlainVerifierState.settled ok) =
      pure (some (.verified ok), (s₁, PlainVerifierState.settled ok)) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  uc_norm [corruptRouter_handle_inl_of_notMem C _ h1, PlainNIZKScheme.toProtocol,
    PlainNIZKScheme.handleParty, h10, h1]

/-- With no corruptions (`C = empty`) and `dummyAdversary`, running `honestNIZKEnv` on
`scheme.toProtocol` evaluates to `scheme.acceptGameOn stmtBound proofBound D_yes kappa`. -/
theorem eval_exec_honestNIZKEnv (scheme : PlainNIZKScheme)
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    (D_yes : ℕ → ProbComp (List Bool × List Bool)) (κ : ℕ) (z : List Bool)
    (hD : IsValidYesDist R stmtBound witBound D_yes κ) :
    (exec (scheme.toProtocol R stmtBound witBound proofBound) (dummyAdversary 2 _ _) ∅
      (honestNIZKEnv D_yes) κ z).eval =
      (scheme.acceptGameOn stmtBound proofBound D_yes κ).eval := by
  uc_norm [exec_dummyAdversary, Machine.run, Machine.link, honestNIZKEnv,
    init_plain_router scheme R stmtBound witBound proofBound κ ∅, PlainNIZKScheme.acceptGameOn]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨stmt, wit⟩ hmem => ?_
  obtain ⟨hs, hw, hR⟩ := hD (stmt, wit) hmem
  uc_norm [handle_plain_prove_idle scheme R stmtBound witBound proofBound κ ∅
      (Finset.notMem_empty 0) stmt wit hs hw hR,
    handle_plain_readProof scheme R stmtBound witBound proofBound κ ∅,
    handle_plain_deliverProof scheme R stmtBound witBound proofBound κ ∅,
    handle_plain_pollProof scheme R stmtBound witBound proofBound κ ∅ (Finset.notMem_empty 0),
    handle_plain_verify_idle scheme R stmtBound witBound proofBound κ ∅ _ _ _
      (Finset.notMem_empty 1)]
  refine congrArg (PMF.bind _) (funext fun π => ?_)
  by_cases hlen : (decide (stmt.length ≤ stmtBound κ) && decide (π.length ≤ proofBound κ)) = true
  · simp only [hlen, ↓reduceIte]
    uc_norm [handle_plain_deliverVerify scheme R stmtBound witBound proofBound κ ∅,
      handle_plain_pollVerify scheme R stmtBound witBound proofBound κ ∅ (Finset.notMem_empty 1)]
    exact (congrArg (PMF.bind _) (funext fun ok : Bool => by cases ok <;> simp)).trans
      (PMF.bind_pure _)
  · simp only [Bool.not_eq_true] at hlen
    simp only [hlen, Bool.false_eq_true, ↓reduceIte]
    uc_norm

/-- In the real execution with `C = {1}` and `dummyAdversary`, `corruptVerifierEnv` evaluates to
`scheme.acceptGameOn stmtBound proofBound D_yes kappa`. -/
theorem eval_exec_real_corruptVerifierEnv (scheme : PlainNIZKScheme)
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    (D_yes : ℕ → ProbComp (List Bool × List Bool)) (κ : ℕ) (z : List Bool)
    (hD : IsValidYesDist R stmtBound witBound D_yes κ) :
    (exec (scheme.toProtocol R stmtBound witBound proofBound) (dummyAdversary 2 _ _) {1}
      (corruptVerifierEnv stmtBound proofBound scheme D_yes) κ z).eval =
      (scheme.acceptGameOn stmtBound proofBound D_yes κ).eval := by
  uc_norm [exec_dummyAdversary, Machine.run, Machine.link, corruptVerifierEnv,
    init_plain_router scheme R stmtBound witBound proofBound κ {1}, PlainNIZKScheme.acceptGameOn]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨stmt, wit⟩ hmem => ?_
  obtain ⟨hs, hw, hR⟩ := hD (stmt, wit) hmem
  uc_norm [handle_plain_prove_idle scheme R stmtBound witBound proofBound κ {1}
      (by decide) stmt wit hs hw hR,
    handle_plain_readProof scheme R stmtBound witBound proofBound κ {1}]
  refine congrArg (PMF.bind _) (funext fun π => ?_)
  split_ifs
  · uc_norm
    exact PMF.map_id _
  · uc_norm

/-- In the ideal execution with `C = {1}` and simulator `S_1`, `corruptVerifierEnv` evaluates to
`simAcceptGame R stmtBound witBound proofBound scheme S_1 (fun k => Prod.fst <$> D_yes k) kappa`. -/
theorem exec_fnizk_corruptVerifierEnv_eq (scheme : PlainNIZKScheme)
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    (S₁ : PlainNIZKSim) (D_yes : ℕ → ProbComp (List Bool × List Bool))
    (κ : ℕ) (z : List Bool) (hD : IsValidYesDist R stmtBound witBound D_yes κ) :
    (exec (fnizk 1 R stmtBound witBound proofBound).toProtocol S₁ {1}
      (corruptVerifierEnv stmtBound proofBound scheme D_yes) κ z).eval =
      (simAcceptGame R stmtBound witBound proofBound scheme S₁
        (fun k => Prod.fst <$> D_yes k) κ).eval := by
  let F := fnizk 1 R stmtBound witBound proofBound
  have hinit : (execMachine F.toProtocol S₁ κ {1}).init =
      (fun sA => ((sA, ({ secParam := κ } : NIZKState 1)) :
        (execMachine F.toProtocol S₁ κ {1}).State)) <$> (S₁ κ {1}).init :=
    execMachine_ideal_init_of_pure F S₁ κ {1} rfl
  rw [exec, Machine.run, Machine.link, hinit]
  uc_norm [corruptVerifierEnv, simAcceptGame, simAcceptDist, simProve]
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨stmt, wit⟩ hmem => ?_
  refine congrArg (PMF.bind _) (funext fun st₀ => ?_)
  obtain ⟨hs, hw, hR⟩ := hD (stmt, wit) hmem
  dsimp only at hs hw hR
  have hprove : (F.onInput 0 (.prove stmt wit)).run ({ secParam := κ } : NIZKState 1) =
      pure (some (.proveHandle 0), fnizkPendingProveState κ stmt) := by
    dsimp only [F, fnizk, fnizkOnInput, StateT.run, NIZKState.partyProveEntries,
      fnizkPendingProveState]
    simp only [List.filter_nil, List.length_nil, List.nil_append, hs, hw, hR, decide_true,
      Bool.and_self, ↓reduceIte]
  have h0not1 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have hstep := execMachine_ideal_handle_inl_of_pure F S₁ κ {1} h0not1
    (.prove stmt wit) (st₀, ({ secParam := κ } : NIZKState 1)) hprove
  dsimp only [F] at hstep
  rw [hstep]
  uc_norm
  rw [execMachine_handle_inr]
  uc_norm
  refine congrArg (PMF.bind _) (funext fun x => ?_)
  rcases x with ⟨⟨r₁, _⟩, _⟩
  rcases r₁ with _ | ⟨(_ | π) | _⟩ <;> uc_norm
  dsimp only
  split_ifs
  · uc_norm
    exact PMF.map_id _
  · uc_norm

/-- In the real execution with `C = {0}` and `dummyAdversary`, `corruptProverEnv` evaluates to
`simAcceptGame R stmtBound witBound proofBound scheme S_1 D_no kappa`. -/
theorem exec_real_corruptProverEnv_eq (scheme : PlainNIZKScheme)
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    (S₁ : PlainNIZKSim) (D_no : ℕ → ProbComp (List Bool))
    (κ : ℕ) (z : List Bool) :
    (exec (scheme.toProtocol R stmtBound witBound proofBound) (dummyAdversary 2 _ _) {0}
      (corruptProverEnv R stmtBound witBound proofBound S₁ D_no) κ z).eval =
      (simAcceptGame R stmtBound witBound proofBound scheme S₁ D_no κ).eval := by
  uc_norm [exec_dummyAdversary, Machine.run, Machine.link, corruptProverEnv,
    init_plain_router scheme R stmtBound witBound proofBound κ {0}, simAcceptGame, simAcceptDist]
  refine congrArg (PMF.bind _) (funext fun stmt => congrArg (PMF.bind _) (funext fun pf? => ?_))
  rcases pf? with _ | π
  · uc_norm
  · dsimp only
    uc_norm [handle_plain_verify_idle scheme R stmtBound witBound proofBound κ {0} _ _ _
      (by decide)]
    by_cases hlen : (decide (stmt.length ≤ stmtBound κ) && decide (π.length ≤ proofBound κ)) = true
    · simp only [hlen, ↓reduceIte]
      uc_norm [handle_plain_deliverVerify scheme R stmtBound witBound proofBound κ {0},
        handle_plain_pollVerify scheme R stmtBound witBound proofBound κ {0} (by decide)]
      exact (congrArg (PMF.bind _) (funext fun ok : Bool => by cases ok <;> simp)).trans
        (PMF.bind_pure _)
    · simp only [Bool.not_eq_true] at hlen
      simp only [hlen, Bool.false_eq_true, ↓reduceIte]
      uc_norm

/-- **Unconditional ideal soundness on false statements:** for **every** simulator `S_0` (even
computationally unbounded and with unbounded oracle calls), running `corruptProverEnv` against
`fnizk` with `C = {0}` on any false-statement distribution `D_no` outputs `false` with probability
`1`. -/
theorem eval_exec_fnizk_corruptProverEnv_eq_pure_false
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    (S₁ S₀ : PlainNIZKSim) (D_no : ℕ → ProbComp (List Bool))
    (κ : ℕ) (z : List Bool) (hD : IsFalseNoDist R witBound D_no κ) :
    (exec (fnizk 1 R stmtBound witBound proofBound).toProtocol S₀ {0}
      (corruptProverEnv R stmtBound witBound proofBound S₁ D_no) κ z).eval = PMF.pure false := by
  let F := fnizk 1 R stmtBound witBound proofBound
  refine (PMF.map_id _).symm.trans (Probability.PMF.map_eq_pure_iff.mpr fun b hb => ?_)
  obtain ⟨st₀, stFin, _, hst₀, hrun⟩ := mem_support_execMachine_run_ideal_of_init_pure rfl hb
  supp_cases hrun [corruptProverEnv, Machine.runFrom_bind, Machine.closeEval_bind,
    Machine.runFrom_sample, Machine.closeEval_map, Machine.closeEval_sample]
    with ⟨⟨_, _⟩, ⟨s, hs, hEq1⟩, ⟨pf?, _⟩, ⟨_, _, hEq2⟩, hrest⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq1
  obtain ⟨_, rfl⟩ := Prod.mk.inj hEq2
  rcases pf? with _ | π
  · supp_cases hrest [Machine.runFrom_pure, Machine.closeEval_pure]
    rfl
  · by_contra hbne
    have hbt : b = true := by cases b <;> simp_all only [id_eq]
    subst hbt
    let adv : NIZKSoundnessAdv 1 (RoutedNetQ 2 NIZKInput PlainNIZKNetQ)
        (RoutedNetR NIZKOutput PlainNIZKNetR) Unit :=
      { submit := fun _ _ => pure ⟨s, π, ()⟩
        settle := fun _ _ _ _ _ _ => do
          let _ ← queryAdv (.inr .deliverVerify)
          return () }
    have hfalse : ¬ ∃ w, w.length ≤ witBound κ ∧ R κ s w = true := fun ⟨w, hw, hR⟩ => by
      have := hD s hs w hw
      simp only [this, Bool.false_eq_true] at hR
    have hsound : true ∈ (nizkSoundnessGame F.toProtocol R witBound S₀ {0} 1 z adv κ).support := by
      change true ∈ (Machine.closeEval ((execMachine F.toProtocol S₀ κ {0}).link
        (nizkSoundnessProgram R witBound 1 κ z adv))).support
      rw [Machine.link, Machine.closeEval_bind, PMF.mem_support_bind_iff]
      refine ⟨st₀, by rwa [Machine.closeEval_sample], ?_⟩
      rw [Machine.closeEval_map, PMF.mem_support_map_iff]
      refine ⟨(true, stFin), ?_, rfl⟩
      dsimp only [nizkSoundnessProgram, adv]
      supp_cases hrest [Machine.runFrom_bind, Machine.closeEval_bind] with ⟨⟨hOut, st₁⟩, hver, hrem⟩
      rw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.mem_support_bind_iff]
      refine ⟨(⟨s, π, ()⟩, st₀), by
        rw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff], ?_⟩
      rw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.mem_support_bind_iff]
      refine ⟨(hOut, st₁), hver, ?_⟩
      rcases hOut with _ | (_ | _ | h | _) <;>
        try (supp_cases hrem [Machine.runFrom_pure, Machine.closeEval_pure])
      supp_cases hrem [Machine.runFrom_bind, Machine.closeEval_bind]
        with ⟨⟨_, st₂⟩, hsettle, ⟨vOut, st₃⟩, hpoll, hfin⟩
      rw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hfin
      obtain ⟨heq, rfl⟩ := Prod.mk.inj hfin
      have hv : vOut = some (.verified true) := of_decide_eq_true heq.symm
      subst hv
      rw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.mem_support_bind_iff]
      refine ⟨((), st₂), by
        rw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.mem_support_bind_iff]
        exact ⟨(_, st₂), hsettle, by
          rw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff]⟩, ?_⟩
      rw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.mem_support_bind_iff]
      refine ⟨(some (.verified true), stFin), hpoll, ?_⟩
      dsimp only
      rw [@decide_eq_true _ (Classical.propDecidable _) hfalse,
        Machine.runFrom_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff]
    exact absurd (fnizk_soundnessProgram_support_false R stmtBound witBound proofBound
      S₀ {0} 1 z adv κ hsound) (by decide)

/-! ### Quantitative trade-off, concrete bound, and asymptotic computational impossibility -/

/-- **Concrete quantitative trade-off for plain-model 1-message UC NIZK:** for any scheme `scheme`,
any valid yes-distribution `D_yes`, any false no-distribution `D_no`, and any simulators `S_1`
(`C = {1}`) and `S_0` (`C = {0}`), completeness is bounded by the `C = {1}` advantage plus the
`simAcceptGame` decision gap between `Prod.fst <$> D_yes` and `D_no` plus the `C = {0}`
advantage. -/
theorem acceptProbOn_le_add_advantages (scheme : PlainNIZKScheme)
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    (S₁ S₀ : PlainNIZKSim)
    (D_yes : ℕ → ProbComp (List Bool × List Bool)) (D_no : ℕ → ProbComp (List Bool))
    (κ : ℕ) (z₁ z₀ : List Bool)
    (hYes : IsValidYesDist R stmtBound witBound D_yes κ)
    (hNo : IsFalseNoDist R witBound D_no κ) :
    scheme.acceptProbOn stmtBound proofBound D_yes κ ≤
      advantage (scheme.toProtocol R stmtBound witBound proofBound)
        (fnizk 1 R stmtBound witBound proofBound).toProtocol
        (dummyAdversary 2 _ _) S₁ {1}
        (corruptVerifierEnv stmtBound proofBound scheme D_yes) κ z₁ +
      Game.advantage
        (simAcceptGame R stmtBound witBound proofBound scheme S₁
          (fun k => Prod.fst <$> D_yes k) κ).eval
        (simAcceptGame R stmtBound witBound proofBound scheme S₁ D_no κ).eval +
      advantage (scheme.toProtocol R stmtBound witBound proofBound)
        (fnizk 1 R stmtBound witBound proofBound).toProtocol
        (dummyAdversary 2 _ _) S₀ {0}
        (corruptProverEnv R stmtBound witBound proofBound S₁ D_no) κ z₀ := by
  let g₀ := (exec (scheme.toProtocol R stmtBound witBound proofBound) (dummyAdversary 2 _ _) {1}
    (corruptVerifierEnv stmtBound proofBound scheme D_yes) κ z₁).eval
  let g₁ := (exec (fnizk 1 R stmtBound witBound proofBound).toProtocol S₁ {1}
    (corruptVerifierEnv stmtBound proofBound scheme D_yes) κ z₁).eval
  let g₂ := (exec (scheme.toProtocol R stmtBound witBound proofBound) (dummyAdversary 2 _ _) {0}
    (corruptProverEnv R stmtBound witBound proofBound S₁ D_no) κ z₀).eval
  let g₃ := (exec (fnizk 1 R stmtBound witBound proofBound).toProtocol S₀ {0}
    (corruptProverEnv R stmtBound witBound proofBound S₁ D_no) κ z₀).eval
  have hg₀ : g₀ = (scheme.acceptGameOn stmtBound proofBound D_yes κ).eval :=
    eval_exec_real_corruptVerifierEnv scheme R stmtBound witBound proofBound D_yes κ z₁ hYes
  have hg₁ : g₁ = (simAcceptGame R stmtBound witBound proofBound scheme S₁
      (fun k => Prod.fst <$> D_yes k) κ).eval :=
    exec_fnizk_corruptVerifierEnv_eq scheme R stmtBound witBound proofBound S₁ D_yes κ z₁ hYes
  have hg₂ : g₂ = (simAcceptGame R stmtBound witBound proofBound scheme S₁ D_no κ).eval :=
    exec_real_corruptProverEnv_eq scheme R stmtBound witBound proofBound S₁ D_no κ z₀
  have hg₃ : g₃ = PMF.pure false :=
    eval_exec_fnizk_corruptProverEnv_eq_pure_false R stmtBound witBound proofBound S₁ S₀ D_no κ z₀
      hNo
  change Game.succProbability (scheme.acceptGameOn stmtBound proofBound D_yes κ).eval ≤
    Game.advantage g₀ g₁ +
      Game.advantage
        (simAcceptGame R stmtBound witBound proofBound scheme S₁
          (fun k => Prod.fst <$> D_yes k) κ).eval
        (simAcceptGame R stmtBound witBound proofBound scheme S₁ D_no κ).eval +
      Game.advantage g₂ g₃
  rw [← hg₀, ← hg₁, ← hg₂]
  have h01 := Game.succProbability_le_add_of_advantage_le (g₀ := g₀) (g₁ := g₁) le_rfl
  have h12 := Game.succProbability_le_add_of_advantage_le (g₀ := g₁) (g₁ := g₂) le_rfl
  have h23 : Game.succProbability g₂ ≤ Game.advantage g₂ g₃ := by
    simpa only [hg₃, Game.succProbability_pure_false, zero_add] using
      Game.succProbability_le_add_of_advantage_le (g₀ := g₂) (g₁ := g₃) le_rfl
  calc
    Game.succProbability g₀ ≤ Game.succProbability g₁ + Game.advantage g₀ g₁ := h01
    _ ≤ (Game.succProbability g₂ + Game.advantage g₁ g₂) + Game.advantage g₀ g₁ :=
      add_le_add h12 le_rfl
    _ ≤ (Game.advantage g₂ g₃ + Game.advantage g₁ g₂) + Game.advantage g₀ g₁ :=
      add_le_add (add_le_add h23 le_rfl) le_rfl
    _ = Game.advantage g₀ g₁ + Game.advantage g₁ g₂ + Game.advantage g₂ g₃ := by ring

/-- Concrete `Game.IndistinguishableWithin` lower bound for plain-model 1-message UC NIZK with
explicit call budgets `pDY + pV + 2` (`C = {1}`), `2 * tS + pV` (`simAcceptDist`), and
`pDN + 2 * tS + 3` (`C = {0}`). -/
theorem acceptProbOn_le_of_indistinguishableWithin (scheme : PlainNIZKScheme)
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    (S₁ S₀ : PlainNIZKSim)
    (D_yes : ℕ → ProbComp (List Bool × List Bool)) (D_no : ℕ → ProbComp (List Bool))
    {κ pDY pDN pV tS : ℕ} (z : List Bool)
    (hYes : IsValidYesDist R stmtBound witBound D_yes κ)
    (hNo : IsFalseNoDist R witBound D_no κ)
    (hDY : (D_yes κ).IsQueryBounded pDY)
    (hDN : (D_no κ).IsQueryBounded pDN)
    (hV : ∀ stmt pf, (scheme.verify κ stmt pf).IsQueryBounded pV)
    (hS : (S₁ κ {1}).IsBounded tS)
    {ε₁ ε_lang ε₀ : ℕ → ℕ → ℝ≥0}
    (h1 : Game.IndistinguishableWithin
      (fun (Z : Environment 2 NIZKInput NIZKOutput
        (RoutedNetQ 2 NIZKInput PlainNIZKNetQ) (RoutedNetR NIZKOutput PlainNIZKNetR)) k =>
        (exec (scheme.toProtocol R stmtBound witBound proofBound) (dummyAdversary 2 _ _)
          {1} Z k z).eval)
      (fun Z k => (exec (fnizk 1 R stmtBound witBound proofBound).toProtocol S₁ {1} Z k z).eval)
      (fun k q Z => OracleComp.IsQueryBounded (Z k z) q) ε₁)
    (hlang : Game.IndistinguishableWithin
      (fun (D : ℕ → List Bool → ProbComp Bool) k =>
        ((Prod.fst <$> D_yes k) >>= fun stmt => D k stmt).eval)
      (fun D k => (D_no k >>= fun stmt => D k stmt).eval)
      (fun k q D => ∀ stmt, (D k stmt).IsQueryBounded q) ε_lang)
    (h0 : Game.IndistinguishableWithin
      (fun (Z : Environment 2 NIZKInput NIZKOutput
        (RoutedNetQ 2 NIZKInput PlainNIZKNetQ) (RoutedNetR NIZKOutput PlainNIZKNetR)) k =>
        (exec (scheme.toProtocol R stmtBound witBound proofBound) (dummyAdversary 2 _ _)
          {0} Z k z).eval)
      (fun Z k => (exec (fnizk 1 R stmtBound witBound proofBound).toProtocol S₀ {0} Z k z).eval)
      (fun k q Z => OracleComp.IsQueryBounded (Z k z) q) ε₀) :
    scheme.acceptProbOn stmtBound proofBound D_yes κ ≤
      ε₁ κ (pDY + pV + 2) + ε_lang κ (2 * tS + pV) + ε₀ κ (pDN + 2 * tS + 3) := by
  have htr := acceptProbOn_le_add_advantages scheme R stmtBound witBound proofBound S₁ S₀
    D_yes D_no κ z z hYes hNo
  have hb1 := h1 κ (pDY + pV + 2) _
    (isQueryBounded_corruptVerifierEnv (stmtBound := stmtBound) (proofBound := proofBound)
      hDY hV z)
  have hbl := hlang κ (2 * tS + pV)
    (simAcceptDist R stmtBound witBound proofBound scheme S₁)
    (isQueryBounded_simAcceptDist hS hV)
  have hb0 := h0 κ (pDN + 2 * tS + 3) _
    (isQueryBounded_corruptProverEnv (R := R) (stmtBound := stmtBound) (witBound := witBound)
      (proofBound := proofBound) hDN hS z)
  have hlEq : (simAcceptGame R stmtBound witBound proofBound scheme S₁
        (fun k => Prod.fst <$> D_yes k) κ).eval =
      ((Prod.fst <$> D_yes κ) >>= fun stmt =>
        simAcceptDist R stmtBound witBound proofBound scheme S₁ κ stmt).eval := rfl
  have hnEq : (simAcceptGame R stmtBound witBound proofBound scheme S₁ D_no κ).eval =
      (D_no κ >>= fun stmt =>
        simAcceptDist R stmtBound witBound proofBound scheme S₁ κ stmt).eval := rfl
  rw [hlEq, hnEq] at htr
  exact htr.trans (add_le_add (add_le_add hb1 hbl) hb0)

/-- **Asymptotic impossibility corollary for `Computational.EmulatesOn`:** if `p` admits the
dummy adversary, `corruptVerifierEnv`, and `corruptProverEnv` (for every `t`-eligible `S_1`),
`simAcceptGame` has negligible distinguishing advantage between `Prod.fst <$> D_yes` and `D_no`
for every `t`-eligible `S_1` (`hhard`), and completeness is eventually bounded below by `c > 0`,
then `scheme.toProtocol` does not computationally UC-emulate `fnizk 1 R stmtBound witBound
proofBound`. See the module docstring for scope caveats on `hhard` and fixed simulators. -/
theorem not_emulatesOn_fnizk_of_hardDecision
    {party : WordPort (Fin 2 × NIZKInput) (Option NIZKOutput)}
    {control : WordPort (RoutedNetQ 2 NIZKInput PlainNIZKNetQ)
      (RoutedNetR NIZKOutput PlainNIZKNetR)}
    {p : Computational.Profile 2 NIZKInput NIZKOutput PlainNIZKNetQ PlainNIZKNetR
      (RoutedNetQ 2 NIZKInput PlainNIZKNetQ) (RoutedNetR NIZKOutput PlainNIZKNetR)}
    {t : Computational.Profile 2 NIZKInput NIZKOutput NIZKBackQ NIZKBackR
      (RoutedNetQ 2 NIZKInput PlainNIZKNetQ) (RoutedNetR NIZKOutput PlainNIZKNetR)}
    (scheme : PlainNIZKScheme)
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    (D_yes : ℕ → ProbComp (List Bool × List Bool)) (D_no : ℕ → ProbComp (List Bool))
    (hYes : ∀ κ, IsValidYesDist R stmtBound witBound D_yes κ)
    (hNo : ∀ κ, IsFalseNoDist R witBound D_no κ)
    (hdummy : p.Eligible control (dummyAdversary 2 _ _))
    (hV_admit : p.Tests party control (dummyAdversary 2 _ _) {1}
      (corruptVerifierEnv stmtBound proofBound scheme D_yes))
    (hP_admit : ∀ S₁, t.Eligible control S₁ →
      p.Tests party control (dummyAdversary 2 _ _) {0}
        (corruptProverEnv R stmtBound witBound proofBound S₁ D_no))
    (hhard : ∀ S₁, t.Eligible control S₁ →
      Negligible fun κ => Game.advantage
        (simAcceptGame R stmtBound witBound proofBound scheme S₁
          (fun k => Prod.fst <$> D_yes k) κ).eval
        (simAcceptGame R stmtBound witBound proofBound scheme S₁ D_no κ).eval)
    {c : ℝ≥0} (hc : 0 < c)
    (hcomplete : ∀ᶠ κ in Filter.atTop, c ≤ scheme.acceptProbOn stmtBound proofBound D_yes κ) :
    ¬ Computational.EmulatesOn party control p t
        (scheme.toProtocol R stmtBound witBound proofBound)
        (fnizk 1 R stmtBound witBound proofBound).toProtocol := by
  intro hem
  obtain ⟨S, w⟩ := hem (dummyAdversary 2 _ _) hdummy
  let draw : Computational.Sampler := fun _ => pure []
  have hdraw : Probability.IsPPTOn Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits
      draw := (Turing.MultiTapeTM.ComputableInPolyTime.const []).isPPTOn
  have h1 : Negligible fun κ =>
      advantage (scheme.toProtocol R stmtBound witBound proofBound)
        (fnizk 1 R stmtBound witBound proofBound).toProtocol (dummyAdversary 2 _ _) S {1}
        (corruptVerifierEnv stmtBound proofBound scheme D_yes) κ [] := by
    simpa only [Computational.sampled, draw, ProbComp.eval_pure, PMF.pure_bind, advantage] using
      w.close {1} _ hV_admit draw hdraw
  have h0 : Negligible fun κ =>
      advantage (scheme.toProtocol R stmtBound witBound proofBound)
        (fnizk 1 R stmtBound witBound proofBound).toProtocol (dummyAdversary 2 _ _) S {0}
        (corruptProverEnv R stmtBound witBound proofBound S D_no) κ [] := by
    simpa only [Computational.sampled, draw, ProbComp.eval_pure, PMF.pure_bind, advantage] using
      w.close {0} _ (hP_admit S w.eligible) draw hdraw
  have hsum : Negligible fun κ =>
      advantage (scheme.toProtocol R stmtBound witBound proofBound)
        (fnizk 1 R stmtBound witBound proofBound).toProtocol (dummyAdversary 2 _ _) S {1}
        (corruptVerifierEnv stmtBound proofBound scheme D_yes) κ [] +
      Game.advantage
        (simAcceptGame R stmtBound witBound proofBound scheme S
          (fun k => Prod.fst <$> D_yes k) κ).eval
        (simAcceptGame R stmtBound witBound proofBound scheme S D_no κ).eval +
      advantage (scheme.toProtocol R stmtBound witBound proofBound)
        (fnizk 1 R stmtBound witBound proofBound).toProtocol (dummyAdversary 2 _ _) S {0}
        (corruptProverEnv R stmtBound witBound proofBound S D_no) κ [] :=
    (h1.add (hhard S w.eligible)).add h0
  obtain ⟨κ, hcomp, hlt⟩ := (hcomplete.and ((hsum 0).eventually_lt_const hc)).exists
  simp only [pow_zero, one_mul] at hlt
  exact not_lt_of_ge (hcomp.trans (acceptProbOn_le_add_advantages scheme R stmtBound witBound
    proofBound S S D_yes D_no κ [] [] (hYes κ) (hNo κ))) hlt

/-! ### Unbounded-computation separation (necessity of `eps_lang`) and tightness witnesses -/

/-- Unbounded-computation plain-model NIZK scheme that emits the empty proof `[]` and decides
bounded witness existence directly via `Classical.propDecidable`. -/
@[expose] noncomputable def unboundedDecideScheme (R : ℕ → List Bool → List Bool → Bool)
    (witBound : ℕ → ℕ) : PlainNIZKScheme where
  prove _ _ _ := pure []
  verify κ stmt _ :=
    letI := Classical.propDecidable
    pure (decide (∃ w, w.length ≤ witBound κ ∧ R κ stmt w = true))

/-- Trivial always-accepting plain-model NIZK scheme (used to witness `eps_0 = 1` tightness). -/
@[expose] def alwaysAcceptScheme : PlainNIZKScheme where
  prove _ _ _ := pure []
  verify _ _ _ := pure true

/-- Zero-query simulator returning `.proofMsg (some [])` on `.readProof`. -/
@[expose] def constProofSim : PlainNIZKSim := fun _ _ => {
  State := Unit
  init := pure ()
  handle q _ := match q with
    | .inr .readProof => pure (.inr (.proofMsg (some [])), ())
    | .inr _ => pure (.inr .ack, ())
    | .inl _ => pure (.inl none, ()) }

/-- Zero-query simulator returning `.proofMsg none` on `.readProof`. -/
@[expose] def noneProofSim : PlainNIZKSim := fun _ _ => {
  State := Unit
  init := pure ()
  handle q _ := match q with
    | .inr .readProof => pure (.inr (.proofMsg none), ())
    | .inr _ => pure (.inr .ack, ())
    | .inl _ => pure (.inl none, ()) }

/-- Two-query unbounded simulator that polls `fnizk` on `.deliverVerify` and settles the first
pending verification entry using a brute-forced bounded witness if one exists. -/
@[expose] noncomputable def unboundedDecideSim (R : ℕ → List Bool → List Bool → Bool)
    (witBound : ℕ → ℕ) : PlainNIZKSim := fun κ _ => {
  State := Unit
  init := pure ()
  handle q _ := match q with
    | .inr .deliverVerify => do
      let r ← queryNet (.inr .poll)
      match r with
      | .inr (.pending _ ((h, stmt, _) :: _)) =>
        let wit? : Option (List Bool) :=
          @dite _ (∃ w, w.length ≤ witBound κ ∧ R κ stmt w = true) (Classical.propDecidable _)
            (fun hex => some (Classical.choose hex)) (fun _ => none)
        let _ ← queryNet (.inr (.deliverVerify h wit?))
        return (.inr .ack, ())
      | _ => return (.inr .ack, ())
    | .inr .readProof => pure (.inr (.proofMsg (some [])), ())
    | .inr _ => pure (.inr .ack, ())
    | .inl _ => pure (.inl none, ()) }

/-- `constProofSim` makes zero oracle calls per activation. -/
theorem constProofSim_isBounded (κ : ℕ) (C : Finset (Fin 2)) :
    (constProofSim κ C).IsBounded 0 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q _ => ?_⟩
  rcases q with _ | (_ | _ | _) <;> exact OracleComp.IsCostBounded.pure _ 0

/-- `unboundedDecideSim` makes at most `2` oracle calls per activation. -/
theorem unboundedDecideSim_isBounded (R : ℕ → List Bool → List Bool → Bool)
    (witBound : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (unboundedDecideSim R witBound κ C).IsBounded 2 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 2, fun q _ => ?_⟩
  rcases q with _ | (_ | _ | _) <;> try exact OracleComp.IsCostBounded.pure _ 2
  dsimp only [unboundedDecideSim, StateT.run]
  rw [show (2 : ℕ) = 1 + 1 from rfl]
  refine (OracleComp.IsCostBounded.query _).bind fun r => ?_
  cases r with
  | inl _ => exact OracleComp.IsCostBounded.pure _ 1
  | inr rb =>
    cases rb with
    | pending proveReqs verifyReqs =>
      cases verifyReqs with
      | nil => exact OracleComp.IsCostBounded.pure _ 1
      | cons hd tl => exact (OracleComp.IsCostBounded.query _).bind_pure
    | _ => exact OracleComp.IsCostBounded.pure _ 1

private theorem simProve_constProofSim (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound proofBound : ℕ → ℕ) (κ : ℕ) (stmt : List Bool) :
    simProve R stmtBound witBound proofBound constProofSim κ stmt = pure (some []) := by
  uc_norm [simProve, constProofSim, liftNet]

/-- **Necessity of `eps_lang` (and exact `1 = 0 + 1 + 0` tightness):** for **every** relation `R`,
length bounds with `0 <= proofBound kappa`, valid yes-distribution `D_yes`, and false
no-distribution `D_no`, `unboundedDecideScheme` with `constProofSim` (`0` calls) and
`unboundedDecideSim` (`2` calls) achieves `acceptProbOn = 1`, `adv_1 = 0`, `adv_0 = 0`, and
`adv_lang = 1`. Thus the `eps_lang` term in `acceptProbOn_le_add_advantages` cannot be omitted in
the unbounded-computation call-bounded model. -/
theorem unboundedDecideScheme_separates_lang (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound proofBound : ℕ → ℕ)
    (D_yes : ℕ → ProbComp (List Bool × List Bool)) (D_no : ℕ → ProbComp (List Bool))
    (κ : ℕ) (z₁ z₀ : List Bool)
    (hpf : 0 ≤ proofBound κ)
    (hYes : IsValidYesDist R stmtBound witBound D_yes κ)
    (hNo : IsFalseNoDist R witBound D_no κ) :
    (unboundedDecideScheme R witBound).acceptProbOn stmtBound proofBound D_yes κ = 1 ∧
      advantage ((unboundedDecideScheme R witBound).toProtocol R stmtBound witBound proofBound)
        (fnizk 1 R stmtBound witBound proofBound).toProtocol
        (dummyAdversary 2 _ _) constProofSim {1}
        (corruptVerifierEnv stmtBound proofBound (unboundedDecideScheme R witBound) D_yes)
        κ z₁ = 0 ∧
      Game.advantage
        (simAcceptGame R stmtBound witBound proofBound (unboundedDecideScheme R witBound)
          constProofSim (fun k => Prod.fst <$> D_yes k) κ).eval
        (simAcceptGame R stmtBound witBound proofBound (unboundedDecideScheme R witBound)
          constProofSim D_no κ).eval = 1 ∧
      advantage ((unboundedDecideScheme R witBound).toProtocol R stmtBound witBound proofBound)
        (fnizk 1 R stmtBound witBound proofBound).toProtocol
        (dummyAdversary 2 _ _) (unboundedDecideSim R witBound) {0}
        (corruptProverEnv R stmtBound witBound proofBound constProofSim D_no) κ z₀ = 0 := by
  let S := unboundedDecideScheme R witBound
  have hacc : (S.acceptGameOn stmtBound proofBound D_yes κ).eval = PMF.pure true := by
    uc_norm [PlainNIZKScheme.acceptGameOn, S, unboundedDecideScheme]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨stmt, wit⟩ hmem => ?_
    obtain ⟨hs, hw, hR⟩ := hYes (stmt, wit) hmem
    have hex : ∃ w, w.length ≤ witBound κ ∧ R κ stmt w = true := ⟨wit, hw, hR⟩
    simp [hs, hpf, hex]
  have hsimY : (simAcceptGame R stmtBound witBound proofBound S constProofSim
      (fun k => Prod.fst <$> D_yes k) κ).eval = PMF.pure true := by
    uc_norm [simAcceptGame, simAcceptDist, simProve_constProofSim, S, unboundedDecideScheme]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨stmt, wit⟩ hmem => ?_
    obtain ⟨hs, hw, hR⟩ := hYes (stmt, wit) hmem
    have hex : ∃ w, w.length ≤ witBound κ ∧ R κ stmt w = true := ⟨wit, hw, hR⟩
    simp [hs, hpf, hex]
  have hsimN : (simAcceptGame R stmtBound witBound proofBound S constProofSim D_no κ).eval =
      PMF.pure false := by
    uc_norm [simAcceptGame, simAcceptDist, simProve_constProofSim, S, unboundedDecideScheme]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun stmt hmem => ?_
    have hno : ¬ ∃ w, w.length ≤ witBound κ ∧ R κ stmt w = true := by
      rintro ⟨w, hw, hR⟩
      exact absurd hR (by simp [hNo stmt hmem w hw])
    split_ifs <;> simp [hno]
  refine ⟨by rw [PlainNIZKScheme.acceptProbOn, hacc, Game.succProbability_pure_true], ?_, ?_, ?_⟩
  · rw [advantage,
      eval_exec_real_corruptVerifierEnv S R stmtBound witBound proofBound D_yes κ z₁ hYes,
      exec_fnizk_corruptVerifierEnv_eq S R stmtBound witBound proofBound constProofSim D_yes κ z₁
        hYes, hacc, hsimY, Game.advantage_self]
  · rw [hsimY, hsimN]
    exact Game.advantage_pure_of_ne (by decide)
  · rw [advantage,
      exec_real_corruptProverEnv_eq S R stmtBound witBound proofBound constProofSim D_no κ z₀,
      eval_exec_fnizk_corruptProverEnv_eq_pure_false R stmtBound witBound proofBound constProofSim
        (unboundedDecideSim R witBound) D_no κ z₀ hNo, hsimN, Game.advantage_self]

/-! ### Closed non-vacuous witnesses -/

/-- Closed sample relation accepting only `(stmt = [true], wit = [])`. -/
private def witnessRel (_ : ℕ) (stmt wit : List Bool) : Bool :=
  decide (stmt = [true] ∧ wit = [])

private def witnessDYes (_ : ℕ) : ProbComp (List Bool × List Bool) := pure ([true], [])

private def witnessDNo (_ : ℕ) : ProbComp (List Bool) := pure [false]

private theorem isValidYesDist_witness (κ : ℕ) :
    IsValidYesDist witnessRel (fun _ => 1) (fun _ => 0) witnessDYes κ := by
  intro p hp
  simp only [witnessDYes, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hp
  subst hp
  simp [witnessRel]

private theorem isFalseNoDist_witness (κ : ℕ) :
    IsFalseNoDist witnessRel (fun _ => 0) witnessDNo κ := by
  intro stmt hs w _
  simp only [witnessDNo, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hs
  subst hs
  simp [witnessRel]

/-- Closed non-vacuous witness of `unboundedDecideScheme_separates_lang` and
`acceptProbOn_le_add_advantages` showing exact equality `1 = 0 + 1 + 0`. -/
example (κ : ℕ) :
    (unboundedDecideScheme witnessRel (fun _ => 0)).acceptProbOn
        (fun _ => 1) (fun _ => 0) witnessDYes κ = 1 ∧
      advantage ((unboundedDecideScheme witnessRel (fun _ => 0)).toProtocol
          witnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0))
        (fnizk 1 witnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0)).toProtocol
        (dummyAdversary 2 _ _) constProofSim {1}
        (corruptVerifierEnv (fun _ => 1) (fun _ => 0)
          (unboundedDecideScheme witnessRel (fun _ => 0)) witnessDYes) κ [] = 0 ∧
      Game.advantage
        (simAcceptGame witnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0)
          (unboundedDecideScheme witnessRel (fun _ => 0)) constProofSim
          (fun k => Prod.fst <$> witnessDYes k) κ).eval
        (simAcceptGame witnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0)
          (unboundedDecideScheme witnessRel (fun _ => 0)) constProofSim witnessDNo κ).eval = 1 ∧
      advantage ((unboundedDecideScheme witnessRel (fun _ => 0)).toProtocol
          witnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0))
        (fnizk 1 witnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0)).toProtocol
        (dummyAdversary 2 _ _) (unboundedDecideSim witnessRel (fun _ => 0)) {0}
        (corruptProverEnv witnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0)
          constProofSim witnessDNo) κ [] = 0 :=
  unboundedDecideScheme_separates_lang witnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0)
    witnessDYes witnessDNo κ [] [] (Nat.le_refl 0)
    (isValidYesDist_witness κ) (isFalseNoDist_witness κ)

/-- Closed non-vacuous witness showing exact `1 = 0 + 0 + 1` tightness for `eps_0`
(`alwaysAcceptScheme` breaks soundness against every `S_0`). -/
example (S₀ : PlainNIZKSim) (κ : ℕ) :
    alwaysAcceptScheme.acceptProbOn (fun _ => 1) (fun _ => 0) witnessDYes κ = 1 ∧
      advantage (alwaysAcceptScheme.toProtocol witnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0))
        (fnizk 1 witnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0)).toProtocol
        (dummyAdversary 2 _ _) constProofSim {1}
        (corruptVerifierEnv (fun _ => 1) (fun _ => 0) alwaysAcceptScheme witnessDYes) κ [] = 0 ∧
      Game.advantage
        (simAcceptGame witnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0)
          alwaysAcceptScheme constProofSim (fun k => Prod.fst <$> witnessDYes k) κ).eval
        (simAcceptGame witnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0)
          alwaysAcceptScheme constProofSim witnessDNo κ).eval = 0 ∧
      advantage (alwaysAcceptScheme.toProtocol witnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0))
        (fnizk 1 witnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0)).toProtocol
        (dummyAdversary 2 _ _) S₀ {0}
        (corruptProverEnv witnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0)
          constProofSim witnessDNo) κ [] = 1 := by
  have hacc : (alwaysAcceptScheme.acceptGameOn (fun _ => 1) (fun _ => 0) witnessDYes κ).eval =
      PMF.pure true := by
    simp [PlainNIZKScheme.acceptGameOn, alwaysAcceptScheme, witnessDYes]
  have hsimY : (simAcceptGame witnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0)
      alwaysAcceptScheme constProofSim (fun k => Prod.fst <$> witnessDYes k) κ).eval =
      PMF.pure true := by
    simp [simAcceptGame, simAcceptDist, simProve_constProofSim, alwaysAcceptScheme, witnessDYes]
  have hsimN : (simAcceptGame witnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0)
      alwaysAcceptScheme constProofSim witnessDNo κ).eval = PMF.pure true := by
    simp [simAcceptGame, simAcceptDist, simProve_constProofSim, alwaysAcceptScheme, witnessDNo]
  refine ⟨by rw [PlainNIZKScheme.acceptProbOn, hacc, Game.succProbability_pure_true], ?_, ?_, ?_⟩
  · rw [advantage,
      eval_exec_real_corruptVerifierEnv _ _ _ _ _ _ _ _ (isValidYesDist_witness κ),
      exec_fnizk_corruptVerifierEnv_eq _ _ _ _ _ _ _ _ _ (isValidYesDist_witness κ),
      hacc, hsimY, Game.advantage_self]
  · rw [hsimY, hsimN, Game.advantage_self]
  · rw [advantage, exec_real_corruptProverEnv_eq,
      eval_exec_fnizk_corruptProverEnv_eq_pure_false _ _ _ _ _ _ _ _ _ (isFalseNoDist_witness κ),
      hsimN]
    exact Game.advantage_pure_of_ne (by decide)

/-- Closed non-vacuous witness showing exact `1 = 1 + 0 + 0` tightness for `eps_1`
(`noneProofSim` fails corrupted-verifier emulation). -/
example (κ : ℕ) :
    (unboundedDecideScheme witnessRel (fun _ => 0)).acceptProbOn
        (fun _ => 1) (fun _ => 0) witnessDYes κ = 1 ∧
      advantage ((unboundedDecideScheme witnessRel (fun _ => 0)).toProtocol
          witnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0))
        (fnizk 1 witnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0)).toProtocol
        (dummyAdversary 2 _ _) noneProofSim {1}
        (corruptVerifierEnv (fun _ => 1) (fun _ => 0)
          (unboundedDecideScheme witnessRel (fun _ => 0)) witnessDYes) κ [] = 1 ∧
      Game.advantage
        (simAcceptGame witnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0)
          (unboundedDecideScheme witnessRel (fun _ => 0)) noneProofSim
          (fun k => Prod.fst <$> witnessDYes k) κ).eval
        (simAcceptGame witnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0)
          (unboundedDecideScheme witnessRel (fun _ => 0)) noneProofSim witnessDNo κ).eval = 0 ∧
      advantage ((unboundedDecideScheme witnessRel (fun _ => 0)).toProtocol
          witnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0))
        (fnizk 1 witnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0)).toProtocol
        (dummyAdversary 2 _ _) (unboundedDecideSim witnessRel (fun _ => 0)) {0}
        (corruptProverEnv witnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0)
          noneProofSim witnessDNo) κ [] = 0 := by
  have hsp (k : ℕ) (s : List Bool) :
      simProve witnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0) noneProofSim k s = pure none := by
    uc_norm [simProve, noneProofSim, liftNet]
  have hacc : ((unboundedDecideScheme witnessRel (fun _ => 0)).acceptGameOn
      (fun _ => 1) (fun _ => 0) witnessDYes κ).eval = PMF.pure true := by
    simp [PlainNIZKScheme.acceptGameOn, unboundedDecideScheme, witnessDYes, witnessRel]
  have hsimY : (simAcceptGame witnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0)
      (unboundedDecideScheme witnessRel (fun _ => 0)) noneProofSim
      (fun k => Prod.fst <$> witnessDYes k) κ).eval = PMF.pure false := by
    simp [simAcceptGame, simAcceptDist, hsp, witnessDYes]
  have hsimN : (simAcceptGame witnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0)
      (unboundedDecideScheme witnessRel (fun _ => 0)) noneProofSim witnessDNo κ).eval =
      PMF.pure false := by
    simp [simAcceptGame, simAcceptDist, hsp, witnessDNo]
  refine ⟨by rw [PlainNIZKScheme.acceptProbOn, hacc, Game.succProbability_pure_true], ?_, ?_, ?_⟩
  · rw [advantage,
      eval_exec_real_corruptVerifierEnv _ _ _ _ _ _ _ _ (isValidYesDist_witness κ),
      exec_fnizk_corruptVerifierEnv_eq _ _ _ _ _ _ _ _ _ (isValidYesDist_witness κ),
      hacc, hsimY]
    exact Game.advantage_pure_of_ne (by decide)
  · rw [hsimY, hsimN, Game.advantage_self]
  · rw [advantage, exec_real_corruptProverEnv_eq,
      eval_exec_fnizk_corruptProverEnv_eq_pure_false _ _ _ _ _ _ _ _ _ (isFalseNoDist_witness κ),
      hsimN, Game.advantage_self]

/-- Closed non-vacuous witness instantiating `acceptProbOn_le_of_indistinguishableWithin` on
`witnessRel`, `witnessDYes`, and `witnessDNo` (with trivial error ceiling `1` for all three
unconstrained games). -/
example (κ : ℕ) :
    (unboundedDecideScheme witnessRel (fun _ => 0)).acceptProbOn
        (fun _ => 1) (fun _ => 0) witnessDYes κ ≤
      (1 : ℝ≥0) + 1 + 1 :=
  acceptProbOn_le_of_indistinguishableWithin
    (unboundedDecideScheme witnessRel (fun _ => 0))
    witnessRel (fun _ => 1) (fun _ => 0) (fun _ => 0)
    constProofSim (unboundedDecideSim witnessRel (fun _ => 0))
    witnessDYes witnessDNo (κ := κ) (pDY := 0) (pDN := 0) (pV := 0) (tS := 0) []
    (isValidYesDist_witness κ) (isFalseNoDist_witness κ)
    (.pure _ 0) (.pure _ 0) (fun _ _ => .pure _ 0) (constProofSim_isBounded κ {1})
    (ε₁ := fun _ _ => 1) (ε_lang := fun _ _ => 1) (ε₀ := fun _ _ => 1)
    (fun _ _ _ _ => Game.advantage_le_one _ _)
    (fun _ _ _ _ => Game.advantage_le_one _ _)
    (fun _ _ _ _ => Game.advantage_le_one _ _)

end Cslib.Crypto.Protocols.UC
