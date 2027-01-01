/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Signature
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Tactic.SuppCases

/-!
# Statistical Call-Bounded Plain-Model Impossibility for Ideal UC Signatures (`fsig`)

This module defines a plain-model two-party signature protocol wrapper (`PlainSigScheme.toProtocol`)
matching the pull-port `(SigInput, SigOutput)` interface of `fsig`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/Signature.lean`) and proves original quantitative
lower bounds and statistical impossibility theorems at `C = empty` (honest signer `0` and honest
verifier `1`) in the library's static-corruption, call-bounded, statistical UC execution model
(`CslibFrontier/Crypto/Protocols/UC/Execution.lean`).

## Computational vs. statistical UC realization of `fsig`

In the *computational* (PPT) UC model, an EUF-CMA signature scheme *does* realize `fsig` in the
plain model when the environment `Z` copies `pk` from signer `0`'s `pollKey` into verifier `1`'s
`verify pk msg sig` (Canetti, ePrint 2003/239, Section 2.3; formalized computationally via
`sig_emulatesOn` in `CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature/Realize.lean`).

By contrast, in the library's *statistical*, call-bounded UC execution model (`UC.Realizes`,
`UC.RealizesWithin`, `UC.EmulatesDummyWithin`), local computation between oracle calls is unbounded
and budgets count only external queries plus private coin draws. Even though `toProtocol` always
registers signer `0`'s own sampled public key `pk0` (no network substitution of keys, signatures,
or verdicts), a constant-call-budget environment `forgePredictEnv guess msg` (call budget `6`, `0`
private coin draws) never asks signer `0` to sign and instead queries
`1.verify pk (msg kappa) (guess pk)` for an optimal deterministic predictor
`guess : List Bool -> List Bool`. By the first-moment method, some `guess` achieves real
acceptance probability at least `scheme.correctProb kappa (msg kappa)`, whereas against `fsig` every
simulator `S` (even unbounded) forces acceptance probability identically `0`. This refutes
statistical call-bounded `UC.Realizes`, not computational EUF-CMA realization.

## Honest scope and model boundaries

- `UC.EmulatesDummyWithin`, `UC.RealizesWithin`, and `UC.Realizes` are statistical, call-bounded
  notions: local computation is unbounded and budgets count external queries plus private coin
  samples, not polynomial running time.
- Simulators receive the static corruption set `C` (here `C = empty`) and are fixed before the
  environment is chosen; environment-dependent simulators are not covered.
- `PlainSigScheme.toProtocol` uses authenticated own-key delivery: `deliverKeyGen` registers signer
  `0`'s own sampled `pk0`, and `deliverSign` / `deliverVerify` only release values computed by
  signer `0` and verifier `1`.
- Closed non-vacuous `private example` witnesses instantiate `constSigScheme` (`correctProb = 1`),
  `halfSigScheme` (`correctProb = 1/2`, explicitly proving `0 < 1/2 < 1`), and `rejectSigScheme`
  (`correctProb = 0`, matching the exact `0` baseline of `fsig`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.PlainSigScheme`, `PlainSigScheme.correctGame`,
  `PlainSigScheme.correctProb`: plain-model signature scheme interface and correctness game.
* `Cslib.Crypto.Protocols.UC.PlainSigNetQ`, `PlainSigNetR`, `PlainSigState`, `plainSigOnInput`,
  `plainSigOnNet`, `PlainSigScheme.toProtocol`: own-key pull-port UC protocol wrapper matching
  `fsig`.
* `Cslib.Crypto.Protocols.UC.honestSigEnv`: honest relaying environment at `C = empty`.
* `Cslib.Crypto.Protocols.UC.sigForgeEnv`, `forgePredictEnv`: generic no-sign forgery environment
  and constant-budget statistical predictor environment at `C = empty`.
* `Cslib.Crypto.Protocols.UC.constSigScheme`, `halfSigScheme`: concrete witness schemes with
  `correctProb = 1` and `correctProb = 1/2` (reused by `Signature.TypedPush`).

## Main results

* `Cslib.Crypto.Protocols.UC.PlainSigScheme.toProtocol_isBounded`,
  `PlainSigScheme.toProtocol_polyBounded`: per-activation and polynomial protocol call budgets.
* `Cslib.Crypto.Protocols.UC.isQueryBounded_honestSigEnv`,
  `eval_exec_honestSigEnv_toProtocol`: honest relaying call budget (`9`) and exact correctness law.
* `Cslib.Crypto.Protocols.UC.isQueryBounded_sigForgeEnv`, `isExtQueryBounded_sigForgeEnv`,
  `eval_exec_fsig_sigForgeEnv_eq_pure_false`, `succProbability_exec_fsig_sigForgeEnv_eq_zero`:
  forgery environment budgets and exact zero ideal acceptance against `fsig`.
* `Cslib.Crypto.Protocols.UC.isQueryBounded_forgePredictEnv`, `isExtQueryBounded_forgePredictEnv`,
  `eval_exec_real_forgePredictEnv`, `exists_sigPredictor`, `correctProb_le_advantage`,
  `not_emulatesDummyWithin_fsig`, `not_realizesWithin_fsig`, `not_realizes_fsig`:
  statistical call-bounded trade-off and impossibility for `toProtocol`.

## References

* R. Canetti, *Universally Composable Signature, Certification, and Authentication*, 2004
  (Cryptology ePrint Archive, Report 2003/239, August 15 revision), Sections 2.2 and 2.3.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework and static
  corruptions.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Plain-model signature scheme and own-key pull-port protocol wrapper -/

/-- Plain-model two-party signature scheme with signer secret state `SK` and bit-list public
keys, messages, and signatures matching `fsig`. -/
structure PlainSigScheme (SK : Type) : Type where
  /-- Key-generation sampler outputting `(pk, sk)`. -/
  keyGen : ℕ → ProbComp (List Bool × SK)
  /-- Signing sampler taking `(sk, msg)` and outputting `sig`. -/
  sign : ℕ → SK → List Bool → ProbComp (List Bool)
  /-- Verification sampler taking `(pk, msg, sig)` and outputting a Boolean verdict. -/
  verify : ℕ → List Bool → List Bool → List Bool → ProbComp Bool

/-- Honest key-generation, signing, and verification game for `scheme` on message `msg`. -/
noncomputable def PlainSigScheme.correctGame {SK : Type} (scheme : PlainSigScheme SK)
    (κ : ℕ) (msg : List Bool) : Game :=
  ProbComp.eval do
    let (pk, sk) ← scheme.keyGen κ
    let sig ← scheme.sign κ sk msg
    scheme.verify κ pk msg sig

/-- Honest signature correctness probability of `scheme` at parameter `kappa` on `msg`. -/
noncomputable def PlainSigScheme.correctProb {SK : Type} (scheme : PlainSigScheme SK)
    (κ : ℕ) (msg : List Bool) : ℝ≥0 :=
  Game.succProbability (scheme.correctGame κ msg)

/-- Network queries for the own-key plain-model signature protocol wrapper. -/
inductive PlainSigNetQ : Type
  | readPendingKeyGen
  | deliverKeyGen
  | readPendingSign
  | deliverSign
  | readPendingVerify
  | deliverVerify
  deriving DecidableEq, Repr

/-- Network replies for the own-key plain-model signature protocol wrapper. -/
inductive PlainSigNetR : Type
  | pendingKeyGen (pk? : Option (List Bool))
  | pendingSign (msg? : Option (List Bool))
  | pendingVerify (req? : Option (List Bool × List Bool × List Bool))
  | ack
  deriving DecidableEq, Repr

/-- Machine state of `PlainSigScheme.toProtocol`. -/
structure PlainSigState (SK : Type) : Type where
  /-- Signer `0`'s secret key, latched when `keyGen` is submitted. -/
  sk : Option SK := none
  /-- Registered public key returned by signer `0`'s `pollKey`. -/
  vk : Option (List Bool) := none
  /-- Pending public key generated by signer `0` awaiting network delivery. -/
  pendingKeyGen : Option (List Bool) := none
  /-- Pending `(msg, sig)` awaiting network delivery. -/
  pendingSign : Option (List Bool × List Bool) := none
  /-- Last delivered signature returned by signer `0`'s `pollSign`. -/
  sigOut : Option (List Bool) := none
  /-- Pending `(pk, msg, sig, ok)` awaiting network delivery. -/
  pendingVerify : Option (List Bool × List Bool × List Bool × Bool) := none
  /-- Last delivered verdict returned by verifier `1`'s `pollVerify`. -/
  verifyOut : Option Bool := none

/-- Party-port transition of `PlainSigScheme.toProtocol`. -/
def plainSigOnInput {SK : Type} (scheme : PlainSigScheme SK) (κ : ℕ) (i : Fin 2) (x : SigInput)
    (s : PlainSigState SK) : ProbComp (Option SigOutput × PlainSigState SK) :=
  if i = 0 then
    match x with
    | .keyGen =>
      if s.vk.isNone && s.pendingKeyGen.isNone then do
        let (pk0, sk0) ← scheme.keyGen κ
        pure (none, { s with sk := some sk0, pendingKeyGen := some pk0 })
      else pure (none, s)
    | .pollKey => pure (s.vk.map .key, s)
    | .sign msg =>
      match s.sk with
      | some sk0 =>
        if s.vk.isSome && s.pendingSign.isNone then do
          let sig ← scheme.sign κ sk0 msg
          pure (none, { s with pendingSign := some (msg, sig), sigOut := none })
        else pure (none, s)
      | none => pure (none, s)
    | .pollSign => pure (s.sigOut.map .signature, s)
    | _ => pure (none, s)
  else
    match x with
    | .verify pk msg sig =>
      if s.pendingVerify.isNone then do
        let ok ← scheme.verify κ pk msg sig
        pure (none, { s with pendingVerify := some (pk, msg, sig, ok), verifyOut := none })
      else pure (none, s)
    | .pollVerify => pure (s.verifyOut.map .verified, s)
    | _ => pure (none, s)

/-- Pure network transition of `PlainSigScheme.toProtocol`: `deliverKeyGen` registers signer `0`'s
own sampled `pk0`, and `deliverSign` / `deliverVerify` release locally computed outputs. -/
def plainSigOnNet {SK : Type} (q : PlainSigNetQ) (s : PlainSigState SK) :
    PlainSigNetR × PlainSigState SK :=
  match q with
  | .readPendingKeyGen => (.pendingKeyGen s.pendingKeyGen, s)
  | .deliverKeyGen =>
    match s.pendingKeyGen with
    | some pk0 =>
      if s.vk.isNone then (.ack, { s with vk := some pk0, pendingKeyGen := none })
      else (.ack, s)
    | none => (.ack, s)
  | .readPendingSign => (.pendingSign (s.pendingSign.map Prod.fst), s)
  | .deliverSign =>
    match s.pendingSign with
    | some (_, sig) => (.ack, { s with pendingSign := none, sigOut := some sig })
    | none => (.ack, s)
  | .readPendingVerify =>
    (.pendingVerify (s.pendingVerify.map fun (pk, m, sg, _) => (pk, m, sg)), s)
  | .deliverVerify =>
    match s.pendingVerify with
    | some (_, _, _, ok) => (.ack, { s with pendingVerify := none, verifyOut := some ok })
    | none => (.ack, s)

/-- Plain-model signature protocol wrapper with authenticated own-key delivery matching `fsig`'s
`(SigInput, SigOutput)` interface. -/
def PlainSigScheme.toProtocol {SK : Type} (scheme : PlainSigScheme SK) :
    Protocol 2 SigInput SigOutput PlainSigNetQ PlainSigNetR :=
  fun κ _ =>
    { State := PlainSigState SK
      init := pure {}
      handle := fun q s =>
        match q with
        | .inl (i, x) => ProbOracleComp.sample (plainSigOnInput scheme κ i x s)
        | .inr nq => pure (plainSigOnNet nq s) }

/-! ### Protocol call budgets -/

private theorem plainSigOnInput_isQueryBounded {SK : Type} (scheme : PlainSigScheme SK)
    {κ bKG bS bV : ℕ} (i : Fin 2) (x : SigInput) (s : PlainSigState SK)
    (hKG : (scheme.keyGen κ).IsQueryBounded bKG)
    (hS : ∀ sk m, (scheme.sign κ sk m).IsQueryBounded bS)
    (hV : ∀ pk m sg, (scheme.verify κ pk m sg).IsQueryBounded bV) :
    (plainSigOnInput scheme κ i x s).IsQueryBounded (max bKG (max bS bV)) := by
  have hp : ∀ y : Option SigOutput × PlainSigState SK, (pure y : ProbComp _).IsQueryBounded 0 :=
    fun y => .pure y 0
  dsimp only [plainSigOnInput]
  by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] <;> cases x <;> dsimp only
  · split_ifs
    · exact (hKG.bind fun _ => hp _).mono (by omega)
    · exact .pure _ _
  · exact .pure _ _
  · rcases s.sk with _ | sk0
    · exact .pure _ _
    · split_ifs
      · exact ((hS sk0 _).bind fun _ => hp _).mono (by omega)
      · exact .pure _ _
  · exact .pure _ _
  · exact .pure _ _
  · exact .pure _ _
  · exact .pure _ _
  · exact .pure _ _
  · exact .pure _ _
  · exact .pure _ _
  · split_ifs
    · exact ((hV _ _ _).bind fun _ => hp _).mono (by omega)
    · exact .pure _ _
  · exact .pure _ _

/-- Per-activation call budget for `scheme.toProtocol`. -/
theorem PlainSigScheme.toProtocol_isBounded {SK : Type} (scheme : PlainSigScheme SK)
    {bKG bS bV : ℕ} (κ : ℕ) (C : Finset (Fin 2))
    (hKG : (scheme.keyGen κ).IsQueryBounded bKG)
    (hS : ∀ sk m, (scheme.sign κ sk m).IsQueryBounded bS)
    (hV : ∀ pk m sg, (scheme.verify κ pk m sg).IsQueryBounded bV) :
    (scheme.toProtocol κ C).IsBounded (max bKG (max bS bV)) := by
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | nq
  · exact Machine.isQueryBounded_sample (plainSigOnInput_isQueryBounded scheme i x s hKG hS hV)
  · exact OracleComp.IsCostBounded.pure _ _

/-- Polynomial call budget for `scheme.toProtocol`. -/
theorem PlainSigScheme.toProtocol_polyBounded {SK : Type} (scheme : PlainSigScheme SK)
    {pKG pS pV : Polynomial ℕ}
    (hKG : ∀ κ, (scheme.keyGen κ).IsQueryBounded (pKG.eval κ))
    (hS : ∀ κ sk m, (scheme.sign κ sk m).IsQueryBounded (pS.eval κ))
    (hV : ∀ κ pk m sg, (scheme.verify κ pk m sg).IsQueryBounded (pV.eval κ)) :
    scheme.toProtocol.PolyBounded (pKG + pS + pV) := fun κ C =>
  (scheme.toProtocol_isBounded κ C (hKG κ) (hS κ) (hV κ)).mono (by
    simp only [Polynomial.eval_add]
    omega)

/-! ### Private stepping and query-budget helpers -/

private def plainSigRouterState {SK : Type} (scheme : PlainSigScheme SK)
    (κ : ℕ) (s : PlainSigState SK) :
    (corruptRouter (∅ : Finset (Fin 2)) (scheme.toProtocol κ ∅)).State := s

private theorem runFrom_plain_inl {SK : Type} (scheme : PlainSigScheme SK)
    (κ : ℕ) (i : Fin 2) (x : SigInput)
    (k : Option SigOutput → ProbOracleComp
      (protocolSpec 2 SigInput SigOutput
        (RoutedNetQ 2 SigInput PlainSigNetQ) (RoutedNetR SigOutput PlainSigNetR)) Bool)
    (s : PlainSigState SK) :
    Machine.closeEval
      ((corruptRouter (∅ : Finset (Fin 2)) (scheme.toProtocol κ ∅)).runFrom
        (queryParty i x >>= k) (plainSigRouterState scheme κ s)) =
      (plainSigOnInput scheme κ i x s).eval.bind fun (out, s') =>
        Machine.closeEval
          ((corruptRouter (∅ : Finset (Fin 2)) (scheme.toProtocol κ ∅)).runFrom
            (k out) (plainSigRouterState scheme κ s')) := by
  rw [queryParty, Machine.closeEval_runFrom_query_bind,
    corruptRouter_handle_inl_of_notMem ∅ _ (Finset.notMem_empty i)]
  change (Machine.closeEval (ProbOracleComp.sample (plainSigOnInput scheme κ i x s))).bind _ = _
  simp only [Machine.closeEval, Machine.closeProgram_sample]
  rfl

private theorem runFrom_plain_inr {SK : Type} (scheme : PlainSigScheme SK)
    (κ : ℕ) (nq : PlainSigNetQ)
    (k : RoutedNetR SigOutput PlainSigNetR → ProbOracleComp
      (protocolSpec 2 SigInput SigOutput
        (RoutedNetQ 2 SigInput PlainSigNetQ) (RoutedNetR SigOutput PlainSigNetR)) Bool)
    (s : PlainSigState SK) :
    Machine.closeEval
      ((corruptRouter (∅ : Finset (Fin 2)) (scheme.toProtocol κ ∅)).runFrom
        (queryAdv (.inr nq) >>= k) (plainSigRouterState scheme κ s)) =
      Machine.closeEval
        ((corruptRouter (∅ : Finset (Fin 2)) (scheme.toProtocol κ ∅)).runFrom
          (k (.inr (plainSigOnNet nq s).1))
          (plainSigRouterState scheme κ (plainSigOnNet nq s).2)) := by
  rw [queryAdv, Machine.closeEval_runFrom_query_bind, corruptRouter_handle_inr_inr]
  exact PMF.pure_bind _ _

/-! ### Honest relaying environment and exact correctness -/

/-- Honest relaying environment at `C = empty`: generates and delivers signer `0`'s key, requests
and delivers a signature on `msg kappa`, asks verifier `1` to verify `(pkOut, msg kappa, sig)`,
delivers the verdict, and returns it. -/
def honestSigEnv (msg : ℕ → List Bool) :
    Environment 2 SigInput SigOutput
      (RoutedNetQ 2 SigInput PlainSigNetQ) (RoutedNetR SigOutput PlainSigNetR) :=
  fun κ _ => do
    let _ ← queryParty 0 .keyGen
    let _ ← queryAdv (.inr .deliverKeyGen)
    let outK ← queryParty 0 .pollKey
    match outK with
    | some (.key pkOut) =>
      let _ ← queryParty 0 (.sign (msg κ))
      let _ ← queryAdv (.inr .deliverSign)
      let outS ← queryParty 0 .pollSign
      match outS with
      | some (.signature sig) =>
        let _ ← queryParty 1 (.verify pkOut (msg κ) sig)
        let _ ← queryAdv (.inr .deliverVerify)
        let outV ← queryParty 1 .pollVerify
        match outV with
        | some (.verified ok) => return ok
        | _ => return false
      | _ => return false
    | _ => return false

/-- Total call budget `9` for `honestSigEnv msg` (which also bounds external calls). -/
theorem isQueryBounded_honestSigEnv (msg : ℕ → List Bool) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (honestSigEnv msg κ z) 9 := by
  dsimp only [honestSigEnv, queryParty, queryAdv, ProbOracleComp.query]
  refine OracleComp.IsCostBounded.liftBind (Sum.inr _) _ 8 fun _ =>
    OracleComp.IsCostBounded.liftBind (Sum.inr _) _ 7 fun _ =>
    OracleComp.IsCostBounded.liftBind (Sum.inr _) _ 6 fun outK => ?_
  rcases outK with _ | (_ | _ | _)
  · exact .pure _ _
  · refine OracleComp.IsCostBounded.liftBind (Sum.inr _) _ 5 fun _ =>
      OracleComp.IsCostBounded.liftBind (Sum.inr _) _ 4 fun _ =>
      OracleComp.IsCostBounded.liftBind (Sum.inr _) _ 3 fun outS => ?_
    rcases outS with _ | (_ | _ | _)
    · exact .pure _ _
    · exact .pure _ _
    · refine OracleComp.IsCostBounded.liftBind (Sum.inr _) _ 2 fun _ =>
        OracleComp.IsCostBounded.liftBind (Sum.inr _) _ 1 fun _ =>
        OracleComp.IsCostBounded.liftBind (Sum.inr _) _ 0 fun outV => ?_
      rcases outV with _ | (_ | _ | _) <;> exact .pure _ _
    · exact .pure _ _
  · exact .pure _ _
  · exact .pure _ _

/-- Exact honest-relaying execution law for `scheme.toProtocol`. -/
theorem eval_exec_honestSigEnv_toProtocol {SK : Type} (scheme : PlainSigScheme SK)
    (msg : ℕ → List Bool) (κ : ℕ) (z : List Bool) :
    (exec scheme.toProtocol (dummyAdversary 2 _ _) ∅ (honestSigEnv msg) κ z).eval =
      scheme.correctGame κ (msg κ) := by
  rw [exec_dummyAdversary, Machine.run, Machine.link]
  uc_norm
  rw [show (corruptRouter (∅ : Finset (Fin 2)) (scheme.toProtocol κ ∅)).init =
      pure (plainSigRouterState scheme κ {}) from rfl,
    ProbComp.eval_pure, PMF.pure_bind]
  change (Machine.closeEval _).map Prod.fst = _
  dsimp only [honestSigEnv, PlainSigScheme.correctGame]
  rw [runFrom_plain_inl]
  simp only [plainSigOnInput, ↓reduceIte, Option.isNone_none, Bool.and_self,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨pk0, sk0⟩ => ?_)
  rw [runFrom_plain_inr]
  simp only [plainSigOnNet, Option.isNone_none, ↓reduceIte]
  rw [runFrom_plain_inl]
  simp only [plainSigOnInput, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind, Option.map_some]
  rw [runFrom_plain_inl]
  simp only [plainSigOnInput, ↓reduceIte, Option.isSome_some, Option.isNone_none, Bool.and_self,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun sig => ?_)
  rw [runFrom_plain_inr]
  dsimp only [plainSigOnNet]
  rw [runFrom_plain_inl]
  simp only [plainSigOnInput, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind, Option.map_some]
  rw [runFrom_plain_inl]
  simp only [plainSigOnInput, show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte,
    Option.isNone_none, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind,
    PMF.pure_bind]
  have htail : ∀ ok : Bool,
      PMF.map Prod.fst (Machine.closeEval
        ((corruptRouter (∅ : Finset (Fin 2)) (scheme.toProtocol κ ∅)).runFrom
          (do
            let _ ← queryAdv (.inr .deliverVerify)
            let outV ← queryParty 1 .pollVerify
            match outV with
            | some (.verified b) => pure b
            | _ => pure false)
          (plainSigRouterState scheme κ
            { sk := some sk0, vk := some pk0, sigOut := some sig,
              pendingVerify := some (pk0, msg κ, sig, ok) }))) = PMF.pure ok := fun ok => by
    rw [runFrom_plain_inr]
    dsimp only [plainSigOnNet]
    rw [runFrom_plain_inl]
    simp only [plainSigOnInput, show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte,
      ProbComp.eval_pure, PMF.pure_bind, Option.map_some, Machine.runFrom_pure,
      Machine.closeEval_pure, PMF.pure_map]
  exact (congrArg (PMF.bind _) (funext htail)).trans (PMF.bind_pure _)

/-! ### Generic no-sign forgery environment and exact zero ideal bound for `fsig` -/

/-- Generic two-phase forgery environment at `C = empty`: never calls `0.sign`, asks `0.keyGen`,
forwards `keyDelivery a`, polls `0.pollKey` to get `pk`, samples `(msg, sig) <- forge kappa a pk`,
asks `1.verify pk msg sig`, forwards `verifyDelivery`, and returns the verdict from `1.pollVerify`.
-/
def sigForgeEnv {AdvQ AdvR AState : Type}
    (sampleAdv : ℕ → List Bool → ProbComp AState)
    (keyDelivery : AState → AdvQ)
    (forge : ℕ → AState → List Bool → ProbComp (List Bool × List Bool))
    (verifyDelivery : AdvQ) :
    Environment 2 SigInput SigOutput AdvQ AdvR :=
  fun κ z => do
    let a ← ProbOracleComp.sample (sampleAdv κ z)
    let _ ← queryParty 0 .keyGen
    let _ ← queryAdv (keyDelivery a)
    let outK ← queryParty 0 .pollKey
    match outK with
    | some (.key pk) =>
      let (msg, sig) ← ProbOracleComp.sample (forge κ a pk)
      let _ ← queryParty 1 (.verify pk msg sig)
      let _ ← queryAdv verifyDelivery
      let outV ← queryParty 1 .pollVerify
      match outV with
      | some (.verified ok) => return ok
      | _ => return false
    | _ => return false

/-- Total call budget `bA + bF + 6` for `sigForgeEnv`. -/
theorem isQueryBounded_sigForgeEnv {AdvQ AdvR AState : Type}
    {sampleAdv : ℕ → List Bool → ProbComp AState}
    {keyDelivery : AState → AdvQ}
    {forge : ℕ → AState → List Bool → ProbComp (List Bool × List Bool)}
    {verifyDelivery : AdvQ}
    {κ bA bF : ℕ} (z : List Bool)
    (hA : (sampleAdv κ z).IsQueryBounded bA)
    (hF : ∀ a pk, (forge κ a pk).IsQueryBounded bF) :
    OracleComp.IsQueryBounded
      (sigForgeEnv (AdvR := AdvR) sampleAdv keyDelivery forge verifyDelivery κ z)
      (bA + bF + 6) := by
  dsimp only [sigForgeEnv, queryParty, queryAdv, ProbOracleComp.query]
  have h1 : OracleComp.IsQueryBounded
      (ProbOracleComp.sample (spec := execSpec 2 SigInput SigOutput AdvQ AdvR)
        (sampleAdv κ z)) bA :=
    Machine.isQueryBounded_sample hA
  refine (h1.bind (m := bF + 6) fun a => ?_).mono (by omega)
  refine OracleComp.IsCostBounded.liftBind (Sum.inr _) _ (bF + 5) fun _ =>
    OracleComp.IsCostBounded.liftBind (Sum.inr _) _ (bF + 4) fun _ =>
    OracleComp.IsCostBounded.liftBind (Sum.inr _) _ (bF + 3) fun outK => ?_
  rcases outK with _ | (_ | _ | _)
  · exact OracleComp.IsCostBounded.pure _ _
  · refine ((Machine.isQueryBounded_sample (hF a _)).bind (m := 3) fun _ => ?_).mono (by omega)
    refine OracleComp.IsCostBounded.liftBind (Sum.inr _) _ 2 fun _ =>
      OracleComp.IsCostBounded.liftBind (Sum.inr _) _ 1 fun _ =>
      OracleComp.IsCostBounded.liftBind (Sum.inr _) _ 0 fun outV => ?_
    rcases outV with _ | (_ | _ | _) <;> exact OracleComp.IsCostBounded.pure _ _
  · exact OracleComp.IsCostBounded.pure _ _
  · exact OracleComp.IsCostBounded.pure _ _

/-- External query budget `6` for `sigForgeEnv` (independent of private coin draws). -/
theorem isExtQueryBounded_sigForgeEnv {AdvQ AdvR AState : Type}
    (sampleAdv : ℕ → List Bool → ProbComp AState)
    (keyDelivery : AState → AdvQ)
    (forge : ℕ → AState → List Bool → ProbComp (List Bool × List Bool))
    (verifyDelivery : AdvQ)
    (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded
      (sigForgeEnv (AdvR := AdvR) sampleAdv keyDelivery forge verifyDelivery κ z) 6 := by
  dsimp only [sigForgeEnv, queryParty, queryAdv]
  refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
    ProbOracleComp.isCostBounded_query_bind (n := 5) fun _ =>
    ProbOracleComp.isCostBounded_query_bind (n := 4) fun _ =>
    ProbOracleComp.isCostBounded_query_bind (n := 3) fun outK => ?_
  rcases outK with _ | (_ | _ | _)
  · exact OracleComp.IsCostBounded.pure _ _
  · refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
      ProbOracleComp.isCostBounded_query_bind (n := 2) fun _ =>
      ProbOracleComp.isCostBounded_query_bind (n := 1) fun _ =>
      ProbOracleComp.isCostBounded_query_bind (n := 0) fun outV => ?_
    rcases outV with _ | (_ | _ | _) <;> exact OracleComp.IsCostBounded.pure _ _
  · exact OracleComp.IsCostBounded.pure _ _
  · exact OracleComp.IsCostBounded.pure _ _

private structure SigForgeInv (s : SigState) : Prop where
  honest : s.signerCorrupt = false
  noSigned : s.signedPairs = []
  noPendingSign : s.pendingSign = none
  pendingVerifyVk : ∀ pk msg sig, s.pendingVerify = some (pk, msg, sig) → s.vk = some pk
  notAccepted : s.verifyOut ≠ some true

private theorem SigForgeInv.onBackdoor {s : SigState} (hs : SigForgeInv s) (q : SigBackQ) :
    SigForgeInv (fsigOnBackdoor q s).2 := by
  cases q with
  | pollKeyGen | pollSign | pollVerify => exact hs
  | deliverKeyGen pk =>
    rcases fsigOnBackdoor_deliverKeyGen pk s with he | ⟨-, hacc, he⟩
    · exact he.symm ▸ hs
    · exact he.symm ▸ ⟨hs.honest, hs.noSigned, hs.noPendingSign,
        fun _ _ _ hp => absurd (hs.pendingVerifyVk _ _ _ hp)
          (by simp [SigState.vk_none_of_acceptsKey hacc]),
        hs.notAccepted⟩
  | deliverSign sig =>
    rcases fsigOnBackdoor_deliverSign sig s with he | ⟨_, hp, -, -⟩
    · exact he.symm ▸ hs
    · exact nomatch hs.noPendingSign.symm.trans hp
  | deliverVerify ok =>
    rcases fsigOnBackdoor_deliverVerify ok s with ⟨-, he⟩ | ⟨pk, msg, sig, hp, he⟩
    · exact he.symm ▸ hs
    · have hfalse :=
        SigState.verdict_of_unsigned (msg := msg) (sig := sig) (hs.pendingVerifyVk pk msg sig hp)
          hs.honest (by simp [hs.noSigned]) ok
      exact he.symm ▸ ⟨hs.honest, hs.noSigned, hs.noPendingSign, by simp, by simp [hfalse]⟩

private def fsigSt {AdvQ AdvR : Type}
    (S : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR AdvQ AdvR)
    (κ : ℕ) (sA : (S κ ∅).State) (sP : SigState) :
    (execMachine fsig.toProtocol S κ ∅).State := (sA, sP)

private theorem fsig_adv_step_inv {AdvQ AdvR : Type}
    (S : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR AdvQ AdvR)
    (κ : ℕ) (aq : AdvQ) (sA : (S κ ∅).State) (sP : SigState)
    {r : AdvR} {sA' : (S κ ∅).State} {sP' : SigState}
    (hr : (r, fsigSt S κ sA' sP') ∈ (Machine.closeEval
      (((execMachine fsig.toProtocol S κ ∅).handle (.inr aq)).run
        (fsigSt S κ sA sP))).support)
    (hs : SigForgeInv sP) : SigForgeInv sP' := by
  rw [execMachine_handle_inr, Machine.closeEval_map] at hr
  supp_cases hr with ⟨⟨⟨_, _⟩, sP''⟩, hz, heq⟩
  cases heq
  rw [closeEval_runFrom_liftNet] at hz
  refine ProbOracleComp.runWith_invariant
    (oracle := fun q t => Machine.closeEval
      (((corruptRouter (∅ : Finset (Fin 2)) (fsig.toProtocol κ ∅)).handle (.inr q)).run t))
    (invariant := SigForgeInv) (fun q t ht _ t' hy => ?_) (((S κ ∅).handle aq).run sA) sP hs
    _ sP'' hz
  rcases q with ⟨i, _⟩ | bq
  · rw [corruptRouter_handle_inr_inl_of_notMem ∅ (fsig.toProtocol κ ∅) (Finset.notMem_empty i),
      StateT.run_pure, Machine.closeEval_pure] at hy
    exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hy)).2 ▸ ht
  · rw [corruptRouter_handle_inr_inr] at hy
    change _ ∈ (Machine.closeEval
      (pure (Sum.inr (fsigOnBackdoor bq t).1, (fsigOnBackdoor bq t).2))).support at hy
    rw [Machine.closeEval_pure] at hy
    exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hy)).2 ▸ ht.onBackdoor bq

private theorem fsig_party_step {AdvQ AdvR : Type}
    (S : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR AdvQ AdvR)
    (κ : ℕ) (i : Fin 2) (x : SigInput) {α : Type}
    (k : Option SigOutput → ProbOracleComp (execSpec 2 SigInput SigOutput AdvQ AdvR) α)
    (sA : (S κ ∅).State) (sP : SigState) :
    Machine.closeEval ((execMachine fsig.toProtocol S κ ∅).runFrom
        (queryParty i x >>= k) (fsigSt S κ sA sP)) =
      Machine.closeEval ((execMachine fsig.toProtocol S κ ∅).runFrom
        (k (fsigOnInput i x sP).1) (fsigSt S κ sA (fsigOnInput i x sP).2)) := by
  refine Machine.closeEval_runFrom_query_pure _ (.inl (i, x)) (fsigSt S κ sA sP) _ _ k ?_
  rw [execMachine_handle_inl_of_notMem fsig.toProtocol S κ ∅ (Finset.notMem_empty i),
    Machine.closeEval_map]
  refine (congrArg (PMF.map _) (Machine.closeEval_sample _)).trans ?_
  dsimp only [fsig, IdealFunctionality.toProtocol, StateT.run, fsigSt]
  rw [ProbComp.eval_pure, PMF.pure_map]

/-- Exact ideal-world distribution: against `fsig` at `C = empty`, every simulator `S` (even
unbounded) makes `sigForgeEnv` output `false` with probability `1`. -/
theorem eval_exec_fsig_sigForgeEnv_eq_pure_false {AdvQ AdvR AState : Type}
    (sampleAdv : ℕ → List Bool → ProbComp AState)
    (keyDelivery : AState → AdvQ)
    (forge : ℕ → AState → List Bool → ProbComp (List Bool × List Bool))
    (verifyDelivery : AdvQ)
    (S : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec fsig.toProtocol S ∅
        (sigForgeEnv sampleAdv keyDelivery forge verifyDelivery) κ z).eval = PMF.pure false :=
  Game.succProbability_eq_zero_iff.mp <| Game.succProbability_eq_zero_of_support fun b hb => by
    simp only [exec, Machine.run, Machine.link, Machine.closeProgram_bind,
      Machine.closeProgram_sample, Machine.closeProgram_map, ProbComp.eval_bind,
      ProbComp.eval_map] at hb
    supp_cases hb with ⟨st₀, hst₀, out, hout, rfl⟩
    let sA₀ : (S κ ∅).State := st₀.1
    let sP₀ : SigState := st₀.2
    have hmem := (mem_support_execMachine_init hst₀).2
    simp only [IdealFunctionality.toProtocol, fsig, ProbComp.eval_pure, PMF.support_pure,
      Finset.notMem_empty, decide_false] at hmem
    have hP₀ : sP₀ = { signerCorrupt := false } := Set.mem_singleton_iff.mp hmem
    have hInv₀ : SigForgeInv (fsigOnInput 0 .keyGen sP₀).2 :=
      hP₀ ▸ ⟨rfl, rfl, rfl, by simp [fsigOnInput_zero, SigSlots.onSigner],
        by simp [fsigOnInput_zero, SigSlots.onSigner]⟩
    change out ∈ (Machine.closeEval ((execMachine fsig.toProtocol S κ ∅).runFrom
      (sigForgeEnv sampleAdv keyDelivery forge verifyDelivery κ z)
      (fsigSt S κ sA₀ sP₀))).support at hout
    dsimp only [sigForgeEnv] at hout
    rw [Machine.closeEval_runFrom_sample_bind] at hout
    supp_cases hout with ⟨a, _, hout⟩
    rw [fsig_party_step, queryAdv, Machine.closeEval_runFrom_query_bind] at hout
    supp_cases hout with ⟨⟨_, st₁⟩, hst₁, hout⟩
    let sA₁ : (S κ ∅).State := st₁.1
    let sP₁ : SigState := st₁.2
    have hInv₁ : SigForgeInv sP₁ :=
      fsig_adv_step_inv S κ (keyDelivery a) sA₀ (fsigOnInput 0 .keyGen sP₀).2 hst₁ hInv₀
    change out ∈ (Machine.closeEval ((execMachine fsig.toProtocol S κ ∅).runFrom _
      (fsigSt S κ sA₁ sP₁))).support at hout
    rw [fsig_party_step] at hout
    dsimp only [fsigOnInput_zero, SigSlots.onSigner] at hout
    rcases hvk : sP₁.vk with _ | pk
    · simp only [hvk, Option.map_none, Machine.runFrom_pure, Machine.closeEval_pure] at hout
      exact congrArg Prod.fst ((PMF.mem_support_pure_iff _ _).mp hout)
    · simp only [hvk, Option.map_some, Machine.closeEval_runFrom_sample_bind] at hout
      supp_cases hout with ⟨⟨msg, sig⟩, _, hout⟩
      rw [fsig_party_step, queryAdv, Machine.closeEval_runFrom_query_bind] at hout
      supp_cases hout with ⟨⟨_, st₂⟩, hst₂, hout⟩
      let sA₂ : (S κ ∅).State := st₂.1
      let sP₂ : SigState := st₂.2
      have hInvV : SigForgeInv (fsigOnInput 1 (.verify pk msg sig) sP₁).2 := by
        dsimp only [fsigOnInput_one, SigSlots.onVerifier]
        split_ifs
        · exact ⟨hInv₁.honest, hInv₁.noSigned, hInv₁.noPendingSign,
            fun _ _ _ h => (Prod.mk.inj (Option.some.inj h)).1 ▸ hvk, by simp⟩
        · exact hInv₁
      have hInv₂ : SigForgeInv sP₂ := by
        rw [← hvk] at hst₂
        exact fsig_adv_step_inv S κ verifyDelivery sA₁
          (fsigOnInput 1 (.verify pk msg sig) sP₁).2 hst₂ hInvV
      change out ∈ (Machine.closeEval ((execMachine fsig.toProtocol S κ ∅).runFrom _
        (fsigSt S κ sA₂ sP₂))).support at hout
      rw [fsig_party_step] at hout
      rcases hvo : sP₂.verifyOut with _ | (_ | _)
      · simp only [fsigOnInput_one, SigSlots.onVerifier, hvo, Option.map_none,
          Machine.runFrom_pure, Machine.closeEval_pure] at hout
        exact congrArg Prod.fst ((PMF.mem_support_pure_iff _ _).mp hout)
      · simp only [fsigOnInput_one, SigSlots.onVerifier, hvo, Option.map_some,
          Machine.runFrom_pure, Machine.closeEval_pure] at hout
        exact congrArg Prod.fst ((PMF.mem_support_pure_iff _ _).mp hout)
      · exact absurd hvo hInv₂.notAccepted

/-- Ideal-world acceptance probability of `sigForgeEnv` against `fsig` at `C = empty` is `0`. -/
theorem succProbability_exec_fsig_sigForgeEnv_eq_zero {AdvQ AdvR AState : Type}
    (sampleAdv : ℕ → List Bool → ProbComp AState)
    (keyDelivery : AState → AdvQ)
    (forge : ℕ → AState → List Bool → ProbComp (List Bool × List Bool))
    (verifyDelivery : AdvQ)
    (S : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    Game.succProbability (exec fsig.toProtocol S ∅
        (sigForgeEnv sampleAdv keyDelivery forge verifyDelivery) κ z).eval = 0 :=
  Game.succProbability_eq_zero_iff.mpr
    (eval_exec_fsig_sigForgeEnv_eq_pure_false _ _ _ _ S κ z)

/-! ### Statistical call-bounded predictor against own-key `toProtocol` -/

/-- Constant-call-budget environment at `C = empty` submitting `1.verify pk (msg kappa) (guess pk)`
using the public key returned by `0.pollKey` (`0` private coin draws). -/
def forgePredictEnv (guess : List Bool → List Bool) (msg : ℕ → List Bool) :
    Environment 2 SigInput SigOutput
      (RoutedNetQ 2 SigInput PlainSigNetQ) (RoutedNetR SigOutput PlainSigNetR) :=
  sigForgeEnv (fun _ _ => pure ()) (fun _ => .inr .deliverKeyGen)
    (fun κ _ pk => pure (msg κ, guess pk)) (.inr .deliverVerify)

/-- Total call budget `6` for `forgePredictEnv guess msg`. -/
theorem isQueryBounded_forgePredictEnv (guess : List Bool → List Bool) (msg : ℕ → List Bool)
    (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (forgePredictEnv guess msg κ z) 6 := by
  dsimp only [forgePredictEnv]
  exact isQueryBounded_sigForgeEnv (bA := 0) (bF := 0) z
    (OracleComp.IsCostBounded.pure () 0) (fun _ pk => OracleComp.IsCostBounded.pure _ 0)

/-- External query budget `6` for `forgePredictEnv guess msg`. -/
theorem isExtQueryBounded_forgePredictEnv (guess : List Bool → List Bool) (msg : ℕ → List Bool)
    (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (forgePredictEnv guess msg κ z) 6 :=
  isExtQueryBounded_sigForgeEnv _ _ _ _ κ z

/-- Exact real-world execution law of `forgePredictEnv guess msg` against `scheme.toProtocol`. -/
theorem eval_exec_real_forgePredictEnv {SK : Type} (scheme : PlainSigScheme SK)
    (guess : List Bool → List Bool) (msg : ℕ → List Bool) (κ : ℕ) (z : List Bool) :
    (exec scheme.toProtocol (dummyAdversary 2 _ _) ∅ (forgePredictEnv guess msg) κ z).eval =
      ProbComp.eval (do
        let (pk0, _) ← scheme.keyGen κ
        scheme.verify κ pk0 (msg κ) (guess pk0)) := by
  rw [exec_dummyAdversary, Machine.run, Machine.link]
  uc_norm
  rw [show (corruptRouter (∅ : Finset (Fin 2)) (scheme.toProtocol κ ∅)).init =
      pure (plainSigRouterState scheme κ {}) from rfl,
    ProbComp.eval_pure, PMF.pure_bind]
  change (Machine.closeEval _).map Prod.fst = _
  dsimp only [forgePredictEnv, sigForgeEnv]
  rw [Machine.closeEval_runFrom_sample_bind, ProbComp.eval_pure, PMF.pure_bind]
  rw [runFrom_plain_inl]
  simp only [plainSigOnInput, ↓reduceIte, Option.isNone_none, Bool.and_self,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨pk0, sk0⟩ => ?_)
  rw [runFrom_plain_inr]
  simp only [plainSigOnNet, Option.isNone_none, ↓reduceIte]
  rw [runFrom_plain_inl]
  simp only [plainSigOnInput, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind, Option.map_some,
    Machine.closeEval_runFrom_sample_bind]
  rw [runFrom_plain_inl]
  simp only [plainSigOnInput, show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte,
    Option.isNone_none, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind,
    PMF.pure_bind]
  have htail : ∀ ok : Bool,
      PMF.map Prod.fst (Machine.closeEval
        ((corruptRouter (∅ : Finset (Fin 2)) (scheme.toProtocol κ ∅)).runFrom
          (do
            let _ ← queryAdv (.inr .deliverVerify)
            let outV ← queryParty 1 .pollVerify
            match outV with
            | some (.verified b) => pure b
            | _ => pure false)
          (plainSigRouterState scheme κ
            { sk := some sk0, vk := some pk0,
              pendingVerify := some (pk0, msg κ, guess pk0, ok) }))) = PMF.pure ok := fun ok => by
    rw [runFrom_plain_inr]
    dsimp only [plainSigOnNet]
    rw [runFrom_plain_inl]
    simp only [plainSigOnInput, show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte,
      ProbComp.eval_pure, PMF.pure_bind, Option.map_some, Machine.runFrom_pure,
      Machine.closeEval_pure, PMF.pure_map]
  exact (congrArg (PMF.bind _) (funext htail)).trans (PMF.bind_pure _)

open Classical in
private theorem exists_first_moment {α : Type*} [Nonempty α] (w v : α → ℝ≥0∞)
    (P : ℝ≥0∞) (hw : ∑' a, w a = P) (hP : P ≤ 1) (hv : ∀ a, v a ≤ 1) :
    ∃ a, ∑' x, w x * v x ≤ P * v a := by
  let N : ℝ≥0∞ := ∑' x, w x * v x
  have hP_ne_top : P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hP
  have hN_le_P : N ≤ P :=
    (tsum_le_tsum fun a => mul_le_of_le_one_right' (hv a)).trans_eq hw
  have hN_ne_top : N ≠ ⊤ := ne_top_of_le_ne_top hP_ne_top hN_le_P
  by_contra! hlt
  have hN_pos : 0 < N := zero_le.trans_lt (hlt (Classical.arbitrary α))
  have hw_exists : ∃ a₀, w a₀ ≠ 0 := by
    by_contra! hw0
    exact hN_pos.ne' (by simp [N, hw0])
  obtain ⟨a₀, hw₀⟩ := hw_exists
  have hw₀_ne_top : w a₀ ≠ ⊤ :=
    ne_top_of_le_ne_top hP_ne_top ((le_tsum w a₀).trans_eq hw)
  have h_strict : w a₀ * (P * v a₀) < w a₀ * N :=
    ENNReal.mul_lt_mul_right hw₀ hw₀_ne_top (hlt a₀)
  have h_rest : (∑' a, if a = a₀ then 0 else w a * (P * v a)) ≤
      ∑' a, if a = a₀ then 0 else w a * N :=
    tsum_le_tsum fun a => by
      split_ifs
      · exact le_rfl
      · exact mul_le_mul_right (hlt a).le _
  have h_rest_ne_top : (∑' a, if a = a₀ then 0 else w a * N) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hP_ne_top hN_ne_top) ?_
    calc (∑' a, if a = a₀ then 0 else w a * N)
        ≤ ∑' a, w a * N := tsum_le_tsum fun a => by split_ifs <;> simp
      _ = P * N := by rw [ENNReal.tsum_mul_right, hw]
  have h_contra : P * N < P * N := by
    calc P * N
        = ∑' a, P * (w a * v a) := by rw [ENNReal.tsum_mul_left]
      _ = ∑' a, w a * (P * v a) := tsum_congr fun a => by ring
      _ = w a₀ * (P * v a₀) + ∑' a, if a = a₀ then 0 else w a * (P * v a) :=
          tsum_eq_add_tsum_ite a₀
      _ ≤ w a₀ * (P * v a₀) + ∑' a, if a = a₀ then 0 else w a * N :=
          add_le_add le_rfl h_rest
      _ < w a₀ * N + ∑' a, if a = a₀ then 0 else w a * N :=
          WithTop.add_lt_add_right h_rest_ne_top h_strict
      _ = ∑' a, w a * N := (tsum_eq_add_tsum_ite (f := fun a => w a * N) a₀).symm
      _ = P * N := by rw [ENNReal.tsum_mul_right, hw]
  exact lt_irrefl _ h_contra

private theorem exists_opt_sig {SK : Type} (scheme : PlainSigScheme SK)
    (msg : ℕ → List Bool) (κ : ℕ) (pk : List Bool) :
    ∃ sig : List Bool,
      (∑' sk : SK, (scheme.keyGen κ).eval (pk, sk) *
        (ProbComp.eval (scheme.sign κ sk (msg κ) >>= fun sig' =>
          scheme.verify κ pk (msg κ) sig')) true) ≤
      (∑' sk : SK, (scheme.keyGen κ).eval (pk, sk)) *
        (scheme.verify κ pk (msg κ) sig).eval true := by
  let P : ℝ≥0∞ := ∑' sk : SK, (scheme.keyGen κ).eval (pk, sk)
  let w : List Bool → ℝ≥0∞ := fun sig =>
    ∑' sk : SK, (scheme.keyGen κ).eval (pk, sk) * (scheme.sign κ sk (msg κ)).eval sig
  let v : List Bool → ℝ≥0∞ := fun sig => (scheme.verify κ pk (msg κ) sig).eval true
  have hLHS : (∑' sk : SK, (scheme.keyGen κ).eval (pk, sk) *
      (ProbComp.eval (scheme.sign κ sk (msg κ) >>= fun sig' =>
        scheme.verify κ pk (msg κ) sig')) true) = ∑' sig : List Bool, w sig * v sig := by
    simp_rw [ProbComp.eval_bind, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    simp_rw [← mul_assoc, ENNReal.tsum_mul_right]
    rfl
  rw [hLHS]
  have hw_sum : ∑' sig : List Bool, w sig = P := by
    dsimp only [w, P]
    rw [tsum_comm]
    refine tsum_congr fun sk => ?_
    rw [ENNReal.tsum_mul_left, (scheme.sign κ sk (msg κ)).eval.tsum_coe, mul_one]
  have hP_le_one : P ≤ 1 := by
    have h1 : (∑' pk' : List Bool, ∑' sk : SK, (scheme.keyGen κ).eval (pk', sk)) = 1 := by
      rw [← tsum_prod']
      exact (scheme.keyGen κ).eval.tsum_coe
    exact (le_tsum (fun pk' => ∑' sk : SK, (scheme.keyGen κ).eval (pk', sk)) pk).trans_eq h1
  exact exists_first_moment w v P hw_sum hP_le_one fun sig => PMF.coe_le_one _ _

/-- There exists a deterministic predictor `guess` (with constant call budget `6`) whose
real-world acceptance probability against `scheme.toProtocol` is at least
`scheme.correctProb kappa (msg kappa)`, uniformly over all auxiliary inputs `z`. -/
theorem exists_sigPredictor {SK : Type} (scheme : PlainSigScheme SK)
    (msg : ℕ → List Bool) (κ : ℕ) :
    ∃ guess : List Bool → List Bool, ∀ z : List Bool,
      scheme.correctProb κ (msg κ) ≤
        Game.succProbability (exec scheme.toProtocol (dummyAdversary 2 _ _) ∅
          (forgePredictEnv guess msg) κ z).eval := by
  choose guess hguess using exists_opt_sig scheme msg κ
  refine ⟨guess, fun z => ?_⟩
  rw [eval_exec_real_forgePredictEnv]
  let gR : Game := ProbComp.eval do
    let (pk0, _) ← scheme.keyGen κ
    scheme.verify κ pk0 (msg κ) (guess pk0)
  have hE : scheme.correctGame κ (msg κ) true ≤ gR true := by
    rw [PlainSigScheme.correctGame, ProbComp.eval_bind, PMF.bind_apply, tsum_prod']
    change _ ≤ (ProbComp.eval (scheme.keyGen κ >>= fun p =>
      scheme.verify κ p.1 (msg κ) (guess p.1))) true
    rw [ProbComp.eval_bind, PMF.bind_apply, tsum_prod']
    refine tsum_le_tsum fun pk => ?_
    calc ∑' sk : SK, (scheme.keyGen κ).eval (pk, sk) *
            (ProbComp.eval (scheme.sign κ sk (msg κ) >>= fun sig =>
              scheme.verify κ pk (msg κ) sig)) true
        ≤ (∑' sk : SK, (scheme.keyGen κ).eval (pk, sk)) *
            (scheme.verify κ pk (msg κ) (guess pk)).eval true := hguess pk
      _ = ∑' sk : SK, (scheme.keyGen κ).eval (pk, sk) *
            (scheme.verify κ pk (msg κ) (guess pk)).eval true := by
          rw [ENNReal.tsum_mul_right]
  refine ENNReal.coe_le_coe.mp ?_
  rw [PlainSigScheme.correctProb, Game.succProbability, Game.succProbability,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ true),
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ true)]
  exact hE

/-- **Quantitative statistical trade-off for `toProtocol`:** for every `scheme` and `kappa`, some
constant-budget predictor `guess` achieves `scheme.correctProb kappa (msg kappa) <= advantage ...`
simultaneously for every simulator `S` and auxiliary input `z`. -/
theorem correctProb_le_advantage {SK : Type} (scheme : PlainSigScheme SK)
    (msg : ℕ → List Bool) (κ : ℕ) :
    ∃ guess : List Bool → List Bool,
      ∀ (S : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR
          (RoutedNetQ 2 SigInput PlainSigNetQ) (RoutedNetR SigOutput PlainSigNetR))
        (z : List Bool),
      scheme.correctProb κ (msg κ) ≤
        advantage scheme.toProtocol fsig.toProtocol
          (dummyAdversary 2 _ _) S ∅ (forgePredictEnv guess msg) κ z := by
  obtain ⟨guess, hmap⟩ := exists_sigPredictor scheme msg κ
  refine ⟨guess, fun S z => (hmap z).trans ?_⟩
  have htri := Game.succProbability_le_add_of_advantage_le
    (g₀ := (exec scheme.toProtocol (dummyAdversary 2 _ _) ∅ (forgePredictEnv guess msg) κ z).eval)
    (g₁ := (exec fsig.toProtocol S ∅ (forgePredictEnv guess msg) κ z).eval) le_rfl
  have hzero : Game.succProbability (exec fsig.toProtocol S ∅
      (forgePredictEnv guess msg) κ z).eval = 0 :=
    succProbability_exec_fsig_sigForgeEnv_eq_zero _ _ _ _ S κ z
  rwa [hzero, zero_add] at htri

/-- Concrete statistical impossibility against the dummy adversary for `scheme.toProtocol`. -/
theorem not_emulatesDummyWithin_fsig {SK : Type} (scheme : PlainSigScheme SK)
    (msg : ℕ → List Bool) (pD : Polynomial ℕ) (err : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : err 6 κ < scheme.correctProb κ (msg κ)) :
    ¬ EmulatesDummyWithin scheme.toProtocol fsig.toProtocol pD err := by
  rintro ⟨S, _, hadv⟩
  obtain ⟨guess, hle⟩ := correctProb_le_advantage scheme msg κ
  have hbd := hadv ∅ (forgePredictEnv guess msg) 6 (fun κ' z' => by
    simpa only [Polynomial.eval_ofNat] using isQueryBounded_forgePredictEnv guess msg κ' z') κ []
  exact hgap.not_ge ((hle S []).trans hbd)

/-- Concrete statistical UC impossibility (`RealizesWithin`) for `scheme.toProtocol`. -/
theorem not_realizesWithin_fsig {SK : Type} (scheme : PlainSigScheme SK)
    (msg : ℕ → List Bool) (g : Polynomial ℕ)
    (err : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : err 1 6 κ < scheme.correctProb κ (msg κ)) :
    ¬ RealizesWithin scheme.toProtocol fsig g err :=
  fun h => h.emulatesDummyWithin.elim fun pD ⟨_, hd⟩ =>
    not_emulatesDummyWithin_fsig scheme msg pD (err 1) κ hgap hd

/-- Asymptotic statistical UC impossibility (`Realizes`) for `scheme.toProtocol`: no plain-model
signature scheme whose correctness on `msg kappa` is non-negligible statistically UC-realizes
`fsig`. -/
theorem not_realizes_fsig {SK : Type} (scheme : PlainSigScheme SK)
    (msg : ℕ → List Bool)
    (hcorr : ¬ Negligible (fun κ => scheme.correctProb κ (msg κ))) :
    ¬ Realizes scheme.toProtocol fsig := by
  intro hreal
  obtain ⟨S, _, _, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨ν, hν_neg, hν⟩ := hsim 6
  refine hcorr (negligible_of_le hν_neg fun κ => ?_)
  obtain ⟨guess, hle⟩ := correctProb_le_advantage scheme msg κ
  exact (hle S []).trans (hν ∅ _ (fun κ' z' => by
    simpa only [Polynomial.eval_ofNat] using isQueryBounded_forgePredictEnv guess msg κ' z') κ [])

/-! ### Closed non-vacuous and tightness witnesses -/

/-- Witness `PlainSigScheme` with exact correctness probability `1` (reused by `TypedPush`). -/
def constSigScheme : PlainSigScheme Unit where
  keyGen _ := pure ([true], ())
  sign _ _ m := pure m
  verify _ pk m s := pure (decide (pk = [true] ∧ s = m))

/-- Witness `PlainSigScheme` with fractional correctness probability `1/2` (reused by `TypedPush`).
-/
noncomputable def halfSigScheme : PlainSigScheme Unit where
  keyGen _ := pure ([], ())
  sign _ _ _ := pure []
  verify _ _ _ _ := ProbComp.uniform Bool

private def rejectSigScheme : PlainSigScheme Unit where
  keyGen _ := pure ([], ())
  sign _ _ _ := pure []
  verify _ _ _ _ := pure false

private theorem constSigScheme_correctProb (κ : ℕ) (m : List Bool) :
    constSigScheme.correctProb κ m = 1 := by
  simp only [PlainSigScheme.correctProb, PlainSigScheme.correctGame, constSigScheme,
    Game.succProbability]
  uc_norm
  simp

/-- Exact fractional correctness probability `1/2` for `halfSigScheme`. -/
theorem halfSigScheme_correctProb (κ : ℕ) (m : List Bool) :
    halfSigScheme.correctProb κ m = (1 / 2 : ℝ≥0) := by
  simp only [PlainSigScheme.correctProb, PlainSigScheme.correctGame, halfSigScheme,
    Game.succProbability, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
    ProbComp.eval_uniform, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]

-- Non-vacuous witness: `constSigScheme.toProtocol` (`correctProb = 1`) does not statistically
-- UC-realize `fsig`.
private example : ¬ Realizes constSigScheme.toProtocol fsig :=
  not_realizes_fsig constSigScheme (fun _ => []) fun h => by
    have ht := h 0
    simp only [constSigScheme_correctProb, pow_zero, one_mul, tendsto_const_nhds_iff] at ht
    exact one_ne_zero ht

-- Non-trivial fractional witness: `halfSigScheme` has `0 < correctProb = 1/2 < 1` and fails
-- concrete `EmulatesDummyWithin` at error bound `1/4 < 1/2`.
private example :
    0 < halfSigScheme.correctProb 0 [] ∧ halfSigScheme.correctProb 0 [] < 1 ∧
      ¬ EmulatesDummyWithin halfSigScheme.toProtocol fsig.toProtocol
          0 (fun _ _ => (1 / 4 : ℝ≥0)) :=
  ⟨by rw [halfSigScheme_correctProb]; norm_num,
   by rw [halfSigScheme_correctProb]; norm_num,
   not_emulatesDummyWithin_fsig halfSigScheme (fun _ => []) 0 (fun _ _ => (1 / 4 : ℝ≥0)) 0
     (by rw [halfSigScheme_correctProb]; norm_num)⟩

-- Tightness witness: `rejectSigScheme` achieves `correctProb = 0`, matching the exact `0`
-- baseline of `fsig`.
private example (κ : ℕ) (m : List Bool) : rejectSigScheme.correctProb κ m = 0 := by
  simp only [PlainSigScheme.correctProb, PlainSigScheme.correctGame, rejectSigScheme,
    Game.succProbability]
  uc_norm
  simp

end Cslib.Crypto.Protocols.UC
