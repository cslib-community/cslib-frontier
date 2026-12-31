/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.Signature.Protocol
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.BitString.UniformBits
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Tactic.SuppCases

/-!
# Plain-Model Impossibility Trade-Offs for Ideal UC Signatures (`fsig`)

This module proves original quantitative lower bounds and impossibility theorems against the ideal
two-party pull-port signature functionality `fsig`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/Signature.lean`) at `C = empty` (honest signer
`0` and honest verifier `1`) without authenticated channels or PKI, in the static-corruption
call-bounded UC execution model (`CslibFrontier/Crypto/Protocols/UC/Execution.lean`), reusing the
wrappers of `CslibFrontier/Crypto/Protocols/UC/Impossibility/Signature/Protocol.lean`.

## Important Canetti (2004) nuance and two distinct attack surfaces

In the *computational* (PPT) UC model, an EUF-CMA signature scheme *does* realize `fsig` in the
plain model when the environment `Z` faithfully copies `pk` from signer `0`'s `pollKey` into
verifier `1`'s `verify pk msg sig` (Canetti, ePrint 2003/239, Section 2.3; formalized
computationally in `CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature.lean`).
Accordingly, this module separates and states honestly two distinct plain-model obstructions:

1. **Unauthenticated key-delivery MITM (`toUnauthProtocol`, `mitmForgeEnv`):**
   Signer `0` samples `(pk0, sk0)` and exposes `pk0` on the network (`readPendingKeyGen`); the
   network delivery command `deliverKeyGen pkNet` registers `pkNet` on signer `0`'s `vk`, mirroring
   `fsig`'s `SigBackQ.deliverKeyGen pk` transition. An active man-in-the-middle environment
   `mitmForgeEnv scheme msg` with call budget `bKG + bS + 6` (polynomial whenever `keyGen` and
   `sign` have polynomial budgets; external query budget `6`, no unbounded local computation)
   generates `(pkA, skA)`, substitutes `pkA` via
   `deliverKeyGen pkA`, signs `msg kappa` with `skA`, and verifies under the key returned by
   `0.pollKey`. In the real world it succeeds with exact probability `scheme.correctProb kappa
   (msg kappa)`. Against `fsig`, for every simulator `S` (even unbounded), signer `0` is never
   asked to sign, and `fsig`'s `acceptsKey` and `verdict_of_unsigned` rules force acceptance
   probability identically `0`.

2. **Statistical call-bounded forgery (`toProtocol`, `forgePredictEnv`):**
   Even when `deliverKeyGen` ignores its `pkNet` argument so signer `0` always registers its own
   sampled `pk0` (no network tampering with keys, signatures, or verdicts), in the library's
   statistical, unbounded-local-computation, call-bounded UC model (`Execution.lean`), an
   environment `forgePredictEnv guess msg` with constant call budget `6` (`0` private coin draws)
   queries `1.verify pk (msg kappa) (guess pk)` for an approximately optimal signature `guess pk`.
   For every `delta > 0`, some deterministic `guess` achieves real acceptance probability at
   least `scheme.correctProb kappa (msg kappa) - delta`, whereas `fsig` accepts with exact
   probability `0`. This refutes statistical call-bounded `UC.Realizes`, not computational
   EUF-CMA realization.

## Honest scope and model boundaries

- `UC.EmulatesDummyWithin`, `UC.RealizesWithin`, and `UC.Realizes` are statistical, call-bounded
  notions: local computation is unbounded and budgets count external queries plus private coin
  samples.
- Simulators receive the static corruption set `C` (here `C = empty`) and are fixed before the
  environment is chosen; environment-dependent simulators are not covered.
- `toUnauthProtocol` models active public-key substitution only via `deliverKeyGen pkNet`;
  `deliverSign` and `deliverVerify` only release values computed by signer `0` and verifier `1`.
- In `toUnauthProtocol`, `deliverKeyGen pkNet` overwrites signer `0`'s registered `vk` (discarding
  `pk0`) so `0.pollKey` returns `pkNet`, mirroring `fsig`'s `SigBackQ.deliverKeyGen pk` transition.
  This is needed for `mitmForgeEnv` to trigger `fsig`'s unforgeability rule
  (`SigState.verdict_of_unsigned`), because `fsig` only forces `false` when verifier `1` queries
  the same key `pk` registered on `0.pollKey` (`s.vk = some pk`); for any `pk' ≠ s.vk`, `fsig` lets
  the simulator answer freely (keeping `0.pollKey = pk0` while having verifier `1` verify under
  `pkNet` would instead require verifier `1` to ignore the explicit `pk` input in
  `SigInput.verify pk msg sig`).
- Closed non-vacuous `private example` witnesses instantiate `constSigScheme` (`correctProb = 1`),
  `halfSigScheme` (`correctProb = 1/2`, explicitly proving `0 < 1/2 < 1`), and `rejectSigScheme`
  (`correctProb = 0`, matching the exact `0` baseline).

## Main definitions

* `Cslib.Crypto.Protocols.UC.sigForgeEnv`, `forgePredictEnv`, `mitmForgeEnv`: generic two-phase
  forgery, statistical predictor, and query-bounded active MITM environments at `C = empty`.

## Main results

* `Cslib.Crypto.Protocols.UC.isQueryBounded_sigForgeEnv`, `isExtQueryBounded_sigForgeEnv`,
  `eval_exec_fsig_sigForgeEnv_eq_pure_false`, `succProbability_exec_fsig_sigForgeEnv_eq_zero`:
  forgery environment budgets and exact zero ideal acceptance against `fsig`.
* `Cslib.Crypto.Protocols.UC.isQueryBounded_forgePredictEnv`, `isExtQueryBounded_forgePredictEnv`,
  `eval_exec_real_forgePredictEnv`, `exists_sigPredictor`, `correctProb_le_advantage_add`,
  `not_emulatesDummyWithin_fsig`, `not_realizesWithin_fsig`, `not_realizes_fsig`:
  statistical call-bounded trade-off and impossibility for `toProtocol`.
* `Cslib.Crypto.Protocols.UC.isQueryBounded_mitmForgeEnv`, `isExtQueryBounded_mitmForgeEnv`,
  `eval_exec_real_mitmForgeEnv_unauth`, `correctProb_le_advantage_unauth`,
  `not_emulatesDummyWithin_fsig_unauth`, `not_realizesWithin_fsig_unauth`,
  `not_realizes_fsig_unauth`: query-bounded active MITM trade-off and impossibility for
  `toUnauthProtocol`.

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

/-! ### Generic two-phase forgery environment and exact zero ideal bound for `fsig` -/

/-- Generic two-phase forgery environment at `C = empty`: never calls `0.sign`, asks `0.keyGen`,
forwards `keyDelivery a`, polls `0.pollKey` to get `pk`, samples `(msg, sig) <- forge kappa a pk`,
asks `1.verify pk msg sig`, forwards `verifyDelivery`, and returns the verdict from `1.pollVerify`.
-/
def sigForgeEnv {AState : Type}
    (sampleAdv : ℕ → List Bool → ProbComp AState)
    (keyDelivery : AState → RoutedNetQ 2 SigInput PlainSigNetQ)
    (forge : ℕ → AState → List Bool → ProbComp (List Bool × List Bool))
    (verifyDelivery : RoutedNetQ 2 SigInput PlainSigNetQ) :
    Environment 2 SigInput SigOutput
      (RoutedNetQ 2 SigInput PlainSigNetQ) (RoutedNetR SigOutput PlainSigNetR) :=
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
theorem isQueryBounded_sigForgeEnv {AState : Type}
    {sampleAdv : ℕ → List Bool → ProbComp AState}
    {keyDelivery : AState → RoutedNetQ 2 SigInput PlainSigNetQ}
    {forge : ℕ → AState → List Bool → ProbComp (List Bool × List Bool)}
    {verifyDelivery : RoutedNetQ 2 SigInput PlainSigNetQ}
    {κ bA bF : ℕ} (z : List Bool)
    (hA : (sampleAdv κ z).IsQueryBounded bA)
    (hF : ∀ a pk, (forge κ a pk).IsQueryBounded bF) :
    OracleComp.IsQueryBounded
      (sigForgeEnv sampleAdv keyDelivery forge verifyDelivery κ z) (bA + bF + 6) := by
  dsimp only [sigForgeEnv, queryParty, queryAdv]
  have h1 : OracleComp.IsQueryBounded
      (ProbOracleComp.sample
        (spec := execSpec 2 SigInput SigOutput
          (RoutedNetQ 2 SigInput PlainSigNetQ) (RoutedNetR SigOutput PlainSigNetR))
        (sampleAdv κ z)) bA :=
    Machine.isQueryBounded_sample hA
  refine (h1.bind (m := bF + 6) fun a => ?_).mono (by omega)
  refine Internal.isQueryBounded_exec_step _ _ (bF + 5) fun _ =>
    Internal.isQueryBounded_exec_step _ _ (bF + 4) fun _ =>
    Internal.isQueryBounded_exec_step _ _ (bF + 3) fun outK => ?_
  rcases outK with _ | (_ | _ | _)
  · exact OracleComp.IsCostBounded.pure _ _
  · refine ((Machine.isQueryBounded_sample (hF a _)).bind (m := 3) fun _ => ?_).mono (by omega)
    refine Internal.isQueryBounded_exec_step _ _ 2 fun _ =>
      Internal.isQueryBounded_exec_step _ _ 1 fun _ =>
      Internal.isQueryBounded_exec_step _ _ 0 fun outV => ?_
    rcases outV with _ | (_ | _ | _) <;> exact OracleComp.IsCostBounded.pure _ _
  · exact OracleComp.IsCostBounded.pure _ _
  · exact OracleComp.IsCostBounded.pure _ _

/-- External query budget `6` for `sigForgeEnv` (independent of private coin draws). -/
theorem isExtQueryBounded_sigForgeEnv {AState : Type}
    (sampleAdv : ℕ → List Bool → ProbComp AState)
    (keyDelivery : AState → RoutedNetQ 2 SigInput PlainSigNetQ)
    (forge : ℕ → AState → List Bool → ProbComp (List Bool × List Bool))
    (verifyDelivery : RoutedNetQ 2 SigInput PlainSigNetQ)
    (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded
      (sigForgeEnv sampleAdv keyDelivery forge verifyDelivery κ z) 6 := by
  dsimp only [sigForgeEnv, queryParty, queryAdv]
  refine ((ProbOracleComp.IsQueryBounded.sample (sampleAdv κ z)).bind (m := 6) fun _ => ?_).mono
    (by omega)
  refine Internal.isExtQueryBounded_exec_step _ _ 5 fun _ =>
    Internal.isExtQueryBounded_exec_step _ _ 4 fun _ =>
    Internal.isExtQueryBounded_exec_step _ _ 3 fun outK => ?_
  rcases outK with _ | (_ | _ | _)
  · exact OracleComp.IsCostBounded.pure _ _
  · refine ((ProbOracleComp.IsQueryBounded.sample (forge κ _ _)).bind (m := 3) fun _ => ?_).mono
      (by omega)
    refine Internal.isExtQueryBounded_exec_step _ _ 2 fun _ =>
      Internal.isExtQueryBounded_exec_step _ _ 1 fun _ =>
      Internal.isExtQueryBounded_exec_step _ _ 0 fun outV => ?_
    rcases outV with _ | (_ | _ | _) <;> exact OracleComp.IsCostBounded.pure _ _
  · exact OracleComp.IsCostBounded.pure _ _
  · exact OracleComp.IsCostBounded.pure _ _

namespace Internal

private def sigPreInv (s : SigState) : Prop :=
  s.signerCorrupt = false ∧ s.signedPairs = [] ∧ s.pendingSign = none ∧
    s.pendingVerify = none ∧ s.verifyOut = none

private def sigWaitInv (pk msg sig : List Bool) (s : SigState) : Prop :=
  s.signerCorrupt = false ∧ s.signedPairs = [] ∧ s.pendingSign = none ∧ s.vk = some pk ∧
    ((s.pendingVerify = some (pk, msg, sig) ∧ s.verifyOut = none) ∨
      (s.pendingVerify = none ∧ s.verifyOut = some false))

private theorem sigPreInv_onBackdoor {s : SigState} (hs : sigPreInv s) (q : SigBackQ) :
    sigPreInv (fsigOnBackdoor q s).2 := by
  rcases hs with ⟨hc, hsp, hps, hpv, hvo⟩
  cases q with
  | pollKeyGen | pollSign | pollVerify => exact ⟨hc, hsp, hps, hpv, hvo⟩
  | deliverKeyGen pk =>
    rcases fsigOnBackdoor_deliverKeyGen pk s with he | ⟨-, -, he⟩ <;> rw [he] <;>
      exact ⟨hc, hsp, hps, hpv, hvo⟩
  | deliverSign sig =>
    rcases fsigOnBackdoor_deliverSign sig s with he | ⟨_, hp, -, -⟩
    · rw [he]; exact ⟨hc, hsp, hps, hpv, hvo⟩
    · rw [hps] at hp; cases hp
  | deliverVerify ok =>
    rcases fsigOnBackdoor_deliverVerify ok s with ⟨-, he⟩ | ⟨_, _, _, hp, -⟩
    · rw [he]; exact ⟨hc, hsp, hps, hpv, hvo⟩
    · rw [hpv] at hp; cases hp

private theorem sigWaitInv_onBackdoor {pk msg sig : List Bool} {s : SigState}
    (hs : sigWaitInv pk msg sig s) (q : SigBackQ) :
    sigWaitInv pk msg sig (fsigOnBackdoor q s).2 := by
  rcases hs with ⟨hc, hsp, hps, hvk, hv⟩
  cases q with
  | pollKeyGen | pollSign | pollVerify => exact ⟨hc, hsp, hps, hvk, hv⟩
  | deliverKeyGen pk' =>
    rcases fsigOnBackdoor_deliverKeyGen pk' s with he | ⟨-, hacc, -⟩
    · rw [he]; exact ⟨hc, hsp, hps, hvk, hv⟩
    · rw [SigState.vk_none_of_acceptsKey hacc] at hvk; cases hvk
  | deliverSign sig' =>
    rcases fsigOnBackdoor_deliverSign sig' s with he | ⟨_, hp, -, -⟩
    · rw [he]; exact ⟨hc, hsp, hps, hvk, hv⟩
    · rw [hps] at hp; cases hp
  | deliverVerify ok =>
    rcases fsigOnBackdoor_deliverVerify ok s with ⟨hp, he⟩ | ⟨pk', msg', sig', hp, he⟩
    · rw [he]; exact ⟨hc, hsp, hps, hvk, hv⟩
    · rcases hv with ⟨hp', -⟩ | ⟨hp', -⟩
      · rw [hp'] at hp
        rcases Option.some.inj hp with ⟨rfl, rfl, rfl⟩
        have hfalse := SigState.verdict_of_unsigned (msg := msg) (sig := sig) hvk hc
          (by simp [hsp]) ok
        rw [he]
        exact ⟨hc, hsp, hps, hvk, Or.inr ⟨rfl, by rw [hfalse]⟩⟩
      · rw [hp'] at hp; cases hp

private def fsigSt {AdvQ AdvR : Type}
    (S : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR AdvQ AdvR)
    (κ : ℕ) (sA : (S κ ∅).State) (sP : SigState) :
    (execMachine fsig.toProtocol S κ ∅).State := (sA, sP)

private theorem fsig_adv_step_preserves {AdvQ AdvR : Type}
    (S : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR AdvQ AdvR)
    (κ : ℕ) (P : SigState → Prop)
    (hP : ∀ q s, P s → P (fsigOnBackdoor q s).2)
    (aq : AdvQ) (sA : (S κ ∅).State) (sP : SigState)
    {r : AdvR} {sA' : (S κ ∅).State} {sP' : SigState}
    (hr : (r, fsigSt S κ sA' sP') ∈ (Machine.closeEval
      (((execMachine fsig.toProtocol S κ ∅).handle (.inr aq)).run
        (fsigSt S κ sA sP))).support)
    (hs : P sP) : P sP' := by
  rw [execMachine_handle_inr, Machine.closeEval_map] at hr
  supp_cases hr with ⟨⟨⟨_, _⟩, sP''⟩, hz, heq⟩
  have hEq : sP'' = sP' := congrArg (fun x => x.2.2) heq
  subst hEq
  rw [closeEval_runFrom_liftNet] at hz
  refine ProbOracleComp.runWith_invariant
    (oracle := fun q t => Machine.closeEval
      (((corruptRouter (∅ : Finset (Fin 2)) (fsig.toProtocol κ ∅)).handle (.inr q)).run t))
    (invariant := P) (fun q t ht _ t' hy => ?_) (((S κ ∅).handle aq).run sA) sP hs _ sP'' hz
  rcases q with ⟨i, x⟩ | bq
  · rw [corruptRouter_handle_inr_inl_of_notMem ∅ (fsig.toProtocol κ ∅) (Finset.notMem_empty i),
      StateT.run_pure, Machine.closeEval_pure, PMF.support_pure, Set.mem_singleton_iff] at hy
    exact (Prod.mk.inj hy).2 ▸ ht
  · rw [corruptRouter_handle_inr_inr] at hy
    change _ ∈ (Machine.closeEval
      (pure (Sum.inr (fsigOnBackdoor bq t).1, (fsigOnBackdoor bq t).2))).support at hy
    simp only [Machine.closeEval_pure, PMF.support_pure] at hy
    exact (Prod.mk.inj hy).2 ▸ hP bq t ht

private theorem fsig_party_step {AdvQ AdvR : Type}
    (S : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR AdvQ AdvR)
    (κ : ℕ) (i : Fin 2) (x : SigInput) {α : Type}
    (k : Option SigOutput → ProbOracleComp (execSpec 2 SigInput SigOutput AdvQ AdvR) α)
    (sA : (S κ ∅).State) (sP : SigState) :
    Machine.closeEval ((execMachine fsig.toProtocol S κ ∅).runFrom
        (queryParty i x >>= k) (fsigSt S κ sA sP)) =
      Machine.closeEval ((execMachine fsig.toProtocol S κ ∅).runFrom
        (k (fsigOnInput i x sP).1) (fsigSt S κ sA (fsigOnInput i x sP).2)) := by
  rw [queryParty, Machine.closeEval_runFrom_query_bind,
    execMachine_handle_inl_of_notMem fsig.toProtocol S κ ∅ (Finset.notMem_empty i)]
  change (Machine.closeEval (ProbOracleComp.sample
    (pure ((fsigOnInput i x sP).1, fsigSt S κ sA (fsigOnInput i x sP).2)))).bind _ = _
  simp only [Machine.closeEval, Machine.closeProgram_sample, ProbComp.eval_pure]
  exact PMF.pure_bind _ _

private theorem fsig_runFrom_sigForge_support {AState : Type}
    (sampleAdv : ℕ → List Bool → ProbComp AState)
    (keyDelivery : AState → RoutedNetQ 2 SigInput PlainSigNetQ)
    (forge : ℕ → AState → List Bool → ProbComp (List Bool × List Bool))
    (verifyDelivery : RoutedNetQ 2 SigInput PlainSigNetQ)
    (S : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR
      (RoutedNetQ 2 SigInput PlainSigNetQ) (RoutedNetR SigOutput PlainSigNetR))
    (κ : ℕ) (z : List Bool) (sA₀ : (S κ ∅).State)
    {out : Bool × (execMachine fsig.toProtocol S κ ∅).State}
    (hout : out ∈ (Machine.closeEval ((execMachine fsig.toProtocol S κ ∅).runFrom
      (sigForgeEnv sampleAdv keyDelivery forge verifyDelivery κ z)
      (fsigSt S κ sA₀ { signerCorrupt := false }))).support) :
    out.1 = false := by
  dsimp only [sigForgeEnv] at hout
  rw [Machine.closeEval_runFrom_sample_bind] at hout
  supp_cases hout with ⟨a, _, hout1⟩
  rw [fsig_party_step, queryAdv, Machine.closeEval_runFrom_query_bind] at hout1
  supp_cases hout1 with ⟨⟨r1, st1⟩, hst1, hout2⟩
  let sA1 : (S κ ∅).State := st1.1
  let sP1 : SigState := st1.2
  have hst1' : (r1, fsigSt S κ sA1 sP1) ∈ (Machine.closeEval
      (((execMachine fsig.toProtocol S κ ∅).handle (.inr (keyDelivery a))).run
        (fsigSt S κ sA₀ (fsigOnInput 0 .keyGen { signerCorrupt := false }).2))).support := hst1
  have hPre1 : sigPreInv sP1 := fsig_adv_step_preserves S κ sigPreInv
    (fun q _ h => sigPreInv_onBackdoor h q) (keyDelivery a) sA₀
    (fsigOnInput 0 .keyGen { signerCorrupt := false }).2 hst1' ⟨rfl, rfl, rfl, rfl, rfl⟩
  change out ∈ (Machine.closeEval ((execMachine fsig.toProtocol S κ ∅).runFrom _
    (fsigSt S κ sA1 sP1))).support at hout2
  rw [fsig_party_step] at hout2
  dsimp only [fsigOnInput_zero, SigSlots.onSigner] at hout2
  rcases hvk : sP1.vk with _ | pk
  · simp only [hvk, Option.map_none, Machine.runFrom_pure, Machine.closeEval_pure] at hout2
    supp_cases hout2; rfl
  · simp only [hvk, Option.map_some, Machine.closeEval_runFrom_sample_bind] at hout2
    supp_cases hout2 with ⟨⟨msg, sig⟩, _, hout3⟩
    rw [fsig_party_step, queryAdv, Machine.closeEval_runFrom_query_bind] at hout3
    supp_cases hout3 with ⟨⟨r2, st2⟩, hst2, hout4⟩
    let sA2 : (S κ ∅).State := st2.1
    let sP2 : SigState := st2.2
    have hst2' : (r2, fsigSt S κ sA2 sP2) ∈ (Machine.closeEval
        (((execMachine fsig.toProtocol S κ ∅).handle (.inr verifyDelivery)).run
          (fsigSt S κ sA1 (fsigOnInput 1 (.verify pk msg sig) sP1).2))).support := by
      rw [← hvk] at hst2
      exact hst2
    have hWait1 : sigWaitInv pk msg sig (fsigOnInput 1 (.verify pk msg sig) sP1).2 := by
      rcases hPre1 with ⟨hc, hsp, hps, hpv, _⟩
      exact ⟨hc, hsp, by simp [fsigOnInput_one, SigSlots.onVerifier, hpv, hps], hvk,
        Or.inl (by simp [fsigOnInput_one, SigSlots.onVerifier, hpv])⟩
    have hWait2 : sigWaitInv pk msg sig sP2 := fsig_adv_step_preserves S κ (sigWaitInv pk msg sig)
      (fun q _ h => sigWaitInv_onBackdoor h q) verifyDelivery sA1
      (fsigOnInput 1 (.verify pk msg sig) sP1).2 hst2' hWait1
    change out ∈ (Machine.closeEval ((execMachine fsig.toProtocol S κ ∅).runFrom _
      (fsigSt S κ sA2 sP2))).support at hout4
    rw [fsig_party_step] at hout4
    rcases hWait2 with ⟨_, _, _, _, ⟨_, hvo⟩ | ⟨_, hvo⟩⟩ <;>
      simp only [fsigOnInput_one, SigSlots.onVerifier, hvo, Option.map_none, Option.map_some,
        Machine.runFrom_pure, Machine.closeEval_pure, PMF.support_pure, Set.mem_singleton_iff]
        at hout4 <;>
      exact congrArg Prod.fst hout4

private theorem eval_exec_real_sigForgeEnv_toProtocolWith {SK AState : Type}
    (scheme : PlainSigScheme SK) (unauthKey : Bool)
    (sampleAdv : ℕ → List Bool → ProbComp AState)
    (pickPk : AState → List Bool)
    (forge : ℕ → AState → List Bool → ProbComp (List Bool × List Bool))
    (κ : ℕ) (z : List Bool) :
    (exec (scheme.toProtocolWith unauthKey) (dummyAdversary 2 _ _) ∅
        (sigForgeEnv sampleAdv (fun a => .inr (.deliverKeyGen (pickPk a)))
          forge (.inr .deliverVerify)) κ z).eval =
      ProbComp.eval (do
        let a ← sampleAdv κ z
        let (pk0, _) ← scheme.keyGen κ
        let (msg, sig) ← forge κ a (if unauthKey then pickPk a else pk0)
        scheme.verify κ (if unauthKey then pickPk a else pk0) msg sig) := by
  rw [exec_dummyAdversary, Machine.run, Machine.link]
  uc_norm
  rw [show (corruptRouter (∅ : Finset (Fin 2)) (scheme.toProtocolWith unauthKey κ ∅)).init =
      pure (Internal.plainSigRouterState scheme unauthKey κ {}) from rfl,
    ProbComp.eval_pure, PMF.pure_bind]
  change (Machine.closeEval _).map Prod.fst = _
  dsimp only [sigForgeEnv]
  rw [Machine.closeEval_runFrom_sample_bind, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  rw [Internal.runFrom_plain_inl]
  simp only [plainSigOnInput, ↓reduceIte, Option.isNone_none, Bool.and_self,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨pk0, sk0⟩ => ?_)
  rw [Internal.runFrom_plain_inr]
  simp only [plainSigOnNet, Option.isNone_none, ↓reduceIte]
  rw [Internal.runFrom_plain_inl]
  simp only [plainSigOnInput, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind, Option.map_some,
    Machine.closeEval_runFrom_sample_bind, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨msg, sig⟩ => ?_)
  rw [Internal.runFrom_plain_inl]
  simp only [plainSigOnInput, show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte,
    Option.isNone_none, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind,
    PMF.pure_bind]
  have htail : ∀ ok : Bool,
      PMF.map Prod.fst (Machine.closeEval
        ((corruptRouter (∅ : Finset (Fin 2)) (scheme.toProtocolWith unauthKey κ ∅)).runFrom
          (do
            let _ ← queryAdv (.inr .deliverVerify)
            let outV ← queryParty 1 .pollVerify
            match outV with
            | some (.verified b) => pure b
            | _ => pure false)
          (Internal.plainSigRouterState scheme unauthKey κ
            { sk := some sk0, vk := some (if unauthKey = true then pickPk a else pk0),
              pendingVerify := some (if unauthKey = true then pickPk a else pk0, msg, sig, ok) })))
        = PMF.pure ok := fun ok => by
    rw [Internal.runFrom_plain_inr]
    dsimp only [plainSigOnNet]
    rw [Internal.runFrom_plain_inl]
    simp only [plainSigOnInput, show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte,
      ProbComp.eval_pure, PMF.pure_bind, Option.map_some, Machine.runFrom_pure,
      Machine.closeEval_pure, PMF.pure_map]
  exact (congrArg (PMF.bind _) (funext htail)).trans (PMF.bind_pure _)

end Internal

/-- Exact ideal-world distribution: against `fsig` at `C = empty`, every simulator `S` (even
unbounded) makes `sigForgeEnv` output `false` with probability `1`. -/
theorem eval_exec_fsig_sigForgeEnv_eq_pure_false {AState : Type}
    (sampleAdv : ℕ → List Bool → ProbComp AState)
    (keyDelivery : AState → RoutedNetQ 2 SigInput PlainSigNetQ)
    (forge : ℕ → AState → List Bool → ProbComp (List Bool × List Bool))
    (verifyDelivery : RoutedNetQ 2 SigInput PlainSigNetQ)
    (S : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR
      (RoutedNetQ 2 SigInput PlainSigNetQ) (RoutedNetR SigOutput PlainSigNetR))
    (κ : ℕ) (z : List Bool) :
    (exec fsig.toProtocol S ∅
        (sigForgeEnv sampleAdv keyDelivery forge verifyDelivery) κ z).eval = PMF.pure false := by
  have hsupp : ∀ {b : Bool}, b ∈ (exec fsig.toProtocol S ∅
      (sigForgeEnv sampleAdv keyDelivery forge verifyDelivery) κ z).eval.support → b = false := by
    intro b hb
    rw [exec, Machine.run, Machine.link] at hb
    simp only [Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_map,
      ProbComp.eval_bind, ProbComp.eval_map, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
      at hb
    obtain ⟨st₀, hst₀, out, hout, rfl⟩ := hb
    obtain ⟨sA₀, sP₀⟩ := st₀
    have hP₀ : sP₀ = { signerCorrupt := false } := by
      have hmem := (mem_support_execMachine_init hst₀).2
      simp only [IdealFunctionality.toProtocol, fsig, ProbComp.eval_pure, PMF.support_pure,
        Finset.notMem_empty, decide_false] at hmem
      exact hmem
    subst hP₀
    exact Internal.fsig_runFrom_sigForge_support sampleAdv keyDelivery forge verifyDelivery S κ z
      sA₀ hout
  have ht : (exec fsig.toProtocol S ∅
      (sigForgeEnv sampleAdv keyDelivery forge verifyDelivery) κ z).eval true = 0 :=
    (PMF.apply_eq_zero_iff _ true).2 fun hb => Bool.false_ne_true (hsupp hb).symm
  have hf : (exec fsig.toProtocol S ∅
      (sigForgeEnv sampleAdv keyDelivery forge verifyDelivery) κ z).eval false = 1 := by
    simpa [ht] using (exec fsig.toProtocol S ∅
      (sigForgeEnv sampleAdv keyDelivery forge verifyDelivery) κ z).eval.tsum_coe
  ext b
  cases b <;> simp [ht, hf]

/-- Ideal-world acceptance probability of `sigForgeEnv` against `fsig` at `C = empty` is `0`. -/
theorem succProbability_exec_fsig_sigForgeEnv_eq_zero {AState : Type}
    (sampleAdv : ℕ → List Bool → ProbComp AState)
    (keyDelivery : AState → RoutedNetQ 2 SigInput PlainSigNetQ)
    (forge : ℕ → AState → List Bool → ProbComp (List Bool × List Bool))
    (verifyDelivery : RoutedNetQ 2 SigInput PlainSigNetQ)
    (S : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR
      (RoutedNetQ 2 SigInput PlainSigNetQ) (RoutedNetR SigOutput PlainSigNetR))
    (κ : ℕ) (z : List Bool) :
    Game.succProbability (exec fsig.toProtocol S ∅
        (sigForgeEnv sampleAdv keyDelivery forge verifyDelivery) κ z).eval = 0 :=
  Game.succProbability_eq_zero_iff.mpr
    (eval_exec_fsig_sigForgeEnv_eq_pure_false _ _ _ _ S κ z)

/-! ### Attack 1: statistical call-bounded predictor against own-key `toProtocol` -/

/-- Constant-call-budget environment at `C = empty` submitting `1.verify pk (msg kappa) (guess pk)`
using the public key returned by `0.pollKey` (`0` private coin draws). -/
def forgePredictEnv (guess : List Bool → List Bool) (msg : ℕ → List Bool) :
    Environment 2 SigInput SigOutput
      (RoutedNetQ 2 SigInput PlainSigNetQ) (RoutedNetR SigOutput PlainSigNetR) :=
  sigForgeEnv (fun _ _ => pure ()) (fun _ => .inr (.deliverKeyGen []))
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
  simpa [forgePredictEnv, PlainSigScheme.toProtocol] using
    Internal.eval_exec_real_sigForgeEnv_toProtocolWith scheme false
      (fun _ _ => pure ()) (fun _ => []) (fun κ _ pk => pure (msg κ, guess pk)) κ z

private theorem exists_eps_opt_sig {SK : Type} (scheme : PlainSigScheme SK)
    (msg : ℕ → List Bool) (κ : ℕ) {δ : ℝ≥0} (hδ : 0 < δ) (pk : List Bool) :
    ∃ sig : List Bool, ∀ sig' : List Bool,
      (scheme.verify κ pk (msg κ) sig').eval true ≤
        (scheme.verify κ pk (msg κ) sig).eval true + (δ : ℝ≥0∞) := by
  let s : ℝ≥0∞ := ⨆ sig' : List Bool, (scheme.verify κ pk (msg κ) sig').eval true
  have hne : s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun _ => PMF.coe_le_one _ _)
  by_cases hzero : s = 0
  · refine ⟨[], fun sig' => ?_⟩
    have h0 : (scheme.verify κ pk (msg κ) sig').eval true ≤ 0 :=
      hzero ▸ le_iSup (fun sig' => (scheme.verify κ pk (msg κ) sig').eval true) sig'
    exact h0.trans (by simp)
  · have hpos : 0 < s.toNNReal := ENNReal.toNNReal_pos hzero hne
    have hltE : ((s.toNNReal - δ : ℝ≥0) : ℝ≥0∞) < s := by
      rw [← ENNReal.coe_toNNReal hne]
      exact ENNReal.coe_lt_coe.mpr (tsub_lt_self hpos hδ)
    obtain ⟨sig, hsig⟩ := lt_iSup_iff.mp hltE
    refine ⟨sig, fun sig' => ?_⟩
    have h1 : (scheme.verify κ pk (msg κ) sig').eval true ≤ s :=
      le_iSup (fun sig' => (scheme.verify κ pk (msg κ) sig').eval true) sig'
    have h2 : s ≤ ((s.toNNReal - δ : ℝ≥0) : ℝ≥0∞) + (δ : ℝ≥0∞) := by
      rw [← ENNReal.coe_add, ← ENNReal.coe_toNNReal hne]
      exact ENNReal.coe_le_coe.mpr le_tsub_add
    exact h1.trans (h2.trans (add_le_add hsig.le le_rfl))

/-- For every `delta > 0`, there exists a deterministic predictor `guess` (with constant call
budget `6`) whose real-world acceptance probability against `scheme.toProtocol` comes within
`delta` of `scheme.correctProb kappa (msg kappa)`. -/
theorem exists_sigPredictor {SK : Type} (scheme : PlainSigScheme SK)
    (msg : ℕ → List Bool) (κ : ℕ) (z : List Bool) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ guess : List Bool → List Bool,
      scheme.correctProb κ (msg κ) ≤
        Game.succProbability (exec scheme.toProtocol (dummyAdversary 2 _ _) ∅
          (forgePredictEnv guess msg) κ z).eval + δ := by
  choose guess hguess using exists_eps_opt_sig scheme msg κ hδ
  refine ⟨guess, ?_⟩
  rw [eval_exec_real_forgePredictEnv]
  let gR : Game := ProbComp.eval do
    let (pk0, _) ← scheme.keyGen κ
    scheme.verify κ pk0 (msg κ) (guess pk0)
  have hE : scheme.correctGame κ (msg κ) true ≤ gR true + (δ : ℝ≥0∞) := by
    rw [PlainSigScheme.correctGame, ProbComp.eval_bind, PMF.bind_apply]
    change _ ≤ (ProbComp.eval (scheme.keyGen κ >>= fun p =>
      scheme.verify κ p.1 (msg κ) (guess p.1))) true + (δ : ℝ≥0∞)
    rw [ProbComp.eval_bind, PMF.bind_apply]
    calc ∑' p : List Bool × SK, (scheme.keyGen κ).eval p *
            (ProbComp.eval (scheme.sign κ p.2 (msg κ) >>= fun sig =>
              scheme.verify κ p.1 (msg κ) sig)) true
        ≤ ∑' p : List Bool × SK, (scheme.keyGen κ).eval p *
            ((scheme.verify κ p.1 (msg κ) (guess p.1)).eval true + (δ : ℝ≥0∞)) := by
          refine tsum_le_tsum fun ⟨pk, sk⟩ => ?_
          refine mul_le_mul_right ?_ _
          rw [ProbComp.eval_bind, PMF.bind_apply]
          calc ∑' sig, (scheme.sign κ sk (msg κ)).eval sig *
                  (scheme.verify κ pk (msg κ) sig).eval true
              ≤ ∑' sig, (scheme.sign κ sk (msg κ)).eval sig *
                  ((scheme.verify κ pk (msg κ) (guess pk)).eval true + (δ : ℝ≥0∞)) :=
                tsum_le_tsum fun sig => mul_le_mul_right (hguess pk sig) _
            _ = (∑' sig, (scheme.sign κ sk (msg κ)).eval sig) *
                  ((scheme.verify κ pk (msg κ) (guess pk)).eval true + (δ : ℝ≥0∞)) :=
                ENNReal.tsum_mul_right
            _ = (scheme.verify κ pk (msg κ) (guess pk)).eval true + (δ : ℝ≥0∞) := by
                rw [(scheme.sign κ sk (msg κ)).eval.tsum_coe, one_mul]
      _ = (∑' p : List Bool × SK, (scheme.keyGen κ).eval p *
            (scheme.verify κ p.1 (msg κ) (guess p.1)).eval true) +
          (∑' p : List Bool × SK, (scheme.keyGen κ).eval p * (δ : ℝ≥0∞)) := by
          simp_rw [mul_add]
          exact tsum_add
      _ = (∑' p : List Bool × SK, (scheme.keyGen κ).eval p *
            (scheme.verify κ p.1 (msg κ) (guess p.1)).eval true) + (δ : ℝ≥0∞) := by
          rw [ENNReal.tsum_mul_right, (scheme.keyGen κ).eval.tsum_coe, one_mul]
  refine ENNReal.coe_le_coe.mp ?_
  rw [PlainSigScheme.correctProb, Game.succProbability, Game.succProbability,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ true), ENNReal.coe_add,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ true)]
  exact hE

/-- **Quantitative statistical trade-off for `toProtocol`:** for every `scheme`, simulator `S`,
`(kappa, z)`, and `delta > 0`, some constant-budget predictor `guess` achieves
`scheme.correctProb kappa (msg kappa) <= advantage ... + delta`. -/
theorem correctProb_le_advantage_add {SK : Type} (scheme : PlainSigScheme SK)
    (msg : ℕ → List Bool)
    (S : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR
      (RoutedNetQ 2 SigInput PlainSigNetQ) (RoutedNetR SigOutput PlainSigNetR))
    (κ : ℕ) (z : List Bool) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ guess : List Bool → List Bool,
      scheme.correctProb κ (msg κ) ≤
        advantage scheme.toProtocol fsig.toProtocol
          (dummyAdversary 2 _ _) S ∅ (forgePredictEnv guess msg) κ z + δ := by
  obtain ⟨guess, hmap⟩ := exists_sigPredictor scheme msg κ z hδ
  refine ⟨guess, hmap.trans ?_⟩
  have htri := Game.succProbability_le_add_of_advantage_le
    (g₀ := (exec scheme.toProtocol (dummyAdversary 2 _ _) ∅ (forgePredictEnv guess msg) κ z).eval)
    (g₁ := (exec fsig.toProtocol S ∅ (forgePredictEnv guess msg) κ z).eval) le_rfl
  have hzero : Game.succProbability (exec fsig.toProtocol S ∅
      (forgePredictEnv guess msg) κ z).eval = 0 :=
    succProbability_exec_fsig_sigForgeEnv_eq_zero _ _ _ _ S κ z
  rw [hzero, zero_add] at htri
  exact add_le_add htri le_rfl

private theorem false_of_forgePredict_adv_le {SK : Type} (scheme : PlainSigScheme SK)
    (msg : ℕ → List Bool)
    (S : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR
      (RoutedNetQ 2 SigInput PlainSigNetQ) (RoutedNetR SigOutput PlainSigNetR))
    {κ : ℕ} {e : ℝ≥0} (hgap : e < scheme.correctProb κ (msg κ))
    (hbd : ∀ guess : List Bool → List Bool,
      advantage scheme.toProtocol fsig.toProtocol
        (dummyAdversary 2 _ _) S ∅ (forgePredictEnv guess msg) κ [] ≤ e) : False := by
  have hδ : 0 < (scheme.correctProb κ (msg κ) - e) / 2 := by
    have hpos : 0 < scheme.correctProb κ (msg κ) - e := tsub_pos_of_lt hgap
    positivity
  obtain ⟨guess, hle⟩ := correctProb_le_advantage_add scheme msg S κ [] hδ
  have hcomb : (scheme.correctProb κ (msg κ) : ℝ) ≤
      (e : ℝ) + ((scheme.correctProb κ (msg κ) : ℝ) - (e : ℝ)) / 2 := by
    have := NNReal.coe_le_coe.mpr (hle.trans (add_le_add (hbd guess) le_rfl))
    push_cast [NNReal.coe_sub hgap.le] at this
    exact this
  linarith [NNReal.coe_lt_coe.mpr hgap]

/-- Concrete statistical impossibility against the dummy adversary for `scheme.toProtocol`. -/
theorem not_emulatesDummyWithin_fsig {SK : Type} (scheme : PlainSigScheme SK)
    (msg : ℕ → List Bool) (pD : Polynomial ℕ) (err : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : err 6 κ < scheme.correctProb κ (msg κ)) :
    ¬ EmulatesDummyWithin scheme.toProtocol fsig.toProtocol pD err := by
  rintro ⟨S, _, hadv⟩
  refine false_of_forgePredict_adv_le scheme msg S hgap fun guess => hadv ∅ _ 6 ?_ κ []
  intro κ' z'
  simpa only [Polynomial.eval_ofNat] using isQueryBounded_forgePredictEnv guess msg κ' z'

/-- Concrete statistical UC impossibility (`RealizesWithin`) for `scheme.toProtocol`. -/
theorem not_realizesWithin_fsig {SK : Type} (scheme : PlainSigScheme SK)
    (msg : ℕ → List Bool) (g : Polynomial ℕ)
    (err : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : err 1 6 κ < scheme.correctProb κ (msg κ)) :
    ¬ RealizesWithin scheme.toProtocol fsig g err :=
  fun h => h.emulatesDummyWithin.elim fun pD ⟨_, hd⟩ =>
    not_emulatesDummyWithin_fsig scheme msg pD (err 1) κ hgap hd

/-- Asymptotic statistical UC impossibility (`Realizes`) for `scheme.toProtocol`: no plain-model
signature scheme whose correctness on `msg kappa` is eventually at least a positive constant `c`
statistically UC-realizes `fsig`. -/
theorem not_realizes_fsig {SK : Type} (scheme : PlainSigScheme SK)
    (msg : ℕ → List Bool) {c : ℝ≥0} (hc : 0 < c)
    (hcorr : ∀ᶠ κ in Filter.atTop, c ≤ scheme.correctProb κ (msg κ)) :
    ¬ Realizes scheme.toProtocol fsig := by
  intro hreal
  obtain ⟨S, _, _, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨ν, hν_neg, hν⟩ := hsim 6
  have ht : ∀ᶠ κ in Filter.atTop, ν κ < c := by
    simpa only [pow_zero, one_mul] using (hν_neg 0).eventually_lt_const hc
  obtain ⟨κ, hκ_corr, hκ_lt⟩ := (hcorr.and ht).exists
  refine false_of_forgePredict_adv_le scheme msg S (hκ_lt.trans_le hκ_corr) fun guess =>
    hν ∅ _ ?_ κ []
  intro κ' z'
  simpa only [Polynomial.eval_ofNat] using isQueryBounded_forgePredictEnv guess msg κ' z'

/-! ### Attack 2: query-bounded active MITM against unauthenticated `toUnauthProtocol` -/

/-- Active man-in-the-middle environment at `C = empty`: samples
`(pkA, skA) <- scheme.keyGen kappa`, injects `pkA` via `deliverKeyGen pkA`, signs `msg kappa` with
`skA`, and asks verifier `1` to verify under the key returned by `0.pollKey`. Unlike
`forgePredictEnv`, this environment makes no unbounded local computation. -/
def mitmForgeEnv {SK : Type} (scheme : PlainSigScheme SK) (msg : ℕ → List Bool) :
    Environment 2 SigInput SigOutput
      (RoutedNetQ 2 SigInput PlainSigNetQ) (RoutedNetR SigOutput PlainSigNetR) :=
  sigForgeEnv
    (fun κ _ => scheme.keyGen κ)
    (fun (pkA, _) => .inr (.deliverKeyGen pkA))
    (fun κ (_, skA) _ => (fun sig => (msg κ, sig)) <$> scheme.sign κ skA (msg κ))
    (.inr .deliverVerify)

/-- Total call budget `bKG + bS + 6` for `mitmForgeEnv scheme msg`. -/
theorem isQueryBounded_mitmForgeEnv {SK : Type} (scheme : PlainSigScheme SK)
    (msg : ℕ → List Bool) {κ bKG bS : ℕ} (z : List Bool)
    (hKG : (scheme.keyGen κ).IsQueryBounded bKG)
    (hS : ∀ sk m, (scheme.sign κ sk m).IsQueryBounded bS) :
    OracleComp.IsQueryBounded (mitmForgeEnv scheme msg κ z) (bKG + bS + 6) :=
  isQueryBounded_sigForgeEnv z hKG fun (_, skA) _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (hS skA (msg κ))

/-- External query budget `6` for `mitmForgeEnv scheme msg`. -/
theorem isExtQueryBounded_mitmForgeEnv {SK : Type} (scheme : PlainSigScheme SK)
    (msg : ℕ → List Bool) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (mitmForgeEnv scheme msg κ z) 6 :=
  isExtQueryBounded_sigForgeEnv _ _ _ _ κ z

/-- Exact real-world execution law of `mitmForgeEnv scheme msg` against
`scheme.toUnauthProtocol`. -/
theorem eval_exec_real_mitmForgeEnv_unauth {SK : Type} (scheme : PlainSigScheme SK)
    (msg : ℕ → List Bool) (κ : ℕ) (z : List Bool) :
    (exec scheme.toUnauthProtocol (dummyAdversary 2 _ _) ∅
        (mitmForgeEnv scheme msg) κ z).eval = scheme.correctGame κ (msg κ) := by
  have h := Internal.eval_exec_real_sigForgeEnv_toProtocolWith scheme true
    (fun κ _ => scheme.keyGen κ) Prod.fst
    (fun κ (_, skA) _ => (fun sig => (msg κ, sig)) <$> scheme.sign κ skA (msg κ)) κ z
  refine h.trans ?_
  dsimp only [PlainSigScheme.correctGame]
  rw [ProbComp.eval_bind, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨pkA, skA⟩ => ?_)
  simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_const, PMF.bind_map,
    Function.comp_def]

/-- **Active MITM quantitative trade-off for `toUnauthProtocol`:** for every `scheme`, simulator
`S`, and `(kappa, z)`,
`scheme.correctProb kappa (msg kappa) <= advantage scheme.toUnauthProtocol fsig.toProtocol
  (dummyAdversary) S empty (mitmForgeEnv scheme msg) kappa z`. -/
theorem correctProb_le_advantage_unauth {SK : Type} (scheme : PlainSigScheme SK)
    (msg : ℕ → List Bool)
    (S : ExecAdversary 2 SigInput SigOutput SigBackQ SigBackR
      (RoutedNetQ 2 SigInput PlainSigNetQ) (RoutedNetR SigOutput PlainSigNetR))
    (κ : ℕ) (z : List Bool) :
    scheme.correctProb κ (msg κ) ≤
      advantage scheme.toUnauthProtocol fsig.toProtocol
        (dummyAdversary 2 _ _) S ∅ (mitmForgeEnv scheme msg) κ z := by
  rw [PlainSigScheme.correctProb, ← eval_exec_real_mitmForgeEnv_unauth scheme msg κ z]
  have htri := Game.succProbability_le_add_of_advantage_le
    (g₀ := (exec scheme.toUnauthProtocol (dummyAdversary 2 _ _) ∅
      (mitmForgeEnv scheme msg) κ z).eval)
    (g₁ := (exec fsig.toProtocol S ∅ (mitmForgeEnv scheme msg) κ z).eval) le_rfl
  have hzero : Game.succProbability (exec fsig.toProtocol S ∅
      (mitmForgeEnv scheme msg) κ z).eval = 0 :=
    succProbability_exec_fsig_sigForgeEnv_eq_zero _ _ _ _ S κ z
  rw [hzero, zero_add] at htri
  exact htri

/-- Concrete active MITM impossibility against the dummy adversary for `toUnauthProtocol`. -/
theorem not_emulatesDummyWithin_fsig_unauth {SK : Type} (scheme : PlainSigScheme SK)
    (msg : ℕ → List Bool) {pKG pS : Polynomial ℕ}
    (hKG : ∀ κ, (scheme.keyGen κ).IsQueryBounded (pKG.eval κ))
    (hS : ∀ κ sk m, (scheme.sign κ sk m).IsQueryBounded (pS.eval κ))
    (pD : Polynomial ℕ) (err : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : err (pKG + pS + 6) κ < scheme.correctProb κ (msg κ)) :
    ¬ EmulatesDummyWithin scheme.toUnauthProtocol fsig.toProtocol pD err := by
  rintro ⟨S, _, hadv⟩
  have hle := correctProb_le_advantage_unauth scheme msg S κ []
  have hZ : (mitmForgeEnv scheme msg).PolyBounded (pKG + pS + 6) := fun κ' z' => by
    simpa only [Polynomial.eval_add, Polynomial.eval_ofNat] using
      isQueryBounded_mitmForgeEnv scheme msg z' (hKG κ') (hS κ')
  have hbd := hadv ∅ (mitmForgeEnv scheme msg) (pKG + pS + 6) hZ κ []
  exact not_lt_of_ge (hle.trans hbd) hgap

/-- Concrete active MITM UC impossibility (`RealizesWithin`) for `toUnauthProtocol`. -/
theorem not_realizesWithin_fsig_unauth {SK : Type} (scheme : PlainSigScheme SK)
    (msg : ℕ → List Bool) {pKG pS : Polynomial ℕ}
    (hKG : ∀ κ, (scheme.keyGen κ).IsQueryBounded (pKG.eval κ))
    (hS : ∀ κ sk m, (scheme.sign κ sk m).IsQueryBounded (pS.eval κ))
    (g : Polynomial ℕ) (err : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : err 1 (pKG + pS + 6) κ < scheme.correctProb κ (msg κ)) :
    ¬ RealizesWithin scheme.toUnauthProtocol fsig g err :=
  fun h => h.emulatesDummyWithin.elim fun pD ⟨_, hd⟩ =>
    not_emulatesDummyWithin_fsig_unauth scheme msg hKG hS pD (err 1) κ hgap hd

/-- Asymptotic active MITM UC impossibility (`Realizes`) for `toUnauthProtocol` using only the
query-bounded environment `mitmForgeEnv scheme msg`. -/
theorem not_realizes_fsig_unauth {SK : Type} (scheme : PlainSigScheme SK)
    (msg : ℕ → List Bool) {pKG pS : Polynomial ℕ}
    (hKG : ∀ κ, (scheme.keyGen κ).IsQueryBounded (pKG.eval κ))
    (hS : ∀ κ sk m, (scheme.sign κ sk m).IsQueryBounded (pS.eval κ))
    {c : ℝ≥0} (hc : 0 < c)
    (hcorr : ∀ᶠ κ in Filter.atTop, c ≤ scheme.correctProb κ (msg κ)) :
    ¬ Realizes scheme.toUnauthProtocol fsig := by
  intro hreal
  obtain ⟨S, _, _, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨ν, hν_neg, hν⟩ := hsim (pKG + pS + 6)
  have ht : ∀ᶠ κ in Filter.atTop, ν κ < c := by
    simpa only [pow_zero, one_mul] using (hν_neg 0).eventually_lt_const hc
  obtain ⟨κ, hκ_corr, hκ_lt⟩ := (hcorr.and ht).exists
  have hle := correctProb_le_advantage_unauth scheme msg S κ []
  have hZ : (mitmForgeEnv scheme msg).PolyBounded (pKG + pS + 6) := fun κ' z' => by
    simpa only [Polynomial.eval_add, Polynomial.eval_ofNat] using
      isQueryBounded_mitmForgeEnv scheme msg z' (hKG κ') (hS κ')
  have hbd := hν ∅ (mitmForgeEnv scheme msg) hZ κ []
  exact not_lt_of_ge (hκ_corr.trans (hle.trans hbd)) hκ_lt

/-! ### Closed non-vacuous and tightness witnesses -/

private def constSigScheme : PlainSigScheme Unit where
  keyGen _ := pure ([true], ())
  sign _ _ m := pure m
  verify _ pk m s := pure (decide (pk = [true] ∧ s = m))

private def halfSigScheme : PlainSigScheme Unit where
  keyGen _ := pure ([], ())
  sign _ _ _ := pure []
  verify _ _ _ _ := do
    let bits ← BitString.uniformBits 1
    pure (bits.headD false)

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

private theorem halfSigScheme_correctProb (κ : ℕ) (m : List Bool) :
    halfSigScheme.correctProb κ m = (1 / 2 : ℝ≥0) := by
  have ht : (((BitString.uniformBits 1).eval.map fun bits : List Bool => bits.headD false) true) =
      ((2 : ℝ≥0∞)⁻¹) := by
    rw [BitString.eval_uniformBits, PMF.map_apply, tsum_eq_single [true]]
    · simp [BitString.uniformList_apply]
    · intro l hl
      by_cases hlen : l.length = 1
      · rcases l with _ | ⟨b, _ | _⟩
        · simp at hlen
        · cases b <;> simp_all
        · simp at hlen
      · simp [BitString.uniformList_apply, hlen]
  simp only [PlainSigScheme.correctProb, PlainSigScheme.correctGame, halfSigScheme,
    Game.succProbability]
  change (ProbComp.eval ((fun bits : List Bool => bits.headD false) <$>
    BitString.uniformBits 1) true).toNNReal = _
  rw [ProbComp.eval_map, ht, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div]

-- Non-vacuous witness: `constSigScheme.toProtocol` (`correctProb = 1`) does not statistically
-- UC-realize `fsig`.
private example : ¬ Realizes constSigScheme.toProtocol fsig :=
  not_realizes_fsig constSigScheme (fun _ => []) (c := 1) (by norm_num)
    (Filter.Eventually.of_forall fun κ => (constSigScheme_correctProb κ []).ge)

-- Non-vacuous witness: `constSigScheme.toUnauthProtocol` does not UC-realize `fsig` via
-- query-bounded `mitmForgeEnv`.
private example : ¬ Realizes constSigScheme.toUnauthProtocol fsig :=
  not_realizes_fsig_unauth constSigScheme (fun _ => []) (pKG := 0) (pS := 0)
    (fun _ => show OracleComp.IsQueryBounded (pure ([true], ()) : ProbComp _) _ from
      by simpa only [Polynomial.eval_zero] using OracleComp.IsCostBounded.pure ([true], ()) 0)
    (fun _ _ m => show OracleComp.IsQueryBounded (pure m : ProbComp _) _ from
      by simpa only [Polynomial.eval_zero] using OracleComp.IsCostBounded.pure m 0)
    (c := 1) (by norm_num)
    (Filter.Eventually.of_forall fun κ => (constSigScheme_correctProb κ []).ge)

-- Non-trivial fractional witness: `halfSigScheme` has `0 < correctProb = 1/2 < 1` and fails
-- concrete `EmulatesDummyWithin` at error bound `1/4 < 1/2`.
private example :
    0 < halfSigScheme.correctProb 0 [] ∧ halfSigScheme.correctProb 0 [] < 1 ∧
      ¬ EmulatesDummyWithin halfSigScheme.toUnauthProtocol fsig.toProtocol
          0 (fun _ _ => (1 / 4 : ℝ≥0)) := by
  refine ⟨by rw [halfSigScheme_correctProb]; norm_num,
    by rw [halfSigScheme_correctProb]; norm_num, ?_⟩
  exact not_emulatesDummyWithin_fsig_unauth halfSigScheme (fun _ => []) (pKG := 0) (pS := 0)
    (fun _ => show OracleComp.IsQueryBounded (pure ([], ()) : ProbComp _) _ from
      by simpa only [Polynomial.eval_zero] using OracleComp.IsCostBounded.pure ([], ()) 0)
    (fun _ _ _ => show OracleComp.IsQueryBounded (pure [] : ProbComp _) _ from
      by simpa only [Polynomial.eval_zero] using OracleComp.IsCostBounded.pure [] 0)
    0 (fun _ _ => (1 / 4 : ℝ≥0)) 0
    (by rw [halfSigScheme_correctProb]; norm_num)

-- Tightness witness: `rejectSigScheme` achieves `correctProb = 0`, matching the exact `0`
-- baseline of `fsig`.
private example (κ : ℕ) (m : List Bool) : rejectSigScheme.correctProb κ m = 0 := by
  simp only [PlainSigScheme.correctProb, PlainSigScheme.correctGame, rejectSigScheme,
    Game.succProbability]
  uc_norm
  simp

end Cslib.Crypto.Protocols.UC
