/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWExecCut
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfHCom2OT
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-Capped UC Emulation for `n`-Party Authenticated GMW over `(fHCom2Word, fot Bool)`

`AuthGMWMultiParty.AuthGMWWordOfHCom2OT` emulates `fAuthGMWWord n cap` by
`authGMWWordProtocolOfHCom2OT n cap` over local ideal pairwise `fHCom2Word` and `fot Bool` into the
uncapped target `authGMWWordTarget`, which imposes no `Computational.ExecCap` on the untruncated
ideal execution (`#10521`). This module restates the emulation into the existing
`Computational.Profile.execCut` target `authGMWExecCutTarget` (publicly re-exported from
`AuthGMWMultiParty.AuthGMWExecCut`) and certifies that both untruncated closed executions have
uniform strict-PPT output laws (`#1212`).

## Where the caps come from

* **Ideal `ProtocolCap`.** Every routed reply of `fAuthGMWWord n cap` encodes in at most
  `authGMWDummyReplyBound n` bits, so `protocolCap_fAuthGMWWord` (re-exported from
  `AuthGMWMultiParty.AuthGMWExecCut`) holds for every simulator and every environment, and
  `tests_authGMWExecCutTarget_iff` reduces `authGMWExecCutTarget` admission to `Environment.IsPPT`
  together with `Computational.AdversaryCap`.
* **Ideal `AdversaryCap` and `ExecCap`.** A strict-PPT certificate bounds a reply only relative to
  the incoming request and stored state, so an environment feeding replies back as requests can
  double their length in each round. `authGMWWordOfHCom2OTExecCutSource` therefore requires a
  polynomial-time computable unary bound on the environment's total `WordInterface.requestCost`
  (definitionally equal to `HasPolyRequestCost`, written out directly so `UC.PPT.Concrete` stays a
  private import rather than a public one, matching the expanded signatures of `AuthGMWExecCut`,
  `MultiHComWordOfBitOTExecCut`, and `MaliciousGMWWordOfHCom2ExecCut`). Under it,
  `execCap_fAuthGMWWord_authGMWWordSimOfHCom2OT_of_cost` specializes
  `execCap_fAuthGMWWord_of_cost` to `authGMWWordSimOfHCom2OT_isPPT`. For a composed simulator
  `compSim (authGMWWordSimOfHCom2OT n cap) A`,
  `execCap_fAuthGMWWord_compSim_authGMWWordSimOfHCom2OT_of_cost` composes `A`'s reachable
  `Computational.ReplyCap` on `Z` with `authGMWWordSimOfHCom2OT`'s reachable
  `Computational.ReplyCap` on `absorbAdversary C A Z` (via `hasPolyRequestCost_absorbAdversary`),
  requiring only `Adversary.IsPPT` and `AdversaryRequestCostBounded` on `A` without
  `SteadyAdversaryAdmissible`.
* **Real `ExecCap`.** Because the underlying `fHCom2Word` subroutines echo queried slot indices and
  index lists, `authGMWWordProtocolOfHCom2OT n cap` is not globally reply-bounded.
  `execCap_authGMWWordProtocolOfHCom2OT_of_cost` transports the environment's request-cost bound
  through any strict-PPT `AdversaryRequestCostBounded` adversary `A` via
  `hasPolyRequestCost_absorbAdversary` and applies `Machine.IsPPTFamily.replyCapOn_of_cost` to
  `authGMWWordProtocolOfHCom2OT_isPPT`, requiring neither `SteadyAdversaryAdmissible`, nor
  `Environment.IsPPT`, nor a call bound.
* **Closed strict-PPT output laws.** `isPPT_real_exec_authGMWWordOfHCom2OT_execCut` invokes
  `isPPT_exec_of_reachable` directly. `isPPT_ideal_exec_authGMWWordOfHCom2OT_execCut` absorbs `A`
  into `Z` via `exec_compSim`, `Environment.IsPPT.absorbAdversary_of_reachable`, and
  `hasPolyRequestCost_absorbAdversary`, then applies `isPPT_exec_of_reachable` to
  `authGMWWordSimOfHCom2OT n cap`. Neither theorem requires `SteadyAdversaryAdmissible`, a call
  bound, or `PolynomiallyBounded cap`.

## Request cost versus call bound

`WordInterface.requestCost` charges `0` for private uniform samples and `(request q).length + 1` for
each external oracle query, and the bound `B (κ, z)` in `authGMWWordOfHCom2OTExecCutSource` may
depend on the auxiliary word `z`. By contrast, `OracleComp.IsQueryBounded` (used in
`Environment.PolyBounded` and `advantage_authGMWWordProtocolOfHCom2OT_compSim_le`) charges `1` for
every step including private samples, ignores request-word lengths, and `Environment.PolyBounded`
requires a single polynomial in `κ` independent of `z`. The two conditions are therefore
incomparable:

* For downward-closed `C` (`∀ i j : Fin n, i < j → j ∈ C → i ∈ C`),
  `authGMWWordOfHCom2OTExecCutSource` restricts `authGMWOfHCom2OTSource` by excluding
  reply-feedback environments whose request lengths grow with arbitrary replies.
* For non-downward-closed `C`, `authGMWWordOfHCom2OTExecCutSource` is incomparable with
  `authGMWOfHCom2OTSource`: it excludes reply-feedback environments that happen to have a
  polynomial call bound, yet drops `authGMWOfHCom2OTSource`'s
  `∃ pZ, (absorbAdversary C A Z).PolyBounded pZ` requirement, so its `tester` predicate depends only
  on `Z` (not on `A`, `C`, `cap`, the protocol, or the simulator).

Closeness still follows from `advantage_authGMWWordProtocolOfHCom2OT_compSim_le` and
`negligible_authGMWOfHCom2OTErr` without a call bound: `hasPolyRequestCost_absorbAdversary` bounds
the external-query count (`ProbOracleComp.IsQueryBounded`) of `absorbAdversary C A Z κ z` by a
polynomial-time unary `B (κ, z)`. A private one-sided coin-fixing induction over closed machines
(not using `ProbOracleComp.coinLaw`, which requires finite reply types whereas
`AuthGMWOfHCom2OTRealR n` is infinite) fixes each private sample to an outcome maximizing the
one-sided acceptance-mass difference, producing a coin-free `OracleComp.IsQueryBounded` program of
the same budget `B (κ, z)`. Against any uniform strict-PPT auxiliary-input sampler,
`IsPPTOn.length_le` bounds `z.length` polynomially in `κ`, turning `B (κ, z)` into a
`PolynomiallyBounded` schedule in `κ`. The protocol, simulators, and pointwise error bounds
`authGMWOfHCom2OTBaseErr` and `authGMWOfHCom2OTErr` are unchanged.

## Model boundary

Every result is an intermediate step toward `#1212`, neither `Computational.Realizes` nor
`Computational.BoundedEmulation`, in this library's constant-party, single-session,
static-corruption (`C : Finset (Fin n)`), pull-based, uniform strict-PPT word-port UC model, with no
computational hardness assumption. No equivalence with interactive Turing machine UC [Canetti2020]
is claimed. The `_of_syncBarrier` suffix marks the inherited synchronous-barrier and
implicit-broadcast stand-ins:

* **Synchronous barriers and implicit broadcast (`#1212`):** inherits `authGMWHybridWord`'s
  monolithic `AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated `AuthGMWNetQ.abort` barriers,
  direct corruption-set branching, implicit relay of the input owner's `mpGMWPairLinIn` check, and
  shared write-once public transcript (`AuthGMWHybridState.pub`), together with
  `multiHComHybridWord`'s implicit non-equivocating authenticated broadcast
  (`MultiHComHybridWordState.pub`, not an explicit broadcast subroutine) and unconditional
  synchronous abort (`MultiHComNetQ.abort` / `MultiHComHybridWordState.setAbortAll`, even when
  `C = ∅`).
* **Local hybrid functionalities and inline channels (`#1212`):** `pairCount n` local ideal
  pairwise `fHCom2Word` sessions (inside `multiHComWordProtocol` on session `0`) and, on each of the
  `pairCount n` tail sessions, one local ideal `fHCom2Word` session (inside `comAndWordProtocol`)
  plus nested dynamic-SID local ideal `fot Bool` sessions (inside `dynStringOTWordProtocol`,
  oriented `pair0 e → pair1 e`). The authenticated ciphertext channel of `stringOTHybrid` and the
  authenticated proof announcement of `comAndHybridWord` are modeled inline, and challenge
  deliveries accept adversary-supplied bit lists.
* **Adversaries (`#5293`):** `authGMWWordOfHCom2OTExecCutSource` inherits
  `SteadyAdversaryAdmissible` from `authGMWOfHCom2OTSource` (so
  `authGMWOfHCom2OTSource_eligible_dummy` applies definitionally) in order to certify
  `isPPT_compSim_authGMWWordSimOfHCom2OT` for target eligibility in the witness and emulation
  theorems. The execution-cap and closed-execution `IsPPT` theorems require only `Adversary.IsPPT`
  and `AdversaryRequestCostBounded` (implied by `SteadyAdversaryAdmissible.requestCostBounded`,
  dropping `steady` and relaxing the budget in `sends` to `PolyBounded`).
* **Environments (`#10521`):** the uniform polynomial-time computable unary
  `WordInterface.requestCost` bound holds over every sequence of oracle replies, not only reachable
  ones, excluding some strict-PPT environments admitted by `authGMWOfHCom2OTSource`.
* **Ideal endpoint:** only the word-state `fAuthGMWWord n cap` endpoint is targeted here, matching
  `authGMWExecCutTarget`; abstract `fAuthGMW n cap` stores total functions on `ℕ` and carries no
  `WordCodec` or `IdealFunctionality.IsPPT` certificate.
* **Party count and capacity schedule:** `n ≥ 1` (`[NeZero n]`) is a fixed constant, not a function
  of `κ` (at `n = 0`, no total party `WordPort` exists; at `n = 1`, `pairCount 1 = 0`). The
  execution-cap and closed-execution `IsPPT` theorems assume
  `ComputableInPolyTime cap encUnary encNat` (inherited from `authGMWWordProtocolOfHCom2OT_isPPT`,
  `authGMWWordSimOfHCom2OT_isPPT`, and `fAuthGMWWord_isPPT`, admitting e.g. `cap κ = 2 ^ κ` without
  `PolynomiallyBounded cap`). The witness and emulation theorems additionally assume
  `PolynomiallyBounded cap`.
* **Auxiliary input and computability:** `Computational.Close` quantifies over uniform strict-PPT
  auxiliary-input samplers (`IsPPTOn encUnary encBits`) rather than non-uniform advice.
  `authGMWWordOfHCom2OTExecCutSource` is `noncomputable` (inheriting from
  `authGMWOfHCom2OTSource` and `authGMWOfHCom2OTRealNetPort`), and `authGMWWordProtocolOfHCom2OT`
  and `authGMWWordSimOfHCom2OT` are declared inside a `noncomputable section` in
  `AuthGMWMultiParty.AuthGMWWordOfHCom2OT`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.authGMWWordOfHCom2OTExecCutSource`: `authGMWOfHCom2OTSource` with its
  `tester` replaced by a simulator-, adversary-, protocol-, and corruption-set-independent
  polynomial-time computable unary `WordInterface.requestCost` bound on the environment (paired with
  `Cslib.Crypto.Protocols.UC.authGMWExecCutTarget`, re-exported from
  `AuthGMWMultiParty.AuthGMWExecCut`).

## Main results

* `Cslib.Crypto.Protocols.UC.execCap_authGMWWordProtocolOfHCom2OT_of_cost`: real-side
  `Computational.ExecCap` under `Adversary.IsPPT` and `AdversaryRequestCostBounded` alone.
* `Cslib.Crypto.Protocols.UC.execCap_fAuthGMWWord_authGMWWordSimOfHCom2OT_of_cost` (direct
  specialization of `execCap_fAuthGMWWord_of_cost` to `authGMWWordSimOfHCom2OT_isPPT`) and
  `Cslib.Crypto.Protocols.UC.execCap_fAuthGMWWord_compSim_authGMWWordSimOfHCom2OT_of_cost`
  (steadiness-free composed-simulator cap): ideal-side `Computational.ExecCap`.
* `Cslib.Crypto.Protocols.UC.authGMWWordOfHCom2OT_execCut_dummy_witness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.authGMWWordOfHCom2OT_execCut_admissible_witness_of_syncBarrier`, and
  `Cslib.Crypto.Protocols.UC.authGMWWordOfHCom2OT_emulatesOn_execCut_admissible_of_syncBarrier`:
  witnesses and emulation into `authGMWExecCutTarget`.
* `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_authGMWWordOfHCom2OT_execCut` and
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_authGMWWordOfHCom2OT_execCut`: uniform closed
  strict-PPT output laws of the untruncated ideal and real executions under `Adversary.IsPPT`,
  `AdversaryRequestCostBounded`, `Environment.IsPPT`, and the request-cost bound.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC realization
  and composition in the hybrid model, adapted here to this library's word-port framework.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707): multi-party GMW protocol context.
* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987]: string OT from bit OT.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Execution-capped source profile -/

/-- Library definition (no cited definition): execution-capped source profile for
`authGMWWordProtocolOfHCom2OT` over control port `control` (`#1212`, `#5293`, `#10521`). It keeps
the network port `authGMWOfHCom2OTRealNetPort n` and `SteadyAdversaryAdmissible` adversary condition
of `authGMWOfHCom2OTSource n control`, and replaces its `tester` by a polynomial-time computable
unary-encoded bound on the environment's total `WordInterface.requestCost` over all reply sequences
(definitionally `HasPolyRequestCost`, with no `Environment.PolyBounded` call bound). The `tester`
condition mentions neither the adversary, simulator, protocol, capacity schedule, nor corruption
set. -/
@[expose] noncomputable def authGMWWordOfHCom2OTExecCutSource (n : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2OTCompNetQ n) (AuthGMWOfHCom2OTCompNetR n) Q R :=
  { authGMWOfHCom2OTSource n control with
    tester := fun _ _ Z => ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec (authGMWPartyPort n) control).requestCost (Z κ z) (B (κ, z)) }

/-! ### Reachable reply-cap composition for `compSim` -/

private noncomputable def loweredMachineOracle {ιI ιJ State : Type}
    {I : ιI → Type} {J : ιJ → Type} (m : Machine I J)
    (iI : WordInterface I) (iJ : WordInterface J) (b : ℕ)
    (oI : iI.Channel × List Bool → StateT State PMF (List Bool)) :
    iJ.Channel × List Bool → StateT (m.State × State) PMF (List Bool) :=
  fun cw (sM, sO) =>
    let q := iJ.decodeQuery cw.1 cw.2
    (ProbOracleComp.runWith oI (ProbOracleComp.lowerWith iI b ((m.handle q).run sM)) sO).map
      fun ((r, sM'), sO') => (iJ.reply q r, (sM', sO'))

private theorem runWith_and_cont_of_repliesFitOn_bind {ιI ιJ α β State : Type}
    {I : ιI → Type} {J : ιJ → Type} (m : Machine I J)
    (iI : WordInterface I) (iJ : WordInterface J) (b L : ℕ)
    (oI : iI.Channel × List Bool → StateT State PMF (List Bool))
    (p : ProbOracleComp J α) (k : α → ProbOracleComp J β) :
    ∀ (sM : m.State) (sO : State),
      RepliesFitOn m iI iJ b L oI (p >>= k) sM sO →
      (ProbOracleComp.runWith (loweredMachineOracle m iI iJ b oI)
          (ProbOracleComp.lowerWith iJ L p) (sM, sO)).map
            (fun (a, sM', sO') => ((a, sM'), sO')) =
        ProbOracleComp.runWith oI (ProbOracleComp.lowerWith iI b (m.runFrom p sM)) sO ∧
      ∀ a sM' sO', ((a, sM'), sO') ∈
          (ProbOracleComp.runWith oI (ProbOracleComp.lowerWith iI b (m.runFrom p sM)) sO).support →
        RepliesFitOn m iI iJ b L oI (k a) sM' sO' := by
  induction p with
  | pure a =>
    intro sM sO hfit
    refine ⟨?_, fun a' sM' sO' hx => ?_⟩
    · change (ProbOracleComp.runWith (loweredMachineOracle m iI iJ b oI)
        (ProbOracleComp.lowerWith iJ L (pure a)) (sM, sO)).map _ = _
      uc_norm [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure]
    · have hrun : ProbOracleComp.runWith oI
          (ProbOracleComp.lowerWith iI b (m.runFrom (PFunctor.FreeM.pure a) sM)) sO =
          PMF.pure ((a, sM), sO) := by
        change ProbOracleComp.runWith oI (ProbOracleComp.lowerWith iI b (m.runFrom (pure a) sM))
          sO = _
        uc_norm [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure,
          ProbOracleComp.runWith_pure]
      rw [hrun, PMF.mem_support_pure_iff] at hx
      cases hx
      exact hfit
  | liftBind op cont ih =>
    intro sM sO hfit
    cases op with
    | inl j =>
      cases hfit with
      | coin next =>
        have hstep : PFunctor.FreeM.liftBind (Sum.inl j : ℕ ⊕ ιJ) cont =
            (ProbOracleComp.sample (ProbComp.unifFin j) >>= cont) := rfl
        refine ⟨?_, fun a sM' sO' hx => ?_⟩
        · uc_norm [hstep, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
            ProbOracleComp.simulate_sample, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_sample, ProbOracleComp.runWith_map]
          exact congrArg _ (funext fun u => (ih u sM sO (next u)).1)
        · uc_norm [hstep, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
            ProbOracleComp.simulate_sample, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_sample, ProbOracleComp.runWith_map] at hx
          obtain ⟨u, _, hu⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
          exact (ih u sM sO (next u)).2 a sM' sO' hu
    | inr q =>
      cases hfit with
      | query fits next =>
        have hstep : PFunctor.FreeM.liftBind (Sum.inr q : ℕ ⊕ ιJ) cont =
            (ProbOracleComp.query q >>= cont) := rfl
        refine ⟨?_, fun a sM' sO' hx => ?_⟩
        · uc_norm [hstep, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
            ProbOracleComp.simulate_query, WordInterface.lowerQuery, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, loweredMachineOracle]
          rw [iJ.decodeQuery_request]
          refine PMF.bind_congr_on_support _ _ _ fun ((r, sM₁), sO₁) hy => ?_
          rw [List.take_of_length_le (fits _ hy), iJ.decodeReply_reply]
          exact (ih r sM₁ sO₁ (next _ hy)).1
        · uc_norm [hstep, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
            ProbOracleComp.simulate_query, ProbOracleComp.runWith_bind] at hx
          obtain ⟨⟨⟨r, sM₁⟩, sO₁⟩, hy, hrest⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
          exact (ih r sM₁ sO₁ (next _ hy)).2 a sM' sO' hrest

private theorem repliesFitOn_coin_elim {ιI ιE α State : Type} {I : ιI → Type} {E : ιE → Type}
    {m : Machine I E} {iI : WordInterface I} {iE : WordInterface E} {b L j : ℕ}
    {o : iI.Channel × List Bool → StateT State PMF (List Bool)}
    {cont : Fin (j + 1) → ProbOracleComp E α} {sM : m.State} {sO : State}
    (h : RepliesFitOn m iI iE b L o (PFunctor.FreeM.liftBind (Sum.inl j) cont) sM sO)
    (u : Fin (j + 1)) : RepliesFitOn m iI iE b L o (cont u) sM sO := by
  cases h with
  | coin next => exact next u

private theorem repliesFitOn_compSim_of_reachable
    {n : ℕ} {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ AdvQ AdvR α State : Type}
    {party : WordPort (Fin n × In) (Option Out)}
    {net₁ : WordPort NetQ₁ NetR₁} {net₂ : WordPort NetQ₂ NetR₂} {control : WordPort AdvQ AdvR}
    (D : Machine (netSpec NetQ₂ NetR₂) (netSpec NetQ₁ NetR₁))
    (A : Machine (netSpec NetQ₁ NetR₁) (netSpec AdvQ AdvR))
    (b L_D L_A : ℕ)
    (oI : (WordInterface.exec party net₂).Channel × List Bool → StateT State PMF (List Bool))
    {prog : ProbOracleComp (execSpec n In Out AdvQ AdvR) α}
    {sA : (liftAdversary (n := n) (In := In) (Out := Out) A).State} {st : D.State × State}
    (hfitA : RepliesFitOn (liftAdversary (n := n) (In := In) (Out := Out) A)
      (WordInterface.exec party net₁) (WordInterface.exec party control) L_D L_A
      (loweredMachineOracle (liftAdversary D) (WordInterface.exec party net₂)
        (WordInterface.exec party net₁) b oI) prog sA st)
    (hfitD : RepliesFitOn (liftAdversary (n := n) (In := In) (Out := Out) D)
      (WordInterface.exec party net₂) (WordInterface.exec party net₁) b L_D oI
      (Prod.fst <$> (liftAdversary A).runFrom prog sA) st.1 st.2) :
    RepliesFitOn (liftAdversary (n := n) (In := In) (Out := Out) (A.comp D))
      (WordInterface.exec party net₂) (WordInterface.exec party control) b L_A oI
      prog (sA, st.1) st.2 := by
  induction hfitA with
  | pure a sA' st' =>
    exact RepliesFitOn.pure (m := liftAdversary (A.comp D)) a (sA', st'.1) st'.2
  | @coin j cont sA' st' _ ih =>
    rcases st' with ⟨sD, sO⟩
    have hD : Prod.fst <$> (liftAdversary (n := n) (In := In) (Out := Out) A).runFrom
        (PFunctor.FreeM.liftBind (Sum.inl j : ℕ ⊕ _) cont) sA' =
        PFunctor.FreeM.liftBind (Sum.inl j : ℕ ⊕ _) fun u =>
          Prod.fst <$> (liftAdversary A).runFrom (cont u) sA' := by
      change Prod.fst <$> (liftAdversary A).runFrom
        (OracleComp.query (Sum.inl j) >>= cont) sA' = _
      rw [Machine.runFrom_bind, Machine.runFrom_query_inl, bind_map_left, map_bind]
      rfl
    dsimp only at hfitD
    rw [hD] at hfitD
    exact .coin fun u => ih u (repliesFitOn_coin_elim hfitD u)
  | @query q cont sA' st' fits _ ih =>
    rcases st' with ⟨sD, sO⟩
    have hD : Prod.fst <$> (liftAdversary (n := n) (In := In) (Out := Out) A).runFrom
        (PFunctor.FreeM.liftBind (Sum.inr q : ℕ ⊕ _) cont) sA' =
        ((liftAdversary A).handle q).run sA' >>= fun y =>
          Prod.fst <$> (liftAdversary A).runFrom (cont y.1) y.2 := by
      change Prod.fst <$> (liftAdversary A).runFrom (ProbOracleComp.query q >>= cont) sA' = _
      rw [Machine.runFrom_bind, Machine.runFrom_query, map_bind]
    rw [hD] at hfitD
    obtain ⟨hrunEq, hcontD⟩ := runWith_and_cont_of_repliesFitOn_bind (liftAdversary D)
      (WordInterface.exec party net₂) (WordInterface.exec party net₁) b L_D oI _ _ sD sO hfitD
    have hcomp : ((liftAdversary (n := n) (In := In) (Out := Out) (A.comp D)).handle q).run
          (sA', sD) =
        Equiv.prodAssoc _ _ _ <$>
          (liftAdversary D).runFrom (((liftAdversary A).handle q).run sA') sD := by
      cases q with
      | inl p =>
        dsimp only [liftAdversary, Machine.liftRight, Machine.comp, StateT.lift, StateT.run]
        uc_norm [bind_pure_comp, Machine.runFrom_query]
      | inr e =>
        exact (Machine.liftRightProgram_map _ _ _).trans
          (congrArg _ (Machine.runFrom_liftRight_liftRightProgram _ D
            ((A.handle e).run sA') sD).symm)
    have hL : ProbOracleComp.runWith oI (ProbOracleComp.lowerWith (WordInterface.exec party net₂) b
          (((liftAdversary (A.comp D)).handle q).run (sA', sD))) sO =
        (ProbOracleComp.runWith oI (ProbOracleComp.lowerWith (WordInterface.exec party net₂) b
          ((liftAdversary D).runFrom (((liftAdversary A).handle q).run sA') sD)) sO).map
            (Prod.map (Equiv.prodAssoc _ _ _) id) := by
      rw [hcomp]
      exact (congrArg (fun p => ProbOracleComp.runWith oI p sO)
        (ProbOracleComp.simulate_map _ _ _)).trans (ProbOracleComp.runWith_map _ _ _ _)
    refine .query (fun x hx => ?_) (fun x hx => ?_)
    · rw [hL, ← hrunEq] at hx
      supp_cases hx with ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact fits y hy
    · rw [hL] at hx
      supp_cases hx with ⟨z, hz, rfl⟩
      have hz' := hrunEq.symm ▸ hz
      supp_cases hz' with ⟨⟨⟨r, sA''⟩, sD', sO'⟩, hy, rfl⟩
      exact ih ((r, sA''), (sD', sO')) hy (hcontD (r, sA'') sD' sO' hz)

private theorem adversaryCap_compSim_of_reachable
    {n : ℕ} {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ AdvQ AdvR : Type}
    {party : WordPort (Fin n × In) (Option Out)}
    {net₁ : WordPort NetQ₁ NetR₁} {net₂ : WordPort NetQ₂ NetR₂} {control : WordPort AdvQ AdvR}
    {D : Adversary n NetQ₁ NetR₁ NetQ₂ NetR₂} {A : Adversary n AdvQ AdvR NetQ₁ NetR₁}
    {C : Finset (Fin n)} {Z : Environment n In Out AdvQ AdvR}
    (hcapD : Computational.AdversaryCap party net₂ net₁ D C (absorbAdversary C A Z))
    (hcapA : Computational.AdversaryCap party net₁ control A C Z) :
    Computational.AdversaryCap party net₂ control (compSim D A) C Z := by
  obtain ⟨capD, hcapD_poly, hfitD⟩ := hcapD
  obtain ⟨capA, hcapA_poly, hfitA⟩ := hcapA
  refine ⟨fun e => capA ⟨e.secParam, capD e, e.aux⟩, by realize_ppt,
    fun e State oI sO ⟨sA0, sD0⟩ hs0 => ?_⟩
  supp_cases hs0 [liftAdversary, compSim, Machine.liftRight, Machine.comp,
    ProbComp.eval_bind, ProbComp.eval_pure] with ⟨sD', hsD', sA', hsA', hEq⟩
  cases hEq
  have hD0 := hfitD e State oI sO sD0 hsD'
  have hinitMem : ((sA0, sD0), sO) ∈ (ProbOracleComp.runWith oI
      (ProbOracleComp.lowerWith (WordInterface.exec party net₂) e.replyBound
        ((liftAdversary (n := n) (In := In) (Out := Out) (D e.secParam C)).runFrom
          (ProbOracleComp.sample (A e.secParam C).init) sD0)) sO).support := by
    have hrun := Machine.runFrom_sample
      (liftAdversary (n := n) (In := In) (Out := Out) (D e.secParam C))
      (A e.secParam C).init sD0
    rw [hrun, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_sample, ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(sA0, sO),
      (PMF.mem_support_map_iff _ _ _).mpr ⟨sA0, hsA', rfl⟩, rfl⟩
  have hD1 := (runWith_and_cont_of_repliesFitOn_bind (liftAdversary (D e.secParam C))
    (WordInterface.exec party net₂) (WordInterface.exec party net₁) e.replyBound (capD e) oI
    (ProbOracleComp.sample (A e.secParam C).init)
    (fun sA => Prod.fst <$> (liftAdversary (A e.secParam C)).runFrom (Z e.secParam e.aux) sA)
    sD0 sO hD0).2 sA0 sD0 sO hinitMem
  exact repliesFitOn_compSim_of_reachable (D e.secParam C) (A e.secParam C) e.replyBound (capD e)
    (capA ⟨e.secParam, capD e, e.aux⟩) oI
    (hfitA ⟨e.secParam, capD e, e.aux⟩ _ _ (sD0, sO) sA0 hsA') hD1

/-! ### Real- and ideal-side execution caps -/

/-- For an `AdversaryRequestCostBounded` strict-PPT adversary `A` (requiring neither
`SteadyAdversaryAdmissible` nor a call bound) and an environment `Z` of polynomially bounded
unary-computable `WordInterface.requestCost` (requiring neither `Environment.IsPPT` nor a call
bound), the untruncated real execution of `authGMWWordProtocolOfHCom2OT n cap` (with the
synchronous-barrier, implicit-broadcast, and `(fHCom2Word, fot Bool)` model boundary of `#1212`)
carries full `Computational.ExecCap` (`#10521`). `PolynomiallyBounded cap` is not required; `hcap`
feeds `authGMWWordProtocolOfHCom2OT_isPPT`. -/
theorem execCap_authGMWWordProtocolOfHCom2OT_of_cost (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2OTCompNetQ n) (AuthGMWOfHCom2OTCompNetR n) Q R}
    (hA : A.IsPPT (authGMWOfHCom2OTRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (authGMWOfHCom2OTRealNetPort n) control A)
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort n) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (authGMWPartyPort n) (authGMWOfHCom2OTCompNetPort n) control
      (authGMWWordProtocolOfHCom2OT n cap) A C Z :=
  ⟨(hA.liftAdversary (party := authGMWPartyPort n)).replyCapOn_of_cost C Z hcost,
    ((authGMWWordProtocolOfHCom2OT_isPPT n hcap).corruptRouter
      (WordPort.computable_partyIndex (authGMWInputPort n))).replyCapOn_of_cost C _
      (hasPolyRequestCost_absorbAdversary (authGMWPartyPort n)
        (authGMWOfHCom2OTRealNetPort n) control hcostA C Z hcost)⟩

/-- Direct specialization of `execCap_fAuthGMWWord_of_cost` to `authGMWWordSimOfHCom2OT_isPPT`: for
every environment `Z` of polynomially bounded unary-computable `WordInterface.requestCost` (without
requiring `Environment.IsPPT` or a call bound), `authGMWWordSimOfHCom2OT n cap` carries full
`Computational.ExecCap` against `(fAuthGMWWord n cap).toProtocol` (`#10521`).
`PolynomiallyBounded cap` is not required. -/
theorem execCap_fAuthGMWWord_authGMWWordSimOfHCom2OT_of_cost (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (C : Finset (Fin n))
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2OTRealQ n) (AuthGMWOfHCom2OTRealR n))
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort n) (authGMWOfHCom2OTRealNetPort n)).requestCost
          (Z κ z) (B (κ, z))) :
    Computational.ExecCap (authGMWPartyPort n) (authGMWBackPort n)
      (authGMWOfHCom2OTRealNetPort n) (fAuthGMWWord n cap).toProtocol
      (authGMWWordSimOfHCom2OT n cap) C Z :=
  execCap_fAuthGMWWord_of_cost n cap (authGMWWordSimOfHCom2OT_isPPT n hcap) C Z hcost

/-- Steadiness-free ideal-side execution cap (`#10521`, `#5293`): for every
`AdversaryRequestCostBounded` strict-PPT adversary `A` (without requiring
`SteadyAdversaryAdmissible` or a call bound) and every environment `Z` of polynomially bounded
unary-computable `WordInterface.requestCost` (without requiring `Environment.IsPPT` or a call
bound), `compSim (authGMWWordSimOfHCom2OT n cap) A` carries full `Computational.ExecCap` against
`(fAuthGMWWord n cap).toProtocol`. `PolynomiallyBounded cap` is not required; `hcap` feeds
`authGMWWordSimOfHCom2OT_isPPT`. -/
theorem execCap_fAuthGMWWord_compSim_authGMWWordSimOfHCom2OT_of_cost (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2OTCompNetQ n) (AuthGMWOfHCom2OTCompNetR n) Q R}
    (hA : A.IsPPT (authGMWOfHCom2OTRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (authGMWOfHCom2OTRealNetPort n) control A)
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort n) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (authGMWPartyPort n) (authGMWBackPort n) control
      (fAuthGMWWord n cap).toProtocol (compSim (authGMWWordSimOfHCom2OT n cap) A) C Z :=
  have hcostZA := hasPolyRequestCost_absorbAdversary (authGMWPartyPort n)
    (authGMWOfHCom2OTRealNetPort n) control hcostA C Z hcost
  have hcapS := (execCap_fAuthGMWWord_authGMWWordSimOfHCom2OT_of_cost n hcap C _ hcostZA).1
  have hcapA := (hA.liftAdversary (party := authGMWPartyPort n)).replyCapOn_of_cost C Z hcost
  ⟨adversaryCap_compSim_of_reachable hcapS hcapA,
    protocolCap_fAuthGMWWord n cap (compSim (authGMWWordSimOfHCom2OT n cap) A) C Z⟩

/-! ### Coin-fixing from external query count to total call count -/

private noncomputable def acceptMass {ι : Type} {E : ι → Type}
    (M : Machine OracleSpec.empty E) (μ : M.State → ℝ≥0∞) (p : ProbOracleComp E Bool) : ℝ≥0∞ :=
  ∑' s, μ s * (Machine.closeEval (M.runFrom p s)).map Prod.fst true

private theorem acceptMass_ne_top {ι : Type} {E : ι → Type}
    (M : Machine OracleSpec.empty E) {μ : M.State → ℝ≥0∞} (hμ : ∑' s, μ s ≠ ⊤)
    (p : ProbOracleComp E Bool) : acceptMass M μ p ≠ ⊤ :=
  ne_top_of_le_ne_top hμ <| tsum_le_tsum fun _ =>
    mul_le_of_le_one_right' (PMF.coe_le_one _ true)

private theorem acceptMass_coin {ι : Type} {E : ι → Type}
    (M : Machine OracleSpec.empty E) (μ : M.State → ℝ≥0∞) (k : ℕ)
    (cont : Fin (k + 1) → ProbOracleComp E Bool) :
    acceptMass M μ (OracleComp.query (Sum.inl k) >>= cont) =
      ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ a : Fin (k + 1), acceptMass M μ (cont a) := by
  have hrow (s : M.State) :
      μ s * (Machine.closeEval (M.runFrom (OracleComp.query (Sum.inl k) >>= cont) s)).map
          Prod.fst true =
        ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ a : Fin (k + 1),
          μ s * (Machine.closeEval (M.runFrom (cont a) s)).map Prod.fst true := by
    rw [Machine.runFrom_bind, Machine.runFrom_query_inl, bind_map_left, Machine.closeEval_bind,
      Machine.closeEval_sample, ProbComp.eval_unifFin, PMF.map_bind, PMF.bind_apply, tsum_fintype]
    simp_rw [PMF.uniformOfFintype_apply, Fintype.card_fin]
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_left_comm]
  simp only [acceptMass, hrow, ENNReal.tsum_mul_left]
  exact congrArg _ (Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable)

private noncomputable def stepMass {ι : Type} {E : ι → Type}
    (M : Machine OracleSpec.empty E) (μ : M.State → ℝ≥0∞) (q : ι) (r : E q)
    (s' : M.State) : ℝ≥0∞ :=
  ∑' s, μ s * Machine.closeEval ((M.handle q).run s) (r, s')

private theorem stepMass_tsum_ne_top {ι : Type} {E : ι → Type}
    (M : Machine OracleSpec.empty E) {μ : M.State → ℝ≥0∞} (hμ : ∑' s, μ s ≠ ⊤)
    (q : ι) (r : E q) : ∑' s', stepMass M μ q r s' ≠ ⊤ := by
  refine ne_top_of_le_ne_top hμ ?_
  unfold stepMass
  rw [tsum_comm]
  refine tsum_le_tsum fun s => ?_
  rw [ENNReal.tsum_mul_left]
  refine mul_le_of_le_one_right' ?_
  calc ∑' s', Machine.closeEval ((M.handle q).run s) (r, s')
      ≤ ∑' r', ∑' s', Machine.closeEval ((M.handle q).run s) (r', s') :=
        le_tsum (fun r' => ∑' s', Machine.closeEval ((M.handle q).run s) (r', s')) r
    _ = ∑' x, Machine.closeEval ((M.handle q).run s) x := tsum_prod'.symm
    _ = 1 := PMF.tsum_coe _

private theorem acceptMass_query {ι : Type} {E : ι → Type}
    (M : Machine OracleSpec.empty E) (μ : M.State → ℝ≥0∞) (q : ι)
    (cont : E q → ProbOracleComp E Bool) :
    acceptMass M μ (OracleComp.query (Sum.inr q) >>= cont) =
      ∑' r, acceptMass M (stepMass M μ q r) (cont r) := by
  have hrow (s : M.State) :
      μ s * (Machine.closeEval (M.runFrom (OracleComp.query (Sum.inr q) >>= cont) s)).map
          Prod.fst true =
        ∑' r, ∑' s', (μ s * Machine.closeEval ((M.handle q).run s) (r, s')) *
          (Machine.closeEval (M.runFrom (cont r) s')).map Prod.fst true := by
    change μ s * (Machine.closeEval (M.runFrom (ProbOracleComp.query q >>= cont) s)).map
      Prod.fst true = _
    rw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, PMF.map_bind,
      PMF.bind_apply, ← ENNReal.tsum_mul_left, tsum_prod']
    simp_rw [mul_assoc]
  simp only [acceptMass, hrow, stepMass]
  rw [tsum_comm]
  refine tsum_congr fun r => ?_
  rw [tsum_comm]
  exact tsum_congr fun s' => ENNReal.tsum_mul_right

private theorem exists_coinless_acceptMass_le {ι : Type} {E : ι → Type}
    (M₁ M₂ : Machine OracleSpec.empty E) {p : ProbOracleComp E Bool} {q : ℕ}
    (hp : ProbOracleComp.IsQueryBounded p q) :
    ∀ (μ₁ : M₁.State → ℝ≥0∞) (μ₂ : M₂.State → ℝ≥0∞),
      ∑' s, μ₁ s ≠ ⊤ → ∑' s, μ₂ s ≠ ⊤ →
      ∃ p' : ProbOracleComp E Bool, OracleComp.IsQueryBounded p' q ∧
        acceptMass M₁ μ₁ p + acceptMass M₂ μ₂ p' ≤
          acceptMass M₁ μ₁ p' + acceptMass M₂ μ₂ p := by
  induction hp with
  | pure b m => exact fun _ _ _ _ => ⟨.pure b, .pure b m, le_rfl⟩
  | liftBind op cont m _ ih =>
    intro μ₁ μ₂ hμ₁ hμ₂
    cases op with
    | inl k =>
      obtain ⟨a₀, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (k + 1)))
        (fun a => (acceptMass M₁ μ₁ (cont a)).toReal - (acceptMass M₂ μ₂ (cont a)).toReal)
        Finset.univ_nonempty
      have h10 := acceptMass_ne_top M₁ hμ₁ (cont a₀)
      have h20 := acceptMass_ne_top M₂ hμ₂ (cont a₀)
      have hpt (a : Fin (k + 1)) :
          acceptMass M₁ μ₁ (cont a) + acceptMass M₂ μ₂ (cont a₀) ≤
            acceptMass M₁ μ₁ (cont a₀) + acceptMass M₂ μ₂ (cont a) := by
        have h1a := acceptMass_ne_top M₁ hμ₁ (cont a)
        have h2a := acceptMass_ne_top M₂ hμ₂ (cont a)
        ennreal_to_real
        linarith [hmax a (Finset.mem_univ a)]
      have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hpt a
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum
      have hne0 : ((k + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have havg := mul_le_mul_of_nonneg_left hsum (zero_le : (0 : ℝ≥0∞) ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹)
      rw [mul_add, mul_add, ENNReal.inv_mul_cancel_left hne0 (ENNReal.natCast_ne_top _),
        ENNReal.inv_mul_cancel_left hne0 (ENNReal.natCast_ne_top _),
        ← acceptMass_coin, ← acceptMass_coin] at havg
      obtain ⟨p', hp', hle⟩ := ih a₀ μ₁ μ₂ hμ₁ hμ₂
      refine ⟨p', hp', ?_⟩
      have h1c := acceptMass_ne_top M₁ hμ₁ (OracleComp.query (Sum.inl k) >>= cont)
      have h2c := acceptMass_ne_top M₂ hμ₂ (OracleComp.query (Sum.inl k) >>= cont)
      have h1p := acceptMass_ne_top M₁ hμ₁ p'
      have h2p := acceptMass_ne_top M₂ hμ₂ p'
      ennreal_to_real at havg hle ⊢
      linarith
    | inr e =>
      choose cont' hq' hle using fun r => ih r (stepMass M₁ μ₁ e r) (stepMass M₂ μ₂ e r)
        (stepMass_tsum_ne_top M₁ hμ₁ e r) (stepMass_tsum_ne_top M₂ hμ₂ e r)
      refine ⟨OracleComp.query (Sum.inr e) >>= cont',
        OracleComp.IsCostBounded.liftBind (Sum.inr e) cont' m hq', ?_⟩
      rw [acceptMass_query, acceptMass_query, acceptMass_query, acceptMass_query,
        ← tsum_add, ← tsum_add]
      exact tsum_le_tsum hle

private theorem advantage_run_le_of_extQueryBounded {ι : Type} {E : ι → Type}
    (M₁ M₂ : Machine OracleSpec.empty E) {p : ProbOracleComp E Bool} {q : ℕ} {ε : ℝ≥0}
    (hp : ProbOracleComp.IsQueryBounded p q)
    (hbd : ∀ p' : ProbOracleComp E Bool, OracleComp.IsQueryBounded p' q →
      Game.advantage (M₁.run p').eval (M₂.run p').eval ≤ ε) :
    Game.advantage (M₁.run p).eval (M₂.run p).eval ≤ ε := by
  have hinit (M : Machine OracleSpec.empty E) (r : ProbOracleComp E Bool) :
      acceptMass M M.init.eval r = (Game.succProbability (M.run r).eval : ℝ≥0∞) := by
    rw [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ true),
      Machine.eval_run_eq_bind_closeEval, PMF.bind_apply, acceptMass]
  have hside (N₁ N₂ : Machine OracleSpec.empty E)
      (hN : ∀ p', OracleComp.IsQueryBounded p' q →
        Game.succProbability (N₁.run p').eval - Game.succProbability (N₂.run p').eval ≤ ε) :
      Game.succProbability (N₁.run p).eval - Game.succProbability (N₂.run p).eval ≤ ε := by
    obtain ⟨p', hp', hle⟩ := exists_coinless_acceptMass_le N₁ N₂ hp N₁.init.eval N₂.init.eval
      (by simp) (by simp)
    rw [hinit, hinit, hinit, hinit, ← ENNReal.coe_add, ← ENNReal.coe_add,
      ENNReal.coe_le_coe] at hle
    have hε := tsub_le_iff_right.mp (hN p' hp')
    refine tsub_le_iff_right.mpr ?_
    exact le_of_add_le_add_right (hle.trans <|
      (add_le_add hε le_rfl).trans_eq (add_right_comm _ _ _))
  rw [Game.advantage, NNReal.nnDist_eq]
  refine max_le (hside M₁ M₂ fun p' hp' => ?_) (hside M₂ M₁ fun p' hp' => ?_)
  · exact (le_max_left _ _).trans
      (by simpa only [Game.advantage, NNReal.nnDist_eq] using hbd p' hp')
  · exact (le_max_right _ _).trans
      (by simpa only [Game.advantage, NNReal.nnDist_eq] using hbd p' hp')

private theorem close_authGMWWordOfHCom2OT_of_cost (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcapPoly : PolynomiallyBounded cap) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2OTCompNetQ n) (AuthGMWOfHCom2OTCompNetR n) Q R}
    (hcostA : AdversaryRequestCostBounded (authGMWOfHCom2OTRealNetPort n) control A)
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort n) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.Close (exec (authGMWWordProtocolOfHCom2OT n cap) A C Z)
      (exec (fAuthGMWWord n cap).toProtocol (compSim (authGMWWordSimOfHCom2OT n cap) A) C Z) := by
  obtain ⟨B, hB, hZA⟩ := hasPolyRequestCost_absorbAdversary (authGMWPartyPort n)
    (authGMWOfHCom2OTRealNetPort n) control hcostA C Z hcost
  obtain ⟨cB, dB, hBle⟩ := hB.polyBounded_length.exists_le
  intro draw hdraw
  obtain ⟨cD, dD, hDle⟩ := hdraw.length_le
  let q (κ : ℕ) : ℕ := cB * (2 * κ + cD * (κ + 1) ^ dD + 3) ^ dB
  have hqPoly : PolynomiallyBounded q := by
    dsimp only [q]
    fun_prop
  refine negligible_of_le (negligible_authGMWOfHCom2OTErr n hcapPoly hqPoly) fun κ =>
    Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz => ?_
  have hzLen : z.length ≤ cD * (κ + 1) ^ dD := by
    simpa only [encBits_apply, encUnary_apply, List.length_replicate] using hDle κ z hz
  have hBq : B (κ, z) ≤ q κ := by
    have h1 : B (κ, z) ≤ cB * ((encProd encUnary encBits (κ, z)).length + 1) ^ dB := by
      simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using hBle (κ, z)
    exact h1.trans (Nat.mul_le_mul_left cB (Nat.pow_le_pow_left (by enc_len) dB))
  have hext : ProbOracleComp.IsQueryBounded (absorbAdversary C A Z κ z) (q κ) :=
    ((hZA κ z).mono hBq).of_le fun
      | .inl _ => le_rfl
      | .inr _ => Nat.le_add_left 1 _
  change advantage (authGMWWordProtocolOfHCom2OT n cap) (fAuthGMWWord n cap).toProtocol A
    (compSim (authGMWWordSimOfHCom2OT n cap) A) C Z κ z ≤ _
  rw [advantage_compSim]
  refine advantage_run_le_of_extQueryBounded
    (execMachine (authGMWWordProtocolOfHCom2OT n cap) (dummyAdversary n _ _) κ C)
    (execMachine (fAuthGMWWord n cap).toProtocol (authGMWWordSimOfHCom2OT n cap) κ C)
    hext fun p' hp' => ?_
  have h := advantage_authGMWWordProtocolOfHCom2OT_compSim_le n cap
    (dummyAdversary n (AuthGMWOfHCom2OTRealQ n) (AuthGMWOfHCom2OTRealR n)) C
    (fun _ _ => p') κ (q κ) z (by rwa [absorbAdversary_dummy])
  rw [advantage, exec_compSim, absorbAdversary_dummy] at h
  exact h

/-! ### Emulation into the execution-capped target -/

/-- Synchronous-barrier, implicit-broadcast hybrid-model step of `#1212` over local ideal pairwise
`fHCom2Word` and `fot Bool` (restrictions as in the module docstring, including inline authenticated
channels and the polynomial-time unary environment `WordInterface.requestCost` bound `#10521`;
neither `Computational.Realizes`, nor `Computational.BoundedEmulation`, nor ITM UC [Canetti2020]):
`authGMWWordSimOfHCom2OT n cap` simulates `dummyAdversary` for every static corruption set `C` (with
no `Environment.PolyBounded` call bound even when `C` is not downward closed) and carries full
`Computational.ExecCap` into `authGMWExecCutTarget`. -/
theorem authGMWWordOfHCom2OT_execCut_dummy_witness_of_syncBarrier (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap) :
    Computational.Witness (authGMWPartyPort n) (authGMWOfHCom2OTRealNetPort n)
      (authGMWWordOfHCom2OTExecCutSource n (authGMWOfHCom2OTRealNetPort n))
      (authGMWExecCutTarget n cap (authGMWOfHCom2OTRealNetPort n))
      (authGMWWordProtocolOfHCom2OT n cap) (fAuthGMWWord n cap).toProtocol
      (dummyAdversary n (AuthGMWOfHCom2OTRealQ n) (AuthGMWOfHCom2OTRealR n))
      (authGMWWordSimOfHCom2OT n cap) where
  eligible := ⟨authGMWWordSimOfHCom2OT_isPPT n hcap, trivial⟩
  carry C Z hZ :=
    ⟨hZ.1, execCap_fAuthGMWWord_authGMWWordSimOfHCom2OT_of_cost n hcap C Z hZ.2⟩
  close C Z hZ :=
    (close_authGMWWordOfHCom2OT_of_cost n hcapPoly
      (authGMWOfHCom2OTSource_eligible_dummy n).2.requestCostBounded C Z hZ.2).trans
      (Computational.Close.of_eval_eq fun κ z => by rw [exec_compSim, absorbAdversary_dummy])

/-- Synchronous-barrier, implicit-broadcast hybrid-model step of `#1212` over local ideal pairwise
`fHCom2Word` and `fot Bool` (restrictions as in the module docstring, including inline authenticated
channels, `SteadyAdversaryAdmissible` `#5293`, and the polynomial-time unary environment
`WordInterface.requestCost` bound `#10521`; neither `Computational.Realizes`, nor
`Computational.BoundedEmulation`, nor ITM UC [Canetti2020]):
`compSim (authGMWWordSimOfHCom2OT n cap) A` simulates every
`authGMWWordOfHCom2OTExecCutSource`-eligible adversary `A` for every static corruption set `C` (with
no `Environment.PolyBounded` call bound even when `C` is not downward closed) and carries full
`Computational.ExecCap` into `authGMWExecCutTarget`. -/
theorem authGMWWordOfHCom2OT_execCut_admissible_witness_of_syncBarrier (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hcapPoly : PolynomiallyBounded cap) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2OTCompNetQ n) (AuthGMWOfHCom2OTCompNetR n) Q R}
    (hA : (authGMWWordOfHCom2OTExecCutSource n control).Eligible control A) :
    Computational.Witness (authGMWPartyPort n) control
      (authGMWWordOfHCom2OTExecCutSource n control) (authGMWExecCutTarget n cap control)
      (authGMWWordProtocolOfHCom2OT n cap) (fAuthGMWWord n cap).toProtocol
      A (compSim (authGMWWordSimOfHCom2OT n cap) A) where
  eligible := ⟨isPPT_compSim_authGMWWordSimOfHCom2OT n hcap hA.2, trivial⟩
  carry C Z hZ :=
    ⟨hZ.1, execCap_fAuthGMWWord_compSim_authGMWWordSimOfHCom2OT_of_cost n hcap hA.1
      hA.2.requestCostBounded C Z hZ.2⟩
  close C Z hZ := close_authGMWWordOfHCom2OT_of_cost n hcapPoly hA.2.requestCostBounded C Z hZ.2

/-- Synchronous-barrier, implicit-broadcast hybrid-model step of `#1212` over local ideal pairwise
`fHCom2Word` and `fot Bool` (restrictions as in the module docstring, including inline authenticated
channels, `SteadyAdversaryAdmissible` `#5293`, and the polynomial-time unary environment
`WordInterface.requestCost` bound `#10521`; neither `Computational.Realizes`, nor
`Computational.BoundedEmulation`, nor ITM UC [Canetti2020]): uniform strict-PPT emulation of
`(fAuthGMWWord n cap).toProtocol` by `authGMWWordProtocolOfHCom2OT n cap` into the execution-capped
target `authGMWExecCutTarget`, for every fixed `n ≥ 1`, every static corruption set (including
non-downward-closed sets without an `Environment.PolyBounded` call bound), every control port, and
every polynomially bounded, polynomial-time computable `cap`. Unlike
`authGMWWordOfHCom2OT_emulatesOn_fAuthGMWWord_admissible_of_syncBarrier`, the simulator must keep
the untruncated ideal execution within `Computational.ExecCap` (`#10521`). -/
theorem authGMWWordOfHCom2OT_emulatesOn_execCut_admissible_of_syncBarrier (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hcapPoly : PolynomiallyBounded cap) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (authGMWPartyPort n) control
      (authGMWWordOfHCom2OTExecCutSource n control) (authGMWExecCutTarget n cap control)
      (authGMWWordProtocolOfHCom2OT n cap) (fAuthGMWWord n cap).toProtocol :=
  fun _ hA =>
    ⟨_, authGMWWordOfHCom2OT_execCut_admissible_witness_of_syncBarrier n hcap hcapPoly control hA⟩

/-! ### Strict-PPT output laws of the untruncated executions -/

/-- For every strict-PPT `AdversaryRequestCostBounded` adversary `A` (without requiring
`SteadyAdversaryAdmissible` or a call bound) and every strict-PPT environment `Z` of polynomially
bounded unary-computable `WordInterface.requestCost` (without requiring a call bound), one uniform
closed strict-PPT machine in `(1^κ, z)` realizes the output law of the untruncated ideal execution
of `(fAuthGMWWord n cap).toProtocol` with `compSim (authGMWWordSimOfHCom2OT n cap) A` (`#1212`,
`#5293`, `#10521`). Proved by absorbing `A` into `Z` along `exec_compSim` and applying
`isPPT_exec_of_reachable` to `authGMWWordSimOfHCom2OT n cap`. `PolynomiallyBounded cap` is not
required. -/
theorem isPPT_ideal_exec_authGMWWordOfHCom2OT_execCut (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2OTCompNetQ n) (AuthGMWOfHCom2OTCompNetR n) Q R}
    (hA : A.IsPPT (authGMWOfHCom2OTRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (authGMWOfHCom2OTRealNetPort n) control A)
    (C : Finset (Fin n)) {Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R}
    (hZ : Z.IsPPT (authGMWPartyPort n) control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort n) control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z =>
      exec (fAuthGMWWord n cap).toProtocol
        (compSim (authGMWWordSimOfHCom2OT n cap) A) C Z κ z) := by
  have hcapA := (hA.liftAdversary (party := authGMWPartyPort n)).replyCapOn_of_cost C Z hcost
  have hZA := hZ.absorbAdversary_of_reachable hA C hcapA
  have hcostZA := hasPolyRequestCost_absorbAdversary (authGMWPartyPort n)
    (authGMWOfHCom2OTRealNetPort n) control hcostA C Z hcost
  have hcaps := execCap_fAuthGMWWord_authGMWWordSimOfHCom2OT_of_cost n hcap C _ hcostZA
  exact (isPPT_exec_of_reachable (WordPort.computable_partyIndex (authGMWInputPort n))
    (fAuthGMWWord_isPPT n hcap).toProtocol (authGMWWordSimOfHCom2OT_isPPT n hcap) hZA C
    hcaps.1 hcaps.2).congr fun κ z => by rw [exec_compSim]

/-- For every strict-PPT `AdversaryRequestCostBounded` adversary `A` (without requiring
`SteadyAdversaryAdmissible` or a call bound) and every strict-PPT environment `Z` of polynomially
bounded unary-computable `WordInterface.requestCost` (without requiring a call bound), one uniform
closed strict-PPT machine in `(1^κ, z)` realizes the output law of the untruncated real execution of
`authGMWWordProtocolOfHCom2OT n cap` with `A` (synchronous-barrier, implicit-broadcast,
`(fHCom2Word, fot Bool)` model boundary of `#1212`, `#5293`, `#10521`). `PolynomiallyBounded cap`
is not required. -/
theorem isPPT_real_exec_authGMWWordOfHCom2OT_execCut (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2OTCompNetQ n) (AuthGMWOfHCom2OTCompNetR n) Q R}
    (hA : A.IsPPT (authGMWOfHCom2OTRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (authGMWOfHCom2OTRealNetPort n) control A)
    (C : Finset (Fin n)) {Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R}
    (hZ : Z.IsPPT (authGMWPartyPort n) control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (authGMWPartyPort n) control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z => exec (authGMWWordProtocolOfHCom2OT n cap) A C Z κ z) :=
  have hcaps := execCap_authGMWWordProtocolOfHCom2OT_of_cost n hcap hA hcostA C Z hcost
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (authGMWInputPort n))
    (authGMWWordProtocolOfHCom2OT_isPPT n hcap) hA hZ C hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
