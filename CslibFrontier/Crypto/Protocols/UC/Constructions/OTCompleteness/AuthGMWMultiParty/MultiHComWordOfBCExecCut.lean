/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComExecCut
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComProtocolWord
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBC.RelayBounds
import CslibFrontier.Crypto.Protocols.UC.Functionality.Broadcast.MultiWordSteps
import CslibFrontier.Crypto.Protocols.UC.Machine.Execution
import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Crypto.Protocols.UC.PPT.LinearReplyComposition
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-Capped UC Emulation for `fMultiHComWord` over Explicit Broadcast

`AuthGMWMultiParty.MultiHComWordOfBC` emulates `Cslib.Crypto.Protocols.UC.fMultiHComWord` by
`Cslib.Crypto.Protocols.UC.multiHComWordProtocolOfBC` over an explicit ideal broadcast slot
(`Cslib.Crypto.Protocols.UC.fMultiBCWord` at slot `0`) and ideal pairwise
`Cslib.Crypto.Protocols.UC.fHCom2Word` sessions (at slots `Fin.succ`), into the uncapped target
`Cslib.Crypto.Protocols.UC.multiHComTarget`, which imposes no
`Cslib.Crypto.Protocols.UC.Computational.ExecCap` on the untruncated ideal execution (`#10521`).
This module restates the emulation into the existing `Computational.Profile.execCut` target
`Cslib.Crypto.Protocols.UC.multiHComExecCutTarget` (publicly re-exported from
`AuthGMWMultiParty.MultiHComExecCut`) and certifies that both untruncated closed executions have
uniform strict-PPT output laws (`#1212`).

## Where the caps come from

* **Simulator request cost.** `multiHComSimWordOfBC n cap` composes `multiHComSimWord n cap` with
  `multiHComBCRelay n cap`. Because the transition-growth bounds produced by
  `fMultiBCWord_exists_computable_steps` hold for every `MultiBCState n` independently of the
  capacity schedule, pairing `MultiHComBCRelay.exists_relay_bounds` with
  `adversaryRequestCostBounded_multiHComSimWord` and `AdversaryRequestCostBounded.compSim` proves
  `adversaryRequestCostBounded_multiHComSimWordOfBC` for every fixed `n ≥ 1` and every
  `cap : ℕ → ℕ`, with no computability or growth assumption on `cap`.
* **Broadcast-slot replies and capacity independence.** Slot `0` initializes `fMultiBCWord` with
  one-bit payload cap `multiHComBCMsgCap` (`1`), so `fMultiBCWord_repliesFitOn` bounds every
  reachable reply of slot `0` in `3 * n + 13` bits independently of `cap` and `κ` (and `3 * n + 14`
  bits after static-corruption routing). The same bound holds for the internal `MultiBCState n`
  maintained by `multiHComBCRelay n cap`.
* **Ideal `ExecCap`.** `fMultiHComWord n cap` echoes queried slot indices and index lists, so
  `Computational.ProtocolCap` is discharged via `protocolCap_fMultiHComWord_of_cost` after
  transporting the environment's request-cost bound with `hasPolyRequestCost_absorbAdversary`.
  Combining the reachable slot-`0` bound with `length_multiHComSimWord_reply_le` (for pairwise
  slots) and `WordInterface.exists_polyBounded_reply_take` (for forwarded party queries) yields
  `execCap_fMultiHComWord_multiHComSimWordOfBC_of_cost` for every `cap : ℕ → ℕ`. For a composed
  simulator `compSim (multiHComSimWordOfBC n cap) A` with `SteadyAdversaryAdmissible` `A` and
  polynomial-time computable `cap`, the re-exported `execCap_fMultiHComWord_of_cost` applies
  directly via `isPPT_compSim_multiHComSimWordOfBC` and `AdversaryRequestCostBounded.compSim`.
* **Real `ExecCap`.** `execCap_multiHComWordProtocolOfBC_of_cost` transports the environment's
  request-cost bound through any strict-PPT `AdversaryRequestCostBounded` adversary `A` (requiring
  neither `SteadyAdversaryAdmissible` nor a call-count bound) and bounds every reachable routed
  reply of `multiHComWordProtocolOfBC n cap` linearly in the request length using the reachable
  slot-`0` bound and `multiHComWordProtocol_reply_le`, for every `cap : ℕ → ℕ`.
* **Environment restriction.** Because a strict-PPT certificate bounds a reply only relative to the
  request and stored state, an environment feeding replies back as requests can double their length
  each round. The simulator-independent source profile `multiHComWordOfBCExecCutSource` therefore
  restricts environments to those admitting a polynomial-time computable unary bound on their total
  `WordInterface.requestCost` (definitionally equal to `HasPolyRequestCost`, written out directly so
  `CslibFrontier.Crypto.Protocols.UC.PPT.Concrete` stays a private import).
* **Closed strict-PPT output laws.** `isPPT_ideal_exec_multiHComWordOfBC_of_cost` and
  `isPPT_real_exec_multiHComWordOfBC_of_cost` apply `isPPT_exec_of_reachable` under
  `ComputableInPolyTime cap encUnary encNat` (without `PolynomiallyBounded cap`) and require only
  `Adversary.IsPPT` and `AdversaryRequestCostBounded` on `A` (without `SteadyAdversaryAdmissible`).
  On the ideal side, `exec_compSim` and `Environment.IsPPT.absorbAdversary_of_reachable` absorb `A`
  into `Z` so `compSim (multiHComSimWordOfBC n cap) A` itself need not be strict PPT.

The protocol, relay, and simulators are unchanged from `AuthGMWMultiParty.MultiHComWordOfBC`, so the
unconditional pointwise distinguishing advantage bound remains `multiHComErr n cap C κ`
(`advantage_multiHComWordOfBC_compSim_le`), which vanishes when `C = ∅`, `C = Finset.univ`,
`(Finset.univ \ C).card ≤ 1`, or `n ≤ 2`.

## Model boundary

Every result is an intermediate step toward `#1212`, neither
`Cslib.Crypto.Protocols.UC.Computational.Realizes` nor
`Cslib.Crypto.Protocols.UC.Computational.BoundedEmulation`, in this library's constant-party,
single-session, static-corruption (`C : Finset (Fin n)`), pull-based, uniform strict-PPT word-port
UC model, with zero computational hardness assumptions. No equivalence with interactive Turing
machine UC [Canetti2020] is claimed. The `_of_syncAbort` suffix marks the witness and emulation
theorems that retain the embedded synchronous-abort step (`#1212`, `#5293`, and `#10521` remain
open):

* **Synchronous abort remains (`#1212`).** Only the shared broadcast transcript
  `MultiHComHybridWordState.pub` is replaced by explicit `fMultiBCWord` slot `0`.
  `MultiHComNetQ.abort` still marks the sender aborted for all honest parties simultaneously via
  `MultiHComHybridWordState.setAbortAll`, even when `C = ∅`, matching `fMultiHCom`; abort is not
  derived from `fMultiBCWord`.
* **Hybrid model (`#1212`).** Slot `0`
  (`fMultiBCWord n (multiHComBCCap n cap) multiHComBCMsgCap`) and slots `Fin.succ e` (pairwise
  `fHCom2Word (multiHComPairCap n cap)`) remain ideal functionalities, including their
  sender-identity guards (authenticated broadcast and authenticated pairwise links), not
  realizations from point-to-point channels or bit OT.
* **Adversaries (`#5293`).** `multiHComWordOfBCExecCutSource` inherits `SteadyAdversaryAdmissible`
  from `multiHComOfBCSource` (so `multiHComOfBCSource_eligible_dummy` applies definitionally, and
  `multiHComWordOfBC_execCut_dummy_witness_of_syncAbort` takes no `SteadyAdversaryAdmissible`
  premise). Note that `multiHComSimWordOfBC` has a linear reply bound only on reachable
  `MultiBCState` values, not on arbitrary unreachable states storing oversized payloads, so
  `AdversaryRequestCostBounded.isPPT_compSim_of_linearReply` does not eliminate steadiness for
  `compSim` target eligibility. By contrast, `execCap_multiHComWordProtocolOfBC_of_cost`,
  `isPPT_ideal_exec_multiHComWordOfBC_of_cost`, and `isPPT_real_exec_multiHComWordOfBC_of_cost`
  drop `SteadyAdversaryAdmissible` and require only `Adversary.IsPPT` and
  `AdversaryRequestCostBounded`.
* **Environments (`#10521`).** The uniform polynomial-time unary `WordInterface.requestCost` bound
  holds over every sequence of oracle replies, not only reachable ones, excluding some strict-PPT
  environments admitted by `multiHComOfBCSource` (such as iterated echo-feedback environments).
* **Party count and capacity schedule.** `n ≥ 1` (`[NeZero n]`) is a fixed constant, not a function
  of `κ` (at `n = 0`, `MultiHComBCCompNetQ 0` is empty so no total `WordPort` exists, while
  `advantage_multiHComWordOfBC_compSim_le` still holds; at `n = 1`, `pairCount 1 = 0` and slot `0`
  remains present). `adversaryRequestCostBounded_multiHComSimWordOfBC`,
  `execCap_fMultiHComWord_multiHComSimWordOfBC_of_cost`, and
  `execCap_multiHComWordProtocolOfBC_of_cost` hold for arbitrary `cap : ℕ → ℕ` (no computability or
  growth assumption). The closed strict-PPT output laws require
  `ComputableInPolyTime cap encUnary encNat` (unary `κ` to binary `encNat`, covering e.g.
  `cap κ = 2 ^ κ`, without `PolynomiallyBounded cap`). The asymptotic witness and emulation
  theorems additionally inherit `PolynomiallyBounded cap` from
  `multiHComOfBCDummyWitness_of_syncAbort` and `multiHComOfBCWitness_of_syncAbort` (used to make
  the `multiHComErr` global bound negligible).
* **Auxiliary input and computability.** `Computational.Close` quantifies over uniform strict-PPT
  auxiliary-input samplers rather than non-uniform advice. `multiHComWordOfBCExecCutSource` is
  `noncomputable` (inheriting from `multiHComBCRealNetPort`), while `multiHComWordProtocolOfBC`,
  `multiHComBCRelay`, and `multiHComSimWordOfBC` remain computable.

## Main definitions

* `Cslib.Crypto.Protocols.UC.multiHComWordOfBCExecCutSource`: `multiHComOfBCSource` extended with a
  polynomial-time computable unary `WordInterface.requestCost` bound on the environment (pairing
  with `Cslib.Crypto.Protocols.UC.multiHComExecCutTarget` re-exported from
  `AuthGMWMultiParty.MultiHComExecCut`).

## Main results

All declarations below live in `Cslib.Crypto.Protocols.UC`:

* `adversaryRequestCostBounded_multiHComSimWordOfBC`: simulator ideal-network request-cost bound for
  arbitrary `cap : ℕ → ℕ`.
* `execCap_fMultiHComWord_multiHComSimWordOfBC_of_cost`: ideal-side `Computational.ExecCap` for
  `multiHComSimWordOfBC n cap` and arbitrary `cap : ℕ → ℕ` (complementing the re-exported
  `execCap_fMultiHComWord_of_cost` for general strict-PPT simulators).
* `execCap_multiHComWordProtocolOfBC_of_cost`: real-side `Computational.ExecCap` for arbitrary
  `cap : ℕ → ℕ` and any strict-PPT `AdversaryRequestCostBounded` adversary.
* `multiHComWordOfBC_execCut_dummy_witness_of_syncAbort`,
  `multiHComWordOfBC_execCut_admissible_witness_of_syncAbort`, and
  `multiHComWordOfBC_emulatesOn_execCut_admissible_of_syncAbort`:
  `Computational.Profile.execCut` witnesses and `Computational.EmulatesOn` for
  `(fMultiHComWord n cap).toProtocol` over explicit `fMultiBCWord` and pairwise `fHCom2Word`.
* `isPPT_ideal_exec_multiHComWordOfBC_of_cost`, `isPPT_real_exec_multiHComWordOfBC_of_cost`:
  uniform closed strict-PPT output laws for untruncated ideal and real executions.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC emulation in the
  hybrid model, adapted here to this library's static-corruption pull-based word-port framework.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  ideal commitment interface generalized by `Cslib.Crypto.Protocols.UC.fMultiHCom`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Execution-capped source profile -/

/-- Library definition (no cited definition): `multiHComOfBCSource n control` restricted to
environments whose total `WordInterface.requestCost` on
`WordInterface.exec (multiHComPartyPort n) control` is at most a polynomial-time computable
unary-encoded (hence polynomially bounded) function of `(1^κ, z)`, whatever replies they receive
(`#10521`). The condition mentions neither the adversary, simulator, protocol, capacity schedule,
nor corruption set; `multiHComOfBCSource_eligible_dummy` establishes `dummyAdversary` eligibility
definitionally. -/
@[expose] noncomputable def multiHComWordOfBCExecCutSource (n : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBCCompNetQ n) (MultiHComBCCompNetR n) Q R :=
  { multiHComOfBCSource n control with
    tester := fun _ _ Z => ∃ B : ℕ × List Bool → ℕ,
      ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ κ z, OracleComp.IsCostBounded
          (WordInterface.exec (multiHComPartyPort n) control).requestCost (Z κ z) (B (κ, z)) }

/-! ### 2. Simulator request-cost bound -/

/-- `multiHComSimWordOfBC n cap` satisfies `AdversaryRequestCostBounded` over
`(multiHComIdealNetPort n, multiHComBCRealNetPort n)` for every fixed `n ≥ 1` (including `n = 1`
where `pairCount 1 = 0`) and every capacity schedule `cap : ℕ → ℕ` (no computability or growth
assumption on `cap` is required). -/
theorem adversaryRequestCostBounded_multiHComSimWordOfBC (n : ℕ) [NeZero n] (cap : ℕ → ℕ) :
    AdversaryRequestCostBounded (multiHComIdealNetPort n) (multiHComBCRealNetPort n)
      (multiHComSimWordOfBC n cap) := by
  obtain ⟨_, _, _, _, _, _, hg, hInLen, hBackLen⟩ :=
    fMultiBCWord_exists_computable_steps n (cap := fun _ => 0) (msgCap := fun _ => 0)
      (.const 0) (.const 0)
  obtain ⟨c, e, hbound⟩ := MultiHComBCRelay.exists_relay_bounds (n := n) cap hg hInLen hBackLen
  let rPort := multiHComBCRealNetPort n
  have hsec : PolyBounded
      (fun x : PPTParam n × List Bool => (encProd (encPPTParam n) encBits x).length)
      (fun x => x.1.secParam) :=
    (show ComputableInPolyTime (fun x : PPTParam n × List Bool => x.1.secParam)
      (encProd (encPPTParam n) encBits) encUnary by realize_ppt).polyBounded
  have hl := (rPort.queryDecoder.computableInPolyTime.comp
    (.snd (encPPTParam n) encBits)).polyBounded_length
  have hrelay : AdversaryRequestCostBounded (multiHComRealNetPort n) rPort
      (multiHComBCRelay n cap) :=
    ⟨fun p w => c * (p.secParam + (rPort.query (rPort.queryDecoder.decode w)).length + 1) ^ e,
      by growth_poly, fun p w s =>
        (hbound p.secParam p.corrupted (rPort.queryDecoder.decode w) s).2⟩
  exact (adversaryRequestCostBounded_multiHComSimWord n cap).compSim hrelay

/-! ### 3. Capacity-independent ideal and real execution caps -/

private theorem eq_of_mem_support_of_eq_pure {ι α : Type} {spec : ι → Type}
    {p : ProbOracleComp spec α} {x y : α} (hp : p = pure y)
    (hx : x ∈ OracleComp.support p) : x = y :=
  OracleComp.eq_of_mem_supportWith_pure (hp ▸ hx)

private theorem mem_support_of_eq_map {ι α β : Type} {spec : ι → Type}
    {p : ProbOracleComp spec β} {q : ProbOracleComp spec α} {f : α → β}
    (hp : p = f <$> q) {y : β} (hy : y ∈ OracleComp.support p) :
    ∃ x ∈ OracleComp.support q, f x = y :=
  OracleComp.mem_supportWith_map_iff.mp (hp ▸ hy)

private theorem mem_support_lowerWith_map_iff {ι α β : Type} {spec : ι → Type}
    (I : WordInterface spec) (lim : ℕ) {p : ProbOracleComp spec β}
    {q : ProbOracleComp spec α} {f : α → β} (hp : p = f <$> q) {y : β} :
    y ∈ OracleComp.support (ProbOracleComp.lowerWith I lim p) ↔
      ∃ x ∈ OracleComp.support (ProbOracleComp.lowerWith I lim q), f x = y := by
  rw [hp, ProbOracleComp.lowerWith_map]
  exact OracleComp.mem_supportWith_map_iff

private abbrev bcRefMachine (n : ℕ) (C : Finset (Fin n)) :=
  (fMultiBCWord n (fun _ => 0) (fun _ => 1)).toProtocol 0 C

/-- Continuation-form reachable reply invariant for a `MultiBCState n` initialized with payload cap
`1`, extracted directly from `fMultiBCWord_repliesFitOn` without re-proving its internal payload
invariant. -/
private def BCRepliesFit {n : ℕ} [NeZero n] (C : Finset (Fin n)) (s : MultiBCState n) : Prop :=
  ∀ prog : ProbOracleComp (protocolSpec n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiBCBackQ n) (BroadcastBackR n (List Bool))) Unit,
    RepliesFitOn (bcRefMachine n C) WordInterface.empty
      (WordInterface.protocol (multiBCPartyPort n) (multiBCBackPort n)) 0 (4 * 1 + 3 * n + 9)
      (fun _ => (pure [] : StateT PUnit PMF (List Bool))) prog s PUnit.unit

private theorem BCRepliesFit.init {n : ℕ} [NeZero n] (c : ℕ) (C : Finset (Fin n)) :
    BCRepliesFit C (MultiBCState.init c 1 C) := fun prog =>
  fMultiBCWord_repliesFitOn n (fun _ => 0) (fun _ => 1) 0 0 1 C _ prog _
    ⟨le_rfl, fun _ h => by simp [MultiBCState.init] at h⟩ PUnit.unit

private theorem BCRepliesFit.step {n : ℕ} [NeZero n] {C : Finset (Fin n)}
    {s : (bcRefMachine n C).State} (hs : BCRepliesFit C s)
    (q : (Fin n × MultiBCInput n) ⊕ MultiBCBackQ n)
    (y : protocolSpec n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiBCBackQ n) (BroadcastBackR n (List Bool)) q × (bcRefMachine n C).State)
    (hy : ((bcRefMachine n C).handle q).run s = pure y) :
    ((WordInterface.protocol (multiBCPartyPort n) (multiBCBackPort n)).reply q y.1).length ≤
        3 * n + 13 ∧ BCRepliesFit C y.2 := by
  let iBC := WordInterface.protocol (multiBCPartyPort n) (multiBCBackPort n)
  let orac : WordInterface.empty.Channel × List Bool → StateT PUnit PMF (List Bool) :=
    fun _ => pure []
  have hmem : (y, PUnit.unit) ∈ (ProbOracleComp.runWith orac
      (ProbOracleComp.lowerWith WordInterface.empty 0
        (((bcRefMachine n C).handle q).run s)) PUnit.unit).support := by
    rw [hy, ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_pure]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  have helim : ∀ {p : ProbOracleComp _ Unit} {s₁ : (bcRefMachine n C).State} {t : PUnit},
      RepliesFitOn (bcRefMachine n C) WordInterface.empty iBC 0 (4 * 1 + 3 * n + 9) orac p s₁ t →
      ∀ prog, p = PFunctor.FreeM.liftBind (Sum.inr q : ℕ ⊕ _) (fun _ => prog) →
        s₁ = s → t = PUnit.unit →
        (iBC.reply q y.1).length ≤ 3 * n + 13 ∧
          RepliesFitOn (bcRefMachine n C) WordInterface.empty iBC 0 (4 * 1 + 3 * n + 9)
            orac prog y.2 PUnit.unit := by
    intro p s₁ t h
    cases h with
    | pure | coin =>
      intro _ hp
      cases hp
    | query fits next =>
      rintro prog hp rfl rfl
      cases hp
      exact ⟨(fits (y, PUnit.unit) hmem).trans (by omega), next (y, PUnit.unit) hmem⟩
  exact ⟨(helim (hs _) (pure ()) rfl rfl rfl).1, fun prog => (helim (hs _) prog rfl rfl rfl).2⟩

private theorem BCRepliesFit.onInput {n : ℕ} [NeZero n] {C : Finset (Fin n)} {s : MultiBCState n}
    (hs : BCRepliesFit C s) (i : Fin n) (x : MultiBCInput n) :
    ((multiBCPartyPort n).reply (s.onInput i x).1).length ≤ 3 * n + 13 ∧
      BCRepliesFit C (s.onInput i x).2 :=
  hs.step (.inl (i, x)) (s.onInput i x) (ProbOracleComp.sample_pure _)

private theorem BCRepliesFit.routed {n : ℕ} [NeZero n] {C : Finset (Fin n)} {s : MultiBCState n}
    (hs : BCRepliesFit C s) (q : RoutedNetQ n (MultiBCInput n) (MultiBCBackQ n)) :
    let res := routedPure C MultiBCState.onInput MultiBCState.onBackdoor q s
    ((multiBCNetPort n).reply res.1).length ≤ 3 * n + 14 ∧ BCRepliesFit C res.2 := by
  rcases q with ⟨i, x⟩ | bq
  · dsimp only
    rw [routedPure_inl]
    split_ifs
    · obtain ⟨hlen, hs'⟩ := hs.onInput i x
      exact ⟨Nat.succ_le_succ hlen, hs'⟩
    · exact ⟨Nat.succ_le_succ (Nat.zero_le _), hs⟩
  · obtain ⟨hlen, hs'⟩ := hs.step (.inr bq) (s.onBackdoor bq) (ProbOracleComp.sample_pure _)
    exact ⟨Nat.succ_le_succ hlen, hs'⟩

private abbrev bcReplyConst (n : ℕ) : ℕ := 3 * n + 8 * (pairCount n + 1) + 40

private theorem length_bcCompNet_outer_reply_le {n : ℕ} [NeZero n] (r : MultiHComNetR) :
    ((multiHComBCCompNetPort n).reply (.inl r)).length ≤ 6 := by
  change (false :: encMultiHComNetR r).length ≤ 6
  rcases r with _ | (_ | (_ | _)) <;> decide

private theorem length_bcCompNet_sub_reply_le {n : ℕ} [NeZero n] (j : Fin (pairCount n + 1))
    (r : RoutedNetR (MultiHComBCSubOut n j) (MultiHComBCSubBackR n j)) :
    ((multiHComBCCompNetPort n).reply (.inr ⟨j, r⟩)).length ≤
      ((multiHComBCSubNetPort n j).reply r).length + 2 * (pairCount n + 1) + 2 := by
  have hj : (encFinite (Fin (pairCount n + 1)) j).length < pairCount n + 1 := by
    simpa only [Nat.card_fin] using length_encFinite_lt j
  change (encProd (encFinite (Fin (pairCount n + 1))) encBits
    (j, (multiHComBCSubNetPort n j).reply r)).length + 1 ≤ _
  rw [length_encProd]
  enc_len

private theorem length_bcCompNet_sub_zero_le {n : ℕ} [NeZero n]
    (r : RoutedNetR (BroadcastOutput (List Bool)) (BroadcastBackR n (List Bool)))
    (hr : ((multiBCNetPort n).reply r).length ≤ 3 * n + 14) :
    ((multiHComBCCompNetPort n).reply (.inr ⟨0, r⟩)).length + 1 ≤ bcReplyConst n := by
  have htag : ((multiHComBCCompNetPort n).reply (.inr ⟨0, r⟩)).length ≤
      ((multiBCNetPort n).reply r).length + 2 * (pairCount n + 1) + 2 :=
    length_bcCompNet_sub_reply_le (n := n) 0 r
  dsimp only [bcReplyConst]
  omega

private theorem length_bcCompNet_sub_succ_le {n : ℕ} [NeZero n] (e : Fin (pairCount n))
    (q : RoutedNetQ n HComInput HCom2Backdoor) (r : RoutedNetR HComOutput (Option HComOutput))
    (hr : ((multiHComSubNetPort n).reply r).length ≤
      2 * ((multiHComSubNetPort n).query q).length + 6 * (pairCount n + 1) + 26) :
    ((multiHComBCCompNetPort n).reply (.inr ⟨e.succ, r⟩)).length + 1 ≤
      2 * ((multiHComBCCompNetPort n).query (.sub e.succ q)).length + bcReplyConst n := by
  have htag : ((multiHComBCCompNetPort n).reply (.inr ⟨e.succ, r⟩)).length ≤
      ((multiHComSubNetPort n).reply r).length + 2 * (pairCount n + 1) + 2 :=
    length_bcCompNet_sub_reply_le e.succ r
  have hqge : ((multiHComSubNetPort n).query q).length ≤
      ((multiHComBCCompNetPort n).query (.sub e.succ q)).length := by
    change ((multiHComBCSubNetPort n e.succ).query q).length ≤
      (encProd (encFinite (Fin (pairCount n + 1))) encBits
        (e.succ, (multiHComBCSubNetPort n e.succ).query q)).length + 1
    rw [length_encProd]
    enc_len
  dsimp only [bcReplyConst]
  omega

private theorem length_old_sub_query_le {n : ℕ} [NeZero n] (e : Fin (pairCount n))
    (q : RoutedNetQ n HComInput HCom2Backdoor) :
    ((multiHComRealNetPort n).query (.inr (.sub e q))).length ≤
      ((multiHComSubNetPort n).query q).length + 2 * pairCount n + 3 := by
  have he : e.val < pairCount n := e.isLt
  change (encMultiHComCompNetQPayload n (.inr (e, q))).length + 1 ≤
    (encSum (encProd (encFinEnum (Fin n)) encHComInput) encHCom2Backdoor q).length +
      2 * pairCount n + 3
  enc_len [encFinEnum_fin_apply]

private theorem repliesFitOn_of_cost_inv {ιI ιE α σ : Type} {I : ιI → Type} {E : ιE → Type}
    (M : Machine I E) (iI : WordInterface I) (iE : WordInterface E) (b L B : ℕ)
    (inv : M.State → Prop)
    (hstep : ∀ q s (y : E q × M.State), inv s → (iE.request q).length ≤ B →
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI b ((M.handle q).run s)) →
      (iE.reply q y.1).length ≤ L ∧ inv y.2)
    (oracle : iI.Channel × List Bool → StateT σ PMF (List Bool))
    (prog : ProbOracleComp E α) (s : M.State) (hs : inv s) (sO : σ)
    (hprog : OracleComp.IsCostBounded iE.requestCost prog B) :
    RepliesFitOn M iI iE b L oracle prog s sO := by
  induction prog generalizing s sO with
  | pure a => exact .pure a s sO
  | liftBind op cont ih =>
    obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hprog
    cases op with
    | inl _ => exact .coin fun a => ih a s hs sO ((hcont a).mono (Nat.sub_le _ _))
    | inr q =>
      have hq : (iE.request q).length ≤ B := Nat.le_of_succ_le hle
      refine .query (fun x hx => ?_) (fun x hx => ?_)
      · exact (hstep q s x.1 hs hq (ProbOracleComp.mem_support_of_mem oracle hx)).1
      · rcases x with ⟨⟨r, s'⟩, sO'⟩
        have hs' := (hstep q s (r, s') hs hq (ProbOracleComp.mem_support_of_mem oracle hx)).2
        exact ih r s' hs' sO' ((hcont r).mono (Nat.sub_le _ _))

private theorem relayOuter_preserves_bc {n : ℕ} [NeZero n] {κ c : ℕ} {C : Finset (Fin n)}
    {q : MultiHComBCNetQ n} {s s' : MultiHComBCRelayState n} (hs : BCRepliesFit C s.bc)
    (hs' : s' ∈ OracleComp.support (MultiHComBCRelay.relayOuter κ c C q s)) :
    BCRepliesFit C s'.bc := by
  cases q with
  | step nq =>
    dsimp only [MultiHComBCRelay.relayOuter] at hs'
    cases hkey : nq.bcKey with
    | none =>
      simp only [hkey] at hs'
      split_ifs at hs'
      · obtain ⟨_, _, hret⟩ := OracleComp.mem_supportWith_bind_iff.mp hs'
        exact OracleComp.eq_of_mem_supportWith_pure hret ▸ hs
      · exact OracleComp.eq_of_mem_supportWith_pure hs' ▸ hs
    | some key =>
      simp only [hkey] at hs'
      split_ifs at hs'
      · exact OracleComp.eq_of_mem_supportWith_pure hs' ▸ hs
      · obtain ⟨o, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hs'
        rcases o with _ | b
        · exact hs
        · exact (hs.onInput key.sender (key.bcSid κ, .broadcast [b])).2
  | recv i key =>
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hs'
    split_ifs
    · exact (hs.onInput i (key.bcSid κ, .poll)).2
    · exact hs

private theorem simWord_relayCall_replySub_le {n : ℕ} [NeZero n] (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (e : Fin (pairCount n)) (q : RoutedNetQ n HComInput HCom2Backdoor)
    (sS : (multiHComSimWord n cap κ C).State)
    {r : MultiHComCompNetR} {sS' : (multiHComSimWord n cap κ C).State}
    (hr : (r, sS') ∈ OracleComp.support
      ((multiHComSimWord n cap κ C).runFrom (MultiHComBCRelay.relayCall (.sub e q)) sS)) :
    ((multiHComSubNetPort n).reply (MultiHComBCRelay.replySub r)).length ≤
      2 * ((multiHComSubNetPort n).query q).length + 4 * pairCount n + 23 := by
  dsimp only [MultiHComBCRelay.relayCall, queryNet] at hr
  rw [Machine.runFrom_map, Machine.runFrom_query] at hr
  obtain ⟨⟨r₀, s₁⟩, hr₀, heq⟩ := OracleComp.mem_supportWith_map_iff.mp hr
  have hsim := length_multiHComSimWord_reply_le n cap κ C (.inr (.sub e q)) sS (r₀, s₁) hr₀
  have hq := length_old_sub_query_le e q
  have hsub : ((multiHComSubNetPort n).reply (MultiHComBCRelay.replySub r)).length ≤
      ((multiHComRealNetPort n).reply r₀).length + 1 := by
    have hfst := (Prod.mk.inj heq).1
    subst hfst
    rcases r₀ with _ | (_ | rs)
    · change 1 ≤ _
      omega
    · change 1 ≤ _
      omega
    · change ((multiHComSubNetPort n).reply rs).length ≤
        ((multiHComSubNetPort n).reply rs).length + 2 + 1
      omega
  dsimp only at hsim
  omega

private theorem simWordOfBC_step_le {n : ℕ} [NeZero n] (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (q : MultiHComBCRealQ n) (sR : MultiHComBCRelayState n)
    (sS : (multiHComSimWord n cap κ C).State) (hs : BCRepliesFit C sR.bc)
    {r : MultiHComBCRealR n} {sR' : MultiHComBCRelayState n}
    {sS' : (multiHComSimWord n cap κ C).State}
    (hy : (r, (sR', sS')) ∈ OracleComp.support
      (((multiHComSimWordOfBC n cap κ C).handle q).run (sR, sS))) :
    ((multiHComBCRealNetPort n).reply r).length ≤
        2 * ((multiHComBCRealNetPort n).query q).length + bcReplyConst n ∧
      BCRepliesFit C sR'.bc := by
  let S := multiHComSimWord n cap κ C
  obtain ⟨⟨⟨r₁, sR₁⟩, sS₁⟩, hz, heq⟩ := OracleComp.mem_supportWith_map_iff.mp hy
  cases heq
  rcases q with _ | (nq | ⟨j, subQ⟩)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj (S.mem_support_runFrom_pure.mp hz)).1
    exact ⟨Nat.le_add_left_of_le (Nat.le_add_left_of_le (by decide : 1 ≤ 40)), hs⟩
  · have hfst := S.mem_support_runFrom_fst _ sS hz
    obtain ⟨s₂, hs₂, hmk⟩ := OracleComp.mem_supportWith_map_iff.mp hfst
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmk
    have hl := length_bcCompNet_outer_reply_le (n := n) .ack
    refine ⟨?_, relayOuter_preserves_bc hs hs₂⟩
    change ((multiHComBCCompNetPort n).reply (.inl .ack)).length + 1 ≤ _
    dsimp only [bcReplyConst]
    omega
  · cases j using Fin.cases with
    | zero =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj (S.mem_support_runFrom_pure.mp hz)).1
      obtain ⟨hbc, hs'⟩ := hs.routed subQ
      exact ⟨(length_bcCompNet_sub_zero_le _ hbc).trans (Nat.le_add_left _ _), hs'⟩
    | succ e =>
      have hmap := S.runFrom_map
        (fun res : RoutedNetR HComOutput (Option HComOutput) × MultiHComBCRelayState n =>
          ((Sum.inr (Sum.inr ⟨e.succ, res.1⟩) : MultiHComBCRealR n), res.2))
        (MultiHComBCRelay.relayPair e subQ sR) sS
      obtain ⟨⟨⟨rp, sR₂⟩, sS₂⟩, hp, hmk⟩ := mem_support_of_eq_map hmap hz
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj hmk).1
      have hpair : ((multiHComSubNetPort n).reply rp).length ≤
          2 * ((multiHComSubNetPort n).query subQ).length + 4 * pairCount n + 23 ∧
          sR₂.bc = sR.bc := by
        rcases subQ with p | bq
        · have hpm := S.runFrom_map (fun rc => (MultiHComBCRelay.replySub rc, sR))
            (MultiHComBCRelay.relayCall (.sub e (.inl p))) sS
          obtain ⟨⟨rc, _⟩, hrc, hpeq⟩ := mem_support_of_eq_map hpm hp
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj hpeq).1
          exact ⟨simWord_relayCall_replySub_le cap κ C e (.inl p) sS hrc, rfl⟩
        · obtain ⟨⟨_, sMid⟩, _, hp₁⟩ := S.mem_support_runFrom_bind.mp hp
          obtain ⟨⟨rc, _⟩, hrc, hp₂⟩ := S.mem_support_runFrom_bind.mp hp₁
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj (S.mem_support_runFrom_pure.mp hp₂)).1
          exact ⟨simWord_relayCall_replySub_le cap κ C e (.inr bq) sMid hrc, by split_ifs <;> rfl⟩
      have hlen := length_bcCompNet_sub_succ_le e subQ rp (hpair.1.trans (by omega))
      exact ⟨hlen.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_succ _)) _),
        hpair.2.symm ▸ hs⟩

/-- Ideal-side `Computational.ExecCap` for `multiHComSimWordOfBC n cap` against
`(fMultiHComWord n cap).toProtocol` for every environment with a polynomial-time computable unary
`WordInterface.requestCost` bound and every capacity schedule `cap : ℕ → ℕ` (no computability or
growth assumption on `cap` and no strict-PPT assumption on `Z` are required; `#10521`, `#1212`).
Unlike applying `execCap_fMultiHComWord_of_cost` to `multiHComSimWordOfBC_isPPT`, this avoids
requiring `ComputableInPolyTime cap encUnary encNat` by bounding reachable simulator replies
directly via `fMultiBCWord_repliesFitOn` and `length_multiHComSimWord_reply_le`. -/
theorem execCap_fMultiHComWord_multiHComSimWordOfBC_of_cost (n : ℕ) [NeZero n] (cap : ℕ → ℕ)
    (C : Finset (Fin n))
    (Z : Environment n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBCRealQ n) (MultiHComBCRealR n))
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (multiHComPartyPort n) (multiHComBCRealNetPort n)).requestCost
        (Z κ z) (B (κ, z))) :
    Computational.ExecCap (multiHComPartyPort n) (multiHComBackPort n) (multiHComBCRealNetPort n)
      (fMultiHComWord n cap).toProtocol (multiHComSimWordOfBC n cap) C Z := by
  refine ⟨?_, protocolCap_fMultiHComWord_of_cost n cap C Z
    (hasPolyRequestCost_absorbAdversary (multiHComPartyPort n) (multiHComIdealNetPort n)
      (multiHComBCRealNetPort n) (adversaryRequestCostBounded_multiHComSimWordOfBC n cap)
      C Z hcost)⟩
  let iI := WordInterface.exec (multiHComPartyPort n) (multiHComIdealNetPort n)
  let iE := WordInterface.exec (multiHComPartyPort n) (multiHComBCRealNetPort n)
  obtain ⟨B, hB, hZ⟩ := hcost
  obtain ⟨pBound, hpPoly, hpLe⟩ := iI.exists_polyBounded_reply_take (n := n)
  obtain ⟨cP, dP, hcP⟩ := hpPoly.exists_le
  let L (e : EnvParam) : ℕ :=
    cP * ((encPPTParam n ⟨e.secParam, e.replyBound, C⟩).length + 1) ^ dP +
      (2 * B (e.secParam, e.aux) + bcReplyConst n)
  have _ : ComputableInPolyTime (fun _ : EnvParam => C) encEnvParam
      (encFinite (Finset (Fin n))) := .const C
  have _ : ComputableInPolyTime (fun _ : EnvParam => bcReplyConst n) encEnvParam encUnary :=
    .const _
  refine ⟨L, by realize_ppt [L], fun e _ oracle sO ⟨sR₀, sS₀⟩ hs₀ => ?_⟩
  let sRinit : MultiHComBCRelayState n :=
    { bc := MultiBCState.init (multiHComBCCap n cap e.secParam) 1 C }
  have hinit : sR₀ = sRinit := by
    have hev : ((multiHComSimWord n cap e.secParam C).init >>= fun sS =>
        (pure sRinit : ProbComp (MultiHComBCRelayState n)) >>= fun sR => pure (sR, sS)).eval =
        (multiHComSimWord n cap e.secParam C).init.eval.bind
          (fun sS => PMF.pure (sRinit, sS)) := by
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    have hmem : ∀ (a : MultiHComBCRelayState n) (b : (multiHComSimWord n cap e.secParam C).State),
        (a, b) ∈ ((multiHComSimWord n cap e.secParam C).init.eval.bind
          (fun sS => PMF.pure (sRinit, sS))).support → a = sRinit := by
      intro a b hm
      supp_cases hm
      rfl
    exact hmem sR₀ sS₀ (Eq.mp (congrArg (fun p => (sR₀, sS₀) ∈ p.support) hev) hs₀)
  refine repliesFitOn_of_cost_inv (liftAdversary (multiHComSimWordOfBC n cap e.secParam C))
    iI iE e.replyBound (L e) (B (e.secParam, e.aux)) (fun s => BCRepliesFit C s.1.bc)
    (fun q ⟨sR, sS⟩ ⟨r, sR', sS'⟩ hs hq hy => ?_) oracle (Z e.secParam e.aux) (sR₀, sS₀)
    (hinit ▸ BCRepliesFit.init _ C) sO (hZ e.secParam e.aux)
  rcases q with pq | nq
  · let q0 := ProbOracleComp.query
      (spec := execSpec n (MultiHComInput n) (MultiHComOutput n)
        (RoutedNetQ n (MultiHComInput n) (MultiHComBackdoor n))
        (RoutedNetR (MultiHComOutput n) (Option (MultiHComOutput n)))) (Sum.inl pq)
    have hrun : (StateT.lift q0).run (sR, sS) = (fun rp => (rp, (sR, sS))) <$> q0 := by
      rw [StateT.run_lift, bind_pure_comp]
    obtain ⟨rp, hrp, hret⟩ := (mem_support_lowerWith_map_iff iI e.replyBound hrun).mp hy
    obtain ⟨rfl, hseq⟩ := Prod.mk.inj hret
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hseq
    obtain ⟨u, hu, rfl⟩ := iI.exists_word_of_mem_support_lowerWith_query e.replyBound (.inl pq) hrp
    have hle := hpLe ⟨e.secParam, e.replyBound, C⟩ (.inl pq) u
    rw [List.take_of_length_le hu] at hle
    exact ⟨(hle.trans (hcP _)).trans (Nat.le_add_right _ _), hs⟩
  · have hy' := (support_lowerWith_liftRightProgram (WordInterface.net (multiHComPartyPort n))
      (WordInterface.net (multiHComIdealNetPort n)) e.replyBound
      (((multiHComSimWordOfBC n cap e.secParam C).handle nq).run (sR, sS))).subset hy
    obtain ⟨hlen, hs'⟩ := simWordOfBC_step_le cap e.secParam C nq sR sS hs
      (ProbOracleComp.support_lowerWith_subset _ _ _ hy')
    have hq' : ((multiHComBCRealNetPort n).query nq).length ≤ B (e.secParam, e.aux) := hq
    refine ⟨?_, hs'⟩
    dsimp only [L, iE, WordInterface.exec, WordInterface.sum, WordInterface.net]
    omega

private theorem bcSlot0_mem_inr {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (q : RoutedNetQ n (MultiBCInput n) (MultiBCBackQ n)) (s : MultiBCState n)
    {y : RoutedNetR (BroadcastOutput (List Bool)) (BroadcastBackR n (List Bool)) × MultiBCState n}
    (hy : y ∈ OracleComp.support
      (((corruptRouter C ((fMultiBCWord n (multiHComBCCap n cap) multiHComBCMsgCap).toProtocol
        κ C)).handle (.inr q)).run s)) :
    y = routedPure C MultiBCState.onInput MultiBCState.onBackdoor q s :=
  eq_of_mem_support_of_eq_pure
    ((fMultiBCWord n (multiHComBCCap n cap)
      multiHComBCMsgCap).corruptRouter_handle_inr_run_pure κ C
      (onIn := MultiBCState.onInput) (onBack := MultiBCState.onBackdoor)
      (fun _ _ _ => rfl) (fun _ _ => rfl) q s) hy

private theorem corruptRouter_handle_inr_inr_run {n : ℕ} {In Out NQ NR : Type}
    (C : Finset (Fin n)) (P : Machine OracleSpec.empty (protocolSpec n In Out NQ NR))
    (q : NQ) (s : P.State) :
    ((corruptRouter C P).handle (.inr (.inr q))).run s =
      (fun y => ((Sum.inr y.1 : RoutedNetR Out NR), y.2)) <$> (P.handle (.inr q)).run s := by
  rw [corruptRouter_handle_inr_inr]
  exact (show ((Sum.inr : NR → RoutedNetR Out NR) <$> P.handle (.inr q)).run s = _ by
    rw [StateT.run_map])

private theorem pkgComposeHetFamily_handle_sub_run {m n : ℕ} {In Out NetQ NetR OuterR : Type}
    {SubIn SubOut NQ NR : Fin m → Type} (P : MultiReplyPkg m SubOut NR OuterR)
    (ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (σ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ j) (NR j))
    (κ : ℕ) (C : Finset (Fin n)) (j : Fin m) (subQ : RoutedNetQ n (SubIn j) (NQ j))
    (st : (ρ κ C).State) (sl : (SSP.parFinDep fun i => corruptRouter C (σ i κ C)).State) :
    ((pkgComposeHetFamily P ρ σ κ C).handle (.inr (.sub j subQ))).run (st, sl) =
      (fun y => ((Sum.inr (P.inj j y.1) : NetR ⊕ OuterR), (st, Function.update sl j y.2))) <$>
        (((corruptRouter C (σ j κ C)).handle (.inr subQ)).run (sl j)) := by
  let M := SSP.parFinDep fun i => corruptRouter C (σ i κ C)
  let q : (i : Fin m) × ((Fin n × SubIn i) ⊕ RoutedNetQ n (SubIn i) (NQ i)) := ⟨j, Sum.inr subQ⟩
  let g : RoutedNetR (SubOut j) (NR j) → NetR ⊕ OuterR := fun r => Sum.inr (P.inj j r)
  let dspec := SSP.depSessionSpec fun i => protocolSpec n (SubIn i) (SubOut i)
    (RoutedNetQ n (SubIn i) (NQ i)) (RoutedNetR (SubOut i) (NR i))
  have h1 : (StateT.lift (g <$> ProbOracleComp.query (spec := dspec) q)).run st =
      (fun r => (g r, st)) <$> ProbOracleComp.query (spec := dspec) q := by
    rw [StateT.run_lift, bind_pure_comp, Functor.map_map]
  have h2 : (fun x : ((NetR ⊕ OuterR) × (ρ κ C).State) × M.State => (x.1.1, (x.1.2, x.2))) <$>
        M.runFrom ((fun r => (g r, st)) <$> ProbOracleComp.query (spec := dspec) q) sl =
      (fun y => (g y.1, (st, Function.update sl j y.2))) <$>
        (((corruptRouter C (σ j κ C)).handle (.inr subQ)).run (sl j)) := by
    rw [Machine.runFrom_map, Machine.runFrom_query, Functor.map_map]
    exact Functor.map_map _ _ _
  exact (congrArg (fun p => (fun x => (x.1.1, (x.1.2, x.2))) <$> M.runFrom p sl) h1).trans h2

private theorem hetRouter_runFrom_preserves_bc {n : ℕ} [NeZero n] (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) {α : Type}
    (prog : ProbOracleComp (hetSessionSpec n (MultiHComBCSubIn n) (MultiHComBCSubOut n)
      (fun j => RoutedNetQ n (MultiHComBCSubIn n j) (MultiHComBCSubBackQ n j))
      (fun j => RoutedNetR (MultiHComBCSubOut n j) (MultiHComBCSubBackR n j))) α)
    (sl : (hetSessionRouter C fun j => multiHComBCSubFamily n cap j κ C).State)
    (hsl : BCRepliesFit C (sl 0))
    {x : α × (hetSessionRouter C fun j => multiHComBCSubFamily n cap j κ C).State}
    (hx : x ∈ OracleComp.support
      ((hetSessionRouter C fun j => multiHComBCSubFamily n cap j κ C).runFrom prog sl)) :
    BCRepliesFit C (x.2 0) := by
  let R := hetSessionRouter C fun j => multiHComBCSubFamily n cap j κ C
  induction prog using ProbOracleComp.induction generalizing sl with
  | pure _ => exact (Prod.mk.inj (R.mem_support_runFrom_pure.mp hx)).2 ▸ hsl
  | sample_bind _ _ ih =>
    obtain ⟨⟨u, sl₁⟩, hu, hrest⟩ := R.mem_support_runFrom_bind.mp hx
    have hsl₁ : sl₁ = sl := ((R.mem_support_runFrom_sample _ sl).mp hu).2
    exact ih u sl₁ (hsl₁ ▸ hsl) hrest
  | query_bind q _ ih =>
    rcases q with ⟨j, sq⟩
    obtain ⟨⟨r, sl₁⟩, hq, hrest⟩ := R.mem_support_runFrom_bind.mp hx
    rw [Machine.runFrom_query] at hq
    obtain ⟨⟨_, sj'⟩, hsj, hmk⟩ := OracleComp.mem_supportWith_map_iff.mp hq
    have hsl₁ : sl₁ = Function.update sl j sj' := (Prod.mk.inj hmk).2.symm
    refine ih r sl₁ ?_ hrest
    rw [hsl₁]
    let slf : (i : Fin (pairCount n + 1)) →
        (corruptRouter C (multiHComBCSubFamily n cap i κ C)).State := sl
    cases j using Fin.cases with
    | zero =>
      refine Eq.mpr (congrArg (BCRepliesFit C) (Function.update_self 0 sj' slf)) ?_
      rcases sq with ⟨i, inp⟩ | rq
      · have heq := (fMultiBCWord n (multiHComBCCap n cap)
          multiHComBCMsgCap).corruptRouter_handle_inl_run_pure κ C
          (onIn := MultiBCState.onInput) (fun _ _ _ => rfl) i inp (sl 0)
        have h := eq_of_mem_support_of_eq_pure heq hsj
        by_cases hi : i ∈ C
        · exact Eq.mpr (congrArg (fun p => BCRepliesFit C p.2) (h.trans (ite_eq_left hi))) hsl
        · exact Eq.mpr (congrArg (fun p => BCRepliesFit C p.2) (h.trans (ite_eq_right hi)))
            (hsl.onInput i inp).2
      · exact (Prod.mk.inj (bcSlot0_mem_inr cap κ C rq (sl 0) hsj)).2 ▸ (hsl.routed rq).2
    | succ e =>
      exact Eq.mpr (congrArg (BCRepliesFit C)
        (Function.update_of_ne (Fin.succ_ne_zero e).symm sj' slf)) hsl

private theorem pairSub_reply_le {n : ℕ} [NeZero n] (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (lim : ℕ) (e : Fin (pairCount n)) (subQ : RoutedNetQ n HComInput HCom2Backdoor)
    (s : (multiHComPairSubsWord n cap e κ C).State)
    {r : RoutedNetR HComOutput (Option HComOutput)}
    {s' : (multiHComPairSubsWord n cap e κ C).State}
    (hr : (r, s') ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty lim
      (((corruptRouter C (multiHComPairSubsWord n cap e κ C)).handle (.inr subQ)).run s))) :
    ((multiHComSubNetPort n).reply r).length ≤
      2 * ((multiHComSubNetPort n).query subQ).length + 6 * (pairCount n + 1) + 26 := by
  let st₀ : MultiHComHybridWordState n := {}
  let hm : (SSP.parFinDep fun j => corruptRouter C (multiHComPairSubsWord n cap j κ C)).State :=
    fun _ => s
  have hsub := pkgComposeHetFamily_handle_sub_run
    (multiReplyPkg (pairCount n) HComOutput (Option HComOutput))
    (multiHComHybridWord n cap) (multiHComPairSubsWord n cap) κ C e subQ st₀ hm
  have hmem₁ := (mem_support_lowerWith_map_iff WordInterface.empty lim hsub).mpr ⟨(r, s'), hr, rfl⟩
  have hmem := (mem_support_lowerWith_map_iff WordInterface.empty lim
    (corruptRouter_handle_inr_inr_run C (multiHComWordProtocol n cap κ C)
      (.sub e subQ) (st₀, hm))).mpr ⟨_, hmem₁, rfl⟩
  have hrep := multiHComWordProtocol_reply_le cap κ C lim (.inr (.inr (.sub e subQ))) (st₀, hm) _
    hmem
  have hq := length_old_sub_query_le e subQ
  change ((multiHComSubNetPort n).reply r).length + 2 ≤
    2 * ((multiHComRealNetPort n).query (.inr (.sub e subQ))).length +
      2 * (pairCount n + 1) + 20 at hrep
  omega

private theorem protocolOfBC_net_step_le {n : ℕ} [NeZero n] (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (lim : ℕ) (bq : MultiHComBCCompNetQ n)
    (st : (multiHComHybridWordOfBC n cap κ C).State)
    (sl : (hetSessionRouter C fun j => multiHComBCSubFamily n cap j κ C).State)
    (hsl : BCRepliesFit C (sl 0))
    {r : MultiHComBCCompNetR n} {st' : MultiHComBCWordState n}
    {sl' : (hetSessionRouter C fun j => multiHComBCSubFamily n cap j κ C).State}
    (hr : (r, (st', sl')) ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty lim
      (((multiHComWordProtocolOfBC n cap κ C).handle (.inr bq)).run (st, sl)))) :
    ((multiHComBCCompNetPort n).reply r).length + 1 ≤
        2 * ((multiHComBCCompNetPort n).query bq).length + bcReplyConst n ∧
      BCRepliesFit C (sl' 0) := by
  let R := hetSessionRouter C fun j => multiHComBCSubFamily n cap j κ C
  rcases bq with nq | ⟨j, subQ⟩
  · have hsub := ProbOracleComp.support_lowerWith_subset _ _ _ hr
    obtain ⟨⟨⟨r₁, st₁⟩, sl₁⟩, hz, hmk⟩ := OracleComp.mem_supportWith_map_iff.mp hsub
    cases hmk
    have hinv := hetRouter_runFrom_preserves_bc cap κ C _ sl hsl hz
    have hfst := R.mem_support_runFrom_fst _ sl hz
    have hmap : liftHetMultiParty
        (NQ := fun j => RoutedNetQ n (MultiHComBCSubIn n j) (MultiHComBCSubBackQ n j))
        (NR := fun j => RoutedNetR (MultiHComBCSubOut n j) (MultiHComBCSubBackR n j))
        (((Sum.inl : MultiHComNetR → MultiHComBCCompNetR n) <$>
          (multiHComHybridWordOfBC n cap κ C).handle (.inr nq)).run st) =
        (fun y => ((Sum.inl y.1 : MultiHComBCCompNetR n), y.2)) <$>
          liftHetMultiParty (((multiHComHybridWordOfBC n cap κ C).handle (.inr nq)).run st) := by
      rw [StateT.run_map, liftHetMultiParty_map]
    obtain ⟨⟨r₀, _⟩, _, hreq⟩ := mem_support_of_eq_map hmap hfst
    have hr₁ : r₁ = .inl r₀ := (Prod.mk.inj hreq).1.symm
    subst hr₁
    have hl := length_bcCompNet_outer_reply_le (n := n) r₀
    refine ⟨?_, hinv⟩
    dsimp only [bcReplyConst]
    omega
  · have hrun := pkgComposeHetFamily_handle_sub_run
      (hetReplyPkg (pairCount n + 1) (MultiHComBCSubOut n) (MultiHComBCSubBackR n))
      (multiHComHybridWordOfBC n cap) (multiHComBCSubFamily n cap) κ C j subQ st sl
    obtain ⟨⟨rj, sj'⟩, hrj, hmk⟩ :=
      (mem_support_lowerWith_map_iff WordInterface.empty lim hrun).mp hr
    obtain ⟨rfl, hseq⟩ := Prod.mk.inj hmk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hseq
    let slf : (i : Fin (pairCount n + 1)) →
        (corruptRouter C (multiHComBCSubFamily n cap i κ C)).State := sl
    cases j using Fin.cases with
    | zero =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (bcSlot0_mem_inr cap κ C subQ (sl 0)
        (ProbOracleComp.support_lowerWith_subset _ _ _ hrj))
      obtain ⟨hbc, hs'⟩ := hsl.routed subQ
      exact ⟨(length_bcCompNet_sub_zero_le _ hbc).trans (Nat.le_add_left _ _),
        Eq.mpr (congrArg (BCRepliesFit C) (Function.update_self 0 _ slf)) hs'⟩
    | succ e =>
      exact ⟨length_bcCompNet_sub_succ_le e subQ rj
          (pairSub_reply_le cap κ C lim e subQ (sl e.succ) hrj),
        Eq.mpr (congrArg (BCRepliesFit C)
          (Function.update_of_ne (Fin.succ_ne_zero e).symm sj' slf)) hsl⟩

private theorem protocolOfBC_step_le {n : ℕ} [NeZero n] (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (lim : ℕ) (q : (Fin n × MultiHComInput n) ⊕ MultiHComBCRealQ n)
    (st : MultiHComBCWordState n)
    (sl : (hetSessionRouter C fun j => multiHComBCSubFamily n cap j κ C).State)
    (hsl : BCRepliesFit C (sl 0))
    (y : execSpec n (MultiHComInput n) (MultiHComOutput n)
        (MultiHComBCRealQ n) (MultiHComBCRealR n) q ×
      (multiHComWordProtocolOfBC n cap κ C).State)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty lim
      (((corruptRouter C (multiHComWordProtocolOfBC n cap κ C)).handle q).run (st, sl)))) :
    ((WordInterface.exec (multiHComPartyPort n) (multiHComBCRealNetPort n)).reply q y.1).length ≤
        2 * ((WordInterface.exec (multiHComPartyPort n) (multiHComBCRealNetPort n)).request
          q).length + bcReplyConst n ∧
      BCRepliesFit C (y.2.2 0) := by
  let P := multiHComWordProtocolOfBC n cap κ C
  let stepIn (i : Fin n) (x : MultiHComInput n) := (st.party i).stepInput (cap κ) i x
  have hparty (i : Fin n) (x : MultiHComInput n) :
      (P.handle (.inl (i, x))).run (st, sl) =
        pure (if i ∈ C then (none, (st, sl))
          else ((stepIn i x).1,
            ({ st with party := Function.update st.party i (stepIn i x).2 }, sl))) := by
    dsimp only [P, multiHComWordProtocolOfBC, composeHetFamily, pkgComposeHetFamily,
      pkgMultiHybridWrap, multiHComHybridWordOfBC, Machine.comp, StateT.run, stepIn]
    split_ifs <;> rfl
  have hySub := ProbOracleComp.support_lowerWith_subset _ _ _ hy
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | bq)
  · by_cases hi : i ∈ C
    · have hrun := congrArg (StateT.run · (st, sl)) (corruptRouter_handle_inl_of_mem C P hi x)
      obtain rfl := eq_of_mem_support_of_eq_pure hrun hySub
      exact ⟨Nat.zero_le _, hsl⟩
    · have hrun := (congrArg (StateT.run · (st, sl))
        (corruptRouter_handle_inl_of_notMem C P hi x)).trans
        ((hparty i x).trans (congrArg pure (ite_eq_right hi)))
      obtain rfl := eq_of_mem_support_of_eq_pure hrun hySub
      let sOld : (multiHComWordProtocol n cap κ ∅).State :=
        (⟨st.party, {}⟩, fun _ => HCom2WordState.init 0)
      have hold : ((corruptRouter ∅ (multiHComWordProtocol n cap κ ∅)).handle
          (.inl (i, x))).run sOld =
          pure ((stepIn i x).1, (sOld.1.updParty i (stepIn i x).2, sOld.2)) :=
        congrArg (StateT.run · sOld)
          (corruptRouter_handle_inl_of_notMem ∅ _ (Finset.notMem_empty i) x)
      have hlow := (congrArg (ProbOracleComp.lowerWith WordInterface.empty 0) hold).trans
        (ProbOracleComp.lowerWith_pure _ _ _)
      have hrep' : ((multiHComPartyPort n).reply (stepIn i x).1).length ≤
          2 * ((multiHComPartyPort n).query (i, x)).length + 2 * (pairCount n + 1) + 20 :=
        multiHComWordProtocol_reply_le cap κ ∅ 0 (.inl (i, x)) sOld _
          (Eq.mpr (congrArg (fun p => _ ∈ OracleComp.support p) hlow) (Set.mem_singleton _))
      refine ⟨hrep'.trans ?_, hsl⟩
      dsimp only [bcReplyConst, WordInterface.exec, WordInterface.sum, WordInterface.net,
        Sum.elim_inl]
      omega
  · by_cases hi : i ∈ C
    · have hm (s : P.State) : ((Sum.inl : Option (MultiHComOutput n) → MultiHComBCRealR n) <$>
          P.handle (.inl (i, x))).run s =
          (fun z => (Sum.inl z.1, z.2)) <$> (P.handle (.inl (i, x))).run s := by
        rw [StateT.run_map]
      have h1 := (congrArg (StateT.run · (st, sl))
        (corruptRouter_handle_inr_inl_of_mem C P hi x)).trans (hm (st, sl))
      obtain ⟨z, hz, rfl⟩ := mem_support_of_eq_map h1 hySub
      obtain rfl := eq_of_mem_support_of_eq_pure
        ((hparty i x).trans (congrArg pure (ite_eq_left hi))) hz
      exact ⟨Nat.le_add_left_of_le (Nat.le_add_left_of_le (by decide : 1 ≤ 40)), hsl⟩
    · have hrun := congrArg (StateT.run · (st, sl))
        (corruptRouter_handle_inr_inl_of_notMem C P hi x)
      obtain rfl := eq_of_mem_support_of_eq_pure hrun hySub
      exact ⟨Nat.le_add_left_of_le (Nat.le_add_left_of_le (by decide : 1 ≤ 40)), hsl⟩
  · obtain ⟨⟨r₀, st', sl'⟩, hr₀, rfl⟩ := (mem_support_lowerWith_map_iff WordInterface.empty lim
      (corruptRouter_handle_inr_inr_run C P bq (st, sl))).mp hy
    obtain ⟨hlen, hs'⟩ := protocolOfBC_net_step_le cap κ C lim bq st sl hsl hr₀
    exact ⟨hlen.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_succ _)) _), hs'⟩

/-- Real-side `Computational.ExecCap` for `multiHComWordProtocolOfBC n cap` (over explicit ideal
`fMultiBCWord` slot `0` and pairwise `fHCom2Word` slots, retaining unconditional synchronous abort
`MultiHComHybridWordState.setAbortAll`): for every strict-PPT `AdversaryRequestCostBounded`
adversary `A` (requiring neither `SteadyAdversaryAdmissible` nor a call-count bound), every
environment `Z` with a polynomial-time computable unary `WordInterface.requestCost` bound (no
strict-PPT assumption on `Z`), every static corruption set `C`, and every capacity schedule
`cap : ℕ → ℕ` (no computability or growth assumption on `cap`), the untruncated real execution
carries full `Computational.ExecCap` (`#10521`, `#1212`). -/
theorem execCap_multiHComWordProtocolOfBC_of_cost (n : ℕ) [NeZero n] (cap : ℕ → ℕ)
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBCCompNetQ n) (MultiHComBCCompNetR n) Q R}
    (hA : A.IsPPT (multiHComBCRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (multiHComBCRealNetPort n) control A)
    (C : Finset (Fin n)) (Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (multiHComPartyPort n) control).requestCost (Z κ z) (B (κ, z))) :
    Computational.ExecCap (multiHComPartyPort n) (multiHComBCCompNetPort n) control
      (multiHComWordProtocolOfBC n cap) A C Z := by
  refine ⟨(hA.liftAdversary (party := multiHComPartyPort n)).replyCapOn_of_cost C Z hcost, ?_⟩
  obtain ⟨B, hB, hZ'⟩ := hasPolyRequestCost_absorbAdversary (multiHComPartyPort n)
    (multiHComBCRealNetPort n) control hcostA C Z hcost
  have _ : ComputableInPolyTime (fun _ : EnvParam => bcReplyConst n) encEnvParam encUnary :=
    .const _
  refine ⟨fun e => 2 * B (e.secParam, e.aux) + bcReplyConst n, by realize_ppt,
    fun e _ oracle sO ⟨st₀, sl₀⟩ hs₀ => ?_⟩
  let slInit : (j : Fin (pairCount n + 1)) →
      (corruptRouter C (multiHComBCSubFamily n cap j e.secParam C)).State :=
    Fin.cases (MultiBCState.init (multiHComBCCap n cap e.secParam) 1 C)
      fun _ => HCom2WordState.init (multiHComPairCap n cap e.secParam)
  have hsub : (hetSessionRouter C fun j => multiHComBCSubFamily n cap j e.secParam C).init =
      OracleComp.pi fun j => (pure (slInit j) : ProbComp _) :=
    congrArg OracleComp.pi (funext (Fin.cases rfl fun _ => rfl))
  have hsubE : (hetSessionRouter C fun j =>
      multiHComBCSubFamily n cap j e.secParam C).init.eval = PMF.pure slInit :=
    (congrArg ProbComp.eval hsub).trans (ProbComp.eval_pi_pure slInit)
  have heval : ((hetSessionRouter C fun j =>
      multiHComBCSubFamily n cap j e.secParam C).init >>= fun sP =>
        pure (({} : MultiHComBCWordState n), sP)).eval = PMF.pure ({}, slInit) := by
    rw [ProbComp.eval_bind, hsubE]
    exact (PMF.pure_bind slInit _).trans (ProbComp.eval_pure _)
  have hsl₀ : sl₀ = slInit :=
    (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp
      (Eq.mp (congrArg (fun p => (st₀, sl₀) ∈ p.support) heval) hs₀))).2
  refine repliesFitOn_of_cost_inv
    (corruptRouter C (multiHComWordProtocolOfBC n cap e.secParam C)) WordInterface.empty
    (WordInterface.exec (multiHComPartyPort n) (multiHComBCRealNetPort n)) e.replyBound
    (2 * B (e.secParam, e.aux) + bcReplyConst n) (B (e.secParam, e.aux))
    (fun s => BCRepliesFit C (s.2 0)) (fun q ⟨st, sl⟩ y hs hq hy => ?_)
    oracle (absorbAdversary C A Z e.secParam e.aux) (st₀, sl₀)
    (hsl₀ ▸ BCRepliesFit.init _ C) sO (hZ' e.secParam e.aux)
  obtain ⟨hlen, hs'⟩ := protocolOfBC_step_le cap e.secParam C e.replyBound q st sl hs y hy
  exact ⟨hlen.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hq) _), hs'⟩

/-! ### 4. Emulation into the execution-capped target -/

/-- Synchronous-abort explicit-broadcast hybrid-model step of `#1212` (restrictions as in the module
docstring: explicit ideal `fMultiBCWord` slot `0` and pairwise
`fHCom2Word (multiHComPairCap n cap)` slots, retained unconditional synchronous abort
`MultiHComHybridWordState.setAbortAll`, and polynomial-time unary environment `requestCost` bound
`#10521`; neither `Computational.BoundedEmulation` nor `Computational.Realizes` nor ITM UC
[Canetti2020]): `multiHComSimWordOfBC n cap` simulates `dummyAdversary` for every static corruption
set and carries full `Computational.ExecCap` against `(fMultiHComWord n cap).toProtocol`
(`#10521`). No `SteadyAdversaryAdmissible` premise is required. -/
theorem multiHComWordOfBC_execCut_dummy_witness_of_syncAbort (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap) :
    Computational.Witness (multiHComPartyPort n) (multiHComBCRealNetPort n)
      (multiHComWordOfBCExecCutSource n (multiHComBCRealNetPort n))
      (multiHComExecCutTarget n cap (multiHComBCRealNetPort n))
      (multiHComWordProtocolOfBC n cap) (fMultiHComWord n cap).toProtocol
      (dummyAdversary n (MultiHComBCRealQ n) (MultiHComBCRealR n))
      (multiHComSimWordOfBC n cap) where
  eligible := ⟨multiHComSimWordOfBC_isPPT n hcap, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_fMultiHComWord_multiHComSimWordOfBC_of_cost n cap C Z hZ.2⟩
  close C Z hZ := (multiHComOfBCDummyWitness_of_syncAbort n hcap hcapPoly).close C Z ⟨hZ.1, trivial⟩

/-- Synchronous-abort explicit-broadcast hybrid-model step of `#1212` (restrictions as in the module
docstring: explicit ideal `fMultiBCWord` slot `0` and pairwise
`fHCom2Word (multiHComPairCap n cap)` slots, retained unconditional synchronous abort
`MultiHComHybridWordState.setAbortAll`, `SteadyAdversaryAdmissible` `#5293`, and polynomial-time
unary environment `requestCost` bound `#10521`; neither `Computational.BoundedEmulation` nor
`Computational.Realizes` nor ITM UC [Canetti2020]): `compSim (multiHComSimWordOfBC n cap) A`
simulates every `multiHComWordOfBCExecCutSource`-eligible adversary `A` for every static corruption
set and carries full `Computational.ExecCap` against `(fMultiHComWord n cap).toProtocol`
(`#10521`). -/
theorem multiHComWordOfBC_execCut_admissible_witness_of_syncAbort (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBCCompNetQ n) (MultiHComBCCompNetR n) Q R}
    (hA : (multiHComWordOfBCExecCutSource n control).Eligible control A) :
    Computational.Witness (multiHComPartyPort n) control
      (multiHComWordOfBCExecCutSource n control) (multiHComExecCutTarget n cap control)
      (multiHComWordProtocolOfBC n cap) (fMultiHComWord n cap).toProtocol
      A (compSim (multiHComSimWordOfBC n cap) A) where
  eligible := ⟨isPPT_compSim_multiHComSimWordOfBC n hcap hA.2, trivial⟩
  carry C Z hZ := ⟨hZ.1, execCap_fMultiHComWord_of_cost n cap
    (isPPT_compSim_multiHComSimWordOfBC n hcap hA.2)
    ((adversaryRequestCostBounded_multiHComSimWordOfBC n cap).compSim hA.2.requestCostBounded)
    C Z hZ.2⟩
  close C Z hZ :=
    (multiHComOfBCWitness_of_syncAbort n hcap hcapPoly control hA).close C Z ⟨hZ.1, trivial⟩

/-- Synchronous-abort explicit-broadcast hybrid-model step of `#1212` (restrictions as in the module
docstring: explicit ideal `fMultiBCWord` slot `0` and pairwise
`fHCom2Word (multiHComPairCap n cap)` slots, retained unconditional synchronous abort
`MultiHComHybridWordState.setAbortAll`, `SteadyAdversaryAdmissible` `#5293`, and polynomial-time
unary environment `requestCost` bound `#10521`; neither `Computational.BoundedEmulation` nor
`Computational.Realizes` nor ITM UC [Canetti2020]): uniform strict-PPT emulation of
`(fMultiHComWord n cap).toProtocol` by `multiHComWordProtocolOfBC n cap` into
`multiHComExecCutTarget`, for every constant `n ≥ 1`, every static corruption set, every control
port, and every polynomially bounded, polynomial-time computable (`encUnary` to binary `encNat`)
`cap`. In contrast to `multiHComOfBC_emulatesOn_fMultiHComWord_admissible_of_syncAbort`, the
simulator must keep the untruncated ideal execution within `Computational.ExecCap` (`#10521`). -/
theorem multiHComWordOfBC_emulatesOn_execCut_admissible_of_syncAbort (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hcapPoly : PolynomiallyBounded cap) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (multiHComPartyPort n) control
      (multiHComWordOfBCExecCutSource n control) (multiHComExecCutTarget n cap control)
      (multiHComWordProtocolOfBC n cap) (fMultiHComWord n cap).toProtocol :=
  fun _ hA =>
    ⟨_, multiHComWordOfBC_execCut_admissible_witness_of_syncAbort n hcap hcapPoly control hA⟩

/-! ### 5. Strict-PPT output laws of the untruncated executions -/

/-- For every strict-PPT `AdversaryRequestCostBounded` adversary `A` and every strict-PPT
environment `Z` with a polynomial-time computable unary `WordInterface.requestCost` bound, one
uniform closed strict-PPT machine in `(1^κ, z)` realizes the output law of the untruncated ideal
execution of `(fMultiHComWord n cap).toProtocol` with `compSim (multiHComSimWordOfBC n cap) A`
(`#10521`, `#1212`; word-port model, not ITM UC [Canetti2020]). Neither `SteadyAdversaryAdmissible`,
nor a call-count bound, nor `PolynomiallyBounded cap` is required: `A` is absorbed into `Z` via
`exec_compSim` and `Environment.IsPPT.absorbAdversary_of_reachable`. -/
theorem isPPT_ideal_exec_multiHComWordOfBC_of_cost (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBCCompNetQ n) (MultiHComBCCompNetR n) Q R}
    (hA : A.IsPPT (multiHComBCRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (multiHComBCRealNetPort n) control A)
    (C : Finset (Fin n)) {Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R}
    (hZ : Z.IsPPT (multiHComPartyPort n) control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (multiHComPartyPort n) control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z =>
      exec (fMultiHComWord n cap).toProtocol (compSim (multiHComSimWordOfBC n cap) A) C Z κ z) := by
  have hcaps := execCap_fMultiHComWord_multiHComSimWordOfBC_of_cost n cap C (absorbAdversary C A Z)
    (hasPolyRequestCost_absorbAdversary (multiHComPartyPort n) (multiHComBCRealNetPort n)
      control hcostA C Z hcost)
  simp only [exec_compSim]
  exact isPPT_exec_of_reachable (WordPort.computable_partyIndex (multiHComIn n))
    (fMultiHComWord_isPPT n hcap).toProtocol (multiHComSimWordOfBC_isPPT n hcap)
    (hZ.absorbAdversary_of_reachable hA C
      ((hA.liftAdversary (party := multiHComPartyPort n)).replyCapOn_of_cost C Z hcost))
    C hcaps.1 hcaps.2

/-- For every strict-PPT `AdversaryRequestCostBounded` adversary `A` and every strict-PPT
environment `Z` with a polynomial-time computable unary `WordInterface.requestCost` bound, one
uniform closed strict-PPT machine in `(1^κ, z)` realizes the output law of the untruncated real
execution of `multiHComWordProtocolOfBC n cap` (over explicit ideal `fMultiBCWord` slot `0` and
pairwise `fHCom2Word` slots, retaining unconditional synchronous abort
`MultiHComHybridWordState.setAbortAll`) with `A` (`#10521`, `#1212`; word-port model, not ITM UC
[Canetti2020]). Neither `SteadyAdversaryAdmissible`, nor a call-count bound, nor
`PolynomiallyBounded cap` is required. -/
theorem isPPT_real_exec_multiHComWordOfBC_of_cost (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBCCompNetQ n) (MultiHComBCCompNetR n) Q R}
    (hA : A.IsPPT (multiHComBCRealNetPort n) control)
    (hcostA : AdversaryRequestCostBounded (multiHComBCRealNetPort n) control A)
    (C : Finset (Fin n)) {Z : Environment n (MultiHComInput n) (MultiHComOutput n) Q R}
    (hZ : Z.IsPPT (multiHComPartyPort n) control)
    (hcost : ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
      ∀ κ z, OracleComp.IsCostBounded
        (WordInterface.exec (multiHComPartyPort n) control).requestCost (Z κ z) (B (κ, z))) :
    IsPPT encBool (fun κ z => exec (multiHComWordProtocolOfBC n cap) A C Z κ z) :=
  have hcaps := execCap_multiHComWordProtocolOfBC_of_cost n cap hA hcostA C Z hcost
  isPPT_exec_of_reachable (WordPort.computable_partyIndex (multiHComIn n))
    (multiHComWordProtocolOfBC_isPPT n hcap) hA hZ C hcaps.1 hcaps.2

end Cslib.Crypto.Protocols.UC

end
