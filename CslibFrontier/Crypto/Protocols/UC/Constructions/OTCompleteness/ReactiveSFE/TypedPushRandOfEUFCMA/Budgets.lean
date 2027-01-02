/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.RandomizedOfEUFCMA
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.ComposeStepConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState.QueryBounds
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT

/-!
# External-Query Budgets for `reactiveRandSimOfEUFCMA`

Proves the per-activation external-query budget of `reactiveRandSimOfEUFCMA` (and of the
intermediate hybrid simulator mapping `reactiveRandProtocolOfEUFCMA` to `reactiveRandProtocol`),
subroutine-query collapse on all nested broadcast, commitment, and bit-OT slots, and the outer-query
forwarding reductions consumed by `ReactiveSFE.TypedPushRandOfEUFCMA` and
`ReactiveSFE.TypedPushRandOfEUFCMA.Sharpness`.

## Model and scope

Every result is original library infrastructure for the fixed-`n`, fixed-`t`, single-session,
static-corruption, pull-based simulator `reactiveRandSimOfEUFCMA` (all `S : WordSignatureScheme`,
all `n, t : ℕ` including `n = 0`, arbitrary `cfg`, `wRand`, and circuit families `C`, with no
`S.EUFCMA` or corruption-threshold hypothesis).

* **Subroutine-query collapse:** `authGMWBCRelay` and `AuthGMWBCRelay.relayOne` answer slot-`0`
  broadcast queries locally, and `authGMWSimWord` answers every tail subroutine query using only
  private coins and local shadow state. Both lower `hetMultiHybridSim` layers
  (`authGMWWordSlotSimsOfEUFCMA` and `authGMWWordTailSimOfBCBitOT`) keep `.sub` traffic inside
  `.sub`, so `reactiveRandSimOfEUFCMA` emits `0` external queries to `fReactiveRandSFE` on every
  nested Dolev–Strong/EUF-CMA broadcast (slot `0`), commitment-layer broadcast or bit-OT commitment
  (slot `1`), and pairwise bit-OT multiplication (slots `e.succ.succ`) activation, without unfolding
  `DolevStrong.multiDSWordSimOfEUFCMA`, `multiSyncSigSim`, or `multiHComSimWord`.
* **External-query budget:** `reactiveRandSimOfEUFCMAExtBound Cset` equals `0` when
  `Cset = Finset.univ` (including `n = 0`), `3` when `n = 1` and `Cset = ∅` (from
  `AuthGMWBCRelay.relay1OpenReady`), `2` when `n ≥ 2` and `Cset = ∅`, and `max 3 (Cset.card + 1)`
  for every nonempty proper `Cset` (so `3` at `Cset.card = 1` and `Cset.card + 1` at
  `Cset.card ≥ 2`), independent of `S`, `t`, `κ`, `cfg`, `wRand`, and `C`. Because `reactiveSFESim`
  only polls on in-bounds backdoor wire queries and `simStartOpenWord` is pure for corrupted
  callers, weighted per-query costs keep the bound linear in `Cset.card`. Pre-state sharpness and
  initial-state `UC.TypedPush` fuel-timeout separations live in
  `ReactiveSFE.TypedPushRandOfEUFCMA.Sharpness`.
* **Total sampling-call bounds omitted:** `Machine.IsBounded` is not proved here because
  `multiHComSimWord` is not `@[expose]` and exports no public `IsBounded` lemma, and
  `WordSignatureScheme.keyGen` and `WordSignatureScheme.sign` carry no `OracleComp.IsQueryBounded`
  fields.

## Main definitions

* `Cslib.Crypto.Protocols.UC.reactiveRandSimOfEUFCMAExtBound`: per-activation external-query budget
  of `reactiveRandSimOfEUFCMA`.
* `Cslib.Crypto.Protocols.UC.reactiveRandOfEUFCMAOuterQ`: embedding of an outer `AuthGMWBCNetQ n`
  scheduling query into the routed real-network port of `reactiveRandProtocolOfEUFCMA`.

## Main results

* `Cslib.Crypto.Protocols.UC.isExtQueryBounded_reactiveRandOfEUFCMA_midSim`: external-query budget
  of the intermediate `hybridSim (reactiveSFESimOfEUFCMA …)` simulator when `Cset ≠ Finset.univ`.
* `Cslib.Crypto.Protocols.UC.isQueryBounded_reactiveRandSimOfEUFCMA_sub_zero`: zero external queries
  on every nested subroutine activation of `reactiveRandSimOfEUFCMA`.
* `Cslib.Crypto.Protocols.UC.isExtQueryBounded_reactiveRandSimOfEUFCMA`: per-activation
  external-query budget `reactiveRandSimOfEUFCMAExtBound Cset`.
* `Cslib.Crypto.Protocols.UC.reactiveRandOfEUFCMA_lower_handle_outer`,
  `Cslib.Crypto.Protocols.UC.reactiveRandOfEUFCMA_honest_handle_outer`: outer-query forwarding
  reductions of the lower slot-simulator pair and the honest-branch simulator (interface lemmas
  consumed by `ReactiveSFE.TypedPushRandOfEUFCMA` and
  `ReactiveSFE.TypedPushRandOfEUFCMA.Sharpness`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC composition
  and simulation, as context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability AuthGMWSimWordState AuthGMWBCRelay
open AuthGMWSim (IdealNetSpec forCorrupt)

/-! ### External-query budget and subroutine-query collapse -/

/-- Per-activation external-query budget of `reactiveRandSimOfEUFCMA` for static corruption set
`Cset`: `0` under full corruption (including `n = 0`), `3` at `n = 1` with `Cset = ∅`, `2` at
`n ≥ 2` with `Cset = ∅`, and `max 3 (Cset.card + 1)` for every nonempty proper `Cset`. Independent
of `S`, `t`, `κ`, `cfg`, `wRand`, and `C`. -/
@[expose] def reactiveRandSimOfEUFCMAExtBound {n : ℕ} (Cset : Finset (Fin n)) : ℕ :=
  if Cset = Finset.univ then 0
  else if n = 1 then 3
  else if Cset = ∅ then 2
  else max 3 (Cset.card + 1)

/-- Embed an outer `AuthGMWBCNetQ n` scheduling query into the routed real-network port of
`reactiveRandProtocolOfEUFCMA`. -/
@[expose] def reactiveRandOfEUFCMAOuterQ {n : ℕ} (nq : AuthGMWBCNetQ n) :
    RoutedNetQ n ReactiveSFEInput (ReactiveRandOfEUFCMANetQ n) :=
  .inr (.inr (.inr (.inr (.inr (.outer nq)))))

private def rsfeWeights {n : ℕ} (Cset : Finset (Fin n)) : QueryWeights where
  coin := 0
  vote := 0
  partyQueryOpen := 1
  backQuery := 1
  deliverWire := Cset.card + 1
  deliverOpen := 2
  abort := 1

private def reactiveRealCost {n : ℕ} (Cset : Finset (Fin n)) : ReactiveSFERealQ n → ℕ
  | .inr (.inr q) => (rsfeWeights Cset).ideal q
  | _ => 0

private def bcOuterCost {n : ℕ} {SubQ : Fin (pairCount n + 2) → Type} (B : ℕ) :
    RoutedNetQ n (AuthGMWInput n) (HetMultiNetQ (pairCount n + 2) (AuthGMWBCNetQ n) SubQ) → ℕ
  | .inr (.outer _) => B
  | _ => 0

private abbrev BCSubRQ (n : ℕ) (NQ : Fin (pairCount n + 2) → Type) :
    Fin (pairCount n + 2) → Type :=
  fun j => RoutedNetQ n (AuthGMWBCSubIn n j) (NQ j)

private abbrev BCSubSim (n : ℕ) (NQ₁ NR₁ NQ₂ NR₂ : Fin (pairCount n + 2) → Type) :=
  (j : Fin (pairCount n + 2)) →
    Adversary n (BCSubRQ n NQ₁ j) (RoutedNetR (AuthGMWBCSubOut n j) (NR₁ j))
      (BCSubRQ n NQ₂ j) (RoutedNetR (AuthGMWBCSubOut n j) (NR₂ j))

private theorem isCostBounded_bcSim_one (cap : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin 1))
    (q : AuthGMWBCRealQ 1) (s : Relay1State × AuthGMWSimWordState 1) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (rsfeWeights Cset).ideal)
      (((authGMWSimWordOfBC 1 cap κ Cset).handle q).run s) (bcOuterCost 3 q) := by
  let wt := rsfeWeights Cset
  let pc : PeekQ → ℕ := Sum.elim wt.ideal (wt.real Cset)
  have hS (c : AuthGMWCompNetQ 1) : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) pc)
      (relay1SimCall c) (wt.real Cset (.inr c)) :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.isCostBounded_query pc _)
  have hB (b : AuthGMWBackQ 1) : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) pc)
      (relay1BackCall b) (wt.ideal (.inr b)) :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.isCostBounded_query pc _)
  have hle (nq : AuthGMWNetQ 1) : wt.real Cset (.inr (.outer nq)) ≤ 3 := by
    have hc : Cset.card ≤ 1 := by simpa using Cset.card_le_univ
    cases nq <;> dsimp only [QueryWeights.real, wt, rsfeWeights] <;> (try split_ifs) <;> omega
  refine isCostBounded_comp_run (c₁ := pc) (M := peekSim (authGMWSimWord 1 cap) κ Cset)
    (fun pq sA => by
      rcases pq with iq | rq
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (ProbOracleComp.isCostBounded_query wt.ideal iq)
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (wt.isCostBounded_authGMWSimWord cap κ Cset rq sA)) ?_ s.2
  rcases q with _ | (nq | ⟨_, _⟩) | ⟨j, sq⟩
  · exact .pure _ 0
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    dsimp only [relay1Outer, bcOuterCost]
    cases nq <;> dsimp only [AuthGMWNetQ.bcKey, privateRead?, relay1OpenReady]
    all_goals repeat' first
      | with_reducible exact .pure _ _
      | with_reducible refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      | split
    all_goals try exact (hS _).bind_pure.mono (hle _)
    refine ((hB _).bind fun _ => (hB _).bind fun _ => (hS _).bind_pure).mono ?_
    dsimp only [QueryWeights.ideal, QueryWeights.real, wt, rsfeWeights]
    split_ifs <;> omega
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.pure _ _)
  · exact Fin.cases (fun _ => .pure _ 0)
      (fun j' q' => ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hS (.sub j' q'))).mono
        (by dsimp only [QueryWeights.real, wt, rsfeWeights, bcOuterCost]
            exact Fin.cases le_rfl (fun _ => le_rfl) j')) j sq

private theorem isCostBounded_bcSim_relay {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n))
    (q : AuthGMWBCRealQ n) (s : AuthGMWBCRelayState n × AuthGMWSimWordState n) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (rsfeWeights Cset).ideal)
      (((compSim (authGMWSimWord n cap) (authGMWBCRelay n cap) κ Cset).handle q).run s)
      (bcOuterCost (if Cset = ∅ then 2 else max 3 (Cset.card + 1)) q) := by
  let wt := rsfeWeights Cset
  let rc := wt.real Cset
  set B := if Cset = ∅ then 2 else max 3 (Cset.card + 1)
  have hC (c : AuthGMWCompNetQ n) : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) rc)
      (relayCall c) (rc (.inr c)) :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.isCostBounded_query rc _)
  have hle (nq : AuthGMWNetQ n) : rc (.inr (.outer nq)) ≤ B := by
    cases nq <;> dsimp only [rc, QueryWeights.real, wt, rsfeWeights, B] <;> split_ifs <;> simp_all
  refine isCostBounded_comp_run (M := authGMWSimWord n cap κ Cset)
    (wt.isCostBounded_authGMWSimWord cap κ Cset) ?_ s.2
  rcases q with _ | (nq | ⟨_, _⟩) | ⟨j, sq⟩
  · exact .pure _ 0
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    dsimp only [relayOuter, bcOuterCost]
    cases nq <;> dsimp only [AuthGMWNetQ.bcKey, relayPrivate, privateRead?, relayEstablish]
    all_goals repeat' first
      | with_reducible exact .pure _ _
      | with_reducible refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      | split
    all_goals try exact (hC _).bind_pure.mono (hle _)
    · exact (hC _).mono (by simp [rc, QueryWeights.real, wt, rsfeWeights])
    · exact ((hC _).bind fun _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (hC _)).mono
        (by simp [rc, QueryWeights.real, wt, rsfeWeights])
    · exact ((hC _).bind fun _ => (hC _).bind_pure).mono
        (by simp [rc, QueryWeights.real, wt, rsfeWeights])
    · exact ((hC _).bind fun _ => (hC _).bind_pure).mono ((Nat.add_zero _).trans_le (hle _))
    · refine ((isCostBounded_foldlM_corrupt Cset 0 _ fun j hj =>
        (hC (.outer (.startOpen j _ _))).bind_pure.mono
          (by simp [rc, QueryWeights.real, hj])).bind fun _ => (hC _).bind_pure).mono ?_
      simpa only [Nat.mul_zero, Nat.zero_add] using hle _
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.pure _ _)
  · exact Fin.cases (fun _ => .pure _ 0)
      (fun j' q' => ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hC (.sub j' q'))).mono
        (by dsimp only [rc, QueryWeights.real, wt, rsfeWeights, bcOuterCost]
            exact Fin.cases le_rfl (fun _ => le_rfl) j')) j sq

private theorem isCostBounded_authGMWSimWordOfBC {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    {Cset : Finset (Fin n)} (hC : Cset ≠ Finset.univ) (q : AuthGMWBCRealQ n)
    (s : (authGMWSimWordOfBC n cap κ Cset).State) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (rsfeWeights Cset).ideal)
      (((authGMWSimWordOfBC n cap κ Cset).handle q).run s)
      (bcOuterCost (reactiveRandSimOfEUFCMAExtBound Cset) q) := by
  rcases n with _ | _ | m
  · exact absurd (Finset.eq_univ_of_forall fun i => i.elim0) hC
  · simp only [reactiveRandSimOfEUFCMAExtBound, hC, ↓reduceIte]
    exact isCostBounded_bcSim_one cap κ Cset q s
  · simp only [reactiveRandSimOfEUFCMAExtBound, hC, show m + 1 + 1 ≠ 1 by omega, ↓reduceIte]
    exact isCostBounded_bcSim_relay cap κ Cset q s

private theorem isCostBounded_hetBC_outer {n : ℕ}
    {NQ₁ NR₁ NQ₂ NR₂ : Fin (pairCount n + 2) → Type} (Sf : BCSubSim n NQ₁ NR₁ NQ₂ NR₂)
    (κ : ℕ) (Cset : Finset (Fin n)) (B : ℕ) :
    ∀ q s, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (bcOuterCost B))
      (((hetMultiHybridSim (In := AuthGMWInput n) (Out := AuthGMWOutput)
        (NetQ := AuthGMWBCNetQ n) (NetR := AuthGMWNetR) Sf κ Cset).handle q).run s)
      (bcOuterCost B q) := by
  rw [hetMultiHybridSim_eq_pkg]
  rintro (p | nq | ⟨j, _⟩) s
  · exact (OracleComp.isCostBounded_run_lift_map s).mpr
      (ProbOracleComp.isCostBounded_query (bcOuterCost B) (Sum.inl p))
  · exact (OracleComp.isCostBounded_run_lift_map s).mpr
      (ProbOracleComp.isCostBounded_query (bcOuterCost B) (Sum.inr (.outer nq)))
  · exact (OracleComp.IsCostBounded.of_forall_cost_eq_zero (cost := fun _ => 0)
      (fun _ => rfl) _).interpret fun
      | .inl k => OracleComp.IsCostBounded.query (Sum.inl k)
      | .inr q' => (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (ProbOracleComp.isCostBounded_query (bcOuterCost (SubQ := BCSubRQ n NQ₂) B)
            (Sum.inr (.sub j q')))

private theorem isCostBounded_reactiveSFESim {n : ℕ} (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) (Cset : Finset (Fin n))
    (q : ReactiveSFERealQ n) (s : DenseAuthState n) :
    ProbOracleComp.IsQueryBounded
      (((reactiveSFESim n cfg C κ Cset).handle q).run s) (reactiveRealCost Cset q) := by
  have hpoll (r : ℕ) : ProbOracleComp.IsQueryBounded (reactiveSFEPollSubmitted n r) 1 :=
    (ProbOracleComp.IsQueryBounded.query _).bind_zero_right fun rep => by
      rcases rep with _ | (_ | _) <;> exact .pure _ 0
  rcases q with _ | ⟨⟩ | (⟨i, x⟩ | bq)
  · exact .pure _ 0
  · exact .pure _ 0
  · dsimp only [reactiveSFESim, reactiveSFESimHandle, StateT.run, reactiveRealCost, rsfeWeights,
      QueryWeights.ideal]
    split_ifs
    · exact .pure _ _
    · cases x with
      | queryOpen _ =>
        refine OracleComp.IsCostBounded.bind_pure ?_
        dsimp only [reactiveSFECorruptOpenReply]
        split_ifs <;> try exact .pure _ 1
        exact (ProbOracleComp.IsQueryBounded.query _).bind_zero_right fun rep => by
          rcases rep with (_ | (_ | _)) | _ <;> exact .pure _ 0
      | _ => exact .pure _ 0
    · exact .pure _ _
  · dsimp only [reactiveSFESim, reactiveSFESimHandle, StateT.run, reactiveRealCost, rsfeWeights,
      QueryWeights.ideal]
    split_ifs
    · exact .pure _ _
    · dsimp only [reactiveSFESimBack]
      cases bq <;> dsimp only [reactiveSFEBackQWire?] <;> split_ifs <;> try exact .pure _ _
      · exact (hpoll _).bind_zero_right fun _ => .pure _ 0
      · exact (hpoll _).bind_zero_right fun _ => .pure _ 0
      · refine ((hpoll _).bind (m := Cset.card) fun _ =>
          OracleComp.IsCostBounded.bind_pure ?_).mono (Nat.add_comm 1 _).le
        dsimp only [reactiveSFEDeliverWireSync, reactiveSFEFlushCorrupt]
        split_ifs
        · exact (isCostBounded_foldlM_corrupt Cset 1 _ fun _ _ =>
            (ProbOracleComp.IsQueryBounded.query _).bind_pure).mono (Nat.mul_one _).le
        · exact .pure _ _
      · refine (hpoll _).bind (m := 1) fun _ => OracleComp.IsCostBounded.bind_pure ?_
        dsimp only [reactiveSFEDeliverOpenSync]
        split_ifs <;>
          first | exact .pure _ 1 | exact (ProbOracleComp.IsQueryBounded.query _).bind_pure
      · exact (ProbOracleComp.IsQueryBounded.query _).bind_pure

private theorem isExtQueryBounded_reactiveRandHonestSim (n : ℕ) (cfg : ReactiveSFEParams)
    (wRand : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n)) :
    (reactiveRandHonestSim n cfg wRand κ Cset).IsExtQueryBounded 1 := fun q s =>
  (OracleComp.isCostBounded_run_lift_map s).mpr
    (ProbOracleComp.isCostBounded_query (fun _ => 1)
      (reactiveRandSimQuery (cfg.wIn κ) (wRand κ) q))

/-- When some party is honest (`Cset ≠ Finset.univ`), the intermediate simulator
`hybridSim (reactiveSFESimOfEUFCMA S n t (reactiveRandDetCfg cfg wRand) C)` mapping
`reactiveRandProtocolOfEUFCMA` to the coin-sharing hybrid `reactiveRandProtocol` makes at most
`reactiveRandSimOfEUFCMAExtBound Cset` external queries per activation. -/
theorem isExtQueryBounded_reactiveRandOfEUFCMA_midSim (S : WordSignatureScheme) {n : ℕ} (t : ℕ)
    (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand))
    (κ : ℕ) {Cset : Finset (Fin n)} (hC : Cset ≠ Finset.univ) :
    (hybridSim (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
      (NetQ := Unit) (NetR := Unit)
      (reactiveSFESimOfEUFCMA S n t (reactiveRandDetCfg cfg wRand) C) κ Cset).IsExtQueryBounded
      (reactiveRandSimOfEUFCMAExtBound Cset) := by
  have h1 : 1 ≤ reactiveRandSimOfEUFCMAExtBound Cset := by
    simp only [reactiveRandSimOfEUFCMAExtBound, hC, ↓reduceIte]
    split_ifs <;> omega
  refine (hybridSim_isExtQueryBounded (tS := reactiveRandSimOfEUFCMAExtBound Cset)
    fun q s => ?_).mono (max_le le_rfl h1)
  refine isCostBounded_comp_run (M := reactiveSFESim n (reactiveRandDetCfg cfg wRand) C κ Cset)
    (isCostBounded_reactiveSFESim _ C κ Cset) ?_ s.2
  rcases q with p' | ⟨⟩ | aq
  · exact ((OracleComp.isCostBounded_run_lift_map s.1).mpr
      (ProbOracleComp.isCostBounded_query (reactiveRealCost Cset) (Sum.inl p'))).mono
      (Nat.zero_le _)
  · exact ((OracleComp.isCostBounded_run_lift_map s.1).mpr
      (ProbOracleComp.isCostBounded_query (reactiveRealCost Cset)
        (Sum.inr (Sum.inl ())))).mono (Nat.zero_le _)
  · rcases s with ⟨⟨sEUF, sTail, sBC⟩, _⟩
    let cap := reactiveSFECap n (reactiveRandDetCfg cfg wRand) C
    have ha := isCostBounded_comp_run (M := authGMWWordSimOfBCBitOT n cap κ Cset)
      (fun q' (s' : _ × _) => isCostBounded_comp_run (M := authGMWSimWordOfBC n cap κ Cset)
        (isCostBounded_authGMWSimWordOfBC cap κ hC)
        (isCostBounded_hetBC_outer _ κ Cset _ q' s'.1) s'.2)
      (isCostBounded_hetBC_outer (authGMWWordSlotSimsOfEUFCMA S n t cap) κ Cset _ aq sEUF)
      (sTail, sBC)
    refine isCostBounded_liftSubNet_of_cost (fun _ => le_rfl) (ha.bind_pure.mono ?_)
    rcases aq with _ | _ | _ <;> simp [bcOuterCost]

/-- **Subroutine-query collapse:** every nested Dolev–Strong/EUF-CMA broadcast (slot `0`),
commitment-layer broadcast or bit-OT commitment (slot `1`), and pairwise bit-OT multiplication
(slots `e.succ.succ`) activation of `reactiveRandSimOfEUFCMA` emits `0` external queries to
`fReactiveRandSFE`, for every `S`, `n`, `t`, `cfg`, `wRand`, `C`, `κ`, `Cset`, and simulator
state. -/
theorem isQueryBounded_reactiveRandSimOfEUFCMA_sub_zero (S : WordSignatureScheme) (n t : ℕ)
    (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand))
    (κ : ℕ) (Cset : Finset (Fin n)) (j : Fin (pairCount n + 2))
    (sq : RoutedNetQ n (AuthGMWBCSubIn n j) (AuthGMWOfEUFCMASubBackQ n j))
    (s : (reactiveRandSimOfEUFCMA S n t cfg wRand C κ Cset).State) :
    ProbOracleComp.IsQueryBounded
      (((reactiveRandSimOfEUFCMA S n t cfg wRand C κ Cset).handle
        (.inr (.inr (.inr (.inr (.inr (.sub j sq))))))).run s) 0 := by
  revert s
  by_cases hC : Cset = Finset.univ
  · have hS : reactiveRandSimOfEUFCMA S n t cfg wRand C κ Cset =
        localSim (reactiveRandProtocolOfEUFCMA S n t cfg wRand C) κ Cset := ite_eq_left hC
    rw [hS]
    exact fun _ => ProbOracleComp.IsQueryBounded.sample _
  · have hS : reactiveRandSimOfEUFCMA S n t cfg wRand C κ Cset =
        compSim (reactiveRandHonestSim n cfg wRand)
          (hybridSim (reactiveSFESimOfEUFCMA S n t (reactiveRandDetCfg cfg wRand) C)) κ Cset :=
      ite_eq_right hC
    rw [hS]
    rintro ⟨⟨⟨sEUF, sTail, sBC⟩, sD⟩, sH⟩
    let cap := reactiveSFECap n (reactiveRandDetCfg cfg wRand) C
    let B := reactiveRandSimOfEUFCMAExtBound Cset
    have ha := isCostBounded_comp_run (M := authGMWWordSimOfBCBitOT n cap κ Cset)
      (fun q' (s' : _ × _) => isCostBounded_comp_run (M := authGMWSimWordOfBC n cap κ Cset)
        (isCostBounded_authGMWSimWordOfBC cap κ hC)
        (isCostBounded_hetBC_outer _ κ Cset B q' s'.1) s'.2)
      (isCostBounded_hetBC_outer (authGMWWordSlotSimsOfEUFCMA S n t cap) κ Cset B
        (.inr (.sub j sq)) sEUF) (sTail, sBC)
    have hg : ProbOracleComp.IsQueryBounded
        (((reactiveSFESimOfEUFCMA S n t (reactiveRandDetCfg cfg wRand) C κ Cset).handle
          (.inr (.inr (.inr (.sub j sq))))).run ((sEUF, sTail, sBC), sD)) 0 :=
      isCostBounded_comp_run (M := reactiveSFESim n (reactiveRandDetCfg cfg wRand) C κ Cset)
        (isCostBounded_reactiveSFESim _ C κ Cset)
        (isCostBounded_liftSubNet_of_cost (fun _ => le_rfl) ha.bind_pure) sD
    exact isCostBounded_comp_run (M := reactiveRandHonestSim n cfg wRand κ Cset)
      (isExtQueryBounded_reactiveRandHonestSim n cfg wRand κ Cset)
      (isExtQueryBounded_liftSubNet hg.bind_pure) sH

/-- Each activation of `reactiveRandSimOfEUFCMA` makes at most
`reactiveRandSimOfEUFCMAExtBound Cset` external queries, for every `S`, `n` (including `0`), `t`,
`cfg`, `wRand`, `C`, `κ`, and static corruption set `Cset` (no `S.EUFCMA` or threshold premise). -/
theorem isExtQueryBounded_reactiveRandSimOfEUFCMA (S : WordSignatureScheme) (n t : ℕ)
    (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand))
    (κ : ℕ) (Cset : Finset (Fin n)) :
    (reactiveRandSimOfEUFCMA S n t cfg wRand C κ Cset).IsExtQueryBounded
      (reactiveRandSimOfEUFCMAExtBound Cset) := by
  dsimp only [reactiveRandSimOfEUFCMA, fullCorruptionSim]
  by_cases hC : Cset = Finset.univ
  · simp only [hC, ↓reduceIte, reactiveRandSimOfEUFCMAExtBound]
    exact fun _ _ => ProbOracleComp.IsQueryBounded.sample _
  · simp only [hC, ↓reduceIte]
    exact ((isExtQueryBounded_reactiveRandOfEUFCMA_midSim S t cfg wRand C κ hC).comp
      (isExtQueryBounded_reactiveRandHonestSim n cfg wRand κ Cset)).mono (Nat.mul_one _).le

/-! ### Outer-query forwarding reduction -/

private theorem hetBC_handle_outer {n : ℕ}
    {NQ₁ NR₁ NQ₂ NR₂ : Fin (pairCount n + 2) → Type} (Sf : BCSubSim n NQ₁ NR₁ NQ₂ NR₂)
    (κ : ℕ) (Cset : Finset (Fin n)) (nq : AuthGMWBCNetQ n) :
    ∀ s, ((hetMultiHybridSim (In := AuthGMWInput n) (Out := AuthGMWOutput)
        (NetQ := AuthGMWBCNetQ n) (NetR := AuthGMWNetR) Sf κ Cset).handle
        (.inr (.outer nq))).run s =
      (fun r => (outerReply r, s)) <$> ProbOracleComp.query (.inr (.outer nq)) := by
  rw [hetMultiHybridSim_eq_pkg]
  exact StateT.run_lift_map outerReply _

/-- On an outer scheduling query `.inr (.outer nq)`, the composed lower slot-simulator pair
(`authGMWWordSlotSimsOfEUFCMA` followed by `authGMWWordTailSimOfBCBitOT`) forwards
`.inr (.outer nq)` unchanged, applies `outerReply` to the reply, and leaves both states
unchanged. -/
theorem reactiveRandOfEUFCMA_lower_handle_outer (S : WordSignatureScheme) {n : ℕ} (t : ℕ)
    (cap : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n)) (nq : AuthGMWBCNetQ n)
    (sEUF : (hetMultiHybridSim (In := AuthGMWInput n) (Out := AuthGMWOutput)
      (NetQ := AuthGMWBCNetQ n) (NetR := AuthGMWNetR)
      (authGMWWordSlotSimsOfEUFCMA S n t cap) κ Cset).State)
    (sTail : (authGMWWordTailSimOfBCBitOT n cap κ Cset).State) :
    ((compSim (authGMWWordTailSimOfBCBitOT n cap)
        (hetMultiHybridSim (In := AuthGMWInput n) (Out := AuthGMWOutput)
          (NetQ := AuthGMWBCNetQ n) (NetR := AuthGMWNetR)
          (authGMWWordSlotSimsOfEUFCMA S n t cap)) κ Cset).handle
        (.inr (.outer nq))).run (sEUF, sTail) =
      (fun r => (outerReply r, (sEUF, sTail))) <$> ProbOracleComp.query (.inr (.outer nq)) := by
  have h1 := hetBC_handle_outer (authGMWWordSlotSimsOfEUFCMA S n t cap) κ Cset nq sEUF
  have h2 : ((authGMWWordTailSimOfBCBitOT n cap κ Cset).handle (.inr (.outer nq))).run sTail =
      (fun r => (outerReply r, sTail)) <$> ProbOracleComp.query (.inr (.outer nq)) :=
    hetBC_handle_outer _ κ Cset nq sTail
  refine (congrArg (fun p => Equiv.prodAssoc _ _ _ <$>
    (authGMWWordTailSimOfBCBitOT n cap κ Cset).runFrom p sTail) h1).trans ?_
  simp only [Machine.runFrom_map, Machine.runFrom_query, h2, Functor.map_map]
  refine congrArg (fun f => f <$> _) (funext fun r => by rcases r with _ | (_ | _) <;> rfl)

/-- On an outer scheduling query `reactiveRandOfEUFCMAOuterQ nq`, the honest-branch simulator of
`reactiveRandSimOfEUFCMA` leaves both nested `hetMultiHybridSim` slot-simulator states (`sEUF` and
`sTail`) unchanged and runs `authGMWSimWordOfBC` directly through `reactiveSFESim` and
`reactiveRandHonestSim`. -/
theorem reactiveRandOfEUFCMA_honest_handle_outer (S : WordSignatureScheme) {n : ℕ} (t : ℕ)
    (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand))
    (κ : ℕ) (Cset : Finset (Fin n)) (nq : AuthGMWBCNetQ n)
    (sEUF : (hetMultiHybridSim (In := AuthGMWInput n) (Out := AuthGMWOutput)
      (NetQ := AuthGMWBCNetQ n) (NetR := AuthGMWNetR)
      (authGMWWordSlotSimsOfEUFCMA S n t
        (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C)) κ Cset).State)
    (sTail : (authGMWWordTailSimOfBCBitOT n
      (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C) κ Cset).State)
    (sBC : (authGMWSimWordOfBC n
      (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C) κ Cset).State)
    (sD : DenseAuthState n) :
    ((compSim (reactiveRandHonestSim n cfg wRand)
        (hybridSim (reactiveSFESimOfEUFCMA S n t (reactiveRandDetCfg cfg wRand) C)) κ Cset).handle
        (reactiveRandOfEUFCMAOuterQ nq)).run (((sEUF, (sTail, sBC)), sD), PUnit.unit) =
      (fun (((r, sBC'), sD'), sH') =>
        ((Sum.inr (Sum.inr (Sum.inr (Sum.inr (outerReply r)))) :
            RoutedNetR (SFEOutput (List Bool)) (ReactiveRandOfEUFCMANetR n)),
          (((sEUF, (sTail, sBC')), sD'), sH'))) <$>
        (reactiveRandHonestSim n cfg wRand κ Cset).runFrom
          (liftSubNet (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
            (NetQ := Unit) (NetR := Unit)
            ((reactiveSFESim n (reactiveRandDetCfg cfg wRand) C κ Cset).runFrom
              (liftSubNet (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
                (NetQ := Unit) (NetR := Unit)
                (((authGMWSimWordOfBC n (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C)
                  κ Cset).handle (.inr (.outer nq))).run sBC)) sD)) PUnit.unit := by
  let detCfg := reactiveRandDetCfg cfg wRand
  let cap := reactiveSFECap n detCfg C
  let A := compSim (authGMWWordSimOfBCBitOT n cap)
    (hetMultiHybridSim (In := AuthGMWInput n) (Out := AuthGMWOutput)
      (NetQ := AuthGMWBCNetQ n) (NetR := AuthGMWNetR)
      (authGMWWordSlotSimsOfEUFCMA S n t cap)) κ Cset
  let G := reactiveSFESim n detCfg C κ Cset
  let M := reactiveSFESimOfEUFCMA S n t detCfg C κ Cset
  let B₁ := hetMultiHybridSim (In := AuthGMWInput n) (Out := AuthGMWOutput)
    (NetQ := AuthGMWBCNetQ n) (NetR := AuthGMWNetR) (authGMWWordSlotSimsOfEUFCMA S n t cap) κ Cset
  let B₂ := authGMWWordTailSimOfBCBitOT n cap κ Cset
  let S₀ := authGMWSimWordOfBC n cap κ Cset
  let mkA (x : S₀.State) : A.State := (sEUF, (sTail, x))
  have hA : (A.handle (.inr (.outer nq))).run (mkA sBC) =
      (fun res => (outerReply res.1, mkA res.2)) <$> (S₀.handle (.inr (.outer nq))).run sBC := by
    have hlow : Equiv.prodAssoc _ _ _ <$> B₂.runFrom ((B₁.handle (.inr (.outer nq))).run sEUF)
        sTail = (fun r => (outerReply r, (sEUF, sTail))) <$>
          ProbOracleComp.query (.inr (.outer nq)) :=
      reactiveRandOfEUFCMA_lower_handle_outer S t cap κ Cset nq sEUF sTail
    have hraw : B₂.runFrom ((B₁.handle (.inr (.outer nq))).run sEUF) sTail =
        (fun r => ((outerReply r, sEUF), sTail)) <$> ProbOracleComp.query (.inr (.outer nq)) := by
      have h := congrArg ((Equiv.prodAssoc _ _ _).symm <$> ·) hlow
      simp only [Functor.map_map, Equiv.symm_apply_apply, id_map'] at h
      exact h.trans (by simp only [Equiv.prodAssoc_symm_apply])
    refine (congrArg (Equiv.prodAssoc _ _ _ <$> ·)
      (Machine.runFrom_comp B₂ S₀ ((B₁.handle (.inr (.outer nq))).run sEUF) sTail sBC)).trans ?_
    rw [hraw, Machine.runFrom_map, Machine.runFrom_query, Functor.map_map]
    exact Functor.map_map _ _ _
  let sD₀ : G.State := sD
  let sM : M.State := (mkA sBC, sD₀)
  let fM : (AuthGMWBCRealR n × (authGMWSimWordOfBC n cap κ Cset).State) × G.State →
      RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfEUFCMARealR n) × M.State := fun p =>
    let q := p.1
    (.inr (.inr (outerReply q.1)), (mkA q.2, p.2))
  have hM : (M.handle (.inr (.inr (.inr (.outer nq))))).run sM =
      fM <$> G.runFrom (liftSubNet (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit)
          (((authGMWSimWordOfBC n cap κ Cset).handle (.inr (.outer nq))).run sBC)) sD₀ := by
    refine (congrArg (fun p => Equiv.prodAssoc _ _ _ <$> G.runFrom (liftSubNet p) sD₀)
      ((StateT.run_map (fun r => Sum.inr (Sum.inr r))
        (A.handle (.inr (.outer nq))) (mkA sBC)).trans (by rw [hA, Functor.map_map]))).trans ?_
    dsimp only [liftSubNet]
    rw [OracleComp.interpret_map, Machine.runFrom_map, Functor.map_map]
    rfl
  let sH₀ : (reactiveRandHonestSim n cfg wRand κ Cset).State := PUnit.unit
  refine (congrArg (fun p => Equiv.prodAssoc _ _ _ <$>
      (reactiveRandHonestSim n cfg wRand κ Cset).runFrom (liftSubNet p) sH₀)
    ((StateT.run_map (fun r => Sum.inr (Sum.inr r))
      (M.handle (.inr (.inr (.inr (.outer nq))))) sM).trans (by rw [hM, Functor.map_map]))).trans ?_
  dsimp only [liftSubNet]
  rw [OracleComp.interpret_map, Machine.runFrom_map, Functor.map_map]
  rfl

end Cslib.Crypto.Protocols.UC
