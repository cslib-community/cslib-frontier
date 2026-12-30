/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.RandomizedOfDolevStrongBitOT
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.ComposeStepConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState.QueryBounds
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT
import CslibFrontier.Tactic.SuppCases

/-!
# External-Query Budgets for `reactiveRandSimOfDolevStrongBitOT`

Proves the per-activation external-query budget of `reactiveRandSimOfDolevStrongBitOT` (and of the
intermediate hybrid simulator mapping `reactiveRandProtocolOfDolevStrongBitOT` to
`reactiveRandProtocol`), subroutine-query collapse across all nested Dolev-Strong, commitment, and
bit-OT slots (used by `ReactiveSFE.TypedPushRandOfDolevStrongBitOT`), and the outer-query,
`n = 1` initial-state, and empty-corruption backdoor reductions consumed by its `Sharpness`
submodule (which proves pre-state sharpness of the budget across all non-full-corruption regimes).

## Model and scope

Original library infrastructure for the fixed-`n`, fixed-`t`, single-session, static-corruption,
pull-based simulator `reactiveRandSimOfDolevStrongBitOT` (all `n : ℕ` including `0`, all `t : ℕ`,
arbitrary `ReactiveSFEParams`, `wRand`, and transition-circuit families, no computational hardness
assumptions, and no corruption-threshold premise). Reuses
`ComposeStepConcrete.isCostBounded_comp_run`, `isCostBounded_liftSubNet_of_cost`,
`isCostBounded_foldlM_corrupt`, and
`AuthGMWSimWordState.QueryWeights.isCostBounded_authGMWSimWord`.

* **Subroutine-query collapse:** `authGMWBCRelay` and `AuthGMWBCRelay.relayOne` answer slot `0`
  (outer broadcast) locally and forward tail slots `j'.succ` to `authGMWSimWord`, which answers
  every `.sub` query with only private coins and local shadow state. Because `hetMultiHybridSim` and
  `singleSlotSim` keep `.sub` traffic inside `.sub`, `reactiveRandSimOfDolevStrongBitOT` emits `0`
  external queries on every nested subroutine activation without unfolding
  `DolevStrong.multiDSWordSim`, `multiHComSimWord`, or `hComMulWordSimOfBitOT`.
* **External-query budget:** `reactiveRandSimOfDolevStrongBitOTExtBound Cset` is `0` when
  `Cset = Finset.univ` (including `n = 0`), `3` when `n = 1` and `Cset = ∅` (from
  `AuthGMWBCRelay.relay1OpenReady`, two direct `AuthGMWBCRelay.peekSim` polls plus `startOpen`), `2`
  when `n ≥ 2` and `Cset = ∅`, and `max (Cset.card + 1) 3` for every nonempty proper `Cset`. It is
  independent of `t`, `κ`, `cfg`, `wRand`, and `C`. Unlike `maliciousGMWCircuitFamilySim`,
  `reactiveSFESim` handles corrupted `openTo`, `commitInput`, and `gate` locally without polling,
  and `simStartOpenWord` is pure on corrupted callers, so `AuthGMWBCRelay.relaySyncPeers` adds `0`
  external queries.
* **Total sampling-call bounds omitted:** `Machine.IsBounded` is not proved because
  `multiHComSimWord` (inside slot `1`) is not `@[expose]` and exports no public `IsBounded` lemma.

## Main definitions

In `Cslib.Crypto.Protocols.UC`:
* `reactiveRandSimOfDolevStrongBitOTExtBound`: per-activation external-query budget of
  `reactiveRandSimOfDolevStrongBitOT`.
* `reactiveRandOfDolevStrongBitOTOuterQ`: embedding of an outer `AuthGMWBCNetQ n` query into the
  routed real-network port of `reactiveRandProtocolOfDolevStrongBitOT`.

## Main results

In `Cslib.Crypto.Protocols.UC`:
* `isExtQueryBounded_reactiveRandOfDolevStrongBitOT_midSim`: external-query budget of the
  intermediate `hybridSim (reactiveSFESimOfDolevStrongBitOT …)` simulator for `Cset ≠ Finset.univ`.
* `isQueryBounded_reactiveRandSimOfDolevStrongBitOT_sub_zero`: zero external queries on every nested
  Dolev-Strong, commitment, multiplication, or bit-OT subroutine activation.
* `isExtQueryBounded_reactiveRandSimOfDolevStrongBitOT`: per-activation external-query budget
  `reactiveRandSimOfDolevStrongBitOTExtBound Cset` (all `n`, `t`, `Cset`).
* `reactiveRandOfDolevStrongBitOT_honest_handle_outer`,
  `reactiveRandOfDolevStrongBitOT_honest_init_one`,
  `reactiveRandOfDolevStrongBitOT_runFrom_back_empty`: outer-query forwarding, `n = 1` initial-state
  support, and empty-corruption one-backdoor-query interface reductions.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1–6.3: UC
  composition and simulation context.
* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3 (pp. 662–663): authenticated broadcast context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability AuthGMWSimWordState AuthGMWBCRelay
open AuthGMWSim (IdealNetSpec)

/-! ### External-query budget and subroutine-query collapse -/

/-- Per-activation external-query budget of `reactiveRandSimOfDolevStrongBitOT` for static
corruption set `Cset`: `0` under full corruption (including `n = 0`), `3` when `n = 1` and
`Cset = ∅`, `2` when `n ≥ 2` and `Cset = ∅`, and `max (Cset.card + 1) 3` under partial corruption.
Independent of `t`, `κ`, `cfg`, `wRand`, and `C`. -/
@[expose] def reactiveRandSimOfDolevStrongBitOTExtBound {n : ℕ} (Cset : Finset (Fin n)) : ℕ :=
  if Cset = Finset.univ then 0
  else if n = 1 then 3
  else if Cset = ∅ then 2
  else max (Cset.card + 1) 3

/-- Embed an outer `AuthGMWBCNetQ n` scheduling query into the routed real-network port of
`reactiveRandProtocolOfDolevStrongBitOT`. -/
@[expose] def reactiveRandOfDolevStrongBitOTOuterQ {n : ℕ} (nq : AuthGMWBCNetQ n) :
    RoutedNetQ n ReactiveSFEInput (ReactiveRandOfDolevStrongBitOTNetQ n) :=
  .inr (.inr (.inr (.inr (.inr (.outer nq)))))

private def bcOuterBound {n : ℕ} (Cset : Finset (Fin n)) : ℕ :=
  if n = 1 then 3 else if Cset = ∅ then 2 else max (Cset.card + 1) 3

private def reactiveWeights {n : ℕ} (Cset : Finset (Fin n)) : QueryWeights :=
  { coin := 0, vote := 0, partyQueryOpen := 1, backQuery := 1,
    deliverWire := Cset.card + 1, deliverOpen := 2, abort := 1 }

private def reactiveRealCost {n : ℕ} (Cset : Finset (Fin n)) : ReactiveSFERealQ n → ℕ
  | .inr (.inr q) => (reactiveWeights Cset).ideal q
  | _ => 0

private def hetBCOuterCost {n : ℕ} {SubQ : Fin (pairCount n + 2) → Type} (B : ℕ) :
    RoutedNetQ n (AuthGMWInput n) (HetMultiNetQ (pairCount n + 2) (AuthGMWBCNetQ n) SubQ) → ℕ
  | .inr (.outer _) => B
  | _ => 0

private abbrev ExtCB {ι : Type} {S : ι → Type} {α : Type} (c : ι → ℕ) (p : ProbOracleComp S α)
    (b : ℕ) : Prop := OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c) p b

private theorem mapQ {ι : Type} {S : ι → Type} {α : Type} (c : ι → ℕ) (q : ι) (f : S q → α) :
    ExtCB c (f <$> ProbOracleComp.query q) (c q) :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.isCostBounded_query c q)

private theorem reactiveReal_le {n : ℕ} (Cset : Finset (Fin n)) :
    ∀ q : AuthGMWRealQ n, (reactiveWeights Cset).real Cset q ≤ bcOuterBound Cset
  | .inl _ => Nat.zero_le _
  | .inr (.sub j _) =>
    by dsimp only [QueryWeights.real, reactiveWeights]
       cases j using Fin.cases <;> exact Nat.zero_le _
  | .inr (.outer nq) => by
    by_cases he : Cset = ∅
    · exact he ▸ by cases nq <;> simp only [QueryWeights.real, reactiveWeights, bcOuterBound,
        Finset.card_empty, Finset.notMem_empty, Nat.mul_zero, Nat.zero_add, ↓reduceIte,
        or_true] <;> split_ifs <;> omega
    · have hc : Cset.card ≤ n := by simpa using Finset.card_le_univ Cset
      cases nq <;> simp only [QueryWeights.real, reactiveWeights, bcOuterBound, he,
        ↓reduceIte, or_false, Nat.mul_zero, Nat.zero_add] <;> split_ifs <;> omega

private abbrev BCBounded {n : ℕ} {SubQ : Fin (pairCount n + 2) → Type} {R : Type}
    (Cset : Finset (Fin n)) (M : Machine (IdealNetSpec n) (netSpec (RoutedNetQ n (AuthGMWInput n)
      (HetMultiNetQ (pairCount n + 2) (AuthGMWBCNetQ n) SubQ)) R)) : Prop := ∀ q s,
  ExtCB (reactiveWeights Cset).ideal ((M.handle q).run s) (hetBCOuterCost (bcOuterBound Cset) q)

private theorem isCostBounded_bc_one (cap : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin 1)) :
    BCBounded Cset (compSim (peekSim (authGMWSimWord 1 cap)) (relayOne cap) κ Cset) := fun q s => by
  let pc : PeekQ → ℕ := Sum.elim (reactiveWeights Cset).ideal ((reactiveWeights Cset).real Cset)
  have hS cq : ExtCB pc (relay1SimCall cq) _ := mapQ pc (.inr (.inr cq)) _
  have hB bq : ExtCB pc (relay1BackCall bq) _ := mapQ pc (.inl (.inr bq)) _
  refine isCostBounded_comp_run (M := peekSim (authGMWSimWord 1 cap) κ Cset) (c₁ := pc) (fun
    | .inl iq, _ => mapQ _ iq _
    | .inr rq, sp => (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((reactiveWeights Cset).isCostBounded_authGMWSimWord cap κ Cset rq sp)) ?_ s.2
  rcases q with _ | (nq | ⟨_, _⟩) | ⟨j, sq⟩ <;> try exact .pure _ _
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (by
    dsimp only [relay1Outer, relay1OpenReady, hetBCOuterCost]
    repeat' first
      | with_reducible refine (OracleComp.isCostBounded_map_iff ..).mpr ?_ | split | exact .pure _ _
    · exact (hS _).bind_pure.mono (reactiveReal_le Cset (.inr (.outer nq)))
    · exact ((hB _).bind fun _ => (hB _).bind fun _ => (hS _).bind_pure).mono (by
        by_cases h0 : (0 : Fin 1) ∈ Cset <;>
          simp [pc, reactiveWeights, QueryWeights.ideal, QueryWeights.real, bcOuterBound, h0]))
  · exact Fin.cases (fun _ => .pure _ 0) (fun j' q' => (OracleComp.isCostBounded_map_iff ..).mpr
      ((hS (.sub j' q')).mono (by cases j' using Fin.cases <;> rfl))) j sq

private theorem isCostBounded_bc_relay {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n)) :
    BCBounded Cset (compSim (authGMWSimWord n cap) (authGMWBCRelay n cap) κ Cset) := fun q s => by
  have hC cq : ExtCB ((reactiveWeights Cset).real Cset) (relayCall cq) _ := mapQ _ (Sum.inr cq) _
  have hle nq := reactiveReal_le Cset (.inr (.outer nq))
  refine isCostBounded_comp_run (M := authGMWSimWord n cap κ Cset)
    ((reactiveWeights Cset).isCostBounded_authGMWSimWord cap κ Cset) ?_ s.2
  rcases q with _ | (nq | ⟨_, _⟩) | ⟨j, sq⟩ <;> try exact .pure _ _
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    dsimp only [relayOuter, relayPrivate, relayEstablish, hetBCOuterCost]
    repeat' first
      | with_reducible refine (OracleComp.isCostBounded_map_iff ..).mpr ?_ | split | exact .pure _ _
    · exact (hC _).bind_pure.mono (hle _)
    · exact ((hC _).bind fun _ => (hC _).bind_pure).mono (by
        simpa only [QueryWeights.real, reactiveWeights, ite_self, Nat.zero_add] using hle nq)
    · exact ((isCostBounded_foldlM_corrupt Cset 0 _ fun j hj => (hC _).bind_pure.mono
        (by simp [QueryWeights.real, hj])).bind fun _ => (hC _).bind_pure).mono
        (by simpa only [Nat.mul_zero, Nat.zero_add] using hle nq)
    · exact (hC _).mono (hle _)
    · exact ((hC _).bind fun _ => (OracleComp.isCostBounded_map_iff ..).mpr (hC _)).mono
        (by simpa only [QueryWeights.real, reactiveWeights, ite_self] using Nat.zero_le _)
    · exact ((hC _).bind fun _ => (hC _).bind_pure).mono (hle (.startOpen _ 0 ‹_›))
  · exact Fin.cases (fun _ => .pure _ 0) (fun j' q' => (OracleComp.isCostBounded_map_iff ..).mpr
      ((hC (.sub j' q')).mono (by cases j' using Fin.cases <;> rfl))) j sq

private theorem isCostBounded_authGMWWordSimOfDSBitOT {n : ℕ} (t : ℕ) (cap : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n)) : BCBounded Cset (authGMWWordSimOfDolevStrongBitOT n t cap κ Cset) :=
  fun q s => by
  have hBC : BCBounded Cset (authGMWSimWordOfBC n cap κ Cset) := match n, Cset with
    | 1, C₁ => isCostBounded_bc_one cap κ C₁
    | 0, C₀ | _ + 2, C₀ => isCostBounded_bc_relay cap κ C₀
  let B := bcOuterBound Cset
  have hSub {NQ : Fin (pairCount n + 2) → Type} {R α} j (sq : RoutedNetQ n _ (NQ j)) (f : R → α) :=
    mapQ (S := netSpec _ R) (hetBCOuterCost
      (SubQ := fun i => RoutedNetQ n (AuthGMWBCSubIn n i) (NQ i)) B)
      (Sum.inr (HetMultiNetQ.sub j sq)) f
  have hSlot q' s' : ExtCB (hetBCOuterCost B)
      (((authGMWWordSlotSimOfDolevStrong n t cap κ Cset).handle q').run s') (hetBCOuterCost B q') :=
    match q' with
    | .inl _ | .inr (.outer _) => mapQ _ _ _
    | .inr (.sub j sq) => Fin.cases (fun _ => (OracleComp.IsCostBounded.of_forall_cost_eq_zero
        (cost := fun _ => 0) (fun _ => rfl) _).interpret (Sum.rec (fun _ => .query (Sum.inl _))
          fun q₀ => hSub (NQ := AuthGMWBCSubBackQ n) 0 q₀ _))
        (fun e qₑ => hSub (NQ := AuthGMWBCSubBackQ n) e.succ qₑ _) j sq
  have hTail : ∀ q' s', ExtCB (hetBCOuterCost B)
      (((authGMWWordTailSimOfDolevStrongBitOT n t cap κ Cset).handle q').run s')
      (hetBCOuterCost B q') := by
    rw [authGMWWordTailSimOfDolevStrongBitOT, hetMultiHybridSim_eq_pkg]
    rintro (_ | _ | ⟨j, _⟩) s' <;> try exact
      (OracleComp.isCostBounded_run_lift_map s').mpr (ProbOracleComp.isCostBounded_query _ _)
    exact (OracleComp.IsCostBounded.of_forall_cost_eq_zero (cost := fun _ => 0) (fun _ => rfl)
      _).interpret (Sum.rec (fun _ => .query (Sum.inl _)) fun q₀ => hSub j q₀ _)
  exact isCostBounded_comp_run (M := authGMWWordSimOfDolevStrong n t cap κ Cset)
    (fun q' s' => isCostBounded_comp_run hBC (hSlot q' s'.1) s'.2) (hTail q s.1) s.2

private theorem isCostBounded_reactiveSFESim {n : ℕ} (cfg : ReactiveSFEParams)
    (C : ReactiveSFECircuitFamily n cfg) (κ : ℕ) (Cset : Finset (Fin n))
    (q : ReactiveSFERealQ n) (s : DenseAuthState n) :
    ProbOracleComp.IsQueryBounded
      (((reactiveSFESim n cfg C κ Cset).handle q).run s) (reactiveRealCost Cset q) := by
  have hpoll (r : ℕ) : ProbOracleComp.IsQueryBounded (reactiveSFEPollSubmitted n r) 1 :=
    (ProbOracleComp.IsQueryBounded.query _).bind_zero_right fun rep => by
      rcases rep with _ | (_ | _) <;> exact .pure _ 0
  rcases q with _ | ⟨⟩ | (⟨i, x⟩ | bq) <;> try exact .pure _ 0
  · dsimp only [reactiveSFESim, reactiveSFESimHandle, StateT.run]
    cases x with
    | queryOpen _ =>
      dsimp only [reactiveSFECorruptOpenReply, reactiveRealCost, reactiveWeights,
        QueryWeights.ideal]
      split_ifs <;> try exact .pure _ 1
      refine OracleComp.IsCostBounded.bind_pure ?_
      exact (ProbOracleComp.IsQueryBounded.query _).bind_zero_right fun rep => by
        rcases rep with (_ | (_ | _)) | _ <;> exact .pure _ 0
    | _ => split_ifs <;> exact .pure _ 0
  · dsimp only [reactiveSFESim, reactiveSFESimHandle, reactiveSFESimBack, StateT.run]
    cases bq with
    | abort =>
      dsimp only [reactiveSFEBackQWire?, reactiveRealCost, reactiveWeights, QueryWeights.ideal]
      split_ifs <;>
        first | exact .pure _ _ | exact (ProbOracleComp.IsQueryBounded.query _).bind_pure
    | deliverWire _ _ =>
      dsimp only [reactiveSFEBackQWire?, reactiveRealCost, reactiveWeights, QueryWeights.ideal]
      split_ifs <;> try exact .pure _ _
      refine ((hpoll _).bind (m := Cset.card) fun _ =>
        OracleComp.IsCostBounded.bind_pure ?_).mono (Nat.add_comm 1 _).le
      dsimp only [reactiveSFEDeliverWireSync, reactiveSFEFlushCorrupt]
      split_ifs
      · exact (isCostBounded_foldlM_corrupt Cset 1 _
          fun _ _ => (ProbOracleComp.IsQueryBounded.query _).bind_pure).mono (Nat.mul_one _).le
      · exact .pure _ _
    | deliverOpen _ _ =>
      dsimp only [reactiveSFEBackQWire?, reactiveRealCost, reactiveWeights, QueryWeights.ideal]
      split_ifs <;> try exact .pure _ _
      refine (hpoll _).bind (m := 1) fun _ => OracleComp.IsCostBounded.bind_pure ?_
      dsimp only [reactiveSFEDeliverOpenSync]
      split_ifs <;> try exact .pure _ 1
      all_goals exact (ProbOracleComp.IsQueryBounded.query _).bind_pure
    | queryWire _ _ | queryOpen _ _ =>
      dsimp only [reactiveSFEBackQWire?, reactiveRealCost, reactiveWeights, QueryWeights.ideal]
      split_ifs <;> first | exact .pure _ _ | exact (hpoll _).bind_zero_right fun _ => .pure _ 0

private theorem isExtQueryBounded_reactiveRandHonestSim (n : ℕ) (cfg : ReactiveSFEParams)
    (wRand : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n)) :
    (reactiveRandHonestSim n cfg wRand κ Cset).IsExtQueryBounded 1 := fun q s =>
  (OracleComp.isCostBounded_run_lift_map s).mpr
    (ProbOracleComp.isCostBounded_query (fun _ => 1)
      (reactiveRandSimQuery (cfg.wIn κ) (wRand κ) q))

/-- When `Cset ≠ Finset.univ`, the intermediate simulator
`hybridSim (reactiveSFESimOfDolevStrongBitOT …)` mapping `reactiveRandProtocolOfDolevStrongBitOT` to
`reactiveRandProtocol` makes at most `reactiveRandSimOfDolevStrongBitOTExtBound Cset` external
queries per activation (no threshold premise on `t`). -/
theorem isExtQueryBounded_reactiveRandOfDolevStrongBitOT_midSim {n : ℕ} (t : ℕ)
    (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand))
    (κ : ℕ) {Cset : Finset (Fin n)} (hC : Cset ≠ Finset.univ) :
    (hybridSim (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
      (NetQ := Unit) (NetR := Unit)
      (reactiveSFESimOfDolevStrongBitOT n t (reactiveRandDetCfg cfg wRand) C)
      κ Cset).IsExtQueryBounded (reactiveRandSimOfDolevStrongBitOTExtBound Cset) := by
  have h1 : 1 ≤ reactiveRandSimOfDolevStrongBitOTExtBound Cset := by
    simp only [reactiveRandSimOfDolevStrongBitOTExtBound, hC, ↓reduceIte]
    split_ifs <;> omega
  refine (hybridSim_isExtQueryBounded (tS := reactiveRandSimOfDolevStrongBitOTExtBound Cset)
    fun q s => ?_).mono (max_le le_rfl h1)
  refine isCostBounded_comp_run (M := reactiveSFESim n (reactiveRandDetCfg cfg wRand) C κ Cset)
    (isCostBounded_reactiveSFESim _ C κ Cset) ?_ s.2
  rcases q with p' | ⟨⟩ | aq
  · exact ((OracleComp.isCostBounded_run_lift_map s.1).mpr
      (ProbOracleComp.isCostBounded_query (reactiveRealCost Cset) (.inl p'))).mono (Nat.zero_le _)
  · exact ((OracleComp.isCostBounded_run_lift_map s.1).mpr
      (ProbOracleComp.isCostBounded_query (reactiveRealCost Cset) (.inr (.inl ())))).mono
      (Nat.zero_le _)
  · refine isCostBounded_liftSubNet_of_cost (fun _ => le_rfl)
      ((isCostBounded_authGMWWordSimOfDSBitOT t _ κ Cset aq s.1).bind_pure.mono ?_)
    rcases aq with _ | _ | _ <;>
      simp [hetBCOuterCost, bcOuterBound, reactiveRandSimOfDolevStrongBitOTExtBound, hC]

/-- **Subroutine-query collapse:** every nested subroutine activation of
`reactiveRandSimOfDolevStrongBitOT` (outer Dolev-Strong slot `0`, slot-`1`
`multiHComWordSimOfDolevStrongBitOT` including its inner Dolev-Strong slot, and every pairwise
`hComMulWordSimOfBitOT` / `fot Bool` slot `e + 2`) emits `0` external queries to
`fReactiveRandSFE`, for every `n`, `t`, `cfg`, `wRand`, `C`, `κ`, `Cset`, and simulator state. -/
theorem isQueryBounded_reactiveRandSimOfDolevStrongBitOT_sub_zero (n t : ℕ)
    (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand))
    (κ : ℕ) (Cset : Finset (Fin n)) (j : Fin (pairCount n + 2))
    (sq : RoutedNetQ n (AuthGMWBCSubIn n j) (AuthGMWOfDolevStrongBitOTSubBackQ n j))
    (s : (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C κ Cset).State) :
    ProbOracleComp.IsQueryBounded
      (((reactiveRandSimOfDolevStrongBitOT n t cfg wRand C κ Cset).handle
        (.inr (.inr (.inr (.inr (.inr (.sub j sq))))))).run s) 0 := by
  revert s
  by_cases hC : Cset = Finset.univ
  · have hS : reactiveRandSimOfDolevStrongBitOT n t cfg wRand C κ Cset =
        localSim (reactiveRandProtocolOfDolevStrongBitOT n t cfg wRand C) κ Cset := ite_eq_left hC
    rw [hS]
    exact fun _ => ProbOracleComp.IsQueryBounded.sample _
  · have hS : reactiveRandSimOfDolevStrongBitOT n t cfg wRand C κ Cset =
        compSim (reactiveRandHonestSim n cfg wRand)
          (hybridSim (reactiveSFESimOfDolevStrongBitOT n t (reactiveRandDetCfg cfg wRand) C))
          κ Cset := ite_eq_right hC
    rw [hS]
    rintro ⟨⟨sA, sD⟩, sH⟩
    have ha := isCostBounded_authGMWWordSimOfDSBitOT t
      (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C) κ Cset (.inr (.sub j sq)) sA
    have hg : ProbOracleComp.IsQueryBounded
        (((reactiveSFESimOfDolevStrongBitOT n t (reactiveRandDetCfg cfg wRand) C κ Cset).handle
          (.inr (.inr (.inr (.sub j sq))))).run (sA, sD)) 0 :=
      isCostBounded_comp_run (M := reactiveSFESim n (reactiveRandDetCfg cfg wRand) C κ Cset)
        (isCostBounded_reactiveSFESim _ C κ Cset)
        (isCostBounded_liftSubNet_of_cost (fun _ => le_rfl) ha.bind_pure) sD
    exact isCostBounded_comp_run (M := reactiveRandHonestSim n cfg wRand κ Cset)
      (isExtQueryBounded_reactiveRandHonestSim n cfg wRand κ Cset)
      (isExtQueryBounded_liftSubNet hg.bind_pure) sH

/-- Each activation of `reactiveRandSimOfDolevStrongBitOT` makes at most
`reactiveRandSimOfDolevStrongBitOTExtBound Cset` external queries, for every `n` (including `0`),
`t`, `cfg`, `wRand`, `C`, `κ`, and static corruption set `Cset` (no threshold premise). -/
theorem isExtQueryBounded_reactiveRandSimOfDolevStrongBitOT (n t : ℕ)
    (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand))
    (κ : ℕ) (Cset : Finset (Fin n)) :
    (reactiveRandSimOfDolevStrongBitOT n t cfg wRand C κ Cset).IsExtQueryBounded
      (reactiveRandSimOfDolevStrongBitOTExtBound Cset) := by
  dsimp only [reactiveRandSimOfDolevStrongBitOT, fullCorruptionSim]
  by_cases hC : Cset = Finset.univ
  · simp only [hC, ↓reduceIte, reactiveRandSimOfDolevStrongBitOTExtBound]
    exact fun _ _ => ProbOracleComp.IsQueryBounded.sample _
  · simp only [hC, ↓reduceIte]
    exact ((isExtQueryBounded_reactiveRandOfDolevStrongBitOT_midSim t cfg wRand C κ hC).comp
      (isExtQueryBounded_reactiveRandHonestSim n cfg wRand κ Cset)).mono (Nat.mul_one _).le

/-! ### Outer-query and empty-corruption backdoor reductions -/

/-- On `reactiveRandOfDolevStrongBitOTOuterQ nq`, the honest-branch simulator of
`reactiveRandSimOfDolevStrongBitOT` leaves both nested subroutine-simulator states (`sTail` and
`sSlot`) unchanged and runs `authGMWSimWordOfBC` directly through `reactiveSFESim` and
`reactiveRandHonestSim`. -/
theorem reactiveRandOfDolevStrongBitOT_honest_handle_outer {n : ℕ} (t : ℕ)
    (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand))
    (κ : ℕ) (Cset : Finset (Fin n)) (nq : AuthGMWBCNetQ n)
    (sTail : (authGMWWordTailSimOfDolevStrongBitOT n t
      (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C) κ Cset).State)
    (sSlot : (authGMWWordSlotSimOfDolevStrong n t
      (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C) κ Cset).State)
    (sBC : (authGMWSimWordOfBC n
      (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C) κ Cset).State)
    (sD : DenseAuthState n) :
    ((compSim (reactiveRandHonestSim n cfg wRand)
        (hybridSim (reactiveSFESimOfDolevStrongBitOT n t (reactiveRandDetCfg cfg wRand) C))
        κ Cset).handle (reactiveRandOfDolevStrongBitOTOuterQ nq)).run
        (((sTail, (sSlot, sBC)), sD), PUnit.unit) =
      (fun (((r, sBC'), sD'), sH') =>
        ((Sum.inr (Sum.inr (Sum.inr (Sum.inr (outerReply r)))) :
            RoutedNetR (SFEOutput (List Bool)) (ReactiveRandOfDolevStrongBitOTNetR n)),
          (((sTail, (sSlot, sBC')), sD'), sH'))) <$>
        (reactiveRandHonestSim n cfg wRand κ Cset).runFrom
          (liftSubNet (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
            (NetQ := Unit) (NetR := Unit)
            ((reactiveSFESim n (reactiveRandDetCfg cfg wRand) C κ Cset).runFrom
              (liftSubNet (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
                (NetQ := Unit) (NetR := Unit)
                (((authGMWSimWordOfBC n
                  (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C) κ Cset).handle
                  (.inr (.outer nq))).run sBC)) sD)) PUnit.unit := by
  let detCfg := reactiveRandDetCfg cfg wRand
  let cap := reactiveSFECap n detCfg C
  let DS := authGMWWordSimOfDolevStrong n t cap κ Cset
  let G := reactiveSFESim n detCfg C κ Cset
  let M := reactiveSFESimOfDolevStrongBitOT n t detCfg C κ Cset
  let mkDS (x : (authGMWSimWordOfBC n cap κ Cset).State) : DS.State := (sSlot, x)
  let mkA (x : (authGMWSimWordOfBC n cap κ Cset).State) :
      (authGMWWordSimOfDolevStrongBitOT n t cap κ Cset).State := (sTail, mkDS x)
  let mkM (x : (authGMWSimWordOfBC n cap κ Cset).State) (d : G.State) : M.State := (mkA x, d)
  let sD₀ : G.State := sD
  let sH₀ : (reactiveRandHonestSim n cfg wRand κ Cset).State := PUnit.unit
  have hT : ∀ st, ((authGMWWordTailSimOfDolevStrongBitOT n t cap κ Cset).handle
      (.inr (.outer nq))).run st =
      (fun r => (outerReply r, st)) <$> ProbOracleComp.query (.inr (.outer nq)) := by
    dsimp only [authGMWWordTailSimOfDolevStrongBitOT]
    rw [hetMultiHybridSim_eq_pkg]
    exact StateT.run_lift_map outerReply _
  have hS : ((authGMWWordSlotSimOfDolevStrong n t cap κ Cset).handle (.inr (.outer nq))).run sSlot =
      (fun r => (outerReply r, sSlot)) <$> ProbOracleComp.query (.inr (.outer nq)) := rfl
  have hDS : (DS.handle (.inr (.outer nq))).run (mkDS sBC) =
      (fun res => (outerReply res.1, mkDS res.2)) <$>
        ((authGMWSimWordOfBC n cap κ Cset).handle (.inr (.outer nq))).run sBC := by
    change Equiv.prodAssoc _ _ _ <$> (authGMWSimWordOfBC n cap κ Cset).runFrom
      (((authGMWWordSlotSimOfDolevStrong n t cap κ Cset).handle _).run sSlot) sBC = _
    rw [hS, Machine.runFrom_map, Machine.runFrom_query, Functor.map_map]
    rfl
  have hA : ((authGMWWordSimOfDolevStrongBitOT n t cap κ Cset).handle (.inr (.outer nq))).run
      (mkA sBC) = (fun res => (outerReply res.1, mkA res.2)) <$>
        ((authGMWSimWordOfBC n cap κ Cset).handle (.inr (.outer nq))).run sBC := by
    change Equiv.prodAssoc _ _ _ <$> DS.runFrom
      (((authGMWWordTailSimOfDolevStrongBitOT n t cap κ Cset).handle _).run sTail) (mkDS sBC) = _
    rw [hT sTail, Machine.runFrom_map, Machine.runFrom_query, hDS, Functor.map_map, Functor.map_map]
    refine congrArg (· <$> _) (funext fun ⟨r, _⟩ => ?_)
    rcases r with _ | (_ | _) <;> rfl
  let fM (p : (AuthGMWBCRealR n × (authGMWSimWordOfBC n cap κ Cset).State) × G.State) :
      RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n) × M.State :=
    Function.uncurry (fun rs sD' => (Sum.inr (Sum.inr (outerReply rs.1)), mkM rs.2 sD')) p
  have hM : (M.handle (.inr (.inr (.inr (.outer nq))))).run (mkM sBC sD₀) =
      fM <$> G.runFrom (liftSubNet (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit)
          (((authGMWSimWordOfBC n cap κ Cset).handle (.inr (.outer nq))).run sBC)) sD₀ := by
    change Equiv.prodAssoc _ _ _ <$> G.runFrom (liftSubNet (((fun r => Sum.inr (Sum.inr r)) <$>
      (authGMWWordSimOfDolevStrongBitOT n t cap κ Cset).handle (.inr (.outer nq))).run
        (mkA sBC))) sD₀ = _
    rw [StateT.run_map, hA]
    simp only [liftSubNet, Functor.map_map, OracleComp.interpret_map, Machine.runFrom_map]
    rfl
  change Equiv.prodAssoc _ _ _ <$> (reactiveRandHonestSim n cfg wRand κ Cset).runFrom
    (liftSubNet (((fun r => Sum.inr (Sum.inr r)) <$>
      M.handle (.inr (.inr (.inr (.outer nq))))).run (mkM sBC sD₀))) sH₀ = _
  rw [StateT.run_map, hM]
  simp only [liftSubNet, Functor.map_map, OracleComp.interpret_map, Machine.runFrom_map]
  rfl

/-- Support characterization of the `n = 1`, `Cset = ∅` honest-branch simulator initial state:
the `authGMWSimWordOfBC`, `reactiveSFESim`, and `reactiveRandHonestSim` components are fixed to
their deterministic initial states, leaving only the two subroutine-slot states. -/
theorem reactiveRandOfDolevStrongBitOT_honest_init_one (t : ℕ) (cfg : ReactiveSFEParams)
    (wRand : ℕ → ℕ) (C : ReactiveSFECircuitFamily 1 (reactiveRandDetCfg cfg wRand)) (κ : ℕ)
    {sA : (compSim (reactiveRandHonestSim 1 cfg wRand) (hybridSim
      (reactiveSFESimOfDolevStrongBitOT 1 t (reactiveRandDetCfg cfg wRand) C)) κ ∅).State}
    (hsA : sA ∈ (compSim (reactiveRandHonestSim 1 cfg wRand) (hybridSim
      (reactiveSFESimOfDolevStrongBitOT 1 t (reactiveRandDetCfg cfg wRand) C))
        κ ∅).init.eval.support) :
    let cap := reactiveSFECap 1 (reactiveRandDetCfg cfg wRand) C
    let sR₀ : Relay1State :=
      { base := { bc := MultiBCState.init (authGMWBCCap 1 cap κ) (multiBCBitMsgCap κ) ∅ } }
    ∃ (sTail : (authGMWWordTailSimOfDolevStrongBitOT 1 t cap κ ∅).State)
      (sSlot : (authGMWWordSlotSimOfDolevStrong 1 t cap κ ∅).State),
      sA = (((sTail, (sSlot, (sR₀, AuthGMWSimWordState.init 1 κ (cap κ) ∅))),
        DenseAuthState.empty (cap κ) false), PUnit.unit) := by
  intro cap sR₀
  simp only [compSim, Machine.comp, hybridSim, hybridSimMachine,
    reactiveSFESimOfDolevStrongBitOT, reactiveSFESim, authGMWWordSimOfDolevStrongBitOT,
    authGMWWordSimOfDolevStrong, reactiveRandHonestSim, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.pure_bind, PMF.bind_bind, Finset.not_nonempty_empty, decide_false] at hsA
  supp_cases hsA with ⟨sBC, hsBC, sSlot, _, sTail, _, hsA⟩
  let sBC₀ : (authGMWSimWordOfBC 1 (reactiveSFECap 1 (reactiveRandDetCfg cfg wRand) C) κ ∅).State :=
    (sR₀, AuthGMWSimWordState.init 1 κ (cap κ) ∅)
  have hBC : (authGMWSimWordOfBC 1 (reactiveSFECap 1 (reactiveRandDetCfg cfg wRand) C)
      κ ∅).init.eval = PMF.pure sBC₀ := ProbComp.eval_pure sBC₀
  rw [hBC, PMF.mem_support_pure_iff] at hsBC
  subst hsBC
  exact ⟨sTail, sSlot, hsA⟩

/-- One-backdoor-query reduction at `Cset = ∅` (`n ≥ 1`): running an in-bounds wire backdoor query
`bq` (`reactiveSFEBackQWire? bq = some w`, `w < M`) through `reactiveSFESim` and
`reactiveRandHonestSim` polls round `w / stride`, synchronizes row `w`, runs
`DenseAuthState.stepBackdoor`, sends `.deliver (w / stride) p` iff `bq = .deliverOpen _ p` finishes
opening `p`'s round wires, and resumes `k (.inr res.1)`. -/
theorem reactiveRandOfDolevStrongBitOT_runFrom_back_empty {n : ℕ} {α : Type}
    {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ}
    {C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)}
    {κ w : ℕ} (hneU : (∅ : Finset (Fin n)) ≠ Finset.univ) {bq : AuthGMWBackQ n}
    (hwq : reactiveSFEBackQWire? bq = some w)
    (hw : w < reactiveSFECap n (reactiveRandDetCfg cfg wRand) C κ)
    (k : RoutedNetR AuthGMWOutput (AuthGMWBackR n) → ProbOracleComp (IdealNetSpec n) α)
    (sD : DenseAuthState n) :
    let detCfg := reactiveRandDetCfg cfg wRand
    let M := reactiveSFECap n detCfg C κ
    let wS := cfg.wState κ
    let wI := cfg.wIn κ + wRand κ
    let code := (C κ).code
    let r := w / gmwCodeCap 1 (wS + n * wI) code
    let run (p : ProbOracleComp (IdealNetSpec n) α) (s : DenseAuthState n) :=
      (reactiveRandHonestSim n cfg wRand κ ∅).runFrom
        (liftSubNet (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit)
          ((reactiveSFESim n detCfg C κ ∅).runFrom
            (liftSubNet (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
              (NetQ := Unit) (NetR := Unit) p) s)) PUnit.unit
    run (queryNet (.inr bq) >>= k) sD =
      queryNet (.inr (.query r)) >>= fun r₁ =>
        let sub := match r₁ with | .inr (.status st) => st.submitted | _ => fun _ => false
        let s₁ := reactiveSFESyncWire M wS wI code ∅ sub r w (sD.normalizeCap M)
        let res := s₁.stepBackdoor M bq
        let del? : Option (Fin n) := match bq with
          | .deliverOpen _ p =>
            if (res.2.opened.getD w (fun _ => false) p && !s₁.opened.getD w (fun _ => false) p) &&
                (reactiveSFERoundOpenWires n wS wI code r p).all
                  (fun u => res.2.opened.toArray.getD u (fun _ => false) p)
            then some p else none
          | _ => none
        match del? with
        | none => run (k (.inr res.1)) res.2
        | some p => queryNet (.inr (.deliver r p)) >>= fun _ => run (k (.inr res.1)) res.2 := by
  intro detCfg M wS wI code r run
  let rH {β} (p : ProbOracleComp (netSpec (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n)) β) :=
    (reactiveRandHonestSim n cfg wRand κ ∅).runFrom
      (liftSubNet (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
        (NetQ := Unit) (NetR := Unit) p) PUnit.unit
  let rG (p : ProbOracleComp (IdealNetSpec n) α) (s : DenseAuthState n) :=
    (reactiveSFESim n detCfg C κ ∅).runFrom
      (liftSubNet (In := ReactiveSFEInput) (Out := SFEOutput (List Bool))
        (NetQ := Unit) (NetR := Unit) p) s
  have hH {β} (q : ReactiveSFEIdealQ n) (g : ReactiveSFEIdealR n → ProbOracleComp _ β) :
      rH (queryNet q >>= g) = queryNet (reactiveRandSimQuery (cfg.wIn κ) (wRand κ) (.inr (.inr q)))
        >>= fun rep => rH (g (subReply (reactiveRandSimReply (.inr (.inr q)) rep))) := by
    simp only [rH, liftSubNet, queryNet, ProbOracleComp.query, OracleComp.interpret_bind,
      OracleComp.interpret_query, bind_map_left]
    rfl
  have hfl (l : List (Fin n)) : l.foldlM (m := ProbOracleComp (netSpec
      (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n))) (fun _ _ => pure ()) () = pure () := by
    induction l with | nil => rfl | cons _ _ ih => simpa only [List.foldlM_cons, pure_bind] using ih
  have hq : rG (queryNet (.inr bq) >>= k) sD =
      ((reactiveSFESim n detCfg C κ ∅).handle (.inr (.inr (.inr bq)))).run sD >>=
        fun p => rG (k (subReply p.1)) p.2 := by
    simp only [rG, liftSubNet, queryNet, ProbOracleComp.query, OracleComp.interpret_bind,
      OracleComp.interpret_query, bind_map_left]
    rfl
  let subOf (x : ReactiveSFEIdealR n) : Fin n → Bool :=
    match x with | .inr (.status st) => st.submitted | _ => fun _ => false
  have hG1 : ((reactiveSFESim n detCfg C κ ∅).handle (.inr (.inr (.inr bq)))).run sD =
      queryNet (.inr (.query r)) >>= fun r₁ =>
        reactiveSFESimBackPost M wS wI code ∅ bq w (sD.normalizeCap M) (subOf r₁) := by
    dsimp only [reactiveSFESim, reactiveSFESimHandle, reactiveSFESimBack, StateT.run,
      reactiveSFEPollSubmitted]
    rw [ite_eq_right hneU, hwq]
    dsimp only
    rw [ite_eq_left hw, bind_assoc]
    exact congrArg _ (funext fun r₁ => by rcases r₁ with _ | (_ | _) <;> rfl)
  have hG0 : rG (queryNet (.inr bq) >>= k) sD = queryNet (.inr (.query r)) >>= fun r₁ =>
      reactiveSFESimBackPost M wS wI code ∅ bq w (sD.normalizeCap M) (subOf r₁) >>=
        fun p => rG (k (subReply p.1)) p.2 :=
    hq.trans ((congrArg (· >>= fun p => rG (k (subReply p.1)) p.2) hG1).trans (bind_assoc _ _ _))
  change rH (rG _ sD) = _
  rw [hG0, hH]
  refine congrArg _ (funext fun r₁ => ?_)
  rcases r₁ with _ | (_ | _) <;> dsimp only [reactiveRandSimReply, subReply, subOf]
  all_goals cases bq with
    | deliverWire _ _ =>
      dsimp only [reactiveSFESimBackPost, reactiveSFEDeliverWireSync, reactiveSFEFlushCorrupt]
      simp only [Finset.notMem_empty, ↓reduceIte, hfl, ite_self, pure_bind]
      rfl
    | deliverOpen _ p =>
      dsimp only [reactiveSFESimBackPost, reactiveSFEDeliverOpenSync, r]
      simp only [Finset.notMem_empty, ↓reduceIte, Bool.and_eq_true, ite_and]
      split_ifs
      · simp only [bind_assoc, pure_bind]
        exact hH (.inr (.deliver r p)) _
      all_goals rw [pure_bind]
      all_goals rfl
    | _ => rfl

end Cslib.Crypto.Protocols.UC

end
