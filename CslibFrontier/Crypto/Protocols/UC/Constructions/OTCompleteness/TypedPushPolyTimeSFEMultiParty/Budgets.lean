/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.HandlerBounds
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWCircuitFamilyOfBC
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWCircuitFamilyOfHCom2
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWCircuitFamilyOfHCom2OT
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.ComposeStepConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState.QueryBounds
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.Budgets
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT

/-!
# Query and Call Budgets for Multi-Party Polytime SFE Constructions

Proves per-activation external-query budgets and subroutine-query collapse for the three `n`-party
uniform circuit-family malicious GMW simulators underlying
`CslibFrontier/Crypto/Protocols/UC/Constructions/OTCompleteness/PolyTimeSFEMultiParty.lean`
(`maliciousGMWCircuitFamilySimOfBC`, `maliciousGMWCircuitFamilySimOfHCom2`, and
`maliciousGMWCircuitFamilySimOfHCom2OT`), plus total-call `Machine.IsBounded` budgets for the
explicit-broadcast protocol and simulator. Single-party (`n = 1, Cset = ∅`) pre-state sharpness,
fuel-timeout separations, and single-party ideal honest completion live in
`TypedPushPolyTimeSFEMultiParty.Witnesses`; the `UC.TypedPush` security transfers live in
`TypedPushPolyTimeSFEMultiParty`.

## Model and scope

Every result is original library infrastructure for the fixed-`n`, single-session,
static-corruption, pull-based machines (all `n : ℕ`, including `0`, arbitrary widths and circuit
families, no computational hardness assumptions).

* **Subroutine-query collapse:** `authGMWSimWord` answers every `.sub j sq` query using only
  private coins and local shadow state, `authGMWBCRelay` and `AuthGMWBCRelay.relayOne` answer slot
  `0` (`fMultiBCWord`) locally and forward tail slots to `.sub`, and `singleSlotSim` /
  `hetMultiHybridSim` keep `.sub` traffic inside `.sub`. Thus all three simulators emit `0` external
  queries on every subroutine activation, without unfolding `multiHComSimWord` or lower simulators.
* **External-query budgets:** `maliciousGMWPolyTimeSimExtBound Cset` (for `OfHCom2` and `OfHCom2OT`)
  equals `0` at `Cset = Finset.univ` (including `n = 0`), `2` at `Cset = ∅` for `n ≥ 1`, and
  `2 * Cset.card + 4` for every nonempty proper `Cset`. `maliciousGMWOfBCSimExtBound Cset` agrees
  everywhere except at `n = 1, Cset = ∅`, where it equals `3` because
  `AuthGMWBCRelay.relay1OpenReady` reads `queryWire` and `queryOpen` via `AuthGMWBCRelay.peekSim`
  before forwarding `startOpen`. Both bounds are independent of `κ`, widths, and the circuit family.
  The `0` branch at `Cset = Finset.univ` is trivially exact, and pre-state sharpness at
  `n = 1, Cset = ∅` (`3` for `OfBC`, `2` for `OfHCom2` and `OfHCom2OT`) is proved in
  `TypedPushPolyTimeSFEMultiParty.Witnesses`; for `n ≥ 2`, the nonzero branches (`2` at `∅` and
  `2 * Cset.card + 4` for nonempty proper `Cset`) are sufficient and not proved tight here.
* **Total-call (`Machine.IsBounded`) budgets:** `maliciousGMWCircuitFamilyProtocolOfBC` is bounded
  by `authGMWBCProtocolBudget n` (sufficient, not claimed minimal; party-port calls of
  `authGMWHybridWordOfBC` are pure, so the outer hybrid's command list adds no coin draws) and
  `maliciousGMWCircuitFamilySimOfBC` is bounded by `maliciousGMWOfBCSimCallBound Cset` (at
  `Cset = Finset.univ` and `n ≥ 2`, the `1` covers one `unifBool` draw in
  `AuthGMWSimWordState.simPairBackdoorWord` on off-image states). Total-call
  `Machine.IsBounded` bounds for `OfHCom2` and `OfHCom2OT` are omitted because `multiHComSimWord` is
  not `@[expose]` and exports no public `IsBounded` lemma.

## Main definitions

In `Cslib.Crypto.Protocols.UC`:

* `maliciousGMWPolyTimeSimExtBound`, `maliciousGMWOfBCSimExtBound`, `maliciousGMWOfBCSimCallBound`:
  per-activation external-query and explicit-broadcast total-call budgets.
* `maliciousGMWOfBCOuterQ`, `maliciousGMWOfHCom2OuterQ`, `maliciousGMWOfHCom2OTOuterQ`: embeddings
  of outer scheduling queries into the three routed real-network ports.

## Main results

In `Cslib.Crypto.Protocols.UC`:

* `isExtQueryBounded_polyTimeSFEMultiParty_composeSim_univ`,
  `isExtQueryBounded_maliciousGMWCircuitFamilySimOfBC`,
  `isBounded_maliciousGMWCircuitFamilySimOfBC`,
  `isBounded_maliciousGMWCircuitFamilyProtocolOfBC`,
  `isExtQueryBounded_maliciousGMWCircuitFamilySimOfHCom2`,
  `isExtQueryBounded_maliciousGMWCircuitFamilySimOfHCom2OT`: per-activation external-query and
  explicit-broadcast total-call budgets.
* `isQueryBounded_maliciousGMWCircuitFamilySimOfBC_sub_zero`,
  `isQueryBounded_maliciousGMWCircuitFamilySimOfHCom2_sub_zero`,
  `isQueryBounded_maliciousGMWCircuitFamilySimOfHCom2OT_sub_zero`: subroutine-query collapse.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1: UC composition
  and simulation, as context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability AuthGMWSimWordState AuthGMWBCRelay

/-! ### Budget definitions and outer-query embeddings -/

/-- Per-activation external-query budget of `maliciousGMWCircuitFamilySimOfHCom2` and
`maliciousGMWCircuitFamilySimOfHCom2OT`: `0` under full corruption (including `n = 0`), `2` when
`Cset = ∅` and `n ≥ 1`, and `2 * Cset.card + 4` under partial corruption (proved sharp over
arbitrary pre-states at `n = 1, Cset = ∅`; sufficient and not proved tight here for `n ≥ 2`). -/
@[expose] def maliciousGMWPolyTimeSimExtBound {n : ℕ} (Cset : Finset (Fin n)) : ℕ :=
  if Cset = Finset.univ then 0 else if Cset = ∅ then 2 else 2 * Cset.card + 4

/-- Per-activation external-query budget of `maliciousGMWCircuitFamilySimOfBC`: agrees with
`maliciousGMWPolyTimeSimExtBound` except at `n = 1, Cset = ∅`, where it is `3` (sharp over arbitrary
pre-states) due to `AuthGMWBCRelay.relay1OpenReady`'s two `peekSim` backdoor polls before
`startOpen`. For `n ≥ 2`, the nonzero branches are sufficient and not proved tight here. -/
@[expose] def maliciousGMWOfBCSimExtBound {n : ℕ} (Cset : Finset (Fin n)) : ℕ :=
  if Cset = Finset.univ then 0 else if n = 1 then 3 else if Cset = ∅ then 2 else 2 * Cset.card + 4

/-- Sufficient per-activation total-call budget (external queries plus private coin draws) of
`maliciousGMWCircuitFamilySimOfBC` over arbitrary states. At `Cset = Finset.univ` and `n ≥ 2`, the
`1` covers one `unifBool` draw in `AuthGMWSimWordState.simPairBackdoorWord` on off-image states. -/
@[expose] def maliciousGMWOfBCSimCallBound {n : ℕ} (Cset : Finset (Fin n)) : ℕ :=
  max (maliciousGMWOfBCSimExtBound Cset) (if 2 ≤ n then 1 else 0)

/-- Embed an outer `AuthGMWBCNetQ n` query into the routed real-network port of
`maliciousGMWCircuitFamilyProtocolOfBC`. -/
@[expose] def maliciousGMWOfBCOuterQ {n : ℕ} (nq : AuthGMWBCNetQ n) :
    RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWBCRealQ n) :=
  .inr (.inr (.inr (.outer nq)))

/-- Embed an outer `AuthGMWNetQ n` query into the routed real-network port of
`maliciousGMWCircuitFamilyProtocolOfHCom2`. -/
@[expose] def maliciousGMWOfHCom2OuterQ {n : ℕ} (nq : AuthGMWNetQ n) :
    RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfHCom2RealQ n) :=
  .inr (.inr (.inr (.outer nq)))

/-- Embed an outer `AuthGMWNetQ n` query into the routed real-network port of
`maliciousGMWCircuitFamilyProtocolOfHCom2OT`. -/
@[expose] def maliciousGMWOfHCom2OTOuterQ {n : ℕ} (nq : AuthGMWNetQ n) :
    RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfHCom2OTRealQ n) :=
  .inr (.inr (.inr (.outer nq)))

/-! ### Weighted cost helpers and simulator bounds -/

private abbrev coinCost {ι : Type} (coin : ℕ) (w : ι → ℕ) : ℕ ⊕ ι → ℕ :=
  Sum.elim (fun _ => coin) w

private def gmwWeights {n : ℕ} (coin : ℕ) (Cset : Finset (Fin n)) : QueryWeights where
  coin := coin
  vote := 1
  partyQueryOpen := 2
  backQuery := 1
  deliverWire := 1
  deliverOpen := Cset.card + 2
  abort := 2

private theorem gmwWeights_ideal_eq {n : ℕ} (coin : ℕ) (Cset : Finset (Fin n)) :
    (gmwWeights coin Cset).ideal = authGMWIdealCost Cset := by
  funext q
  rcases q with ⟨_, x⟩ | bq
  · cases x <;> rfl
  · cases bq <;> rfl

private def bcCap {n : ℕ} (coin : ℕ) (Cset : Finset (Fin n)) : ℕ :=
  max (maliciousGMWOfBCSimExtBound Cset) (if 2 ≤ n then coin else 0)

private def bcRealCost {n : ℕ} (coin : ℕ) (Cset : Finset (Fin n)) : AuthGMWBCRealQ n → ℕ
  | .inl _ => 0
  | .inr (.outer _) => bcCap coin Cset
  | .inr (.sub j _) => Fin.cases 0 (Fin.cases 0 fun _ => coin) j

private def hetOuterCost {n : ℕ} {SubQ : Fin (pairCount n + 1) → Type} (B : ℕ) :
    RoutedNetQ n (AuthGMWInput n) (HetMultiNetQ (pairCount n + 1) (AuthGMWNetQ n) SubQ) → ℕ
  | .inr (.outer _) => B
  | _ => 0

private abbrev AuthGMWSubRQ (n : ℕ) (NQ : Fin (pairCount n + 1) → Type) :
    Fin (pairCount n + 1) → Type :=
  fun i => RoutedNetQ n (AuthGMWSubIn n i) (NQ i)

private theorem gmwWeights_real_outer_le {n coin : ℕ} (hcoin : coin ≤ 1)
    (Cset : Finset (Fin n)) (nq : AuthGMWNetQ n) :
    (gmwWeights coin Cset).real Cset (.inr (.outer nq)) ≤ maliciousGMWPolyTimeSimExtBound Cset := by
  by_cases hU : Cset = Finset.univ
  · subst hU
    cases nq <;> simp [QueryWeights.real, maliciousGMWPolyTimeSimExtBound]
  · have hB : 2 * Cset.card + 2 ≤ maliciousGMWPolyTimeSimExtBound Cset := by
      simp only [maliciousGMWPolyTimeSimExtBound, hU, ↓reduceIte]
      by_cases hE : Cset = ∅ <;> simp [hE]
    cases nq <;> dsimp only [QueryWeights.real, gmwWeights] <;> (try split_ifs) <;> try omega
    simp only [maliciousGMWPolyTimeSimExtBound, hU, Finset.ne_empty_of_mem ‹_ ∈ Cset›,
      ↓reduceIte]
    omega

private theorem cost_authGMWSimWordOfBC_ne_one {n : ℕ} (hn : n ≠ 1) {coin : ℕ} (hcoin : coin ≤ 1)
    (cap : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n)) (q : AuthGMWBCRealQ n)
    (s : AuthGMWBCRelayState n × AuthGMWSimWordState n) :
    (((compSim (authGMWSimWord n cap) (authGMWBCRelay n cap) κ Cset).handle q).run s).IsCostBounded
      (coinCost coin (authGMWIdealCost Cset)) (bcRealCost coin Cset q) := by
  let wt := gmwWeights coin Cset
  have hcall (cq : AuthGMWCompNetQ n) :
      (relayCall cq).IsCostBounded (coinCost coin (wt.real Cset)) (wt.real Cset (.inr cq)) :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr cq)))
  have hleB (nq : AuthGMWNetQ n) : wt.real Cset (.inr (.outer nq)) ≤ bcCap coin Cset :=
    (gmwWeights_real_outer_le hcoin Cset nq).trans <| le_trans
      (by simp [maliciousGMWPolyTimeSimExtBound, maliciousGMWOfBCSimExtBound, hn]) (le_max_left _ _)
  have h2 {i : Fin n} (hi : i ∉ Cset) : 2 ≤ bcCap coin Cset := le_trans (by
    have hU : Cset ≠ Finset.univ := fun hu => hi (hu ▸ Finset.mem_univ i)
    simp only [maliciousGMWOfBCSimExtBound, hU, hn, ↓reduceIte]
    split_ifs <;> omega) (le_max_left _ _)
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr (Machine.isCostBounded_runFrom
    (M := authGMWSimWord n cap κ Cset) (cJ := wt.real Cset)
    (gmwWeights_ideal_eq coin Cset ▸ wt.isCostBounded_authGMWSimWord cap κ Cset) ?_ s.2)
  rcases q with _ | (nq | ⟨_, _⟩) | ⟨j, sq⟩ <;> try exact .pure _ _
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    dsimp only [relayOuter, bcRealCost]
    cases nq.bcKey with
    | none =>
      dsimp only [relayPrivate]
      cases hpr : privateRead? nq with
      | none => exact (hcall (.outer nq)).bind_pure.mono (hleB nq)
      | some v =>
        rcases v with sk | ⟨_, w, r⟩ <;> dsimp only <;> split_ifs with hg <;> try exact .pure _ _
        · split <;> try exact .pure _ _
          cases nq <;> cases hpr
          refine ((hcall _).bind fun _ => (hcall _).bind_pure).mono ?_
          have := h2 hg
          dsimp only [QueryWeights.real, wt, gmwWeights]
          split_ifs <;> omega
        · exact ((isCostBounded_foldlM_corrupt Cset 0 _ fun j hj =>
            (hcall (.outer (.startOpen j w r))).bind_pure.mono
              (by simp [QueryWeights.real, hj])).bind fun _ =>
            (hcall (.outer nq)).bind_pure).mono (by simpa using hleB nq)
    | some key =>
      dsimp only
      split_ifs with hg <;> try exact .pure _ _
      refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      have := h2 hg.1
      dsimp only [relayEstablish]
      cases (s.1.view key.sender).get key <;> dsimp only <;> try exact .pure _ _
      split_ifs <;> try exact .pure _ _
      cases key with
      | syncChallenge _ =>
        exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hcall _)).mono (hleB _)
      | syncResponse _ =>
        refine ((hcall _).bind fun _ =>
          (OracleComp.isCostBounded_map_iff _ _ _).mpr (hcall _)).mono ?_
        dsimp only [QueryWeights.real, wt, gmwWeights]
        split_ifs <;> omega
      | openReady i _ r =>
        dsimp only
        cases openProbe? i r <;> dsimp only <;> try exact .pure _ _
        refine ((hcall _).bind fun _ => (hcall _).bind_pure).mono ?_
        dsimp only [QueryWeights.real, wt, gmwWeights, Fin.cases_succ]
        split_ifs <;> omega
  · exact Fin.cases (fun _ => .pure _ 0)
      (fun j' q' => (OracleComp.isCostBounded_map_iff _ _ _).mpr (hcall (.sub j' q'))) j sq

private theorem cost_authGMWSimWordOfBC_one {coin : ℕ} (hcoin : coin ≤ 1)
    (cap : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin 1)) (q : AuthGMWBCRealQ 1)
    (s : Relay1State × AuthGMWSimWordState 1) :
    (((authGMWSimWordOfBC 1 cap κ Cset).handle q).run s).IsCostBounded
      (coinCost coin (authGMWIdealCost Cset)) (bcRealCost coin Cset q) := by
  let wt := gmwWeights coin Cset
  let cP : PeekQ → ℕ := Sum.elim (authGMWIdealCost Cset) (wt.real Cset)
  have hpeek : ∀ pq sp, (((peekSim (authGMWSimWord 1 cap) κ Cset).handle pq).run sp).IsCostBounded
      (coinCost coin (authGMWIdealCost Cset)) (cP pq) := by
    rintro (iq | rq) sp
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query (Sum.inr iq))
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (by
        rw [← gmwWeights_ideal_eq coin Cset]
        exact wt.isCostBounded_authGMWSimWord cap κ Cset rq sp)
  have hsim (cq : AuthGMWCompNetQ 1) :
      (relay1SimCall cq).IsCostBounded (coinCost coin cP) (wt.real Cset (.inr cq)) :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr (Sum.inr cq))))
  have hback (bq : AuthGMWBackQ 1) :
      (relay1BackCall bq).IsCostBounded (coinCost coin cP) (authGMWIdealCost Cset (.inr bq)) :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (Sum.inr (Sum.inl (Sum.inr bq))))
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (Machine.isCostBounded_runFrom (M := peekSim (authGMWSimWord 1 cap) κ Cset)
      (cJ := cP) hpeek ?_ s.2)
  rcases q with _ | (nq | ⟨_, _⟩) | ⟨j, sq⟩
  · exact .pure _ 0
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    dsimp only [relay1Outer, bcRealCost]
    cases nq.bcKey with
    | none =>
      cases privateRead? nq <;> try exact .pure _ _
      refine (hsim (.outer nq)).bind_pure.mono ((gmwWeights_real_outer_le hcoin Cset nq).trans
        (le_trans ?_ (le_max_left _ _)))
      exact (by decide : ∀ S : Finset (Fin 1),
        maliciousGMWPolyTimeSimExtBound S ≤ maliciousGMWOfBCSimExtBound S) Cset
    | some key =>
      dsimp only
      split_ifs with hg <;> try exact .pure _ _
      cases key with
      | syncChallenge _ | syncResponse _ => exact .pure _ _
      | openReady _ w _ =>
        refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
        dsimp only [relay1OpenReady]
        cases (s.1.base.view 0).get (.openReady 0 w 0) <;> try exact .pure _ _
        have hU : Cset ≠ Finset.univ := fun hu => hg.1 (hu ▸ Finset.mem_univ _)
        refine ((hback _).bind fun _ => (hback _).bind fun _ => (hsim _).bind_pure).mono ?_
        simp only [authGMWIdealCost, QueryWeights.real, wt, gmwWeights, bcCap,
          maliciousGMWOfBCSimExtBound, hU, ↓reduceIte]
        split_ifs <;> omega
  · exact .pure _ _
  · exact Fin.cases (fun _ => .pure _ 0)
      (fun j' q' => (OracleComp.isCostBounded_map_iff _ _ _).mpr (hsim (.sub j' q'))) j sq

private theorem cost_hetSub_map {n : ℕ} {NQ : Fin (pairCount n + 1) → Type} {R α : Type}
    (B : ℕ) (j : Fin (pairCount n + 1)) (q : AuthGMWSubRQ n NQ j) (f : R → α) :
    (f <$> ProbOracleComp.query (spec := netSpec _ R) (Sum.inr (.sub j q))).IsCostBounded
      (coinCost 0 (hetOuterCost (SubQ := AuthGMWSubRQ n NQ) B)) 0 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.isCostBounded_query (hetOuterCost (SubQ := AuthGMWSubRQ n NQ) B)
      (Sum.inr (.sub j q)))

private theorem cost_authGMWWordSimOfHCom2 {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n))
    (B : ℕ) (q : AuthGMWOfHCom2RealQ n) (s : (authGMWWordSimOfHCom2 n cap κ Cset).State) :
    (((authGMWWordSimOfHCom2 n cap κ Cset).handle q).run s).IsCostBounded
      (coinCost 0 (hetOuterCost B)) (hetOuterCost B q) := by
  rcases q with p | nq | ⟨j, sq⟩
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.isCostBounded_query (hetOuterCost B) (Sum.inl p))
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.isCostBounded_query (hetOuterCost B) (Sum.inr (.outer nq)))
  · exact Fin.cases (motive := fun j => ∀ sq',
        (((authGMWWordSimOfHCom2 n cap κ Cset).handle (.inr (.sub j sq'))).run s).IsCostBounded
          (coinCost 0 (hetOuterCost B)) 0)
      (fun _ => (OracleComp.IsCostBounded.of_forall_cost_eq_zero (cost := fun _ => 0)
          (fun _ => rfl) _).interpret fun
        | .inl k => OracleComp.IsCostBounded.query (Sum.inl k)
        | .inr q₀ => cost_hetSub_map (NQ := AuthGMWSubBackQ n) B 0 q₀ _)
      (fun e qₑ => cost_hetSub_map (NQ := AuthGMWSubBackQ n) B e.succ qₑ _) j sq

private theorem cost_authGMWSimWord_het {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n))
    (q : AuthGMWRealQ n) (s : AuthGMWSimWordState n) :
    (((authGMWSimWord n cap κ Cset).handle q).run s).IsCostBounded
      (coinCost 0 (authGMWIdealCost Cset))
      (hetOuterCost (maliciousGMWPolyTimeSimExtBound Cset) q) := by
  have h := (gmwWeights 0 Cset).isCostBounded_authGMWSimWord cap κ Cset q s
  rw [gmwWeights_ideal_eq] at h
  refine h.mono ?_
  rcases q with _ | nq | ⟨j, _⟩
  · exact le_rfl
  · exact gmwWeights_real_outer_le (Nat.zero_le 1) Cset nq
  · dsimp only [QueryWeights.real, gmwWeights, hetOuterCost]
    exact Fin.cases le_rfl (fun _ => le_rfl) j

private theorem cost_authGMWOfHCom2 {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n))
    (q : AuthGMWOfHCom2RealQ n)
    (s : (authGMWWordSimOfHCom2 n cap κ Cset).State × AuthGMWSimWordState n) :
    (((compSim (authGMWSimWord n cap) (authGMWWordSimOfHCom2 n cap) κ Cset).handle q).run
        s).IsCostBounded
      (coinCost 0 (authGMWIdealCost Cset))
      (hetOuterCost (maliciousGMWPolyTimeSimExtBound Cset) q) :=
  isCostBounded_comp_run (M := authGMWSimWord n cap κ Cset) (cost_authGMWSimWord_het cap κ Cset)
    (cost_authGMWWordSimOfHCom2 cap κ Cset _ q s.1) s.2

private theorem cost_authGMWOfHCom2OT {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n))
    (q : AuthGMWOfHCom2OTRealQ n) (s : (authGMWWordSimOfHCom2OT n cap κ Cset).State) :
    (((authGMWWordSimOfHCom2OT n cap κ Cset).handle q).run s).IsCostBounded
      (coinCost 0 (authGMWIdealCost Cset))
      (hetOuterCost (maliciousGMWPolyTimeSimExtBound Cset) q) := by
  let B := maliciousGMWPolyTimeSimExtBound Cset
  have htail : ∀ q' (st : (authGMWWordTailSimOfHCom2OT n cap κ Cset).State),
      (((authGMWWordTailSimOfHCom2OT n cap κ Cset).handle q').run st).IsCostBounded
        (coinCost 0 (hetOuterCost B)) (hetOuterCost B q') := by
    dsimp only [authGMWWordTailSimOfHCom2OT]
    rw [hetMultiHybridSim_eq_pkg]
    rintro (p | nq | ⟨j, _⟩) st
    · exact (OracleComp.isCostBounded_run_lift_map st).mpr
        (ProbOracleComp.isCostBounded_query (hetOuterCost B) (Sum.inl p))
    · exact (OracleComp.isCostBounded_run_lift_map st).mpr
        (ProbOracleComp.isCostBounded_query (hetOuterCost B) (Sum.inr (.outer nq)))
    · exact (OracleComp.IsCostBounded.of_forall_cost_eq_zero (cost := fun _ => 0)
        (fun _ => rfl) _).interpret fun
        | .inl k => OracleComp.IsCostBounded.query (Sum.inl k)
        | .inr q' => cost_hetSub_map (NQ := AuthGMWOfHCom2NQ n) B j q' _
  rcases s with ⟨⟨sT, sM⟩, sA⟩
  exact isCostBounded_comp_run (M := authGMWSimWord n cap κ Cset)
    (cost_authGMWSimWord_het cap κ Cset)
    (isCostBounded_comp_run (M := authGMWWordSimOfHCom2 n cap κ Cset)
      (cost_authGMWWordSimOfHCom2 cap κ Cset B) (htail q sT) sM) sA

section Family

variable {n : ℕ} (wIn wOut : ℕ → ℕ)
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))

private theorem cost_gmwFamilySim (coin κ : ℕ) (Cset : Finset (Fin n))
    (q : GMWCircuitFamilyRealQ n) (s : DenseAuthState n) :
    (((maliciousGMWCircuitFamilySim n wIn wOut C κ Cset).handle q).run s).IsCostBounded
      (coinCost coin fun _ => 1) (gmwFamilyRealCost Cset q) := by
  have hdet := queriesSatisfy_maliciousGMWCircuitFamilySimHandle n wIn wOut C κ Cset q s
  have hb := isCostBounded_gmwFamilySim wIn wOut C κ Cset q s
  change OracleComp.QueriesSatisfy _
    (((maliciousGMWCircuitFamilySim n wIn wOut C κ Cset).handle q).run s) at hdet
  generalize ((maliciousGMWCircuitFamilySim n wIn wOut C κ Cset).handle q).run s = p at hdet hb
  generalize gmwFamilyRealCost Cset q = b at hb
  induction p generalizing b with
  | pure _ => exact .pure _ _
  | liftBind iq _ ih =>
    obtain ⟨hq, hkd⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hdet
    obtain ⟨hc, hkb⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hb
    rcases iq with _ | _
    · exact hq.elim
    · exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨hc, fun r => ih r (hkd r) _ (hkb r)⟩

private theorem cost_composeSim {NQ NR : Type} (coin : ℕ)
    (S : (ℕ → ℕ) → ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      (RoutedNetQ n (AuthGMWInput n) NQ) (RoutedNetR AuthGMWOutput NR))
    (κ : ℕ) (Cset : Finset (Fin n)) (cS : RoutedNetQ n (AuthGMWInput n) NQ → ℕ)
    (hS : ∀ aq sA, (((S (gmwCircuitFamilyCap n wIn wOut C) κ Cset).handle aq).run sA).IsCostBounded
      (coinCost coin (authGMWIdealCost Cset)) (cS aq))
    (q : RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ RoutedNetQ n (AuthGMWInput n) NQ))
    (s : (maliciousGMWCircuitFamilyComposeSim n wIn wOut C S κ Cset).State) :
    (((maliciousGMWCircuitFamilyComposeSim n wIn wOut C S κ Cset).handle q).run s).IsCostBounded
      (coinCost coin fun _ => 1) (match q with | .inr (.inr aq) => cS aq | _ => 0) := by
  rcases s with ⟨sA, sD⟩
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (Machine.isCostBounded_runFrom (M := maliciousGMWCircuitFamilySim n wIn wOut C κ Cset)
      (cJ := gmwFamilyRealCost Cset) (cost_gmwFamilySim wIn wOut C coin κ Cset) ?_ sD)
  rcases q with p | ⟨⟩ | aq
  · exact ((OracleComp.isCostBounded_run_lift_map sA).mpr
      (OracleComp.IsCostBounded.query (Sum.inr (Sum.inl p)))).mono (by simp [gmwFamilyRealCost])
  · exact ((OracleComp.isCostBounded_run_lift_map sA).mpr
      (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr (Sum.inl ()))))).mono
      (by simp [gmwFamilyRealCost])
  · refine (hS aq sA).bind_pure.interpret fun
      | .inl k => OracleComp.IsCostBounded.query (Sum.inl k)
      | .inr iq => (OracleComp.isCostBounded_map_iff _ _ _).mpr
          ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inr (Sum.inr iq)))).mono <| by
            dsimp only [coinCost, gmwFamilyRealCost, Sum.elim_inr]
            split_ifs <;> omega)

private theorem cost_simOfBC {coin : ℕ} (hcoin : coin ≤ 1) (κ : ℕ) (Cset : Finset (Fin n))
    (q : RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWBCRealQ n))
    (s : (maliciousGMWCircuitFamilySimOfBC n wIn wOut C κ Cset).State) :
    (((maliciousGMWCircuitFamilySimOfBC n wIn wOut C κ Cset).handle q).run s).IsCostBounded
      (coinCost coin fun _ => 1) (bcCap coin Cset) := by
  have hS : ∀ aq sA, (((authGMWSimWordOfBC n (gmwCircuitFamilyCap n wIn wOut C) κ Cset).handle
      aq).run sA).IsCostBounded (coinCost coin (authGMWIdealCost Cset)) (bcRealCost coin Cset aq) :=
    match n with
    | 0 => cost_authGMWSimWordOfBC_ne_one (by decide) hcoin _ κ Cset
    | 1 => cost_authGMWSimWordOfBC_one hcoin _ κ Cset
    | _ + 2 => cost_authGMWSimWordOfBC_ne_one (by omega) hcoin _ κ Cset
  refine (cost_composeSim wIn wOut C coin (authGMWSimWordOfBC n) κ Cset _ hS q s).mono ?_
  rcases q with _ | ⟨⟩ | (_ | _ | ⟨j, _⟩) <;> try exact Nat.zero_le _
  · exact le_rfl
  · dsimp only [bcRealCost]
    refine Fin.cases (Nat.zero_le _) (Fin.cases (Nat.zero_le _) fun e => ?_) j
    have hn2 : 2 ≤ n := by
      rcases n with _ | _ | _
      · exact Fin.elim0 e
      · exact Fin.elim0 e
      · omega
    simp [bcCap, hn2]

/-! ### Public query and total-call budget theorems -/

/-- Under full corruption (`Cset = Finset.univ`, including `n = 0`), every
`maliciousGMWCircuitFamilyComposeSim` makes `0` external queries per activation because
`maliciousGMWCircuitFamilySim` answers every query purely from its local `DenseAuthState`. -/
theorem isExtQueryBounded_polyTimeSFEMultiParty_composeSim_univ {NQ NR : Type}
    (S : (ℕ → ℕ) → ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      (RoutedNetQ n (AuthGMWInput n) NQ) (RoutedNetR AuthGMWOutput NR)) (κ : ℕ) :
    (maliciousGMWCircuitFamilyComposeSim n wIn wOut C S κ Finset.univ).IsExtQueryBounded 0 := by
  rintro q ⟨sA, sD⟩
  refine isCostBounded_comp_run (M := maliciousGMWCircuitFamilySim n wIn wOut C κ Finset.univ)
    (isCostBounded_gmwFamilySim wIn wOut C κ Finset.univ) ?_ sD
  exact OracleComp.IsCostBounded.of_forall_cost_eq_zero
    (fun | .inl _ => rfl | .inr q' => by rcases q' with _ | ⟨⟩ | _ <;> simp [gmwFamilyRealCost]) _

variable (n) (κ : ℕ) (Cset : Finset (Fin n))

/-- Each activation of `maliciousGMWCircuitFamilySimOfBC` makes at most
`maliciousGMWOfBCSimExtBound Cset` external queries (all `n`, including `0`). -/
theorem isExtQueryBounded_maliciousGMWCircuitFamilySimOfBC :
    (maliciousGMWCircuitFamilySimOfBC n wIn wOut C κ Cset).IsExtQueryBounded
      (maliciousGMWOfBCSimExtBound Cset) := fun q s =>
  (cost_simOfBC wIn wOut C (Nat.zero_le 1) κ Cset q s).mono (by simp [bcCap])

/-- Every initialization and activation of `maliciousGMWCircuitFamilySimOfBC` makes at most
`maliciousGMWOfBCSimCallBound Cset` total calls (external queries plus private coin draws), for all
`n`, circuit families, `κ`, and `Cset`. -/
theorem isBounded_maliciousGMWCircuitFamilySimOfBC :
    (maliciousGMWCircuitFamilySimOfBC n wIn wOut C κ Cset).IsBounded
      (maliciousGMWOfBCSimCallBound Cset) :=
  ⟨by match n with | 0 | 1 | _ + 2 => exact .pure _ _,
    fun q s => (cost_simOfBC wIn wOut C le_rfl κ Cset q s).of_le
      fun | .inl _ => le_rfl | .inr _ => le_rfl⟩

/-- Sufficient constant-in-`κ` total-call budget `authGMWBCProtocolBudget n` for
`maliciousGMWCircuitFamilyProtocolOfBC` (all `n`, independent of `wIn`, `wOut`, and `C`; not claimed
minimal). Because `authGMWHybridWordOfBC`'s party handler is pure, the outer hybrid's `List.mapM`
party-port commands add zero coin draws. -/
theorem isBounded_maliciousGMWCircuitFamilyProtocolOfBC :
    (maliciousGMWCircuitFamilyProtocolOfBC n wIn wOut C κ Cset).IsBounded
      (authGMWBCProtocolBudget n) := by
  let sub := authGMWWordProtocolOfBC n (gmwCircuitFamilyCap n wIn wOut C) κ Cset
  have hsub : sub.IsBounded (authGMWBCProtocolBudget n) := by
    simpa only [Polynomial.eval_C] using
      authGMWWordProtocolOfBC_polyBounded n (gmwCircuitFamilyCap n wIn wOut C) κ Cset
  have hrout := isBounded_routeCorrupt Cset hsub
  have hinit : (maliciousGMWCircuitFamilyProtocolOfBC n wIn wOut C κ Cset).init.IsQueryBounded
      (authGMWBCProtocolBudget n) := by
    simp only [maliciousGMWCircuitFamilyProtocolOfBC, maliciousGMWCircuitFamilyComposeProtocol,
      compose, Machine.comp, hybridWrap, hybridWrapWith, maliciousGMWCircuitFamilyHybrid,
      corruptRouter, pure_bind]
    exact hsub.1.bind_pure
  refine ⟨hinit, fun q ⟨sH, sP⟩ => ?_⟩
  let cSub : (Fin n × AuthGMWInput n) ⊕ AuthGMWBCRealQ n → ℕ :=
    Sum.elim (fun _ => 0) (fun _ => authGMWBCProtocolBudget n)
  have hM : ∀ sq st, (((corruptRouter Cset sub).handle sq).run st).IsCostBounded
      (coinCost 1 fun _ => 1) (cSub sq) := by
    rintro (⟨i, x⟩ | rq) st
    · by_cases hi : i ∈ Cset
      · rw [corruptRouter_handle_inl_of_mem _ _ hi]
        exact .pure _ 0
      · rw [corruptRouter_handle_inl_of_notMem _ _ hi]
        rcases st with ⟨sB, sF⟩
        simp only [sub, authGMWWordProtocolOfBC, composeHetFamily, pkgComposeHetFamily,
          Machine.comp, pkgMultiHybridWrap, authGMWHybridWordOfBC, StateT.run, hi, ↓reduceIte]
        exact .pure _ 0
    · exact (hrout.2 (.inr rq) st).of_le fun | .inl _ => le_rfl
  refine ((OracleComp.isCostBounded_map_iff _ _ _).mpr
    (Machine.isCostBounded_runFrom (M := corruptRouter Cset sub) (cJ := cSub) hM ?_ sP)).of_le
    fun | .inl _ => le_rfl
  rcases q with ⟨_, x⟩ | (⟨⟩ | rq)
  · dsimp only [hybridWrap, hybridWrapWith, StateT.run, liftParty]
    refine (OracleComp.IsCostBounded.interpret (cost := coinCost 1 fun _ => 0) (fun
      | .inl k => OracleComp.IsCostBounded.query (Sum.inl k)
      | .inr p => OracleComp.IsCostBounded.query (Sum.inr (Sum.inl p))) ?_).mono (Nat.zero_le _)
    have hmap {α : Type} (l : List α) (f : α → Fin n × AuthGMWInput n) :
        (l.mapM fun a => ProbOracleComp.query
          (spec := fun _ : Fin n × AuthGMWInput n => Option AuthGMWOutput) (f a)).IsCostBounded
          (coinCost 1 fun _ => 0) 0 := by
      induction l with
      | nil => exact .pure _ 0
      | cons a _ ih =>
        rw [List.mapM_cons]
        exact (OracleComp.IsCostBounded.query (Sum.inr (f a))).bind_zero_right fun _ => ih.bind_pure
    cases x <;> dsimp only [maliciousGMWCircuitFamilyHybrid,
      maliciousGMWCircuitFamilyHybridHandle, StateT.run] <;> (try split_ifs) <;> try exact .pure _ 0
    all_goals exact (hmap _ _).bind_pure
  · exact .pure _ _
  · exact (OracleComp.isCostBounded_run_lift_map sH).mpr
      (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr rq)))

/-- Each activation of `maliciousGMWCircuitFamilySimOfHCom2` makes at most
`maliciousGMWPolyTimeSimExtBound Cset` external queries (all `n`, including `0`). -/
theorem isExtQueryBounded_maliciousGMWCircuitFamilySimOfHCom2 :
    (maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C κ Cset).IsExtQueryBounded
      (maliciousGMWPolyTimeSimExtBound Cset) := fun q s =>
  (cost_composeSim wIn wOut C 0 (fun c => compSim (authGMWSimWord n c) (authGMWWordSimOfHCom2 n c))
    κ Cset _ (cost_authGMWOfHCom2 _ κ Cset) q s).mono
    (by rcases q with _ | ⟨⟩ | (_ | _ | _) <;> simp [hetOuterCost])

/-- Each activation of `maliciousGMWCircuitFamilySimOfHCom2OT` makes at most
`maliciousGMWPolyTimeSimExtBound Cset` external queries (all `n`, including `0`). -/
theorem isExtQueryBounded_maliciousGMWCircuitFamilySimOfHCom2OT :
    (maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C κ Cset).IsExtQueryBounded
      (maliciousGMWPolyTimeSimExtBound Cset) := fun q s =>
  (cost_composeSim wIn wOut C 0 (authGMWWordSimOfHCom2OT n) κ Cset _
    (cost_authGMWOfHCom2OT _ κ Cset) q s).mono
    (by rcases q with _ | ⟨⟩ | (_ | _ | _) <;> simp [hetOuterCost])

/-- **Subroutine-query collapse (`OfBC`):** every broadcast, commitment, or multiplication
subroutine activation of `maliciousGMWCircuitFamilySimOfBC` emits `0` external queries. -/
theorem isQueryBounded_maliciousGMWCircuitFamilySimOfBC_sub_zero (j : Fin (pairCount n + 2))
    (sq : RoutedNetQ n (AuthGMWBCSubIn n j) (AuthGMWBCSubBackQ n j))
    (s : (maliciousGMWCircuitFamilySimOfBC n wIn wOut C κ Cset).State) :
    ProbOracleComp.IsQueryBounded
      (((maliciousGMWCircuitFamilySimOfBC n wIn wOut C κ Cset).handle
        (.inr (.inr (.inr (.sub j sq))))).run s) 0 := by
  have hS : ∀ aq sA, (((authGMWSimWordOfBC n (gmwCircuitFamilyCap n wIn wOut C) κ Cset).handle
      aq).run sA).IsCostBounded (coinCost 0 (authGMWIdealCost Cset)) (bcRealCost 0 Cset aq) :=
    match n with
    | 0 => cost_authGMWSimWordOfBC_ne_one (by decide) (Nat.zero_le 1) _ κ Cset
    | 1 => cost_authGMWSimWordOfBC_one (Nat.zero_le 1) _ κ Cset
    | _ + 2 => cost_authGMWSimWordOfBC_ne_one (by omega) (Nat.zero_le 1) _ κ Cset
  refine (cost_composeSim wIn wOut C 0 (authGMWSimWordOfBC n) κ Cset _ hS
    (.inr (.inr (.inr (.sub j sq)))) s).mono ?_
  dsimp only [bcRealCost]
  exact Fin.cases le_rfl (Fin.cases le_rfl fun _ => le_rfl) j

/-- **Subroutine-query collapse (`OfHCom2`):** every nested `fHCom2Word` or `fHComMulWord`
subroutine activation of `maliciousGMWCircuitFamilySimOfHCom2` emits `0` external queries. -/
theorem isQueryBounded_maliciousGMWCircuitFamilySimOfHCom2_sub_zero (j : Fin (pairCount n + 1))
    (sq : RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWOfHCom2NQ n j))
    (s : (maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C κ Cset).State) :
    ProbOracleComp.IsQueryBounded
      (((maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C κ Cset).handle
        (.inr (.inr (.inr (.sub j sq))))).run s) 0 :=
  cost_composeSim wIn wOut C 0 (fun c => compSim (authGMWSimWord n c) (authGMWWordSimOfHCom2 n c))
    κ Cset _ (cost_authGMWOfHCom2 _ κ Cset) (.inr (.inr (.inr (.sub j sq)))) s

/-- **Subroutine-query collapse (`OfHCom2OT`):** every nested `fHCom2Word` or `fot Bool` subroutine
activation of `maliciousGMWCircuitFamilySimOfHCom2OT` emits `0` external queries. -/
theorem isQueryBounded_maliciousGMWCircuitFamilySimOfHCom2OT_sub_zero (j : Fin (pairCount n + 1))
    (sq : RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWOfHCom2OTNQ n j))
    (s : (maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C κ Cset).State) :
    ProbOracleComp.IsQueryBounded
      (((maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C κ Cset).handle
        (.inr (.inr (.inr (.sub j sq))))).run s) 0 :=
  cost_composeSim wIn wOut C 0 (authGMWWordSimOfHCom2OT n) κ Cset _
    (cost_authGMWOfHCom2OT _ κ Cset) (.inr (.inr (.inr (.sub j sq)))) s

end Family

end Cslib.Crypto.Protocols.UC
