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
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.Budgets
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.TypedPushBudgets.OfBC
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.TypedPushBudgets.OfHCom2OT
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith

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
* **External-query budgets:** the shared `maliciousGMWCircuitFamilySimExtBound Cset` (for `OfHCom2`
  and `OfHCom2OT`) equals `0` at `Cset = Finset.univ` (including `n = 0`), `2` at `Cset = ∅` for
  `n ≥ 1`, and `2 * Cset.card + 4` for every nonempty proper `Cset`.
  `maliciousGMWOfBCSimExtBound Cset` agrees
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

* `maliciousGMWOfBCSimExtBound`, `maliciousGMWOfBCSimCallBound`: per-activation external-query and
  explicit-broadcast total-call budgets.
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

/-- Per-activation external-query budget of `maliciousGMWCircuitFamilySimOfBC`: agrees with
`maliciousGMWCircuitFamilySimExtBound` except at `n = 1, Cset = ∅`, where it is `3` (sharp over
arbitrary pre-states) due to `AuthGMWBCRelay.relay1OpenReady`'s two `peekSim` backdoor polls before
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

/-! ### Weighted cost helpers -/

private theorem relayCap_gmwWeights_eq {n coin : ℕ} (hcoin : coin ≤ 1) (Cset : Finset (Fin n)) :
    authGMWBCRelayCap (gmwWeights coin Cset) n Cset =
      max (maliciousGMWOfBCSimExtBound Cset) (if 2 ≤ n then coin else 0) := by
  by_cases hU : Cset = Finset.univ
  · simp [authGMWBCRelayCap, maliciousGMWOfBCSimExtBound, gmwWeights, hU]
  have hlt : Cset.card < n := by simpa using (Finset.card_lt_iff_ne_univ _).mpr hU
  rw [authGMWBCRelayCap, maliciousGMWOfBCSimExtBound, ite_eq_right hU, ite_eq_right hU]
  by_cases h1 : n = 1
  · rw [ite_eq_left h1, ite_eq_left h1]
    simp only [gmwWeights]
    split_ifs <;> omega
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases hE : Cset = ∅
  · rw [ite_eq_left hE, ite_eq_left hE]
    simp only [gmwWeights, hE, Finset.card_empty]
    split_ifs <;> omega
  · rw [ite_eq_right hE, ite_eq_right hE]
    simp only [gmwWeights]
    split_ifs <;> omega

section Family

variable {n : ℕ} (wIn wOut : ℕ → ℕ)
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))

private theorem cost_gmwFamilySim (coin κ : ℕ) (Cset : Finset (Fin n))
    (q : GMWCircuitFamilyRealQ n) (s : DenseAuthState n) :
    (((maliciousGMWCircuitFamilySim n wIn wOut C κ Cset).handle q).run s).IsCostBounded
      (Sum.elim (fun _ => coin) fun _ => 1) (gmwFamilyRealCost Cset q) := by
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
      (Sum.elim (fun _ => coin) (gmwWeights coin Cset).ideal) (cS aq))
    (q : RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ RoutedNetQ n (AuthGMWInput n) NQ))
    (s : (maliciousGMWCircuitFamilyComposeSim n wIn wOut C S κ Cset).State) :
    (((maliciousGMWCircuitFamilyComposeSim n wIn wOut C S κ Cset).handle q).run s).IsCostBounded
      (Sum.elim (fun _ => coin) fun _ => 1) (match q with | .inr (.inr aq) => cS aq | _ => 0) := by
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
          ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inr (Sum.inr iq)))).mono
            (gmwFamilyRealCost_le_gmwWeights coin Cset iq))

private theorem cost_simOfBC (coin κ : ℕ) (Cset : Finset (Fin n))
    (q : RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWBCRealQ n))
    (s : (maliciousGMWCircuitFamilySimOfBC n wIn wOut C κ Cset).State) :
    (((maliciousGMWCircuitFamilySimOfBC n wIn wOut C κ Cset).handle q).run s).IsCostBounded
      (Sum.elim (fun _ => coin) fun _ => 1) (authGMWBCRelayCap (gmwWeights coin Cset) n Cset) :=
  (cost_composeSim wIn wOut C coin (authGMWSimWordOfBC n) κ Cset _
    (isCostBounded_authGMWSimWordOfBC (gmwWeights coin Cset) _ κ Cset) q s).mono <| by
    rcases q with _ | _ | aq
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact authGMWBCRealCost_le_cap _ Cset aq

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
  (cost_simOfBC wIn wOut C 0 κ Cset q s).mono
    ((relayCap_gmwWeights_eq (Nat.zero_le 1) Cset).le.trans (by simp))

/-- Every initialization and activation of `maliciousGMWCircuitFamilySimOfBC` makes at most
`maliciousGMWOfBCSimCallBound Cset` total calls (external queries plus private coin draws), for all
`n`, circuit families, `κ`, and `Cset`. -/
theorem isBounded_maliciousGMWCircuitFamilySimOfBC :
    (maliciousGMWCircuitFamilySimOfBC n wIn wOut C κ Cset).IsBounded
      (maliciousGMWOfBCSimCallBound Cset) :=
  ⟨by match n with | 0 | 1 | _ + 2 => exact .pure _ _,
    fun q s => ((cost_simOfBC wIn wOut C 1 κ Cset q s).mono
      (relayCap_gmwWeights_eq le_rfl Cset).le).of_le fun | .inl _ => le_rfl | .inr _ => le_rfl⟩

/-- Sufficient constant-in-`κ` total-call budget `authGMWBCProtocolBudget n` for
`maliciousGMWCircuitFamilyProtocolOfBC` (all `n`, independent of `wIn`, `wOut`, and `C`; not claimed
minimal). Because `authGMWHybridWordOfBC`'s party handler is pure, the outer hybrid's `List.mapM`
party-port commands add zero coin draws. -/
theorem isBounded_maliciousGMWCircuitFamilyProtocolOfBC :
    (maliciousGMWCircuitFamilyProtocolOfBC n wIn wOut C κ Cset).IsBounded
      (authGMWBCProtocolBudget n) :=
  isBounded_compose_authGMWWordProtocolOfBC (maliciousGMWCircuitFamilyHybrid n wIn wOut C)
    (gmwCircuitFamilyCap n wIn wOut C) κ Cset (.pure _ 0) (fun ⟨_, x⟩ _ => by
      cases x <;>
        dsimp only [maliciousGMWCircuitFamilyHybrid, maliciousGMWCircuitFamilyHybridHandle,
          StateT.run] <;> (try split_ifs) <;> try exact .pure _ 0
      all_goals
        simpa only [Nat.mul_zero] using (OracleComp.IsCostBounded.mapM (n := 0) fun _ _ =>
          OracleComp.IsCostBounded.query (Sum.inr _)).bind_pure)
    (fun ⟨⟩ _ => .pure _ 0)

/-- Each activation of `maliciousGMWCircuitFamilySimOfHCom2` makes at most
`maliciousGMWCircuitFamilySimExtBound Cset` external queries (all `n`, including `0`). -/
theorem isExtQueryBounded_maliciousGMWCircuitFamilySimOfHCom2 :
    (maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C κ Cset).IsExtQueryBounded
      (maliciousGMWCircuitFamilySimExtBound Cset) := fun q s =>
  (cost_composeSim wIn wOut C 0 (fun c => compSim (authGMWSimWord n c) (authGMWWordSimOfHCom2 n c))
    κ Cset _ (isCostBounded_authGMWSimWordOfHCom2 _ κ Cset
      (isCostBounded_authGMWSimWord_extBound _ κ Cset)) q s).mono
    (by rcases q with _ | ⟨⟩ | (_ | _ | _) <;> simp [hetOuterCost])

/-- Each activation of `maliciousGMWCircuitFamilySimOfHCom2OT` makes at most
`maliciousGMWCircuitFamilySimExtBound Cset` external queries (all `n`, including `0`). -/
theorem isExtQueryBounded_maliciousGMWCircuitFamilySimOfHCom2OT :
    (maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C κ Cset).IsExtQueryBounded
      (maliciousGMWCircuitFamilySimExtBound Cset) := fun q s =>
  (cost_composeSim wIn wOut C 0 (authGMWWordSimOfHCom2OT n) κ Cset _
    (isCostBounded_authGMWWordSimOfHCom2OT _ κ Cset
      (isCostBounded_authGMWSimWord_extBound _ κ Cset)) q s).mono
    (by rcases q with _ | ⟨⟩ | (_ | _ | _) <;> simp [hetOuterCost])

/-- **Subroutine-query collapse (`OfBC`):** every broadcast, commitment, or multiplication
subroutine activation of `maliciousGMWCircuitFamilySimOfBC` emits `0` external queries. -/
theorem isQueryBounded_maliciousGMWCircuitFamilySimOfBC_sub_zero (j : Fin (pairCount n + 2))
    (sq : RoutedNetQ n (AuthGMWBCSubIn n j) (AuthGMWBCSubBackQ n j))
    (s : (maliciousGMWCircuitFamilySimOfBC n wIn wOut C κ Cset).State) :
    ProbOracleComp.IsQueryBounded
      (((maliciousGMWCircuitFamilySimOfBC n wIn wOut C κ Cset).handle
        (.inr (.inr (.inr (.sub j sq))))).run s) 0 := by
  refine (cost_composeSim wIn wOut C 0 (authGMWSimWordOfBC n) κ Cset _
    (isCostBounded_authGMWSimWordOfBC (gmwWeights 0 Cset) _ κ Cset)
    (.inr (.inr (.inr (.sub j sq)))) s).mono ?_
  dsimp only [authGMWBCRealCost]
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
    κ Cset _ (isCostBounded_authGMWSimWordOfHCom2 _ κ Cset
      (isCostBounded_authGMWSimWord_extBound _ κ Cset)) (.inr (.inr (.inr (.sub j sq)))) s

/-- **Subroutine-query collapse (`OfHCom2OT`):** every nested `fHCom2Word` or `fot Bool` subroutine
activation of `maliciousGMWCircuitFamilySimOfHCom2OT` emits `0` external queries. -/
theorem isQueryBounded_maliciousGMWCircuitFamilySimOfHCom2OT_sub_zero (j : Fin (pairCount n + 1))
    (sq : RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWOfHCom2OTNQ n j))
    (s : (maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C κ Cset).State) :
    ProbOracleComp.IsQueryBounded
      (((maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C κ Cset).handle
        (.inr (.inr (.inr (.sub j sq))))).run s) 0 :=
  cost_composeSim wIn wOut C 0 (authGMWWordSimOfHCom2OT n) κ Cset _
    (isCostBounded_authGMWWordSimOfHCom2OT _ κ Cset
      (isCostBounded_authGMWSimWord_extBound _ κ Cset)) (.inr (.inr (.inr (.sub j sq)))) s

end Family

end Cslib.Crypto.Protocols.UC
