/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.OfEUFCMA
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.ComposeStepConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState.QueryBounds
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.Budgets
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT

/-!
# External-Query Budgets for `randSFESimOfEUFCMA`

Proves the per-activation external-query budget of `randSFESimOfEUFCMA` (and of the intermediate
hybrid simulators for `randSFEProtocolOfEUFCMA` over `randSFEProtocolOfBCBitOT` and
`randSFEProtocol`), together with subroutine-query collapse and the honest-branch `.abort` reduction
used by `RandSFE.TypedPushPolyTimeEUFCMA` for `UC.TypedPush` fuel thresholds.

## Model and scope

Every result is original library infrastructure for the fixed-`(n,t)` single-session,
static-corruption, pull-based simulator `randSFESimOfEUFCMA` (all `n : ℕ`, including `0`, all
`t : ℕ`, every `WordSignatureScheme` without `WordSignatureScheme.EUFCMA`, and arbitrary widths
and circuit families), reusing `AuthGMWSimWordState.QueryWeights`,
`MaliciousGMW.CircuitFamily.Budgets`, and `UC.ComposeStepConcrete`:

* **Subroutine-query collapse:** `authGMWSimWord` answers every `.sub j sq` query using only
  private coins and local shadow state, and every lower simulator layer
  (`authGMWWordSlotSimsOfEUFCMA` via `hetMultiHybridSim`, `authGMWWordTailSimOfBCBitOT`, and
  `authGMWBCRelay` / `relayOne`) keeps `.sub` traffic inside `.sub`. Thus `randSFESimOfEUFCMA` emits
  `0` external queries on every nested Dolev-Strong, commitment, multiplication, or bit-OT
  subroutine activation, without unfolding `multiDSWordSimOfEUFCMA` or `multiHComSimWord`.
* **Per-activation external-query budget:** `randSFESimOfEUFCMAExtBound Cset` equals `0` when
  `Cset = Finset.univ` (including `n = 0`), `3` when `n = 1` and `Cset = ∅` (reflecting the two
  backdoor peeks and one `startOpen` inside `AuthGMWBCRelay.relay1OpenReady`), `2` when `n ≥ 2` and
  `Cset = ∅`, and `2 * Cset.card + 4` for every nonempty proper `Cset`, independent of `S`, `t`,
  `κ`, widths, and the circuit.
* **Broadcast-layer overhead:** `maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA` makes at most `2`
  external queries per activation (reusing `UC.hybridSim_isExtQueryBounded` and
  `isQueryBounded_authGMWWordSlotSimsOfEUFCMA`).
* **Total sampling-call bounds omitted:** `Machine.IsBounded` for `randSFESimOfEUFCMA` is not proved
  here because lower subroutine simulators are not `@[expose]` and export no public `IsBounded`
  lemma.

## Main definitions

* `Cslib.Crypto.Protocols.UC.randSFESimOfEUFCMAExtBound`: per-activation external-query budget of
  `randSFESimOfEUFCMA`.
* `Cslib.Crypto.Protocols.UC.randSFEOfEUFCMAOuterQ`: embedding of an outer `AuthGMWBCNetQ n`
  scheduling query into the routed real-network port of `randSFEProtocolOfEUFCMA`.

## Main results

* `Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFEOfEUFCMA_broadcastSim`: `2`-query bound on
  `maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA`.
* `Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFEOfEUFCMA_midSim`: external-query budget of
  the intermediate `hybridSim (maliciousGMWCircuitFamilySimOfEUFCMA …)` simulator when
  `Cset ≠ Finset.univ`.
* `Cslib.Crypto.Protocols.UC.isQueryBounded_randSFESimOfEUFCMA_sub_zero`: zero external queries on
  every nested subroutine activation of `randSFESimOfEUFCMA`.
* `Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFESimOfEUFCMA`: per-activation external-query
  budget `randSFESimOfEUFCMAExtBound Cset`.
* `Cslib.Crypto.Protocols.UC.randSFEOfEUFCMA_honest_handle_abort`: two-backdoor-query reduction of
  the honest-branch simulator on `randSFEOfEUFCMAOuterQ (.step .abort)`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC composition
  and simulation, as context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability AuthGMWSimWordState AuthGMWBCRelay
open AuthGMWSim (IdealNetSpec pivot? forCorrupt)

/-! ### External-query budget and outer-query embedding -/

/-- Per-activation external-query budget of `randSFESimOfEUFCMA` for static corruption set `Cset`:
`0` under full corruption (including `n = 0`), `3` when `n = 1` and `Cset = ∅`, `2` when `n ≥ 2` and
`Cset = ∅`, and `2 * Cset.card + 4` under partial corruption. Independent of `S`, `t`, `κ`, widths,
and the circuit. -/
@[expose] def randSFESimOfEUFCMAExtBound {n : ℕ} (Cset : Finset (Fin n)) : ℕ :=
  if Cset = Finset.univ then 0
  else if Cset = ∅ then if n = 1 then 3 else 2
  else 2 * Cset.card + 4

/-- Embed an outer `AuthGMWBCNetQ n` scheduling query into the routed real-network port of
`randSFEProtocolOfEUFCMA`. -/
@[expose] def randSFEOfEUFCMAOuterQ {n : ℕ} (nq : AuthGMWBCNetQ n) :
    RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfEUFCMANetQ n) :=
  .inr (.inr (.inr (.inr (.inr (.outer nq)))))

private def gmwWeights {n : ℕ} (Cset : Finset (Fin n)) : QueryWeights where
  coin := 0
  vote := 1
  partyQueryOpen := 2
  backQuery := 1
  deliverWire := 1
  deliverOpen := Cset.card + 2
  abort := 2

private theorem gmwFamilyRealCost_le_gmwWeights {n : ℕ} (Cset : Finset (Fin n))
    (q : RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n)) :
    gmwFamilyRealCost Cset (.inr (.inr q)) ≤ (gmwWeights Cset).ideal q := by
  rcases q with ⟨_, x⟩ | bq
  · cases x <;>
      simp only [gmwFamilyRealCost, authGMWIdealCost, QueryWeights.ideal, gmwWeights] <;>
      split_ifs <;> omega
  · cases bq <;>
      simp only [gmwFamilyRealCost, authGMWIdealCost, QueryWeights.ideal, gmwWeights] <;>
      split_ifs <;> omega

private def hetOuterCost {n : ℕ} {OQ : Type} {m : ℕ} {SubQ : Fin m → Type} (B : ℕ) :
    RoutedNetQ n (AuthGMWInput n) (HetMultiNetQ m OQ SubQ) → ℕ
  | .inr (.outer _) => B
  | _ => 0

private theorem isCostBounded_hetOuter_map {n m : ℕ} {OQ : Type} {SubQ : Fin m → Type}
    {R α : Type} (B : ℕ) (j : Fin m) (q : SubQ j) (f : R → α) :
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (hetOuterCost (n := n) (OQ := OQ) (SubQ := SubQ) B))
      (f <$> ProbOracleComp.query (spec := netSpec _ R) (Sum.inr (.sub j q))) 0 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.isCostBounded_query (hetOuterCost (OQ := OQ) (SubQ := SubQ) B)
      (Sum.inr (.sub j q)))

private theorem isCostBounded_hetMulti_cost {n m : ℕ} {OQ NR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    (S : (j : Fin m) → Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j))
      (RoutedNetR (SubOut j) (NR₁ j)) (RoutedNetQ n (SubIn j) (NQ₂ j))
      (RoutedNetR (SubOut j) (NR₂ j)))
    (κ : ℕ) (Cset : Finset (Fin n)) (B : ℕ) :
    ∀ q s, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (hetOuterCost (n := n) (OQ := OQ) B))
      (((hetMultiHybridSim (In := AuthGMWInput n) (Out := AuthGMWOutput)
        (NetQ := OQ) (NetR := NR) S κ Cset).handle q).run s)
      (hetOuterCost B q) := by
  rw [hetMultiHybridSim_eq_pkg]
  rintro (p | nq | ⟨j, sq⟩) s
  · exact (OracleComp.isCostBounded_run_lift_map s).mpr
      (ProbOracleComp.isCostBounded_query (hetOuterCost B) (Sum.inl p))
  · exact (OracleComp.isCostBounded_run_lift_map s).mpr
      (ProbOracleComp.isCostBounded_query (hetOuterCost B) (Sum.inr (.outer nq)))
  · exact (OracleComp.IsCostBounded.of_forall_cost_eq_zero (cost := fun _ => 0)
      (fun _ => rfl) _).interpret fun
      | .inl k => OracleComp.IsCostBounded.query (Sum.inl k)
      | .inr q' => isCostBounded_hetOuter_map (OQ := OQ) (SubQ := fun i =>
          RoutedNetQ n (SubIn i) (NQ₂ i)) B j q' _

/-! ### Cost bounds for `authGMWSimWordOfBC` and `authGMWWordSimOfBCBitOT` -/

private theorem isCostBounded_relayCall_sw {n : ℕ} (Cset : Finset (Fin n))
    (q : AuthGMWCompNetQ n) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) ((gmwWeights Cset).real Cset))
      (relayCall q) ((gmwWeights Cset).real Cset (.inr q)) :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.isCostBounded_query ((gmwWeights Cset).real Cset) (Sum.inr q))

private theorem gmwWeights_real_le_swBound {n : ℕ} (Cset : Finset (Fin n)) (nq : AuthGMWNetQ n) :
    (gmwWeights Cset).real Cset (.inr (.outer nq)) ≤
      if Cset = ∅ then 2 else 2 * Cset.card + 4 := by
  cases nq <;> simp only [QueryWeights.real, gmwWeights] <;>
    first | exact Nat.zero_le _ | (split_ifs <;> first | omega | simp_all)

private theorem isCostBounded_authGMWBCRelay_sw {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n)) (q : AuthGMWBCRealQ n) (s : AuthGMWBCRelayState n) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) ((gmwWeights Cset).real Cset))
      (((authGMWBCRelay n cap κ Cset).handle q).run s)
      (hetOuterCost (if Cset = ∅ then 2 else 2 * Cset.card + 4) q) := by
  set B := if Cset = ∅ then 2 else 2 * Cset.card + 4
  have hrc (cq) := isCostBounded_relayCall_sw Cset cq
  have hle (nq) := gmwWeights_real_le_swBound Cset nq
  rcases q with _ | ⟨nq | key⟩ | ⟨j, sq⟩
  · exact .pure _ 0
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    change OracleComp.IsCostBounded _ (relayOuter κ (cap κ) Cset (.step nq) s) B
    dsimp only [relayOuter]
    cases nq.bcKey with
    | none =>
      dsimp only [relayPrivate]
      cases hpr : privateRead? nq with
      | none => exact (hrc (.outer nq)).bind_pure.mono (hle nq)
      | some v =>
        rcases v with sk | ⟨sd, w, r⟩ <;> dsimp only
        · by_cases hv : sk.verifier ∈ Cset <;>
            simp only [hv, not_true_eq_false, not_false_eq_true, ↓reduceIte]
          · exact .pure _ _
          · cases (s.view sk.verifier).syncChallenge.lookup sk <;>
              cases (s.view sk.verifier).syncResponse.lookup sk
            case some.some _ z =>
              rw [show nq = .syncVerify sk by cases nq <;> simp_all [privateRead?]]
              exact ((hrc (.outer (.syncRespond sk z))).bind fun _ =>
                (hrc (.outer (.syncVerify sk))).bind_pure).mono
                (by simp [QueryWeights.real, gmwWeights])
            all_goals exact .pure _ _
        · split_ifs
          · refine ((isCostBounded_foldlM_corrupt Cset 0
              (fun j => relayCall (.outer (.startOpen j w r)) >>= fun _ => pure ())
              fun j hj => (hrc (.outer (.startOpen j w r))).bind_pure.mono
                (by simp [QueryWeights.real, hj])).bind fun _ =>
              (hrc (.outer nq)).bind_pure).mono
              (by simpa only [Nat.mul_zero, Nat.zero_add] using hle nq)
          · exact .pure _ _
    | some key =>
      dsimp only [Option.elim_some]
      split_ifs
      · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
        dsimp only [relayEstablish]
        cases (s.view key.sender).get key with | some _ => exact .pure _ _ | none =>
          dsimp only
          split_ifs
          · cases key with
            | syncChallenge sk =>
              exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
                ((hrc _).mono (by simp [QueryWeights.real, gmwWeights]))
            | syncResponse sk =>
              exact ((hrc _).bind fun _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
                (hrc _)).mono (by simp [QueryWeights.real, gmwWeights])
            | openReady i w r =>
              dsimp only
              cases openProbe? i r with | none => exact .pure _ _ | some pr =>
                exact ((hrc (.outer (.startOpen i w r))).bind fun _ =>
                  (hrc (.sub pr.edge.succ _)).bind_pure).mono
                  (by simpa [QueryWeights.real, gmwWeights] using hle (.startOpen i w r))
          · exact .pure _ _
      · exact .pure _ _
  · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.pure _ 0)).mono (Nat.zero_le _)
  · exact Fin.cases (fun _ => .pure _ 0) (fun j' q' => (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((hrc (.sub j' q')).mono
        (by cases j' using Fin.cases <;> simp [QueryWeights.real, gmwWeights, hetOuterCost]))) j sq

private theorem isCostBounded_relayOne_peek (cap : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin 1))
    (q : AuthGMWBCRealQ 1) (s : Relay1State) :
    let peekCost := Sum.elim (gmwWeights Cset).ideal ((gmwWeights Cset).real Cset)
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) peekCost)
      (((relayOne cap κ Cset).handle q).run s)
      (hetOuterCost (if Cset = ∅ then 3 else 6) q) := by
  intro peekCost
  set B := if Cset = ∅ then 3 else 6
  have hS (cq : AuthGMWCompNetQ 1) : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) peekCost)
      (relay1SimCall cq) ((gmwWeights Cset).real Cset (.inr cq)) :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.isCostBounded_query peekCost (Sum.inr (.inr cq)))
  have hBk (bq : AuthGMWBackQ 1) : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) peekCost)
      (relay1BackCall bq) ((gmwWeights Cset).ideal (.inr bq)) :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.isCostBounded_query peekCost (Sum.inl (.inr bq)))
  rcases q with _ | ⟨nq | key⟩ | ⟨j, sq⟩
  · exact .pure _ 0
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    change OracleComp.IsCostBounded _ (relay1Outer κ (cap κ) Cset (.step nq) s) B
    dsimp only [relay1Outer]
    cases nq.bcKey with
    | none =>
      cases privateRead? nq with
      | some _ => exact .pure _ _
      | none =>
        refine (hS (.outer nq)).bind_pure.mono ?_
        have hc : Cset.card ≤ 1 := Finset.card_le_univ Cset
        cases nq <;> simp only [QueryWeights.real, gmwWeights, B] <;>
          first | omega | (split_ifs <;> first | omega | simp_all)
    | some key =>
      dsimp only
      split_ifs
      · cases key with
        | openReady _ w _ =>
          refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
          dsimp only [relay1OpenReady]
          cases (s.base.view 0).get (.openReady 0 w 0) with
          | some _ => exact .pure _ _
          | none =>
            refine ((hBk (.queryWire w (.gate (.const false)))).bind fun _ =>
              (hBk (.queryOpen w 0)).bind fun _ => (hS (.outer (.startOpen 0 w 0))).bind_pure).mono
              ?_
            simp only [QueryWeights.ideal, QueryWeights.real, gmwWeights, B]
            split_ifs <;> omega
        | syncChallenge _ | syncResponse _ => exact .pure _ _
      · exact .pure _ _
  · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.pure _ 0)).mono (Nat.zero_le _)
  · exact Fin.cases (fun _ => .pure _ 0)
      (fun j' q' => (OracleComp.isCostBounded_map_iff _ _ _).mpr <|
        (hS (.sub j' q')).mono
          (by cases j' using Fin.cases <;> simp [QueryWeights.real, gmwWeights, hetOuterCost])) j sq

private theorem isCostBounded_authGMWSimWordOfBC {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n)) (q : AuthGMWBCRealQ n)
    (s : (authGMWSimWordOfBC n cap κ Cset).State) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (gmwWeights Cset).ideal)
      (((authGMWSimWordOfBC n cap κ Cset).handle q).run s)
      (hetOuterCost (if Cset = ∅ then if n = 1 then 3 else 2 else 2 * Cset.card + 4) q) := by
  rcases n with _ | _ | m
  · exact isCostBounded_comp_run (M := authGMWSimWord 0 cap κ Cset)
      ((gmwWeights Cset).isCostBounded_authGMWSimWord cap κ Cset)
      (isCostBounded_authGMWBCRelay_sw cap κ Cset q s.1) s.2
  · have hpeek : ∀ pq ps, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (gmwWeights Cset).ideal)
        (((peekSim (authGMWSimWord 1 cap) κ Cset).handle pq).run ps)
        (Sum.elim (gmwWeights Cset).ideal ((gmwWeights Cset).real Cset) pq) := by
      rintro (iq | rq) ps
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (ProbOracleComp.isCostBounded_query (gmwWeights Cset).ideal iq)
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          ((gmwWeights Cset).isCostBounded_authGMWSimWord cap κ Cset rq ps)
    refine (isCostBounded_comp_run (M := peekSim (authGMWSimWord 1 cap) κ Cset) hpeek
      (isCostBounded_relayOne_peek cap κ Cset q s.1) s.2).mono ?_
    have hc : Cset.card ≤ 1 := Finset.card_le_univ Cset
    cases q with
    | inr x =>
      cases x with
      | outer _ =>
        dsimp only [hetOuterCost]
        by_cases he : Cset = ∅
        · simp [he]
        · have h1 : Cset.card = 1 :=
            Nat.le_antisymm hc (Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp he))
          simp [he, h1]
      | sub _ _ => exact le_rfl
    | inl _ => exact le_rfl
  · exact isCostBounded_comp_run (M := authGMWSimWord (m + 2) cap κ Cset)
      ((gmwWeights Cset).isCostBounded_authGMWSimWord cap κ Cset)
      (isCostBounded_authGMWBCRelay_sw cap κ Cset q s.1) s.2

private theorem isCostBounded_authGMWWordSimOfBCBitOT {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n)) (q : AuthGMWOfBCBitOTRealQ n)
    (s : (authGMWWordSimOfBCBitOT n cap κ Cset).State) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (gmwWeights Cset).ideal)
      (((authGMWWordSimOfBCBitOT n cap κ Cset).handle q).run s)
      (hetOuterCost (if Cset = ∅ then if n = 1 then 3 else 2 else 2 * Cset.card + 4) q) :=
  isCostBounded_comp_run (M := authGMWSimWordOfBC n cap κ Cset)
    (isCostBounded_authGMWSimWordOfBC cap κ Cset)
    (isCostBounded_hetMulti_cost _ κ Cset _ q s.1) s.2

private theorem isExtQueryBounded_randSFEHonestSim (n : ℕ) (wIn wRand : ℕ → ℕ)
    (κ : ℕ) (Cset : Finset (Fin n)) :
    (randSFEHonestSim n wIn wRand κ Cset).IsExtQueryBounded 1 := fun q s =>
  (OracleComp.isCostBounded_run_lift_map s).mpr
    (ProbOracleComp.isCostBounded_query (fun _ => 1) (randSFESimQuery (wIn κ) (wRand κ) q))

private theorem isCostBounded_broadcastSim_outer {n : ℕ} (S : WordSignatureScheme) (t : ℕ)
    (cap : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n)) (B : ℕ)
    (q : RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfEUFCMARealQ n))
    (s : (hetMultiHybridSim (In := AuthGMWInput n) (Out := AuthGMWOutput)
      (NetQ := AuthGMWBCNetQ n) (NetR := AuthGMWNetR)
      (authGMWWordSlotSimsOfEUFCMA S n t cap) κ Cset).State) :
    let bcCost : RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfBCBitOTRealQ n) → ℕ :=
      fun | .inr (.inr (.inr (.outer _))) => B | _ => 0
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) bcCost)
      (((hybridSim (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
        (NetQ := Unit) (NetR := Unit)
        (hetMultiHybridSim (authGMWWordSlotSimsOfEUFCMA S n t cap)) κ Cset).handle q).run s)
      (match q with | .inr (.inr (.inr (.outer _))) => B | _ => 0) := by
  intro bcCost
  rcases q with p | ⟨⟩ | aq
  · exact (OracleComp.isCostBounded_run_lift_map s).mpr
      (ProbOracleComp.isCostBounded_query bcCost (.inl p))
  · exact (OracleComp.isCostBounded_run_lift_map s).mpr
      (ProbOracleComp.isCostBounded_query bcCost (.inr (.inl ())))
  · dsimp only [hybridSim, hybridSimMachine, StateT.run, liftSubNet, Functor.map, StateT.map]
    rw [bind_pure_comp]
    have hmap := (OracleComp.isCostBounded_map_iff
      (fun p => ((Sum.inr (Sum.inr p.1) :
        RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfEUFCMARealR n)), p.2))
      (((hetMultiHybridSim (authGMWWordSlotSimsOfEUFCMA S n t cap) κ Cset).handle aq).run s)
      (hetOuterCost B aq)).mpr
        (isCostBounded_hetMulti_cost (authGMWWordSlotSimsOfEUFCMA S n t cap) κ Cset B aq s)
    refine (OracleComp.IsCostBounded.interpret ?_ hmap).mono ?_
    · rintro (k | q')
      · exact OracleComp.IsCostBounded.query (Sum.inl k)
      · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
        have hq := ProbOracleComp.isCostBounded_query
          (spec := netSpec (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfBCBitOTRealQ n))
            (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBCBitOTRealR n)))
          bcCost (Sum.inr (Sum.inr q'))
        rcases q' with _ | nq | ⟨j, sq⟩ <;> exact hq
    · rcases aq with _ | nq | ⟨j, sq⟩ <;> exact Nat.le_refl _

private theorem isCostBounded_gmwSimOfBCBitOT_outer {n : ℕ} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (κ : ℕ) {Cset : Finset (Fin n)} (hC : Cset ≠ Finset.univ)
    (q : RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfBCBitOTRealQ n))
    (s : (maliciousGMWCircuitFamilySimOfBCBitOT n (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit n wIn wRand wOut C) κ Cset).State) :
    ProbOracleComp.IsQueryBounded
      (((maliciousGMWCircuitFamilySimOfBCBitOT n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C) κ Cset).handle q).run s)
      (match q with
       | .inr (.inr (.inr (.outer _))) => randSFESimOfEUFCMAExtBound Cset
       | _ => 0) := by
  refine isCostBounded_comp_run (M := maliciousGMWCircuitFamilySim n _ wOut _ κ Cset)
    (isCostBounded_gmwFamilySim _ wOut _ κ Cset) ?_ s.2
  rcases q with p' | ⟨⟩ | aq
  · exact ((OracleComp.isCostBounded_run_lift_map s.1).mpr
      (ProbOracleComp.isCostBounded_query (gmwFamilyRealCost Cset) (Sum.inl p'))).mono
      (Nat.zero_le _)
  · exact ((OracleComp.isCostBounded_run_lift_map s.1).mpr
      (ProbOracleComp.isCostBounded_query (gmwFamilyRealCost Cset) (Sum.inr (.inl ())))).mono
      (Nat.zero_le _)
  · refine isCostBounded_liftSubNet_of_cost (gmwFamilyRealCost_le_gmwWeights Cset)
      ((isCostBounded_authGMWWordSimOfBCBitOT _ κ Cset aq s.1).bind_pure.mono ?_)
    rcases aq with _ | _ | _ <;> simp [hetOuterCost, randSFESimOfEUFCMAExtBound, hC]

private theorem isCostBounded_gmwSimOfEUFCMA_outer (S : WordSignatureScheme) {n : ℕ} (t : ℕ)
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (κ : ℕ) {Cset : Finset (Fin n)} (hC : Cset ≠ Finset.univ)
    (q : RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfEUFCMARealQ n))
    (s : (maliciousGMWCircuitFamilySimOfEUFCMA S n t (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit n wIn wRand wOut C) κ Cset).State) :
    ProbOracleComp.IsQueryBounded
      (((maliciousGMWCircuitFamilySimOfEUFCMA S n t (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C) κ Cset).handle q).run s)
      (match q with
       | .inr (.inr (.inr (.outer _))) => randSFESimOfEUFCMAExtBound Cset
       | _ => 0) :=
  isCostBounded_comp_run (M := maliciousGMWCircuitFamilySimOfBCBitOT n _ wOut _ κ Cset)
    (isCostBounded_gmwSimOfBCBitOT_outer wIn wRand wOut C κ hC)
    (isCostBounded_broadcastSim_outer S t _ κ Cset (randSFESimOfEUFCMAExtBound Cset) q s.1) s.2

/-! ### Public query-count theorems -/

/-- Each activation of `maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA` makes at most `2` external
queries (private coins uncharged), reusing `UC.hybridSim_isExtQueryBounded` and
`isQueryBounded_authGMWWordSlotSimsOfEUFCMA`. -/
theorem isExtQueryBounded_randSFEOfEUFCMA_broadcastSim (S : WordSignatureScheme) {n : ℕ} (t : ℕ)
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) :
    (maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA S n t (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit n wIn wRand wOut C) κ Cset).IsExtQueryBounded 2 :=
  (hybridSim_isExtQueryBounded
    (isQueryBounded_authGMWWordSlotSimsOfEUFCMA S t _ κ)).mono (by decide)

/-- When some party is honest (`Cset ≠ Finset.univ`), the intermediate simulator
`hybridSim (maliciousGMWCircuitFamilySimOfEUFCMA …)` mapping `randSFEProtocolOfEUFCMA` to the
coin-sharing hybrid `randSFEProtocol` makes at most `randSFESimOfEUFCMAExtBound Cset` external
queries per activation. -/
theorem isExtQueryBounded_randSFEOfEUFCMA_midSim (S : WordSignatureScheme) {n : ℕ} (t : ℕ)
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (κ : ℕ) {Cset : Finset (Fin n)} (hC : Cset ≠ Finset.univ) :
    (hybridSim (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
      (NetQ := Unit) (NetR := Unit)
      (maliciousGMWCircuitFamilySimOfEUFCMA S n t (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C)) κ Cset).IsExtQueryBounded
      (randSFESimOfEUFCMAExtBound Cset) := by
  have h1 : 1 ≤ randSFESimOfEUFCMAExtBound Cset := by
    simp only [randSFESimOfEUFCMAExtBound, hC, ↓reduceIte]
    split_ifs <;> omega
  refine (hybridSim_isExtQueryBounded (tS := randSFESimOfEUFCMAExtBound Cset) fun q s =>
    (isCostBounded_gmwSimOfEUFCMA_outer S t wIn wRand wOut C κ hC q s).mono ?_).mono
    (max_le le_rfl h1)
  cases q with
  | inr x =>
    cases x with
    | inr y =>
      cases y with
      | inr z =>
        cases z with
        | outer _ => exact le_rfl
        | sub _ _ => exact Nat.zero_le _
      | inl _ => exact Nat.zero_le _
    | inl _ => exact Nat.zero_le _
  | inl _ => exact Nat.zero_le _

/-- **Subroutine-query collapse:** every nested Dolev-Strong, commitment, multiplication, or bit-OT
subroutine activation of `randSFESimOfEUFCMA` emits `0` external queries to `fsfeRandCircuitFamily`,
for every `S`, `n`, `t`, circuit family, `κ`, corruption set, and simulator state. -/
theorem isQueryBounded_randSFESimOfEUFCMA_sub_zero (S : WordSignatureScheme) (n t : ℕ)
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) (j : Fin (pairCount n + 2))
    (sq : RoutedNetQ n (AuthGMWBCSubIn n j) (AuthGMWOfEUFCMASubBackQ n j))
    (s : (randSFESimOfEUFCMA S n t wIn wRand wOut C κ Cset).State) :
    ProbOracleComp.IsQueryBounded
      (((randSFESimOfEUFCMA S n t wIn wRand wOut C κ Cset).handle
        (.inr (.inr (.inr (.inr (.inr (.sub j sq))))))).run s) 0 := by
  revert s
  by_cases hC : Cset = Finset.univ
  · have hS : randSFESimOfEUFCMA S n t wIn wRand wOut C κ Cset =
        localSim (randSFEProtocolOfEUFCMA S n t wIn wRand wOut C) κ Cset := ite_eq_left hC
    rw [hS]
    exact fun _ => ProbOracleComp.IsQueryBounded.sample _
  · have hS : randSFESimOfEUFCMA S n t wIn wRand wOut C κ Cset =
        compSim (randSFEHonestSim n wIn wRand)
          (hybridSim (maliciousGMWCircuitFamilySimOfEUFCMA S n t (fun κ => wIn κ + wRand κ) wOut
            (xorRandCircuit n wIn wRand wOut C))) κ Cset := ite_eq_right hC
    rw [hS]
    rintro ⟨sM, sH⟩
    have hg : ProbOracleComp.IsQueryBounded
        (((maliciousGMWCircuitFamilySimOfEUFCMA S n t (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit n wIn wRand wOut C) κ Cset).handle
          (.inr (.inr (.inr (.sub j sq))))).run sM) 0 :=
      isCostBounded_gmwSimOfEUFCMA_outer S t wIn wRand wOut C κ hC
        (.inr (.inr (.inr (.sub j sq)))) sM
    exact isCostBounded_comp_run (M := randSFEHonestSim n wIn wRand κ Cset)
      (isExtQueryBounded_randSFEHonestSim n wIn wRand κ Cset)
      (isExtQueryBounded_liftSubNet hg.bind_pure) sH

/-- Each activation of `randSFESimOfEUFCMA` makes at most `randSFESimOfEUFCMAExtBound Cset` external
queries, for every `S`, `n` (including `0`), `t`, circuit family, `κ`, and static corruption set
`Cset`, without assuming `S.EUFCMA`. -/
theorem isExtQueryBounded_randSFESimOfEUFCMA (S : WordSignatureScheme) (n t : ℕ)
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) :
    (randSFESimOfEUFCMA S n t wIn wRand wOut C κ Cset).IsExtQueryBounded
      (randSFESimOfEUFCMAExtBound Cset) := by
  dsimp only [randSFESimOfEUFCMA, fullCorruptionSim]
  by_cases hC : Cset = Finset.univ
  · simp only [hC, ↓reduceIte, randSFESimOfEUFCMAExtBound]
    exact fun _ _ => ProbOracleComp.IsQueryBounded.sample _
  · simp only [hC, ↓reduceIte]
    exact ((isExtQueryBounded_randSFEOfEUFCMA_midSim S t wIn wRand wOut C κ hC).comp
      (isExtQueryBounded_randSFEHonestSim n wIn wRand κ Cset)).mono (Nat.mul_one _).le

/-! ### Honest-branch `.abort` reduction -/

private theorem hetMultiHybridSim_handle_outer_bc {n m : ℕ} {OQ NR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    (S : (j : Fin m) → Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j))
      (RoutedNetR (SubOut j) (NR₁ j)) (RoutedNetQ n (SubIn j) (NQ₂ j))
      (RoutedNetR (SubOut j) (NR₂ j)))
    (κ : ℕ) (Cset : Finset (Fin n)) (nq : OQ) :
    ∀ s, ((hetMultiHybridSim (In := AuthGMWInput n) (Out := AuthGMWOutput)
        (NetQ := OQ) (NetR := NR) S κ Cset).handle (.inr (.outer nq))).run s =
      (fun r => (outerReply r, s)) <$> ProbOracleComp.query (.inr (.outer nq)) := by
  rw [hetMultiHybridSim_eq_pkg]
  exact StateT.run_lift_map outerReply _

private theorem authGMWSimWordOfBC_handle_abort {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    {Cset : Finset (Fin n)} (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ) :
    ∀ s : (authGMWSimWordOfBC n cap κ Cset).State,
      ∃ s', ((authGMWSimWordOfBC n cap κ Cset).handle (.inr (.outer (.step .abort)))).run s =
        (fun res => (Sum.inr (Sum.inl res.1), res.2)) <$>
          (queryNet (.inr .abort) >>= fun _ => pure (AuthGMWNetR.ack, s')) := by
  have hpiv : (pivot? Cset).isNone = false := by
    simp [pivot?, Finset.sdiff_nonempty.mpr fun hs =>
      hneU (Finset.eq_univ_of_forall fun i => hs (Finset.mem_univ i))]
  rcases n with _ | _ | m
  · exact Fin.elim0 hne0.choose
  · obtain ⟨i, hi⟩ := hne0
    exact (hneU (Finset.eq_univ_of_forall fun j => by
      rwa [Fin.eq_zero j, ← Fin.eq_zero i])).elim
  · intro s
    have hrel : ((authGMWBCRelay (m + 2) cap κ Cset).handle
        (.inr (.outer (.step .abort)))).run s.1 =
        (fun _ => (Sum.inr (Sum.inl AuthGMWNetR.ack), s.1)) <$>
          ProbOracleComp.query (.inr (.outer .abort)) := by
      simp only [authGMWBCRelay, StateT.run, relayOuter, AuthGMWNetQ.bcKey, relayPrivate,
        privateRead?, relayCall, map_eq_pure_bind, bind_assoc, pure_bind]
    have hab : ((authGMWSimWord (m + 2) cap κ Cset).handle (.inr (.outer .abort))).run s.2 =
        (fun res => (Sum.inr (Sum.inl res.1), res.2)) <$>
          (queryNet (.inr .abort) >>= fun _ =>
            pure (AuthGMWNetR.ack, { s.2 with st := s.2.st.setAbortAll Cset })) := by
      dsimp only [authGMWSimWord, handleWord, simNetWord, simAbortWord, AuthGMWSim.qIdealBack,
        StateT.run]
      rw [ite_eq_left hne0, ite_eq_right (by simp [hpiv])]
      simp only [map_eq_pure_bind, bind_assoc, pure_bind]
      exact congrArg _ (funext fun r => by rcases r with _ | _ <;> rfl)
    refine ⟨(s.1, { s.2 with st := s.2.st.setAbortAll Cset }), ?_⟩
    change Equiv.prodAssoc _ _ _ <$> (authGMWSimWord (m + 2) cap κ Cset).runFrom
      (((authGMWBCRelay (m + 2) cap κ Cset).handle (.inr (.outer (.step .abort)))).run s.1) s.2 = _
    rw [hrel]
    simp only [map_eq_pure_bind, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure,
      bind_assoc, pure_bind, hab]
    rfl

private theorem maliciousGMWSimOfBCBitOT_handle_abort {n : ℕ}
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (κ : ℕ) {Cset : Finset (Fin n)} (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ)
    (sTail : (authGMWWordTailSimOfBCBitOT n
      (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C)) κ Cset).State)
    (sSW : (authGMWSimWordOfBC n
      (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C)) κ Cset).State)
    (sD : (maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit n wIn wRand wOut C) κ Cset).State) :
    let D := xorRandCircuit n wIn wRand wOut C
    ∃ f : GMWCircuitFamilyIdealR n →
        (maliciousGMWCircuitFamilySimOfBCBitOT n (fun κ => wIn κ + wRand κ) wOut D κ Cset).State,
      ((maliciousGMWCircuitFamilySimOfBCBitOT n (fun κ => wIn κ + wRand κ) wOut D κ Cset).handle
          (.inr (.inr (.inr (.outer (.step .abort)))))).run ((sTail, sSW), sD) =
        queryNet (.inr .query) >>= fun r₁ =>
          queryNet (.inr .abort) >>= fun _ =>
            pure (Sum.inr (Sum.inr (Sum.inr (Sum.inl AuthGMWNetR.ack))), f r₁) := by
  intro D
  let cap := gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut D
  let G := maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut D κ Cset
  obtain ⟨sSW', h3⟩ := authGMWSimWordOfBC_handle_abort cap κ hne0 hneU sSW
  let sA' : (authGMWWordSimOfBCBitOT n cap κ Cset).State := (sTail, sSW')
  have hA : ((authGMWWordSimOfBCBitOT n cap κ Cset).handle (.inr (.outer (.step .abort)))).run
      (sTail, sSW) =
      (fun res => (Sum.inr (Sum.inl res.1), sA')) <$>
        (queryNet (.inr .abort) >>= fun _ => pure (AuthGMWNetR.ack, sSW')) := by
    change Equiv.prodAssoc _ _ _ <$> (authGMWSimWordOfBC n cap κ Cset).runFrom
      (((authGMWWordTailSimOfBCBitOT n cap κ Cset).handle
        (.inr (.outer (.step .abort)))).run sTail) sSW = _
    dsimp only [authGMWWordTailSimOfBCBitOT] at sTail ⊢
    rw [hetMultiHybridSim_handle_outer_bc, Machine.runFrom_map, Machine.runFrom_query, h3]
    simp only [map_eq_pure_bind, bind_assoc, pure_bind]
    rfl
  let updD (r₁ : GMWCircuitFamilyIdealR n) :=
    { ((sD.normalizeCap (gmwCodeCap n (wIn κ + wRand κ) (D κ).code)).syncHonest
        (gmwCodeCap n (wIn κ + wRand κ) (D κ).code) (wIn κ + wRand κ)
        (gmwCodeWireSpec n (wIn κ + wRand κ) (D κ).code)
        (gmwCodePartyOpenWires n (wIn κ + wRand κ) (D κ).code) Cset
        (match r₁ with | .inr (.status st) => st.submitted | _ => fun _ => false)) with
      aborted := true }
  have hG : (G.handle (.inr (.inr (.inr .abort)))).run sD =
      queryNet (.inr .query) >>= fun r₁ =>
        queryNet (.inr .abort) >>= fun _ =>
          pure ((Sum.inr (.inr (.inr .ack)) : GMWCircuitFamilyRealR n), updD r₁) := by
    dsimp only [G, maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run,
      gmwFamilyPollSubmitted]
    rw [ite_eq_right hneU, bind_assoc]
    exact congrArg _ (funext fun r₁ => by
      rcases r₁ with _ | (_ | _) <;> simp only [updD, hne0, ↓reduceIte, pure_bind])
  refine ⟨fun r₁ => (sA', updD r₁), ?_⟩
  let sA : (authGMWWordSimOfBCBitOT n cap κ Cset).State := (sTail, sSW)
  change Equiv.prodAssoc _ _ _ <$> G.runFrom (liftSubNet (((fun r =>
    (Sum.inr (Sum.inr r) : RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBCBitOTRealR n))) <$>
    (authGMWWordSimOfBCBitOT n cap κ Cset).handle (.inr (.outer (.step .abort)))).run sA)) sD = _
  rw [StateT.run_map, (hA : ((authGMWWordSimOfBCBitOT n cap κ Cset).handle _).run sA = _)]
  have hl : liftSubNet (n := n) (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
      (NetQ := Unit) (NetR := Unit)
      ((fun p => ((Sum.inr (Sum.inr p.1) :
        RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfBCBitOTRealR n)), p.2)) <$>
        ((fun res => (Sum.inr (Sum.inl res.1), sA')) <$>
          (queryNet (Sum.inr AuthGMWBackQ.abort) >>= fun _ => pure (AuthGMWNetR.ack, sSW')))) =
      ProbOracleComp.query
          (spec := netSpec (RoutedNetQ n (SFEInput (List Bool))
              (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n)))
            (RoutedNetR (SFEOutput (List Bool))
              (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n))))
          (Sum.inr (Sum.inr (Sum.inr AuthGMWBackQ.abort))) >>= fun _ =>
        pure (Sum.inr (Sum.inr (Sum.inr (Sum.inl AuthGMWNetR.ack))), sA') := by
    simp only [liftSubNet, OracleComp.interpret_bind, OracleComp.interpret_pure, map_bind, map_pure]
    rfl
  rw [hl, Machine.runFrom_bind, Machine.runFrom_query, hG]
  simp only [Machine.runFrom_pure]
  rfl

/-- Two-backdoor-query reduction for the honest-branch simulator of `randSFESimOfEUFCMA` on
`randSFEOfEUFCMAOuterQ (.step .abort)` under partial corruption: the handle step reduces to polling
`(.inr .query)`, emitting `(.inr .abort)`, and returning `.ack` with some post-state `f r₁ r₂`
(leaving the outer EUFCMA slot state unchanged while updating the inner simulator states). -/
theorem randSFEOfEUFCMA_honest_handle_abort (S : WordSignatureScheme) {n : ℕ} (t : ℕ)
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (κ : ℕ) {Cset : Finset (Fin n)} (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ)
    (s : (compSim (randSFEHonestSim n wIn wRand)
      (hybridSim (maliciousGMWCircuitFamilySimOfEUFCMA S n t (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C))) κ Cset).State) :
    ∃ f : GMWCircuitFamilyIdealR n → GMWCircuitFamilyIdealR n →
        (compSim (randSFEHonestSim n wIn wRand)
          (hybridSim (maliciousGMWCircuitFamilySimOfEUFCMA S n t (fun κ => wIn κ + wRand κ) wOut
            (xorRandCircuit n wIn wRand wOut C))) κ Cset).State,
      ((compSim (randSFEHonestSim n wIn wRand)
          (hybridSim (maliciousGMWCircuitFamilySimOfEUFCMA S n t (fun κ => wIn κ + wRand κ) wOut
            (xorRandCircuit n wIn wRand wOut C))) κ Cset).handle
          (randSFEOfEUFCMAOuterQ (.step .abort))).run s =
        queryNet (.inr .query) >>= fun r₁ =>
          queryNet (.inr .abort) >>= fun r₂ =>
            pure (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl .ack))))), f r₁ r₂) := by
  rcases s with ⟨⟨sBC, ⟨⟨sTail, sSW⟩, sD⟩⟩, ⟨⟩⟩
  let D := xorRandCircuit n wIn wRand wOut C
  let cap := gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut D
  have h1 := hetMultiHybridSim_handle_outer_bc (authGMWWordSlotSimsOfEUFCMA S n t cap) κ Cset
    (.step .abort) sBC
  obtain ⟨f, hstep1⟩ := maliciousGMWSimOfBCBitOT_handle_abort wIn wRand wOut C κ hne0 hneU
    sTail sSW sD
  refine ⟨fun r₁ _ => ((sBC, f r₁), PUnit.unit), ?_⟩
  have hstep2 : ((maliciousGMWCircuitFamilySimOfEUFCMA S n t _ wOut D κ Cset).handle
      (.inr (.inr (.inr (.outer (.step .abort)))))).run (sBC, ((sTail, sSW), sD)) =
      queryNet (.inr .query) >>= fun r₁ =>
        queryNet (.inr .abort) >>= fun _ =>
          pure (Sum.inr (Sum.inr (Sum.inr (Sum.inl AuthGMWNetR.ack))), (sBC, f r₁)) := by
    let sBC' : (hetMultiHybridSim (authGMWWordSlotSimsOfEUFCMA S n t cap) κ Cset).State := sBC
    let sM : (maliciousGMWCircuitFamilySimOfBCBitOT n (fun κ => wIn κ + wRand κ) wOut D κ
      Cset).State := ((sTail, sSW), sD)
    change Equiv.prodAssoc _ _ _ <$> (maliciousGMWCircuitFamilySimOfBCBitOT n _ wOut D κ
      Cset).runFrom (liftSubNet (((fun r => (Sum.inr (Sum.inr r) :
        RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfEUFCMARealR n))) <$>
        (hetMultiHybridSim (authGMWWordSlotSimsOfEUFCMA S n t cap) κ Cset).handle
          (.inr (.outer (.step .abort)))).run sBC')) sM = _
    rw [StateT.run_map,
      (h1 : ((hetMultiHybridSim (authGMWWordSlotSimsOfEUFCMA S n t cap) κ Cset).handle _).run
        sBC' = _)]
    simp only [liftSubNet, Functor.map_map, OracleComp.interpret_map]
    change Equiv.prodAssoc _ _ _ <$> (maliciousGMWCircuitFamilySimOfBCBitOT n _ wOut D κ
      Cset).runFrom ((fun a => (Sum.inr (Sum.inr (outerReply (subReply a))), sBC')) <$>
        ProbOracleComp.query (Sum.inr (Sum.inr (Sum.inr
          (HetMultiNetQ.outer (AuthGMWBCNetQ.step AuthGMWNetQ.abort)))))) sM = _
    rw [Machine.runFrom_map, Machine.runFrom_query,
      (hstep1 : ((maliciousGMWCircuitFamilySimOfBCBitOT n _ wOut D κ Cset).handle _).run sM = _)]
    simp only [map_bind, map_pure]
    rfl
  let sE : (maliciousGMWCircuitFamilySimOfEUFCMA S n t (fun κ => wIn κ + wRand κ) wOut D κ
    Cset).State := (sBC, ((sTail, sSW), sD))
  change Equiv.prodAssoc _ _ _ <$> (randSFEHonestSim n wIn wRand κ Cset).runFrom
    (liftSubNet (((fun r => (Sum.inr (Sum.inr r) :
      RoutedNetR (SFEOutput (List Bool)) (RandSFEOfEUFCMANetR n))) <$>
      (maliciousGMWCircuitFamilySimOfEUFCMA S n t _ wOut D κ Cset).handle
        (.inr (.inr (.inr (.outer (.step .abort)))))).run sE)) PUnit.unit = _
  rw [StateT.run_map,
    (hstep2 : ((maliciousGMWCircuitFamilySimOfEUFCMA S n t _ wOut D κ Cset).handle _).run sE = _)]
  simp only [liftSubNet, map_eq_pure_bind]
  rfl

end Cslib.Crypto.Protocols.UC

end
