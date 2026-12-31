/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.OfDolevStrong
import CslibFrontier.Crypto.Protocols.UC.ComposeStepConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState.QueryBounds
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.Budgets
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT

/-!
# External-Query Budgets for Threshold Dolev–Strong Randomized SFE Simulators

Proves the exact worst-case per-activation external-query budgets of `randSFESimOfDolevStrong` and
`randSFESimOfDolevStrongBitOT` (and their intermediate `hybridSim` layers over `randSFEProtocol`),
plus zero-query collapse on every nested subroutine activation. Pre-state sharpness and
outer-query reductions live in `RandSFE.TypedPushPolyTimeDolevStrong.Sharpness`.

## Model and scope

Original library infrastructure for the fixed-`(n, t)`,
single-session, static-corruption, pull-based simulators `randSFESimOfDolevStrong` and
`randSFESimOfDolevStrongBitOT` (all `n : ℕ` including `0`, all `t : ℕ`, arbitrary widths and
circuit families, no hardness assumptions).

* **Subroutine-query collapse:** `authGMWBCRelay` and `relayOne` answer slot `0` locally via
  `relayBroadcast` (`0` external queries) and forward tail slots to `authGMWSimWord` (`0` external
  queries). Both `singleSlotSim` and `hetMultiHybridSim` keep `.sub` traffic inside `.sub`, so
  both simulators emit `0` external queries on every nested Dolev–Strong, commitment,
  multiplication, or bit-OT activation without unfolding `multiDSWordSim`, `multiHComSimWord`,
  `hCom2BitOTSimWord`, or `hComMulWordSimOfBitOT`.
* **External-query budget:** `randSFESimOfDolevStrongExtBound Cset` equals `0` when
  `Cset = Finset.univ` (including `n = 0`), `3` when `n = 1, Cset = ∅` (`relay1OpenReady` queries
  `queryWire`, `queryOpen`, and `startOpen`), `2` when `n ≥ 2, Cset = ∅`, and `2 * Cset.card + 4`
  for every nonempty proper `Cset`, independent of `κ`, `t`, widths, and `C`. For `n ≠ 1`,
  `relaySyncPeers` calls `simStartOpenWord` only on corrupted parties (`0` external queries), so
  `.sendOpen` stays within `2 * Cset.card + 4`.
* **Total sampling-call bounds omitted:** `Machine.IsBounded` is omitted because `multiHComSimWord`
  is not `@[expose]` and exports no public `IsBounded` lemma.

## Main definitions

* `Cslib.Crypto.Protocols.UC.randSFESimOfDolevStrongExtBound`
* `Cslib.Crypto.Protocols.UC.randSFEOfDolevStrongOuterQ`,
  `Cslib.Crypto.Protocols.UC.randSFEOfDolevStrongBitOTOuterQ`

## Main results

* `isExtQueryBounded_randSFEOfDolevStrong_midSim`,
  `isExtQueryBounded_randSFEOfDolevStrongBitOT_midSim`
* `isQueryBounded_randSFESimOfDolevStrong_sub_zero`,
  `isQueryBounded_randSFESimOfDolevStrongBitOT_sub_zero`
* `isExtQueryBounded_randSFESimOfDolevStrong`, `isExtQueryBounded_randSFESimOfDolevStrongBitOT`

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3, as context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability AuthGMWSimWordState AuthGMWBCRelay
open AuthGMWSim (IdealNetSpec forCorrupt)

/-- Worst-case per-activation external-query budget of `randSFESimOfDolevStrong` and
`randSFESimOfDolevStrongBitOT`: `0` when `Cset = Finset.univ` (including `n = 0`), `3` when
`n = 1, Cset = ∅`, `2` when `n ≥ 2, Cset = ∅`, and `2 * Cset.card + 4` otherwise. -/
@[expose] def randSFESimOfDolevStrongExtBound {n : ℕ} (Cset : Finset (Fin n)) : ℕ :=
  if Cset = Finset.univ then 0
  else if Cset = ∅ then if n = 1 then 3 else 2
  else 2 * Cset.card + 4

/-- Embed an outer `AuthGMWNetQ n` query into `randSFEProtocolOfDolevStrong`'s real network. -/
@[expose] def randSFEOfDolevStrongOuterQ {n : ℕ} (nq : AuthGMWNetQ n) :
    RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfDolevStrongNetQ n) :=
  .inr (.inr (.inr (.inr (.inr (.outer (.step nq))))))

/-- Embed an outer `AuthGMWNetQ n` query into `randSFEProtocolOfDolevStrongBitOT`'s real net. -/
@[expose] def randSFEOfDolevStrongBitOTOuterQ {n : ℕ} (nq : AuthGMWNetQ n) :
    RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfDolevStrongBitOTNetQ n) :=
  .inr (.inr (.inr (.inr (.inr (.outer (.step nq))))))

private def dsGmwWeights {n : ℕ} (Cset : Finset (Fin n)) : QueryWeights where
  coin := 0
  vote := 1
  partyQueryOpen := 2
  backQuery := 1
  deliverWire := 1
  deliverOpen := Cset.card + 2
  abort := 2

private theorem dsGmwWeights_ideal {n : ℕ} (Cset : Finset (Fin n)) :
    (dsGmwWeights Cset).ideal = authGMWIdealCost Cset := by
  funext q
  rcases q with ⟨_, x⟩ | bq
  · cases x <;> rfl
  · cases bq <;> rfl

private def dsNetCost {n : ℕ} (isOne : Bool) (Cset : Finset (Fin n)) : AuthGMWNetQ n → ℕ
  | .initZero _ | .finishInputShare _ _ | .finishAndShare _ _ | .sacOpenV _ _ _
  | .sacVerify _ _ _ | .syncCommitMask _ | .syncChallenge _ _ | .syncRespond _ _
  | .syncVerify _ => 0
  | .startOpen _ _ _ => if isOne then 3 else 1
  | .sendOpen _ _ _ => if Cset = ∅ then 0 else 2 * Cset.card + 4
  | _ => if Cset = ∅ then 2 else 2 * Cset.card + 4

private def dsBcOuterCost {n : ℕ} {SubQ : Fin (pairCount n + 2) → Type} (Cset : Finset (Fin n)) :
    RoutedNetQ n (AuthGMWInput n) (HetMultiNetQ (pairCount n + 2) (AuthGMWBCNetQ n) SubQ) → ℕ
  | .inr (.outer (.step q)) => dsNetCost (decide (n = 1)) Cset q
  | _ => 0

private def dsRealNetCost {n : ℕ} (Cset : Finset (Fin n)) : AuthGMWRealQ n → ℕ
  | .inr (.outer (.startOpen i _ _)) => if i ∈ Cset then 0 else 1
  | .inr (.outer nq) => dsNetCost false Cset nq
  | _ => 0

private abbrev dsBaseB {n : ℕ} (Cset : Finset (Fin n)) : ℕ :=
  if Cset = ∅ then if n = 1 then 3 else 2 else 2 * Cset.card + 4

private theorem dsBcOuterCost_le_baseB {n : ℕ} {SubQ : Fin (pairCount n + 2) → Type}
    (Cset : Finset (Fin n))
    (q : RoutedNetQ n (AuthGMWInput n) (HetMultiNetQ (pairCount n + 2) (AuthGMWBCNetQ n) SubQ)) :
    dsBcOuterCost Cset q ≤ dsBaseB Cset := by
  rcases q with _ | (⟨q⟩ | _) | _
  · exact Nat.zero_le _
  · cases q <;> dsimp only [dsBcOuterCost, dsNetCost, dsBaseB] <;>
      by_cases h1 : n = 1 <;> by_cases hE : Cset = ∅ <;>
      simp only [h1, hE, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;> omega
  · exact Nat.zero_le _
  · exact Nat.zero_le _

private theorem dsCost_hetSub_map {n m : ℕ} {O : Type} {SubQ : Fin m → Type}
    {R α : Type} {cost : RoutedNetQ n (AuthGMWInput n) (HetMultiNetQ m O SubQ) → ℕ}
    (hsub : ∀ j q, cost (.inr (.sub j q)) = 0) (j : Fin m) (q : SubQ j) (f : R → α) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
      (f <$> ProbOracleComp.query (spec := netSpec _ R) (Sum.inr (.sub j q))) 0 :=
  ((OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.isCostBounded_query cost (Sum.inr (.sub j q)))).mono (hsub j q).le

private theorem dsCost_hetMulti_outer {n : ℕ}
    {NQ₁ NR₁ NQ₂ NR₂ : Fin (pairCount n + 2) → Type}
    (S : (j : Fin (pairCount n + 2)) →
      Adversary n (RoutedNetQ n (AuthGMWBCSubIn n j) (NQ₁ j))
        (RoutedNetR (AuthGMWBCSubOut n j) (NR₁ j))
        (RoutedNetQ n (AuthGMWBCSubIn n j) (NQ₂ j))
        (RoutedNetR (AuthGMWBCSubOut n j) (NR₂ j)))
    (κ : ℕ) (Cset : Finset (Fin n)) :
    ∀ q s, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (dsBcOuterCost Cset))
      (((hetMultiHybridSim (In := AuthGMWInput n) (Out := AuthGMWOutput)
        (NetQ := AuthGMWBCNetQ n) (NetR := AuthGMWNetR) S κ Cset).handle q).run s)
      (dsBcOuterCost Cset q) := by
  let cost₂ := dsBcOuterCost (SubQ := fun i => RoutedNetQ n (AuthGMWBCSubIn n i) (NQ₂ i)) Cset
  rw [hetMultiHybridSim_apply]
  rintro (p | nq | ⟨j, sq⟩) s
  · exact (OracleComp.isCostBounded_run_lift_map s).mpr
      (ProbOracleComp.isCostBounded_query cost₂ (Sum.inl p))
  · dsimp only [dsBcOuterCost]
    exact (OracleComp.isCostBounded_run_lift_map s).mpr
      ((ProbOracleComp.isCostBounded_query cost₂ (Sum.inr (.outer nq))).mono (by cases nq <;> rfl))
  · refine (OracleComp.IsCostBounded.of_forall_cost_eq_zero (cost := fun _ => 0)
      (fun _ => rfl) _).interpret fun q' => ?_
    rcases q' with k | q'
    · exact OracleComp.IsCostBounded.query (Sum.inl k)
    · exact dsCost_hetSub_map (cost := cost₂) (fun _ _ => rfl) j q' _

private theorem dsCost_singleSlot_outer {n : ℕ} {NQ₁₀ NR₁₀ : Type}
    {TNQ TNR : Fin (pairCount n + 1) → Type}
    (S₀ : Adversary n (RoutedNetQ n (AuthGMWBCSubIn n 0) NQ₁₀)
      (RoutedNetR (AuthGMWBCSubOut n 0) NR₁₀)
      (RoutedNetQ n (AuthGMWBCSubIn n 0) (MultiBCBackQ n))
      (RoutedNetR (AuthGMWBCSubOut n 0) (BroadcastBackR n (List Bool))))
    (κ : ℕ) (Cset : Finset (Fin n)) :
    ∀ q s, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (dsBcOuterCost Cset))
      (((singleSlotSim (SubIn := AuthGMWBCSubIn n) (SubOut := AuthGMWBCSubOut n)
        (TailNQ := TNQ) (TailNR := TNR) (AuthGMWInput n) AuthGMWOutput
        (AuthGMWBCNetQ n) AuthGMWNetR S₀ κ Cset).handle q).run s)
      (dsBcOuterCost Cset q) := by
  let cost₂ := dsBcOuterCost (SubQ := fun i =>
    RoutedNetQ n (AuthGMWBCSubIn n i) (Fin.cases (MultiBCBackQ n) TNQ i)) Cset
  rintro (p | nq | ⟨j, sq⟩) s
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.isCostBounded_query cost₂ (Sum.inl p))
  · dsimp only [dsBcOuterCost]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((ProbOracleComp.isCostBounded_query cost₂ (Sum.inr (.outer nq))).mono (by cases nq <;> rfl))
  · refine Fin.cases (motive := fun j => ∀ sq',
        OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost₂)
          (((singleSlotSim (SubIn := AuthGMWBCSubIn n) (SubOut := AuthGMWBCSubOut n)
            (TailNQ := TNQ) (TailNR := TNR) (AuthGMWInput n) AuthGMWOutput
            (AuthGMWBCNetQ n) AuthGMWNetR S₀ κ Cset).handle (.inr (.sub j sq'))).run s) 0)
      (fun sq₀ => by
        dsimp only [singleSlotSim, Fin.cases_zero, singleSlotLiftSub0]
        refine (OracleComp.IsCostBounded.of_forall_cost_eq_zero (cost := fun _ => 0)
            (fun _ => rfl) _).interpret fun q' => ?_
        rcases q' with k | q₀
        · exact OracleComp.IsCostBounded.query (Sum.inl k)
        · exact dsCost_hetSub_map (cost := cost₂) (fun _ _ => rfl) 0 q₀ _)
      (fun e qₑ => by
        dsimp only [singleSlotSim, Fin.cases_succ]
        exact dsCost_hetSub_map (cost := cost₂) (fun _ _ => rfl) e.succ qₑ _)
      j sq

private theorem dsCost_authGMWSimWord {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n)) (q : AuthGMWRealQ n) (s : AuthGMWSimWordState n) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (authGMWIdealCost Cset))
      (((authGMWSimWord n cap κ Cset).handle q).run s) (dsRealNetCost Cset q) := by
  rw [← dsGmwWeights_ideal Cset]
  refine ((dsGmwWeights Cset).isCostBounded_authGMWSimWord cap κ Cset q s).mono ?_
  rcases q with _ | nq | ⟨j, _⟩
  · exact le_rfl
  · cases nq <;> dsimp only [QueryWeights.real, dsGmwWeights, dsRealNetCost, dsNetCost] <;>
      (try split_ifs) <;> try omega
    all_goals simp_all
  · dsimp only [QueryWeights.real, dsGmwWeights, dsRealNetCost]
    exact Fin.cases (motive := fun j => Fin.cases 0 (fun _ => 0) j ≤ 0) le_rfl (fun _ => le_rfl) j

private theorem dsCost_relay_step {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n)) (q : AuthGMWBCRealQ n) (sR : AuthGMWBCRelayState n) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (dsRealNetCost Cset))
      (((authGMWBCRelay n cap κ Cset).handle q).run sR) (dsBcOuterCost Cset q) := by
  have hcall (rq : AuthGMWCompNetQ n) :
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (dsRealNetCost Cset))
        (relayCall rq) (dsRealNetCost Cset (.inr rq)) :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.isCostBounded_query (spec := netSpec _ _) _ (Sum.inr rq))
  have hpure (b : ℕ) : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (dsRealNetCost Cset))
      (pure sR : ProbOracleComp (RelaySpec n) _) b :=
    (OracleComp.IsCostBounded.pure sR 0).mono (Nat.zero_le b)
  rcases q with _ | (⟨nq⟩ | _) | ⟨j, sq⟩
  · exact .pure _ 0
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    dsimp only [relayOuter, dsBcOuterCost]
    cases nq <;> dsimp only [AuthGMWNetQ.bcKey, relayEstablish, relayPrivate, privateRead?,
      dsNetCost] <;> try exact (hcall _).bind_pure
    · split <;> try exact hpure _
      refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      cases (sR.view _).get _ with
      | some _ => exact .pure _ 0
      | none => exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hcall _)
    · split <;> try exact hpure _
      refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      cases (sR.view _).get _ with
      | some _ => exact .pure _ 0
      | none =>
        split_ifs
        · refine (hcall _).bind_zero_right fun _ => ?_
          exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hcall _)
        · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
    · rename_i sk
      split <;> try exact hpure _
      cases (sR.view sk.verifier).syncChallenge.lookup sk <;> try exact hpure _
      cases (sR.view sk.verifier).syncResponse.lookup sk <;> try exact hpure _
      exact (hcall _).bind_zero_right fun _ => (hcall _).bind_pure
    · split <;> try exact hpure _
      refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      cases (sR.view _).get _ with
      | some _ => exact (OracleComp.IsCostBounded.pure _ 0).mono (by omega)
      | none =>
        split <;> try exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
        cases openProbe? _ _ with
        | none => exact (OracleComp.IsCostBounded.pure _ 0).mono (by omega)
        | some _ =>
          refine ((hcall _).bind fun _ => (hcall _).bind_pure).mono ?_
          dsimp only [dsRealNetCost]
          split_ifs <;> omega
    · rename_i _ w r
      split <;> try exact hpure _
      have hp : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (dsRealNetCost Cset))
          (relaySyncPeers Cset fun j => .startOpen j w r) 0 := by
        simpa only [relaySyncPeers, Nat.mul_zero] using isCostBounded_foldlM_corrupt Cset 0 _
          fun j hj => ((hcall (.outer (.startOpen j w r))).bind_pure).mono
            (by simp [dsRealNetCost, hj])
      exact (hp.bind fun _ => (hcall _).bind_pure).mono
        (by by_cases he : Cset = ∅ <;> simp [he, dsRealNetCost, dsNetCost])
  · exact .pure _ 0
  · exact Fin.cases (fun _ => .pure _ 0) (fun _ _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (hcall _)) j sq

private theorem dsCost_relayOne_step (cap : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin 1)) (q : AuthGMWBCRealQ 1) (sR : Relay1State)
    (sP : (peekSim (authGMWSimWord 1 cap) κ Cset).State) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (authGMWIdealCost Cset))
      (Equiv.prodAssoc _ _ _ <$>
        (peekSim (authGMWSimWord 1 cap) κ Cset).runFrom
          (((relayOne cap κ Cset).handle q).run sR) sP) (dsBcOuterCost Cset q) := by
  have hM : ∀ pq s, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (authGMWIdealCost Cset))
      (((peekSim (authGMWSimWord 1 cap) κ Cset).handle pq).run s)
      (Sum.elim (authGMWIdealCost Cset) (dsRealNetCost Cset) pq) := fun pq s => by
    rcases pq with iq | rq
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (ProbOracleComp.isCostBounded_query (spec := IdealNetSpec 1) (authGMWIdealCost Cset) iq)
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (dsCost_authGMWSimWord cap κ Cset rq s)
  refine isCostBounded_comp_run hM ?_ sP
  have hS (rq : AuthGMWCompNetQ 1) :
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0)
        (Sum.elim (authGMWIdealCost Cset) (dsRealNetCost Cset)))
        (relay1SimCall rq) (dsRealNetCost Cset (.inr rq)) :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.isCostBounded_query (spec := netSpec _ _) _ (Sum.inr (Sum.inr rq)))
  have hB (bq : AuthGMWBackQ 1) :
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0)
        (Sum.elim (authGMWIdealCost Cset) (dsRealNetCost Cset)))
        (relay1BackCall bq) (authGMWIdealCost Cset (.inr bq)) :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.isCostBounded_query (spec := netSpec _ _) _ (Sum.inl (Sum.inr bq)))
  have hpure (b : ℕ) : OracleComp.IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim (authGMWIdealCost Cset) (dsRealNetCost Cset)))
      (pure sR : ProbOracleComp Relay1Spec _) b :=
    (OracleComp.IsCostBounded.pure sR 0).mono (Nat.zero_le b)
  rcases q with _ | (⟨nq⟩ | _) | ⟨j, sq⟩
  · exact .pure _ 0
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    dsimp only [relay1Outer, relay1OpenReady, dsBcOuterCost]
    cases nq <;> dsimp only [AuthGMWNetQ.bcKey, privateRead?, dsNetCost]
    all_goals first
      | exact (hS _).bind_pure
      | exact hpure _
      | (split_ifs <;> exact hpure _)
      | (rw [ite_eq_left (decide_eq_true rfl)]
         split <;> try exact hpure _
         refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
         cases (sR.base.view 0).get (.openReady 0 _ 0) with
         | some _ => exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
         | none => exact ((hB _).bind fun _ => (hB _).bind fun _ => (hS _).bind_pure).mono (by
             simp only [authGMWIdealCost, dsRealNetCost]
             split_ifs <;> omega))
  · exact .pure _ 0
  · exact Fin.cases (fun _ => .pure _ 0) (fun _ _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (hS _)) j sq

private theorem dsCost_authGMWWordSimOfDS {n : ℕ} (t : ℕ) (cap : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n)) (q : AuthGMWOfDolevStrongRealQ n)
    (s : (authGMWWordSimOfDolevStrong n t cap κ Cset).State) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (authGMWIdealCost Cset))
      (((authGMWWordSimOfDolevStrong n t cap κ Cset).handle q).run s) (dsBcOuterCost Cset q) := by
  have hBC : ∀ (qb : AuthGMWBCRealQ n) (sb : (authGMWSimWordOfBC n cap κ Cset).State),
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (authGMWIdealCost Cset))
        (((authGMWSimWordOfBC n cap κ Cset).handle qb).run sb) (dsBcOuterCost Cset qb) :=
    match n with
    | 0 => fun qb sb => isCostBounded_comp_run (M := authGMWSimWord 0 cap κ Cset)
        (dsCost_authGMWSimWord cap κ Cset) (dsCost_relay_step cap κ Cset qb sb.1) sb.2
    | m + 2 => fun qb sb => isCostBounded_comp_run (M := authGMWSimWord (m + 2) cap κ Cset)
        (dsCost_authGMWSimWord cap κ Cset) (dsCost_relay_step cap κ Cset qb sb.1) sb.2
    | 1 => fun qb sb => dsCost_relayOne_step cap κ Cset qb sb.1 sb.2
  exact isCostBounded_comp_run (M := authGMWSimWordOfBC n cap κ Cset) hBC
    (dsCost_singleSlot_outer (DolevStrong.multiDSWordSim n t (authGMWBCCap n cap) multiBCBitMsgCap)
      κ Cset q s.1) s.2

private theorem dsCost_authGMWWordSimOfDSBitOT {n : ℕ} (t : ℕ) (cap : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n)) (q : AuthGMWOfDolevStrongBitOTRealQ n)
    (s : (authGMWWordSimOfDolevStrongBitOT n t cap κ Cset).State) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (authGMWIdealCost Cset))
      (((authGMWWordSimOfDolevStrongBitOT n t cap κ Cset).handle q).run s) (dsBcOuterCost Cset q) :=
  isCostBounded_comp_run (M := authGMWWordSimOfDolevStrong n t cap κ Cset)
    (dsCost_authGMWWordSimOfDS t cap κ Cset)
    (dsCost_hetMulti_outer _ κ Cset q s.1) s.2

private theorem dsExt_honestSim (n : ℕ) (wIn wRand : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n)) :
    (randSFEHonestSim n wIn wRand κ Cset).IsExtQueryBounded 1 := fun q s =>
  (OracleComp.isCostBounded_run_lift_map s).mpr
    (ProbOracleComp.isCostBounded_query (fun _ => 1) (randSFESimQuery (wIn κ) (wRand κ) q))

private theorem dsExt_midSim_of {n : ℕ} {NQ NR : Type} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (S : (cap : ℕ → ℕ) → Adversary n
      (RoutedNetQ n (AuthGMWInput n) NQ) (RoutedNetR AuthGMWOutput NR)
      (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR n)))
    (κ : ℕ) {Cset : Finset (Fin n)} (hC : Cset ≠ Finset.univ)
    (hS : ∀ q s, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (authGMWIdealCost Cset))
      (((S (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C)) κ Cset).handle q).run s) (dsBaseB Cset)) :
    (hybridSim (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
      (NetQ := Unit) (NetR := Unit)
      (maliciousGMWCircuitFamilyComposeSim n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C) S) κ Cset).IsExtQueryBounded
      (randSFESimOfDolevStrongExtBound Cset) := by
  have h1 : 1 ≤ dsBaseB Cset := by
    dsimp only [dsBaseB]
    split_ifs <;> omega
  rw [show randSFESimOfDolevStrongExtBound Cset = dsBaseB Cset by
    simp [randSFESimOfDolevStrongExtBound, dsBaseB, hC]]
  refine (hybridSim_isExtQueryBounded (tS := dsBaseB Cset) fun q s => ?_).mono (max_le le_rfl h1)
  refine isCostBounded_comp_run (M := maliciousGMWCircuitFamilySim n _ wOut _ κ Cset)
    (isCostBounded_gmwFamilySim _ wOut _ κ Cset) ?_ s.2
  rcases q with p' | ⟨⟩ | aq
  · exact ((OracleComp.isCostBounded_run_lift_map s.1).mpr
      (ProbOracleComp.isCostBounded_query (gmwFamilyRealCost Cset) (Sum.inl p'))).mono
      (Nat.zero_le _)
  · exact ((OracleComp.isCostBounded_run_lift_map s.1).mpr
      (ProbOracleComp.isCostBounded_query (gmwFamilyRealCost Cset) (Sum.inr (Sum.inl ())))).mono
      (Nat.zero_le _)
  · exact isCostBounded_liftSubNet_of_cost (fun _ => by simp [gmwFamilyRealCost, hC])
      ((hS aq s.1).bind_pure)

/-- When `Cset ≠ Finset.univ`, the intermediate `hybridSim` mapping `randSFEProtocolOfDolevStrong`
to `randSFEProtocol` emits at most `randSFESimOfDolevStrongExtBound Cset` external queries. -/
theorem isExtQueryBounded_randSFEOfDolevStrong_midSim {n : ℕ} (t : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (κ : ℕ) {Cset : Finset (Fin n)} (hC : Cset ≠ Finset.univ) :
    (hybridSim (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
      (NetQ := Unit) (NetR := Unit)
      (maliciousGMWCircuitFamilySimOfDolevStrong n t (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C)) κ Cset).IsExtQueryBounded
      (randSFESimOfDolevStrongExtBound Cset) :=
  dsExt_midSim_of wIn wRand wOut C (authGMWWordSimOfDolevStrong n t) κ hC fun q s =>
    (dsCost_authGMWWordSimOfDS t _ κ Cset q s).mono (dsBcOuterCost_le_baseB Cset q)

/-- When `Cset ≠ Finset.univ`, the intermediate `hybridSim` mapping
`randSFEProtocolOfDolevStrongBitOT` to `randSFEProtocol` emits at most
`randSFESimOfDolevStrongExtBound Cset` external queries. -/
theorem isExtQueryBounded_randSFEOfDolevStrongBitOT_midSim {n : ℕ} (t : ℕ)
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (κ : ℕ) {Cset : Finset (Fin n)} (hC : Cset ≠ Finset.univ) :
    (hybridSim (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
      (NetQ := Unit) (NetR := Unit)
      (maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C)) κ Cset).IsExtQueryBounded
      (randSFESimOfDolevStrongExtBound Cset) :=
  dsExt_midSim_of wIn wRand wOut C (authGMWWordSimOfDolevStrongBitOT n t) κ hC fun q s =>
    (dsCost_authGMWWordSimOfDSBitOT t _ κ Cset q s).mono (dsBcOuterCost_le_baseB Cset q)

private theorem dsSubZero_of {n : ℕ} {SubQ : Fin (pairCount n + 2) → Type}
    {NR : Type} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (π : Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (Unit ⊕ RoutedNetQ n (SFEInput (List Bool))
        (Unit ⊕ RoutedNetQ n (AuthGMWInput n)
          (HetMultiNetQ (pairCount n + 2) (AuthGMWBCNetQ n) fun j =>
            RoutedNetQ n (AuthGMWBCSubIn n j) (SubQ j))))
      (Unit ⊕ RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RoutedNetR AuthGMWOutput NR)))
    (S : (cap : ℕ → ℕ) → Adversary n
      (RoutedNetQ n (AuthGMWInput n)
        (HetMultiNetQ (pairCount n + 2) (AuthGMWBCNetQ n) fun j =>
          RoutedNetQ n (AuthGMWBCSubIn n j) (SubQ j)))
      (RoutedNetR AuthGMWOutput NR)
      (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR n)))
    (κ : ℕ) (Cset : Finset (Fin n)) (j : Fin (pairCount n + 2))
    (sq : RoutedNetQ n (AuthGMWBCSubIn n j) (SubQ j))
    (hS : ∀ s, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (authGMWIdealCost Cset))
      (((S (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C)) κ Cset).handle (.inr (.sub j sq))).run s) 0)
    (s : (fullCorruptionSim π
      (compSim (randSFEHonestSim n wIn wRand)
        (hybridSim (maliciousGMWCircuitFamilyComposeSim n (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit n wIn wRand wOut C) S))) κ Cset).State) :
    ProbOracleComp.IsQueryBounded
      (((fullCorruptionSim π
        (compSim (randSFEHonestSim n wIn wRand)
          (hybridSim (maliciousGMWCircuitFamilyComposeSim n (fun κ => wIn κ + wRand κ) wOut
            (xorRandCircuit n wIn wRand wOut C) S))) κ Cset).handle
        (.inr (.inr (.inr (.inr (.inr (.sub j sq))))))).run s) 0 := by
  revert s
  by_cases hC : Cset = Finset.univ
  · rw [show fullCorruptionSim π _ κ Cset = localSim π κ Cset from ite_eq_left hC]
    exact fun _ => ProbOracleComp.IsQueryBounded.sample _
  · rw [show fullCorruptionSim π _ κ Cset = _ from ite_eq_right hC]
    rintro ⟨⟨sA, sD⟩, sH⟩
    have hg : ProbOracleComp.IsQueryBounded
        (((maliciousGMWCircuitFamilyComposeSim n (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit n wIn wRand wOut C) S κ Cset).handle
          (.inr (.inr (.inr (.sub j sq))))).run (sA, sD)) 0 :=
      isCostBounded_comp_run (M := maliciousGMWCircuitFamilySim n _ wOut _ κ Cset)
        (isCostBounded_gmwFamilySim _ wOut _ κ Cset)
        (isCostBounded_liftSubNet_of_cost (fun _ => by simp [gmwFamilyRealCost, hC])
          (hS sA).bind_pure) sD
    exact isCostBounded_comp_run (M := randSFEHonestSim n wIn wRand κ Cset)
      (dsExt_honestSim n wIn wRand κ Cset) (isExtQueryBounded_liftSubNet hg.bind_pure) sH

/-- **Subroutine-query collapse:** every nested Dolev–Strong, commitment, or multiplication
activation of `randSFESimOfDolevStrong` emits `0` external queries. -/
theorem isQueryBounded_randSFESimOfDolevStrong_sub_zero (n t : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) (j : Fin (pairCount n + 2))
    (sq : RoutedNetQ n (AuthGMWBCSubIn n j) (AuthGMWOfDolevStrongSubBackQ n j))
    (s : (randSFESimOfDolevStrong n t wIn wRand wOut C κ Cset).State) :
    ProbOracleComp.IsQueryBounded
      (((randSFESimOfDolevStrong n t wIn wRand wOut C κ Cset).handle
        (.inr (.inr (.inr (.inr (.inr (.sub j sq))))))).run s) 0 :=
  dsSubZero_of wIn wRand wOut C _ (authGMWWordSimOfDolevStrong n t) κ Cset j sq
    (fun sA => dsCost_authGMWWordSimOfDS t _ κ Cset _ sA) s

/-- **Subroutine-query collapse:** every nested Dolev–Strong, commitment, multiplication, or bit-OT
activation of `randSFESimOfDolevStrongBitOT` emits `0` external queries. -/
theorem isQueryBounded_randSFESimOfDolevStrongBitOT_sub_zero (n t : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) (j : Fin (pairCount n + 2))
    (sq : RoutedNetQ n (AuthGMWBCSubIn n j) (AuthGMWOfDolevStrongBitOTSubBackQ n j))
    (s : (randSFESimOfDolevStrongBitOT n t wIn wRand wOut C κ Cset).State) :
    ProbOracleComp.IsQueryBounded
      (((randSFESimOfDolevStrongBitOT n t wIn wRand wOut C κ Cset).handle
        (.inr (.inr (.inr (.inr (.inr (.sub j sq))))))).run s) 0 :=
  dsSubZero_of wIn wRand wOut C _ (authGMWWordSimOfDolevStrongBitOT n t) κ Cset j sq
    (fun sA => dsCost_authGMWWordSimOfDSBitOT t _ κ Cset _ sA) s

/-- Each activation of `randSFESimOfDolevStrong` emits at most
`randSFESimOfDolevStrongExtBound Cset` external queries. -/
theorem isExtQueryBounded_randSFESimOfDolevStrong (n t : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) :
    (randSFESimOfDolevStrong n t wIn wRand wOut C κ Cset).IsExtQueryBounded
      (randSFESimOfDolevStrongExtBound Cset) := by
  dsimp only [randSFESimOfDolevStrong, fullCorruptionSim]
  by_cases hC : Cset = Finset.univ
  · simp only [hC, ↓reduceIte, randSFESimOfDolevStrongExtBound]
    exact fun _ _ => ProbOracleComp.IsQueryBounded.sample _
  · simp only [hC, ↓reduceIte]
    exact ((isExtQueryBounded_randSFEOfDolevStrong_midSim t wIn wRand wOut C κ hC).comp
      (dsExt_honestSim n wIn wRand κ Cset)).mono (Nat.mul_one _).le

/-- Each activation of `randSFESimOfDolevStrongBitOT` emits at most
`randSFESimOfDolevStrongExtBound Cset` external queries. -/
theorem isExtQueryBounded_randSFESimOfDolevStrongBitOT (n t : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) :
    (randSFESimOfDolevStrongBitOT n t wIn wRand wOut C κ Cset).IsExtQueryBounded
      (randSFESimOfDolevStrongExtBound Cset) := by
  dsimp only [randSFESimOfDolevStrongBitOT, fullCorruptionSim]
  by_cases hC : Cset = Finset.univ
  · simp only [hC, ↓reduceIte, randSFESimOfDolevStrongExtBound]
    exact fun _ _ => ProbOracleComp.IsQueryBounded.sample _
  · simp only [hC, ↓reduceIte]
    exact ((isExtQueryBounded_randSFEOfDolevStrongBitOT_midSim t wIn wRand wOut C κ hC).comp
      (dsExt_honestSim n wIn wRand κ Cset)).mono (Nat.mul_one _).le

end Cslib.Crypto.Protocols.UC
