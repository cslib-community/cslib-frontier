/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.OfDolevStrong
import CslibFrontier.Crypto.Protocols.UC.ComposeStepConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.TypedPushBudgets.OfBC
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.HonestSimBudgets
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
* **Shared infrastructure:** the inner `authGMWSimWordOfBC` cost bound is the weighted
  `isCostBounded_authGMWSimWordOfBC` at `gmwWeights 0 Cset` (whose outer cap
  `authGMWBCRelayCap` is at most `randSFESimOfDolevStrongExtBound Cset`), lifted through
  `singleSlotSim`/`hetMultiHybridSim` via `hetOuterCost`, `isCostBounded_hetSub_map`, and
  `isCostBounded_hetMulti_outer`, and the honest layer uses `isExtQueryBounded_randSFEHonestSim`.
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

private theorem authGMWBCRealCost_le_hetOuterCost {n : ℕ} (Cset : Finset (Fin n))
    (q : AuthGMWBCRealQ n) :
    authGMWBCRealCost (gmwWeights 0 Cset) Cset q ≤
      hetOuterCost (authGMWBCRelayCap (gmwWeights 0 Cset) n Cset) q := by
  rcases q with _ | _ | ⟨j, _⟩
  · exact le_rfl
  · exact le_rfl
  · rcases j with ⟨_ | _ | _, _⟩ <;> exact Nat.le_refl 0

private theorem hetOuterCost_gmw_le_extBound {n : ℕ} {SubQ : Fin (pairCount n + 2) → Type}
    (Cset : Finset (Fin n))
    (q : RoutedNetQ n (AuthGMWInput n) (HetMultiNetQ (pairCount n + 2) (AuthGMWBCNetQ n) SubQ)) :
    hetOuterCost (authGMWBCRelayCap (gmwWeights 0 Cset) n Cset) q ≤
      randSFESimOfDolevStrongExtBound Cset := by
  refine le_trans ?_ (show authGMWBCRelayCap (gmwWeights 0 Cset) n Cset ≤ _ by
    simp only [authGMWBCRelayCap, gmwWeights, randSFESimOfDolevStrongExtBound]
    split_ifs <;> (try subst_vars) <;> (try simp only [Finset.card_empty]) <;> omega)
  rcases q with _ | _ | _ <;> first | exact le_rfl | exact Nat.zero_le _

private theorem isCostBounded_dsSlotSim_outer {n : ℕ} {NQ₁₀ NR₁₀ : Type}
    {TNQ TNR : Fin (pairCount n + 1) → Type}
    (S₀ : Adversary n (RoutedNetQ n (AuthGMWBCSubIn n 0) NQ₁₀)
      (RoutedNetR (AuthGMWBCSubOut n 0) NR₁₀)
      (RoutedNetQ n (AuthGMWBCSubIn n 0) (MultiBCBackQ n))
      (RoutedNetR (AuthGMWBCSubOut n 0) (BroadcastBackR n (List Bool))))
    (κ : ℕ) (Cset : Finset (Fin n)) (B : ℕ) :
    ∀ q s, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (hetOuterCost B))
      (((singleSlotSim (SubIn := AuthGMWBCSubIn n) (SubOut := AuthGMWBCSubOut n)
        (TailNQ := TNQ) (TailNR := TNR) (AuthGMWInput n) AuthGMWOutput
        (AuthGMWBCNetQ n) AuthGMWNetR S₀ κ Cset).handle q).run s)
      (hetOuterCost B q) := by
  rintro (p | nq | ⟨j, sq⟩) s
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.isCostBounded_query (hetOuterCost B) (Sum.inl p))
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.isCostBounded_query (hetOuterCost B) (Sum.inr (.outer nq)))
  · refine Fin.cases (motive := fun j => ∀ sq',
        OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (hetOuterCost B))
          (((singleSlotSim (SubIn := AuthGMWBCSubIn n) (SubOut := AuthGMWBCSubOut n)
            (TailNQ := TNQ) (TailNR := TNR) (AuthGMWInput n) AuthGMWOutput
            (AuthGMWBCNetQ n) AuthGMWNetR S₀ κ Cset).handle (.inr (.sub j sq'))).run s) 0)
      (fun sq₀ => by
        dsimp only [singleSlotSim, Fin.cases_zero, singleSlotLiftSub0]
        exact (OracleComp.IsCostBounded.of_forall_cost_eq_zero (cost := fun _ => 0)
            (fun _ => rfl) _).interpret fun
          | .inl k => OracleComp.IsCostBounded.query (Sum.inl k)
          | .inr q₀ => isCostBounded_hetSub_map (SubQ := fun i => RoutedNetQ n (AuthGMWBCSubIn n i)
              (Fin.cases (motive := fun _ => Type) (MultiBCBackQ n) TNQ i)) B 0 q₀ _)
      (fun e qₑ => by
        dsimp only [singleSlotSim, Fin.cases_succ]
        exact isCostBounded_hetSub_map (SubQ := fun i => RoutedNetQ n (AuthGMWBCSubIn n i)
          (Fin.cases (motive := fun _ => Type) (MultiBCBackQ n) TNQ i)) B e.succ qₑ _)
      j sq

private theorem isCostBounded_authGMWWordSimOfDS_gmw {n : ℕ} (t : ℕ) (cap : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n)) (q : AuthGMWOfDolevStrongRealQ n)
    (s : (authGMWWordSimOfDolevStrong n t cap κ Cset).State) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (gmwWeights 0 Cset).ideal)
      (((authGMWWordSimOfDolevStrong n t cap κ Cset).handle q).run s)
      (hetOuterCost (authGMWBCRelayCap (gmwWeights 0 Cset) n Cset) q) :=
  isCostBounded_comp_run (M := authGMWSimWordOfBC n cap κ Cset)
    (fun qb sb => (isCostBounded_authGMWSimWordOfBC (gmwWeights 0 Cset) cap κ Cset qb sb).mono
      (authGMWBCRealCost_le_hetOuterCost Cset qb))
    (isCostBounded_dsSlotSim_outer (DolevStrong.multiDSWordSim n t (authGMWBCCap n cap)
      multiBCBitMsgCap) κ Cset _ q s.1) s.2

private theorem isCostBounded_authGMWWordSimOfDSBitOT_gmw {n : ℕ} (t : ℕ) (cap : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n)) (q : AuthGMWOfDolevStrongBitOTRealQ n)
    (s : (authGMWWordSimOfDolevStrongBitOT n t cap κ Cset).State) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (gmwWeights 0 Cset).ideal)
      (((authGMWWordSimOfDolevStrongBitOT n t cap κ Cset).handle q).run s)
      (hetOuterCost (authGMWBCRelayCap (gmwWeights 0 Cset) n Cset) q) :=
  isCostBounded_comp_run (M := authGMWWordSimOfDolevStrong n t cap κ Cset)
    (isCostBounded_authGMWWordSimOfDS_gmw t cap κ Cset)
    (isCostBounded_hetMulti_outer _ κ Cset _ q s.1) s.2

private theorem dsExt_midSim_of {n : ℕ} {NQ NR : Type} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (S : (cap : ℕ → ℕ) → Adversary n
      (RoutedNetQ n (AuthGMWInput n) NQ) (RoutedNetR AuthGMWOutput NR)
      (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR n)))
    (κ : ℕ) {Cset : Finset (Fin n)} (hC : Cset ≠ Finset.univ)
    (hS : ∀ q s, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (gmwWeights 0 Cset).ideal)
      (((S (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C)) κ Cset).handle q).run s)
      (randSFESimOfDolevStrongExtBound Cset)) :
    (hybridSim (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
      (NetQ := Unit) (NetR := Unit)
      (maliciousGMWCircuitFamilyComposeSim n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C) S) κ Cset).IsExtQueryBounded
      (randSFESimOfDolevStrongExtBound Cset) := by
  have h1 : 1 ≤ randSFESimOfDolevStrongExtBound Cset := by
    simp only [randSFESimOfDolevStrongExtBound, hC, ↓reduceIte]
    split_ifs <;> omega
  refine (hybridSim_isExtQueryBounded (tS := randSFESimOfDolevStrongExtBound Cset)
    fun q s => ?_).mono (max_le le_rfl h1)
  refine isCostBounded_comp_run (M := maliciousGMWCircuitFamilySim n _ wOut _ κ Cset)
    (isCostBounded_gmwFamilySim _ wOut _ κ Cset) ?_ s.2
  rcases q with p' | ⟨⟩ | aq
  · exact ((OracleComp.isCostBounded_run_lift_map s.1).mpr
      (ProbOracleComp.isCostBounded_query (gmwFamilyRealCost Cset) (Sum.inl p'))).mono
      (Nat.zero_le _)
  · exact ((OracleComp.isCostBounded_run_lift_map s.1).mpr
      (ProbOracleComp.isCostBounded_query (gmwFamilyRealCost Cset) (Sum.inr (Sum.inl ())))).mono
      (Nat.zero_le _)
  · exact isCostBounded_liftSubNet_of_cost (gmwFamilyRealCost_le_gmwWeights 0 Cset)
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
    (isCostBounded_authGMWWordSimOfDS_gmw t _ κ Cset q s).mono (hetOuterCost_gmw_le_extBound Cset q)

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
    (isCostBounded_authGMWWordSimOfDSBitOT_gmw t _ κ Cset q s).mono
      (hetOuterCost_gmw_le_extBound Cset q)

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
    (hS : ∀ s, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (gmwWeights 0 Cset).ideal)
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
        (isCostBounded_liftSubNet_of_cost (gmwFamilyRealCost_le_gmwWeights 0 Cset)
          (hS sA).bind_pure) sD
    exact isCostBounded_comp_run (M := randSFEHonestSim n wIn wRand κ Cset)
      (isExtQueryBounded_randSFEHonestSim n wIn wRand κ Cset)
      (isExtQueryBounded_liftSubNet hg.bind_pure) sH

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
    (fun sA => isCostBounded_authGMWWordSimOfDS_gmw t _ κ Cset _ sA) s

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
    (fun sA => isCostBounded_authGMWWordSimOfDSBitOT_gmw t _ κ Cset _ sA) s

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
      (isExtQueryBounded_randSFEHonestSim n wIn wRand κ Cset)).mono (Nat.mul_one _).le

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
      (isExtQueryBounded_randSFEHonestSim n wIn wRand κ Cset)).mono (Nat.mul_one _).le

end Cslib.Crypto.Protocols.UC
