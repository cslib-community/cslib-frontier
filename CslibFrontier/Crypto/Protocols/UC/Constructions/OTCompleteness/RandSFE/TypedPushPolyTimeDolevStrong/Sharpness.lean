/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TypedPushPolyTimeDolevStrong.Budgets
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.Budgets

/-!
# Outer-Query Reductions and Pre-State Sharpness for Threshold Dolev–Strong Simulators

Supplies the `.abort` outer-query reductions consumed by `RandSFE.TypedPushPolyTimeDolevStrong`,
and proves pre-state sharpness of `randSFESimOfDolevStrongExtBound` for both
`randSFESimOfDolevStrong` and `randSFESimOfDolevStrongBitOT` (with no computational hardness
assumptions).

* At `n = 1, Cset = ∅`, `startOpen` on the zero-barrier wire emits `3` external queries
  (`queryWire`, `queryOpen`, and `simStartOpenWord`'s `queryOpen`), refuting budget `2`.
* At every nonempty proper `Cset` whenever `0 < wOut κ`, `sendOpen` on the first masked output wire
  emits `2 * Cset.card + 4` external queries, refuting budget `2 * Cset.card + 3`. (Reachability
  from `init` is not claimed.)

## Main results

* `randSFEOfDolevStrong_honest_handle_abort`, `randSFEOfDolevStrongBitOT_honest_handle_abort`
* `not_isExtQueryBounded_randSFESimOfDolevStrong_empty_one`,
  `not_isExtQueryBounded_randSFESimOfDolevStrongBitOT_empty_one`,
  `not_isExtQueryBounded_randSFESimOfDolevStrong_pred`,
  `not_isExtQueryBounded_randSFESimOfDolevStrongBitOT_pred`

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3, as context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability AuthGMWSimWordState AuthGMWBCRelay
open AuthGMWSim (IdealNetSpec pivot? isPivot forCorrupt)

/-! ### Abbreviations and outer-query reductions -/

private abbrev dsLiftI {n : ℕ} {α : Type} (p : ProbOracleComp (IdealNetSpec n) α) :=
  liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
    (NetQ := Unit) (NetR := Unit) p

private abbrev dsLiftG {n : ℕ} {α : Type}
    (p : ProbOracleComp (netSpec (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n)) α) :=
  liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
    (NetQ := Unit) (NetR := Unit) p

private abbrev dsXorD {n : ℕ} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)) :=
  xorRandCircuit n wIn wRand wOut C

private abbrev dsFamCap {n : ℕ} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)) :=
  gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut (dsXorD wIn wRand wOut C)

private abbrev dsSfeSim {n : ℕ} {NQ SubR : Type} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (S : (cap : ℕ → ℕ) → Adversary n (RoutedNetQ n (AuthGMWInput n) NQ)
      (RoutedNetR AuthGMWOutput (AuthGMWNetR ⊕ SubR))
      (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (RoutedNetR AuthGMWOutput (AuthGMWBackR n))) := compSim (randSFEHonestSim n wIn wRand)
    (hybridSim (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
      (NetQ := Unit) (NetR := Unit)
      (maliciousGMWCircuitFamilyComposeSim n (fun κ => wIn κ + wRand κ) wOut
        (dsXorD wIn wRand wOut C) S))

private abbrev dsLiftProg {n : ℕ} {α : Type} (wIn wRand wOut : ℕ → ℕ)
    (D : (κ : ℕ) → Circuit Boolean.signature (n * (wIn κ + wRand κ)) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) (sD : DenseAuthState n)
    (p : ProbOracleComp (IdealNetSpec n) α) := (randSFEHonestSim n wIn wRand κ Cset).runFrom
    (dsLiftG ((maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut D κ Cset).runFrom
      (dsLiftI p) sD)) PUnit.unit

private theorem dsRunFrom_map_query {ιI ιE β : Type} {I : ιI → Type} {E : ιE → Type}
    (M : Machine I E) (q : ιE) (f : E q → β) (s : M.State) :
    M.runFrom (f <$> ProbOracleComp.query q) s =
      (fun y => (f y.1, y.2)) <$> (M.handle q).run s := by
  rw [Machine.runFrom_map, Machine.runFrom_query]
  rfl

private theorem dsRunFrom_honest_query_bind {n : ℕ} {α : Type} (wIn wRand : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n)) (q : GMWCircuitFamilyIdealQ n) (k : GMWCircuitFamilyIdealR n →
      ProbOracleComp (netSpec (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n)) α) :
    (randSFEHonestSim n wIn wRand κ Cset).runFrom (dsLiftG (queryNet q >>= k)) PUnit.unit =
      queryNet (randSFESimQuery (wIn κ) (wRand κ) (.inr (.inr q))) >>= fun r =>
        (randSFEHonestSim n wIn wRand κ Cset).runFrom
          (dsLiftG (k (subReply (randSFESimReply (.inr (.inr q)) r)))) PUnit.unit := by
  simp only [dsLiftG, liftSubNet, queryNet, ProbOracleComp.query, OracleComp.interpret_bind,
    OracleComp.interpret_query, bind_map_left]
  rfl

private theorem dsComp_relay_outer {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n))
    (nq : AuthGMWBCNetQ n) (sR : AuthGMWBCRelayState n) (sAG : AuthGMWSimWordState n) :
    ((compSim (authGMWSimWord n cap) (authGMWBCRelay n cap) κ Cset).handle
      (.inr (.outer nq))).run (sR, sAG) = (fun p => (Sum.inr (Sum.inl .ack), (p.1, p.2))) <$>
      (OracleComp.interpret (authGMWSimWord n cap κ Cset).handler
        (relayOuter κ (cap κ) Cset nq sR)).run sAG := by
  dsimp only [compSim, Machine.comp, authGMWBCRelay, StateT.run, Machine.runFrom]
  exact (congrArg (Equiv.prodAssoc _ _ _ <$> ·)
    (OracleComp.run_interpret_map (authGMWSimWord n cap κ Cset).handler _ _ sAG)).trans
    (Functor.map_map _ _ _)

private theorem dsComp_relay1_outer (cap : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin 1))
    (nq : AuthGMWBCNetQ 1) (sR : Relay1State) (sAG : AuthGMWSimWordState 1) :
    ((compSim (peekSim (authGMWSimWord 1 cap)) (relayOne cap) κ Cset).handle
      (.inr (.outer nq))).run (sR, sAG) = (fun p => (Sum.inr (Sum.inl .ack), (p.1, p.2))) <$>
      (OracleComp.interpret (peekSim (authGMWSimWord 1 cap) κ Cset).handler
        (relay1Outer κ (cap κ) Cset nq sR)).run sAG := by
  dsimp only [compSim, Machine.comp, relayOne, StateT.run, Machine.runFrom]
  exact (congrArg (Equiv.prodAssoc _ _ _ <$> ·)
    (OracleComp.run_interpret_map (peekSim (authGMWSimWord 1 cap) κ Cset).handler _ _ sAG)).trans
    (Functor.map_map _ _ _)

private theorem dsRun_gmw_map {n : ℕ} {α β : Type} (wI wOut : ℕ → ℕ)
    (D : (κ : ℕ) → Circuit Boolean.signature (n * wI κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) (f : α → β) (p : ProbOracleComp (IdealNetSpec n) α)
    (sD : DenseAuthState n) :
    (maliciousGMWCircuitFamilySim n wI wOut D κ Cset).runFrom (dsLiftI (f <$> p)) sD =
      Prod.map f id <$> (maliciousGMWCircuitFamilySim n wI wOut D κ Cset).runFrom (dsLiftI p) sD :=
  by
    rw [dsLiftI, liftSubNet, OracleComp.interpret_map]
    exact OracleComp.run_interpret_map _ _ _ sD

private theorem dsRun_honest_map {n : ℕ} {α β : Type} (wIn wRand : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n)) (f : α → β)
    (p : ProbOracleComp (netSpec (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n)) α) :
    (randSFEHonestSim n wIn wRand κ Cset).runFrom (dsLiftG (f <$> p)) PUnit.unit =
      Prod.map f id <$> (randSFEHonestSim n wIn wRand κ Cset).runFrom (dsLiftG p) PUnit.unit := by
  rw [dsLiftG, liftSubNet, OracleComp.interpret_map]
  exact OracleComp.run_interpret_map _ _ _ PUnit.unit

private theorem dsRunFrom_relay_outer {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n))
    (nq : AuthGMWNetQ n) (sAG : (authGMWSimWord n cap κ Cset).State) :
    (authGMWSimWord n cap κ Cset).runFrom (relayCall (.outer nq)) sAG =
      (fun res => (Sum.inl res.1, res.2)) <$> simNetWord κ (cap κ) Cset nq sAG := by
  refine (dsRunFrom_map_query (authGMWSimWord n cap κ Cset) _ _ sAG).trans ?_
  dsimp only [authGMWSimWord, StateT.run, handleWord]
  rw [Functor.map_map]

private theorem dsRunFrom_peek_sim {cap : ℕ → ℕ} {κ : ℕ} {Cset : Finset (Fin 1)}
    (q : AuthGMWNetQ 1) (sAG : (peekSim (authGMWSimWord 1 cap) κ Cset).State) :
    (peekSim (authGMWSimWord 1 cap) κ Cset).runFrom (relay1SimCall (.outer q)) sAG =
      (fun res => (Sum.inl res.1, res.2)) <$> simNetWord κ (cap κ) Cset q sAG := by
  refine (dsRunFrom_map_query (peekSim (authGMWSimWord 1 cap) κ Cset) _ _ sAG).trans ?_
  dsimp only [peekSim, authGMWSimWord, StateT.run, handleWord]
  rw [Functor.map_map, Functor.map_map]

private theorem dsRunFrom_peek_back {cap : ℕ → ℕ} {κ : ℕ} {Cset : Finset (Fin 1)}
    (bq : AuthGMWBackQ 1) (sAG : (peekSim (authGMWSimWord 1 cap) κ Cset).State) :
    (peekSim (authGMWSimWord 1 cap) κ Cset).runFrom (relay1BackCall bq) sAG =
      (fun r => (Sum.elim (fun _ => .ack) id r, sAG)) <$>
        queryNet (NetR := RoutedNetR AuthGMWOutput (AuthGMWBackR 1)) (.inr bq) := by
  refine (dsRunFrom_map_query (peekSim (authGMWSimWord 1 cap) κ Cset) _ _ sAG).trans ?_
  dsimp only [peekSim, StateT.run]
  rw [Functor.map_map]
  exact congrArg (· <$> _) (funext fun r => by cases r <;> rfl)

private theorem dsLift_slot0 {n : ℕ} (t : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n))
    (nq : AuthGMWNetQ n) (sDS : (authGMWWordSlotSimOfDolevStrong n t cap κ Cset).State)
    (sBC : (authGMWSimWordOfBC n cap κ Cset).State)
    (prog : ProbOracleComp (IdealNetSpec n) (AuthGMWNetR × (authGMWSimWordOfBC n cap κ Cset).State))
    (hBC : ((authGMWSimWordOfBC n cap κ Cset).handle (.inr (.outer (.step nq)))).run sBC =
      (fun res => (Sum.inr (Sum.inl res.1), res.2)) <$> prog) :
    ((authGMWWordSimOfDolevStrong n t cap κ Cset).handle (.inr (.outer (.step nq)))).run
        (sDS, sBC) = (fun res => (Sum.inr (Sum.inl res.1), (sDS, res.2))) <$> prog := by
  change Equiv.prodAssoc _ _ _ <$> (authGMWSimWordOfBC n cap κ Cset).runFrom
    ((fun r => (outerReply r, sDS)) <$> ProbOracleComp.query (.inr (.outer (.step nq)))) sBC = _
  rw [dsRunFrom_map_query, hBC, Functor.map_map, Functor.map_map]
  rfl

private theorem dsRunFrom_hetMulti_outer {n m : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut : Fin m → Type} {NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    (S : (j : Fin m) → Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j))
      (RoutedNetR (SubOut j) (NR₁ j))
        (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j)))
    (κ : ℕ) (Cset : Finset (Fin n)) (nq : NetQ) :
    ∀ s : (hetMultiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S κ Cset).State,
    ((hetMultiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      S κ Cset).handle (.inr (.outer nq))).run s =
      (fun r => (outerReply r, s)) <$> ProbOracleComp.query (.inr (.outer nq)) := by
  rw [hetMultiHybridSim_apply]
  intro s
  change ((outerReply <$> ProbOracleComp.query (spec := netSpec _ _)
    (Sum.inr (HetMultiNetQ.outer nq))) >>= fun a => pure (a, s)) = _
  rw [bind_pure_comp, Functor.map_map]

private theorem dsLift_bitOT {n : ℕ} (t : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n))
    (nq : AuthGMWNetQ n) (sTail : (authGMWWordTailSimOfDolevStrongBitOT n t cap κ Cset).State)
    (sDS : (authGMWWordSlotSimOfDolevStrong n t cap κ Cset).State)
    (sBC : (authGMWSimWordOfBC n cap κ Cset).State)
    (prog : ProbOracleComp (IdealNetSpec n) (AuthGMWNetR × (authGMWSimWordOfBC n cap κ Cset).State))
    (hBC : ((authGMWSimWordOfBC n cap κ Cset).handle (.inr (.outer (.step nq)))).run sBC =
      (fun res => (Sum.inr (Sum.inl res.1), res.2)) <$> prog) :
    ((authGMWWordSimOfDolevStrongBitOT n t cap κ Cset).handle (.inr (.outer (.step nq)))).run
        (sTail, (sDS, sBC)) =
      (fun res => (Sum.inr (Sum.inl res.1), (sTail, (sDS, res.2)))) <$> prog := by
  let f : AuthGMWOfDolevStrongRealR n → AuthGMWOfDolevStrongBitOTRealR n ×
      (authGMWWordTailSimOfDolevStrongBitOT n t cap κ Cset).State := fun r => (outerReply r, sTail)
  have ht : ((authGMWWordTailSimOfDolevStrongBitOT n t cap κ Cset).handle
      (.inr (.outer (.step nq)))).run sTail =
      f <$> ProbOracleComp.query (spec := netSpec _ _) (.inr (.outer (.step nq))) :=
    dsRunFrom_hetMulti_outer (In := AuthGMWInput n) (Out := AuthGMWOutput)
      (NetQ := AuthGMWBCNetQ n) (NetR := AuthGMWNetR) _ κ Cset (.step nq) sTail
  have hslot : (authGMWWordSimOfDolevStrong n t cap κ Cset).runFrom
      (f <$> ProbOracleComp.query (spec := netSpec _ _) (.inr (.outer (.step nq)))) (sDS, sBC) =
      (fun res => (f (Sum.inr (Sum.inl res.1)), (sDS, res.2))) <$> prog := by
    refine (dsRunFrom_map_query (authGMWWordSimOfDolevStrong n t cap κ Cset)
      (.inr (.outer (.step nq))) f (sDS, sBC)).trans ?_
    rw [dsLift_slot0 t cap κ Cset nq sDS sBC prog hBC]
    exact Functor.map_map _ _ prog
  change Equiv.prodAssoc _ _ _ <$> (authGMWWordSimOfDolevStrong n t cap κ Cset).runFrom
    (((authGMWWordTailSimOfDolevStrongBitOT n t cap κ Cset).handle
      (.inr (.outer (.step nq)))).run sTail) (sDS, sBC) = _
  rw [ht, hslot]
  exact Functor.map_map _ _ prog

private theorem dsLift_sfe {n : ℕ} {SubR : Type} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)) {NQ : Type}
    (S : (cap : ℕ → ℕ) → Adversary n (RoutedNetQ n (AuthGMWInput n) NQ)
      (RoutedNetR AuthGMWOutput (AuthGMWNetR ⊕ SubR))
      (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n)) (RoutedNetR AuthGMWOutput (AuthGMWBackR n)))
    (κ : ℕ) (Cset : Finset (Fin n)) (q : NQ)
    (sS : (S (dsFamCap wIn wRand wOut C) κ Cset).State) (sD : DenseAuthState n)
    (prog : ProbOracleComp (IdealNetSpec n)
      (AuthGMWNetR × (S (dsFamCap wIn wRand wOut C) κ Cset).State))
    (hS : ((S (dsFamCap wIn wRand wOut C) κ Cset).handle (.inr q)).run sS =
      (fun res => (Sum.inr (Sum.inl res.1), res.2)) <$> prog) :
    ((dsSfeSim wIn wRand wOut C S κ Cset).handle
        (.inr (.inr (.inr (.inr (.inr q)))))).run ((sS, sD), PUnit.unit) =
      (fun (((r, sS'), sD'), sH') =>
        ((Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl r))))) :
            RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RoutedNetR (SFEOutput (List Bool))
              (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWNetR ⊕ SubR)))),
          ((sS', sD'), sH'))) <$>
        dsLiftProg wIn wRand wOut (dsXorD wIn wRand wOut C) κ Cset sD prog := by
  have hM : ((maliciousGMWCircuitFamilyComposeSim n (fun κ => wIn κ + wRand κ) wOut
      (dsXorD wIn wRand wOut C) S κ Cset).handle (.inr (.inr (.inr q)))).run (sS, sD) =
      (fun ((r, sS'), sD') => (Sum.inr (Sum.inr (Sum.inr (Sum.inl r))), (sS', sD'))) <$>
        (maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut
          (dsXorD wIn wRand wOut C) κ Cset).runFrom (dsLiftI prog) sD := by
    change Equiv.prodAssoc _ _ _ <$> (maliciousGMWCircuitFamilySim n _ wOut _ κ Cset).runFrom
      (liftSubNet (((fun r => Sum.inr (Sum.inr r)) <$> (S _ κ Cset).handle (.inr q)).run sS))
      sD = _
    rw [StateT.run_map, hS, liftSubNet, Functor.map_map, OracleComp.interpret_map]
    refine (congrArg (Equiv.prodAssoc _ _ _ <$> ·) (OracleComp.run_interpret_map _ _ _ sD)).trans
      (by
        rw [Functor.map_map]
        rfl)
  change Equiv.prodAssoc _ _ _ <$> (randSFEHonestSim n wIn wRand κ Cset).runFrom
    (liftSubNet (((fun r => Sum.inr (Sum.inr r)) <$>
      (maliciousGMWCircuitFamilyComposeSim n _ wOut _ S κ Cset).handle
        (.inr (.inr (.inr q)))).run (sS, sD))) PUnit.unit = _
  rw [show (((fun r => Sum.inr (Sum.inr r)) <$>
      (maliciousGMWCircuitFamilyComposeSim n _ wOut _ S κ Cset).handle
        (.inr (.inr (.inr q)))).run (sS, sD)) = (fun p => (Sum.inr (Sum.inr p.1), p.2)) <$>
        ((maliciousGMWCircuitFamilyComposeSim n _ wOut _ S κ Cset).handle
          (.inr (.inr (.inr q)))).run (sS, sD) from StateT.run_map _ _ _, hM]
  simp only [liftSubNet, Functor.map_map, OracleComp.interpret_map]
  refine (congrArg (Equiv.prodAssoc _ _ _ <$> ·)
    (OracleComp.run_interpret_map _ _ _ PUnit.unit)).trans ?_
  rw [Functor.map_map]
  rfl

private theorem dsHandle_abort_of_bc {n : ℕ} {NQ SubR : Type} {wIn wRand wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)}
    {κ : ℕ} {Cset : Finset (Fin n)} (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ)
    (S : (cap : ℕ → ℕ) → Adversary n (RoutedNetQ n (AuthGMWInput n) NQ)
      (RoutedNetR AuthGMWOutput (AuthGMWNetR ⊕ SubR))
      (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n)) (RoutedNetR AuthGMWOutput (AuthGMWBackR n)))
    (q : NQ) (sS sS' : (S (dsFamCap wIn wRand wOut C) κ Cset).State) (sD : DenseAuthState n)
    (hS : ((S (dsFamCap wIn wRand wOut C) κ Cset).handle (.inr q)).run sS =
      (fun res => (Sum.inr (Sum.inl res.1), res.2)) <$>
        (queryNet (.inr .abort) >>= fun _ => pure (AuthGMWNetR.ack, sS'))) :
    ∃ (r₀ : RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RoutedNetR (SFEOutput (List Bool))
        (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWNetR ⊕ SubR))))
      (k : RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n) →
        (dsSfeSim wIn wRand wOut C S κ Cset).State),
      ((dsSfeSim wIn wRand wOut C S κ Cset).handle
          (.inr (.inr (.inr (.inr (.inr q)))))).run ((sS, sD), PUnit.unit) =
        queryNet (NetR := RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)) (.inr .query) >>=
          fun r₁ => queryNet (.inr .abort) >>= fun _ => pure (r₀, k r₁) := by
  let D := dsXorD wIn wRand wOut C
  let M := gmwCodeCap n (wIn κ + wRand κ) (D κ).code
  let kSt (r₁ : RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)) :=
    let sub := match subReply (randSFESimReply (.inr (.inr (.inr .query))) r₁) with
      | .inr (.status st) => st.submitted
      | _ => fun _ => false
    let s₁ := (sD.normalizeCap M).syncHonest M (wIn κ + wRand κ)
      (gmwCodeWireSpec n (wIn κ + wRand κ) (D κ).code)
      (gmwCodePartyOpenWires n (wIn κ + wRand κ) (D κ).code) Cset sub
    ((sS', { s₁ with aborted := true }), PUnit.unit)
  refine ⟨.inr (.inr (.inr (.inr (.inr (.inl .ack))))), kSt, ?_⟩
  have heq := dsLift_sfe wIn wRand wOut C S κ Cset q sS sD _ hS
  dsimp only [dsLiftProg] at heq
  rw [runFrom_gmw_query_bind] at heq
  dsimp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run,
    gmwFamilyPollSubmitted] at heq
  rw [ite_eq_right hneU, bind_assoc, bind_assoc, dsRunFrom_honest_query_bind, map_bind] at heq
  refine heq.trans (bind_congr fun r₁ => ?_)
  dsimp only [kSt]
  rcases r₁ with _ | r <;> try cases r
  all_goals
    simp only [randSFESimReply, subReply, pure_bind, hne0, ↓reduceIte, bind_assoc,
      dsRunFrom_honest_query_bind, map_bind]
    rfl

private theorem dsOfBC_handle_abort {n : ℕ} (hne1 : n ≠ 1) (cap : ℕ → ℕ)
    {κ : ℕ} {Cset : Finset (Fin n)} (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ)
    (s : (authGMWSimWordOfBC n cap κ Cset).State) :
    ∃ s', ((authGMWSimWordOfBC n cap κ Cset).handle (.inr (.outer (.step .abort)))).run s =
      (fun res => (Sum.inr (Sum.inl res.1), res.2)) <$>
        (queryNet (.inr .abort) >>= fun _ => pure (.ack, s')) := by
  have hpiv : (pivot? Cset).isNone = false := by
    simp [pivot?, Finset.sdiff_nonempty.mpr fun hs =>
      hneU (Finset.eq_univ_of_forall fun i => hs (Finset.mem_univ i))]
  have hrel (m : ℕ) (hm : n = m) (sR : AuthGMWBCRelayState m) (sAG : AuthGMWSimWordState m) :
      ((compSim (authGMWSimWord m cap) (authGMWBCRelay m cap) κ (hm ▸ Cset)).handle
        (.inr (.outer (.step .abort)))).run (sR, sAG) =
      (fun res => (Sum.inr (Sum.inl res.1), (sR, res.2))) <$> (queryNet (.inr .abort) >>= fun _ =>
          pure (.ack, { sAG with st := sAG.st.setAbortAll (hm ▸ Cset) })) := by
    subst hm
    refine (dsComp_relay_outer cap κ Cset (.step .abort) sR sAG).trans ?_
    dsimp only [relayOuter, AuthGMWNetQ.bcKey, relayPrivate, privateRead?]
    have hro : (OracleComp.interpret (authGMWSimWord n cap κ Cset).handler
        (relayCall (.outer .abort))).run sAG =
        (fun res => (Sum.inl res.1, res.2)) <$> simNetWord κ (cap κ) Cset .abort sAG :=
      dsRunFrom_relay_outer cap κ Cset .abort sAG
    refine (congrArg ((fun p => (Sum.inr (Sum.inl AuthGMWNetR.ack), (p.1, p.2))) <$> ·)
      ((OracleComp.run_interpret_bind (authGMWSimWord n cap κ Cset).handler _ _ sAG).trans
        (by rw [hro]))).trans ?_
    simp only [simNetWord, simAbortWord, AuthGMWSim.qIdealBack, hne0, hpiv,
      ↓reduceIte, Bool.false_eq_true, map_bind, map_pure, bind_assoc]
    exact congrArg (queryNet (Sum.inr AuthGMWBackQ.abort) >>= ·)
      (funext fun r => by cases r <;> rfl)
  cases n with
  | zero => exact ⟨_, hrel 0 rfl s.1 s.2⟩
  | succ m => cases m with
    | zero => exact (hne1 rfl).elim
    | succ m => exact ⟨_, hrel (m + 2) rfl s.1 s.2⟩

private theorem dsNeOne {n : ℕ} {Cset : Finset (Fin n)}
    (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ) : n ≠ 1 := fun h1 => by
  subst h1
  obtain ⟨r, hr⟩ := hne0
  exact hneU (Finset.eq_univ_of_forall fun i => (Fin.eq_zero i).trans (Fin.eq_zero r).symm ▸ hr)

/-- Backdoor reduction for `randSFESimOfDolevStrong` on `.abort` when `Cset` is nonempty proper. -/
theorem randSFEOfDolevStrong_honest_handle_abort {n t : ℕ} {wIn wRand wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)}
    {κ : ℕ} {Cset : Finset (Fin n)} (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ)
    (sA : (compSim (randSFEHonestSim n wIn wRand)
      (hybridSim (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool)) (NetQ := Unit)
        (NetR := Unit)
        (maliciousGMWCircuitFamilySimOfDolevStrong n t (fun κ => wIn κ + wRand κ)
          wOut (xorRandCircuit n wIn wRand wOut C))) κ Cset).State) :
    ∃ (r₀ : RoutedNetR (SFEOutput (List Bool)) (RandSFEOfDolevStrongNetR n))
      (k : RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n) →
        (compSim (randSFEHonestSim n wIn wRand)
          (hybridSim (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
            (NetQ := Unit) (NetR := Unit)
            (maliciousGMWCircuitFamilySimOfDolevStrong n t (fun κ => wIn κ + wRand κ)
              wOut (xorRandCircuit n wIn wRand wOut C))) κ Cset).State),
      ((compSim (randSFEHonestSim n wIn wRand)
          (hybridSim (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
            (NetQ := Unit) (NetR := Unit)
            (maliciousGMWCircuitFamilySimOfDolevStrong n t (fun κ => wIn κ + wRand κ)
              wOut (xorRandCircuit n wIn wRand wOut C))) κ Cset).handle
          (randSFEOfDolevStrongOuterQ .abort)).run sA =
        queryNet (NetR := RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)) (.inr .query) >>=
          fun r₁ => queryNet (.inr .abort) >>= fun _ => pure (r₀, k r₁) := by
  rcases sA with ⟨⟨⟨sDS, sBC⟩, sD⟩, ⟨⟩⟩
  obtain ⟨sBC', hBC⟩ := dsOfBC_handle_abort (dsNeOne hne0 hneU) _ hne0 hneU sBC
  have h1 := dsLift_slot0 t _ κ Cset .abort sDS sBC _ hBC
  rw [map_bind] at h1
  exact dsHandle_abort_of_bc hne0 hneU (authGMWWordSimOfDolevStrong n t)
    (.outer (.step .abort)) (sDS, sBC) (sDS, sBC') sD (h1.trans (by
      rw [map_bind]
      rfl))

/-- Backdoor reduction for `randSFESimOfDolevStrongBitOT` on `.abort` when `Cset` is nonempty
proper. -/
theorem randSFEOfDolevStrongBitOT_honest_handle_abort {n t : ℕ} {wIn wRand wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)}
    {κ : ℕ} {Cset : Finset (Fin n)} (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ)
    (sA : (compSim (randSFEHonestSim n wIn wRand)
      (hybridSim (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool)) (NetQ := Unit)
        (NetR := Unit)
        (maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t (fun κ => wIn κ + wRand κ)
          wOut (xorRandCircuit n wIn wRand wOut C))) κ Cset).State) :
    ∃ (r₀ : RoutedNetR (SFEOutput (List Bool)) (RandSFEOfDolevStrongBitOTNetR n))
      (k : RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n) →
        (compSim (randSFEHonestSim n wIn wRand)
          (hybridSim (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
            (NetQ := Unit) (NetR := Unit)
            (maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t (fun κ => wIn κ + wRand κ)
              wOut (xorRandCircuit n wIn wRand wOut C))) κ Cset).State),
      ((compSim (randSFEHonestSim n wIn wRand)
          (hybridSim (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
            (NetQ := Unit) (NetR := Unit)
            (maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t (fun κ => wIn κ + wRand κ)
              wOut (xorRandCircuit n wIn wRand wOut C))) κ Cset).handle
          (randSFEOfDolevStrongBitOTOuterQ .abort)).run sA =
        queryNet (NetR := RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)) (.inr .query) >>=
          fun r₁ => queryNet (.inr .abort) >>= fun _ => pure (r₀, k r₁) := by
  rcases sA with ⟨⟨⟨sTail, sDS, sBC⟩, sD⟩, ⟨⟩⟩
  obtain ⟨sBC', hBC⟩ := dsOfBC_handle_abort (dsNeOne hne0 hneU) _ hne0 hneU sBC
  have h1 := dsLift_bitOT t _ κ Cset .abort sTail sDS sBC _ hBC
  rw [map_bind] at h1
  exact dsHandle_abort_of_bc hne0 hneU (authGMWWordSimOfDolevStrongBitOT n t)
    (.outer (.step .abort)) (sTail, (sDS, sBC)) (sTail, (sDS, sBC')) sD
    (h1.trans (by
      rw [map_bind]
      rfl))

private def dsStartOpenProg (cap κ w : ℕ) (sR : Relay1State) (sAG : AuthGMWSimWordState 1) :
    ProbOracleComp (IdealNetSpec 1) (AuthGMWNetR × (Relay1State × AuthGMWSimWordState 1)) :=
  queryNet (.inr (.queryWire w (.gate (.const false)))) >>= fun rw =>
  queryNet (.inr (.queryOpen w 0)) >>= fun ro =>
  let ok := sR.zeroInit && backWireDefined (Sum.elim (fun _ => .ack) id rw) &&
    backOpenVoted (Sum.elim (fun _ => .ack) id ro)
  let base' := if ok then emit κ cap (.openReady 0 w 0) true sR.base else sR.base
  (fun res => (res.1, ({ sR with base := base' }, res.2))) <$>
    simNetWord κ cap ∅ (.startOpen 0 w 0) sAG

private theorem dsOfBC1_handle_startOpen (cap : ℕ → ℕ) (κ w : ℕ)
    (hw : w < cap κ) (sR : Relay1State) (hnone : (sR.base.view 0).get (.openReady 0 w 0) = none)
    (sAG : AuthGMWSimWordState 1) :
    ((authGMWSimWordOfBC 1 cap κ ∅).handle (.inr (.outer (.step (.startOpen 0 w 0))))).run
        (sR, sAG) =
      (fun res => (Sum.inr (Sum.inl res.1), res.2)) <$> dsStartOpenProg (cap κ) κ w sR sAG := by
  refine (dsComp_relay1_outer cap κ ∅ (.step (.startOpen 0 w 0)) sR sAG).trans ?_
  dsimp only [relay1Outer, AuthGMWNetQ.bcKey, AuthGMWBCKey.sender, AuthGMWBCKey.valid,
    relay1OpenReady]
  simp only [decide_eq_true hw, Finset.notMem_empty, not_false_eq_true, and_self, ↓reduceIte, hnone]
  have hb1 := dsRunFrom_peek_back (cap := cap) (κ := κ) (Cset := ∅)
    (.queryWire w (.gate (.const false))) sAG
  have hb2 := dsRunFrom_peek_back (cap := cap) (κ := κ) (Cset := ∅) (.queryOpen w 0) sAG
  have hs := dsRunFrom_peek_sim (cap := cap) (κ := κ) (Cset := ∅) (.startOpen 0 w 0) sAG
  dsimp only [Machine.runFrom] at hb1 hb2 hs
  let fO : Option Bool → Relay1State := fun o =>
    { sR with base := o.elim sR.base fun b => emit κ (cap κ) (.openReady 0 w 0) b sR.base }
  let gO : AuthGMWBackR 1 → ProbOracleComp Relay1Spec (Option Bool) := fun rw =>
    relay1BackCall (.queryOpen w 0) >>= fun ro =>
      relay1SimCall (.outer (.startOpen 0 w 0)) >>= fun _ =>
        pure (if sR.zeroInit && backWireDefined rw && backOpenVoted ro then some true else none)
  have h1 := (OracleComp.run_interpret_map (peekSim (authGMWSimWord 1 cap) κ ∅).handler fO
    (relay1BackCall (.queryWire w (.gate (.const false))) >>= gO) sAG).trans
    (congrArg (Prod.map fO id <$> ·)
      ((OracleComp.run_interpret_bind (peekSim (authGMWSimWord 1 cap) κ ∅).handler
        (relay1BackCall (.queryWire w (.gate (.const false)))) gO sAG).trans
        (congrArg (· >>= _) hb1)))
  refine (congrArg ((fun p : Relay1State × AuthGMWSimWordState 1 =>
      (Sum.inr (Sum.inl AuthGMWNetR.ack), p)) <$> ·) h1).trans ?_
  simp only [gO, fO, bind_map_left, OracleComp.run_interpret_bind, hb2, dsStartOpenProg,
    map_bind, Functor.map_map]
  refine congrArg (queryNet _ >>= ·) (funext fun rw =>
    congrArg (queryNet _ >>= ·) (funext fun ro => ?_))
  rw [hs]
  change (fun p : Relay1State × AuthGMWSimWordState 1 =>
      (Sum.inr (Sum.inl AuthGMWNetR.ack), p)) <$>
    ((pure ro : ProbOracleComp (IdealNetSpec 1) _) >>= fun a =>
      ((fun res : AuthGMWNetR × AuthGMWSimWordState 1 => (Sum.inl res.1, res.2)) <$>
        simNetWord κ (cap κ) ∅ (.startOpen 0 w 0) sAG) >>= fun a_1 =>
      (OracleComp.interpret (peekSim (authGMWSimWord 1 cap) κ ∅).handler
        (pure (if sR.zeroInit && backWireDefined (Sum.elim (fun _ => .ack) id rw) &&
          backOpenVoted (Sum.elim (fun _ => .ack) id a) then some true else none))).run a_1.2 >>=
      fun b => pure (fO b.1, b.2)) = _
  have hfin (s' : AuthGMWSimWordState 1) (o : Option Bool) :
      (OracleComp.interpret (peekSim (authGMWSimWord 1 cap) κ ∅).handler (pure o)).run s' =
        pure (o, s') := rfl
  dsimp only [simNetWord, fO]
  simp only [hfin, pure_bind, map_bind, bind_map_left, Functor.map_map]
  cases sR.zeroInit && backWireDefined (Sum.elim (fun _ => .ack) id rw) &&
    backOpenVoted (Sum.elim (fun _ => .ack) id ro) <;>
    exact (map_eq_pure_bind _ _).symm

private theorem dsHandle1_sfe_of_bc {NQ SubR : Type} {wIn wRand wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (1 * wIn κ + wRand κ) (1 * wOut κ)}
    (S : (cap : ℕ → ℕ) → Adversary 1 (RoutedNetQ 1 (AuthGMWInput 1) NQ)
      (RoutedNetR AuthGMWOutput (AuthGMWNetR ⊕ SubR))
      (RoutedNetQ 1 (AuthGMWInput 1) (AuthGMWBackQ 1)) (RoutedNetR AuthGMWOutput (AuthGMWBackR 1)))
    (κ : ℕ) (q : NQ) (sS : (S (dsFamCap wIn wRand wOut C) κ ∅).State) (sD : DenseAuthState 1)
    (mk : Relay1State × AuthGMWSimWordState 1 → (S (dsFamCap wIn wRand wOut C) κ ∅).State)
    (prog : ProbOracleComp (IdealNetSpec 1) (AuthGMWNetR × (Relay1State × AuthGMWSimWordState 1)))
    (hS : ((S (dsFamCap wIn wRand wOut C) κ ∅).handle (.inr q)).run sS =
      (fun res => (Sum.inr (Sum.inl res.1), res.2)) <$> ((fun res => (res.1, mk res.2)) <$> prog)) :
    ((dsSfeSim wIn wRand wOut C S κ ∅).handle
        (.inr (.inr (.inr (.inr (.inr q)))))).run ((sS, sD), PUnit.unit) =
      (fun (((r, sBC'), sD'), sH') =>
        ((Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl r))))) :
            RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RoutedNetR (SFEOutput (List Bool))
              (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWNetR ⊕ SubR)))),
          ((mk sBC', sD'), sH'))) <$>
        dsLiftProg wIn wRand wOut (dsXorD wIn wRand wOut C) κ ∅ sD prog := by
  refine (dsLift_sfe wIn wRand wOut C S κ ∅ q sS sD _ hS).trans ?_
  dsimp only [dsLiftProg]
  rw [dsRun_gmw_map, dsRun_honest_map, Functor.map_map]
  rfl

/-! ### Pre-state sharpness of `randSFESimOfDolevStrongExtBound` -/

private abbrev DSHonestRun {n : ℕ} {α : Type} (wIn wRand : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n))
    (p : ProbOracleComp (netSpec (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n)) α)
    (b : ℕ) : Prop := ProbOracleComp.IsQueryBounded
    ((randSFEHonestSim n wIn wRand κ Cset).runFrom (dsLiftG p) PUnit.unit) b

private theorem dsPeel_honest {n : ℕ} {α : Type} {wIn wRand : ℕ → ℕ} {κ b : ℕ}
    {Cset : Finset (Fin n)} {q : GMWCircuitFamilyIdealQ n}
    {k : GMWCircuitFamilyIdealR n →
      ProbOracleComp (netSpec (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n)) α}
    (h : DSHonestRun wIn wRand κ Cset (queryNet q >>= k) b) :
    1 ≤ b ∧ ∀ r, DSHonestRun wIn wRand κ Cset
      (k (subReply (randSFESimReply (.inr (.inr q)) r))) (b - 1) := by
  rw [DSHonestRun, dsRunFrom_honest_query_bind] at h
  exact OracleComp.IsCostBounded.liftBind_iff.mp h

private theorem dsPeel_foldlM_corrupt {n : ℕ} {ι : Type} {spec : ι → Type} {α : Type}
    (Cset : Finset (Fin n)) (P : OracleComp spec α → ℕ → Prop) (step : Fin n → OracleComp spec Unit)
    (hstep : ∀ j ∈ Cset, ∀ (k : OracleComp spec α) b, P (step j >>= fun _ => k) b → P k (b - 1))
    (k : Unit → OracleComp spec α) {b : ℕ} (h : P ((List.finRange n).foldlM
      (fun _ j => if j ∈ Cset then step j else pure ()) () >>= k) b) :
    P (k ()) (b - Cset.card) := by
  have haux : ∀ (l : List (Fin n)) {m : ℕ}, P (l.foldlM (fun _ j =>
      if j ∈ Cset then step j else pure ()) () >>= k) m →
      P (k ()) (m - l.countP fun x => decide (x ∈ Cset)) := fun l => by
    induction l with
    | nil => exact fun hm => by simpa using hm
    | cons j l ih =>
      intro m hm
      simp only [List.foldlM_cons, List.countP_cons] at hm ⊢
      by_cases hj : j ∈ Cset
      · simp only [hj, ↓reduceIte, decide_true] at hm ⊢
        simpa only [Nat.sub_sub, Nat.add_comm 1] using
          ih (hstep j hj _ m (by simpa only [bind_assoc] using hm))
      · simp only [hj, ↓reduceIte, decide_false, Bool.false_eq_true, pure_bind, add_zero] at hm ⊢
        exact ih hm
  have hcnt : (List.finRange n).countP (fun x => decide (x ∈ Cset)) = Cset.card := by
    rw [← show (Finset.univ.filter (· ∈ Cset)).card = Cset.card by simp, Finset.card_def,
      Finset.filter_val, show (Finset.univ : Finset (Fin n)).val = ↑(List.finRange n) from rfl,
      Multiset.filter_coe, Multiset.coe_card, List.countP_eq_length_filter]
  exact hcnt ▸ haux (List.finRange n) h

private theorem dsPeel_gmw_poll {n : ℕ} {α : Type} {wIn wRand wOut : ℕ → ℕ}
    {D : (κ : ℕ) → Circuit Boolean.signature (n * (wIn κ + wRand κ)) (n * wOut κ)}
    {κ b : ℕ} {Cset : Finset (Fin n)} {q : RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n)}
    {sD : DenseAuthState n} (hsD : sD.Valid (gmwCodeCap n (wIn κ + wRand κ) (D κ).code))
    (body : DenseAuthState n →
      ProbOracleComp (netSpec (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n))
        (GMWCircuitFamilyRealR n × DenseAuthState n))
    (hhd : ((maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut D κ Cset).handle
        (.inr (.inr q))).run sD = gmwFamilyPollSubmitted n >>= fun sub =>
      body ((sD.normalizeCap (gmwCodeCap n (wIn κ + wRand κ) (D κ).code)).syncHonest
        (gmwCodeCap n (wIn κ + wRand κ) (D κ).code) (wIn κ + wRand κ)
        (gmwCodeWireSpec n (wIn κ + wRand κ) (D κ).code)
        (gmwCodePartyOpenWires n (wIn κ + wRand κ) (D κ).code) Cset sub))
    (k : RoutedNetR AuthGMWOutput (AuthGMWBackR n) → ProbOracleComp (IdealNetSpec n) α)
    (h : DSHonestRun wIn wRand κ Cset
      ((maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut D κ Cset).runFrom
        (dsLiftI (queryNet q >>= k)) sD) b) :
    DSHonestRun wIn wRand κ Cset (body sD >>= fun p =>
      (maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut D κ Cset).runFrom
        (dsLiftI (k (subReply p.1))) p.2) (b - 1) := by
  rw [runFrom_gmw_query_bind] at h
  have h0 := (congrArg (fun m => DSHonestRun wIn wRand κ Cset (m >>= _) b) hhd).mp h
  dsimp only [gmwFamilyPollSubmitted] at h0
  rw [bind_assoc] at h0
  have h1 := (dsPeel_honest h0).2 (.inr .ack)
  dsimp only [randSFESimReply, subReply] at h1
  rw [show ((pure (Sum.inr SFEBackdoorReply.ack) : ProbOracleComp _ _).bind _) = _ from
      pure_bind _ _] at h1
  rwa [DenseAuthState.normalizeCap_eq_self_of_valid hsD,
    DenseAuthState.syncHonest_false_eq _ _ _ _ Cset hsD] at h1

private theorem dsNotBound_empty_one_run {wIn wRand wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (1 * wIn κ + wRand κ) (1 * wOut κ)} {κ : ℕ}
    (h : let D := dsXorD wIn wRand wOut C
      let cap := dsFamCap wIn wRand wOut C κ
      let w := gmwZeroBarrier 1 (wIn κ + wRand κ)
      let sAG : AuthGMWSimWordState 1 := { AuthGMWSimWordState.init 1 κ cap ∅ with
        st := { party := fun _ => { wire := { ready := [w], zeroCommitted := true } } } }
      let bc := MultiBCState.init (authGMWBCCap 1 (dsFamCap wIn wRand wOut C) κ) 1 ∅
      DSHonestRun wIn wRand κ ∅
        ((maliciousGMWCircuitFamilySim 1 (fun κ => wIn κ + wRand κ) wOut D κ ∅).runFrom
          (dsLiftI (dsStartOpenProg cap κ w { base := { bc := bc } } sAG))
          (DenseAuthState.empty cap false)) 2) : False := by
  let D := dsXorD wIn wRand wOut C
  let wI := wIn κ + wRand κ
  let cap := dsFamCap wIn wRand wOut C κ
  let w := gmwZeroBarrier 1 wI
  have hM : gmwCodeCap 1 wI (D κ).code = cap := (gmwCircuitFamilyCap_eq_code 1 _ _ D κ).symm
  have hw : w < cap := by
    rw [← hM]
    simp only [w, gmwCodeCap, gmwCodeOutBase, gmwGateBase, gmwZeroBarrier]
    omega
  have hne : (∅ : Finset (Fin 1)) ≠ Finset.univ := by decide
  have hsD : (DenseAuthState.empty (n := 1) cap false).Valid (gmwCodeCap 1 wI (D κ).code) :=
    hM ▸ DenseAuthState.valid_empty cap false
  have hsim : ∃ f : AuthGMWBackR 1 → ProbOracleComp (IdealNetSpec 1)
      (AuthGMWNetR × AuthGMWSimWordState 1), simNetWord κ cap ∅ (.startOpen 0 w 0)
        { AuthGMWSimWordState.init 1 κ cap ∅ with
          st := { party := fun _ => { wire := { ready := [w], zeroCommitted := true } } } } =
      AuthGMWSim.qIdealBack (.queryOpen w 0) >>= f := by
    simp only [simNetWord, simStartOpenWord, Finset.notMem_empty, ↓reduceIte, decide_eq_true hw,
      Bool.not_false, List.contains_cons, beq_self_eq_true, List.contains_nil, Bool.and_self,
      Bool.true_or, AuthGMWSim.openVote, map_eq_pure_bind, bind_assoc]
    exact ⟨_, rfl⟩
  obtain ⟨_, hsim⟩ := hsim
  dsimp only [dsStartOpenProg] at h
  rw [hsim] at h
  have h1 := dsPeel_gmw_poll hsD (fun s₁ =>
      let r := s₁.stepBackdoor (gmwCodeCap 1 wI (D κ).code) (.queryWire w (.gate (.const false)))
      pure (.inr (.inr (.inr r.1)), r.2))
    (by
      dsimp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run]
      exact ite_eq_right hne) _ h
  have h2 := dsPeel_gmw_poll (hsD.stepBackdoor (.queryWire w (.gate (.const false)))) (fun s₁ =>
      let r := s₁.stepBackdoor (gmwCodeCap 1 wI (D κ).code) (.queryOpen w 0)
      pure (.inr (.inr (.inr r.1)), r.2))
    (by
      dsimp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run]
      exact ite_eq_right hne) _ h1
  dsimp only [AuthGMWSim.qIdealBack, DSHonestRun] at h2
  rw [pure_bind, dsRun_gmw_map, dsRun_honest_map] at h2
  have h2' := (OracleComp.isCostBounded_map_iff _ _ _).mp h2
  rw [bind_assoc, runFrom_gmw_query_bind] at h2'
  dsimp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run,
    gmwFamilyPollSubmitted] at h2'
  rw [ite_eq_right hne, bind_assoc, bind_assoc] at h2'
  exact absurd (dsPeel_honest h2').1 (by decide)

private theorem dsNotBound_empty_one_of_sim {wIn wRand wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (1 * wIn κ + wRand κ) (1 * wOut κ)}
    {NQ SubR : Type} (κ : ℕ) (S : (cap : ℕ → ℕ) → Adversary 1 (RoutedNetQ 1 (AuthGMWInput 1) NQ)
      (RoutedNetR AuthGMWOutput (AuthGMWNetR ⊕ SubR))
      (RoutedNetQ 1 (AuthGMWInput 1) (AuthGMWBackQ 1)) (RoutedNetR AuthGMWOutput (AuthGMWBackR 1)))
    (q : NQ) (sS : (S (dsFamCap wIn wRand wOut C) κ ∅).State)
    (hhandle :
      let cap := dsFamCap wIn wRand wOut C κ
      let w := gmwZeroBarrier 1 (wIn κ + wRand κ)
      let bc := MultiBCState.init (authGMWBCCap 1 (dsFamCap wIn wRand wOut C) κ) 1 ∅
      let sR : Relay1State := { base := { bc := bc } }
      let sAG : AuthGMWSimWordState 1 := { AuthGMWSimWordState.init 1 κ cap ∅ with
        st := { party := fun _ => { wire := { ready := [w], zeroCommitted := true } } } }
      ∃ f : _ → _,
        ((dsSfeSim wIn wRand wOut C S κ ∅).handle
            (.inr (.inr (.inr (.inr (.inr q)))))).run
            ((sS, DenseAuthState.empty cap false), PUnit.unit) =
          f <$> dsLiftProg wIn wRand wOut (dsXorD wIn wRand wOut C) κ ∅
            (DenseAuthState.empty cap false) (dsStartOpenProg cap κ w sR sAG))
    (hb : (dsSfeSim wIn wRand wOut C S κ ∅).IsExtQueryBounded 2) : False := by
  obtain ⟨_, hq⟩ := hhandle
  have h0 := hb (.inr (.inr (.inr (.inr (.inr q)))))
    ((sS, DenseAuthState.empty (dsFamCap wIn wRand wOut C κ) false), PUnit.unit)
  rw [hq] at h0
  exact dsNotBound_empty_one_run ((OracleComp.isCostBounded_map_iff _ _ _).mp h0)

/-- The budget `randSFESimOfDolevStrongExtBound ∅ = 3` is sharp at `n = 1` over arbitrary
pre-states: `startOpen` on the zero-barrier wire emits `3` external queries. -/
theorem not_isExtQueryBounded_randSFESimOfDolevStrong_empty_one (t : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (1 * wIn κ + wRand κ) (1 * wOut κ)) (κ : ℕ) :
    ¬ (randSFESimOfDolevStrong 1 t wIn wRand wOut C κ ∅).IsExtQueryBounded 2 := fun h => by
  have hw : gmwZeroBarrier 1 (wIn κ + wRand κ) < dsFamCap wIn wRand wOut C κ := by
    rw [dsFamCap, gmwCircuitFamilyCap_eq_code]
    simp only [gmwCodeCap, gmwCodeOutBase, gmwGateBase, gmwZeroBarrier]
    omega
  obtain ⟨sDS, _⟩ :=
    (authGMWWordSlotSimOfDolevStrong 1 t (dsFamCap wIn wRand wOut C) κ ∅).init.eval.support_nonempty
  dsimp only [randSFESimOfDolevStrong, fullCorruptionSim] at h
  rw [ite_eq_right (by decide)] at h
  let bc := MultiBCState.init (n := 1) (authGMWBCCap 1 (dsFamCap wIn wRand wOut C) κ) 1 ∅
  let w := gmwZeroBarrier 1 (wIn κ + wRand κ)
  let sR : Relay1State := { base := { bc := bc } }
  let sAG : AuthGMWSimWordState 1 := { AuthGMWSimWordState.init 1 κ (dsFamCap wIn wRand wOut C κ) ∅
    with st := { party := fun _ => { wire := { ready := [w], zeroCommitted := true } } } }
  exact dsNotBound_empty_one_of_sim κ (authGMWWordSimOfDolevStrong 1 t)
    (.outer (.step (.startOpen 0 w 0))) (sDS, (sR, sAG))
    ⟨_, dsHandle1_sfe_of_bc (C := C) (authGMWWordSimOfDolevStrong 1 t) κ
      (.outer (.step (.startOpen 0 w 0))) (sDS, (sR, sAG)) _ (fun p => (sDS, p)) _
      ((dsLift_slot0 t _ κ ∅ (.startOpen 0 w 0) sDS (sR, sAG) _
        (dsOfBC1_handle_startOpen _ κ w hw sR rfl sAG)).trans
        (Functor.map_map (fun res : AuthGMWNetR × (Relay1State × AuthGMWSimWordState 1) =>
            (res.1, (sDS, res.2)))
          (fun res => (Sum.inr (Sum.inl res.1), res.2)) _).symm)⟩ h

/-- The budget `randSFESimOfDolevStrongExtBound ∅ = 3` is sharp at `n = 1` for
`randSFESimOfDolevStrongBitOT` over arbitrary pre-states. -/
theorem not_isExtQueryBounded_randSFESimOfDolevStrongBitOT_empty_one (t : ℕ)
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (1 * wIn κ + wRand κ) (1 * wOut κ)) (κ : ℕ) :
    ¬ (randSFESimOfDolevStrongBitOT 1 t wIn wRand wOut C κ ∅).IsExtQueryBounded 2 := fun h => by
  have hw : gmwZeroBarrier 1 (wIn κ + wRand κ) < dsFamCap wIn wRand wOut C κ := by
    rw [dsFamCap, gmwCircuitFamilyCap_eq_code]
    simp only [gmwCodeCap, gmwCodeOutBase, gmwGateBase, gmwZeroBarrier]
    omega
  obtain ⟨sTail, _⟩ := (authGMWWordTailSimOfDolevStrongBitOT 1 t (dsFamCap wIn wRand wOut C) κ ∅
      ).init.eval.support_nonempty
  obtain ⟨sDS, _⟩ :=
    (authGMWWordSlotSimOfDolevStrong 1 t (dsFamCap wIn wRand wOut C) κ ∅).init.eval.support_nonempty
  dsimp only [randSFESimOfDolevStrongBitOT, fullCorruptionSim] at h
  rw [ite_eq_right (by decide)] at h
  let bc := MultiBCState.init (n := 1) (authGMWBCCap 1 (dsFamCap wIn wRand wOut C) κ) 1 ∅
  let w := gmwZeroBarrier 1 (wIn κ + wRand κ)
  let sR : Relay1State := { base := { bc := bc } }
  let sAG : AuthGMWSimWordState 1 := { AuthGMWSimWordState.init 1 κ (dsFamCap wIn wRand wOut C κ) ∅
    with st := { party := fun _ => { wire := { ready := [w], zeroCommitted := true } } } }
  exact dsNotBound_empty_one_of_sim κ (authGMWWordSimOfDolevStrongBitOT 1 t)
    (.outer (.step (.startOpen 0 w 0))) (sTail, (sDS, (sR, sAG)))
    ⟨_, dsHandle1_sfe_of_bc (C := C) (authGMWWordSimOfDolevStrongBitOT 1 t) κ
      (.outer (.step (.startOpen 0 w 0))) (sTail, (sDS, (sR, sAG))) _
      (fun p => (sTail, (sDS, p))) _
      ((dsLift_bitOT t _ κ ∅ (.startOpen 0 w 0) sTail sDS (sR, sAG) _
        (dsOfBC1_handle_startOpen _ κ w hw sR rfl sAG)).trans
        (Functor.map_map (fun res : AuthGMWNetR × (Relay1State × AuthGMWSimWordState 1) =>
            (res.1, (sTail, (sDS, res.2))))
          (fun res => (Sum.inr (Sum.inl res.1), res.2)) _).symm)⟩ h

private theorem dsRunFrom_relaySyncPeers {n : ℕ} (cap : ℕ → ℕ) (κ M w : ℕ)
    (hw : w < M) (hcap : cap κ = M) (Cset : Finset (Fin n)) (r : Fin n)
    (sAG : AuthGMWSimWordState n) (hor : ∀ j, (j, w, r) ∈ sAG.st.pub.openReady) :
    (authGMWSimWord n cap κ Cset).runFrom
      (relaySyncPeers Cset fun j => .startOpen j w r) sAG = pure ((), sAG) := by
  suffices h : ∀ l : List (Fin n),
      (authGMWSimWord n cap κ Cset).runFrom
        (l.foldlM (fun _ j => if j ∈ Cset then
          relayCall (.outer (.startOpen j w r)) >>= fun _ => pure () else pure ()) ()) sAG =
        pure ((), sAG) from h (List.finRange n)
  intro l
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldlM_cons]
    by_cases hj : j ∈ Cset
    · have hstep : (authGMWSimWord n cap κ Cset).runFrom
          (relayCall (.outer (.startOpen j w r))) sAG = pure (Sum.inl .ack, sAG) := by
        refine (dsRunFrom_relay_outer cap κ Cset (.startOpen j w r) sAG).trans ?_
        simp only [simNetWord, simStartOpenWord, hcap, hj, ↓reduceIte, decide_eq_true hw,
          List.contains_eq_mem, hor j, decide_true, Bool.not_true, Bool.and_false,
          Bool.false_eq_true, map_pure]
        rfl
      rw [ite_eq_left hj, bind_assoc, show (authGMWSimWord n cap κ Cset).runFrom _ sAG = _ from
        Machine.runFrom_bind (authGMWSimWord n cap κ Cset)
          (relayCall (.outer (.startOpen j w r))) _ sAG, hstep, pure_bind]
      exact ih
    · simpa only [hj, ↓reduceIte, pure_bind] using ih

private theorem dsExists_sendOpen_witness {n : ℕ} (κ M w : ℕ) (hw : w < M)
    {Cset : Finset (Fin n)} {r : Fin n} (hr : r ∈ Cset) (hneU : Cset ≠ Finset.univ) :
    ∃ (h₀ : Fin n) (sAG : AuthGMWSimWordState n) (sR : AuthGMWBCRelayState n)
      (f : Option AuthGMWOutput → ProbOracleComp (IdealNetSpec n)
        (AuthGMWNetR × AuthGMWSimWordState n)),
      h₀ ∉ Cset ∧ AuthGMWWordState.allOpenStarted (sR.view h₀) w r = true ∧
      (∀ (cap : ℕ → ℕ), cap κ = M → (authGMWSimWord n cap κ Cset).runFrom
          (relaySyncPeers Cset fun j => .startOpen j w r) sAG = pure ((), sAG)) ∧
      simNetWord κ M Cset (.sendOpen h₀ w r) sAG =
        forCorrupt Cset (fun _ => .openTo w r) >>= fun _ =>
          AuthGMWSim.qIdealBack (.deliverOpen w r) >>= fun _ =>
            AuthGMWSim.qIdealParty r (.queryOpen w) >>= f := by
  have hH : (Finset.univ \ Cset).Nonempty := Finset.sdiff_nonempty.mpr fun hs =>
    hneU (Finset.eq_univ_of_forall fun i => hs (Finset.mem_univ i))
  let h₀ := (Finset.univ \ Cset).min' hH
  have hh₀ : h₀ ∉ Cset := (Finset.mem_sdiff.mp (Finset.min'_mem _ hH)).2
  have hne : h₀ ≠ r := fun he => hh₀ (he ▸ hr)
  let mId := mpGMWMulId κ w (.pad (pairRoleOf r h₀))
  let hm0 : HComMulWordState := { HComMulWordState.init (mId + 1) ∅ with
    flags := { shares := [(mId, (false, false))], deliv0 := [mId], deliv1 := [mId] } }
  have hpad : authGMWExtractMulShare (pairReplyWord (fun _ => hm0) h₀ r (.queryMul mId)) =
      some false := by
    dsimp only [pairReplyWord, findPair?]
    rw [dite_eq_left hne, congrArg Prod.fst (HComMulWordState.stepInput_toHComMulState _ _ hm0)]
    dsimp only [HComMulState.stepInput]
    rw [HComMulWordState.toHComMulState_cap]
    simp [HComMulWordState.toHComMulState, HComMulWordState.mulSlot, HComMulWordState.cap,
      HComMulWordState.init, HComAndWordState.init, HCom2WordState.init, HComWordState.init,
      mkBool2, hm0, authGMWExtractMulShare]
  let orL : List (Fin n × ℕ × Fin n) := (List.finRange n).map fun j => (j, w, r)
  let sAG : AuthGMWSimWordState n := { AuthGMWSimWordState.init n κ M Cset with
    st := { party := fun _ => { openSt := { openStarted := [(w, r)] } }
            pub := { openReady := orL } }
    hm := fun _ => hm0 }
  let sR : AuthGMWBCRelayState n :=
    { bc := MultiBCState.init 0 1 Cset, view := fun _ => { openReady := orL } }
  have hallO : AuthGMWWordState.allOpenStarted sAG.st.pub w r = true := by
    simp [AuthGMWWordState.allOpenStarted, sAG, orL]
  have hpiv : isPivot Cset h₀ = true := by simp [isPivot, pivot?, hH, h₀]
  have hsim : ∃ f : Option AuthGMWOutput → ProbOracleComp (IdealNetSpec n)
      (AuthGMWNetR × AuthGMWSimWordState n),
      simNetWord κ M Cset (.sendOpen h₀ w r) sAG =
        forCorrupt Cset (fun _ => .openTo w r) >>= fun _ =>
          AuthGMWSim.qIdealBack (.deliverOpen w r) >>= fun _ =>
            AuthGMWSim.qIdealParty r (.queryOpen w) >>= f := by
    dsimp only [simNetWord, simSendOpenWord]
    rw [ite_eq_left hne, ite_eq_right hh₀, hallO]
    simp only [sAG, decide_eq_true hw, Bool.not_false, List.contains_cons, beq_self_eq_true,
      Bool.true_or, List.contains_nil, Bool.and_self, ↓reduceIte, hpad, hpiv, hr, map_eq_pure_bind,
      bind_assoc, mId]
    exact ⟨_, rfl⟩
  obtain ⟨f, hf⟩ := hsim
  exact ⟨h₀, sAG, sR, f, hh₀, hallO,
    fun cap hcap => dsRunFrom_relaySyncPeers cap κ M w hw hcap Cset r sAG fun j =>
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, hf⟩

private theorem dsNotBound_pred_run {n : ℕ} {wIn wRand wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)}
    {κ : ℕ} {Cset : Finset (Fin n)} (hneU : Cset ≠ Finset.univ) {r : Fin n} (hr : r ∈ Cset)
    (hw : gmwCodeOutBase n (wIn κ + wRand κ) (dsXorD wIn wRand wOut C κ).code <
      gmwCodeCap n (wIn κ + wRand κ) (dsXorD wIn wRand wOut C κ).code)
    {f : Option _ → ProbOracleComp (IdealNetSpec n) (AuthGMWNetR × AuthGMWSimWordState n)}
    (h1 : let D := dsXorD wIn wRand wOut C; let M := gmwCodeCap n (wIn κ + wRand κ) (D κ).code
      let w := gmwCodeOutBase n (wIn κ + wRand κ) (D κ).code
      DSHonestRun wIn wRand κ Cset ((maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ)
        wOut D κ Cset).runFrom (dsLiftI (forCorrupt Cset (fun _ => .openTo w r) >>= fun _ =>
          AuthGMWSim.qIdealBack (.deliverOpen w r) >>= fun _ =>
            AuthGMWSim.qIdealParty r (.queryOpen w) >>= f))
        (witnessDense M (List.replicate M (fun _ => false)) true)) (2 * Cset.card + 3)) :
    False := by
  let D := dsXorD wIn wRand wOut C; let wI := wIn κ + wRand κ
  let M := gmwCodeCap n wI (D κ).code; let w := gmwCodeOutBase n wI (D κ).code
  have hwz : w ≠ gmwZeroBarrier n wI :=
    Nat.ne_of_gt (by simp only [w, gmwCodeOutBase, gmwGateBase, gmwZeroBarrier]; omega)
  let opd : List (Fin n → Bool) := List.replicate M (fun _ => false)
  have hsD := witnessDense_valid M (opd := opd) (by simp [opd]) true
  have h2 := dsPeel_foldlM_corrupt Cset (fun p m => DSHonestRun wIn wRand κ Cset
      ((maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut D κ Cset).runFrom
        (dsLiftI p) (witnessDense M opd true)) m) _ (fun j hj _ _ hm => by
      simp only [AuthGMWSim.qIdealParty, bind_assoc, pure_bind] at hm
      have hm' := dsPeel_gmw_poll hsD (fun s₁ =>
          pure (.inr (.inr (.inl (s₁.stepInput M j (.openTo w r)).1)),
            (s₁.stepInput M j (.openTo w r)).2)) (by
        dsimp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run]
        rw [ite_eq_right hneU, ite_eq_left hj]) _ hm
      simpa only [show (witnessDense M opd true).stepInput M j (.openTo w r) =
          (none, witnessDense M opd true) by
        simp only [DenseAuthState.stepInput, witnessDense, opd, List.getD_eq_getElem?_getD,
          List.getElem?_replicate, show w < M from hw, ↓reduceIte, decide_true, Option.getD_some,
          Bool.not_true, Bool.and_false, Bool.false_eq_true], pure_bind, subReply] using hm') _ h1
  set opd' := DenseAuthState.setRow opd w (Function.update (opd.getD w (fun _ => false)) r true)
  have hset : opd'.getD w (fun _ => false) r = true := by
    simp only [opd', DenseAuthState.setRow, List.getD_eq_getElem?_getD,
      List.getElem?_set_self (by simp [opd, show w < M from hw] : w < opd.length), Option.getD_some]
    exact (Vector.getElem_ofFn _).trans (by rw [Fin.eta, Function.update_self])
  simp only [AuthGMWSim.qIdealBack, bind_assoc] at h2
  have h2a := dsPeel_gmw_poll hsD (fun s₁ => let s₂ := (s₁.stepBackdoor M (.deliverOpen w r)).2
      gmwFamilyDeliverOpenSync wI (D κ).code Cset s₁ s₂ w r >>= fun _ =>
        pure (.inr (.inr (.inr .ack)), s₂)) (by
      dsimp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run]
      exact ite_eq_right hneU) _ h2
  dsimp only [gmwFamilyDeliverOpenSync] at h2a
  rw [show ((witnessDense M opd true).stepBackdoor M (.deliverOpen w r)).2 =
      witnessDense M opd' true by simp [opd', witnessDense, DenseAuthState.stepBackdoor,
        show w < M from hw, opd, List.getD_eq_getElem?_getD]] at h2a
  simp only [witnessDense, hset, show opd.getD w (fun _ => false) r = false by
      simp [opd, List.getD_eq_getElem?_getD, show w < M from hw],
    Bool.not_false, Bool.and_self, ↓reduceIte, gmwFamilyFlushCorrupt, bind_assoc] at h2a
  have h2b := dsPeel_foldlM_corrupt Cset (DSHonestRun wIn wRand κ Cset) _ (fun _ _ _ _ hm =>
    (dsPeel_honest (by simpa only [bind_assoc, pure_bind] using hm)).2 (.inl none)) _ h2a
  simp only [hr, decide_true, Bool.true_or, ↓reduceIte, bind_assoc, pure_bind] at h2b
  have h3 := (dsPeel_honest h2b).2 (.inr .ack)
  simp only [AuthGMWSim.qIdealParty, bind_assoc] at h3
  have h4 := dsPeel_gmw_poll (witnessDense_valid M (opd := opd')
      (by simp [opd', DenseAuthState.setRow, opd]) true)
    (fun s₁ => gmwFamilyCorruptOpenReply wI (D κ).code s₁ r w >>=
      fun rep => pure (.inr (.inr (.inl rep)), s₁)) (by
      dsimp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run]
      rw [ite_eq_right hneU, ite_eq_left hr]) _ h3
  dsimp only [gmwFamilyCorruptOpenReply, witnessDense] at h4
  rw [decide_eq_true hw, hset, Bool.and_self, ite_eq_left rfl, ite_eq_right hwz,
    ite_eq_left (le_refl w)] at h4
  exact absurd (dsPeel_honest (by simpa only [bind_assoc] using h4)).1 (by omega)

private theorem dsOfBC_handle_sendOpen {n : ℕ} (hne1 : n ≠ 1) (cap : ℕ → ℕ)
    {κ : ℕ} {Cset : Finset (Fin n)} {h₀ r : Fin n} {w : ℕ}
    (hh₀ : h₀ ∉ Cset) (sR : AuthGMWBCRelayState n)
    (hallO : AuthGMWWordState.allOpenStarted (sR.view h₀) w r = true) (sAG : AuthGMWSimWordState n)
    (hpeers : (authGMWSimWord n cap κ Cset).runFrom
      (relaySyncPeers Cset fun j => .startOpen j w r) sAG = pure ((), sAG)) :
    ∃ (sBC : (authGMWSimWordOfBC n cap κ Cset).State)
      (g : AuthGMWSimWordState n → (authGMWSimWordOfBC n cap κ Cset).State),
      ((authGMWSimWordOfBC n cap κ Cset).handle (.inr (.outer (.step (.sendOpen h₀ w r))))).run
          sBC = (fun res => (Sum.inr (Sum.inl res.1), res.2)) <$>
          ((fun res => (res.1, g res.2)) <$> simNetWord κ (cap κ) Cset (.sendOpen h₀ w r) sAG) := by
  have haux (m : ℕ) (hm : n = m) (sR' : AuthGMWBCRelayState m) (hh₀' : (hm ▸ h₀) ∉ (hm ▸ Cset))
      (hallO' : AuthGMWWordState.allOpenStarted (sR'.view (hm ▸ h₀)) w (hm ▸ r) = true)
      (sAG' : AuthGMWSimWordState m)
      (hpeers' : (authGMWSimWord m cap κ (hm ▸ Cset)).runFrom
        (relaySyncPeers (hm ▸ Cset) fun j => .startOpen j w (hm ▸ r)) sAG' = pure ((), sAG')) :
      ((compSim (authGMWSimWord m cap) (authGMWBCRelay m cap) κ (hm ▸ Cset)).handle
        (.inr (.outer (.step (.sendOpen (hm ▸ h₀) w (hm ▸ r)))))).run (sR', sAG') =
      (fun res => (Sum.inr (Sum.inl res.1), (sR', res.2))) <$>
        simNetWord κ (cap κ) (hm ▸ Cset) (.sendOpen (hm ▸ h₀) w (hm ▸ r)) sAG' := by
    subst hm
    refine (dsComp_relay_outer cap κ Cset (.step (.sendOpen h₀ w r)) sR' sAG').trans ?_
    dsimp only [relayOuter, AuthGMWNetQ.bcKey, relayPrivate, privateRead?]
    rw [ite_eq_left ⟨hh₀', hallO'⟩]
    have hro : (OracleComp.interpret (authGMWSimWord n cap κ Cset).handler
        (relayCall (.outer (.sendOpen h₀ w r)))).run sAG' =
        (fun res => (Sum.inl res.1, res.2)) <$> simNetWord κ (cap κ) Cset (.sendOpen h₀ w r) sAG' :=
      dsRunFrom_relay_outer cap κ Cset (.sendOpen h₀ w r) sAG'
    refine (congrArg ((fun p => (Sum.inr (Sum.inl AuthGMWNetR.ack), (p.1, p.2))) <$> ·)
      ((OracleComp.run_interpret_bind (authGMWSimWord n cap κ Cset).handler _ _ sAG').trans
        (congrArg (· >>= _) hpeers'))).trans ?_
    refine (congrArg ((fun p => (Sum.inr (Sum.inl AuthGMWNetR.ack), (p.1, p.2))) <$> ·)
      ((pure_bind _ _).trans
        ((OracleComp.run_interpret_bind (authGMWSimWord n cap κ Cset).handler _ _ sAG').trans
          (by rw [hro])))).trans ?_
    dsimp only [simNetWord]
    simp only [Functor.map_map]
    change (fun p : AuthGMWBCRelayState n × AuthGMWSimWordState n =>
        (Sum.inr (Sum.inl AuthGMWNetR.ack), p.1, p.2)) <$>
      (((fun a : AuthGMWSimWordState n => (Sum.inl AuthGMWNetR.ack, a)) <$>
        simSendOpenWord κ (cap κ) Cset h₀ w r sAG') >>= fun x => pure (sR', x.2)) = _
    rw [bind_map_left, map_bind]
    simp only [map_pure]
    exact (map_eq_pure_bind _ _).symm
  cases n with
  | zero => exact ⟨(sR, sAG), fun st => (sR, st),
      (haux 0 rfl sR hh₀ hallO sAG hpeers).trans (by
        simp only [Functor.map_map]
        rfl)⟩
  | succ m => cases m with
    | zero => exact (hne1 rfl).elim
    | succ m => exact ⟨(sR, sAG), fun st => (sR, st),
        (haux (m + 2) rfl sR hh₀ hallO sAG hpeers).trans (by
          simp only [Functor.map_map]
          rfl)⟩

private theorem dsNotBound_pred_lift {n : ℕ} {NQ SubR : Type} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {κ : ℕ} {Cset : Finset (Fin n)} (hneU : Cset ≠ Finset.univ) {r : Fin n} (hr : r ∈ Cset)
    (hw : gmwCodeOutBase n (wIn κ + wRand κ) (dsXorD wIn wRand wOut C κ).code <
      gmwCodeCap n (wIn κ + wRand κ) (dsXorD wIn wRand wOut C κ).code)
    (S : (cap : ℕ → ℕ) → Adversary n (RoutedNetQ n (AuthGMWInput n) NQ)
      (RoutedNetR AuthGMWOutput (AuthGMWNetR ⊕ SubR))
      (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n)) (RoutedNetR AuthGMWOutput (AuthGMWBackR n)))
    (q : NQ) (sS : (S (dsFamCap wIn wRand wOut C) κ Cset).State) (sAG : AuthGMWSimWordState n)
    (h₀ : Fin n) (f : Option AuthGMWOutput → ProbOracleComp (IdealNetSpec n)
      (AuthGMWNetR × AuthGMWSimWordState n)) (g : AuthGMWNetR × AuthGMWSimWordState n →
      AuthGMWNetR × (S (dsFamCap wIn wRand wOut C) κ Cset).State)
    (hf : let w := gmwCodeOutBase n (wIn κ + wRand κ) (dsXorD wIn wRand wOut C κ).code
      let M := gmwCodeCap n (wIn κ + wRand κ) (dsXorD wIn wRand wOut C κ).code
      simNetWord κ M Cset (.sendOpen h₀ w r) sAG = forCorrupt Cset (fun _ => .openTo w r) >>=
        fun _ => AuthGMWSim.qIdealBack (.deliverOpen w r) >>=
          fun _ => AuthGMWSim.qIdealParty r (.queryOpen w) >>= f)
    (hsend : let w := gmwCodeOutBase n (wIn κ + wRand κ) (dsXorD wIn wRand wOut C κ).code
      ((S (dsFamCap wIn wRand wOut C) κ Cset).handle (.inr q)).run sS =
        (fun res => (Sum.inr (Sum.inl res.1), res.2)) <$>
          (g <$> simNetWord κ (dsFamCap wIn wRand wOut C κ) Cset (.sendOpen h₀ w r) sAG))
    (h0 : let M := gmwCodeCap n (wIn κ + wRand κ) (dsXorD wIn wRand wOut C κ).code
      ProbOracleComp.IsQueryBounded
        (((dsSfeSim wIn wRand wOut C S κ Cset).handle (.inr (.inr (.inr (.inr (.inr q)))))).run
          ((sS, witnessDense M (List.replicate M (fun _ => false)) true), PUnit.unit))
        (2 * Cset.card + 3)) : False := by
  have hcap : dsFamCap wIn wRand wOut C κ =
      gmwCodeCap n (wIn κ + wRand κ) (dsXorD wIn wRand wOut C κ).code :=
    gmwCircuitFamilyCap_eq_code n _ _ (dsXorD wIn wRand wOut C) κ
  dsimp only at h0
  rw [dsLift_sfe wIn wRand wOut C S κ Cset q sS _ _ hsend, hcap, hf] at h0
  dsimp only [dsLiftProg] at h0
  have h0' := (OracleComp.isCostBounded_map_iff _ _ _).mp h0
  rw [dsRun_gmw_map, dsRun_honest_map] at h0'
  exact dsNotBound_pred_run hneU hr hw
    (by simpa only [Functor.map_map] using (OracleComp.isCostBounded_map_iff _ _ _).mp h0')

/-- The partial-corruption budget `2 * Cset.card + 4` is sharp for `randSFESimOfDolevStrong` over
arbitrary pre-states for every `n`, `t`, nonempty proper `Cset`, and `κ` with `0 < wOut κ`. -/
theorem not_isExtQueryBounded_randSFESimOfDolevStrong_pred {n : ℕ} (t : ℕ)
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {κ : ℕ} (hwOut : 0 < wOut κ) {Cset : Finset (Fin n)}
    (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ) :
    ¬ (randSFESimOfDolevStrong n t wIn wRand wOut C κ Cset).IsExtQueryBounded
      (2 * Cset.card + 3) := by
  intro h
  have hne1 := dsNeOne hne0 hneU
  obtain ⟨r, hr⟩ := hne0
  let M := gmwCodeCap n (wIn κ + wRand κ) (dsXorD wIn wRand wOut C κ).code
  let w := gmwCodeOutBase n (wIn κ + wRand κ) (dsXorD wIn wRand wOut C κ).code
  have hw : w < M := by
    have hpos : 0 < n * wOut κ := Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt) hwOut
    simp only [M, w, gmwCodeCap, Circuit.code, List.length_ofFn]
    omega
  obtain ⟨h₀, sAG, sR, f, hh₀, hallO, hpeers, hf⟩ := dsExists_sendOpen_witness κ M w hw hr hneU
  obtain ⟨sDS, _⟩ := (authGMWWordSlotSimOfDolevStrong n t (dsFamCap wIn wRand wOut C) κ Cset
      ).init.eval.support_nonempty
  obtain ⟨sBC, g, hsend0⟩ := dsOfBC_handle_sendOpen hne1 _ hh₀ sR hallO sAG
      (hpeers _ (gmwCircuitFamilyCap_eq_code n _ _ (dsXorD wIn wRand wOut C) κ))
  have hsend := dsLift_slot0 t _ κ Cset (.sendOpen h₀ w r) sDS sBC _ hsend0
  dsimp only [randSFESimOfDolevStrong, fullCorruptionSim] at h
  rw [ite_eq_right hneU] at h
  exact dsNotBound_pred_lift wIn wRand wOut C hneU hr hw (authGMWWordSimOfDolevStrong n t)
    (.outer (.step (.sendOpen h₀ w r))) (sDS, sBC) sAG h₀ f
    (fun res => (res.1, (sDS, g res.2))) hf
    (by
      rw [hsend]
      simp only [Functor.map_map]
      rfl)
    (h (randSFEOfDolevStrongOuterQ (.sendOpen h₀ w r))
      (((sDS, sBC), witnessDense M (List.replicate M (fun _ => false)) true), PUnit.unit))

/-- The partial-corruption budget `2 * Cset.card + 4` is sharp for `randSFESimOfDolevStrongBitOT`
over arbitrary pre-states for every `n`, `t`, nonempty proper `Cset`, and `κ` with `0 < wOut κ`. -/
theorem not_isExtQueryBounded_randSFESimOfDolevStrongBitOT_pred {n : ℕ} (t : ℕ)
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {κ : ℕ} (hwOut : 0 < wOut κ) {Cset : Finset (Fin n)}
    (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ) :
    ¬ (randSFESimOfDolevStrongBitOT n t wIn wRand wOut C κ Cset).IsExtQueryBounded
      (2 * Cset.card + 3) := by
  intro h
  have hne1 := dsNeOne hne0 hneU
  obtain ⟨r, hr⟩ := hne0
  let M := gmwCodeCap n (wIn κ + wRand κ) (dsXorD wIn wRand wOut C κ).code
  let w := gmwCodeOutBase n (wIn κ + wRand κ) (dsXorD wIn wRand wOut C κ).code
  have hw : w < M := by
    have hpos : 0 < n * wOut κ := Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt) hwOut
    simp only [M, w, gmwCodeCap, Circuit.code, List.length_ofFn]
    omega
  obtain ⟨h₀, sAG, sR, f, hh₀, hallO, hpeers, hf⟩ := dsExists_sendOpen_witness κ M w hw hr hneU
  obtain ⟨sTail, _⟩ := (authGMWWordTailSimOfDolevStrongBitOT n t (dsFamCap wIn wRand wOut C) κ Cset
      ).init.eval.support_nonempty
  obtain ⟨sDS, _⟩ := (authGMWWordSlotSimOfDolevStrong n t (dsFamCap wIn wRand wOut C) κ Cset
      ).init.eval.support_nonempty
  obtain ⟨sBC, g, hsend0⟩ := dsOfBC_handle_sendOpen hne1 _ hh₀ sR hallO sAG
      (hpeers _ (gmwCircuitFamilyCap_eq_code n _ _ (dsXorD wIn wRand wOut C) κ))
  have hsend := dsLift_bitOT t _ κ Cset (.sendOpen h₀ w r) sTail sDS sBC _ hsend0
  dsimp only [randSFESimOfDolevStrongBitOT, fullCorruptionSim] at h
  rw [ite_eq_right hneU] at h
  exact dsNotBound_pred_lift wIn wRand wOut C hneU hr hw
    (authGMWWordSimOfDolevStrongBitOT n t) (.outer (.step (.sendOpen h₀ w r)))
    (sTail, (sDS, sBC)) sAG h₀ f (fun res => (res.1, (sTail, (sDS, g res.2)))) hf
    (by
      rw [hsend]
      simp only [Functor.map_map]
      rfl)
    (h (randSFEOfDolevStrongBitOTOuterQ (.sendOpen h₀ w r))
      (((sTail, (sDS, sBC)), witnessDense M (List.replicate M (fun _ => false)) true),
        PUnit.unit))

end Cslib.Crypto.Protocols.UC
