/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TypedPushPolyTimeDolevStrong.Budgets
import CslibFrontier.Crypto.Protocols.UC.ComposeStepConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.TypedPushBudgets.OfBC
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.HonestSimBudgets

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

Query peeling reuses the shared `RandSFE.HonestSimBudgets` helpers (`peel_randSFEHonest_query`,
`peel_randSFE_gmw_poll`, `le_of_isQueryBounded_randSFE_sendOpen_witness`), the `sendOpen`
pre-state witness `exists_sendOpen_witness_sim`, and the `n = 1` reduction
`authGMWSimWordOfBC_one_startOpen`; only the Dolev–Strong slot lifting and the `n ≠ 1` relay
reductions are local.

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

private theorem dsRun_gmw_map {n : ℕ} {α β : Type} (wI wOut : ℕ → ℕ)
    (D : (κ : ℕ) → Circuit Boolean.signature (n * wI κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) (f : α → β) (p : ProbOracleComp (IdealNetSpec n) α)
    (sD : DenseAuthState n) :
    (maliciousGMWCircuitFamilySim n wI wOut D κ Cset).runFrom (dsLiftI (f <$> p)) sD =
      Prod.map f id <$>
        (maliciousGMWCircuitFamilySim n wI wOut D κ Cset).runFrom (dsLiftI p) sD := by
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
  refine ((Machine.runFrom_map _ _ _ sAG).trans
    (congrArg _ (Machine.runFrom_query _ _ sAG))).trans ?_
  dsimp only [authGMWSimWord, StateT.run, handleWord]
  rw [Functor.map_map]
  rfl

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
  rw [Machine.runFrom_map, Machine.runFrom_query, hBC, Functor.map_map, Functor.map_map]
  rfl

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
    hetSub_handle_outer (In := AuthGMWInput n) (Out := AuthGMWOutput)
      (NetQ := AuthGMWBCNetQ n) (NetR := AuthGMWNetR) _ κ Cset (.step nq) sTail
  have hslot : (authGMWWordSimOfDolevStrong n t cap κ Cset).runFrom
      (f <$> ProbOracleComp.query (spec := netSpec _ _) (.inr (.outer (.step nq)))) (sDS, sBC) =
      (fun res => (f (Sum.inr (Sum.inl res.1)), (sDS, res.2))) <$> prog := by
    refine ((Machine.runFrom_map (authGMWWordSimOfDolevStrong n t cap κ Cset) f _ (sDS, sBC)).trans
      (congrArg _ (Machine.runFrom_query _ _ _))).trans ?_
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
    ∃ k : RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n) →
        (dsSfeSim wIn wRand wOut C S κ Cset).State,
      ((dsSfeSim wIn wRand wOut C S κ Cset).handle
          (.inr (.inr (.inr (.inr (.inr q)))))).run ((sS, sD), PUnit.unit) =
        queryNet (NetR := RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)) (.inr .query) >>=
          fun r₁ => queryNet (.inr .abort) >>= fun _ =>
            pure (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl .ack))))), k r₁) := by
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
  refine ⟨kSt, ?_⟩
  have heq := dsLift_sfe wIn wRand wOut C S κ Cset q sS sD _ hS
  dsimp only [dsLiftProg] at heq
  rw [runFrom_gmw_query_bind] at heq
  dsimp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run,
    gmwFamilyPollSubmitted] at heq
  rw [ite_eq_right hneU, bind_assoc, bind_assoc, runFrom_randSFEHonestSim_query_bind,
    map_bind] at heq
  refine heq.trans (bind_congr fun r₁ => ?_)
  dsimp only [kSt]
  rcases r₁ with _ | r <;> try cases r
  all_goals
    simp only [randSFESimReply, subReply, pure_bind, hne0, ↓reduceIte, bind_assoc,
      runFrom_randSFEHonestSim_query_bind, map_bind]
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
    ∃ k : RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n) →
        (compSim (randSFEHonestSim n wIn wRand)
          (hybridSim (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
            (NetQ := Unit) (NetR := Unit)
            (maliciousGMWCircuitFamilySimOfDolevStrong n t (fun κ => wIn κ + wRand κ)
              wOut (xorRandCircuit n wIn wRand wOut C))) κ Cset).State,
      ((compSim (randSFEHonestSim n wIn wRand)
          (hybridSim (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
            (NetQ := Unit) (NetR := Unit)
            (maliciousGMWCircuitFamilySimOfDolevStrong n t (fun κ => wIn κ + wRand κ)
              wOut (xorRandCircuit n wIn wRand wOut C))) κ Cset).handle
          (randSFEOfDolevStrongOuterQ .abort)).run sA =
        queryNet (NetR := RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)) (.inr .query) >>=
          fun r₁ => queryNet (.inr .abort) >>= fun _ =>
            pure (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl .ack))))), k r₁) := by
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
    ∃ k : RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n) →
        (compSim (randSFEHonestSim n wIn wRand)
          (hybridSim (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
            (NetQ := Unit) (NetR := Unit)
            (maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t (fun κ => wIn κ + wRand κ)
              wOut (xorRandCircuit n wIn wRand wOut C))) κ Cset).State,
      ((compSim (randSFEHonestSim n wIn wRand)
          (hybridSim (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
            (NetQ := Unit) (NetR := Unit)
            (maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t (fun κ => wIn κ + wRand κ)
              wOut (xorRandCircuit n wIn wRand wOut C))) κ Cset).handle
          (randSFEOfDolevStrongBitOTOuterQ .abort)).run sA =
        queryNet (NetR := RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply n)) (.inr .query) >>=
          fun r₁ => queryNet (.inr .abort) >>= fun _ =>
            pure (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl .ack))))), k r₁) := by
  rcases sA with ⟨⟨⟨sTail, sDS, sBC⟩, sD⟩, ⟨⟩⟩
  obtain ⟨sBC', hBC⟩ := dsOfBC_handle_abort (dsNeOne hne0 hneU) _ hne0 hneU sBC
  have h1 := dsLift_bitOT t _ κ Cset .abort sTail sDS sBC _ hBC
  rw [map_bind] at h1
  exact dsHandle_abort_of_bc hne0 hneU (authGMWWordSimOfDolevStrongBitOT n t)
    (.outer (.step .abort)) (sTail, (sDS, sBC)) (sTail, (sDS, sBC')) sD
    (h1.trans (by
      rw [map_bind]
      rfl))

private theorem dsOfBC1_handle_startOpen (cap : ℕ → ℕ) {κ w : ℕ} (hw : w < cap κ)
    (sR : Relay1State) (hv : (sR.base.view 0).get (.openReady 0 w 0) = none)
    (sAG : AuthGMWSimWordState 1) :
    ∃ upd : RoutedNetR AuthGMWOutput (AuthGMWBackR 1) → RoutedNetR AuthGMWOutput (AuthGMWBackR 1) →
        Relay1State,
      ((authGMWSimWordOfBC 1 cap κ ∅).handle (.inr (.outer (.step (.startOpen 0 w 0))))).run
          (sR, sAG) =
        (fun res => (Sum.inr (Sum.inl res.1), res.2)) <$>
          (queryNet (.inr (.queryWire w (.gate (.const false)))) >>= fun a₁ =>
            queryNet (.inr (.queryOpen w 0)) >>= fun a₂ =>
              (fun sAG' => (AuthGMWNetR.ack, (upd a₁ a₂, sAG'))) <$>
                simStartOpenWord κ (cap κ) ∅ 0 w 0 sAG) := by
  have h := authGMWSimWordOfBC_one_startOpen cap hw sR hv sAG
  dsimp only at h
  rw [h]
  simp only [map_bind, Functor.map_map]
  exact ⟨_, rfl⟩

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

private theorem dsNotBound_empty_one_run {wIn wRand wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (1 * wIn κ + wRand κ) (1 * wOut κ)} {κ : ℕ}
    {β : Type} (g : RoutedNetR AuthGMWOutput (AuthGMWBackR 1) →
      RoutedNetR AuthGMWOutput (AuthGMWBackR 1) → AuthGMWSimWordState 1 → β)
    (h : let cap := dsFamCap wIn wRand wOut C κ
      let w := gmwZeroBarrier 1 (wIn κ + wRand κ)
      let sAG : AuthGMWSimWordState 1 := { AuthGMWSimWordState.init 1 κ cap ∅ with
        st := { party := fun _ => { wire := { ready := [w], zeroCommitted := true } } } }
      ProbOracleComp.IsQueryBounded (dsLiftProg wIn wRand wOut (dsXorD wIn wRand wOut C) κ ∅
        (DenseAuthState.empty cap false)
        (queryNet (.inr (.queryWire w (.gate (.const false)))) >>= fun a₁ =>
          queryNet (.inr (.queryOpen w 0)) >>= fun a₂ =>
            g a₁ a₂ <$> simStartOpenWord κ cap ∅ 0 w 0 sAG)) 2) : False := by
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
  have hsim : ∃ f : AuthGMWBackR 1 → ProbOracleComp (IdealNetSpec 1) (AuthGMWSimWordState 1),
      simStartOpenWord κ cap ∅ 0 w 0
        { AuthGMWSimWordState.init 1 κ cap ∅ with
          st := { party := fun _ => { wire := { ready := [w], zeroCommitted := true } } } } =
      AuthGMWSim.qIdealBack (.queryOpen w 0) >>= f := by
    simp only [simStartOpenWord, Finset.notMem_empty, ↓reduceIte, decide_eq_true hw,
      Bool.not_false, List.contains_cons, beq_self_eq_true, List.contains_nil, Bool.and_self,
      Bool.true_or, AuthGMWSim.openVote]
    exact ⟨_, rfl⟩
  obtain ⟨_, hsim⟩ := hsim
  dsimp only at h
  rw [hsim] at h
  have h1 := peel_randSFE_gmw_poll hsD (fun s₁ =>
      let r := s₁.stepBackdoor (gmwCodeCap 1 wI (D κ).code) (.queryWire w (.gate (.const false)))
      pure (.inr (.inr (.inr r.1)), r.2))
    (by
      dsimp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run]
      exact ite_eq_right hne) _ h
  have h2 := peel_randSFE_gmw_poll (hsD.stepBackdoor (.queryWire w (.gate (.const false))))
    (fun s₁ =>
      let r := s₁.stepBackdoor (gmwCodeCap 1 wI (D κ).code) (.queryOpen w 0)
      pure (.inr (.inr (.inr r.1)), r.2))
    (by
      dsimp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run]
      exact ite_eq_right hne) _ h1
  dsimp only [AuthGMWSim.qIdealBack] at h2
  rw [pure_bind, dsRun_gmw_map, dsRun_honest_map] at h2
  have h2' := (OracleComp.isCostBounded_map_iff _ _ _).mp h2
  rw [bind_assoc, runFrom_gmw_query_bind] at h2'
  dsimp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run,
    gmwFamilyPollSubmitted] at h2'
  rw [ite_eq_right hne, bind_assoc, bind_assoc] at h2'
  exact absurd (peel_randSFEHonest_query h2').1 (by decide)

private theorem dsNotBound_empty_one_of_sim {wIn wRand wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (1 * wIn κ + wRand κ) (1 * wOut κ)}
    {NQ SubR : Type} (κ : ℕ) (S : (cap : ℕ → ℕ) → Adversary 1 (RoutedNetQ 1 (AuthGMWInput 1) NQ)
      (RoutedNetR AuthGMWOutput (AuthGMWNetR ⊕ SubR))
      (RoutedNetQ 1 (AuthGMWInput 1) (AuthGMWBackQ 1)) (RoutedNetR AuthGMWOutput (AuthGMWBackR 1)))
    (q : NQ) (mk : Relay1State × AuthGMWSimWordState 1 → (S (dsFamCap wIn wRand wOut C) κ ∅).State)
    (hS : ∀ (sBC : Relay1State × AuthGMWSimWordState 1)
      (P : ProbOracleComp (IdealNetSpec 1) (AuthGMWNetR × (Relay1State × AuthGMWSimWordState 1))),
      ((authGMWSimWordOfBC 1 (dsFamCap wIn wRand wOut C) κ ∅).handle
          (.inr (.outer (.step (.startOpen 0 (gmwZeroBarrier 1 (wIn κ + wRand κ)) 0))))).run sBC =
        (fun res => (Sum.inr (Sum.inl res.1), res.2)) <$> P →
      ((S (dsFamCap wIn wRand wOut C) κ ∅).handle (.inr q)).run (mk sBC) =
        (fun res => (Sum.inr (Sum.inl res.1), res.2)) <$> ((fun res => (res.1, mk res.2)) <$> P))
    (hb : (dsSfeSim wIn wRand wOut C S κ ∅).IsExtQueryBounded 2) : False := by
  let cap := dsFamCap wIn wRand wOut C κ
  let w := gmwZeroBarrier 1 (wIn κ + wRand κ)
  have hw : w < cap := by
    simp only [w, cap, gmwCircuitFamilyCap_eq_code, gmwCodeCap, gmwCodeOutBase, gmwGateBase,
      gmwZeroBarrier]
    omega
  let sR : Relay1State :=
    { base := { bc := MultiBCState.init (authGMWBCCap 1 (dsFamCap wIn wRand wOut C) κ) 1 ∅ } }
  let sAG : AuthGMWSimWordState 1 := { AuthGMWSimWordState.init 1 κ cap ∅ with
    st := { party := fun _ => { wire := { ready := [w], zeroCommitted := true } } } }
  obtain ⟨upd, hBC⟩ := dsOfBC1_handle_startOpen (dsFamCap wIn wRand wOut C) hw sR rfl sAG
  have h0 := (congrArg (ProbOracleComp.IsQueryBounded · 2) (dsHandle1_sfe_of_bc S κ q
    (mk (sR, sAG)) (DenseAuthState.empty cap false) mk _ (hS _ _ hBC))).mp
    (hb (.inr (.inr (.inr (.inr (.inr q))))) ((mk (sR, sAG), DenseAuthState.empty cap false),
      PUnit.unit))
  exact dsNotBound_empty_one_run (fun a₁ a₂ sAG' => (AuthGMWNetR.ack, (upd a₁ a₂, sAG')))
    ((OracleComp.isCostBounded_map_iff _ _ _).mp h0)

/-- The budget `randSFESimOfDolevStrongExtBound ∅ = 3` is sharp at `n = 1` over arbitrary
pre-states: `startOpen` on the zero-barrier wire emits `3` external queries. -/
theorem not_isExtQueryBounded_randSFESimOfDolevStrong_empty_one (t : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (1 * wIn κ + wRand κ) (1 * wOut κ)) (κ : ℕ) :
    ¬ (randSFESimOfDolevStrong 1 t wIn wRand wOut C κ ∅).IsExtQueryBounded 2 := fun h => by
  obtain ⟨sDS⟩ := exists_sub_states
    (authGMWWordSlotSimOfDolevStrong 1 t (dsFamCap wIn wRand wOut C) κ ∅)
  dsimp only [randSFESimOfDolevStrong, fullCorruptionSim] at h
  rw [ite_eq_right (by decide)] at h
  exact dsNotBound_empty_one_of_sim κ (authGMWWordSimOfDolevStrong 1 t)
    (.outer (.step (.startOpen 0 _ 0))) (fun p => (sDS, p))
    (fun sBC P hBC => (dsLift_slot0 t _ κ ∅ _ sDS sBC P hBC).trans
      (Functor.map_map (fun res : AuthGMWNetR × (Relay1State × AuthGMWSimWordState 1) =>
        (res.1, (sDS, res.2))) (fun res => (Sum.inr (Sum.inl res.1), res.2)) P).symm) h

/-- The budget `randSFESimOfDolevStrongExtBound ∅ = 3` is sharp at `n = 1` for
`randSFESimOfDolevStrongBitOT` over arbitrary pre-states. -/
theorem not_isExtQueryBounded_randSFESimOfDolevStrongBitOT_empty_one (t : ℕ)
    (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (1 * wIn κ + wRand κ) (1 * wOut κ)) (κ : ℕ) :
    ¬ (randSFESimOfDolevStrongBitOT 1 t wIn wRand wOut C κ ∅).IsExtQueryBounded 2 := fun h => by
  obtain ⟨sTail⟩ := exists_sub_states
    (authGMWWordTailSimOfDolevStrongBitOT 1 t (dsFamCap wIn wRand wOut C) κ ∅)
  obtain ⟨sDS⟩ := exists_sub_states
    (authGMWWordSlotSimOfDolevStrong 1 t (dsFamCap wIn wRand wOut C) κ ∅)
  dsimp only [randSFESimOfDolevStrongBitOT, fullCorruptionSim] at h
  rw [ite_eq_right (by decide)] at h
  exact dsNotBound_empty_one_of_sim κ (authGMWWordSimOfDolevStrongBitOT 1 t)
    (.outer (.step (.startOpen 0 _ 0))) (fun p => (sTail, (sDS, p)))
    (fun sBC P hBC => (dsLift_bitOT t _ κ ∅ _ sTail sDS sBC P hBC).trans
      (Functor.map_map (fun res : AuthGMWNetR × (Relay1State × AuthGMWSimWordState 1) =>
        (res.1, (sTail, (sDS, res.2)))) (fun res => (Sum.inr (Sum.inl res.1), res.2)) P).symm) h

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

private theorem dsExists_sendOpen_witness {n : ℕ} (cap : ℕ → ℕ) (κ M w : ℕ) (hw : w < M)
    (hcap : cap κ = M) {Cset : Finset (Fin n)} {r : Fin n} (hr : r ∈ Cset)
    (hneU : Cset ≠ Finset.univ) :
    ∃ (h₀ : Fin n) (sAG : AuthGMWSimWordState n)
      (f : Option AuthGMWOutput → ProbOracleComp (IdealNetSpec n)
        (AuthGMWNetR × AuthGMWSimWordState n))
      (sBC : (authGMWSimWordOfBC n cap κ Cset).State)
      (g : AuthGMWSimWordState n → (authGMWSimWordOfBC n cap κ Cset).State),
      simNetWord κ M Cset (.sendOpen h₀ w r) sAG =
        forCorrupt Cset (fun _ => .openTo w r) >>= (fun _ =>
          AuthGMWSim.qIdealBack (.deliverOpen w r) >>= fun _ =>
            AuthGMWSim.qIdealParty r (.queryOpen w) >>= f) ∧
      ((authGMWSimWordOfBC n cap κ Cset).handle (.inr (.outer (.step (.sendOpen h₀ w r))))).run
          sBC = (fun res => (Sum.inr (Sum.inl res.1), res.2)) <$>
          ((fun res => (res.1, g res.2)) <$> simNetWord κ (cap κ) Cset (.sendOpen h₀ w r) sAG) := by
  obtain ⟨h₀, sAG, hh₀, hor, f, hf⟩ := exists_sendOpen_witness_sim κ M w hw hr hneU
  let sR : AuthGMWBCRelayState n :=
    { bc := MultiBCState.init 0 1 Cset
      view := fun _ => { openReady := (List.finRange n).map fun j => (j, w, r) } }
  obtain ⟨sBC, g, hsend⟩ := dsOfBC_handle_sendOpen (dsNeOne ⟨r, hr⟩ hneU) cap hh₀ sR
    (by simp [AuthGMWWordState.allOpenStarted, sR]) sAG
    (dsRunFrom_relaySyncPeers cap κ M w hw hcap Cset r sAG hor)
  exact ⟨h₀, sAG, f, sBC, g, hf, hsend⟩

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
  have hle := le_of_isQueryBounded_randSFE_sendOpen_witness hr hneU hw _
    ((OracleComp.isCostBounded_map_iff _ _ _).mp h0')
  omega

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
  obtain ⟨r, hr⟩ := hne0
  let M := gmwCodeCap n (wIn κ + wRand κ) (dsXorD wIn wRand wOut C κ).code
  let w := gmwCodeOutBase n (wIn κ + wRand κ) (dsXorD wIn wRand wOut C κ).code
  have hw : w < M := by
    have hpos : 0 < n * wOut κ := Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt) hwOut
    simp only [M, w, gmwCodeCap, Circuit.code, List.length_ofFn]
    omega
  obtain ⟨h₀, sAG, f, sBC, g, hf, hsend0⟩ := dsExists_sendOpen_witness _ κ M w hw
    (gmwCircuitFamilyCap_eq_code n _ _ (dsXorD wIn wRand wOut C) κ) hr hneU
  obtain ⟨sDS⟩ := exists_sub_states
    (authGMWWordSlotSimOfDolevStrong n t (dsFamCap wIn wRand wOut C) κ Cset)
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
  obtain ⟨r, hr⟩ := hne0
  let M := gmwCodeCap n (wIn κ + wRand κ) (dsXorD wIn wRand wOut C κ).code
  let w := gmwCodeOutBase n (wIn κ + wRand κ) (dsXorD wIn wRand wOut C κ).code
  have hw : w < M := by
    have hpos : 0 < n * wOut κ := Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt) hwOut
    simp only [M, w, gmwCodeCap, Circuit.code, List.length_ofFn]
    omega
  obtain ⟨h₀, sAG, f, sBC, g, hf, hsend0⟩ := dsExists_sendOpen_witness _ κ M w hw
    (gmwCircuitFamilyCap_eq_code n _ _ (dsXorD wIn wRand wOut C) κ) hr hneU
  obtain ⟨sTail⟩ := exists_sub_states
    (authGMWWordTailSimOfDolevStrongBitOT n t (dsFamCap wIn wRand wOut C) κ Cset)
  obtain ⟨sDS⟩ := exists_sub_states
    (authGMWWordSlotSimOfDolevStrong n t (dsFamCap wIn wRand wOut C) κ Cset)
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
