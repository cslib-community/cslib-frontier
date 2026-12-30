/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.PolyTimeSFE
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.TypedPushPolyTimeSFEMultiParty.Budgets
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.Budgets
import CslibFrontier.Crypto.Protocols.UC.Machine.RunsTo
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Sharpness, Fuel Separations, and Honest-Run Witnesses for Multi-Party Polytime SFE

Proves `n = 1, Cset = ∅` pre-state sharpness of `maliciousGMWPolyTimeSimExtBound` and
`maliciousGMWOfBCSimExtBound`, `UC.TypedPush` fuel-timeout separations (reusing
`TypedPush.pushProbeEnv`, `TypedPush.repeatPushProbeEnv`, and
`TypedPush.advantage_typedPushGame_of_eval_run_eq_pure`), and `n = 1` ideal honest completion for
`maliciousGMWCircuitFamilySimOfBC`, `maliciousGMWCircuitFamilySimOfHCom2`, and
`maliciousGMWCircuitFamilySimOfHCom2OT` against `fsfePolyTime`. Real-side honest thresholds and
security transfers live in `TypedPushPolyTimeSFEMultiParty`.

## Model and scope

Original library infrastructure (no hardness assumptions), for the pull-based simulators and
their `ucTypedPushSystem` embedding (not native `PushComponent` or ITM):

* **Pre-state sharpness (`n = 1, Cset = ∅`):** over arbitrary pre-states (not claimed reachable from
  `init`), `OfBC` refutes `2` for all circuit families (`startOpen 0 0 0`, matching `3`); `OfHCom2`
  and `OfHCom2OT` refute `1` on the 1-bit `0`-gate identity circuit (`finalizeOpen 3 0`, matching
  `2`). `Cset = Finset.univ` (`0`) is exact; for `n ≥ 2`, nonzero branches are not proved tight.
* **Fuel-timeout separations:** scheduler timeouts, not protocol attacks: multi-query
  `repeatPushProbeEnv` on the `Unit` channel (`ucPullBridgeFuel bZ 1` vs. `0`) and its
  `Game.IndistinguishableWithin` refutation, full-corruption `pushProbeEnv` (ideal `≤ 2` / `≥ 3`
  vs. real `≤ 4` / `≥ 5`), and initial-state two-hop `pushProbeEnv` on partial-corruption `.abort`
  (all three) and `OfBC` `n = 1, ∅` `.step (.startOpen 0 0 0)` (ideal `≤ 6` / `≥ 7` vs. real `5`).
* **Single-party honest completion:** `polyTimeSFEMultiPartyHonestEnv` runs `18` queries (`2` party,
  `16` outer, `0` coins) for `n = 1`, `wIn = wOut = 1`, `Cset = ∅`, `F = Prod.snd`, on the explicit
  `0`-gate `Circuit.wiring Boolean.signature id` (not the compiled circuit of
  `exists_circuitFamily_eval_exec_eq_fsfePolyTime`). Because `pairCount 1 = 0`, pairwise traffic,
  cross-party broadcast receive, and AND-gate sacrifice are not exercised.

## Main definitions

In `Cslib.Crypto.Protocols.UC`:

* `polyTimeSFEMultiPartyHonestEnv`: 18-query `n = 1` honest environment (via outer-query embedding).

## Main results

In `Cslib.Crypto.Protocols.UC`:

* `not_isExtQueryBounded_maliciousGMWOfBCSim_one_two`,
  `not_isExtQueryBounded_maliciousGMWOfHCom2Sim_one_one`,
  `not_isExtQueryBounded_maliciousGMWOfHCom2OTSim_one_one`: `n = 1, ∅` pre-state sharpness.
* `eval_run_ucTypedPush_polyTimeSFEMultiParty_unit_repeat_threshold`,
  `not_ucTypedPush_polyTimeSFEMultiParty_indist_of_fuel_lt`,
  `eval_run_ucTypedPush_polyTimeSFEMultiParty_univ_probe_threshold`: repeat and `univ` timeouts.
* `eval_run_ucTypedPush_maliciousGMWOfBC_abort_threshold`,
  `eval_run_ucTypedPush_maliciousGMWOfHCom2_abort_threshold`,
  `eval_run_ucTypedPush_maliciousGMWOfHCom2OT_abort_threshold`,
  `eval_run_ucTypedPush_maliciousGMWOfBC_one_startOpen_threshold`: two-hop fuel-timeout separations.
* `isCostBounded_polyTimeSFEMultiPartyHonestEnv`, `isQueryBounded_polyTimeSFEMultiPartyHonestEnv`,
  `eval_exec_fsfePolyTime_maliciousGMWOfBC_honest_ideal`,
  `eval_exec_fsfePolyTime_maliciousGMWOfHCom2_honest_ideal`,
  `eval_exec_fsfePolyTime_maliciousGMWOfHCom2OT_honest_ideal`: honest-run budgets and ideal runs.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.1.2 and 4, as context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.UC.TypedPush Cslib.Probability
  AuthGMWSimWordState AuthGMWBCRelay
open AuthGMWSim (IdealNetSpec pivot? forCorrupt)
open scoped NNReal

/-! ### Outer-query and one-backdoor-query reductions -/

private abbrev GMWLift {n : ℕ} {α : Type} (p : ProbOracleComp (IdealNetSpec n) α) :=
  liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
    (NetQ := Unit) (NetR := Unit) p

private abbrev GMWRun {n : ℕ} {α : Type} (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) (p : ProbOracleComp (IdealNetSpec n) α)
    (sD : DenseAuthState n) :=
  (maliciousGMWCircuitFamilySim n wIn wOut C κ Cset).runFrom (GMWLift p) sD

section Outer

variable {n : ℕ} {wIn wOut : ℕ → ℕ}
  {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)}
  {κ : ℕ} {Cset : Finset (Fin n)}

private theorem gmwRun_map {α β : Type} (g : α → β) (p : ProbOracleComp (IdealNetSpec n) α)
    (s : DenseAuthState n) : GMWRun wIn wOut C κ Cset (g <$> p) s =
      Prod.map g _root_.id <$> GMWRun wIn wOut C κ Cset p s := by
  let G := maliciousGMWCircuitFamilySim n wIn wOut C κ Cset
  let s₀ : G.State := s
  exact (congrArg (fun q => G.runFrom q s₀) (OracleComp.interpret_map _ g p)).trans
    (Machine.runFrom_map G g (GMWLift p) s₀)

private theorem composeSim_handle_of_inner {NQ NR α : Type}
    (S : (ℕ → ℕ) → ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
      (RoutedNetQ n (AuthGMWInput n) NQ) (RoutedNetR AuthGMWOutput NR))
    {aq : RoutedNetQ n (AuthGMWInput n) NQ}
    {sA : (S (gmwCircuitFamilyCap n wIn wOut C) κ Cset).State} (sD : DenseAuthState n)
    {f : α → RoutedNetR AuthGMWOutput NR × (S (gmwCircuitFamilyCap n wIn wOut C) κ Cset).State}
    {p : ProbOracleComp (IdealNetSpec n) α}
    (hA : ((S (gmwCircuitFamilyCap n wIn wOut C) κ Cset).handle aq).run sA = f <$> p) :
    ((maliciousGMWCircuitFamilyComposeSim n wIn wOut C S κ Cset).handle (.inr (.inr aq))).run
        (sA, sD) = (fun (a, sD') => ((Sum.inr (Sum.inr (f a).1) :
          RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RoutedNetR AuthGMWOutput NR)),
        ((f a).2, sD'))) <$> GMWRun wIn wOut C κ Cset p sD := by
  change Equiv.prodAssoc _ _ _ <$> GMWRun wIn wOut C κ Cset (((fun r => Sum.inr (Sum.inr r)) <$>
    (S (gmwCircuitFamilyCap n wIn wOut C) κ Cset).handle aq).run sA) sD = _
  rw [StateT.run_map, hA, Functor.map_map]
  exact (congrArg _ (gmwRun_map _ p sD)).trans (Functor.map_map _ _ _)

private theorem ofHCom2_outer (nq : AuthGMWNetQ n)
    (sMH : (authGMWWordSimOfHCom2 n (gmwCircuitFamilyCap n wIn wOut C) κ Cset).State)
    (sAG : AuthGMWSimWordState n) (sD : DenseAuthState n) :
    ((maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C κ Cset).handle
        (maliciousGMWOfHCom2OuterQ nq)).run ((sMH, sAG), sD) =
      (fun ((r, sAG'), sD') => ((Sum.inr (Sum.inr (Sum.inr (Sum.inl r))) :
          RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfHCom2RealR n)),
        ((sMH, sAG'), sD'))) <$> GMWRun wIn wOut C κ Cset
          (simNetWord κ (gmwCircuitFamilyCap n wIn wOut C κ) Cset nq sAG) sD := by
  let cap := gmwCircuitFamilyCap n wIn wOut C
  let A := authGMWSimWord n cap κ Cset
  let sAG₀ : A.State := sAG
  refine composeSim_handle_of_inner
    (fun c => compSim (authGMWSimWord n c) (authGMWWordSimOfHCom2 n c)) sD
    (f := fun (res : AuthGMWNetR × AuthGMWSimWordState n) =>
      (Sum.inr (Sum.inl res.1), (sMH, res.2))) ?_
  change Equiv.prodAssoc _ _ _ <$> A.runFrom
    ((fun r => (outerReply r, sMH)) <$> ProbOracleComp.query (.inr (.outer nq))) sAG₀ = _
  rw [Machine.runFrom_map, Machine.runFrom_query]
  exact (congrArg _ (Functor.map_map _ _ _)).trans (Functor.map_map _ _ _)

private theorem ofHCom2OT_outer (nq : AuthGMWNetQ n)
    (sT : (authGMWWordTailSimOfHCom2OT n (gmwCircuitFamilyCap n wIn wOut C) κ Cset).State)
    (sMH : (authGMWWordSimOfHCom2 n (gmwCircuitFamilyCap n wIn wOut C) κ Cset).State)
    (sAG : AuthGMWSimWordState n) (sD : DenseAuthState n) :
    ((maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C κ Cset).handle
        (maliciousGMWOfHCom2OTOuterQ nq)).run (((sT, sMH), sAG), sD) =
      (fun ((r, sAG'), sD') => ((Sum.inr (Sum.inr (Sum.inr (Sum.inl r))) :
          RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfHCom2OTRealR n)),
        (((sT, sMH), sAG'), sD'))) <$> GMWRun wIn wOut C κ Cset
          (simNetWord κ (gmwCircuitFamilyCap n wIn wOut C κ) Cset nq sAG) sD := by
  let cap := gmwCircuitFamilyCap n wIn wOut C
  let A := authGMWSimWord n cap κ Cset
  let sAG₀ : A.State := sAG
  refine composeSim_handle_of_inner (authGMWWordSimOfHCom2OT n) sD
    (f := fun (res : AuthGMWNetR × AuthGMWSimWordState n) =>
      (Sum.inr (Sum.inl res.1), ((sT, sMH), res.2))) ?_
  have hT : ∀ st, ((authGMWWordTailSimOfHCom2OT n cap κ Cset).handle (.inr (.outer nq))).run st =
      (fun r => (outerReply r, st)) <$> ProbOracleComp.query (.inr (.outer nq)) := by
    dsimp only [authGMWWordTailSimOfHCom2OT]
    rw [hetMultiHybridSim_eq_pkg]
    exact fun _ => rfl
  have hM : ((authGMWWordSimOfHCom2 n cap κ Cset).handle (.inr (.outer nq))).run sMH =
      (fun r => (outerReply r, sMH)) <$> ProbOracleComp.query (.inr (.outer nq)) := rfl
  refine (congrArg (fun p => Equiv.prodAssoc _ _ _ <$> A.runFrom (Equiv.prodAssoc _ _ _ <$>
    (authGMWWordSimOfHCom2 n cap κ Cset).runFrom p sMH) sAG₀) (hT sT)).trans ?_
  simp only [Machine.runFrom_map, Machine.runFrom_query, hM, Functor.map_map]
  exact Functor.map_map _ _ _

private theorem gmw_runFrom_back {α : Type} (hneU : Cset ≠ Finset.univ)
    {bq : AuthGMWBackQ n} (hnoFlush : ∀ w r, bq = .deliverOpen w r → Cset = ∅)
    (k : RoutedNetR AuthGMWOutput (AuthGMWBackR n) → ProbOracleComp (IdealNetSpec n) α)
    (sD : DenseAuthState n) :
    let M := gmwCodeCap n (wIn κ) (C κ).code
    let step (s₁ : DenseAuthState n) :
        Option (SFEBackdoor n) × AuthGMWBackR n × DenseAuthState n :=
      match bq with
      | .abort =>
        if Cset.Nonempty then (some .abort, .ack, { s₁ with aborted := true }) else (none, .ack, s₁)
      | .deliverOpen w r =>
        let s₂ := (s₁.stepBackdoor M (.deliverOpen w r)).2
        let go := (s₂.opened.getD w (fun _ => false) r && !s₁.opened.getD w (fun _ => false) r) &&
          (gmwCodePartyOpenWires n (wIn κ) (C κ).code r).all
            (fun u => s₂.opened.toArray.getD u (fun _ => false) r)
        (if go then some (.deliver r) else none, .ack, s₂)
      | _ => (none, s₁.stepBackdoor M bq)
    GMWRun wIn wOut C κ Cset (queryNet (.inr bq) >>= k) sD =
      queryNet (.inr .query) >>= fun r₁ =>
        let sub := match r₁ with | .inr (.status st) => st.submitted | _ => fun _ => false
        let s₁ := (sD.normalizeCap M).syncHonest M (wIn κ) (gmwCodeWireSpec n (wIn κ) (C κ).code)
          (gmwCodePartyOpenWires n (wIn κ) (C κ).code) Cset sub
        match step s₁ with
        | (none, br, s₂) => GMWRun wIn wOut C κ Cset (k (.inr br)) s₂
        | (some bd, br, s₂) =>
          queryNet (.inr bd) >>= fun _ => GMWRun wIn wOut C κ Cset (k (.inr br)) s₂ := by
  intro M step
  have hfl (l : List (Fin n)) : l.foldlM (m := ProbOracleComp (netSpec
      (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n))) (fun _ _ => pure ()) () =
      pure () := by
    induction l with
    | nil => rfl
    | cons _ _ ih => simpa only [List.foldlM_cons, pure_bind] using ih
  refine (runFrom_gmw_query_bind wIn wOut C κ Cset (.inr bq) k sD).trans ?_
  dsimp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run,
    gmwFamilyPollSubmitted]
  rw [ite_eq_right hneU]
  refine Eq.trans (bind_assoc _ _ _) (Eq.trans (bind_assoc _ _ _)
    (congrArg _ (funext fun r₁ => ?_)))
  rcases r₁ with _ | (_ | _) <;>
    · dsimp only [M, step]
      rw [pure_bind]
      cases bq with
      | abort => split_ifs <;> rfl
      | deliverOpen w r =>
        dsimp only [gmwFamilyDeliverOpenSync, gmwFamilyFlushCorrupt]
        simp only [hnoFlush w r rfl, Finset.notMem_empty, ↓reduceIte, decide_false, Bool.false_or,
          hfl, pure_bind, Bool.and_eq_true, ite_and]
        split_ifs <;> simp only [bind_assoc, pure_bind] <;> rfl
      | _ => rfl

end Outer

private theorem ofBC_priv_outer {m κ : ℕ} {wIn wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature ((m + 2) * wIn κ) ((m + 2) * wOut κ)}
    {Cset : Finset (Fin (m + 2))} {nq : AuthGMWNetQ (m + 2)}
    (hbk : nq.bcKey = none) (hpr : privateRead? nq = none)
    (sR : AuthGMWBCRelayState (m + 2)) (sAG : AuthGMWSimWordState (m + 2))
    (sD : DenseAuthState (m + 2)) :
    ((maliciousGMWCircuitFamilySimOfBC (m + 2) wIn wOut C κ Cset).handle
        (maliciousGMWOfBCOuterQ (.step nq))).run ((sR, sAG), sD) =
      (fun ((_, sAG'), sD') => ((Sum.inr (Sum.inr (Sum.inr (Sum.inl .ack))) :
          RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWBCRealR (m + 2))),
        ((sR, sAG'), sD'))) <$> GMWRun wIn wOut C κ Cset
          (simNetWord κ (gmwCircuitFamilyCap (m + 2) wIn wOut C κ) Cset nq sAG) sD := by
  let cap := gmwCircuitFamilyCap (m + 2) wIn wOut C
  let A := authGMWSimWord (m + 2) cap κ Cset
  let sAG₀ : A.State := sAG
  refine composeSim_handle_of_inner (authGMWSimWordOfBC (m + 2)) sD
    (f := fun (res : AuthGMWNetR × AuthGMWSimWordState (m + 2)) =>
      (Sum.inr (Sum.inl .ack), (sR, res.2))) ?_
  change Equiv.prodAssoc _ _ _ <$> A.runFrom
    (((authGMWBCRelay (m + 2) cap κ Cset).handle (.inr (.outer (.step nq)))).run sR) sAG₀ = _
  simp only [authGMWBCRelay, StateT.run, relayOuter, hbk, relayPrivate, hpr, relayCall, queryNet,
    bind_pure_comp, Functor.map_map, Machine.runFrom_map, Machine.runFrom_query]
  exact Functor.map_map _ _ _

private theorem ofBC_one_startOpen {wIn wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (1 * wIn κ) (1 * wOut κ)}
    {κ w : ℕ} (hw : w < gmwCircuitFamilyCap 1 wIn wOut C κ)
    (sR : Relay1State) (hv : (sR.base.view 0).get (.openReady 0 w 0) = none)
    (sAG : AuthGMWSimWordState 1) (sD : DenseAuthState 1) :
    let c := gmwCircuitFamilyCap 1 wIn wOut C κ
    let upd (rw ro : AuthGMWBackR 1) : Relay1State :=
      { sR with
        base := (if sR.zeroInit && backWireDefined rw && backOpenVoted ro then some true
          else none).elim sR.base fun b => emit κ c (.openReady 0 w 0) b sR.base }
    ((maliciousGMWCircuitFamilySimOfBC 1 wIn wOut C κ ∅).handle
        (maliciousGMWOfBCOuterQ (.step (.startOpen 0 w 0)))).run ((sR, sAG), sD) =
      (fun ((sR', sAG'), sD') => ((Sum.inr (Sum.inr (Sum.inr (Sum.inl .ack))) :
          RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWBCRealR 1)),
        ((sR', sAG'), sD'))) <$> GMWRun wIn wOut C κ ∅
          (queryNet (.inr (.queryWire w (.gate (.const false)))) >>= fun r1 =>
            queryNet (.inr (.queryOpen w 0)) >>= fun r2 =>
              (fun res => (upd (match r1 with | .inr r => r | _ => .ack)
                  (match r2 with | .inr r => r | _ => .ack), res.2)) <$>
                simNetWord κ c ∅ (.startOpen 0 w 0) sAG) sD := by
  intro c upd
  let cap := gmwCircuitFamilyCap 1 wIn wOut C
  let P := peekSim (authGMWSimWord 1 cap) κ ∅
  let sAG₀ : P.State := sAG
  refine composeSim_handle_of_inner (authGMWSimWordOfBC 1) sD
    (f := fun (p : Relay1State × AuthGMWSimWordState 1) => (Sum.inr (Sum.inl .ack), p)) ?_
  have hval : (AuthGMWBCKey.openReady (0 : Fin 1) w 0).valid κ (cap κ) = true := decide_eq_true hw
  change Equiv.prodAssoc _ _ _ <$> P.runFrom
    (((relayOne cap κ ∅).handle (.inr (.outer (.step (.startOpen 0 w 0))))).run sR) sAG₀ = _
  simp only [relayOne, StateT.run, relay1Outer, AuthGMWNetQ.bcKey, AuthGMWBCKey.sender,
    Finset.notMem_empty, not_false_eq_true, hval, and_self, ↓reduceIte, relay1OpenReady, hv,
    relay1BackCall, relay1SimCall, queryNet, bind_map_left, map_bind, map_pure,
    Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure]
  dsimp only [P, peekSim, authGMWSimWord, handleWord, StateT.run]
  simp only [bind_map_left, bind_pure_comp, Functor.map_map]
  refine bind_congr fun r1 => bind_congr fun r2 => ?_
  rcases r1 with _ | _ <;> rcases r2 with _ | _ <;> rfl

private theorem ofBC_one_init_eq {wIn wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (1 * wIn κ) (1 * wOut κ)} {κ : ℕ}
    {sA : (maliciousGMWCircuitFamilySimOfBC 1 wIn wOut C κ ∅).State}
    (hsA : sA ∈ (maliciousGMWCircuitFamilySimOfBC 1 wIn wOut C κ ∅).init.eval.support) :
    let cap := gmwCircuitFamilyCap 1 wIn wOut C
    sA = (({ base := { bc := MultiBCState.init (authGMWBCCap 1 cap κ) (multiBCBitMsgCap κ) ∅ } },
      AuthGMWSimWordState.init 1 κ (cap κ) ∅),
      DenseAuthState.empty (gmwCodeCap 1 (wIn κ) (C κ).code) false) :=
  (PMF.mem_support_pure_iff _ _).mp ((ProbComp.eval_pure _ :
    (maliciousGMWCircuitFamilySimOfBC 1 wIn wOut C κ ∅).init.eval = _) ▸ hsA)

/-! ### Single-party (`n = 1, Cset = ∅`) pre-state sharpness -/

private abbrev idC1 : ℕ → Circuit Boolean.signature (1 * 1) (1 * 1) :=
  fun _ => Circuit.wiring Boolean.signature id

private theorem honest1_cap (κ : ℕ) :
    gmwCircuitFamilyCap 1 (fun _ => 1) (fun _ => 1) idC1 κ = 5 ∧
      gmwCodeCap 1 1 (idC1 κ).code = 5 := by
  have h : gmwCircuitFamilyCap 1 (fun _ => 1) (fun _ => 1) idC1 κ = 5 := by
    rw [gmwCircuitFamilyCap, gmwCapVal_eq, gmwOutBase_eq]
    rfl
  exact ⟨h, (gmwCircuitFamilyCap_eq_code 1 _ _ idC1 κ).symm.trans h⟩

private theorem not_one_one_of_gmw {κ : ℕ}
    (hrun : ∀ (sAG : AuthGMWSimWordState 1) (sD : DenseAuthState 1),
      ProbOracleComp.IsQueryBounded (GMWRun (fun _ => 1) (fun _ => 1) idC1 κ ∅
        (simNetWord κ (gmwCircuitFamilyCap 1 (fun _ => 1) (fun _ => 1) idC1 κ) ∅
          (.finalizeOpen 3 0) sAG) sD) 1) : False := by
  let sAG : AuthGMWSimWordState 1 := { AuthGMWSimWordState.init 1 κ 5 ∅ with
    st := { party := fun _ => { openSt := { openStarted := [(3, 0)] } } } }
  obtain ⟨k, hsim⟩ : ∃ k, simNetWord κ 5 ∅ (.finalizeOpen 3 0) sAG =
      queryNet (.inr (.deliverOpen 3 0)) >>= k := by
    dsimp only [simNetWord, simFinalizeOpenWord, AuthGMWSim.qIdealBack]
    simp only [sAG, Finset.notMem_empty, show decide (3 < 5) = true from rfl, Bool.not_false,
      List.contains_cons, beq_self_eq_true, Bool.true_or, List.lookup_nil, Option.isNone_none,
      Bool.and_self, ↓reduceIte, show collectPeerOpenWord κ 3 sAG.hm 0 = some false from rfl,
      show forCorrupt (∅ : Finset (Fin 1)) (fun _ => .openTo 3 0) = pure () by
        simp [forCorrupt, List.finRange_succ], pure_bind, map_eq_pure_bind, bind_assoc]
    exact ⟨_, rfl⟩
  let sD : DenseAuthState 1 :=
    witnessDense 5 ((List.replicate 5 (fun _ => true)).set 3 (fun _ => false)) false
  have hv : sD.Valid 5 := witnessDense_valid 5 (by simp) false
  have hsync : sD.syncHonest 5 1 (gmwCodeWireSpec 1 1 (idC1 κ).code)
      (gmwCodePartyOpenWires 1 1 (idC1 κ).code) ∅ (fun _ => false) = sD :=
    DenseAuthState.syncHonest_false_eq 5 1 _ _ ∅ hv
  have h1 := hrun sAG sD
  rw [(honest1_cap κ).1, hsim, gmw_runFrom_back (by decide) (fun _ _ _ => rfl)] at h1
  have h2 := (OracleComp.IsCostBounded.liftBind_iff.mp h1).2 (.inr .ack)
  simp only [PFunctor.FreeM.pure_bind] at h2
  rw [(honest1_cap κ).2, DenseAuthState.normalizeCap_eq_self_of_valid hv, hsync,
    show gmwCodePartyOpenWires 1 1 (idC1 κ).code 0 = [3, 4] from
      (by decide : gmwCodePartyOpenWires 1 1 ([], [0]) 0 = [3, 4])] at h2
  have hgo : (((sD.stepBackdoor 5 (.deliverOpen 3 0)).2.opened.getD 3 (fun _ => false) 0 &&
      !sD.opened.getD 3 (fun _ => false) 0) && ([3, 4] : List ℕ).all fun u =>
        (sD.stepBackdoor 5 (.deliverOpen 3 0)).2.opened.toArray.getD u (fun _ => false) 0) =
      true := by decide
  rw [hgo, ite_eq_left rfl] at h2
  exact Nat.not_succ_le_zero 0 (OracleComp.IsCostBounded.liftBind_iff.mp h2).1

/-- At `n = 1, Cset = ∅`, `maliciousGMWOfBCSimExtBound ∅ = 3` is sharp over arbitrary pre-states:
`.step (.startOpen 0 0 0)` emits two `peekSim` polls plus `simStartOpenWord`'s `queryOpen` poll. -/
theorem not_isExtQueryBounded_maliciousGMWOfBCSim_one_two (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (1 * wIn κ) (1 * wOut κ)) (κ : ℕ) :
    ¬ (maliciousGMWCircuitFamilySimOfBC 1 wIn wOut C κ ∅).IsExtQueryBounded 2 := fun h => by
  have h0c : 0 < gmwCircuitFamilyCap 1 wIn wOut C κ := by
    rw [gmwCircuitFamilyCap_eq_code]
    simp only [gmwCodeCap, gmwCodeOutBase, gmwGateBase]
    omega
  let sAG : AuthGMWSimWordState 1 := { AuthGMWSimWordState.init 1 κ 1 ∅ with
    st := { party := fun _ => { wire := { ready := [0], zeroCommitted := true } } } }
  have h1 := h (maliciousGMWOfBCOuterQ (.step (.startOpen 0 0 0)))
    (({ base := { bc := MultiBCState.init 0 1 ∅ } }, sAG), .empty 1 false)
  rw [ofBC_one_startOpen h0c _ rfl] at h1
  replace h1 := (OracleComp.isCostBounded_map_iff _ _ _).mp h1
  rw [gmw_runFrom_back (by decide) (by simp)] at h1
  have h2 := (OracleComp.IsCostBounded.liftBind_iff.mp h1).2 (.inr .ack)
  simp only [PFunctor.FreeM.pure_bind] at h2
  rw [gmw_runFrom_back (by decide) (by simp)] at h2
  have h3 := (OracleComp.IsCostBounded.liftBind_iff.mp h2).2 (.inr .ack)
  obtain ⟨k, hsim⟩ : ∃ k, simNetWord κ (gmwCircuitFamilyCap 1 wIn wOut C κ) ∅
      (.startOpen 0 0 0) sAG = queryNet (.inr (.queryOpen 0 0)) >>= k := by
    dsimp only [simNetWord, simStartOpenWord, AuthGMWSim.qIdealBack]
    simp only [sAG, Finset.notMem_empty, decide_eq_true h0c, Bool.not_false, List.contains_cons,
      beq_self_eq_true, Bool.true_or, List.contains_nil, Bool.and_self, ↓reduceIte,
      map_eq_pure_bind, bind_assoc]
    exact ⟨_, rfl⟩
  simp only [PFunctor.FreeM.pure_bind] at h3
  rw [hsim, map_bind, gmw_runFrom_back (by decide) (by simp)] at h3
  exact Nat.not_succ_le_zero 0 (OracleComp.IsCostBounded.liftBind_iff.mp h3).1

/-- At `n = 1, ∅`, `OfHCom2` refutes `1` on the 1-bit `0`-gate identity circuit (pre-state). -/
theorem not_isExtQueryBounded_maliciousGMWOfHCom2Sim_one_one (κ : ℕ) :
    ¬ (maliciousGMWCircuitFamilySimOfHCom2 1 (fun _ => 1) (fun _ => 1)
        (fun _ => Circuit.wiring Boolean.signature id) κ ∅).IsExtQueryBounded 1 := fun h => by
  obtain ⟨sMH, _⟩ := (authGMWWordSimOfHCom2 1
    (gmwCircuitFamilyCap 1 (fun _ => 1) (fun _ => 1) idC1) κ ∅).init.eval.support_nonempty
  refine not_one_one_of_gmw (κ := κ) fun sAG sD => ?_
  have h0 := h (maliciousGMWOfHCom2OuterQ (.finalizeOpen 3 0)) ((sMH, sAG), sD)
  rw [ofHCom2_outer] at h0
  exact (OracleComp.isCostBounded_map_iff _ _ _).mp h0

/-- At `n = 1, ∅`, `OfHCom2OT` refutes `1` on the 1-bit `0`-gate identity circuit (pre-state). -/
theorem not_isExtQueryBounded_maliciousGMWOfHCom2OTSim_one_one (κ : ℕ) :
    ¬ (maliciousGMWCircuitFamilySimOfHCom2OT 1 (fun _ => 1) (fun _ => 1)
        (fun _ => Circuit.wiring Boolean.signature id) κ ∅).IsExtQueryBounded 1 := fun h => by
  let cap := gmwCircuitFamilyCap 1 (fun _ => 1) (fun _ => 1) idC1
  obtain ⟨sT, _⟩ := (authGMWWordTailSimOfHCom2OT 1 cap κ ∅).init.eval.support_nonempty
  obtain ⟨sMH, _⟩ := (authGMWWordSimOfHCom2 1 cap κ ∅).init.eval.support_nonempty
  refine not_one_one_of_gmw (κ := κ) fun sAG sD => ?_
  have h0 := h (maliciousGMWOfHCom2OTOuterQ (.finalizeOpen 3 0)) (((sT, sMH), sAG), sD)
  rw [ofHCom2OT_outer] at h0
  exact (OracleComp.isCostBounded_map_iff _ _ _).mp h0

/-! ### Multi-query and full-corruption `UC.TypedPush` fuel-timeout separations -/

section GenericFuel

variable {n : ℕ} {NQ NR : Type} (wIn wOut : ℕ → ℕ) (F : ℕ × List Bool → List Bool)
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
  (π : (ℕ → ℕ) → Protocol n (AuthGMWInput n) AuthGMWOutput NQ NR)
  (S : (ℕ → ℕ) → ExecAdversary n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n)
    (RoutedNetQ n (AuthGMWInput n) NQ) (RoutedNetR AuthGMWOutput NR))

/-- **Multi-query `Unit`-channel fuel threshold** (all `n`, `Cset`, `bZ`): real finishes at
`ucPullBridgeFuel bZ 1`, ideal at `ucPullBridgeFuel bZ 0` (scheduler timeout, not an attack). -/
theorem eval_run_ucTypedPush_polyTimeSFEMultiParty_unit_repeat_threshold
    (Cset : Finset (Fin n)) (bZ κ : ℕ) (z : List Bool) :
    let q : RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ RoutedNetQ n (AuthGMWInput n) NQ) :=
      .inr (.inl ())
    let real := ucTypedPushSystem (maliciousGMWCircuitFamilyComposeProtocol n wIn wOut C π)
      (dummyAdversary n _ _) Cset (repeatPushProbeEnv q bZ) κ
    let ideal := ucTypedPushSystem (fsfePolyTime n wIn wOut F).toProtocol
      (maliciousGMWCircuitFamilyComposeSim n wIn wOut C S) Cset (repeatPushProbeEnv q bZ) κ
    (∀ f, f < ucPullBridgeFuel bZ 1 → (TypedPush.run real z f).eval = PMF.pure none) ∧
      (∀ f, ucPullBridgeFuel bZ 1 ≤ f → (TypedPush.run real z f).eval = PMF.pure (some true)) ∧
      (∀ f, f < ucPullBridgeFuel bZ 0 → (TypedPush.run ideal z f).eval = PMF.pure none) ∧
      (∀ f, ucPullBridgeFuel bZ 0 ≤ f → (TypedPush.run ideal z f).eval = PMF.pure (some true)) ∧
      ∀ fuel₁ fuel₂, Game.advantage (typedPushGame real z fuel₁) (typedPushGame ideal z fuel₂) =
        if decide (fuel₁ < ucPullBridgeFuel bZ 1) = decide (fuel₂ < ucPullBridgeFuel bZ 0)
        then 0 else 1 := by
  intro q real ideal
  obtain ⟨hrL, hrH⟩ := eval_run_repeatPushProbeEnv_dummy
    (maliciousGMWCircuitFamilyComposeProtocol n wIn wOut C π) Cset q κ z bZ
  obtain ⟨hiL, hiH⟩ := eval_run_repeatPushProbeEnv_of_reply (fsfePolyTime n wIn wOut F).toProtocol
    (maliciousGMWCircuitFamilyComposeSim n wIn wOut C S) Cset q κ z bZ
    fun ⟨sA, sD⟩ => ⟨.inr (.inl ()),
      (sA, DenseAuthState.normalizeCap (gmwCodeCap n (wIn κ) (C κ).code) sD), rfl⟩
  refine ⟨hrL, hrH, hiL, hiH, fun f₁ f₂ => ?_⟩
  dsimp only [real, ideal]
  by_cases h1 : f₁ < ucPullBridgeFuel bZ 1 <;> by_cases h2 : f₂ < ucPullBridgeFuel bZ 0
  · simp [advantage_typedPushGame_of_eval_run_eq_pure (hrL f₁ h1) (hiL f₂ h2), h1, h2]
  · simp [advantage_typedPushGame_of_eval_run_eq_pure (hrL f₁ h1) (hiH f₂ (by omega)), h1, h2]
  · simp [advantage_typedPushGame_of_eval_run_eq_pure (hrH f₁ (by omega)) (hiL f₂ h2), h1, h2]
  · simp [advantage_typedPushGame_of_eval_run_eq_pure (hrH f₁ (by omega)) (hiH f₂ (by omega)),
      h1, h2]

/-- Fuel-deficit refutation of `Game.IndistinguishableWithin` for `ε κ r < 1` when `Within` admits
`repeatPushProbeEnv (.inr (.inl ())) bZ` and only one side lies below its exact threshold. -/
theorem not_ucTypedPush_polyTimeSFEMultiParty_indist_of_fuel_lt {Resource : Type*}
    {Within : ℕ → Resource → UCTest n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ RoutedNetQ n (AuthGMWInput n) NQ))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ RoutedNetR AuthGMWOutput NR)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    {κ bZ : ℕ} {r : Resource} {Cset : Finset (Fin n)} {z : List Bool}
    (hW : Within κ r ⟨Cset, repeatPushProbeEnv (.inr (.inl ())) bZ, z⟩)
    (hdiff : decide (fuel₁ κ z < ucPullBridgeFuel bZ 1) ≠
      decide (fuel₂ κ z < ucPullBridgeFuel bZ 0)) (hε : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin
        (ucTypedPushGame (maliciousGMWCircuitFamilyComposeProtocol n wIn wOut C π)
          (dummyAdversary n _ _) fuel₁)
        (ucTypedPushGame (fsfePolyTime n wIn wOut F).toProtocol
          (maliciousGMWCircuitFamilyComposeSim n wIn wOut C S) fuel₂) Within ε := fun h => by
  obtain ⟨_, _, _, _, hadv⟩ := eval_run_ucTypedPush_polyTimeSFEMultiParty_unit_repeat_threshold
    wIn wOut F C π S Cset bZ κ z
  have ht := h κ r _ hW
  dsimp only [ucTypedPushGame] at ht
  rw [hadv (fuel₁ κ z) (fuel₂ κ z), ite_eq_right hdiff] at ht
  exact (ht.trans_lt hε).false

/-- **Full-corruption asymmetric fuel threshold** (`Cset = Finset.univ`, all `n`, any `q`): ideal
times out `≤ 2` and outputs `some true` `≥ 3`, vs. real `≤ 4` / `≥ 5` (scheduler timeout). -/
theorem eval_run_ucTypedPush_polyTimeSFEMultiParty_univ_probe_threshold
    (q : RoutedNetQ n (SFEInput (List Bool)) (Unit ⊕ RoutedNetQ n (AuthGMWInput n) NQ))
    (κ : ℕ) (z : List Bool) :
    let real := ucTypedPushSystem (maliciousGMWCircuitFamilyComposeProtocol n wIn wOut C π)
      (dummyAdversary n _ _) Finset.univ (pushProbeEnv q) κ
    let ideal := ucTypedPushSystem (fsfePolyTime n wIn wOut F).toProtocol
      (maliciousGMWCircuitFamilyComposeSim n wIn wOut C S) Finset.univ (pushProbeEnv q) κ
    (∀ f, f ≤ 2 → (TypedPush.run ideal z f).eval = PMF.pure none) ∧
      (∀ f, 3 ≤ f → (TypedPush.run ideal z f).eval = PMF.pure (some true)) ∧
      ∀ fuel₁ fuel₂, 3 ≤ fuel₂ →
        Game.advantage (typedPushGame real z fuel₁) (typedPushGame ideal z fuel₂) =
          if fuel₁ ≤ 4 then 1 else 0 := by
  intro real ideal
  have hi2 : (TypedPush.run ideal z 2).eval = PMF.pure none :=
    eval_run_ucTypedPushSystem_eq_pure_of_init fun _ _ _ _ => by
      rw [runFrom_env_ucSysState rfl rfl rfl,
        runFrom_succ_node ideal 0 (i := .adv) rfl rfl (Finset.notMem_empty _),
        ProbComp.eval_map, ProbComp.eval_bind, PMF.map_bind]
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨out, _⟩ _ => ?_
      cases out <;> simp [runFrom_zero, SchedulerState.stepNode, SchedulerState.stepEnv,
        SchedulerState.initial]
  have hihi (f) (hf : 3 ≤ f) : (TypedPush.run ideal z f).eval = PMF.pure (some true) := by
    rw [eval_run_ucTypedPushSystem _ _ Finset.univ (pushProbeEnv q) κ z (bZ := 1) (tA := 0)
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
      (isExtQueryBounded_polyTimeSFEMultiParty_composeSim_univ wIn wOut C S κ) hf,
      eval_exec_pushProbeEnv, PMF.pure_map]
  refine ⟨fun f hf => eval_run_eq_pure_none_of_le ideal z hf hi2, hihi, fun f₁ f₂ hf₂ => ?_⟩
  by_cases hf₁ : f₁ ≤ 4
  · simp only [advantage_typedPushGame_of_eval_run_eq_pure (eval_run_eq_pure_none_of_le real z hf₁
      (eval_run_typedPush_pushProbeEnv_four _ _ q κ z)) (hihi f₂ hf₂), Option.getD_none,
      Option.getD_some, Bool.false_eq_true, hf₁, ↓reduceIte]
  · have hr : (TypedPush.run real z f₁).eval = PMF.pure (some true) :=
      eval_run_typedPush_pushProbeEnv_five _ Finset.univ q κ z (by omega)
    simp only [advantage_typedPushGame_of_eval_run_eq_pure hr (hihi f₂ hf₂),
      Option.getD_some, hf₁, ↓reduceIte]

end GenericFuel

/-! ### Initial-state two-hop `UC.TypedPush` fuel-timeout separations -/

section TwoHop

variable {n : ℕ} (wIn wOut : ℕ → ℕ) (F : ℕ × List Bool → List Bool)
  (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))

private theorem eval_run_two_back_probe_threshold {NQ NR : Type}
    (P : Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ NR)
    (Sim : Adversary n (RoutedNetQ n (SFEInput (List Bool)) NQ)
      (RoutedNetR (SFEOutput (List Bool)) NR)
      (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n))
    (Cset : Finset (Fin n)) (q : RoutedNetQ n (SFEInput (List Bool)) NQ) (κ : ℕ) (z : List Bool)
    (hh : ∀ sA ∈ (Sim κ Cset).init.eval.support, ∃ (bd₁ bd₂ : SFEBackdoor n)
      (k : GMWCircuitFamilyIdealR n → GMWCircuitFamilyIdealR n →
        RoutedNetR (SFEOutput (List Bool)) NR × (Sim κ Cset).State),
      ((Sim κ Cset).handle q).run sA =
        queryNet (.inr bd₁) >>= fun r₁ => queryNet (.inr bd₂) >>= fun r₂ => pure (k r₁ r₂)) :
    let real := ucTypedPushSystem P (dummyAdversary n _ _) Cset (pushProbeEnv q) κ
    let ideal := ucTypedPushSystem (fsfePolyTime n wIn wOut F).toProtocol Sim Cset
      (pushProbeEnv q) κ
    (∀ f, f ≤ 6 → (TypedPush.run ideal z f).eval = PMF.pure none) ∧
      (∀ f, 7 ≤ f → (TypedPush.run ideal z f).eval = PMF.pure (some true)) ∧
      ∀ fuel₁ fuel₂, 5 ≤ fuel₁ →
        Game.advantage (typedPushGame real z fuel₁) (typedPushGame ideal z fuel₂) =
          if fuel₂ ≤ 6 then 1 else 0 := by
  intro real ideal
  have hi (done : Bool) : (TypedPush.run ideal z (done.toNat + 6)).eval =
      PMF.pure (if done then some true else none) :=
    eval_run_ucTypedPushSystem_eq_pure_of_init fun sA hsA sP _ => by
      obtain ⟨bd₁, bd₂, k, hk⟩ := hh sA hsA
      have hp (bd : SFEBackdoor n) (sp : ((fsfePolyTime n wIn wOut F).toProtocol κ Cset).State) :
          ∃ (r : GMWCircuitFamilyIdealR n)
            (sp' : ((fsfePolyTime n wIn wOut F).toProtocol κ Cset).State),
            (ucProtoComp (fsfePolyTime n wIn wOut F).toProtocol κ Cset).handle
              ⟨.netQuery, .inr bd⟩ sp = pure (.emit .netReply r, sp') := ⟨_, _, rfl⟩
      obtain ⟨r₁, sP₁, hp1⟩ := hp bd₁ sP
      obtain ⟨r₂, _, hp2⟩ := hp bd₂ sP₁
      have ha1 : (ucAdvComp Sim κ Cset).handle ⟨.advQuery, q⟩ (.idle sA) =
          pure (.emit .netQuery (.inr bd₁),
            .waiting fun r₁ => queryNet (.inr bd₂) >>= fun r₂ => pure (k r₁ r₂)) :=
        congrArg (fun p => ucAdvAction <$> UC.advance p) hk
      have ha2 : (ucAdvComp Sim κ Cset).handle ⟨.netReply, r₁⟩
            (.waiting fun r₁ => queryNet (.inr bd₂) >>= fun r₂ => pure (k r₁ r₂)) =
          pure (.emit .netQuery (.inr bd₂), .waiting fun r₂ => pure (k r₁ r₂)) := rfl
      have ha3 : (ucAdvComp Sim κ Cset).handle ⟨.netReply, r₂⟩
            (.waiting fun r₂ => pure (k r₁ r₂)) =
          pure (.emit .advReply (k r₁ r₂).1, .idle (k r₁ r₂).2) := rfl
      have hne := Finset.notMem_empty (α := PushRole)
      rw [runFrom_env_ucSysState rfl rfl rfl, runFrom_adv_ucSysState rfl rfl (hne _) ha1,
        runFrom_proto_ucSysState rfl rfl (hne _) hp1, runFrom_adv_ucSysState rfl rfl (hne _) ha2,
        runFrom_proto_ucSysState rfl rfl (hne _) hp2, runFrom_adv_ucSysState rfl rfl (hne _) ha3]
      cases done
      · rw [Bool.toNat_false, runFrom_zero, map_pure, ProbComp.eval_pure]
        rfl
      · rw [Bool.toNat_true, runFrom_env_ucSysState rfl rfl rfl, runFrom_zero, map_pure,
          ProbComp.eval_pure]
        rfl
  have hlo (f) (hf : f ≤ 6) := eval_run_eq_pure_none_of_le ideal z hf (hi false)
  have hhi (f) (hf : 7 ≤ f) := (eval_run_eq_of_none_eq_zero ideal z
    (by simp [show (TypedPush.run ideal z 7).eval = PMF.pure (some true) from hi true]) hf).trans
    (hi true)
  refine ⟨hlo, hhi, fun f₁ f₂ hf₁ => ?_⟩
  have hr : (TypedPush.run real z f₁).eval = PMF.pure (some true) :=
    eval_run_typedPush_pushProbeEnv_five P Cset q κ z hf₁
  by_cases hf₂ : f₂ ≤ 6
  · simp [advantage_typedPushGame_of_eval_run_eq_pure hr (hlo f₂ hf₂), hf₂]
  · simp [advantage_typedPushGame_of_eval_run_eq_pure hr (hhi f₂ (by omega)), hf₂]

private theorem gmw_runFrom_abort {β : Type} {Cset : Finset (Fin n)}
    (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ) (κ : ℕ)
    (sAG : AuthGMWSimWordState n) (sD : DenseAuthState n)
    (g : (AuthGMWNetR × AuthGMWSimWordState n) × DenseAuthState n → β) :
    ∃ k : GMWCircuitFamilyIdealR n → GMWCircuitFamilyIdealR n → β,
      g <$> GMWRun wIn wOut C κ Cset
        (simNetWord κ (gmwCircuitFamilyCap n wIn wOut C κ) Cset .abort sAG) sD =
        queryNet (.inr .query) >>= fun r₁ =>
          queryNet (.inr .abort) >>= fun r₂ => pure (k r₁ r₂) := by
  have hpiv : (pivot? Cset).isNone = false := by
    simp [pivot?, Finset.sdiff_nonempty.mpr fun hs =>
      hneU (Finset.eq_univ_of_forall fun i => hs (Finset.mem_univ i))]
  obtain ⟨sAG', hs⟩ : ∃ sAG', simNetWord κ (gmwCircuitFamilyCap n wIn wOut C κ) Cset .abort sAG =
      queryNet (.inr .abort) >>= fun _ => pure (.ack, sAG') := by
    dsimp only [simNetWord, simAbortWord, AuthGMWSim.qIdealBack]
    simp only [hne0, hpiv, Bool.false_eq_true, ↓reduceIte, map_eq_pure_bind, bind_assoc]
    exact ⟨_, bind_congr fun r => by cases r <;> rfl⟩
  rw [hs, gmw_runFrom_back hneU (by simp)]
  simp only [hne0, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- **Partial-corruption `.abort` threshold (`OfBC`):** ideal `≤ 6` / `≥ 7` vs. real `5`. -/
theorem eval_run_ucTypedPush_maliciousGMWOfBC_abort_threshold {Cset : Finset (Fin n)}
    (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ) (κ : ℕ) (z : List Bool) :
    let q := maliciousGMWOfBCOuterQ (n := n) (.step .abort)
    let real := ucTypedPushSystem (maliciousGMWCircuitFamilyProtocolOfBC n wIn wOut C)
      (dummyAdversary n _ _) Cset (pushProbeEnv q) κ
    let ideal := ucTypedPushSystem (fsfePolyTime n wIn wOut F).toProtocol
      (maliciousGMWCircuitFamilySimOfBC n wIn wOut C) Cset (pushProbeEnv q) κ
    (∀ f, f ≤ 6 → (TypedPush.run ideal z f).eval = PMF.pure none) ∧
      (∀ f, 7 ≤ f → (TypedPush.run ideal z f).eval = PMF.pure (some true)) ∧
      ∀ fuel₁ fuel₂, 5 ≤ fuel₁ →
        Game.advantage (typedPushGame real z fuel₁) (typedPushGame ideal z fuel₂) =
          if fuel₂ ≤ 6 then 1 else 0 := by
  obtain ⟨r, hr⟩ := hne0
  have hn2 : 2 ≤ n := by
    by_contra hlt
    exact hneU (Finset.eq_univ_of_forall fun j => (Fin.ext (by omega) : j = r) ▸ hr)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine eval_run_two_back_probe_threshold wIn wOut F _ _ Cset _ κ z fun ⟨⟨sR, sAG⟩, sD⟩ _ => ?_
  obtain ⟨k, hk⟩ := gmw_runFrom_abort wIn wOut C ⟨r, hr⟩ hneU κ sAG sD
    (fun ((_, sAG'), sD') => ((Sum.inr (Sum.inr (Sum.inr (Sum.inl .ack))) :
      RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWBCRealR (m + 2))), ((sR, sAG'), sD')))
  exact ⟨.query, .abort, k, (ofBC_priv_outer rfl rfl sR sAG sD).trans hk⟩

/-- **Partial-corruption `.abort` threshold (`OfHCom2`):** ideal `≤ 6` / `≥ 7` vs. real `5`. -/
theorem eval_run_ucTypedPush_maliciousGMWOfHCom2_abort_threshold {Cset : Finset (Fin n)}
    (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ) (κ : ℕ) (z : List Bool) :
    let q := maliciousGMWOfHCom2OuterQ (n := n) .abort
    let real := ucTypedPushSystem (maliciousGMWCircuitFamilyProtocolOfHCom2 n wIn wOut C)
      (dummyAdversary n _ _) Cset (pushProbeEnv q) κ
    let ideal := ucTypedPushSystem (fsfePolyTime n wIn wOut F).toProtocol
      (maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C) Cset (pushProbeEnv q) κ
    (∀ f, f ≤ 6 → (TypedPush.run ideal z f).eval = PMF.pure none) ∧
      (∀ f, 7 ≤ f → (TypedPush.run ideal z f).eval = PMF.pure (some true)) ∧
      ∀ fuel₁ fuel₂, 5 ≤ fuel₁ →
        Game.advantage (typedPushGame real z fuel₁) (typedPushGame ideal z fuel₂) =
          if fuel₂ ≤ 6 then 1 else 0 :=
  eval_run_two_back_probe_threshold wIn wOut F _ _ Cset _ κ z fun ⟨⟨sMH, sAG⟩, sD⟩ _ => by
    obtain ⟨k, hk⟩ := gmw_runFrom_abort wIn wOut C hne0 hneU κ sAG sD
      (fun ((r, sAG'), sD') => ((Sum.inr (Sum.inr (Sum.inr (Sum.inl r))) :
        RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfHCom2RealR n)), ((sMH, sAG'), sD')))
    exact ⟨.query, .abort, k, (ofHCom2_outer .abort sMH sAG sD).trans hk⟩

/-- **Partial-corruption `.abort` threshold (`OfHCom2OT`):** ideal `≤ 6` / `≥ 7` vs. real `5`. -/
theorem eval_run_ucTypedPush_maliciousGMWOfHCom2OT_abort_threshold {Cset : Finset (Fin n)}
    (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ) (κ : ℕ) (z : List Bool) :
    let q := maliciousGMWOfHCom2OTOuterQ (n := n) .abort
    let real := ucTypedPushSystem (maliciousGMWCircuitFamilyProtocolOfHCom2OT n wIn wOut C)
      (dummyAdversary n _ _) Cset (pushProbeEnv q) κ
    let ideal := ucTypedPushSystem (fsfePolyTime n wIn wOut F).toProtocol
      (maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C) Cset (pushProbeEnv q) κ
    (∀ f, f ≤ 6 → (TypedPush.run ideal z f).eval = PMF.pure none) ∧
      (∀ f, 7 ≤ f → (TypedPush.run ideal z f).eval = PMF.pure (some true)) ∧
      ∀ fuel₁ fuel₂, 5 ≤ fuel₁ →
        Game.advantage (typedPushGame real z fuel₁) (typedPushGame ideal z fuel₂) =
          if fuel₂ ≤ 6 then 1 else 0 :=
  eval_run_two_back_probe_threshold wIn wOut F _ _ Cset _ κ z fun ⟨⟨⟨sT, sMH⟩, sAG⟩, sD⟩ _ => by
    obtain ⟨k, hk⟩ := gmw_runFrom_abort wIn wOut C hne0 hneU κ sAG sD
      (fun ((r, sAG'), sD') => ((Sum.inr (Sum.inr (Sum.inr (Sum.inl r))) :
        RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfHCom2OTRealR n)),
        (((sT, sMH), sAG'), sD')))
    exact ⟨.query, .abort, k, (ofHCom2OT_outer .abort sT sMH sAG sD).trans hk⟩

end TwoHop

/-- **Single-party `OfBC` `startOpen` threshold** (`n = 1, ∅`, from `init`): two `peekSim` polls
from `relay1OpenReady` give ideal timeout `≤ 6` and `some true` `≥ 7` vs. real fuel `5`. -/
theorem eval_run_ucTypedPush_maliciousGMWOfBC_one_startOpen_threshold (wIn wOut : ℕ → ℕ)
    (F : ℕ × List Bool → List Bool)
    (C : (κ : ℕ) → Circuit Boolean.signature (1 * wIn κ) (1 * wOut κ)) (κ : ℕ) (z : List Bool) :
    let q := maliciousGMWOfBCOuterQ (n := 1) (.step (.startOpen 0 0 0))
    let real := ucTypedPushSystem (maliciousGMWCircuitFamilyProtocolOfBC 1 wIn wOut C)
      (dummyAdversary 1 _ _) ∅ (pushProbeEnv q) κ
    let ideal := ucTypedPushSystem (fsfePolyTime 1 wIn wOut F).toProtocol
      (maliciousGMWCircuitFamilySimOfBC 1 wIn wOut C) ∅ (pushProbeEnv q) κ
    (∀ f, f ≤ 6 → (TypedPush.run ideal z f).eval = PMF.pure none) ∧
      (∀ f, 7 ≤ f → (TypedPush.run ideal z f).eval = PMF.pure (some true)) ∧
      ∀ fuel₁ fuel₂, 5 ≤ fuel₁ →
        Game.advantage (typedPushGame real z fuel₁) (typedPushGame ideal z fuel₂) =
          if fuel₂ ≤ 6 then 1 else 0 := by
  have h0c : 0 < gmwCircuitFamilyCap 1 wIn wOut C κ := by
    rw [gmwCircuitFamilyCap_eq_code]
    simp only [gmwCodeCap, gmwCodeOutBase, gmwGateBase]
    omega
  refine eval_run_two_back_probe_threshold wIn wOut F _ _ ∅ _ κ z fun sA hsA => ?_
  have hsim : simNetWord κ (gmwCircuitFamilyCap 1 wIn wOut C κ) ∅ (.startOpen 0 0 0)
      (.init 1 κ (gmwCircuitFamilyCap 1 wIn wOut C κ) ∅) =
      pure (.ack, .init 1 κ (gmwCircuitFamilyCap 1 wIn wOut C κ) ∅) := by
    dsimp only [simNetWord, simStartOpenWord, AuthGMWSimWordState.init]
    simp [Finset.notMem_empty]
  let cap := gmwCircuitFamilyCap 1 wIn wOut C
  have hso := ofBC_one_startOpen (C := C) h0c
    { base := { bc := MultiBCState.init (authGMWBCCap 1 cap κ) (multiBCBitMsgCap κ) ∅ } } rfl
    (.init 1 κ (cap κ) ∅) (.empty (gmwCodeCap 1 (wIn κ) (C κ).code) false)
  dsimp only at hso
  rw [hsim, gmw_runFrom_back (by decide) (by simp)] at hso
  simp only [map_pure] at hso
  simp_rw [gmw_runFrom_back (C := C) (by decide : (∅ : Finset (Fin 1)) ≠ Finset.univ)
    (by simp)] at hso
  exact ⟨.query, .query, _, (congrArg (fun s => ((maliciousGMWCircuitFamilySimOfBC 1 wIn wOut C κ
    ∅).handle _).run s) (ofBC_one_init_eq hsA)).trans hso⟩

/-! ### Single-party honest completion (ideal side, 18 queries) -/

private def honestSchedule1 : List (AuthGMWNetQ 1) :=
  [.initZero 0, .startWire 0 0 (.input 0), .finishInputShare 0 0, .finalizeWire 0 (.input 0),
   .startWire 0 1 (.gate (.const false)), .finalizeWire 1 (.gate (.const false)),
   .startWire 0 2 (.gate (.xor 1 0)), .finalizeWire 2 (.gate (.xor 1 0)),
   .startWire 0 3 (.gate (.xor 2 2)), .finalizeWire 3 (.gate (.xor 2 2)),
   .startWire 0 4 (.gate (.xor 0 3)), .finalizeWire 4 (.gate (.xor 0 3)),
   .startOpen 0 3 0, .finalizeOpen 3 0, .startOpen 0 4 0, .finalizeOpen 4 0]

/-- Honest 18-query single-party environment (`2` party, `16` outer, `0` coins) for the 1-bit
identity circuit: submits `[b]`, schedules via `embed`, accepts iff `some (.output [b])`. -/
@[expose] def polyTimeSFEMultiPartyHonestEnv {AdvQ AdvR : Type} (embed : AuthGMWNetQ 1 → AdvQ)
    (b : Bool) : Environment 1 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR :=
  fun _ _ => queryParty (0 : Fin 1) (.input [b]) >>= fun _ =>
    ([.initZero 0, .startWire 0 0 (.input 0), .finishInputShare 0 0, .finalizeWire 0 (.input 0),
      .startWire 0 1 (.gate (.const false)), .finalizeWire 1 (.gate (.const false)),
      .startWire 0 2 (.gate (.xor 1 0)), .finalizeWire 2 (.gate (.xor 1 0)),
      .startWire 0 3 (.gate (.xor 2 2)), .finalizeWire 3 (.gate (.xor 2 2)),
      .startWire 0 4 (.gate (.xor 0 3)), .finalizeWire 4 (.gate (.xor 0 3)),
      .startOpen 0 3 0, .finalizeOpen 3 0, .startOpen 0 4 0, .finalizeOpen 4 0] :
      List (AuthGMWNetQ 1)).foldr (fun q acc => queryAdv (embed q) >>= fun _ => acc)
      (queryParty (0 : Fin 1) .query >>= fun out => pure (out == some (.output [b])))

/-- Weighted cost bound for `polyTimeSFEMultiPartyHonestEnv`: `16` adv, `2` party, `0` coins. -/
theorem isCostBounded_polyTimeSFEMultiPartyHonestEnv {AdvQ AdvR : Type}
    (embed : AuthGMWNetQ 1 → AdvQ) (b : Bool) (κ : ℕ) (z : List Bool) (cS cP cA : ℕ) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => cS) (Sum.elim (fun _ => cP) (fun _ => cA)))
      (polyTimeSFEMultiPartyHonestEnv (AdvR := AdvR) embed b κ z) (16 * cA + 2 * cP) := by
  let cost := Sum.elim (fun _ : ℕ => cS)
    (Sum.elim (fun _ : Fin 1 × SFEInput (List Bool) => cP) (fun _ : AdvQ => cA))
  let sp := execSpec 1 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR
  have hfold (l : List (AuthGMWNetQ 1)) (k : ProbOracleComp sp Bool) {m : ℕ}
      (hk : OracleComp.IsCostBounded cost k m) : OracleComp.IsCostBounded cost
        (l.foldr (fun q acc => queryAdv (embed q) >>= fun _ => acc) k) (l.length * cA + m) := by
    induction l with
    | nil => simpa using hk
    | cons q _ ih =>
      refine ((OracleComp.IsCostBounded.query (cost := cost)
        (Sum.inr (Sum.inr (embed q)))).bind fun _ => ih).mono ?_
      simp only [cost, Sum.elim_inr, List.length_cons, Nat.succ_mul]
      omega
  have htail : OracleComp.IsCostBounded cost
      (queryParty (0 : Fin 1) .query >>= fun out => pure (out == some (.output [b])) :
        ProbOracleComp sp Bool) cP :=
    ((OracleComp.IsCostBounded.query (cost := cost) (Sum.inr (Sum.inl (0, .query)))).bind
      fun _ => .pure _ 0).mono (by simp [cost])
  refine ((OracleComp.IsCostBounded.query (cost := cost)
    (Sum.inr (Sum.inl (0, .input [b])))).bind fun _ => hfold honestSchedule1 _ htail).mono ?_
  simp only [cost, Sum.elim_inr, Sum.elim_inl, honestSchedule1, List.length_cons, List.length_nil]
  omega

/-- `polyTimeSFEMultiPartyHonestEnv embed b` makes at most `18` total calls (zero coins is shown
by `isCostBounded_polyTimeSFEMultiPartyHonestEnv`). -/
theorem isQueryBounded_polyTimeSFEMultiPartyHonestEnv {AdvQ AdvR : Type}
    (embed : AuthGMWNetQ 1 → AdvQ) (b : Bool) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (polyTimeSFEMultiPartyHonestEnv (AdvR := AdvR) embed b κ z) 18 :=
  (isCostBounded_polyTimeSFEMultiPartyHonestEnv embed b κ z 1 1 1).of_le
    fun q => by rcases q with _ | (_ | _) <;> rfl

private abbrev honestF1 := (fsfePolyTime 1 (fun _ => 1) (fun _ => 1) Prod.snd).toProtocol
private abbrev honestR1 (κ : ℕ) := corruptRouter ∅ (honestF1 κ ∅)
private abbrev honestRun1 {α : Type} (κ : ℕ) (p : ProbOracleComp (IdealNetSpec 1) α)
    (sD : DenseAuthState 1) := GMWRun (fun _ => 1) (fun _ => 1) idC1 κ ∅ p sD

private structure HonestSt1 where
  sAG : AuthGMWSimWordState 1
  sD : DenseAuthState 1
  del : Bool

private def honestFState1 (b : Bool) (κ : ℕ) (del : Bool) : SFEFamilyState 1 :=
  { secParam := κ, sfe := { inputs := fun _ => some [b], delivered := fun _ => del } }

private def honestWireSpec1 : List (ℕ × AuthGMWWireOp 1) :=
  [(0, .input 0), (1, .gate (.const false)), (2, .gate (.xor 1 0)),
   (3, .gate (.xor 2 2)), (4, .gate (.xor 0 3))]

private def honestSync1 : DenseAuthState 1 → DenseAuthState 1
  | ⟨wires, _, _, _, opened, aborted, canAbort⟩ =>
    { wires, opened, aborted, canAbort
      inputVal := (List.range 5).map fun w _ => if w < 1 then some false else none
      wireCmd := (List.range 5).map fun w _ =>
        ((honestWireSpec1.find? (·.1 == w)).map Prod.snd).filter (·.inBounds 5)
      openVote := (List.range 5).map fun w _ _ => ([3, 4] : List ℕ).contains w }

private def honest1Go (bq : AuthGMWBackQ 1) (s₁ s₂ : DenseAuthState 1) : Bool :=
  match bq with
  | .deliverOpen w r =>
    (s₂.opened.getD w (fun _ => false) r && !s₁.opened.getD w (fun _ => false) r) &&
      ([3, 4] : List ℕ).all (fun u => s₂.opened.toArray.getD u (fun _ => false) r)
  | _ => false

private def honest1Br (bq : AuthGMWBackQ 1) (br : AuthGMWBackR 1) : AuthGMWBackR 1 :=
  match bq with | .deliverOpen _ _ => .ack | _ => br

private def runSim1 (κ : ℕ) (st : HonestSt1) (nq : AuthGMWNetQ 1) : Option HonestSt1 :=
  match simNetWord κ 5 ∅ nq st.sAG with
  | .pure (_, sAG') => match nq with | .startOpen _ _ _ => none | _ => some ⟨sAG', st.sD, st.del⟩
  | .liftBind (.inr (.inr .abort)) _ => none
  | .liftBind (.inr (.inr bq)) k =>
    let s₁ := honestSync1 st.sD
    let (br, s₂) := s₁.stepBackdoor 5 bq
    match k (.inr (honest1Br bq br)) with
    | .pure (_, sAG') => some ⟨sAG', s₂, st.del || honest1Go bq s₁ s₂⟩
    | _ => none
  | _ => none

private theorem honest1_run_back {α : Type} {b del : Bool} {κ : ℕ} {sD : DenseAuthState 1}
    (hv : sD.Valid 5) {bq : AuthGMWBackQ 1} (hab : bq ≠ .abort)
    (k : RoutedNetR AuthGMWOutput (AuthGMWBackR 1) → ProbOracleComp (IdealNetSpec 1) α) :
    let s₁ := honestSync1 sD
    let res := s₁.stepBackdoor 5 bq
    res.2.Valid 5 ∧ (honestR1 κ).runFrom (liftNet (honestRun1 κ (queryNet (.inr bq) >>= k) sD))
        (honestFState1 b κ del) =
      (honestR1 κ).runFrom (liftNet (honestRun1 κ (k (.inr (honest1Br bq res.1))) res.2))
        (honestFState1 b κ (del || honest1Go bq s₁ res.2)) := by
  have hcd : (idC1 κ).code = ([], [0]) := rfl
  have hws : gmwCodeWireSpec 1 1 ([], [0]) = honestWireSpec1 := rfl
  have how : gmwCodePartyOpenWires 1 1 ([], [0]) 0 = [3, 4] := by decide
  have hsync : sD.syncHonest 5 1 (gmwCodeWireSpec 1 1 (idC1 κ).code)
      (gmwCodePartyOpenWires 1 1 (idC1 κ).code) ∅ (fun _ => true) = honestSync1 sD := by
    cases sD
    simp [DenseAuthState.syncHonest_eq, hcd, hws, how, honestSync1, funext_iff, Fin.forall_fin_one]
  refine ⟨(hsync ▸ hv.syncHonest _ _ _ _ _).stepBackdoor bq, ?_⟩
  have hnet {β} (bd) (f : _ → ProbOracleComp _ β) (sF : SFEFamilyState 1) : (honestR1 κ).runFrom
      (liftNet (queryNet (.inr bd) >>= f)) sF = (honestR1 κ).runFrom (liftNet (f (.inr
        (SFEFamilyState.backdoor bd sF).1))) (SFEFamilyState.backdoor bd sF).2 := rfl
  refine (congrArg (fun p => (honestR1 κ).runFrom (liftNet p) _)
    (gmw_runFrom_back (C := idC1) (by decide) (fun _ _ _ => rfl) k sD)).trans
    ((hnet _ _ _).trans ?_)
  dsimp only [SFEFamilyState.backdoor, SFEState.backdoor, SFEState.status, honestFState1,
    Option.isSome_some]
  rw [(honest1_cap κ).2, DenseAuthState.normalizeCap_eq_self_of_valid hv, hsync]
  cases bq with
  | abort => exact (hab rfl).elim
  | deliverOpen w r =>
    dsimp only [honest1Br, honest1Go]
    rw [show gmwCodePartyOpenWires 1 1 (idC1 κ).code r = [3, 4] from
      (Fin.eq_zero r) ▸ hcd ▸ how]
    split_ifs with hgo
    · refine (hnet _ _ _).trans ?_
      rw [hgo, Bool.or_true]
      exact congrArg _ (by simp [SFEFamilyState.backdoor, SFEState.backdoor, SFEState.allSubmitted,
        funext_iff, Fin.eq_zero])
    · simp only [Bool.eq_false_iff.mpr hgo, Bool.or_false]
  | _ => simp only [honest1Br, honest1Go, Bool.or_false]

private theorem honest1_run_sim {b : Bool} {κ : ℕ} {st st' : HonestSt1} {nq : AuthGMWNetQ 1}
    (hv : st.sD.Valid 5) (hrun : runSim1 κ st nq = some st') :
    st'.sD.Valid 5 ∧ ∃ r, (honestR1 κ).runFrom
      (liftNet (honestRun1 κ (simNetWord κ 5 ∅ nq st.sAG) st.sD)) (honestFState1 b κ st.del) =
        pure (((r, st'.sAG), st'.sD), honestFState1 b κ st'.del) := by
  cases hsim : simNetWord κ 5 ∅ nq st.sAG with
  | pure res =>
    simp only [runSim1, hsim] at hrun
    cases nq <;> simp only [reduceCtorEq, Option.some.injEq] at hrun <;> subst hrun <;>
      exact ⟨hv, res.1, rfl⟩
  | liftBind q k =>
    rcases q with _ | (_ | bq) <;> simp only [runSim1, hsim, reduceCtorEq] at hrun
    by_cases hab : bq = .abort
    · subst hab
      simp at hrun
    · have hrun' : (match k (.inr (honest1Br bq ((honestSync1 st.sD).stepBackdoor 5 bq).1)) with
          | .pure (_, sAG') => some ⟨sAG', ((honestSync1 st.sD).stepBackdoor 5 bq).2,
              st.del || honest1Go bq (honestSync1 st.sD)
                ((honestSync1 st.sD).stepBackdoor 5 bq).2⟩
          | _ => none) = some st' := by cases bq <;> first | exact (hab rfl).elim | exact hrun
      cases hk : k (.inr (honest1Br bq ((honestSync1 st.sD).stepBackdoor 5 bq).1)) with
      | liftBind _ _ => simp only [hk, reduceCtorEq] at hrun'
      | pure res =>
        rw [hk] at hrun'
        cases Option.some.inj hrun'
        obtain ⟨hv', heq⟩ := honest1_run_back (b := b) (del := st.del) (κ := κ) hv hab k
        refine ⟨hv', res.1, heq.trans ?_⟩
        rw [hk]
        rfl

private theorem honest1_ideal_of_step {AdvQ AdvR σ : Type} (b : Bool) (κ : ℕ) (z : List Bool)
    (Sim : ExecAdversary 1 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor 1) (SFEBackdoorReply 1) AdvQ AdvR)
    (embed : AuthGMWNetQ 1 → AdvQ) (mkA : σ → HonestSt1 → (Sim κ ∅).State)
    (Inv : σ → List (AuthGMWNetQ 1) → Prop)
    (hinit : ∀ sA ∈ (Sim κ ∅).init.eval.support, ∃ u, Inv u honestSchedule1 ∧
      sA = mkA u ⟨.init 1 κ 5 ∅, .empty 5 false, false⟩)
    (hstep : ∀ {u nq l st st'}, Inv u (nq :: l) → st.sD.Valid 5 → runSim1 κ st nq = some st' →
      st'.sD.Valid 5 ∧ ∃ u' r, Inv u' l ∧
        (honestR1 κ).runFrom (liftNet (((Sim κ ∅).handle (embed nq)).run (mkA u st)))
          (honestFState1 b κ st.del) = pure ((r, mkA u' st'), honestFState1 b κ st'.del)) :
    (UC.exec honestF1 Sim ∅ (polyTimeSFEMultiPartyHonestEnv embed b) κ z).eval = PMF.pure true := by
  rw [UC.exec, Machine.eval_run_eq_bind_closeEval]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨sA, sF⟩ hms => ?_
  obtain ⟨hsA, hsF⟩ := mem_support_execMachine_init hms
  obtain ⟨u₀, hu₀, rfl⟩ := hinit sA hsA
  have hinitF : (sF : SFEFamilyState 1) = { secParam := κ } :=
    (PMF.mem_support_pure_iff _ _).mp ((ProbComp.eval_pure _ : (honestF1 κ ∅).init.eval = _) ▸ hsF)
  let rec hloop : ∀ l {u st st' k}, Inv u l → st.sD.Valid 5 → l.foldlM (runSim1 κ) st = some st' →
      (∀ u', (execMachine honestF1 Sim κ ∅).RunsTo (mkA u' st', honestFState1 b κ st'.del) k
        fun y => y.1 = true) →
      (execMachine honestF1 Sim κ ∅).RunsTo (mkA u st, honestFState1 b κ st.del)
        (l.foldr (fun q acc => queryAdv (embed q) >>= fun _ => acc) k) fun y => y.1 = true
    | [], u, _, _, _, _, _, hl, hk => Option.some.inj hl ▸ hk u
    | nq :: l, _, _, _, _, hu, hv, hl, hk =>
      (Option.bind_eq_some_iff.mp hl).elim fun st₁ ⟨h1, h2⟩ =>
        let ⟨hv₁, u', r, hu', hr⟩ := hstep hu hv h1
        Machine.RunsTo.query_bind_of_eq (M := execMachine honestF1 Sim κ ∅)
          (q := Sum.inr (embed nq)) (r := r)
          (s' := (mkA u' st₁, honestFState1 b κ st₁.del))
          ((congrArg Machine.closeEval
            ((execMachine_handle_inr honestF1 Sim κ ∅ (embed nq) _).trans
              ((congrArg _ hr).trans (map_pure _ _)))).trans
            (Machine.closeEval_pure _)) (hloop l hu' hv₁ h2 hk)
  rw [← PMF.bind_pure_comp]
  refine Machine.RunsTo.run (Q := fun y => y.1 = true) ?_ _ fun _ hy => congrArg PMF.pure hy
  refine .query_bind_of_eq (r := none)
    (s' := (mkA u₀ ⟨.init 1 κ 5 ∅, .empty 5 false, false⟩, honestFState1 b κ false)) ?_ ?_
  · refine (congrArg _ (execMachine_handle_inl_of_notMem _ Sim κ ∅ (by decide) _ _)).trans ?_
    simp only [hinitF, honestF1, IdealFunctionality.toProtocol, fsfePolyTime,
      SFEFamilyState.inputWith, SFEState.input, StateT.run, honestFState1, List.length_singleton,
      ↓reduceIte, show Function.update (fun _ : Fin 1 => none) 0 (some [b]) = fun _ => some [b]
        from funext fun i => by simp [Fin.eq_zero i]]
    rfl
  · have hfd : (honestSchedule1.foldlM (runSim1 κ)
        ⟨.init 1 κ 5 ∅, .empty 5 false, false⟩).map HonestSt1.del = some true := rfl
    obtain ⟨st', hfl, hdel⟩ := Option.map_eq_some_iff.mp hfd
    refine hloop honestSchedule1 hu₀ (DenseAuthState.valid_empty 5 false) hfl fun u' =>
      .query_bind_of_eq (r := some (.output [b]))
        (s' := (mkA u' st', honestFState1 b κ st'.del)) ?_ (.pure (by simp))
    refine (congrArg _ (execMachine_handle_inl_of_notMem _ Sim κ ∅ (by decide) _ _)).trans ?_
    simp only [honestF1, IdealFunctionality.toProtocol, fsfePolyTime, SFEFamilyState.inputWith,
      StateT.run, SFEState.partyOutput, SFEState.eval?, honestFState1, hdel, ↓reduceIte,
      Option.isSome_some]
    rfl

private theorem ofBC_one_priv_outer (κ : ℕ) {nq : AuthGMWNetQ 1}
    (hbk : nq.bcKey = none) (hpr : privateRead? nq = none)
    (sR : Relay1State) (sAG : AuthGMWSimWordState 1) (sD : DenseAuthState 1) :
    ((maliciousGMWCircuitFamilySimOfBC 1 (fun _ => 1) (fun _ => 1) idC1 κ ∅).handle
        (maliciousGMWOfBCOuterQ (.step nq))).run ((sR, sAG), sD) =
      (fun ((_, sAG'), sD') => ((Sum.inr (Sum.inr (Sum.inr (Sum.inl .ack))) :
          RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWBCRealR 1)),
        (({ sR with zeroInit := sR.zeroInit || isInitZero nq }, sAG'), sD'))) <$>
        honestRun1 κ (simNetWord κ 5 ∅ nq sAG) sD := by
  let cap := gmwCircuitFamilyCap 1 (fun _ => 1) (fun _ => 1) idC1
  let P := peekSim (authGMWSimWord 1 cap) κ ∅
  let sAG₀ : P.State := sAG
  rw [← (honest1_cap κ).1]
  refine composeSim_handle_of_inner (C := idC1) (authGMWSimWordOfBC 1) sD
    (f := fun (res : AuthGMWNetR × AuthGMWSimWordState 1) => (Sum.inr (Sum.inl .ack),
      ({ sR with zeroInit := sR.zeroInit || isInitZero nq }, res.2))) ?_
  change Equiv.prodAssoc _ _ _ <$> P.runFrom
    (((relayOne cap κ ∅).handle (.inr (.outer (.step nq)))).run sR) sAG₀ = _
  simp only [relayOne, StateT.run, relay1Outer, hbk, hpr, relay1SimCall, queryNet,
    Finset.notMem_empty, not_false_eq_true, decide_true, Bool.and_true,
    bind_pure_comp, Functor.map_map, Machine.runFrom_map, Machine.runFrom_query]
  dsimp only [P, peekSim, authGMWSimWord, handleWord, StateT.run]
  exact (congrArg _ (Functor.map_map _ _ _)).trans (Functor.map_map _ _ _)

private theorem honestR1_runFrom_map_pure {α β : Type} {κ : ℕ} (f : α → β)
    {p : ProbOracleComp (netSpec (GMWCircuitFamilyIdealQ 1) (GMWCircuitFamilyIdealR 1)) α}
    {s s' : (honestR1 κ).State} {a : α}
    (hp : (honestR1 κ).runFrom (liftNet p) s = pure (a, s')) :
    (honestR1 κ).runFrom (liftNet (f <$> p)) s = pure (f a, s') := by
  rw [liftNet, Machine.liftRightProgram_map, Machine.runFrom_map]
  exact (congrArg _ hp).trans (map_pure _ _)

/-- Pull-model `n = 1` ideal completion for `OfHCom2` on `fsfePolyTime` (`0`-gate identity). -/
theorem eval_exec_fsfePolyTime_maliciousGMWOfHCom2_honest_ideal (b : Bool) (κ : ℕ) (z : List Bool) :
    (UC.exec (fsfePolyTime 1 (fun _ => 1) (fun _ => 1) Prod.snd).toProtocol
      (maliciousGMWCircuitFamilySimOfHCom2 1 (fun _ => 1) (fun _ => 1)
        (fun _ => Circuit.wiring Boolean.signature id)) ∅
      (polyTimeSFEMultiPartyHonestEnv maliciousGMWOfHCom2OuterQ b) κ z).eval = PMF.pure true := by
  obtain ⟨hcap, hcode⟩ := honest1_cap κ
  refine honest1_ideal_of_step b κ z _ _ (fun sMH st => ((sMH, st.sAG), st.sD)) (fun _ _ => True)
    (fun sA hsA => ?_) (fun {sMH _ _ _ _} _ hv hrun => ?_)
  · simp only [maliciousGMWCircuitFamilySimOfHCom2, maliciousGMWCircuitFamilyComposeSim, compSim,
      Machine.comp, hybridSim, hybridSimMachine, maliciousGMWCircuitFamilySim, authGMWSimWord,
      hcap, hcode, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind] at hsA
    supp_cases hsA with ⟨mh, -, rfl⟩
    exact ⟨mh, trivial, rfl⟩
  · obtain ⟨hv', r, hr⟩ := honest1_run_sim (b := b) hv hrun
    refine ⟨hv', sMH, .inr (.inr (.inr (.inl r))), trivial, ?_⟩
    exact (congrArg (fun p => (honestR1 κ).runFrom (liftNet p) _)
      (ofHCom2_outer _ sMH _ _)).trans (honestR1_runFrom_map_pure _ (hcap.symm ▸ hr))

/-- Pull-model `n = 1` ideal completion for `OfHCom2OT` on `fsfePolyTime` (`0`-gate identity). -/
theorem eval_exec_fsfePolyTime_maliciousGMWOfHCom2OT_honest_ideal (b : Bool) (κ : ℕ)
    (z : List Bool) :
    (UC.exec (fsfePolyTime 1 (fun _ => 1) (fun _ => 1) Prod.snd).toProtocol
      (maliciousGMWCircuitFamilySimOfHCom2OT 1 (fun _ => 1) (fun _ => 1)
        (fun _ => Circuit.wiring Boolean.signature id)) ∅
      (polyTimeSFEMultiPartyHonestEnv maliciousGMWOfHCom2OTOuterQ b) κ z).eval = PMF.pure true := by
  obtain ⟨hcap, hcode⟩ := honest1_cap κ
  refine honest1_ideal_of_step b κ z _ _ (fun p st => ((p, st.sAG), st.sD)) (fun _ _ => True)
    (fun sA hsA => ?_) (fun {p _ _ _ _} _ hv hrun => ?_)
  · simp only [maliciousGMWCircuitFamilySimOfHCom2OT, maliciousGMWCircuitFamilyComposeSim, compSim,
      Machine.comp, hybridSim, hybridSimMachine, maliciousGMWCircuitFamilySim,
      authGMWWordSimOfHCom2OT, authGMWSimWord, hcap, hcode, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, PMF.bind_bind] at hsA
    supp_cases hsA with ⟨mh, -, tl, -, rfl⟩
    exact ⟨(tl, mh), trivial, rfl⟩
  · rcases p with ⟨sT, sMH⟩
    obtain ⟨hv', r, hr⟩ := honest1_run_sim (b := b) hv hrun
    refine ⟨hv', (sT, sMH), .inr (.inr (.inr (.inl r))), trivial, ?_⟩
    exact (congrArg (fun p => (honestR1 κ).runFrom (liftNet p) _)
      (ofHCom2OT_outer _ sT sMH _ _)).trans (honestR1_runFrom_map_pure _ (hcap.symm ▸ hr))

/-- Pull-model `n = 1` ideal completion for `OfBC` on `fsfePolyTime` (`0`-gate identity). -/
theorem eval_exec_fsfePolyTime_maliciousGMWOfBC_honest_ideal (b : Bool) (κ : ℕ) (z : List Bool) :
    (UC.exec (fsfePolyTime 1 (fun _ => 1) (fun _ => 1) Prod.snd).toProtocol
      (maliciousGMWCircuitFamilySimOfBC 1 (fun _ => 1) (fun _ => 1)
        (fun _ => Circuit.wiring Boolean.signature id)) ∅
      (polyTimeSFEMultiPartyHonestEnv (fun q => maliciousGMWOfBCOuterQ (.step q)) b) κ z).eval =
      PMF.pure true := by
  obtain ⟨hcap, hcode⟩ := honest1_cap κ
  let Inv (sR : Relay1State) (l : List (AuthGMWNetQ 1)) : Prop :=
    l.Nodup ∧ (∀ q ∈ l, q.bcKey = none ∧ privateRead? q = none ∨ ∃ w < 5, q = .startOpen 0 w 0) ∧
      ∀ w, AuthGMWNetQ.startOpen 0 w 0 ∈ l → (sR.base.view 0).get (.openReady 0 w 0) = none
  refine honest1_ideal_of_step b κ z _ _ (fun sR st => ((sR, st.sAG), st.sD)) Inv
    (fun sA hsA => ?_) (fun {sR nq l st st'} ⟨hnd, hok, hfr⟩ hv hrun => ?_)
  · let cap := gmwCircuitFamilyCap 1 (fun _ => 1) (fun _ => 1) idC1
    refine ⟨{ base := { bc := MultiBCState.init (authGMWBCCap 1 cap κ) (multiBCBitMsgCap κ) ∅ } },
      ⟨by simp [honestSchedule1], by simp [honestSchedule1, AuthGMWNetQ.bcKey, privateRead?],
        fun _ _ => rfl⟩, (ofBC_one_init_eq (C := idC1) hsA).trans ?_⟩
    dsimp only [cap]
    rw [hcap, hcode]
    rfl
  · obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hok' : ∀ q ∈ l, _ := fun q hq => hok q (.tail _ hq)
    rcases hok nq (.head l) with ⟨hbk, hpr⟩ | ⟨w, hw, rfl⟩
    · obtain ⟨hv', _, hr⟩ := honest1_run_sim (b := b) hv hrun
      refine ⟨hv', { sR with zeroInit := sR.zeroInit || isInitZero nq },
        .inr (.inr (.inr (.inl .ack))), ⟨hnd', hok', fun u hu => hfr u (.tail _ hu)⟩, ?_⟩
      exact (congrArg (fun p => (honestR1 κ).runFrom (liftNet p) _)
        (ofBC_one_priv_outer κ hbk hpr sR st.sAG st.sD)).trans (honestR1_runFrom_map_pure _ hr)
    · let s₁ := honestSync1 st.sD
      let qW : AuthGMWBackQ 1 := .queryWire w (.gate (.const false))
      have hidem : honestSync1 s₁ = s₁ := st.sD.rec fun _ _ _ _ _ _ _ => rfl
      have hrun' : runSim1 κ ⟨st.sAG, s₁, st.del⟩ (.startOpen 0 w 0) = some st' := by
        cases hsim : simNetWord κ 5 ∅ (.startOpen 0 w 0) st.sAG <;> simp_all [runSim1, s₁]
      have hsb1 : (s₁.stepBackdoor 5 qW).2 = s₁ := by simp [qW, DenseAuthState.stepBackdoor, hw]
      have hsb2 : (s₁.stepBackdoor 5 (.queryOpen w 0)).2 = s₁ := by
        simp [DenseAuthState.stepBackdoor, hw]
      have hv1 : s₁.Valid 5 := hsb1 ▸ (honest1_run_back (b := b) (del := st.del) (κ := κ) hv
        (bq := qW) (by simp [qW]) (fun _ => pure ())).1
      obtain ⟨hv', _, hr⟩ := honest1_run_sim (b := b) hv1 hrun'
      let o := if sR.zeroInit && backWireDefined (s₁.stepBackdoor 5 qW).1 &&
          backOpenVoted (s₁.stepBackdoor 5 (.queryOpen w 0)).1 then some true else none
      let sR' : Relay1State :=
        { sR with base := o.elim sR.base fun v => emit κ 5 (.openReady 0 w 0) v sR.base }
      refine ⟨hv', sR', .inr (.inr (.inr (.inl .ack))), ⟨hnd', hok', fun u hu => ?_⟩, ?_⟩
      · cases ho : o with
        | none => simpa only [sR', ho, Option.elim_none] using hfr u (.tail _ hu)
        | some v =>
          simp only [sR', ho, Option.elim_some, emit, AuthGMWBCKey.sender, Function.update_self]
          refine Option.eq_none_iff_forall_not_mem.mpr fun _ hg => ?_
          rcases AuthGMWWordState.PubState.get_record_cases hg with h0 | ⟨⟨⟩, _⟩
          · cases (hfr u (.tail _ hu)).symm.trans h0
          · exact hnot hu
      · refine (congrArg (fun p => (honestR1 κ).runFrom (liftNet p) _)
          (ofBC_one_startOpen (C := idC1) (hcap.symm ▸ hw) sR (hfr w (.head l)) st.sAG st.sD)).trans
          (honestR1_runFrom_map_pure _ (a := ((sR', st'.sAG), st'.sD))
            (s' := honestFState1 b κ st'.del) ?_)
        rw [hcap]
        refine ((honest1_run_back (b := b) (del := st.del) (κ := κ) hv (bq := qW)
          (by simp [qW]) _).2).trans ?_
        rw [show honestSync1 st.sD = s₁ from rfl, hsb1,
          show honest1Go qW s₁ s₁ = false from rfl, Bool.or_false]
        refine ((honest1_run_back (b := b) (del := st.del) (κ := κ) hv1
          (bq := .queryOpen w 0) (by simp) _).2).trans ?_
        rw [hidem, hsb2, show honest1Go (.queryOpen w 0) s₁ s₁ = false from rfl, Bool.or_false]
        exact (congrArg (fun p => (honestR1 κ).runFrom (liftNet p) _)
          (gmwRun_map (C := idC1) _ _ s₁)).trans (honestR1_runFrom_map_pure _ hr)

end Cslib.Crypto.Protocols.UC
