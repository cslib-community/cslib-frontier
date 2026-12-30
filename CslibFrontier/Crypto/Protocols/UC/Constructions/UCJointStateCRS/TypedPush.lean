/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCJointStateCRS.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCJointStateCRS.ExecCut
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCJointStateCRS.Protocol
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCJointStateCRS.Simulation
import CslibFrontier.Crypto.Protocols.UC.TypedPush.JointState
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Push-Semantics (`UC.TypedPush`) Realization of Joint-State Shared-CRS Commitment

Lifts `jucCRSProtocol F d m` (`m`-session Dual-Mode DDH bit commitment over one shared local
`fcrs 2 (crsSample F d)`) and `jucCRSSim F d m` against `(fcom.multiSession (Fin m)).toProtocol`
into `TypedPush.ucTypedPushSystem`. Original additive results on `UCJointStateCRS` (background
only: [CanettiRabin2003], [CanettiFischlin2001], [Canetti2020], [BonehShoup2023]).

## Model and scope

* **Embedded pull bridge:** covers `TypedPush.ucProtoComp`, `TypedPush.ucAdvComp`, and
  `TypedPush.ucEnvComp` in `TypedPush.ucTypedPushSystem`, not native `TypedPush.PushComponent` or
  `TypedPush.EnvComponent` machines; no ITM UC [Canetti2020] or ITM JUC [CanettiRabin2003]
  equivalence is claimed.
* **Protocol scope:** fixed `Fin 2`, fixed `m : ℕ` (`[NeZero m]` for `Profile.execCut` and `IsPPT`;
  all `m` elsewhere), single committer `0` to receiver `1`, one static `C : Finset (Fin 2)` across
  all `m` sessions, one shared local `fcrs`, selected-slot authenticated channel guards, and
  approximate `PrimeOrderGroupFamily.sampleExp`. Malleable; multi-committer, bidirectional,
  adaptive, dynamic-session, and GUC/EUC settings are out of scope.
  `TypedPush.eval_run_execSystem_ucUntagJointProto_pushMultiSession` and
  `TypedPush.eval_run_execSystem_ucProtoComp_multiSessionProtocol` rewrite the ideal endpoint to
  `TypedPush.pushMultiSession` and `fcom.multiSessionProtocol (Fin m)` at every fuel.
* **Budgets and assumptions:** private draws run inside one activation, so fuel counts only external
  queries (`ProbOracleComp.IsQueryBounded`, `Machine.IsExtQueryBounded`): at most `2` for
  `jucCRSSim` (`0` if `0 ∈ C ∧ 1 ∈ C`; tight at `C = {0}`, `m ≥ 1`) and `2` for
  `jointDemux (hybridSim (jucCRSSim F d m))`. `honestJucCRSEnv m bits` makes `8 * m` queries;
  `ucPullBridgeFuel (8 * m) 1 = 32 * m + 1` is sufficient, not the `24 * m + 1` step minimum.
  Sampling budgets are sufficient `m`-independent upper bounds (linear
  `3 * (κ + |encNat (F.order (d κ))|)` for `jucCRSProtocol`, `jucCRSSimBound F d κ` for
  `jucCRSSim`). Only the three `Computational.Close` lifts assume `F.DDH (fun n => PMF.pure (d n))`
  (uniform strict-PPT samplers, not non-uniform advice). DDH-free `IsPPT encBool` laws certify
  `ProbComp.eval` via `UC.exec`, not a polynomial bound on `fuel` or a TM simulation of the push
  scheduler; no `Protocol.IsPPT` is proved for `jucCRSProtocol`.

## Main definitions

* `jucCRSReadCRSEnv`: `k`-query environment reading the shared `fcrs` backdoor `k` times.
* `jucCRSDeliverCommitEnv`: `1`-query environment delivering an empty commitment on `j : Fin m`.

## Main results

* `jucCRSSim_isExtQueryBounded`, `jucCRSSim_isExtQueryBounded_of_corruptBoth`,
  `jointDemux_hybridSim_jucCRSSim_isExtQueryBounded`, `honestJucCRSEnv_isQueryBounded`: tight
  external-query budgets (`2`, `0`, `2`) and the `8 * m` honest-environment call bound.
* `isQueryBounded_run_jucCRS_typedPush`, `isQueryBounded_run_fcomMultiSession_jucCRSSim_typedPush`,
  `isQueryBounded_run_fcomMultiSession_compSim_typedPush`,
  `eval_run_fcomMultiSession_jucCRSSim_typedPush_none_eq_zero`,
  `eval_run_fcomMultiSession_compSim_typedPush_none_eq_zero`,
  `eval_run_jucCRS_honestEnv_typedPush`: sufficient `m`-independent sampling budgets, ideal
  zero-timeout completion, and two-phase honest-run completion (`PMF.pure (some true)`).
* `eval_exec_jucCRS_corruptBoth_dummy_typedPush_eq`,
  `eval_exec_jucCRS_corruptBoth_compSim_typedPush_eq`,
  `jucCRS_corruptCommitter_typedPush_indistinguishableWithin`,
  `jucCRS_corruptCommitter_compSim_typedPush_indistinguishableWithin`,
  `jucCRS_corruptCommitter_compose_toJoint_typedPush_indistinguishableWithin`,
  `jucCRS_corruptCommitter_compose_toJoint_compSim_typedPush_indistinguishableWithin`: exact
  corrupt-both simulation (ideal fuel `ucPullBridgeFuel bZ 0`), unconditional corrupted-committer
  bounds, and factor-`1` joint-state composition (`UC.compose ρ.toJoint` vs. `UC.composeMulti ρ`).
* `advantage_jucCRS_dummy_typedPush_le`, `advantage_jucCRS_compSim_typedPush_le`,
  `jucCRS_honestCommitter_typedPush_advantage_ge`: unified sampled concrete DDH reductions and the
  `1`-call honest-committer statistical separation.
* `close_jucCRS_dummy_typedPush_of_ddh`, `close_jucCRS_typedPush_of_profileExecCut_ddh`,
  `close_jucCRS_typedPush_of_execCutSource_ddh`, `isPPT_ideal_exec_jucCRS_typedPush_dummy`,
  `isPPT_ideal_exec_jucCRS_typedPush_compSim`: `Computational.Profile.execCut`-hardened
  `Computational.Close` lifts under DDH and DDH-free closed strict-PPT ideal output laws.
* `jucCRS_typedPush_readCRS_fuel_sharpness`, `jucCRS_typedPush_deliverCommit_fuel_sharpness`: sharp
  fuel lower bounds and advantage-`1` separations (`4 * k` vs. `4 * k + 1`, `2 * k` vs. `2 * k + 1`,
  and `6` vs. `7` at `C = {0}`, refuting `IsExtQueryBounded 1`).

## References

* [R. Canetti, T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], Section 3.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Section 2.2.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.1.2 and 4.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section 10.5,
  Attack Game 10.6.
-/

namespace Cslib.Crypto.Protocols.UC.JointStateCRS

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.UC.TypedPush hiding exec
open scoped ENNReal NNReal

public section

/-! ### External-query and total-call budgets -/

section Budgets

variable (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (m : ℕ)

/-- `jucCRSSim F d m κ C` makes at most `2` external queries per activation (draws uncharged). -/
theorem jucCRSSim_isExtQueryBounded (κ : ℕ) (C : Finset (Fin 2)) :
    (jucCRSSim F d m κ C).IsExtQueryBounded 2 := by
  intro q stRaw
  let one : JucIdealNetQ m → ℕ := fun _ => 1
  have hq (nq : JucIdealNetQ m) : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) one)
      (queryNet (NetR := JucIdealNetR) nq) 1 :=
    OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) one) (Sum.inr nq)
  change OracleComp.IsCostBounded (Sum.elim (fun _ => 0) one) _ 2
  rcases q with _ | ⟨j, _ | _ | c | o⟩ | ⟨i, ⟨⟩⟩ | ⟨⟩ <;>
    dsimp only [jucCRSSim, jucCRSSimWith, StateT.run] <;>
    repeat' first
      | exact (OracleComp.IsCostBounded.pure _ 0).mono (by omega)
      | (refine ProbOracleComp.isCostBounded_sample_bind (cost := one) fun _ => ?_)
      | (refine ((hq _).bind (m := 1) fun _ => ?_).mono (by omega))
      | (refine ((hq _).bind (m := 0) fun _ => ?_).mono (by omega))
      | split

/-- When both parties are corrupted, `jucCRSSim F d m κ C` makes `0` external queries per call. -/
theorem jucCRSSim_isExtQueryBounded_of_corruptBoth (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C) :
    (jucCRSSim F d m κ C).IsExtQueryBounded 0 := by
  intro q stRaw
  rcases q with _ | ⟨j, _ | _ | c | o⟩ | ⟨i, ⟨⟩⟩ | ⟨⟩ <;>
    simp only [jucCRSSim, jucCRSSimWith, StateT.run, h0, h1, ↓reduceIte]
  all_goals first
    | exact OracleComp.IsCostBounded.pure _ 0
    | (split_ifs <;> exact OracleComp.IsCostBounded.pure _ 0)

/-- `jointDemux (hybridSim (jucCRSSim F d m))` makes at most `2` external queries per call. -/
theorem jointDemux_hybridSim_jucCRSSim_isExtQueryBounded (κ : ℕ) {In Out NetQ NetR : Type}
    (C : Finset (Fin 2)) :
    ((jointDemux (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (hybridSim (jucCRSSim F d m))) κ C).IsExtQueryBounded 2 := by
  intro q
  refine jointDemux_handle_isCostBounded (coinCost := fun _ => 0) (queryCost := 1) fun s => ?_
  have hfwd (rq : RoutedNetQ 2 In (NetQ ⊕ JucIdealNetQ m)) :
      ProbOracleComp.IsQueryBounded ((StateT.lift (outerReply (OuterR₁ := JucCRSRoutedR) <$>
        queryNet (NetR := RoutedNetR Out (NetR ⊕ JucIdealNetR)) rq)).run s) 2 := by
    rw [StateT.run_lift, bind_pure_comp, Functor.map_map]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((OracleComp.IsCostBounded.query (Sum.inr rq)).mono (by simp))
  rcases q with p | nq | sq
  · exact hfwd (.inl p)
  · exact hfwd (.inr (.inl nq))
  · dsimp only [hybridSim, hybridSimMachine, liftSubNet]
    have hS : ProbOracleComp.IsQueryBounded
        (((fun r => (Sum.inr (Sum.inr r) : RoutedNetR Out (NetR ⊕ JucCRSRoutedR))) <$>
          (jucCRSSim F d m κ C).handle sq).run s) 2 :=
      (jucCRSSim_isExtQueryBounded F d m κ C sq s).bind fun _ => .pure _ 0
    exact hS.interpret fun
      | .inl k => OracleComp.IsCostBounded.query (Sum.inl k)
      | .inr rq => (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query
          (spec := probOracleSpec (netSpec (RoutedNetQ 2 In (NetQ ⊕ JucIdealNetQ m))
            (RoutedNetR Out (NetR ⊕ JucIdealNetR)))) (Sum.inr (Sum.inr (Sum.inr rq))))

private theorem dummy_isExtQueryBounded {NQ NR : Type} (κ : ℕ) (C : Finset (Fin 2)) :
    (dummyAdversary 2 NQ NR κ C).IsExtQueryBounded 1 := Machine.isExtQueryBounded_id _

private theorem compSim_jucCRSSim_isExtQueryBounded {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSFullNetQ m) CRSCommitFullNetR AdvQ AdvR)
    {κ tA : ℕ} (C : Finset (Fin 2)) (hA : (A κ C).IsExtQueryBounded tA) :
    (compSim (jucCRSSim F d m) A κ C).IsExtQueryBounded (2 * tA) := by
  simpa only [compSim, Nat.mul_comm] using hA.comp (jucCRSSim_isExtQueryBounded F d m κ C)

private theorem fcomMultiSession_isBounded_zero (κ : ℕ) (C : Finset (Fin 2)) :
    ((fcom.multiSession (Fin m)).toProtocol κ C).IsBounded 0 := by
  simpa only [Polynomial.eval_zero] using
    IdealFunctionality.multiSession_polyBounded_of_zero (Fin m) fcom_polyBounded κ C

private theorem jucCRSProtocol_isBounded_three_mul (κ : ℕ) (C : Finset (Fin 2)) :
    (jucCRSProtocol F d m κ C).IsBounded (3 * (κ + (encNat (F.order (d κ))).length)) := by
  set w := κ + (encNat (F.order (d κ))).length
  have hw : 1 ≤ w := (show 1 ≤ (encNat 2).length by decide).trans
    ((length_encNat_mono (F.prime_order (d κ)).two_le).trans (Nat.le_add_left _ κ))
  have hS : (F.sampleExp κ (d κ)).IsQueryBounded w := F.sampleExp_isQueryBounded κ (d κ)
  have hcrs : (crsSample F d κ).IsQueryBounded (3 * w) :=
    (hS.bind fun _ => hS.bind fun _ => hS.bind fun _ => .pure _ 0).mono (by omega)
  refine ⟨?_, fun q ⟨st, crs⟩ => ?_⟩
  · dsimp only [jucCRSProtocol, compose, Machine.comp, hybridWrap, jucCRSHybrid, jucCRSHybridAt,
      corruptRouter, fcrs, IdealFunctionality.toProtocol]
    exact (hcrs.bind fun _ => (OracleComp.IsCostBounded.pure _ 0).bind fun _ => .pure _ 0).mono
      (by omega)
  · let P0 := corruptRouter C ((fcrs 2 (fun _ => pure crs)).toProtocol κ C)
    have hP0 := isBounded_routeCorrupt C
      (fcrs_isBounded (sample := fun _ => pure crs) (κ := κ) (.pure crs 0) C)
    have hH := (isBounded_hybridWrap (jucCRSHybridAt_isBounded F (d κ) m κ C)).2 q st
    have hrun := Machine.isQueryBounded_runFrom (P := P0) hP0 hH crs
    dsimp only [jucCRSProtocol, compose, Machine.comp, jucCRSHybrid, StateT.run]
    exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr hrun).mono (by omega)

/-- `honestJucCRSEnv m bits` makes at most `8 * m` total calls (`4 * m` per phase, zero coins). -/
theorem honestJucCRSEnv_isQueryBounded (bits : Fin m → Bool) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (honestJucCRSEnv m bits κ z) (8 * m) := by
  have hstep {k : ℕ} {q1 q2} {cont : JucCRSExecSpec m q2 → ProbOracleComp (JucCRSExecSpec m) Bool}
      (hc : ∀ r, OracleComp.IsQueryBounded (cont r) (2 + k)) : OracleComp.IsQueryBounded
        (ProbOracleComp.query q1 >>= fun _ => ProbOracleComp.query q2 >>= cont) (k + 4) :=
    ((OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind hc).mono (by omega)
  have htail {k : ℕ} {q3 q4} {rest : ProbOracleComp (JucCRSExecSpec m) Bool}
      {ok : JucCRSExecSpec m q4 → Bool → Bool} (hr : OracleComp.IsQueryBounded rest k) :
      OracleComp.IsQueryBounded (ProbOracleComp.query q3 >>= fun _ =>
        ProbOracleComp.query q4 >>= fun r => rest >>= fun b => pure (ok r b)) (2 + k) :=
    ((OracleComp.IsCostBounded.query _).bind fun _ => (OracleComp.IsCostBounded.query _).bind
      fun _ => hr.bind fun _ => .pure _ 0).mono (by omega)
  have hboth : ∀ js : List (Fin m),
      OracleComp.IsQueryBounded (honestCommitSessions bits js) (4 * js.length) ∧
        OracleComp.IsQueryBounded (honestOpenSessions bits js) (4 * js.length) := fun js => by
    induction js with
    | nil => exact ⟨.pure true 0, .pure true 0⟩
    | cons _ rest ih =>
      refine ⟨(hstep fun _ => ?_).mono (by rw [List.length_cons, Nat.mul_succ]),
        (hstep fun _ => ?_).mono (by rw [List.length_cons, Nat.mul_succ])⟩ <;>
        (split <;> first | exact htail ih.1 | exact htail ih.2 | exact .pure false _)
  obtain ⟨hc, ho⟩ := hboth (List.finRange m)
  rw [List.length_finRange] at hc ho
  exact (hc.bind fun _ => ho.bind fun _ => .pure _ 0).mono (by omega)

end Budgets

/-! ### Reachable-run sampling budgets, zero-timeout completion, and honest-run completion -/

section CompletionAndConcrete

variable (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (m : ℕ) {AdvQ AdvR : Type}
  {Resource : Type*}
  (A : ExecAdversary 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
    (JucCRSFullNetQ m) CRSCommitFullNetR AdvQ AdvR)
  (C : Finset (Fin 2))
  (Z : Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput AdvQ AdvR)
  (ZD : Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
    (JucCRSRoutedQ m) JucCRSRoutedR)
  {bZ : ℕ → Resource → ℕ} {fuelR fuelI : ℕ → List Bool → ℕ}

/-- Sufficient `m`-independent sampling budget for real `jucCRSProtocol F d m` with any
`tA`-bounded `A`, using the linear bound `3 * (κ + (encNat (F.order (d κ))).length)`. -/
theorem isQueryBounded_run_jucCRS_typedPush {κ tA tZ : ℕ} {z : List Bool}
    (hA : (A κ C).IsBounded tA) (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    let w := κ + (encNat (F.order (d κ))).length
    (run (ucTypedPushSystem (jucCRSProtocol F d m) A C Z κ) z fuel).IsQueryBounded
      (tA + 3 * w + fuel * max tZ (max tA (3 * w))) :=
  isQueryBounded_run_ucTypedPushSystem (jucCRSProtocol_isBounded_three_mul F d m κ C) hA hZ fuel

/-- Sufficient `m`-independent sampling budget for ideal `fcom.multiSession` with `jucCRSSim`. -/
theorem isQueryBounded_run_fcomMultiSession_jucCRSSim_typedPush {κ tZ : ℕ} {z : List Bool}
    (hZ : OracleComp.IsQueryBounded (ZD κ z) tZ) (fuel : ℕ) :
    (run (ucTypedPushSystem (fcom.multiSession (Fin m)).toProtocol
        (jucCRSSim F d m) C ZD κ) z fuel).IsQueryBounded
      (jucCRSSimBound F d κ + fuel * max tZ (jucCRSSimBound F d κ)) := by
  simpa only [Nat.add_zero, Nat.max_zero] using isQueryBounded_run_ucTypedPushSystem
    (fcomMultiSession_isBounded_zero m κ C) (jucCRSSim_isBounded F d m κ C) hZ fuel

/-- Sufficient `m`-independent sampling budget for ideal `fcom.multiSession` with `compSim`. -/
theorem isQueryBounded_run_fcomMultiSession_compSim_typedPush {κ tA tZ : ℕ} {z : List Bool}
    (hA : (A κ C).IsBounded tA) (hZ : OracleComp.IsQueryBounded (Z κ z) tZ) (fuel : ℕ) :
    let bS := ucCompSimBound (jucCRSSimBound F d κ) tA
    (run (ucTypedPushSystem (fcom.multiSession (Fin m)).toProtocol
        (compSim (jucCRSSim F d m) A) C Z κ) z fuel).IsQueryBounded (bS + fuel * max tZ bS) := by
  simpa only [Nat.add_zero, Nat.max_zero] using isQueryBounded_run_ucTypedPushSystem
    (fcomMultiSession_isBounded_zero m κ C) (hA.comp (jucCRSSim_isBounded F d m κ C)) hZ fuel

/-- Zero timeout for ideal `fcom.multiSession` with `jucCRSSim` at `ucPullBridgeFuel bZ 2`. -/
theorem eval_run_fcomMultiSession_jucCRSSim_typedPush_none_eq_zero (κ : ℕ) (z : List Bool)
    {bZ fuel : ℕ} (hZ : ProbOracleComp.IsQueryBounded (ZD κ z) bZ)
    (hfuel : ucPullBridgeFuel bZ 2 ≤ fuel) :
    (run (ucTypedPushSystem (fcom.multiSession (Fin m)).toProtocol
        (jucCRSSim F d m) C ZD κ) z fuel).eval none = 0 :=
  eval_run_ucTypedPushSystem_none_eq_zero _ _ C ZD κ z hZ
    (jucCRSSim_isExtQueryBounded F d m κ C) hfuel

/-- Zero timeout for ideal `fcom.multiSession` with `compSim` at `ucPullBridgeFuel bZ (2 * tA)`. -/
theorem eval_run_fcomMultiSession_compSim_typedPush_none_eq_zero (κ : ℕ) (z : List Bool)
    {bZ tA fuel : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : (A κ C).IsExtQueryBounded tA) (hfuel : ucPullBridgeFuel bZ (2 * tA) ≤ fuel) :
    (run (ucTypedPushSystem (fcom.multiSession (Fin m)).toProtocol
        (compSim (jucCRSSim F d m) A) C Z κ) z fuel).eval none = 0 :=
  eval_run_ucTypedPushSystem_none_eq_zero _ _ C Z κ z hZ
    (compSim_jucCRSSim_isExtQueryBounded F d m A C hA) hfuel

/-- Two-phase `m`-session honest-run completion: at any `fuel ≥ ucPullBridgeFuel (8 * m) 1`
(`32 * m + 1`, sufficient rather than the `24 * m + 1` step minimum), `jucCRSProtocol F d m` with
`dummyAdversary`, `C = ∅`, and `honestJucCRSEnv m bits` evaluates to `PMF.pure (some true)`. -/
theorem eval_run_jucCRS_honestEnv_typedPush (bits : Fin m → Bool) (κ : ℕ) (z : List Bool)
    {fuel : ℕ} (hfuel : ucPullBridgeFuel (8 * m) 1 ≤ fuel) :
    (run (ucTypedPushSystem (jucCRSProtocol F d m)
        (dummyAdversary 2 (JucCRSRoutedQ m) JucCRSRoutedR) ∅ (honestJucCRSEnv m bits) κ)
        z fuel).eval = PMF.pure (some true) := by
  have hZ : ProbOracleComp.IsQueryBounded (honestJucCRSEnv m bits κ z) (8 * m) :=
    (honestJucCRSEnv_isQueryBounded m bits κ z).of_le fun q => by cases q <;> simp
  rw [eval_run_ucTypedPushSystem (jucCRSProtocol F d m) (dummyAdversary 2 _ _) ∅ _ κ z hZ
      (dummy_isExtQueryBounded κ ∅) hfuel, eval_exec_jucCRS_honestEnv F d m bits κ z, PMF.pure_map]

/-! ### Exact corrupt-both equality, concrete bounds, and joint-state composition -/

/-- Exact zero-error `PMF Bool` equality against `dummyAdversary` when `0 ∈ C ∧ 1 ∈ C`, at ideal
fuel `ucPullBridgeFuel bZ 0` (`2 * bZ + 1`; embedded pull components only, not ITM UC). -/
theorem eval_exec_jucCRS_corruptBoth_dummy_typedPush_eq {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C) (κ : ℕ) (z : List Bool) {bZ fuelR fuelI : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (ZD κ z) bZ)
    (hfuelR : ucPullBridgeFuel bZ 1 ≤ fuelR) (hfuelI : ucPullBridgeFuel bZ 0 ≤ fuelI) :
    (TypedPush.exec (ucTypedPushSystem (jucCRSProtocol F d m)
        (dummyAdversary 2 (JucCRSRoutedQ m) JucCRSRoutedR) C ZD κ) z fuelR).eval =
      (TypedPush.exec (ucTypedPushSystem (fcom.multiSession (Fin m)).toProtocol
        (jucCRSSim F d m) C ZD κ) z fuelI).eval := by
  rw [eval_exec_ucTypedPushSystem (jucCRSProtocol F d m) (dummyAdversary 2 _ _) C ZD κ z hZ
      (dummy_isExtQueryBounded κ C) hfuelR, eval_exec_ucTypedPushSystem _ (jucCRSSim F d m) C ZD κ z
      hZ (jucCRSSim_isExtQueryBounded_of_corruptBoth F d m κ h0 h1) hfuelI]
  exact eval_exec_jucCRS_corruptBoth F d m h0 h1 ZD κ z

/-- Exact zero-error `PMF Bool` equality for `A` and `compSim (jucCRSSim F d m) A` when
`0 ∈ C ∧ 1 ∈ C`, at ideal fuel `ucPullBridgeFuel bZ 0` (embedded pull components, not ITM UC). -/
theorem eval_exec_jucCRS_corruptBoth_compSim_typedPush_eq {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C) (κ : ℕ) (z : List Bool) {bZ tA fuelR fuelI : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuelR : ucPullBridgeFuel bZ tA ≤ fuelR) (hfuelI : ucPullBridgeFuel bZ 0 ≤ fuelI) :
    (TypedPush.exec (ucTypedPushSystem (jucCRSProtocol F d m) A C Z κ) z fuelR).eval =
      (TypedPush.exec (ucTypedPushSystem (fcom.multiSession (Fin m)).toProtocol
        (compSim (jucCRSSim F d m) A) C Z κ) z fuelI).eval := by
  have hS : (compSim (jucCRSSim F d m) A κ C).IsExtQueryBounded 0 := by
    simpa only [compSim, Nat.mul_zero] using
      hA.comp (jucCRSSim_isExtQueryBounded_of_corruptBoth F d m κ h0 h1)
  rw [eval_exec_ucTypedPushSystem (jucCRSProtocol F d m) A C Z κ z hZ hA hfuelR,
    eval_exec_ucTypedPushSystem _ (compSim (jucCRSSim F d m) A) C Z κ z hZ hS hfuelI,
    exec_eq_exec_dummy, exec_compSim]
  exact eval_exec_jucCRS_corruptBoth F d m h0 h1 (absorbAdversary C A Z) κ z

/-- Unconditional dummy-adversary `Game.IndistinguishableWithin` bound `(F.order (d κ))⁻¹ + 1/2^κ`
in `ucTypedPushGame` for `0 ∈ C`, independent of `m` and `bZ` (embedded pull, not ITM UC). -/
theorem jucCRS_corruptCommitter_typedPush_indistinguishableWithin
    {Within : ℕ → Resource → UCTest 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSRoutedQ m) JucCRSRoutedR → Prop}
    (hZ : ∀ κ r t, Within κ r t → ProbOracleComp.IsQueryBounded (t.env κ t.aux) (bZ κ r))
    (hfuelR : ∀ κ r t, Within κ r t → ucPullBridgeFuel (bZ κ r) 1 ≤ fuelR κ t.aux)
    (hfuelI : ∀ κ r t, Within κ r t → ucPullBridgeFuel (bZ κ r) 2 ≤ fuelI κ t.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (jucCRSProtocol F d m)
        (dummyAdversary 2 (JucCRSRoutedQ m) JucCRSRoutedR) fuelR)
      (ucTypedPushGame (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m) fuelI)
      (fun κ r t => (0 : Fin 2) ∈ t.corrupted ∧ Within κ r t)
      (fun κ _ => (F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ) :=
  ucTypedPushGame_indistinguishableWithin (jucCRS_corruptCommitter_indistinguishableWithin F d m)
    (fun κ r t ⟨_, hw⟩ => ⟨bZ κ r, 1, hZ κ r t hw, dummy_isExtQueryBounded κ _, hfuelR κ r t hw⟩)
    (fun κ r t ⟨_, hw⟩ =>
      ⟨bZ κ r, 2, hZ κ r t hw, jucCRSSim_isExtQueryBounded F d m κ _, hfuelI κ r t hw⟩)

/-- Unconditional `compSim` transfer in `ucTypedPushGame` for `0 ∈ C` at ideal fuel
`ucPullBridgeFuel (bZ κ r) (2 * tA κ)` (embedded pull components only, not ITM UC). -/
theorem jucCRS_corruptCommitter_compSim_typedPush_indistinguishableWithin
    {tA : ℕ → ℕ} (hA : ∀ κ C, (0 : Fin 2) ∈ C → (A κ C).IsExtQueryBounded (tA κ))
    {Within : ℕ → Resource → UCTest 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      AdvQ AdvR → Prop}
    (hZ : ∀ κ r t, Within κ r t → ProbOracleComp.IsQueryBounded (t.env κ t.aux) (bZ κ r))
    (hfuelR : ∀ κ r t, Within κ r t → ucPullBridgeFuel (bZ κ r) (tA κ) ≤ fuelR κ t.aux)
    (hfuelI : ∀ κ r t, Within κ r t → ucPullBridgeFuel (bZ κ r) (2 * tA κ) ≤ fuelI κ t.aux) :
    Game.IndistinguishableWithin (ucTypedPushGame (jucCRSProtocol F d m) A fuelR)
      (ucTypedPushGame (fcom.multiSession (Fin m)).toProtocol (compSim (jucCRSSim F d m) A) fuelI)
      (fun κ r t => (0 : Fin 2) ∈ t.corrupted ∧ Within κ r t)
      (fun κ _ => (F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ) :=
  ucTypedPushGame_indistinguishableWithin
    (jucCRS_corruptCommitter_compSim_indistinguishableWithin F d m A)
    (fun κ r t ⟨h0, hw⟩ => ⟨bZ κ r, tA κ, hZ κ r t hw, hA κ _ h0, hfuelR κ r t hw⟩)
    (fun κ r t ⟨h0, hw⟩ => ⟨bZ κ r, 2 * tA κ, hZ κ r t hw,
      compSim_jucCRSSim_isExtQueryBounded F d m A _ (hA κ _ h0), hfuelI κ r t hw⟩)

/-- Factor-`1` joint-state composition in `ucTypedPushGame` for `0 ∈ C`, `dummyAdversary`, and any
outer `ρ` (no budget on `ρ`), at ideal fuel `ucPullBridgeFuel (bZ κ r) 2` (not ITM JUC). -/
theorem jucCRS_corruptCommitter_compose_toJoint_typedPush_indistinguishableWithin
    {In Out NetQ NetR : Type}
    (ρ : MultiHybridProtocol m 2 In Out NetQ NetR CommitmentInput CommitmentOutput)
    {Within : ℕ → Resource → UCTest 2 In Out
      (RoutedNetQ 2 In (NetQ ⊕ JucCRSRoutedQ m)) (RoutedNetR Out (NetR ⊕ JucCRSRoutedR)) → Prop}
    (hZ : ∀ κ r t, Within κ r t → ProbOracleComp.IsQueryBounded (t.env κ t.aux) (bZ κ r))
    (hfuelR : ∀ κ r t, Within κ r t → ucPullBridgeFuel (bZ κ r) 1 ≤ fuelR κ t.aux)
    (hfuelI : ∀ κ r t, Within κ r t → ucPullBridgeFuel (bZ κ r) 2 ≤ fuelI κ t.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (UC.compose ρ.toJoint (jucCRSProtocol F d m))
        (dummyAdversary 2 (RoutedNetQ 2 In (NetQ ⊕ JucCRSRoutedQ m))
          (RoutedNetR Out (NetR ⊕ JucCRSRoutedR))) fuelR)
      (ucTypedPushGame (UC.composeMulti ρ fcom.toProtocol)
        (jointDemux (hybridSim (jucCRSSim F d m))) fuelI)
      (fun κ r t => (0 : Fin 2) ∈ t.corrupted ∧ Within κ r t)
      (fun κ _ => (F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ) :=
  ucTypedPushGame_indistinguishableWithin
    (jucCRS_corruptCommitter_compose_toJoint_indistinguishableWithin F d m ρ)
    (fun κ r t ⟨_, hw⟩ => ⟨bZ κ r, 1, hZ κ r t hw, dummy_isExtQueryBounded κ _, hfuelR κ r t hw⟩)
    (fun κ r t ⟨_, hw⟩ => ⟨bZ κ r, 2, hZ κ r t hw,
      jointDemux_hybridSim_jucCRSSim_isExtQueryBounded F d m κ _, hfuelI κ r t hw⟩)

/-- General-adversary factor-`1` joint-state composition in `ucTypedPushGame` for `0 ∈ C` and any
outer `ρ` (no budget on `ρ`), at ideal fuel `ucPullBridgeFuel (bZ κ r) (2 * tA κ)` (not ITM JUC). -/
theorem jucCRS_corruptCommitter_compose_toJoint_compSim_typedPush_indistinguishableWithin
    {In Out NetQ NetR : Type}
    (ρ : MultiHybridProtocol m 2 In Out NetQ NetR CommitmentInput CommitmentOutput)
    (A : ExecAdversary 2 In Out (NetQ ⊕ JucCRSRoutedQ m) (NetR ⊕ JucCRSRoutedR) AdvQ AdvR)
    {tA : ℕ → ℕ} (hA : ∀ κ C, (0 : Fin 2) ∈ C → (A κ C).IsExtQueryBounded (tA κ))
    {Within : ℕ → Resource → UCTest 2 In Out AdvQ AdvR → Prop}
    (hZ : ∀ κ r t, Within κ r t → ProbOracleComp.IsQueryBounded (t.env κ t.aux) (bZ κ r))
    (hfuelR : ∀ κ r t, Within κ r t → ucPullBridgeFuel (bZ κ r) (tA κ) ≤ fuelR κ t.aux)
    (hfuelI : ∀ κ r t, Within κ r t → ucPullBridgeFuel (bZ κ r) (2 * tA κ) ≤ fuelI κ t.aux) :
    Game.IndistinguishableWithin
      (ucTypedPushGame (UC.compose ρ.toJoint (jucCRSProtocol F d m)) A fuelR)
      (ucTypedPushGame (UC.composeMulti ρ fcom.toProtocol)
        (compSim (jointDemux (hybridSim (jucCRSSim F d m))) A) fuelI)
      (fun κ r t => (0 : Fin 2) ∈ t.corrupted ∧ Within κ r t)
      (fun κ _ => (F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ) := by
  refine ucTypedPushGame_indistinguishableWithin (fun κ _ t ⟨h0, _⟩ => ?_)
    (fun κ r t ⟨h0, hw⟩ => ⟨bZ κ r, tA κ, hZ κ r t hw, hA κ _ h0, hfuelR κ r t hw⟩)
    (fun κ r t ⟨h0, hw⟩ => ⟨bZ κ r, 2 * tA κ, hZ κ r t hw, ?_, hfuelI κ r t hw⟩)
  · have hd := jucCRS_corruptCommitter_compose_toJoint_indistinguishableWithin F d m ρ
      (Within := fun _ (_ : Unit) _ => True) κ ()
      ⟨t.corrupted, absorbAdversary t.corrupted A t.env, t.aux⟩ ⟨h0, trivial⟩
    dsimp only [ucDummyGame, ucGame] at hd ⊢
    rw [exec_eq_exec_dummy (UC.compose ρ.toJoint (jucCRSProtocol F d m)) A, exec_compSim]
    exact hd
  · have hS := (hA κ t.corrupted h0).comp
      (jointDemux_hybridSim_jucCRSSim_isExtQueryBounded F d m κ
        (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) t.corrupted)
    rw [Nat.mul_comm] at hS
    exact hS

/-! ### Unified concrete DDH advantage reductions and honest-committer separation -/

private theorem bind_eval_exec_typedPush {n : ℕ} {I O NQ NR Q R : Type}
    (π : Protocol n I O NQ NR) (A : ExecAdversary n I O NQ NR Q R) (C : Finset (Fin n))
    (Z : Environment n I O Q R) (draw : Computational.Sampler) (κ : ℕ)
    {bZ fuel : List Bool → ℕ} {tA : ℕ}
    (hZ : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z))
    (hA : (A κ C).IsExtQueryBounded tA)
    (hfuel : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel z) :
    ((draw κ).eval.bind fun z => (TypedPush.exec (ucTypedPushSystem π A C Z κ) z (fuel z)).eval) =
      (draw κ).eval.bind fun z => (exec π A C Z κ z).eval :=
  PMF.bind_congr_on_support _ _ _ fun z hz =>
    eval_exec_ucTypedPushSystem π A C Z κ z (hZ z hz) hA (hfuel z hz)

/-- Unified sampled-auxiliary-input concrete DDH reduction for `dummyAdversary` and `jucCRSSim` in
`ucTypedPushSystem` across all static `C` and all `m : ℕ` (embedded pull, not ITM UC). -/
theorem advantage_jucCRS_dummy_typedPush_le (draw : Computational.Sampler) (κ : ℕ)
    {bZ fuelR fuelI : List Bool → ℕ}
    (hZ : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (ZD κ z) (bZ z))
    (hfuelR : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) 1 ≤ fuelR z)
    (hfuelI : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) 2 ≤ fuelI z) :
    let D := jucFixedCRSRun F m C ZD draw
    let g := fun n => PMF.pure (d n)
    Game.advantage
        ((draw κ).eval.bind fun z => (TypedPush.exec (ucTypedPushSystem (jucCRSProtocol F d m)
          (dummyAdversary 2 (JucCRSRoutedQ m) JucCRSRoutedR) C ZD κ) z (fuelR z)).eval)
        ((draw κ).eval.bind fun z => (TypedPush.exec (ucTypedPushSystem
          (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m) C ZD κ) z (fuelI z)).eval) ≤
      if (0 : Fin 2) ∈ C then
        if (1 : Fin 2) ∈ C then 0 else (F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ
      else Game.advantage (F.ddhRealGame g D κ) (F.ddhRandomGame g D κ) +
        ((2 * m + 5 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ := by
  rw [bind_eval_exec_typedPush (jucCRSProtocol F d m) (dummyAdversary 2 _ _) C ZD draw κ hZ
      (dummy_isExtQueryBounded κ C) hfuelR,
    bind_eval_exec_typedPush _ (jucCRSSim F d m) C ZD draw κ hZ
      (jucCRSSim_isExtQueryBounded F d m κ C) hfuelI]
  exact advantage_jucCRS_dummy_le F d m C ZD draw κ

/-- Unified sampled-auxiliary-input concrete DDH reduction in `ucTypedPushSystem` for `A` and
`compSim (jucCRSSim F d m) A` (embedded pull components only, not ITM UC). -/
theorem advantage_jucCRS_compSim_typedPush_le (draw : Computational.Sampler) (κ : ℕ)
    {bZ fuelR fuelI : List Bool → ℕ} {tA : ℕ}
    (hZ : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z))
    (hA : (A κ C).IsExtQueryBounded tA)
    (hfuelR : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuelR z)
    (hfuelI : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) (2 * tA) ≤ fuelI z) :
    let D := jucFixedCRSRun F m C (absorbAdversary C A Z) draw
    let g := fun n => PMF.pure (d n)
    Game.advantage
        ((draw κ).eval.bind fun z =>
          (TypedPush.exec (ucTypedPushSystem (jucCRSProtocol F d m) A C Z κ) z (fuelR z)).eval)
        ((draw κ).eval.bind fun z => (TypedPush.exec (ucTypedPushSystem
          (fcom.multiSession (Fin m)).toProtocol (compSim (jucCRSSim F d m) A) C Z κ)
          z (fuelI z)).eval) ≤
      if (0 : Fin 2) ∈ C then
        if (1 : Fin 2) ∈ C then 0 else (F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ
      else Game.advantage (F.ddhRealGame g D κ) (F.ddhRandomGame g D κ) +
        ((2 * m + 5 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ := by
  rw [bind_eval_exec_typedPush (jucCRSProtocol F d m) A C Z draw κ hZ hA hfuelR,
    bind_eval_exec_typedPush _ (compSim (jucCRSSim F d m) A) C Z draw κ hZ
      (compSim_jucCRSSim_isExtQueryBounded F d m A C hA) hfuelI]
  simp only [exec_eq_exec_dummy (jucCRSProtocol F d m) A, exec_compSim]
  exact advantage_jucCRS_dummy_le F d m C (absorbAdversary C A Z) draw κ

/-- **Honest-committer statistical separation:** when `0 ∉ C`, one `1`-call (unbounded-local) `Z`
separates real and ideal `ucTypedPushSystem` runs by at least `1 - ((F.order (d κ))⁻¹ + 1/2^κ)` at
every `fuelR ≥ ucPullBridgeFuel 1 1` and `fuelI ≥ ucPullBridgeFuel 1 2`. -/
theorem jucCRS_honestCommitter_typedPush_advantage_ge {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) :
    ∃ Z : Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
        (JucCRSRoutedQ m) JucCRSRoutedR,
      ∀ κ z, ucWithinCalls κ 1 ⟨C, Z, z⟩ ∧ ∀ {fuelR fuelI : ℕ},
        ucPullBridgeFuel 1 1 ≤ fuelR → ucPullBridgeFuel 1 2 ≤ fuelI →
        1 ≤ Game.advantage
            (TypedPush.exec (ucTypedPushSystem (jucCRSProtocol F d m)
              (dummyAdversary 2 (JucCRSRoutedQ m) JucCRSRoutedR) C Z κ) z fuelR).eval
            (TypedPush.exec (ucTypedPushSystem (fcom.multiSession (Fin m)).toProtocol
              (jucCRSSim F d m) C Z κ) z fuelI).eval +
          ((F.order (d κ) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ κ) := by
  obtain ⟨Z, hZ⟩ := jucCRS_honestCommitter_advantage_ge F d m h0
  refine ⟨Z, fun κ z => ⟨(hZ κ z).1, fun hfR hfI => ?_⟩⟩
  have hZext : ProbOracleComp.IsQueryBounded (Z κ z) 1 :=
    (hZ κ z).1.of_le fun q => by cases q <;> simp
  rw [eval_exec_ucTypedPushSystem (jucCRSProtocol F d m) (dummyAdversary 2 _ _) C Z κ z hZext
      (dummy_isExtQueryBounded κ C) hfR, eval_exec_ucTypedPushSystem _ (jucCRSSim F d m) C Z κ z
      hZext (jucCRSSim_isExtQueryBounded F d m κ C) hfI]
  simpa only [ucDummyGame, ucGame, exec_multiSessionProtocol_eq] using (hZ κ z).2

end CompletionAndConcrete

/-! ### `Profile.execCut`-hardened computational lifts and strict-PPT ideal output laws -/

section ExecCutLifts

private theorem close_typedPush_two_fuel {n : ℕ} {I O N₁ R₁ N₂ R₂ Q R : Type}
    {X : Protocol n I O N₁ R₁} {Y : Protocol n I O N₂ R₂} {A : ExecAdversary n I O N₁ R₁ Q R}
    {S : ExecAdversary n I O N₂ R₂ Q R} {C : Finset (Fin n)} {Z : Environment n I O Q R}
    (hclose : Computational.Close (exec X A C Z) (exec Y S C Z))
    {bZ fuelR fuelI : ℕ → List Bool → ℕ} {tA tS : ℕ → ℕ}
    (hZ : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hA : ∀ κ, (A κ C).IsExtQueryBounded (tA κ)) (hS : ∀ κ, (S κ C).IsExtQueryBounded (tS κ))
    (hfR : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuelR κ z)
    (hfI : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tS κ) ≤ fuelI κ z) :
    Computational.Close (fun κ z => TypedPush.exec (ucTypedPushSystem X A C Z κ) z (fuelR κ z))
      (fun κ z => TypedPush.exec (ucTypedPushSystem Y S C Z κ) z (fuelI κ z)) :=
  (Computational.Close.of_eval_eq fun κ z =>
    eval_exec_ucTypedPushSystem X A C Z κ z (hZ κ z) (hA κ) (hfR κ z)).trans <|
    hclose.trans <| Computational.Close.of_eval_eq fun κ z =>
      (eval_exec_ucTypedPushSystem Y S C Z κ z (hZ κ z) (hS κ) (hfI κ z)).symm

variable (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc} (m : ℕ) [NeZero m]
  (hd : ComputableInPolyTime d encUnary F.encDesc) {AdvQ AdvR : Type}
  (control : WordPort AdvQ AdvR)
  (A : ExecAdversary 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
    (JucCRSFullNetQ m) CRSCommitFullNetR AdvQ AdvR)
  (C : Finset (Fin 2))
  (Z : Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput AdvQ AdvR)
  (ZD : Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
    (JucCRSRoutedQ m) JucCRSRoutedR)
  {bZ fuelR fuelI fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
include hd

/-- Dummy-adversary `Profile.execCut`-hardened `Computational.Close` lift under DDH, also returning
`jucCRSExecCutTarget` eligibility and test admission (embedded pull, not ITM UC). -/
theorem close_jucCRS_dummy_typedPush_of_ddh (hddh : F.DDH (fun n => PMF.pure (d n)))
    (hZ : ZD.IsPPT (fcomMultiPartyPort m) (jucCRSRealNetPort m))
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (ZD κ z) (bZ κ z))
    (hfuelR : ∀ κ z, ucPullBridgeFuel (bZ κ z) 1 ≤ fuelR κ z)
    (hfuelI : ∀ κ z, ucPullBridgeFuel (bZ κ z) 2 ≤ fuelI κ z) :
    let tgt := jucCRSExecCutTarget m (jucCRSRealNetPort m)
    tgt.Eligible (jucCRSRealNetPort m) (jucCRSSim F d m) ∧
      tgt.Tests (fcomMultiPartyPort m) (jucCRSRealNetPort m) (jucCRSSim F d m) C ZD ∧
      Computational.Close
        (fun κ z => TypedPush.exec (ucTypedPushSystem (jucCRSProtocol F d m)
          (dummyAdversary 2 (JucCRSRoutedQ m) JucCRSRoutedR) C ZD κ) z (fuelR κ z))
        (fun κ z => TypedPush.exec (ucTypedPushSystem (fcom.multiSession (Fin m)).toProtocol
          (jucCRSSim F d m) C ZD κ) z (fuelI κ z)) := by
  obtain ⟨hElig, hTests, hClose⟩ := jucCRSDummyWitness_execCut_of_ddh F m hd hddh
  have hZsrc := jucCRSSource_tests_dummy m C hZ
  exact ⟨hElig, hTests C ZD hZsrc, close_typedPush_two_fuel (hClose C ZD hZsrc) hZq
    (fun κ => dummy_isExtQueryBounded κ C) (fun κ => jucCRSSim_isExtQueryBounded F d m κ C)
    hfuelR hfuelI⟩

/-- Matched `Computational.Profile.execCut` emulation lift under DDH, returning
`jucCRSExecCutTarget` eligibility and test admission for `compSim (jucCRSSim F d m) A` (embedded
pull components only, not `BoundedEmulation` or ITM UC). -/
theorem close_jucCRS_typedPush_of_profileExecCut_ddh (hddh : F.DDH (fun n => PMF.pure (d n)))
    (hA : (Computational.Profile.execCut (fcomMultiPartyPort m) (jucCRSProtocolNetPort m) control
      (jucCRSProtocol F d m)).Eligible control A)
    (hZ : (Computational.Profile.execCut (fcomMultiPartyPort m) (jucCRSProtocolNetPort m) control
      (jucCRSProtocol F d m)).Tests (fcomMultiPartyPort m) control A C Z)
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuelR : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuelR κ z)
    (hfuelI : ∀ κ z, ucPullBridgeFuel (bZ κ z) (2 * tA κ) ≤ fuelI κ z) :
    (jucCRSExecCutTarget m control).Eligible control (compSim (jucCRSSim F d m) A) ∧
      (jucCRSExecCutTarget m control).Tests (fcomMultiPartyPort m) control
        (compSim (jucCRSSim F d m) A) C Z ∧
      Computational.Close
        (fun κ z => TypedPush.exec (ucTypedPushSystem (jucCRSProtocol F d m) A C Z κ) z (fuelR κ z))
        (fun κ z => TypedPush.exec (ucTypedPushSystem (fcom.multiSession (Fin m)).toProtocol
          (compSim (jucCRSSim F d m) A) C Z κ) z (fuelI κ z)) := by
  have hZsrc := (tests_profileExecCut_jucCRSProtocol_iff F m
    (polynomiallyBounded_elemLenBound F hd) control A C Z).mp hZ
  obtain ⟨hElig, hTests, hClose⟩ := jucCRSWitness_execCut_of_ddh F m hd control hddh A hA
  exact ⟨hElig, hTests C Z hZsrc, close_typedPush_two_fuel (hClose C Z hZsrc) hZq hAq
    (fun κ => compSim_jucCRSSim_isExtQueryBounded F d m A C (hAq κ)) hfuelR hfuelI⟩

/-- `jucCRSExecCutSource` `Computational.Close` lift under DDH: extracts a uniform poly-time unary
query bound `B` from `WordInterface.requestCost` without a separate `Z` query-bound premise (`tA`
on `A` remains explicit; embedded pull components only, not ITM UC). -/
theorem close_jucCRS_typedPush_of_execCutSource_ddh (hddh : F.DDH (fun n => PMF.pure (d n)))
    (hA : (jucCRSExecCutSource m control).Eligible control A)
    (hZ : (jucCRSExecCutSource m control).Tests (fcomMultiPartyPort m) control A C Z)
    (hAq : ∀ κ, (A κ C).IsExtQueryBounded (tA κ)) :
    (jucCRSExecCutTarget m control).Eligible control (compSim (jucCRSSim F d m) A) ∧
      (jucCRSExecCutTarget m control).Tests (fcomMultiPartyPort m) control
        (compSim (jucCRSSim F d m) A) C Z ∧
      ∃ B : ℕ × List Bool → ℕ, ComputableInPolyTime B (encProd encUnary encBits) encUnary ∧
        ∀ fR fI : ℕ → List Bool → ℕ, (∀ κ z, ucPullBridgeFuel (B (κ, z)) (tA κ) ≤ fR κ z) →
          (∀ κ z, ucPullBridgeFuel (B (κ, z)) (2 * tA κ) ≤ fI κ z) →
          Computational.Close
            (fun κ z => TypedPush.exec (ucTypedPushSystem (jucCRSProtocol F d m) A C Z κ)
              z (fR κ z))
            (fun κ z => TypedPush.exec (ucTypedPushSystem (fcom.multiSession (Fin m)).toProtocol
              (compSim (jucCRSSim F d m) A) C Z κ) z (fI κ z)) := by
  obtain ⟨hAppt, _⟩ := hA
  have hZcut := (tests_profileExecCut_jucCRSProtocol_iff F m
    (polynomiallyBounded_elemLenBound F hd) control A C Z).mpr
      (jucCRSSource_tests_of_execCutSource m control hAppt C hZ)
  obtain ⟨_, B, hBpoly, hBcost⟩ := hZ
  have hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (B (κ, z)) := fun κ z =>
    (hBcost κ z).of_le fun | .inl _ => le_rfl | .inr _ => Nat.succ_le_succ (Nat.zero_le _)
  have hbase fR fI hR hI := close_jucCRS_typedPush_of_profileExecCut_ddh F m hd control A C Z
    (fuelR := fR) (fuelI := fI) hddh ⟨hAppt, trivial⟩ hZcut hZq hAq hR hI
  obtain ⟨hElig, hTests, _⟩ := hbase _ _ (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  exact ⟨hElig, hTests, B, hBpoly, fun fR fI hR hI =>
    match hbase fR fI hR hI with | ⟨_, _, hCl⟩ => hCl⟩

/-- DDH-free strict-PPT output-distribution law (`ProbComp.eval`) for ideal `ucTypedPushSystem` with
`jucCRSSim F d m` (via `UC.exec`, not a poly bound on `fuel` or a TM push-scheduler simulation). -/
theorem isPPT_ideal_exec_jucCRS_typedPush_dummy
    (hZ : ZD.IsPPT (fcomMultiPartyPort m) (jucCRSRealNetPort m))
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (ZD κ z) (bZ κ z))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) 2 ≤ fuel κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem
      (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m) C ZD κ) z (fuel κ z)) :=
  (isPPT_ideal_exec_jucCRS_dummy F m hd C hZ).congr fun κ z =>
    (eval_exec_ucTypedPushSystem _ (jucCRSSim F d m) C ZD κ z (hZq κ z)
      (jucCRSSim_isExtQueryBounded F d m κ C) (hfuel κ z)).symm

/-- DDH-free strict-PPT output-distribution law (`ProbComp.eval`) for ideal `ucTypedPushSystem` with
`compSim (jucCRSSim F d m) A` (via `UC.exec`, not a poly bound on `fuel` or a TM scheduler). -/
theorem isPPT_ideal_exec_jucCRS_typedPush_compSim
    (hA : A.IsPPT (jucCRSRealNetPort m) control) (hZ : Z.IsPPT (fcomMultiPartyPort m) control)
    (hcapA : Computational.AdversaryCap (fcomMultiPartyPort m) (jucCRSRealNetPort m) control A C Z)
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (2 * tA κ) ≤ fuel κ z) :
    IsPPT encBool (fun κ z => TypedPush.exec (ucTypedPushSystem
      (fcom.multiSession (Fin m)).toProtocol (compSim (jucCRSSim F d m) A) C Z κ) z (fuel κ z)) :=
  (isPPT_ideal_exec_jucCRS_compSim F m hd control hA C hZ hcapA).congr fun κ z =>
    (eval_exec_ucTypedPushSystem _ (compSim (jucCRSSim F d m) A) C Z κ z (hZq κ z)
      (compSim_jucCRSSim_isExtQueryBounded F d m A C (hAq κ)) (hfuel κ z)).symm

end ExecCutLifts

/-! ### Sharp fuel lower bounds and truncation separations -/

/-- `k`-query environment reading the shared `fcrs` backdoor `k` times and deciding `true`. -/
@[expose] def jucCRSReadCRSEnv (m : ℕ) : ℕ →
    Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSRoutedQ m) JucCRSRoutedR
  | 0 => fun _ _ => pure true
  | k + 1 => fun κ z =>
    ProbOracleComp.query (spec := JucCRSExecSpec m) (.inr (.inr (.inr (.inr ())))) >>=
      fun _ => jucCRSReadCRSEnv m k κ z

/-- `1`-query environment delivering `{ c₁ := [], c₂ := [] }` on `j : Fin m` and deciding `true`. -/
@[expose] def jucCRSDeliverCommitEnv {m : ℕ} (j : Fin m) :
    Environment 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      (JucCRSRoutedQ m) JucCRSRoutedR := fun _ _ =>
  ProbOracleComp.query (spec := JucCRSExecSpec m)
    (.inr (.inr (.inl ⟨j, .deliverCommit { c₁ := [], c₂ := [] }⟩))) >>= fun _ => pure true

section Sharpness

variable {eSig : PortSig} {nSig : PushRole → PortSig}

private abbrev mkUC (S : TypedSystem eSig nSig) (sE : S.env.State)
    (sA : (S.comp .adv).State) (sP : (S.comp .proto).State) : SystemState S :=
  ⟨sE, fun i => PushRole.casesOn i sA sP⟩

private theorem runFrom_adv_pure (S : TypedSystem eSig nSig) (f : ℕ) {ts inp out sE sA sA' sP}
    (ho : ts.output = none) (ht : ts.token = .node .adv inp) (hh : ts.halted = ∅)
    (h : (S.comp .adv).handle inp sA = pure (out, sA')) :
    runFrom S (f + 1) ts (mkUC S sE sA sP) =
      runFrom S f (ts.stepNode S.wiring .adv out) (mkUC S sE sA' sP) :=
  (runFrom_succ_node_of_pure S f ho ht (by simp [hh]) h).trans <| congrArg _ <|
    congrArg (SystemState.mk (S := S) sE) (funext fun | .adv => rfl | .proto => rfl)

private theorem runFrom_proto_pure (S : TypedSystem eSig nSig) (f : ℕ) {ts inp out sE sA sP sP'}
    (ho : ts.output = none) (ht : ts.token = .node .proto inp) (hh : ts.halted = ∅)
    (h : (S.comp .proto).handle inp sP = pure (out, sP')) :
    runFrom S (f + 1) ts (mkUC S sE sA sP) =
      runFrom S f (ts.stepNode S.wiring .proto out) (mkUC S sE sA sP') :=
  (runFrom_succ_node_of_pure S f ho ht (by simp [hh]) h).trans <| congrArg _ <|
    congrArg (SystemState.mk (S := S) sE) (funext fun | .adv => rfl | .proto => rfl)

private theorem eval_run_uc_of_const {n : ℕ} {I O NQ NR Q R : Type}
    (π : Protocol n I O NQ NR) (A : ExecAdversary n I O NQ NR Q R) (C : Finset (Fin n))
    (Z : Environment n I O Q R) (κ : ℕ) (z : List Bool) (fuel : ℕ) (out : Option Bool)
    (h : ∀ sA ∈ (A κ C).init.eval.support, ∀ sP ∈ (π κ C).init.eval.support,
      ∃ ts' st', runFrom (ucTypedPushSystem π A C Z κ) fuel (SchedulerState.initial z)
        (mkUC (ucTypedPushSystem π A C Z κ) none (.idle sA) sP) = pure (ts', st') ∧
        ts'.output = out) :
    (run (ucTypedPushSystem π A C Z κ) z fuel).eval = PMF.pure out := by
  rw [eval_run, eval_init_ucTypedPushSystem, PMF.bind_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun sA hsA => ?_).trans (PMF.bind_const _ _)
  rw [PMF.bind_map]
  refine (PMF.bind_congr_on_support _ _ _ fun sP hsP => ?_).trans (PMF.bind_const _ _)
  obtain ⟨_, _, hr, ho⟩ := h sA hsA sP hsP
  simpa only [Function.comp_def, ← ProbComp.eval_map, hr, map_pure, ho] using ProbComp.eval_pure out

private theorem eval_run_none_eq_one_of_le (S : TypedSystem eSig nSig) (z : List Bool)
    {f f₀ : ℕ} (hle : f ≤ f₀) (h : (run S z f₀).eval = PMF.pure none) :
    (run S z f).eval none = 1 :=
  le_antisymm (PMF.coe_le_one _ none)
    ((by simp [h] : (1 : ℝ≥0∞) ≤ (run S z f₀).eval none).trans (eval_run_none_antitone S z hle))

private theorem advantage_of_none_and_true {e₁ e₂ : PortSig} {n₁ n₂ : PushRole → PortSig}
    (S₁ : TypedSystem e₁ n₁) (S₂ : TypedSystem e₂ n₂) (z : List Bool) (f : ℕ)
    (h1 : (run S₁ z f).eval = PMF.pure none) (h2 : (run S₂ z f).eval = PMF.pure (some true)) :
    Game.advantage (TypedPush.exec S₁ z f).eval (TypedPush.exec S₂ z f).eval = 1 := by
  rw [eval_exec, eval_exec, h1, h2, PMF.pure_map, PMF.pure_map]
  simp [Game.advantage, Game.succProbability]

private theorem eval_run_readCRS_of_round {m : ℕ} {NQ NR : Type}
    (π : Protocol 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput NQ NR)
    (A : ExecAdversary 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
      NQ NR (JucCRSRoutedQ m) JucCRSRoutedR) (C : Finset (Fin 2)) (k κ : ℕ) (z : List Bool) (L : ℕ)
    (hround : let S := ucTypedPushSystem π A C (jucCRSReadCRSEnv m k) κ
      ∀ sA sP rem ts sE, ts.output = none → ts.halted = ∅ →
        ts.token = .node .adv ⟨.advQuery, .inr (.inr (.inr ()))⟩ →
        ∃ ts' rep sA', ts'.output = none ∧ ts'.halted = ∅ ∧
          ts'.token = .env (.deliver ⟨.advReply, rep⟩) ∧
          runFrom S (rem + L) ts (mkUC S sE (.idle sA) sP) =
            runFrom S rem ts' (mkUC S sE (.idle sA') sP)) :
    let S := ucTypedPushSystem π A C (jucCRSReadCRSEnv m k) κ
    (run S z ((L + 1) * k)).eval = PMF.pure none ∧
      (run S z ((L + 1) * k + 1)).eval = PMF.pure (some true) := by
  intro S
  let qCRS : JucCRSRoutedQ m := .inr (.inr (.inr ()))
  let cE (r : ℕ) : S.env.State := some ⟨.inr qCRS, fun _ => jucCRSReadCRSEnv m r κ z⟩
  have hloop : ∀ r rem sA sP ts, ts.output = none → ts.halted = ∅ →
      ts.token = .node .adv ⟨.advQuery, qCRS⟩ →
      ∃ ts' rep sA', ts'.output = none ∧ ts'.token = .env (.deliver ⟨.advReply, rep⟩) ∧
        runFrom S (rem + ((L + 1) * r + L)) ts (mkUC S (cE r) (.idle sA) sP) =
          runFrom S rem ts' (mkUC S (cE 0) (.idle sA') sP) := fun r => by
    induction r with
    | zero =>
      intro rem sA sP ts ho hh ht
      obtain ⟨ts', rep, sA', ho', _, ht', hr⟩ := hround sA sP rem ts (cE 0) ho hh ht
      exact ⟨ts', rep, sA', ho', ht', by simpa only [Nat.mul_zero, Nat.zero_add] using hr⟩
    | succ r ih =>
      intro rem sA sP ts ho hh ht
      obtain ⟨ts1, _, sA1, ho1, hh1, ht1, hr1⟩ :=
        hround sA sP (rem + ((L + 1) * r + L) + 1) ts (cE (r + 1)) ho hh ht
      obtain ⟨ts2, rep, sA2, ho2, ht2, hr2⟩ := ih rem sA1 sP
        (ts1.stepEnv S.wiring (.emit .advQuery qCRS)) (by simp [ho1]) (by simp [hh1]) rfl
      refine ⟨ts2, rep, sA2, ho2, ht2, ?_⟩
      rw [show rem + ((L + 1) * (r + 1) + L) = (rem + ((L + 1) * r + L) + 1) + L by ring]
      exact hr1.trans ((runFrom_succ_env_of_pure S _ ho1 ht1 rfl).trans hr2)
  cases k with
  | zero =>
    exact ⟨by simpa only [Nat.mul_zero] using eval_run_zero S z,
      eval_run_uc_of_const π A C _ κ z 1 _ fun sA _ sP _ => ⟨_, _,
        (runFrom_succ_env_of_pure S 0 (ts := SchedulerState.initial z)
          (st := mkUC S none (.idle sA) sP) rfl rfl rfl).trans (runFrom_zero S _ _), by simp⟩⟩
  | succ r =>
    have hgo rem sA sP := hloop r rem sA sP
      ((SchedulerState.initial z).stepEnv S.wiring (.emit .advQuery qCRS)) rfl rfl rfl
    have h0 f sA sP := runFrom_succ_env_of_pure S f (ts := SchedulerState.initial z)
      (st := mkUC S none (.idle sA) sP) rfl rfl rfl
    refine ⟨eval_run_uc_of_const π A C _ κ z _ _ fun sA _ sP _ => ?_,
      eval_run_uc_of_const π A C _ κ z _ _ fun sA _ sP _ => ?_⟩
    · obtain ⟨_, _, _, ho, _, hr⟩ := hgo 0 sA sP
      rw [show (L + 1) * (r + 1) = (0 + ((L + 1) * r + L)) + 1 by ring]
      exact ⟨_, _, (h0 _ sA sP).trans (hr.trans (runFrom_zero S _ _)), ho⟩
    · obtain ⟨_, _, _, ho, ht, hr⟩ := hgo 1 sA sP
      rw [show (L + 1) * (r + 1) + 1 = (1 + ((L + 1) * r + L)) + 1 by ring]
      exact ⟨_, _, (h0 _ sA sP).trans (hr.trans
        ((runFrom_succ_env_of_pure S 0 ho ht rfl).trans (runFrom_zero S _ _))), by simp⟩

/-- **Exact `k`-query fuel sharpness on `jucCRSReadCRSEnv m k`:** for all `F, d, m, k, C, κ, z`,
real (`dummyAdversary`) times out for `f ≤ 4 * k` and returns `some true` at
`ucPullBridgeFuel k 1 = 4 * k + 1`; ideal (`jucCRSSim`) times out for `f ≤ 2 * k` and returns
`some true` at `ucPullBridgeFuel k 0 = 2 * k + 1`; for `k ≥ 1`, `fuel = 4 * k` has advantage `1`. -/
theorem jucCRS_typedPush_readCRS_fuel_sharpness (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m k : ℕ) (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) :
    let SR := ucTypedPushSystem (jucCRSProtocol F d m)
      (dummyAdversary 2 (JucCRSRoutedQ m) JucCRSRoutedR) C (jucCRSReadCRSEnv m k) κ
    let SI := ucTypedPushSystem (fcom.multiSession (Fin m)).toProtocol
      (jucCRSSim F d m) C (jucCRSReadCRSEnv m k) κ
    OracleComp.IsQueryBounded (jucCRSReadCRSEnv m k κ z) k ∧
      (∀ f ≤ 4 * k, (run SR z f).eval none = 1) ∧
      (run SR z (ucPullBridgeFuel k 1)).eval = PMF.pure (some true) ∧
      (∀ f ≤ 2 * k, (run SI z f).eval none = 1) ∧
      (run SI z (ucPullBridgeFuel k 0)).eval = PMF.pure (some true) ∧
      (1 ≤ k → Game.advantage (TypedPush.exec SR z (4 * k)).eval
        (TypedPush.exec SI z (4 * k)).eval = 1) := by
  intro SR SI
  have hQ : ∀ r, OracleComp.IsQueryBounded (jucCRSReadCRSEnv m r κ z) r := fun r => by
    induction r with
    | zero => exact .pure true 0
    | succ _ ih => exact ((OracleComp.IsCostBounded.query _).bind fun _ => ih).mono (by omega)
  obtain ⟨hR0, hR1⟩ := eval_run_readCRS_of_round (jucCRSProtocol F d m)
    (dummyAdversary 2 (JucCRSRoutedQ m) JucCRSRoutedR) C k κ z 3 fun ⟨⟩ sP rem ts _ ho hh ht => by
      have hP : (SR.comp .proto).handle ⟨.netQuery, .inr (.inr (.inr ()))⟩ sP =
          pure (.emit .netReply (.inr (.inr (.inr sP.2))), sP) := by
        simp only [SR, ucTypedPushSystem, execSystem, ucProtoComp, corruptRouter_handle_inr_inr,
          jucCRSProtocol, compose, Machine.comp, hybridWrap, fcrs, IdealFunctionality.toProtocol,
          StateT.run]
        rfl
      exact ⟨_, .inr (.inr (.inr sP.2)), PUnit.unit, by simp [ho], by simp [hh], rfl,
        (runFrom_adv_pure SR (rem + 2) ho ht hh rfl).trans <|
          (runFrom_proto_pure SR (rem + 1) (by simp [ho]) rfl (by simp [hh]) hP).trans <|
            runFrom_adv_pure SR rem (by simp [ho]) rfl (by simp [hh]) rfl⟩
  obtain ⟨hI0, hI1⟩ := eval_run_readCRS_of_round (fcom.multiSession (Fin m)).toProtocol
    (jucCRSSim F d m) C k κ z 1 fun sA _ rem _ _ ho hh ht =>
      let san := sanitizeJucCRSSimState (m := m) (F.elemLenBound (d κ)) (F.order (d κ))
      ⟨_, .inr (.inr (.inr { h := (san sA).wh, u := (san sA).wu, v := (san sA).wv })),
        san (san sA), by simp [ho], by simp [hh], rfl, runFrom_adv_pure SI rem ho ht hh rfl⟩
  have hI1' : (run SI z (2 * k + 1)).eval = PMF.pure (some true) := hI1
  have hf1 : ucPullBridgeFuel k 1 = 4 * k + 1 := show 2 * k * 2 + 1 = 4 * k + 1 by omega
  have hf0 : ucPullBridgeFuel k 0 = 2 * k + 1 := show 2 * k * 1 + 1 = 2 * k + 1 by omega
  exact ⟨hQ k, fun _ hf => eval_run_none_eq_one_of_le SR z hf hR0, hf1 ▸ hR1,
    fun _ hf => eval_run_none_eq_one_of_le SI z hf hI0, hf0 ▸ hI1', fun _ =>
      advantage_of_none_and_true SR SI z (4 * k) hR0
        ((eval_run_eq_of_none_eq_zero SI z (by simp [hI1']) (by omega)).trans hI1')⟩

private theorem eval_run_deliverCommit_ideal_six (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {m : ℕ} (j : Fin m) (κ : ℕ) (z : List Bool) :
    (run (ucTypedPushSystem (fcom.multiSession (Fin m)).toProtocol
      (jucCRSSim F d m) {0} (jucCRSDeliverCommitEnv j) κ) z 6).eval = PMF.pure none := by
  let S := ucTypedPushSystem (fcom.multiSession (Fin m)).toProtocol
    (jucCRSSim F d m) {0} (jucCRSDeliverCommitEnv j) κ
  refine eval_run_uc_of_const _ _ {0} _ κ z 6 none fun sA hsA sP hsP => ?_
  have h0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
  have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  have hslot : (sA.slots j).recState = .waiting := by
    supp_cases hsA [jucCRSSim, jucCRSSimWith, h0, ↓reduceIte]
    rfl
  supp_cases hsP [IdealFunctionality.toProtocol, IdealFunctionality.multiSession]
  let c0 : CRSCommitMsg := { c₁ := [], c₂ := [] }
  let san := sanitizeJucCRSSimState (m := m) (F.elemLenBound (d κ)) (F.order (d κ))
  let st := san sA
  have hrec : (st.slots j).recState = .waiting := by
    simp [st, san, sanitizeJucCRSSimState, sanitizeJucCRSSimSlot, hslot]
  let ext := dualModeExtract F (d κ) st.x st.wDelta c0
  let sl' := { (st.slots j) with recState := .committed (some c0), extracted := ext }
  let sA' := san { st with slots := Function.update st.slots j sl' }
  let k1 : JucIdealNetR → ProbOracleComp (netSpec (JucIdealNetQ m) JucIdealNetR)
      (JucCRSRoutedR × JucCRSSimState m) := fun _ =>
    queryNet (.inr ⟨j, .deliverCommit⟩) >>= fun _ => pure (.inr (.inl .ack), sA')
  have hadv1 : (S.comp .adv).handle ⟨.advQuery, .inr (.inl ⟨j, .deliverCommit c0⟩)⟩ (.idle sA) =
      pure (.emit .netQuery (.inl (0, ⟨j, .commit (ext.getD false)⟩)), .waiting k1) := by
    have hv : decide (c0.c₁.length ≤ F.elemLenBound (d κ) ∧
        c0.c₂.length ≤ F.elemLenBound (d κ)) = true := by simp [c0]
    simp only [S, ucTypedPushSystem, execSystem, ucAdvComp, jucCRSSim, jucCRSSimWith, StateT.run,
      h1, h0, ↓reduceIte, hrec, hv, st, san, ext, sl', sA', k1]
    rfl
  let cs1 := ((ValComState.idle : CommitmentState).stepInput 0 0 (.commit (ext.getD false))).2
  let fSt1 : MultiSessionState 2 _ _ := ⟨κ, {0}, Function.update (fun _ => none) j (some cs1)⟩
  let fSt2 : MultiSessionState 2 (Fin m) CommitmentState :=
    ⟨κ, {0}, Function.update fSt1.sessions j (some (cs1.stepBackdoor .deliverCommit).2)⟩
  have hp1 : (S.comp .proto).handle ⟨.netQuery, .inl (0, ⟨j, .commit (ext.getD false)⟩)⟩
      ⟨κ, {0}, fun _ => none⟩ = pure (.emit .netReply (.inl none), fSt1) := by
    simp only [S, ucTypedPushSystem, execSystem, ucProtoComp,
      corruptRouter_handle_inr_inl_of_mem _ _ h0, IdealFunctionality.toProtocol,
      IdealFunctionality.multiSession, lazySessionStep, fcom, fcomVal, StateT.run, fSt1, cs1]
    rfl
  have hp2 : (S.comp .proto).handle ⟨.netQuery, .inr ⟨j, .deliverCommit⟩⟩ fSt1 =
      pure (.emit .netReply (.inr none), fSt2) := by
    have hstep : ((fcom.multiSession (Fin m)).toProtocol κ {0}).handle
        (.inr ⟨j, .deliverCommit⟩) fSt1 = pure (none, fSt2) := by
      simp only [IdealFunctionality.toProtocol, IdealFunctionality.multiSession, lazySessionStep,
        fcom, fcomVal, StateT.run, fSt1, fSt2, Function.update_self]
      rfl
    have hrun : ((corruptRouter {0} ((fcom.multiSession (Fin m)).toProtocol κ {0})).handle
        (.inr (.inr ⟨j, .deliverCommit⟩))).run fSt1 = pure (Sum.inr none, fSt2) :=
      show (((fcom.multiSession (Fin m)).toProtocol κ {0}).handle (.inr ⟨j, .deliverCommit⟩) fSt1
        >>= fun p => pure ((Sum.inr p.1 : JucIdealNetR), p.2)) = _ by
        rw [hstep]
        rfl
    simp only [S, ucTypedPushSystem, execSystem, ucProtoComp, hrun]
    rfl
  exact ⟨_, _, (runFrom_succ_env_of_pure S 5 (ts := SchedulerState.initial z)
      (st := mkUC S none (.idle sA) ⟨κ, {0}, fun _ => none⟩) rfl rfl rfl).trans <|
    (runFrom_adv_pure S 4 rfl rfl rfl hadv1).trans <|
    (runFrom_proto_pure S 3 rfl rfl rfl hp1).trans <|
    (runFrom_adv_pure S 2 rfl rfl rfl rfl).trans <|
    (runFrom_proto_pure S 1 rfl rfl rfl hp2).trans <|
    (runFrom_adv_pure S 0 rfl rfl rfl rfl).trans (runFrom_zero S _ _), rfl⟩

/-- **Exact ideal fuel sharpness (`ucPullBridgeFuel 1 2 = 7`) and simulator-budget tightness:** for
`j : Fin m` at `C = {0}` on `jucCRSDeliverCommitEnv j`, ideal times out for `f ≤ 6` and returns
`some true` at `7`, real returns `some true` at `5`, `fuel = 6` gives advantage `1`, and
`jucCRSSim F d m κ {0}` is not `1`-external-query-bounded. -/
theorem jucCRS_typedPush_deliverCommit_fuel_sharpness (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {m : ℕ} (j : Fin m) (κ : ℕ) (z : List Bool) :
    let SR := ucTypedPushSystem (jucCRSProtocol F d m)
      (dummyAdversary 2 (JucCRSRoutedQ m) JucCRSRoutedR) {0} (jucCRSDeliverCommitEnv j) κ
    let SI := ucTypedPushSystem (fcom.multiSession (Fin m)).toProtocol
      (jucCRSSim F d m) {0} (jucCRSDeliverCommitEnv j) κ
    OracleComp.IsQueryBounded (jucCRSDeliverCommitEnv j κ z) 1 ∧
      (∀ f ≤ 6, (run SI z f).eval none = 1) ∧
      (run SI z (ucPullBridgeFuel 1 2)).eval = PMF.pure (some true) ∧
      (run SR z (ucPullBridgeFuel 1 1)).eval = PMF.pure (some true) ∧
      Game.advantage (TypedPush.exec SR z 6).eval (TypedPush.exec SI z 6).eval = 1 ∧
      ¬ (jucCRSSim F d m κ {0}).IsExtQueryBounded 1 := by
  intro SR SI
  have hQ : OracleComp.IsQueryBounded (jucCRSDeliverCommitEnv j κ z) 1 :=
    (OracleComp.IsCostBounded.query _).bind fun _ => .pure true 0
  have hZext : ProbOracleComp.IsQueryBounded _ 1 := hQ.of_le fun q => by cases q <;> simp
  have hdone {NQ NR : Type}
      (π : Protocol 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput NQ NR)
      (A : ExecAdversary 2 (SubSessionInput (Fin m) CommitmentInput) CommitmentOutput
        NQ NR (JucCRSRoutedQ m) JucCRSRoutedR) {tA : ℕ} (hA : (A κ {0}).IsExtQueryBounded tA) :
      (run (ucTypedPushSystem π A {0} (jucCRSDeliverCommitEnv j) κ) z
        (ucPullBridgeFuel 1 tA)).eval = PMF.pure (some true) := by
    rw [eval_run_ucTypedPushSystem π A {0} _ κ z hZext hA (fuel := ucPullBridgeFuel 1 tA) le_rfl]
    simp only [exec, jucCRSDeliverCommitEnv, SSP.eval_run_eq_runWith, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map,
      PMF.bind_const]
  have hI6 := eval_run_deliverCommit_ideal_six F d j κ z
  have hI7 := hdone (fcom.multiSession (Fin m)).toProtocol (jucCRSSim F d m)
    (jucCRSSim_isExtQueryBounded F d m κ {0})
  have hR5 := hdone (jucCRSProtocol F d m) (dummyAdversary 2 _ _) (dummy_isExtQueryBounded κ {0})
  have hR6 := (eval_run_eq_of_none_eq_zero SR z (by simp [SR, hR5])
    (by decide : ucPullBridgeFuel 1 1 ≤ 6)).trans hR5
  refine ⟨hQ, fun _ hf => eval_run_none_eq_one_of_le SI z hf hI6, hI7, hR5,
    Game.advantage_comm _ _ ▸ advantage_of_none_and_true SI SR z 6 hI6 hR6, fun h1 => ?_⟩
  have hz := eval_run_ucTypedPushSystem_none_eq_zero (fcom.multiSession (Fin m)).toProtocol
    (jucCRSSim F d m) {0} (jucCRSDeliverCommitEnv j) κ z hZext h1 (fuel := 6) (by decide)
  simp [hI6] at hz

end Sharpness

end

/-! ### Closed inline non-vacuity and boundary witnesses -/

private noncomputable def demoSchnorr23 : SchnorrGroup.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private noncomputable def demoD23 : ℕ → schnorrGroups.Desc := fun _ => demoSchnorr23

private abbrev DemoEnv (m : ℕ) := Environment 2 (SubSessionInput (Fin m) CommitmentInput)
  CommitmentOutput (JucCRSRoutedQ m) JucCRSRoutedR

private noncomputable abbrev demoReal (m : ℕ) (C : Finset (Fin 2)) (Z : DemoEnv m) (κ : ℕ) :=
  ucTypedPushSystem (jucCRSProtocol schnorrGroups demoD23 m)
    (dummyAdversary 2 (JucCRSRoutedQ m) JucCRSRoutedR) C Z κ

private noncomputable abbrev demoIdeal (m : ℕ) (C : Finset (Fin 2)) (Z : DemoEnv m) (κ : ℕ) :=
  ucTypedPushSystem (fcom.multiSession (Fin m)).toProtocol (jucCRSSim schnorrGroups demoD23 m) C Z κ

-- Witness 1: honest-run completion and sampling budgets on `demoSchnorr23` (`m = 2` and `m = 0`).
private example :
    (run (demoReal 2 ∅ (honestJucCRSEnv 2 ![false, true]) 1) [] 65).eval = PMF.pure (some true) ∧
      (run (demoReal 2 ∅ (honestJucCRSEnv 2 ![false, true]) 1) [] 65).IsQueryBounded 1056 ∧
      (run (demoIdeal 2 ∅ (honestJucCRSEnv 2 ![false, true]) 1) [] 97).eval none = 0 ∧
      (run (demoIdeal 2 ∅ (honestJucCRSEnv 2 ![false, true]) 1) [] 97).IsQueryBounded 1666 ∧
      (run (demoReal 0 ∅ (honestJucCRSEnv 0 Fin.elim0) 1) [] 1).eval = PMF.pure (some true) := by
  dsimp only [demoReal, demoIdeal]
  have hZ := honestJucCRSEnv_isQueryBounded 2 ![false, true] 1 []
  have hZext : ProbOracleComp.IsQueryBounded _ 16 := hZ.of_le fun q => by cases q <;> simp
  have hlen : (encNat (schnorrGroups.order (demoD23 1))).length = 4 :=
    show (encNat 11).length = 4 by decide
  have hR := isQueryBounded_run_jucCRS_typedPush schnorrGroups demoD23 2
    (dummyAdversary 2 (JucCRSRoutedQ 2) JucCRSRoutedR) ∅ (honestJucCRSEnv 2 ![false, true])
    (Machine.isBounded_id _) hZ 65
  have hI := isQueryBounded_run_fcomMultiSession_jucCRSSim_typedPush schnorrGroups demoD23 2 ∅
    (honestJucCRSEnv 2 ![false, true]) hZ 97
  dsimp only at hR
  rw [hlen] at hR
  rw [jucCRSSimBound, hlen] at hI
  exact ⟨eval_run_jucCRS_honestEnv_typedPush schnorrGroups demoD23 2 ![false, true] 1 []
      (by simp [ucPullBridgeFuel]), hR.mono (by decide),
    eval_run_fcomMultiSession_jucCRSSim_typedPush_none_eq_zero schnorrGroups demoD23 2 ∅
      (honestJucCRSEnv 2 ![false, true]) 1 [] hZext (by simp [ucPullBridgeFuel]),
    hI.mono (by decide), eval_run_jucCRS_honestEnv_typedPush schnorrGroups demoD23 0 Fin.elim0 1 []
      (by simp [ucPullBridgeFuel])⟩

-- Witness 2: corrupt-both equality (with `pushMultiSession`), `< 1/4` bound, `> 3/4` separation.
private example :
    (TypedPush.exec (demoReal 2 {0, 1} (jucCRSReadCRSEnv 2 1) 4) [] 5).eval =
      (TypedPush.exec (execSystem
        (ucUntagJointProto (pushMultiSession (Fin 2) (ucProtoComp fcom.toProtocol 4 {0, 1})))
        (ucAdvComp (jucCRSSim schnorrGroups demoD23 2) 4 {0, 1})
        (ucEnvComp (jucCRSReadCRSEnv 2 1) 4)) [] 3).eval ∧
      Game.advantage (TypedPush.exec (demoReal 2 {0} (jucCRSReadCRSEnv 2 1) 4) [] 5).eval
        (TypedPush.exec (demoIdeal 2 {0} (jucCRSReadCRSEnv 2 1) 4) [] 7).eval < (1 / 4 : ℝ≥0) ∧
      ∃ Z, ucWithinCalls 4 1 ⟨(∅ : Finset (Fin 2)), Z, []⟩ ∧
        (3 / 4 : ℝ≥0) < Game.advantage (TypedPush.exec (demoReal 2 ∅ Z 4) [] 5).eval
          (TypedPush.exec (demoIdeal 2 ∅ Z 4) [] 7).eval := by
  dsimp only [demoReal, demoIdeal]
  have hQ : ProbOracleComp.IsQueryBounded (jucCRSReadCRSEnv 2 1 4 []) 1 :=
    (jucCRS_typedPush_readCRS_fuel_sharpness schnorrGroups demoD23 2 1 {0, 1} 4 []).1.of_le
      fun q => by cases q <;> simp
  have herr : (schnorrGroups.order (demoD23 4) : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ 4 < 1 / 4 :=
    show (11 : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ 4 < 1 / 4 by norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [eval_exec_jucCRS_corruptBoth_dummy_typedPush_eq schnorrGroups demoD23 2
      (jucCRSReadCRSEnv 2 1) (by decide) (by decide) 4 [] hQ (by simp [ucPullBridgeFuel])
      (fuelI := 3) (by simp [ucPullBridgeFuel]), eval_exec, eval_exec,
      eval_run_execSystem_ucUntagJointProto_pushMultiSession]
    rfl
  · have hb := jucCRS_corruptCommitter_typedPush_indistinguishableWithin schnorrGroups demoD23 2
      (Within := fun κ (_ : Unit) t => ProbOracleComp.IsQueryBounded (t.env κ t.aux) 1)
      (bZ := fun _ _ => 1) (fuelR := fun _ _ => 5) (fuelI := fun _ _ => 7) (fun _ _ _ h => h)
      (fun _ _ _ _ => by simp [ucPullBridgeFuel]) (fun _ _ _ _ => by simp [ucPullBridgeFuel])
      4 () ⟨{0}, jucCRSReadCRSEnv 2 1, []⟩ ⟨by decide, hQ⟩
    dsimp only [ucTypedPushGame, typedPushGame] at hb
    exact lt_of_le_of_lt hb herr
  · obtain ⟨Z, hZ⟩ := jucCRS_honestCommitter_typedPush_advantage_ge schnorrGroups demoD23 2
      (C := ∅) (by decide)
    have hge := (hZ 4 []).2 (fuelR := 5) (fuelI := 7) (by decide) (by decide)
    refine ⟨Z, (hZ 4 []).1, ?_⟩
    rw [← NNReal.coe_lt_coe] at herr ⊢
    rw [← NNReal.coe_le_coe] at hge
    push_cast at herr hge ⊢
    linarith

-- Witness 3: truncation separations (`fuel = 8`, `fuel = 6`) and `¬ IsExtQueryBounded 1`.
private example :
    Game.advantage (TypedPush.exec (demoReal 2 {0, 1} (jucCRSReadCRSEnv 2 2) 4) [] 8).eval
        (TypedPush.exec (demoIdeal 2 {0, 1} (jucCRSReadCRSEnv 2 2) 4) [] 8).eval = 1 ∧
      Game.advantage
        (TypedPush.exec (demoReal 2 {0} (jucCRSDeliverCommitEnv (0 : Fin 2)) 4) [] 6).eval
        (TypedPush.exec (demoIdeal 2 {0} (jucCRSDeliverCommitEnv (0 : Fin 2)) 4) [] 6).eval = 1 ∧
      ¬ (jucCRSSim schnorrGroups demoD23 2 4 {0}).IsExtQueryBounded 1 := by
  dsimp only [demoReal, demoIdeal]
  have hR := jucCRS_typedPush_readCRS_fuel_sharpness schnorrGroups demoD23 2 2 {0, 1} 4 []
  have hD := jucCRS_typedPush_deliverCommit_fuel_sharpness schnorrGroups demoD23 (0 : Fin 2) 4 []
  dsimp only at hR hD
  obtain ⟨_, _, _, _, _, hsep2⟩ := hR
  obtain ⟨_, _, _, _, hsepD, hnot1⟩ := hD
  have h8 := hsep2 (by decide)
  rw [show (4 * 2 : ℕ) = 8 from rfl] at h8
  exact ⟨h8, hsepD, hnot1⟩

-- Witness 4: `jucCRSExecCutSource` admission and DDH-free ideal `IsPPT encBool` (no DDH assumed).
private example :
    (jucCRSExecCutSource 2 (jucCRSRealNetPort 2)).Tests (fcomMultiPartyPort 2)
        (jucCRSRealNetPort 2) (dummyAdversary 2 (JucCRSRoutedQ 2) JucCRSRoutedR) ∅
        (jucCRSReadCRSEnv 2 1) ∧
      IsPPT encBool (fun κ z => TypedPush.exec (demoIdeal 2 ∅ (jucCRSReadCRSEnv 2 1) κ) z 7) := by
  dsimp only [demoIdeal]
  have hd23 : ComputableInPolyTime demoD23 encUnary schnorrGroups.encDesc := .const demoSchnorr23
  let iface := WordInterface.exec (fcomMultiPartyPort 2) (jucCRSRealNetPort 2)
  let q : (Fin 2 × SubSessionInput (Fin 2) CommitmentInput) ⊕ JucCRSRoutedQ 2 :=
    .inr (.inr (.inr (.inr ())))
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
  have hZ1ppt : (jucCRSReadCRSEnv 2 1).IsPPT (fcomMultiPartyPort 2) (jucCRSRealNetPort 2) := by
    have hq := iface.isOraclePPTOn_lowerWith_query (input := encEnvParam)
      (query := fun _ : EnvParam => q) (limit := EnvParam.replyBound) (.const _) (.const _) hlim
    exact ((IsOraclePPTOn.iff_encoded.mpr hq).map (.const true)).congr fun _ _ _ _ => by
      simp only [jucCRSReadCRSEnv, ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure,
        map_eq_bind_pure_comp]
      rfl
  have hZ1cost : ∀ κ z, OracleComp.IsCostBounded iface.requestCost (jucCRSReadCRSEnv 2 1 κ z)
      ((iface.request q).length + 1) := fun _ _ =>
    ((OracleComp.IsCostBounded.query (cost := iface.requestCost) (Sum.inr q)).bind
      fun _ => .pure true 0).mono (Nat.add_zero _).le
  have hZ1q : ∀ κ z, ProbOracleComp.IsQueryBounded (jucCRSReadCRSEnv 2 1 κ z) 1 := fun _ _ =>
    (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) (fun _ => 1)) (Sum.inr q)).bind
      fun _ => .pure true 0
  exact ⟨⟨hZ1ppt, fun _ => (iface.request q).length + 1, .const _, hZ1cost⟩,
    isPPT_ideal_exec_jucCRS_typedPush_dummy schnorrGroups 2 hd23 ∅ (jucCRSReadCRSEnv 2 1)
      (bZ := fun _ _ => 1) (fuel := fun _ _ => 7) hZ1ppt hZ1q (fun _ _ => by decide)⟩

end Cslib.Crypto.Protocols.UC.JointStateCRS
