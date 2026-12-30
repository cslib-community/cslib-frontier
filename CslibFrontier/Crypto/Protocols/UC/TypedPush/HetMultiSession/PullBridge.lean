/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSessionExecCut
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.HetMultiSession.Defs
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind

/-!
# Pull-to-Push Adapters and `HetMultiSessionExecCut` Bridges for `UC.TypedPush`

Connects the fixed-arity (`Fin m`, including `m = 0`) heterogeneous push primitives in
`CslibFrontier/Crypto/Protocols/UC/TypedPush/HetMultiSession/Defs.lean` to `UC.HetMultiSession`,
`UC.PPT.HetMultiSession`, and `UC.PPT.HetMultiSessionExecCut` via `UC.TypedPush.PullBridge` and
`UC.TypedPush.Concrete`. Native-push equivalences and composition live in
`CslibFrontier/Crypto/Protocols/UC/TypedPush/HetMultiSession.lean`.

## Model boundary

Independent library-original bridges (motivated by [Canetti2020], §6.1–§6.3, and [BrzuskaDFKK2018]);
they do **not** prove Canetti's PPT ITM UC theorem (Theorem 22) and claim no ITM UC equivalence.
The `ExecCut` bridges inherit the fixed-`n`, fixed-`Fin m`, static-corruption, uniform strict-PPT
word-port model (`UC.Computational.Close` uses uniform strict-PPT aux samplers, not non-uniform
advice; `hetComposeExecCutSource` retains `AdversaryRequestCostBounded` and `Profile.execCut` lifts
assume global `Machine.IsReplyBounded`, dropped in `composeHetFamily_cost_typedPush_close`),
quantifying strictly over embedded pull wrappers (`ucProtoComp`, `ucAdvComp`, `ucEnvComp`,
`ucHetEnvComp`) with explicit external-query and fuel bounds. Linear scheduler fuel alone does not
enforce `ProtocolCap` (see `eval_run_ucTypedPushSystem_hetSlot0Echo_fuel_sharp` and the witness).

## Main definitions

* `ucHetProtoSig`, `ucHetSessionRouterComp`: two-channel sig and `UC.hetSessionRouter` wrapper.
* `UCHetEnvCont`, `ucHetEnvAction`, `ucHetEnvComp`: push `EnvComponent` for `UC.hetSessionSpec`.

## Main results

* `isExtQueryBounded_hetMultiHybridSim`, `isExtQueryBounded_singleSlotSim`: tight `max 1 (sup tS)`
  and `max 1 tS₀` per-activation external-query bounds (no `m` factor, private coins uncharged).
* `ucTypedPushGame_composeHetFamily_indistinguishableWithin`,
  `composeHetFamily_execCut_typedPush_runtime`, `composeHetFamily_execCut_typedPush_close`,
  `composeHetFamily_cost_typedPush_close`, `isPPT_exec_ucTypedPushSystem_composeHetFamily`,
  `composeHetFamily_singleSlot_execCut_typedPush_close`: concrete and `ExecCut` pull-to-push lifts.
* `eval_handle_pushHetMultiSession_ucProtoComp_refused`,
  `eval_run_ucTypedPushSystem_hetSlot0Echo_fuel_sharp`: refused-query lazy-touch vs. eager laws and
  exact `ucPullBridgeFuel (κ + 1) 1 = 4 * κ + 5` sharpness on `UC.hetSlot0EchoEnv`.

## Interface lemmas

* `eval_run_pushHetMultiSessionEager_ucHetEnvComp`: eager `ucHetEnvComp` bridge at `2 * b + 1`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §6.1–§6.3 (motivation only).
* [C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok, M. Kohlweiss, *State Separation for
  Code-Based Game-Playing Proofs*][BrzuskaDFKK2018] (motivation only).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto
open Cslib.Probability
open _root_.Turing.MultiTapeTM
open scoped NNReal

/-! ### Section 1: Pull-interface adapters and eager `ucHetEnvComp` step -/

/-- Two-channel shared protocol signature for `m` corruption-routed heterogeneous UC protocols. -/
abbrev ucHetProtoSig {m : ℕ} (n : ℕ) (SubIn SubOut NQ NR : Fin m → Type) : PortSig :=
  hetProtoPortSig (fun j => Fin n × SubIn j) (fun j => Option (SubOut j))
    (fun j => UC.RoutedNetQ n (SubIn j) (NQ j)) (fun j => UC.RoutedNetR (SubOut j) (NR j))

/-- Direct push wrapper around `UC.hetSessionRouter`, preserving session tags on all replies
(including `UC.corruptRouter`-refused queries). -/
@[expose] def ucHetSessionRouterComp {m n : ℕ} {SubIn SubOut NQ NR : Fin m → Type}
    (σ : (j : Fin m) → UC.Protocol n (SubIn j) (SubOut j) (NQ j) (NR j))
    (κ : ℕ) (C : Finset (Fin n)) : PushComponent (ucHetProtoSig n SubIn SubOut NQ NR) where
  State := (j : Fin m) → (σ j κ C).State
  init := (UC.hetSessionRouter C fun j => σ j κ C).init
  handle inp s := match inp with
    | ⟨.partyQuery, ⟨j, px⟩⟩ => do
      let y ← Machine.closeProgram
        (((UC.hetSessionRouter C fun i => σ i κ C).handle ⟨j, .inl px⟩).run s)
      return (.emit .partyReply ⟨j, y.1⟩, y.2)
    | ⟨.netQuery, ⟨j, rq⟩⟩ => do
      let y ← Machine.closeProgram
        (((UC.hetSessionRouter C fun i => σ i κ C).handle ⟨j, .inr rq⟩).run s)
      return (.emit .netReply ⟨j, y.1⟩, y.2)

/-- Saved continuation of a pull-model `UC.hetSessionSpec` distinguisher in `ucHetEnvComp`. -/
abbrev UCHetEnvCont {m : ℕ} (n : ℕ) (SubIn SubOut NQ NR : Fin m → Type) : Type :=
  let spec := UC.hetSessionSpec n SubIn SubOut
    (fun j => UC.RoutedNetQ n (SubIn j) (NQ j)) (fun j => UC.RoutedNetR (SubOut j) (NR j))
  (q : (j : Fin m) × ((Fin n × SubIn j) ⊕ UC.RoutedNetQ n (SubIn j) (NQ j))) ×
    (spec q → ProbOracleComp spec Bool)

/-- Convert one `UC.CompStep` over `UC.hetSessionSpec` into an `EnvOutcome` and continuation. -/
@[expose] def ucHetEnvAction {m n : ℕ} {SubIn SubOut NQ NR : Fin m → Type} :
    UC.CompStep (UC.hetSessionSpec n SubIn SubOut
      (fun j => UC.RoutedNetQ n (SubIn j) (NQ j))
      (fun j => UC.RoutedNetR (SubOut j) (NR j))) Bool →
      EnvOutcome (hetMultiPortSig fun j => ucProtoSig n (SubIn j) (SubOut j) (NQ j) (NR j)).dual ×
        Option (UCHetEnvCont n SubIn SubOut NQ NR)
  | .done b => (.decide b, none)
  | .wait ⟨j, .inl px⟩ cont => (.emit ⟨j, .partyQuery⟩ px, some ⟨⟨j, .inl px⟩, cont⟩)
  | .wait ⟨j, .inr rq⟩ cont => (.emit ⟨j, .netQuery⟩ rq, some ⟨⟨j, .inr rq⟩, cont⟩)

/-- Push `EnvComponent` embedding a pull-model distinguisher over `UC.hetSessionSpec`; unmatched
or off-session deliveries decide `false`. -/
@[expose] def ucHetEnvComp {m n : ℕ} {SubIn SubOut NQ NR : Fin m → Type}
    (prog : List Bool → ProbOracleComp (UC.hetSessionSpec n SubIn SubOut
      (fun j => UC.RoutedNetQ n (SubIn j) (NQ j))
      (fun j => UC.RoutedNetR (SubOut j) (NR j))) Bool) :
    EnvComponent
      (hetMultiPortSig fun j => ucProtoSig n (SubIn j) (SubOut j) (NQ j) (NR j)).dual where
  State := Option (UCHetEnvCont n SubIn SubOut NQ NR)
  init := pure none
  handle d st := match d, st with
    | .start z, _ => ucHetEnvAction <$> UC.advance (prog z)
    | .deliver ⟨⟨j, .partyReply⟩, o⟩, some ⟨⟨j', .inl _⟩, cont⟩ =>
      if h : j = j' then ucHetEnvAction <$> UC.advance (cont (h ▸ o))
      else pure (.decide false, st)
    | .deliver ⟨⟨j, .netReply⟩, r⟩, some ⟨⟨j', .inr _⟩, cont⟩ =>
      if h : j = j' then ucHetEnvAction <$> UC.advance (cont (h ▸ r))
      else pure (.decide false, st)
    | _, _ => pure (.decide false, st)

private theorem eval_initSystem_single_close {sig : PortSig} (C : PushComponent sig)
    (Z : EnvComponent sig.dual) (e₀ : Z.State) (hZ : Z.init = pure e₀) :
    (initSystem ((singleSubSystem C).close Z)).eval = C.init.eval.map fun s => ⟨e₀, fun _ => s⟩ :=
  (eval_initSystem _).trans ((congrArg (PMF.bind · _)
    ((congrArg ProbComp.eval hZ).trans (ProbComp.eval_pure e₀))).trans
      ((PMF.pure_bind _ _).trans (Eq.trans (by
          rw [← PMF.bind_pure_comp, SubSystem.initState, ProbComp.eval_bind, PMF.map_bind]
          refine congrArg _ (funext fun _ => ?_)
          rw [ProbComp.eval_pure, PMF.pure_map]
          rfl)
        ((congrArg (PMF.map fun sc => (⟨e₀, sc.node⟩ : SystemState ((singleSubSystem C).close Z)))
          (eval_initState_singleSubSystem C)).trans (PMF.map_comp ..)))))

/-- Eager pull-to-push equivalence for `ucHetEnvComp` against `UC.hetSessionRouter` at
`2 * b + 1 ≤ fuel`. -/
theorem eval_run_pushHetMultiSessionEager_ucHetEnvComp {m n : ℕ}
    {SubIn SubOut NQ NR : Fin m → Type}
    (σ : (j : Fin m) → UC.Protocol n (SubIn j) (SubOut j) (NQ j) (NR j))
    (κ : ℕ) (C : Finset (Fin n))
    (prog : List Bool → ProbOracleComp (UC.hetSessionSpec n SubIn SubOut
      (fun j => UC.RoutedNetQ n (SubIn j) (NQ j))
      (fun j => UC.RoutedNetR (SubOut j) (NR j))) Bool)
    (z : List Bool) {b fuel : ℕ} (hb : ProbOracleComp.IsQueryBounded (prog z) b)
    (hfuel : 2 * b + 1 ≤ fuel) :
    (run ((singleSubSystem (pushHetMultiSessionEager fun j => ucProtoComp (σ j) κ C)).close
        (ucHetEnvComp prog)) z fuel).eval =
      ((UC.hetSessionRouter C fun j => σ j κ C).run (prog z)).eval.map some := by
  let E := pushHetMultiSessionEager fun j => ucProtoComp (σ j) κ C
  let S := (singleSubSystem E).close (ucHetEnvComp prog)
  let R := UC.hetSessionRouter C fun j => σ j κ C
  let out : ProbComp (SysCfg S) → ProbComp (Option Bool) := Functor.map (·.1.output)
  have hstep (p : ProbOracleComp _ Bool) : ∀ {q f : ℕ}, ProbOracleComp.IsQueryBounded p q →
      2 * q ≤ f → ∀ (ts : SchedulerState _ _) (sl : (j : Fin m) → (σ j κ C).State),
      ts.output = none → ts.halted = ∅ → out ((ucHetEnvAction <$> UC.advance p) >>= fun x =>
        runFrom S f (ts.stepEnv S.wiring x.1) ⟨x.2, fun _ => ⟨sl, ∅⟩⟩) =
      (some ∘ Prod.fst) <$> Machine.closeProgram (R.runFrom p sl) := by
    induction p using OracleComp.induction with
    | pure _ =>
      intro _ f _ _ ts sl _ _
      simp only [UC.advance_pure, map_pure, pure_bind, ucHetEnvAction]
      exact congrArg out (runFrom_of_output_isSome S f (ts := ts.stepEnv _ (.decide _)) rfl _)
    | query_bind u cont ih =>
      intro q f hq hf ts sl ho hh
      obtain ⟨hle, hk⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hq
      rcases u with k | ⟨j, sq⟩
      · have hms : R.runFrom (PFunctor.FreeM.bind (OracleComp.query (Sum.inl k)) cont) sl =
            ProbOracleComp.sample (ProbComp.unifFin k) >>= fun a => R.runFrom (cont a) sl :=
          UC.machine_runFrom_sample R k cont sl
        rw [UC.advance_sample, map_bind (f := ucHetEnvAction), bind_assoc, hms,
          Machine.closeProgram_bind, Machine.closeProgram_sample, map_bind]
        exact (map_bind ..).trans (bind_congr fun a => ih a (hk a) hf ts sl ho hh)
      · simp only [Sum.elim_inr] at hle hk
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 + 1 := ⟨f - 2, by omega⟩
        have hqR : R.runFrom (OracleComp.query (Sum.inr ⟨j, sq⟩)) sl =
            (R.handle ⟨j, sq⟩).run sl := Machine.runFrom_query R ⟨j, sq⟩ sl
        rw [UC.advance_query, map_pure, pure_bind, PFunctor.FreeM.bind_eq_bind,
          Machine.runFrom_bind R _ cont sl, hqR, Machine.closeProgram_bind, map_bind]
        refine Eq.trans ?_ ((congrArg (· >>= _) (Machine.closeProgram_map
          (fun x => (x.1, Function.update sl j x.2))
          (((UC.corruptRouter C (σ j κ C)).handle sq).run (sl j)))).trans (bind_map_left ..)).symm
        rcases sq with ⟨i, x⟩ | rq <;>
          refine (congrArg out (runFrom_succ_node S (f' + 1) (ts := ts.stepEnv S.wiring (.emit _ _))
            ho rfl (show () ∉ ts.halted by simp [hh]) _)).trans ?_ <;>
          refine (congrArg (fun c => out (c >>= _)) (ite_eq_right
            (t := pure (.yield, ⟨sl, ∅⟩)) (Finset.notMem_empty j))).trans ?_ <;>
          refine (map_bind ..).trans ((bind_assoc ..).trans ((bind_assoc ..).trans
            (bind_congr fun y => (pure_bind _ _).trans ((pure_bind _ _).trans ?_)))) <;>
          refine (congrArg (fun n => out (runFrom S (f' + 1) _ ⟨_, n⟩)) (funext (g := fun _ =>
            ⟨Function.update sl j y.2, ∅⟩) fun ⟨⟩ => Function.update_self () _ _)
            ).trans ((congrArg out (runFrom_succ_env S f' (ts := (ts.stepEnv S.wiring
              (.emit _ _)).stepNode S.wiring () (.emit _ _)) ho rfl _)).trans ?_) <;>
          refine (congrArg (fun c => out (c >>= _)) (dite_eq_left (rfl : j = j))).trans
            (ih y.1 (hk y.1) (f := f') (by omega) ((ts.stepEnv S.wiring (.emit _ _)).stepNode
              S.wiring () (.emit _ _)) (Function.update sl j y.2) ho hh)
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
  have hE : E.init.eval = R.init.eval.map fun sl => ⟨sl, ∅⟩ := (ProbComp.eval_bind R.init _).trans
    ((congrArg _ (funext fun _ => ProbComp.eval_pure _)).trans (PMF.bind_pure_comp ..))
  change (run S z (f' + 1)).eval = (R.run (prog z)).eval.map some
  rw [eval_run, eval_initSystem_single_close E (ucHetEnvComp prog) none rfl, hE,
    Machine.eval_run_eq_bind_closeEval, PMF.map_bind]
  refine (congrArg (PMF.bind · _) (PMF.map_comp ..)).trans ((PMF.bind_map ..).trans
    (congrArg R.init.eval.bind (funext fun sl => ?_)))
  refine ((congrArg (PMF.map (·.1.output) ∘ ProbComp.eval) (runFrom_succ_env S f' (ts := .initial z)
    rfl rfl ⟨none, fun _ => ⟨sl, ∅⟩⟩)).trans (ProbComp.eval_map ..).symm).trans ?_
  simpa only [out, S, SubSystem.close, ucHetEnvComp, ProbComp.eval_map, Machine.closeEval,
    PMF.map_comp, Function.comp_def] using congrArg ProbComp.eval
    (hstep (prog z) hb (f := f') (by omega) (.initial z) sl rfl rfl)

/-! ### Section 2: Tight simulator external-query bounds -/

/-- Tight per-activation external-query bound `max 1 (Finset.univ.sup tS)` for
`UC.hetMultiHybridSim S` (no `m` factor, private coins and `init` uncharged; `1` at `m = 0`). -/
theorem isExtQueryBounded_hetMultiHybridSim {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    {S : (j : Fin m) → UC.Adversary n
      (UC.RoutedNetQ n (SubIn j) (NQ₁ j)) (UC.RoutedNetR (SubOut j) (NR₁ j))
      (UC.RoutedNetQ n (SubIn j) (NQ₂ j)) (UC.RoutedNetR (SubOut j) (NR₂ j))}
    {κ : ℕ} {C : Finset (Fin n)} {tS : Fin m → ℕ}
    (hS : ∀ j, (S j κ C).IsExtQueryBounded (tS j)) :
    (UC.hetMultiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      S κ C).IsExtQueryBounded (max 1 (Finset.univ.sup tS)) := by
  rw [UC.hetMultiHybridSim_eq_pkg]
  intro q s
  have hfwd (rq : _) : ProbOracleComp.IsQueryBounded
      ((StateT.lift (UC.outerReply (OuterR₁ := (i : Fin m) × UC.RoutedNetR (SubOut i) (NR₁ i)) <$>
        ProbOracleComp.query (spec := UC.PkgNetSpec n In Out NetQ NetR SubIn NQ₂
          ((i : Fin m) × UC.RoutedNetR (SubOut i) (NR₂ i))) rq)).run s)
      (max 1 (Finset.univ.sup tS)) := by
    rw [StateT.run_lift, bind_pure_comp, Functor.map_map]
    exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query rq)).mono (le_max_left _ _)
  rcases q with p | oq | ⟨j, sq⟩
  · exact hfwd (.inl p)
  · exact hfwd (.inr (.outer oq))
  · dsimp only [UC.pkgMultiHybridSim, UC.pkgMultiHybridSimMachine, UC.liftPkgMultiSubNet,
      StateT.run]
    refine (((OracleComp.isCostBounded_map_iff _ _ _).mpr (hS j sq (s j))).interpret fun
      | .inl k => OracleComp.IsCostBounded.query (Sum.inl k)
      | .inr u => (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (ProbOracleComp.IsQueryBounded.query _)).mono ?_
    exact (Finset.le_sup (f := tS) (Finset.mem_univ j)).trans (le_max_right _ _)

/-- Tight per-activation external-query bound `max 1 tS₀` for `UC.singleSlotSim`. -/
theorem isExtQueryBounded_singleSlotSim {m n : ℕ} {In Out NetQ NetR NQ₁₀ NR₁₀ NQ₂₀ NR₂₀ : Type}
    {SubIn SubOut : Fin (m + 1) → Type} {TailNQ TailNR : Fin m → Type}
    {S₀ : UC.Adversary n (UC.RoutedNetQ n (SubIn 0) NQ₁₀) (UC.RoutedNetR (SubOut 0) NR₁₀)
      (UC.RoutedNetQ n (SubIn 0) NQ₂₀) (UC.RoutedNetR (SubOut 0) NR₂₀)}
    {κ tS₀ : ℕ} {C : Finset (Fin n)} (hS₀ : (S₀ κ C).IsExtQueryBounded tS₀) :
    (UC.singleSlotSim (TailNQ := TailNQ) (TailNR := TailNR)
      In Out NetQ NetR S₀ κ C).IsExtQueryBounded (max 1 tS₀) := fun q s => by
  match q with
  | .inl _ | .inr (.outer _) =>
    exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query _)).mono (le_max_left _ _)
  | .inr (.sub j sq) =>
    cases j using Fin.cases with
    | zero =>
      exact (((OracleComp.isCostBounded_map_iff _ _ _).mpr (hS₀ sq s)).interpret fun
        | .inl k => OracleComp.IsCostBounded.query (Sum.inl k)
        | .inr _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
            (ProbOracleComp.IsQueryBounded.query _)).mono (le_max_right _ _)
    | succ _ =>
      exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (ProbOracleComp.IsQueryBounded.query _)).mono (le_max_left _ _)

/-! ### Section 3: Concrete and execution-capped (`HetMultiSessionExecCut`) bridges -/

section ExecCut

open UC UC.Computational

private theorem ucPullBridgeFuel_mono_right (bZ : ℕ) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    ucPullBridgeFuel bZ t₁ ≤ ucPullBridgeFuel bZ t₂ :=
  Nat.add_le_add_right (Nat.mul_le_mul_left (2 * bZ) (Nat.add_le_add_right h 1)) 1

variable {m n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
  {SubIn SubOut NQ NR NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
  {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
  {subParty : (j : Fin m) → WordPort (Fin n × SubIn j) (Option (SubOut j))}
  {nq : (j : Fin m) → WordPort (NQ j) (NR j)}
  {nq₁ : (j : Fin m) → WordPort (NQ₁ j) (NR₁ j)}
  {nq₂ : (j : Fin m) → WordPort (NQ₂ j) (NR₂ j)}
  {control : WordPort AdvQ AdvR}
  {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
  {σ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ j) (NR j)}
  {π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₁ j) (NR₁ j)}
  {φ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j)}
  {S : (j : Fin m) → Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j))
    (RoutedNetR (SubOut j) (NR₁ j)) (RoutedNetQ n (SubIn j) (NQ₂ j))
    (RoutedNetR (SubOut j) (NR₂ j))}
  {A : ExecAdversary n In Out (HetMultiNetQ m NetQ fun j => RoutedNetQ n (SubIn j) (NQ₁ j))
    (NetR ⊕ ((j : Fin m) × RoutedNetR (SubOut j) (NR₁ j))) AdvQ AdvR}

/-- **Concrete `ucTypedPushGame` heterogeneous composition** (embedded pull wrappers only): lifts
`UC.composeHetFamily_indistinguishableWithin` with no `m` factor in the ideal scheduler fuel. -/
theorem ucTypedPushGame_composeHetFamily_indistinguishableWithin {Resource : Type*}
    {qρ qπ qφ qD qA : ℕ → ℕ} {ε : Fin m → ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ)) (hπ : ∀ j κ C, (π j κ C).IsBounded (qπ κ))
    (hφ : ∀ j κ C, (φ j κ C).IsBounded (qφ κ)) (hS : ∀ j κ C, (S j κ C).IsBounded (qD κ))
    (hsingle : ∀ j, Game.IndistinguishableWithin (ucDummyGame (π j)) (ucGame (φ j) (S j))
      ucWithinCalls (ε j))
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    {Within : ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop}
    {bZ : ℕ → Resource → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZ : ∀ κ r test, Within κ r test → ucWithinCalls κ (bZ κ r) test)
    (hfuel₁ : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (qA κ) ≤ fuel₁ κ test.aux)
    (hfuel₂ : ∀ κ r test, Within κ r test →
      ucPullBridgeFuel (bZ κ r) (qA κ * max 1 (qD κ)) ≤ fuel₂ κ test.aux) :
    let S_out := compSim (hetMultiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      S) A
    (∀ κ C, (S_out κ C).IsBounded (ucCompSimBound (ucMultiSimBound m (qD κ)) (qA κ))) ∧
      Game.IndistinguishableWithin (ucTypedPushGame (composeHetFamily ρ π) A fuel₁)
        (ucTypedPushGame (composeHetFamily ρ φ) S_out fuel₂) Within
        (fun κ r => ∑ j : Fin m,
          ε j κ (ucSessionHopBound m (ucAbsorbBound (bZ κ r) (qA κ)) (qρ κ) (qπ κ) (qφ κ)
            (qD κ))) := by
  obtain ⟨hSb, hInd⟩ := composeHetFamily_indistinguishableWithin hρ hπ hφ hS hsingle A hA
  refine ⟨hSb, ucTypedPushGame_indistinguishableWithin (hInd.of_within bZ hZ)
    (fun κ r test hw => ⟨bZ κ r, qA κ, (hZ κ r test hw).of_le fun q => by cases q <;> simp,
      (hA κ test.corrupted).isExtQueryBounded, hfuel₁ κ r test hw⟩)
    (fun κ r test hw => ?_)⟩
  have hSe := (hA κ test.corrupted).isExtQueryBounded.comp
    ((isExtQueryBounded_hetMultiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      fun j => (hS j κ test.corrupted).isExtQueryBounded).mono
      (max_le_max_left 1 (Finset.sup_le fun _ _ => le_rfl)))
  exact ⟨bZ κ r, qA κ * max 1 (qD κ), (hZ κ r test hw).of_le fun q => by cases q <;> simp,
    hSe, hfuel₂ κ r test hw⟩

/-- **Execution-capped `RuntimeBudget` pull-to-push bridge** (embedded pull wrappers only): lifts
`UC.composeHetFamily_execCut_concreteWitness_runtime` using support-restricted query bounds `bZ`
(since `WithinRuntime` bounds only the lowered environment). -/
theorem composeHetFamily_execCut_typedPush_runtime
    {qρ qπ qφ qD qA ρCap subCap simCap netCap minCap₁ minCap₂ : ℕ → ℕ}
    {ε : Fin m → ℕ → ℕ → ℝ≥0}
    (hρR : Machine.IsReplyBounded ρ (hetMultiPartyInterface subParty)
      (WordInterface.protocol party net))
    (hφR : ∀ j, Machine.IsReplyBounded (φ j) WordInterface.empty
      (WordInterface.protocol (subParty j) (nq₂ j)))
    (hS : ∀ j, (S j).IsPPT ((subParty j).sum (nq₂ j)) ((subParty j).sum (nq₁ j)))
    (hSR : ∀ j, Machine.IsReplyBounded (S j) (WordInterface.net ((subParty j).sum (nq₂ j)))
      (WordInterface.net ((subParty j).sum (nq₁ j))))
    (hρ_q : ∀ κ C, (ρ κ C).IsBounded (qρ κ)) (hπ_q : ∀ j κ C, (π j κ C).IsBounded (qπ κ))
    (hφ_q : ∀ j κ C, (φ j κ C).IsBounded (qφ κ)) (hS_q : ∀ j κ C, (S j κ C).IsBounded (qD κ))
    (hρW : Machine.RepliesWithin ρ (hetMultiPartyInterface subParty)
      (WordInterface.protocol party net)
      (fun κ => subCap κ + (∑ j : Fin m, ((subParty j).reply none).length) + 1) ρCap)
    (hπW : ∀ j, Machine.RepliesWithin (π j) WordInterface.empty
      (WordInterface.protocol (subParty j) (nq₁ j)) (fun _ => 0) subCap)
    (hφW : ∀ j, Machine.RepliesWithin (φ j) WordInterface.empty
      (WordInterface.protocol (subParty j) (nq₂ j)) (fun _ => 0) subCap)
    (hSW : ∀ j, Machine.RepliesWithin (S j) (WordInterface.net ((subParty j).sum (nq₂ j)))
      (WordInterface.net ((subParty j).sum (nq₁ j)))
      (hetComposeReplyCap party subParty ρCap subCap) simCap)
    (hnet : ∀ κ, max (hetComposeReplyCap party subParty ρCap subCap κ)
      (simCap κ + 2 * m + 1) ≤ netCap κ)
    (hexec : ∀ κ, hetComposeReplyCap party subParty ρCap subCap κ ≤ minCap₁ κ)
    (hmin : ∀ κ, minCap₂ κ ≤ minCap₁ κ)
    (hsingle : ∀ j, Game.IndistinguishableWithin (ucDummyGame (π j)) (ucGame (φ j) (S j))
      ucWithinCalls (ε j))
    (hA : (hetComposeExecCutRuntimeSource party net subParty nq₁ control
      (composeHetFamily ρ π) qA netCap minCap₁).adversary A) :
    let src := hetComposeExecCutRuntimeSource party net subParty nq₁ control
      (composeHetFamily ρ π) qA netCap minCap₁
    let tgt := ConcreteProfile.ofRuntime party control
      (hetComposeExecCutTarget party net subParty nq₂ control (composeHetFamily ρ φ)) minCap₂
    let S_out := compSim (hetMultiHybridSim S) A
    tgt.adversary S_out ∧ ∀ κ b C Z draw, src.tester κ b A C Z draw →
      tgt.tester κ b S_out C Z draw ∧
      ∀ (bZ : List Bool → ℕ) (fuel₁ fuel₂ : ℕ → List Bool → ℕ),
        (∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z)) →
        (∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) (qA κ) ≤ fuel₁ κ z) →
        (∀ z ∈ (draw κ).eval.support,
          ucPullBridgeFuel (bZ z) (qA κ * max 1 (qD κ)) ≤ fuel₂ κ z) →
        Game.advantage
          (sampled (fun k z => TypedPush.exec (ucTypedPushSystem (composeHetFamily ρ π) A C Z k)
            z (fuel₁ k z)) draw κ)
          (sampled (fun k z => TypedPush.exec (ucTypedPushSystem (composeHetFamily ρ φ) S_out C Z k)
            z (fuel₂ k z)) draw κ) ≤
          ∑ j : Fin m, ε j κ (ucSessionHopBound m
            (ucAbsorbBound (2 * b.env.steps) (qA κ)) (qρ κ) (qπ κ) (qφ κ) (qD κ)) := by
  have hw := composeHetFamily_execCut_concreteWitness_runtime hρR hφR hS hSR hρ_q hπ_q hφ_q hS_q
    hρW hπW hφW hSW hnet hexec hmin hsingle hA
  rcases hA with ⟨_, _, hAq, _⟩
  refine ⟨hw.eligible, fun κ b C Z draw ht => ⟨hw.carry κ b C Z draw ht,
    fun bZ fuel₁ fuel₂ hZ hf₁ hf₂ => ?_⟩⟩
  have hSe := (hAq κ C).isExtQueryBounded.comp
    ((isExtQueryBounded_hetMultiHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      fun j => (hS_q j κ C).isExtQueryBounded).mono
      (max_le_max_left 1 (Finset.sup_le fun _ _ => le_rfl)))
  have hs {Q R : Type} (P : Protocol n In Out Q R) (B : ExecAdversary n In Out Q R AdvQ AdvR)
      {t : ℕ} (hB : (B κ C).IsExtQueryBounded t) (fl : ℕ → List Bool → ℕ)
      (hf : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) t ≤ fl κ z) :
      sampled (fun k z => TypedPush.exec (ucTypedPushSystem P B C Z k) z (fl k z)) draw κ =
        sampled (UC.exec P B C Z) draw κ :=
    PMF.bind_congr_on_support _ _ _ fun z hz =>
      eval_exec_ucTypedPushSystem P B C Z κ z (hZ z hz) hB (hf z hz)
  rw [hs _ A (hAq κ C).isExtQueryBounded fuel₁ hf₁, hs _ _ hSe fuel₂ hf₂]
  exact hw.bound κ b C Z draw ht

/-- **Asymptotic `Profile.execCut` pull-to-push bridge** (embedded pull wrappers only, every `m`):
lifts `UC.composeHetFamily_execCut_witness` with no `m` factor in the scheduler fuel (`hπ` only for
`0 < j.val`; `hφ`, `hScost` only for `j.val + 1 < m`). -/
theorem composeHetFamily_execCut_typedPush_close
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hsubParty : ∀ j, ComputableInPolyTime (fun w => ((subParty j).queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hρ : ρ.IsPPT party net subParty)
    (hρR : Machine.IsReplyBounded ρ (hetMultiPartyInterface subParty)
      (WordInterface.protocol party net))
    (hπR : ∀ j, Machine.IsReplyBounded (π j) WordInterface.empty
      (WordInterface.protocol (subParty j) (nq₁ j)))
    (hφR : ∀ j, Machine.IsReplyBounded (φ j) WordInterface.empty
      (WordInterface.protocol (subParty j) (nq₂ j)))
    (hS : ∀ j, (S j).IsPPT ((subParty j).sum (nq₂ j)) ((subParty j).sum (nq₁ j)))
    (hSR : ∀ j, Machine.IsReplyBounded (S j) (WordInterface.net ((subParty j).sum (nq₂ j)))
      (WordInterface.net ((subParty j).sum (nq₁ j))))
    (hπ : ∀ j : Fin m, 0 < j.val → (π j).IsPPT (subParty j) (nq₁ j))
    (hφ : ∀ j : Fin m, j.val + 1 < m → (φ j).IsPPT (subParty j) (nq₂ j))
    (hScost : ∀ j : Fin m, j.val + 1 < m →
      AdversaryRequestCostBounded ((subParty j).sum (nq₂ j)) ((subParty j).sum (nq₁ j)) (S j))
    (hsingle : ∀ j C (D : Environment n (SubIn j) (SubOut j)
        (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))),
      (Profile.execCut (subParty j) (nq₁ j) ((subParty j).sum (nq₁ j)) (π j)).Tests
        (subParty j) ((subParty j).sum (nq₁ j)) (dummyAdversary n _ _) C D →
      Close (UC.exec (π j) (dummyAdversary n _ _) C D) (UC.exec (φ j) (S j) C D))
    (hA : (hetComposeExecCutSource party net subParty nq₁ control
      (composeHetFamily ρ π)).Eligible control A) :
    let src := hetComposeExecCutSource party net subParty nq₁ control (composeHetFamily ρ π)
    let tgt := hetComposeExecCutTarget party net subParty nq₂ control (composeHetFamily ρ φ)
    let S_out := compSim (hetMultiHybridSim S) A
    tgt.Eligible control S_out ∧ ∀ C Z, src.Tests party control A C Z →
      tgt.Tests party control S_out C Z ∧
      ∀ {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ} {tS : Fin m → ℕ → ℕ},
        (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
        (∀ κ, (A κ C).IsExtQueryBounded (tA κ)) →
        (∀ j κ, (S j κ C).IsExtQueryBounded (tS j κ)) →
        (∀ κ z, ucPullBridgeFuel (bZ κ z)
          (tA κ * max 1 (Finset.univ.sup fun j => tS j κ)) ≤ fuel κ z) →
        Close (fun κ z => TypedPush.exec
            (ucTypedPushSystem (composeHetFamily ρ π) A C Z κ) z (fuel κ z))
          (fun κ z => TypedPush.exec
            (ucTypedPushSystem (composeHetFamily ρ φ) S_out C Z κ) z (fuel κ z)) := by
  have hw := composeHetFamily_execCut_witness hparty hsubParty hρ hρR hπR hφR hS hSR
    hπ hφ hScost hsingle hA
  refine ⟨hw.eligible, fun C Z ht => ⟨hw.carry C Z ht, fun hZ hAq hSq hfuel => ?_⟩⟩
  exact typedPush_of_close (hw.close C Z ht) hZ hAq
    (fun κ => (hAq κ).comp (isExtQueryBounded_hetMultiHybridSim fun j => hSq j κ))
    (fun κ z => (ucPullBridgeFuel_mono_right _
      (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le Nat.one_pos (le_max_left _ _)))).trans
      (hfuel κ z)) hfuel

/-- **Request-cost-bounded pull-to-push bridge** (no global `Machine.IsReplyBounded`, embedded pull
wrappers only): lifts `UC.close_composeHetFamily_of_cost`, deriving `bZ` from `HasPolyRequestCost`.
-/
theorem composeHetFamily_cost_typedPush_close (C : Finset (Fin n))
    {Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₁ i)))
      (RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR₁ i))))}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hsubParty : ∀ j : Fin m, 0 < j.val → ComputableInPolyTime
      (fun w => ((subParty j).queryDecoder.decode w).1) encBits (encFinite (Fin n)))
    (hρ : ρ.IsPPT party net subParty) {budget : PPTParam n → List Bool → ℕ}
    (hbudget : ComputableInPolyTime (fun x : PPTParam n × List Bool => budget x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary)
    (sends : ∀ p (req : (WordInterface.protocol party net).Channel × List Bool) s,
      OracleComp.IsCostBounded (hetMultiPartyInterface subParty).requestCost
        (((ρ p.secParam p.corrupted).handle
          ((WordInterface.protocol party net).decodeQuery req.1 req.2)).run s) (budget p req.2))
    (hπ : ∀ j : Fin m, 0 < j.val → (π j).IsPPT (subParty j) (nq₁ j))
    (hideal : ∀ j : Fin m, j.val + 1 < m →
      SSP.Package.IsPPT (fun κ => execMachine (φ j) (S j) κ C) WordInterface.empty
        (WordInterface.exec (subParty j) (WordPort.sum (subParty j) (nq₁ j))))
    (hZ : Z.IsPPT party (hetOuterNetPort party net subParty nq₁))
    (hcost : HasPolyRequestCost party (hetOuterNetPort party net subParty nq₁) Z)
    (hslot : ∀ j (D : Environment n (SubIn j) (SubOut j) (RoutedNetQ n (SubIn j) (NQ₁ j))
        (RoutedNetR (SubOut j) (NR₁ j))),
      D.IsPPT (subParty j) (WordPort.sum (subParty j) (nq₁ j)) →
      HasPolyRequestCost (subParty j) (WordPort.sum (subParty j) (nq₁ j)) D →
      Close (UC.exec (π j) (dummyAdversary n _ _) C D) (UC.exec (φ j) (S j) C D))
    {tS : Fin m → ℕ → ℕ} (hSq : ∀ j κ, (S j κ C).IsExtQueryBounded (tS j κ)) :
    ∃ bZ : ℕ × List Bool → ℕ, ComputableInPolyTime bZ (encProd encUnary encBits) encUnary ∧
      ∀ fuel : ℕ → List Bool → ℕ,
        (∀ κ z, ucPullBridgeFuel (bZ (κ, z))
          (max 1 (Finset.univ.sup fun j => tS j κ)) ≤ fuel κ z) →
        Close (fun κ z => TypedPush.exec (ucTypedPushSystem (composeHetFamily ρ π)
            (dummyAdversary n _ _) C Z κ) z (fuel κ z))
          (fun κ z => TypedPush.exec (ucTypedPushSystem (composeHetFamily ρ φ)
            (hetMultiHybridSim S) C Z κ) z (fuel κ z)) := by
  have hcl := close_composeHetFamily_of_cost C hparty hsubParty hρ hbudget sends hπ hideal
    hZ hcost hslot
  obtain ⟨B, hB, hZB⟩ := hcost
  refine ⟨B, hB, fun fuel hfuel => typedPush_of_close hcl
    (fun κ z => (hZB κ z).of_le fun q => by cases q <;> simp [WordInterface.requestCost])
    (fun _ => Machine.isExtQueryBounded_id _)
    (fun κ => isExtQueryBounded_hetMultiHybridSim fun j => hSq j κ)
    (fun κ z => (ucPullBridgeFuel_mono_right _ (le_max_left _ _)).trans (hfuel κ z)) hfuel⟩

/-- **Untruncated `IsPPT encBool` output law for `ucTypedPushSystem (composeHetFamily ρ σ)`**
(embedded pull wrappers only, every `m`) at `ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel κ z`. -/
theorem isPPT_exec_ucTypedPushSystem_composeHetFamily
    {Aσ : ExecAdversary n In Out (HetMultiNetQ m NetQ fun j => RoutedNetQ n (SubIn j) (NQ j))
      (NetR ⊕ ((j : Fin m) × RoutedNetR (SubOut j) (NR j))) AdvQ AdvR}
    {C : Finset (Fin n)} {Z : Environment n In Out AdvQ AdvR}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hsubParty : ∀ j, ComputableInPolyTime (fun w => ((subParty j).queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hρ : ρ.IsPPT party net subParty)
    (hρR : Machine.IsReplyBounded ρ (hetMultiPartyInterface subParty)
      (WordInterface.protocol party net))
    (hσ : ∀ j, (σ j).IsPPT (subParty j) (nq j))
    (hσR : ∀ j, Machine.IsReplyBounded (σ j) WordInterface.empty
      (WordInterface.protocol (subParty j) (nq j)))
    (hA : Aσ.IsPPT (hetOuterNetPort party net subParty nq) control) (hZ : Z.IsPPT party control)
    (hcapA : AdversaryCap party (hetOuterNetPort party net subParty nq) control Aσ C Z)
    {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZq : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAq : ∀ κ, (Aσ κ C).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel κ z) :
    IsPPT encBool (fun κ z =>
      TypedPush.exec (ucTypedPushSystem (composeHetFamily ρ σ) Aσ C Z κ) z (fuel κ z)) :=
  (isPPT_exec_composeHetFamily_of_replyBounded hparty hsubParty hρ hρR hσ hσR hA hZ hcapA).congr
    fun κ z => (eval_exec_ucTypedPushSystem _ Aσ C Z κ z (hZq κ z) (hAq κ) (hfuel κ z)).symm

/-- **Single-slot (`0` of `m + 1`) `Profile.execCut` pull-to-push bridge** (embedded pull wrappers
only): no `IsPPT` on `π₀`/`φ₀`, no `AdversaryRequestCostBounded` on `S₀`, tail-independent fuel. -/
theorem composeHetFamily_singleSlot_execCut_typedPush_close
    {NQ₁₀ NR₁₀ NQ₂₀ NR₂₀ : Type} {SubIn' SubOut' : Fin (m + 1) → Type}
    {TailNQ TailNR : Fin m → Type}
    {subParty' : (j : Fin (m + 1)) → WordPort (Fin n × SubIn' j) (Option (SubOut' j))}
    {back₁₀ : WordPort NQ₁₀ NR₁₀} {back₂₀ : WordPort NQ₂₀ NR₂₀}
    {tailBack : (e : Fin m) → WordPort (TailNQ e) (TailNR e)}
    {ρ' : HetMultiHybridProtocol (m + 1) n In Out NetQ NetR SubIn' SubOut'}
    {π₀ : Protocol n (SubIn' 0) (SubOut' 0) NQ₁₀ NR₁₀}
    {φ₀ : Protocol n (SubIn' 0) (SubOut' 0) NQ₂₀ NR₂₀}
    {tail : (e : Fin m) → Protocol n (SubIn' e.succ) (SubOut' e.succ) (TailNQ e) (TailNR e)}
    {S₀ : Adversary n (RoutedNetQ n (SubIn' 0) NQ₁₀) (RoutedNetR (SubOut' 0) NR₁₀)
      (RoutedNetQ n (SubIn' 0) NQ₂₀) (RoutedNetR (SubOut' 0) NR₂₀)}
    {A' : ExecAdversary n In Out
      (HetMultiNetQ (m + 1) NetQ fun j => RoutedNetQ n (SubIn' j) (Fin.cases NQ₁₀ TailNQ j))
      (NetR ⊕ ((j : Fin (m + 1)) × RoutedNetR (SubOut' j) (Fin.cases NR₁₀ TailNR j))) AdvQ AdvR}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (htailParty : ∀ e : Fin m, ComputableInPolyTime
      (fun w => ((subParty' e.succ).queryDecoder.decode w).1) encBits (encFinite (Fin n)))
    (hρ : ρ'.IsPPT party net subParty')
    (hρR : Machine.IsReplyBounded ρ' (hetMultiPartyInterface subParty')
      (WordInterface.protocol party net))
    (hπ₀R : Machine.IsReplyBounded π₀ WordInterface.empty
      (WordInterface.protocol (subParty' 0) back₁₀))
    (hφ₀R : Machine.IsReplyBounded φ₀ WordInterface.empty
      (WordInterface.protocol (subParty' 0) back₂₀))
    (htail : ∀ e, (tail e).IsPPT (subParty' e.succ) (tailBack e))
    (htailR : ∀ e, Machine.IsReplyBounded (tail e) WordInterface.empty
      (WordInterface.protocol (subParty' e.succ) (tailBack e)))
    (hS₀ : S₀.IsPPT ((subParty' 0).sum back₂₀) ((subParty' 0).sum back₁₀))
    (hS₀R : Machine.IsReplyBounded S₀ (WordInterface.net ((subParty' 0).sum back₂₀))
      (WordInterface.net ((subParty' 0).sum back₁₀)))
    (hsingle₀ : ∀ C (D : Environment n (SubIn' 0) (SubOut' 0)
        (RoutedNetQ n (SubIn' 0) NQ₁₀) (RoutedNetR (SubOut' 0) NR₁₀)),
      (Profile.execCut (subParty' 0) back₁₀ ((subParty' 0).sum back₁₀) π₀).Tests
        (subParty' 0) ((subParty' 0).sum back₁₀) (dummyAdversary n _ _) C D →
      Close (UC.exec π₀ (dummyAdversary n _ _) C D) (UC.exec φ₀ S₀ C D))
    (hA : (hetComposeExecCutSource party net subParty' (singleSlotPort back₁₀ tailBack) control
      (composeHetFamily ρ' (singleSlotProto π₀ tail))).Eligible control A') :
    let src := hetComposeExecCutSource party net subParty' (singleSlotPort back₁₀ tailBack) control
      (composeHetFamily ρ' (singleSlotProto π₀ tail))
    let tgt := hetComposeExecCutTarget party net subParty' (singleSlotPort back₂₀ tailBack) control
      (composeHetFamily ρ' (singleSlotProto φ₀ tail))
    let S_out := compSim (singleSlotSim In Out NetQ NetR S₀) A'
    tgt.Eligible control S_out ∧ ∀ C Z, src.Tests party control A' C Z →
      tgt.Tests party control S_out C Z ∧
      ∀ {bZ fuel : ℕ → List Bool → ℕ} {tA tS₀ : ℕ → ℕ},
        (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
        (∀ κ, (A' κ C).IsExtQueryBounded (tA κ)) →
        (∀ κ, (S₀ κ C).IsExtQueryBounded (tS₀ κ)) →
        (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ * max 1 (tS₀ κ)) ≤ fuel κ z) →
        Close (fun κ z => TypedPush.exec (ucTypedPushSystem
            (composeHetFamily ρ' (singleSlotProto π₀ tail)) A' C Z κ) z (fuel κ z))
          (fun κ z => TypedPush.exec (ucTypedPushSystem
            (composeHetFamily ρ' (singleSlotProto φ₀ tail)) S_out C Z κ) z (fuel κ z)) := by
  have hw := composeHetFamily_singleSlot_execCut_witness hparty htailParty hρ hρR hπ₀R hφ₀R
    htail htailR hS₀ hS₀R hsingle₀ hA
  refine ⟨hw.eligible, fun C Z ht => ⟨hw.carry C Z ht, fun hZ hAq hSq hfuel => ?_⟩⟩
  exact typedPush_of_close (hw.close C Z ht) hZ hAq
    (fun κ => (hAq κ).comp (isExtQueryBounded_singleSlotSim (hSq κ)))
    (fun κ z => (ucPullBridgeFuel_mono_right _
      (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le Nat.one_pos (le_max_left _ _)))).trans
      (hfuel κ z)) hfuel

end ExecCut

/-! ### Section 4: Refused-query laws and `ucPullBridgeFuel` sharpness -/

/-- **Exact `UC.corruptRouter`-refused-query laws**: on a live slot `j`, refused `.partyQuery`
(`i ∈ C`) and `.netQuery (.inl _)` (`i ∉ C`) emit tagged `none` / `.inl none`; eager leaves state
unchanged while lazy samples `(σ j κ C).init` when `sL.sessions j = none`. -/
theorem eval_handle_pushHetMultiSession_ucProtoComp_refused {m n : ℕ}
    {SubIn SubOut NQ NR : Fin m → Type}
    (σ : (j : Fin m) → UC.Protocol n (SubIn j) (SubOut j) (NQ j) (NR j))
    (κ : ℕ) (C : Finset (Fin n)) (j : Fin m) (i : Fin n) (x : SubIn j)
    (sL : PushHetSessionState fun k => Option (σ k κ C).State) (hL : j ∉ sL.halted)
    (sE : PushHetSessionState fun k => (σ k κ C).State) (hE : j ∉ sE.halted) :
    let F := fun k => ucProtoComp (σ k) κ C
    let touch := (sL.sessions j).elim (σ j κ C).init.eval PMF.pure
    (i ∈ C →
      ((pushHetMultiSessionEager F).handle ⟨⟨j, .partyQuery⟩, (i, x)⟩ sE).eval =
        PMF.pure (.emit ⟨j, .partyReply⟩ none, sE) ∧
      ((pushHetMultiSession F).handle ⟨⟨j, .partyQuery⟩, (i, x)⟩ sL).eval =
        touch.map fun st => (.emit ⟨j, .partyReply⟩ none,
          ⟨Function.update sL.sessions j (some st), sL.halted⟩)) ∧
    (i ∉ C →
      ((pushHetMultiSessionEager F).handle ⟨⟨j, .netQuery⟩, .inl (i, x)⟩ sE).eval =
        PMF.pure (.emit ⟨j, .netReply⟩ (.inl none), sE) ∧
      ((pushHetMultiSession F).handle ⟨⟨j, .netQuery⟩, .inl (i, x)⟩ sL).eval =
        touch.map fun st => (.emit ⟨j, .netReply⟩ (.inl none),
          ⟨Function.update sL.sessions j (some st), sL.halted⟩)) := by
  have hgo (p : PushProtoIn) (v : (ucProtoSig n (SubIn j) (SubOut j) (NQ j) (NR j)).inMsg p)
      (q : PushProtoOut) (w : (ucProtoSig n (SubIn j) (SubOut j) (NQ j) (NR j)).outMsg q)
      (hr : ∀ s : (ucProtoComp (σ j) κ C).State,
        (ucProtoComp (σ j) κ C).handle ⟨p, v⟩ s = pure (.emit q w, s)) :
      ((pushHetMultiSessionEager fun k => ucProtoComp (σ k) κ C).handle ⟨⟨j, p⟩, v⟩ sE).eval =
        PMF.pure (.emit ⟨j, q⟩ w, sE) ∧
      ((pushHetMultiSession fun k => ucProtoComp (σ k) κ C).handle ⟨⟨j, p⟩, v⟩ sL).eval =
        ((sL.sessions j).elim (σ j κ C).init.eval PMF.pure).map fun st =>
          (.emit ⟨j, q⟩ w, ⟨Function.update sL.sessions j (some st), sL.halted⟩) := by
    refine ⟨?_, ?_⟩
    · dsimp only [pushHetMultiSessionEager]
      rw [ite_eq_right hE, hr, pure_bind, ProbComp.eval_pure]
      dsimp only
      rw [Function.update_eq_self]
      rfl
    · dsimp only [pushHetMultiSession]
      rw [ite_eq_right hL, ProbComp.eval_bind, ← PMF.bind_pure_comp]
      cases hs : sL.sessions j <;>
        refine (congrArg _ (funext fun a => by rw [hr a, pure_bind, ProbComp.eval_pure])).trans ?_
      · rfl
      · exact congrArg (PMF.bind · _) (ProbComp.eval_pure _)
  refine ⟨fun hi => hgo .partyQuery (i, x) .partyReply none fun s => ?_,
    fun hi => hgo .netQuery (.inl (i, x)) .netReply (.inl none) fun s => ?_⟩
  · dsimp only [ucProtoComp]
    rw [UC.corruptRouter_handle_inl_of_mem C _ hi]
    exact pure_bind _ _
  · dsimp only [ucProtoComp]
    rw [UC.corruptRouter_handle_inr_inl_of_notMem C _ hi]
    exact pure_bind _ _

private def hetSlot0EchoUpd {m : ℕ} {Out NetR : Type} {SubOut : Fin (m + 1) → Type}
    {TailNR : Fin m → Type}
    (r : UC.RoutedNetR Out (NetR ⊕ ((j : Fin (m + 1)) ×
      UC.RoutedNetR (SubOut j) (Fin.cases (List Bool) TailNR j)))) : List Bool :=
  match UC.singleSlotSub0ReplyBack r with | .inr u => u | .inl _ => []

private def hetSlot0EchoLoop {m : ℕ} (n : ℕ) (In Out NetQ NetR : Type)
    (SubIn SubOut : Fin (m + 1) → Type) (TailNQ TailNR : Fin m → Type) (k : ℕ) (w : List Bool) :
    ProbOracleComp (UC.execSpec n In Out
      (UC.RoutedNetQ n In (UC.HetMultiNetQ (m + 1) NetQ fun j =>
        UC.RoutedNetQ n (SubIn j) (Fin.cases (List Bool) TailNQ j)))
      (UC.RoutedNetR Out (NetR ⊕ ((j : Fin (m + 1)) ×
        UC.RoutedNetR (SubOut j) (Fin.cases (List Bool) TailNR j))))) Bool :=
  OracleComp.iterate k (fun u => hetSlot0EchoUpd <$> ProbOracleComp.query
    (spec := UC.execSpec n In Out
      (UC.RoutedNetQ n In (UC.HetMultiNetQ (m + 1) NetQ fun j =>
        UC.RoutedNetQ n (SubIn j) (Fin.cases (List Bool) TailNQ j)))
      (UC.RoutedNetR Out (NetR ⊕ ((j : Fin (m + 1)) ×
        UC.RoutedNetR (SubOut j) (Fin.cases (List Bool) TailNR j)))))
    (Sum.inr (Sum.inr (UC.HetMultiNetQ.sub (0 : Fin (m + 1)) (Sum.inr u))))) w >>=
    fun _ => pure true

/-- **Exact `ucPullBridgeFuel` sharpness on `UC.hetSlot0EchoEnv`**: outputs `some true` iff
`ucPullBridgeFuel (κ + 1) 1 ≤ fuel` (`= 4 * κ + 5`) and `none` for every smaller `fuel`. -/
theorem eval_run_ucTypedPushSystem_hetSlot0Echo_fuel_sharp {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut : Fin (m + 1) → Type} {TailNQ TailNR : Fin m → Type}
    (ρ : UC.HetMultiHybridProtocol (m + 1) n In Out NetQ NetR SubIn SubOut)
    (σ : (j : Fin (m + 1)) → UC.Protocol n (SubIn j) (SubOut j)
      (Fin.cases (List Bool) TailNQ j) (Fin.cases (List Bool) TailNR j))
    (C : Finset (Fin n)) (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    (run (ucTypedPushSystem (UC.composeHetFamily ρ σ) (UC.dummyAdversary n _ _) C
        (UC.hetSlot0EchoEnv n In Out NetQ NetR SubIn SubOut TailNQ TailNR) κ) z fuel).eval =
      if ucPullBridgeFuel (κ + 1) 1 ≤ fuel then PMF.pure (some true) else PMF.pure none := by
  let S := ucTypedPushSystem (UC.composeHetFamily ρ σ) (UC.dummyAdversary n _ _) C
    (UC.hetSlot0EchoEnv n In Out NetQ NetR SubIn SubOut TailNQ TailNR) κ
  let loop := hetSlot0EchoLoop n In Out NetQ NetR SubIn SubOut TailNQ TailNR
  have hloop (k : ℕ) : ∀ (done : Bool) w d (ts : SchedulerState _ _) (st : SystemState S),
      ts.output = none → ts.halted = ∅ → ts.token = .env d → st.node .adv = .idle PUnit.unit →
      S.env.handle d st.env = (ucEnvAction <$> UC.advance (loop k w)) →
      (runFrom S (4 * k + done.toNat) ts st).eval.map (·.1.output) =
        PMF.pure (if done then some true else none) := by
    induction k with
    | zero =>
      rintro (_ | _) w d ts st ho _ ht _ hE
      · simp [runFrom_zero, ho]
      · rw [show 4 * 0 + true.toNat = 0 + 1 from rfl, runFrom_succ_env_of_pure S 0 ho ht
          (out := .decide true) (e' := none) (hE.trans ((congrArg (ucEnvAction <$> ·)
            (show _ = pure (.done true) by
              simp [loop, hetSlot0EchoLoop, OracleComp.iterate_zero, UC.advance_pure])).trans
            (map_pure ..)))]
        simp [runFrom_zero, ProbComp.eval_pure, SchedulerState.stepEnv]
    | succ k ih =>
      intro done w d ts st ho hhal ht hadv hE
      let rq : UC.RoutedNetQ n In (UC.HetMultiNetQ (m + 1) NetQ fun j => UC.RoutedNetQ n (SubIn j)
        (Fin.cases (List Bool) TailNQ j)) := .inr (.sub (0 : Fin (m + 1)) (.inr w))
      have hL : loop (k + 1) w = PFunctor.FreeM.bind (OracleComp.query (.inr (.inr rq)))
          (fun r => loop k (hetSlot0EchoUpd r)) := by
        simp only [loop, hetSlot0EchoLoop, OracleComp.iterate_succ_bind, bind_assoc, bind_map_left,
          PFunctor.FreeM.bind_eq_bind, rq, ProbOracleComp.query]
      let e₁ : S.env.State := some ⟨.inr rq, fun r => loop k (hetSlot0EchoUpd r)⟩
      let a₁ : (S.comp .adv).State := .waiting fun r => pure (r, PUnit.unit)
      have hE' : S.env.handle d st.env = pure (.emit .advQuery rq, e₁) :=
        hE.trans ((congrArg (ucEnvAction <$> ·) (by rw [hL, UC.advance_query])).trans (map_pure ..))
      let st₁ : SystemState S := ⟨e₁, st.node⟩
      have hA₁ : (S.comp .adv).handle ⟨.advQuery, rq⟩ (st₁.node .adv) =
          pure (.emit .netQuery rq, a₁) := congrArg ((S.comp .adv).handle ⟨.advQuery, rq⟩) hadv
      let ts₁ := ts.stepEnv S.wiring (.emit .advQuery rq)
      let ts₂ := ts₁.stepNode S.wiring .adv (.emit .netQuery rq)
      let st₂ := st₁.updateNode .adv a₁
      rw [show 4 * (k + 1) + done.toNat = (((4 * k + done.toNat) + 1) + 1 + 1) + 1 by ring,
        runFrom_succ_env_of_pure S _ ho ht hE',
        runFrom_succ_node_of_pure S _ (ts := ts₁) ho rfl (by simp [ts₁, hhal]) hA₁,
        runFrom_succ_node S _ (ts := ts₂) ho rfl (by simp [ts₂, ts₁, hhal]),
        ProbComp.eval_bind, PMF.map_bind]
      refine (congrArg (PMF.bind · _) (ProbComp.eval_bind _ _)).trans ((PMF.bind_bind ..).trans
        ((congrArg _ (funext fun ⟨rr, sP'⟩ => (congrArg (PMF.bind · _)
          (ProbComp.eval_pure _)).trans ((PMF.pure_bind _ _).trans ?_))).trans
          (PMF.bind_const _ _)))
      have hA₂ : (S.comp .adv).handle ⟨.netReply, rr⟩ ((st₂.updateNode .proto sP').node .adv) =
          pure (.emit .advReply rr, .idle PUnit.unit) :=
        congrArg _ ((SystemState.updateNode_node_ne st₂ (i := .proto) (j := .adv) (by decide)
          sP').trans (SystemState.updateNode_node_self st₁ .adv a₁))
      let ts₃ := ts₂.stepNode S.wiring .proto (.emit .netReply rr)
      refine (congrArg (fun c : ProbComp _ => c.eval.map (·.1.output)) (runFrom_succ_node_of_pure S
        _ (ts := ts₃) ho rfl (by simp [ts₃, ts₂, ts₁, hhal]) hA₂)).trans ?_
      exact ih done (hetSlot0EchoUpd rr) (.deliver ⟨.advReply, rr⟩) (ts₃.stepNode S.wiring .adv
        (.emit .advReply rr)) _ ho hhal rfl (SystemState.updateNode_node_self _ PushRole.adv _) rfl
  rw [show ucPullBridgeFuel (κ + 1) 1 = 4 * (κ + 1) + 1 from (by omega : 2 * (κ + 1) * 2 + 1 = _)]
  refine eval_run_eq_ite_of_threshold S z (4 * (κ + 1)) fuel true fun done => ?_
  rw [eval_run, eval_init_ucTypedPushSystem, PMF.bind_bind]
  exact (congrArg _ (funext fun ⟨⟩ => (PMF.bind_map ..).trans ((congrArg _ (funext fun _ =>
    hloop (κ + 1) done [true] (.start z) (.initial z) _ rfl rfl rfl rfl rfl)).trans
    (PMF.bind_const _ _)))).trans (PMF.bind_const _ _)

/-- Witness 3 (linear-fuel vs. `ProtocolCap` on `Fin 2`): `UC.hetSlot0EchoEnv` times out at
`4 * κ + 4`, decides `some true` at `4 * κ + 5`, yet fails `UC.Computational.ProtocolCap`. -/
private example : ∀ κ : ℕ,
    let uP := UC.WordPort.ofDecoder Decoder.unit Decoder.unit
    let bP := UC.WordPort.ofDecoder Decoder.bits Decoder.bits
    let subOut : Fin 2 → Type := Fin.cases Unit (fun _ => Bool)
    let sub0 : UC.WordPort (Fin 1 × Unit) (Option Unit) :=
      UC.WordPort.ofDecoder ((Decoder.finite (Fin 1)).pair Decoder.unit) Decoder.unit.option
    let pP : UC.WordPort (Fin 1 × Unit) (Option Bool) :=
      UC.WordPort.ofDecoder ((Decoder.finite (Fin 1)).pair Decoder.unit) Decoder.bool.option
    let sp : (j : Fin 2) → UC.WordPort (Fin 1 × Unit) (Option (subOut j)) :=
      Fin.cases sub0 (fun _ => pP)
    let ρ : UC.HetMultiHybridProtocol 2 1 Unit Bool Unit Unit (fun _ => Unit) subOut := fun _ _ =>
      ⟨PUnit, pure .unit, fun | .inl _ => pure none | .inr _ => pure ()⟩
    let tail : (e : Fin 1) → UC.Protocol 1 Unit (subOut e.succ) Unit Unit := fun _ _ _ =>
      ⟨PUnit, pure .unit, fun | .inl _ => pure none | .inr _ => pure ()⟩
    let P := UC.composeHetFamily ρ (UC.singleSlotProto (UC.hetEchoDoubleProto 1 Unit Unit) tail)
    let Z := UC.hetSlot0EchoEnv 1 Unit Bool Unit Unit (fun _ => Unit) subOut
      (fun _ => Unit) (fun _ => Unit)
    let S := ucTypedPushSystem P (UC.dummyAdversary 1 _ _) ∅ Z κ
    (run S [] (4 * κ + 4)).eval = PMF.pure none ∧
      (run S [] (ucPullBridgeFuel (κ + 1) 1)).eval = PMF.pure (some true) ∧
      ¬ UC.Computational.ProtocolCap pP
        (uP.hetMultiNet fun j => (sp j).sum (UC.singleSlotPort bP (fun _ => uP) j))
        P (UC.dummyAdversary 1 _ _) ∅ Z := by
  intro κ uP bP subOut sub0 pP sp ρ tail P Z S
  let σ := UC.singleSlotProto (SubIn := fun _ => Unit) (SubOut := subOut)
    (UC.hetEchoDoubleProto 1 Unit Unit) tail
  have hsh := eval_run_ucTypedPushSystem_hetSlot0Echo_fuel_sharp ρ σ ∅ κ []
  rcases UC.hetCompose_slot0_protocolCap_separation pP uP sp (fun _ => uP) ρ tail ∅ with
    ⟨_, _, hno, _⟩
  exact ⟨by simpa [S, P, Z, σ, ucPullBridgeFuel, show ¬ 2 * (κ + 1) * 2 + 1 ≤ 4 * κ + 4 by omega]
      using hsh (4 * κ + 4), by simpa [S, P, Z, σ] using hsh (ucPullBridgeFuel (κ + 1) 1), hno⟩

end Cslib.Crypto.Protocols.UC.TypedPush
