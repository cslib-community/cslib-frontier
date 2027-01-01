/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Authenticated
public import CslibFrontier.Crypto.Protocols.UC.GlobalSetupConcrete
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.GlobalSetup.Defs
import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Activation
import CslibFrontier.Crypto.Protocols.UC.TypedPush.GlobalSetup
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Global-Setup Bridge, Port-Budget, and Probe-Timeout Helpers for `UC.TypedPush`

Original library infrastructure (no cited theorem, no hardness assumption) layering
external-query preservation for `UC.GlobalPort` bindings and composition, the concrete `Game`
adapter `ucGTypedPushGame`, zero-error authenticated composition transfer
(`typedPush_compose_auth_zero`), and an inductive `k`-query probe-timeout and sharpness helper
(`HasMinExtQueries`, `gAdvPartyProbeEnv`, `eval_run_gAdvPartyProbe_none`,
`probe_fuel_sharpness_of_minExtQueries`) on top of
`CslibFrontier.Crypto.Protocols.UC.TypedPush.GlobalSetup`.

## Scope and model boundary

All transfers quantify strictly over embedded pull-model wrappers (`ucGEnvComp`, `ucGAdvComp`,
`ucGProtoComp`, `ucGSetupComp`), not arbitrary native `PushComponent` or `EnvComponent`
participants. No equivalence with interactive-Turing-machine UC [Canetti2020] or generalized UC
[CanettiDPW2007] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.ucGTypedPushGame`: concrete `Game` adapter for
  `ucGTypedPushSystem`.
* `Cslib.Crypto.Protocols.UC.TypedPush.gAdvPartyProbeEnv`: one-query global-setup probe routing a
  corrupted-party input through the adversary port and deciding `true`.
* `Cslib.Crypto.Protocols.UC.TypedPush.HasMinExtQueries`: pathwise lower bound of `k` external
  oracle queries on a `ProbOracleComp` (private coin draws unconstrained).

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.extQueryBounded_globalPortCompose`: external-query budget
  `max tρ 1 * max tσ 1` for authenticated `UC.GlobalPort.compose`.
* `Cslib.Crypto.Protocols.UC.TypedPush.typedPush_compose_auth_zero`: lifts zero-error
  `UC.GlobalPort.AuthEmulatesWithin` composition into `ucGTypedPushSystem`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_gAdvPartyProbe_none`: inductive timeout at fuel
  `2 * k + 4` on `gAdvPartyProbeEnv` for every `k : ℕ` (unconditional at `k = 0`).
* `Cslib.Crypto.Protocols.UC.TypedPush.probe_fuel_sharpness_of_minExtQueries`: asymmetric
  `(1, 1, tR)` vs. `(1, 1, tI)` probe fuel-sharpness assembly from `HasMinExtQueries` bounds.

## Interface lemmas

`gDummyAdversary_isExtQueryBounded`, `toGlobalProtocol_isExtQueryBounded_zero`,
`extQueryBounded_bindTarget`, `extQueryBounded_bindAdv`, `extQueryBounded_bindEnv`,
`eval_run_ucGTypedPush_of_start`, `probe_fuel_sharpness_bindTarget`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2.
* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007], §2.2.2–§2.2.4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### External-query preservation for global-setup wrappers and `GlobalPort` -/

section QueryBounds

/-- `UC.gDummyAdversary` makes at most `1` external query per activation. -/
theorem gDummyAdversary_isExtQueryBounded (n : ℕ) (NetQ NetR : Type) {ιG : Type}
    (GSpec : ιG → Type) (κ : ℕ) (C : Finset (Fin n)) :
    (UC.gDummyAdversary n NetQ NetR GSpec κ C).IsExtQueryBounded 1 := by
  have h := UC.gDummyAdversary_polyBounded n NetQ NetR GSpec κ C
  rw [Polynomial.eval_one] at h
  exact h.isExtQueryBounded

/-- Viewing any `IdealFunctionality` as a `GlobalProtocol` makes `0` external setup queries. -/
theorem toGlobalProtocol_isExtQueryBounded_zero {n : ℕ} {In Out BackQ BackR ιG : Type}
    {GSpec : ιG → Type} (F : UC.IdealFunctionality n In Out BackQ BackR)
    (κ : ℕ) (C : Finset (Fin n)) :
    (F.toGlobalProtocol (GSpec := GSpec) κ C).IsExtQueryBounded 0 := fun q _ => by
  rcases q with ⟨_, _⟩ | _ <;> exact ProbOracleComp.IsQueryBounded.sample _

private theorem extQueryBounded_rename {ι Q R α : Type} {L : ι → Type} {B : R → Type} (f : Q → R)
    {p : ProbOracleComp (L ⊕ₒ fun q => B (f q)) α} {k : ℕ}
    (hp : ProbOracleComp.IsQueryBounded p k) :
    ProbOracleComp.IsQueryBounded (UC.GlobalPort.rename (B := B) L f p) k :=
  ProbOracleComp.IsQueryBounded.simulate (fun | .inl _ | .inr _ => .query _) hp

/-- Re-indexing a global protocol's setup port preserves `Machine.IsExtQueryBounded`. -/
theorem extQueryBounded_bindTarget {n : ℕ} {X Y U V Q R : Type} {B : R → Type} (f : Q → R)
    {π : UC.GlobalProtocol n X Y U V (fun q => B (f q))} {κ k : ℕ} {C : Finset (Fin n)}
    (h : (π κ C).IsExtQueryBounded k) :
    (UC.GlobalPort.bindTarget (B := B) f π κ C).IsExtQueryBounded k :=
  fun q s => ProbOracleComp.IsQueryBounded.simulate (fun _ => .query _) (h q s)

/-- Re-indexing a global adversary's setup port preserves `Machine.IsExtQueryBounded`. -/
theorem extQueryBounded_bindAdv {n : ℕ} {AQ AR BQ BR Q R : Type} {B : R → Type} (f : Q → R)
    {A : UC.GlobalAdversary n AQ AR BQ BR (fun q => B (f q))} {κ k : ℕ} {C : Finset (Fin n)}
    (h : (A κ C).IsExtQueryBounded k) :
    (UC.GlobalPort.bindAdv (B := B) f A κ C).IsExtQueryBounded k :=
  fun q s => extQueryBounded_rename f (h q s)

/-- Re-indexing a global environment's setup port preserves `ProbOracleComp.IsQueryBounded`. -/
theorem extQueryBounded_bindEnv {n : ℕ} {In Out AQ AR Q R : Type} {B : R → Type} (f : Q → R)
    {Z : UC.GlobalEnvironment n In Out AQ AR (fun q => B (f q))} {κ k : ℕ} {z : List Bool}
    (h : ProbOracleComp.IsQueryBounded (Z κ z) k) :
    ProbOracleComp.IsQueryBounded (UC.GlobalPort.bindEnv (B := B) f Z κ z) k :=
  extQueryBounded_rename f h

private theorem isExtQueryBounded_liftPartyWithG {n : ℕ} {In Out NetQ NetR ιG α : Type}
    {GSpec : ιG → Type} {p : ProbOracleComp (UC.partySpec n In Out ⊕ₒ GSpec) α} {t : ℕ}
    (hp : ProbOracleComp.IsQueryBounded p t) :
    ProbOracleComp.IsQueryBounded (UC.liftPartyWithG (NetQ := NetQ) (NetR := NetR) p) t :=
  OracleComp.IsCostBounded.interpret (fun q => by
    rcases q with k | _ | _
    · exact OracleComp.IsCostBounded.query (spec := probOracleSpec
        (UC.protocolSpec n In Out NetQ NetR ⊕ₒ GSpec)) (Sum.inl k)
    · exact ProbOracleComp.IsQueryBounded.query _
    · exact ProbOracleComp.IsQueryBounded.query _) hp

private theorem extQueryBounded_gCompose {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR ιG : Type}
    {GSpec : ιG → Type} {ρ : UC.GlobalHybridProtocol n In Out NetQ NetR SubIn SubOut GSpec}
    {σ : UC.GlobalProtocol n SubIn SubOut NQ NR GSpec} {κ tρ tσ : ℕ} {C : Finset (Fin n)}
    (hρ : (ρ κ C).IsExtQueryBounded tρ) (hσ : (σ κ C).IsExtQueryBounded tσ) :
    (UC.gCompose ρ σ κ C).IsExtQueryBounded (max tρ 1 * max tσ 1) := by
  have hwrap : (UC.gHybridWrap (NQ := UC.RoutedNetQ n SubIn NQ)
      (NR := UC.RoutedNetR SubOut NR) (ρ κ C)).IsExtQueryBounded (max tρ 1) := fun q s => by
    rcases q with p | oq | sq <;> dsimp only [UC.gHybridWrap, UC.hybridWrapWith]
    · exact (isExtQueryBounded_liftPartyWithG (hρ (.inl p) s)).mono (le_max_left _ _)
    · let s0 : (ρ κ C).State := s
      have hsub' : ProbOracleComp.IsQueryBounded
          ((Sum.inl (β := UC.RoutedNetR SubOut NR) <$> (ρ κ C).handle (.inr oq)).run s0) tρ := by
        rw [StateT.run_map]
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hρ (.inr oq) s0)
      exact (isExtQueryBounded_liftPartyWithG hsub').mono (le_max_left _ _)
    · exact (OracleComp.isCostBounded_map_iff (f := fun a => (Sum.inr a, s)) _ _).mpr
        ((ProbOracleComp.IsQueryBounded.query _).mono (le_max_right _ _))
  refine hwrap.comp fun q s => ?_
  rcases q with q | g
  · exact (UC.isCostBounded_routeCorrupt C hσ q s).mono (le_max_left _ _)
  · exact (OracleComp.isCostBounded_map_iff (f := fun a => (a, s)) _ _).mpr
      ((ProbOracleComp.IsQueryBounded.query g).mono (le_max_right _ _))

/-- External-query budget `max tρ 1 * max tσ 1` for authenticated `GlobalPort.compose ρ σ` after
binding to `D ∪ E`. -/
theorem extQueryBounded_globalPortCompose {n : ℕ} {I Q In Out NQ NR X Y U V : Type} {B : Q → Type}
    {D E : Set I} {ρ : UC.GlobalHybridProtocol n In Out NQ NR X Y (UC.GlobalPort.Inside E B)}
    {σ : UC.GlobalProtocol n X Y U V (UC.GlobalPort.Inside D B)} {κ tρ tσ : ℕ} {C : Finset (Fin n)}
    (hρ : (ρ κ C).IsExtQueryBounded tρ) (hσ : (σ κ C).IsExtQueryBounded tσ) :
    (UC.GlobalPort.bindTarget (B := UC.GlobalPort.Stamped I B) (UC.GlobalPort.inside (D ∪ E))
      (UC.GlobalPort.compose ρ σ) κ C).IsExtQueryBounded (max tρ 1 * max tσ 1) := by
  let R := UC.GlobalPort.Stamped I B
  have hbind : UC.GlobalPort.bindTarget (B := R) (UC.GlobalPort.inside (D ∪ E))
      (UC.GlobalPort.compose ρ σ) =
      UC.gCompose (UC.GlobalPort.bindOuter (B := R) (UC.GlobalPort.inside E) ρ)
        (UC.GlobalPort.bindTarget (B := R) (UC.GlobalPort.inside D) σ) :=
    (UC.GlobalPort.bindTarget_gCompose (B := R) (UC.GlobalPort.inside (D ∪ E)) _ _).trans <|
      congrArg₂ UC.gCompose
        (UC.GlobalPort.bindOuter_comp (D := R) (UC.GlobalPort.inside (D ∪ E))
          (Prod.map (Set.inclusion Set.subset_union_right) id) ρ)
        (UC.GlobalPort.bindTarget_comp (B := R) (UC.GlobalPort.inside (D ∪ E))
          (Prod.map (Set.inclusion Set.subset_union_left) id) σ)
  rw [hbind]
  exact extQueryBounded_gCompose (fun q s => extQueryBounded_rename _ (hρ q s))
    (extQueryBounded_bindTarget (B := R) (UC.GlobalPort.inside D) hσ)

end QueryBounds

/-! ### Concrete `ucGTypedPushSystem` game adapter and composition transfer -/

section ConcreteTransfers

open UC.GlobalPort

/-- Concrete `Game` adapter for the four-role embedded system `ucGTypedPushSystem G π A`. -/
@[expose] noncomputable def ucGTypedPushGame {m : ℕ} {In Out NetQ NetR AdvQ AdvR ιG : Type}
    {GSpec : ιG → Type} (G : UC.GlobalSetup GSpec)
    (π : UC.GlobalProtocol m In Out NetQ NetR GSpec)
    (A : UC.GlobalExecAdversary m In Out NetQ NetR AdvQ AdvR GSpec)
    (fuel : ℕ → List Bool → ℕ) (test : UC.GlobalTest m In Out AdvQ AdvR GSpec) (κ : ℕ) : Game :=
  typedPushGame (ucGTypedPushSystem G π A test.corrupted test.env κ) test.aux (fuel κ test.aux)

/-- Lift zero-error authenticated `GlobalPort.compose` emulation into `ucGTypedPushSystem`. -/
theorem typedPush_compose_auth_zero {n : ℕ} {I Q In Out NQ NR X Y U V Aq Ar : Type} {B : Q → Type}
    {D E : Set I} {G : UC.GlobalSetup (Stamped I B)} {owner : I → Option (Fin n)}
    {g : Polynomial ℕ} {ρ : UC.GlobalHybridProtocol n In Out NQ NR X Y (Inside E B)}
    {π φ : UC.GlobalProtocol n X Y U V (Inside D B)} {tρ : ℕ → ℕ} {tπ tφ : ℕ}
    (hcomp : AuthEmulatesWithin G owner (UC.GlobalPort.compose ρ π) (UC.GlobalPort.compose ρ φ) g 0)
    (hρ : ∀ κ C, (ρ κ C).IsExtQueryBounded (tρ κ)) (hπ : ∀ κ C, (π κ C).IsExtQueryBounded tπ)
    (hφ : ∀ κ C, (φ κ C).IsExtQueryBounded tφ)
    (A : ScopedAdv (D ∪ E) owner Aq Ar (UC.RoutedNetQ n In (NQ ⊕ UC.RoutedNetQ n X U))
      (UC.RoutedNetR Out (NR ⊕ UC.RoutedNetR Y V)) B) {pA : Polynomial ℕ} (hA : A.PolyBounded pA) :
    ∃ (S : ScopedAdv (D ∪ E) owner Aq Ar (UC.RoutedNetQ n In (NQ ⊕ UC.RoutedNetQ n X U))
        (UC.RoutedNetR Out (NR ⊕ UC.RoutedNetR Y V)) B) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧ UC.SimPolyBound g pA pS ∧
      ∀ (C : Finset (Fin n)) (Z : UC.GlobalEnvironment n In Out Aq Ar
          (Inside (outside (D ∪ E) owner C) B)) {pZ : Polynomial ℕ}, Z.PolyBounded pZ →
        ∀ (κ : ℕ) (z : List Bool) {fuel₁ fuel₂ : ℕ},
          ucGPullBridgeFuel (pZ.eval κ) (pA.eval κ) (max (tρ κ) 1 * max tπ 1) ≤ fuel₁ →
          ucGPullBridgeFuel (pZ.eval κ) (pS.eval κ) (max (tρ κ) 1 * max tφ 1) ≤ fuel₂ →
          Game.advantage
            (exec (ucGTypedPushSystem G (bindTarget (inside (D ∪ E)) (UC.GlobalPort.compose ρ π))
              (routeAccess A) C (bindEnv (install (outside (D ∪ E) owner C)) Z) κ) z fuel₁).eval
            (exec (ucGTypedPushSystem G (bindTarget (inside (D ∪ E)) (UC.GlobalPort.compose ρ φ))
              (routeAccess S) C (bindEnv (install (outside (D ∪ E) owner C)) Z) κ) z fuel₂).eval
              = 0 := by
  obtain ⟨S, pS, hS, hSg, hadv⟩ := hcomp Aq Ar A pA hA
  refine ⟨S, pS, hS, hSg, fun C Z pZ hZ κ z fuel₁ fuel₂ hf₁ hf₂ => le_antisymm ?_ zero_le⟩
  have hZb := extQueryBounded_bindEnv (B := Stamped I B)
    (install (outside (D ∪ E) owner C)) (ext_of_total (hZ κ z))
  exact (congrArg₂ Game.advantage
    (eval_exec_ucGTypedPushSystem G _ (routeAccess A) C _ κ z hZb
      (routeAccess_polyBounded hA κ C).isExtQueryBounded
      (extQueryBounded_globalPortCompose (hρ κ C) (hπ κ C)) hf₁)
    (eval_exec_ucGTypedPushSystem G _ (routeAccess S) C _ κ z hZb
      (routeAccess_polyBounded hS κ C).isExtQueryBounded
      (extQueryBounded_globalPortCompose (hρ κ C) (hφ κ C)) hf₂)).trans_le (hadv C Z pZ hZ κ z)

end ConcreteTransfers

/-! ### Fuel-timeout stepping and `k`-query probe sharpness -/

section FuelSharpness

/-- Unfold initialization and the initial `.start z` environment step of `ucGTypedPushSystem`. -/
theorem eval_run_ucGTypedPush_of_start {n : ℕ} {In Out NetQ NetR AdvQ AdvR ιG : Type}
    {GSpec : ιG → Type} (G : UC.GlobalSetup GSpec) (π : UC.GlobalProtocol n In Out NetQ NetR GSpec)
    (A : UC.GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR GSpec) (C : Finset (Fin n))
    (Z : UC.GlobalEnvironment n In Out AdvQ AdvR GSpec) (κ f : ℕ) (z : List Bool)
    {eOut e'} {out : Option Bool}
    (hstart : (ucGEnvComp Z κ).handle (.start z) .fresh = pure (eOut, e'))
    (hbody : ∀ sG ∈ (G κ).init.eval.support, ∀ sP ∈ (π κ C).init.eval.support,
      ∀ sA ∈ (A κ C).init.eval.support,
        (runFrom (ucGTypedPushSystem G π A C Z κ) f
          ((SchedulerState.initial z).stepEnv (ucGTypedPushSystem G π A C Z κ).wiring eOut)
          ⟨e', fun i => GPushRole.casesOn i sG (.idle sP) (.idle sA)⟩).eval.map (·.1.output) =
          PMF.pure out) :
    (run (ucGTypedPushSystem G π A C Z κ) z (f + 1)).eval = PMF.pure out := by
  rw [eval_run]
  refine PMF.bind_eq_pure_of_forall_mem_support fun _ hst => ?_
  rw [eval_init_ucGTypedPushSystem] at hst
  supp_cases hst with ⟨sG, hsG, sP, hsP, sA, hsA, rfl⟩
  rw [runFrom_succ_env_of_pure _ f rfl rfl hstart]
  exact hbody sG hsG sP hsP sA hsA

/-- Every execution path of `prog` makes at least `k` external oracle queries before returning
(private coin draws are unconstrained and do not count toward `k`). -/
@[expose] def HasMinExtQueries {ι α : Type} {spec : ι → Type} :
    ProbOracleComp spec α → ℕ → Prop
  | _, 0 => True
  | .pure _, _ + 1 => False
  | .liftBind (.inl _) cont, k + 1 => ∀ a, HasMinExtQueries (cont a) (k + 1)
  | .liftBind (.inr _) cont, k + 1 => ∀ r, HasMinExtQueries (cont r) k

/-- Re-indexing a global protocol's setup port preserves `HasMinExtQueries`. -/
private theorem hasMinExtQueries_bindTarget {n : ℕ} {X Y U V Q R : Type} {B : R → Type} (f : Q → R)
    {π : UC.GlobalProtocol n X Y U V (fun q => B (f q))} {κ k : ℕ} {C : Finset (Fin n)}
    {q : (Fin n × X) ⊕ U} {s : (π κ C).State}
    (h : HasMinExtQueries (((π κ C).handle q).run s) k) :
    HasMinExtQueries (((UC.GlobalPort.bindTarget (B := B) f π κ C).handle q).run s) k := by
  suffices ∀ {α : Type} (p : ProbOracleComp (fun x => B (f x)) α) {k : ℕ},
      HasMinExtQueries p k →
        HasMinExtQueries (ProbOracleComp.simulate (fun x => ProbOracleComp.query (f x)) p) k from
    this (((π κ C).handle q).run s) h
  intro α p k hp
  induction p using ProbOracleComp.induction generalizing k with
  | pure _ =>
    rw [ProbOracleComp.simulate_pure]
    cases k <;> exact hp
  | sample_bind m cont ih =>
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, ProbOracleComp.sample_unifFin]
    rw [ProbOracleComp.sample_unifFin] at hp
    cases k with
    | zero => simp [HasMinExtQueries]
    | succ _ => exact fun a => ih a (hp a)
  | query_bind x cont ih =>
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
    cases k with
    | zero => simp [HasMinExtQueries]
    | succ _ => exact fun r => ih r (hp r)

private theorem hasMinExtQueries_map {ι α β : Type} {spec : ι → Type} (f : α → β)
    {p : ProbOracleComp spec α} {k : ℕ} (hp : HasMinExtQueries p k) :
    HasMinExtQueries (f <$> p) k := by
  induction p generalizing k with
  | pure _ => cases k <;> exact hp
  | liftBind u cont ih =>
    cases k with
    | zero => trivial
    | succ k => cases u <;> exact fun a => ih a (hp a)

private theorem eval_run_gProtoNet_none {n : ℕ} {In Out NetQ NetR AdvQ AdvR ιG : Type}
    {GSpec : ιG → Type} {G : UC.GlobalSetup GSpec}
    {π : UC.GlobalProtocol n In Out NetQ NetR GSpec}
    {A : UC.GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR GSpec} {C : Finset (Fin n)}
    {Z : UC.GlobalEnvironment n In Out AdvQ AdvR GSpec} {κ k : ℕ}
    (sub : ProbOracleComp GSpec (UC.RoutedNetR Out NetR × (π κ C).State))
    (hsub : HasMinExtQueries sub k)
    {ts : SchedulerState (ucGEnvSig n In Out AdvQ AdvR GSpec)
      (ucGNodeSig n In Out NetQ NetR AdvQ AdvR GSpec)}
    {st : SystemState (ucGTypedPushSystem G π A C Z κ)}
    (ho : ts.output = none) (hh : ts.halted = ∅) :
    let S := ucGTypedPushSystem G π A C Z κ
    ((ucGProtoNetAction <$> UC.advance sub) >>= fun y =>
      runFrom S (2 * k + 1) (ts.stepNode S.wiring .proto y.1) (st.updateNode .proto y.2)).eval.map
        (·.1.output) = PMF.pure none := by
  intro S
  induction sub using OracleComp.induction generalizing k ts st with
  | pure r =>
    cases k with
    | zero =>
      rcases r with ⟨rr, sP'⟩
      simp only [UC.advance_pure, map_pure, pure_bind, ucGProtoNetAction, Nat.mul_zero,
        Nat.zero_add]
      exact eval_runFrom_node_one_none S _ (by simp [typed_push_simps, ho]) rfl
    | succ _ => exact hsub.elim
  | query_bind u cont ih =>
    rcases u with m | g
    · rw [UC.advance_sample, map_bind, bind_assoc, ProbComp.eval_bind, PMF.map_bind]
      refine PMF.bind_eq_pure_of_forall_mem_support fun a _ => ih a ?_ ho hh
      cases k with
      | zero => simp [HasMinExtQueries]
      | succ _ => exact hsub a
    · rw [UC.advance_query, map_pure, pure_bind]
      dsimp only [ucGProtoNetAction]
      cases k with
      | zero =>
        exact eval_runFrom_node_one_none S _ (by simp [typed_push_simps, ho]) rfl
      | succ k =>
        rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega]
        refine eval_runFrom_node_support_pure S (2 * k + 2) (by simp [typed_push_simps, ho]) rfl
          (by simp [typed_push_simps, hh]) fun _ hy => ?_
        simp only [S, ucGTypedPushSystem, gExecSystem, ucGSetupComp, bind_pure_comp,
          ProbComp.eval_map] at hy
        supp_cases hy with ⟨⟨r, sG'⟩, _, rfl⟩
        dsimp only
        rw [runFrom_succ_node S (2 * k + 1) (i := .proto) (input := ⟨.globalReply, ⟨g, r⟩⟩)
          (by simp [typed_push_simps, ho]) rfl (by simp [typed_push_simps, hh])]
        have hH : (S.comp .proto).handle ⟨.globalReply, ⟨g, r⟩⟩
            (((st.updateNode .proto (.waitingNet g cont)).updateNode .setup sG').node .proto) =
            ucGProtoNetAction <$> UC.advance (cont r) := by
          simp [S, ucGTypedPushSystem, gExecSystem, ucGProtoComp, SystemState.updateNode,
            Function.update]
        rw [hH]
        exact ih r (hsub r) (by simp [typed_push_simps, ho]) (by simp [typed_push_simps, hh])

/-- One-query global-setup probe sending corrupted-party input `.inl (i, x)` through the adversary
port and deciding `true`. -/
@[expose] def gAdvPartyProbeEnv {n : ℕ} {In Out NetQ NetR ιG : Type} {GSpec : ιG → Type}
    (i : Fin n) (x : In) :
    UC.GlobalEnvironment n In Out (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR) GSpec :=
  fun _ _ => (fun _ => true) <$> ProbOracleComp.query (.inl (.inr (.inl (i, x))))

/-- Timeout at fuel `2 * k + 4` on `gAdvPartyProbeEnv i x` whenever `π`'s handler for `.inl (i, x)`
makes at least `k` external setup queries on every path (and `i ∈ C` whenever `0 < k`; at `k = 0`
this holds unconditionally for every `G`, `π`, `C`, `i`, and `x`). -/
theorem eval_run_gAdvPartyProbe_none {n : ℕ} {In Out NetQ NetR ιG : Type} {GSpec : ιG → Type}
    (G : UC.GlobalSetup GSpec) (π : UC.GlobalProtocol n In Out NetQ NetR GSpec)
    (C : Finset (Fin n)) (i : Fin n) (x : In) (κ : ℕ) (z : List Bool) (k : ℕ)
    (hi : 0 < k → i ∈ C)
    (hstep : ∀ sP ∈ (π κ C).init.eval.support,
      HasMinExtQueries (((π κ C).handle (.inl (i, x))).run sP) k) :
    (run (ucGTypedPushSystem G π (UC.gDummyAdversary n _ _ _) C
      (gAdvPartyProbeEnv i x) κ) z (2 * k + 4)).eval = PMF.pure none := by
  let S := ucGTypedPushSystem G π (UC.gDummyAdversary n _ _ _) C (gAdvPartyProbeEnv i x) κ
  refine eval_run_ucGTypedPush_of_start G π _ C _ κ (2 * k + 3) z rfl fun _ _ sP hsP _ _ => ?_
  rw [runFrom_succ_node_of_pure S (2 * k + 2) (i := .adv) rfl rfl (Finset.notMem_empty _) rfl,
    runFrom_succ_node S (2 * k + 1) (i := .proto) rfl rfl (Finset.notMem_empty _)]
  have hsub : HasMinExtQueries
      (((UC.routeCorrupt C (π κ C)).handle (.inr (.inl (i, x)))).run sP) k := by
    cases k with
    | zero => simp [HasMinExtQueries]
    | succ k =>
      simp only [UC.routeCorrupt, UC.routeNet, hi (Nat.succ_pos k), ↓reduceIte, StateT.run_map]
      exact hasMinExtQueries_map (Prod.map Sum.inl id) (hstep sP hsP)
  exact eval_run_gProtoNet_none _ hsub rfl rfl

private theorem eval_gExec_map_true {n : ℕ} {In Out NetQ NetR AdvQ AdvR ιG α : Type}
    {GSpec : ιG → Type} (G : UC.GlobalSetup GSpec) (π : UC.GlobalProtocol n In Out NetQ NetR GSpec)
    (A : UC.GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR GSpec) (C : Finset (Fin n))
    (Z : UC.GlobalEnvironment n In Out AdvQ AdvR GSpec) (κ : ℕ) (z : List Bool)
    (p : ProbOracleComp _ α) (hZ : Z κ z = (fun _ => true) <$> p) :
    (UC.GlobalExec G π A C Z κ z).eval = PMF.pure true := by
  rw [UC.GlobalExec, hZ, Machine.run, Machine.link]
  simp only [Machine.runFrom_map, Functor.map_map, Prod.map_fst]
  rw [← map_bind, Machine.closeProgram_map, ProbComp.eval_map]
  exact PMF.map_const _ _

private theorem gAdvPartyProbeEnv_isQueryBounded {n : ℕ} {In Out NetQ NetR ιG : Type}
    {GSpec : ιG → Type} (i : Fin n) (x : In) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded
      (gAdvPartyProbeEnv (Out := Out) (NetQ := NetQ) (NetR := NetR) (GSpec := GSpec) i x κ z) 1 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)

/-- Assemble the 6-conjunct asymmetric `(1, 1, tR)` vs. `(1, 1, tI)` probe fuel-sharpness theorem
on `gAdvPartyProbeEnv i x₀` (`tI < tR`) from pathwise `HasMinExtQueries` lower bounds. -/
theorem probe_fuel_sharpness_of_minExtQueries {n : ℕ} {In Out NQ₁ NR₁ NQ₂ NR₂ ιG : Type}
    {GSpec : ιG → Type} (G : UC.GlobalSetup GSpec)
    (π : UC.GlobalProtocol n In Out NQ₁ NR₁ GSpec)
    (φ : UC.GlobalProtocol n In Out NQ₂ NR₂ GSpec)
    {i : Fin n} (x₀ : In) (κ : ℕ) (z : List Bool) (tR tI : ℕ) {fuel₁ fuel₂ : ℕ}
    (hlt : tI < tR) (hπ : (π κ {i}).IsExtQueryBounded tR) (hφ : (φ κ {i}).IsExtQueryBounded tI)
    (hRmin : ∀ sP ∈ (π κ {i}).init.eval.support,
      HasMinExtQueries (((π κ {i}).handle (.inl (i, x₀))).run sP) tR)
    (hImin : ∀ sP ∈ (φ κ {i}).init.eval.support,
      HasMinExtQueries (((φ κ {i}).handle (.inl (i, x₀))).run sP) tI)
    (hf₁ : fuel₁ < ucGPullBridgeFuel 1 1 tR) (hf₂ : fuel₂ < ucGPullBridgeFuel 1 1 tI) :
    let SR := ucGTypedPushSystem G π (UC.gDummyAdversary n _ _ _) {i} (gAdvPartyProbeEnv i x₀) κ
    let SI := ucGTypedPushSystem G φ (UC.gDummyAdversary n _ _ _) {i} (gAdvPartyProbeEnv i x₀) κ
    (run SR z fuel₁).eval none = 1 ∧ (run SR z (ucGPullBridgeFuel 1 1 tR)).eval none = 0 ∧
      (run SI z fuel₂).eval none = 1 ∧ (run SI z (ucGPullBridgeFuel 1 1 tI)).eval none = 0 ∧
      Game.advantage (exec SR z (2 * tR + 4)).eval (exec SI z (2 * tR + 4)).eval = 1 ∧
      Game.advantage (exec SR z (2 * tR + 5)).eval (exec SI z (2 * tI + 4)).eval = 1 := by
  dsimp only
  let SR := ucGTypedPushSystem G π (UC.gDummyAdversary n _ _ _) {i} (gAdvPartyProbeEnv i x₀) κ
  let SI := ucGTypedPushSystem G φ (UC.gDummyAdversary n _ _ _) {i} (gAdvPartyProbeEnv i x₀) κ
  have hfuel : ∀ k, ucGPullBridgeFuel 1 1 k = 2 * k + 5 := fun k => by
    simp only [ucGPullBridgeFuel]
    omega
  have hRnone : (run SR z (2 * tR + 4)).eval = PMF.pure none :=
    eval_run_gAdvPartyProbe_none G π {i} i x₀ κ z tR (fun _ => Finset.mem_singleton_self i) hRmin
  have hInone : (run SI z (2 * tI + 4)).eval = PMF.pure none :=
    eval_run_gAdvPartyProbe_none G φ {i} i x₀ κ z tI (fun _ => Finset.mem_singleton_self i) hImin
  have hZ1 := gAdvPartyProbeEnv_isQueryBounded (Out := Out) (NetQ := NQ₁) (NetR := NR₁)
    (GSpec := GSpec) i x₀ κ z
  have hZ2 := gAdvPartyProbeEnv_isQueryBounded (Out := Out) (NetQ := NQ₂) (NetR := NR₂)
    (GSpec := GSpec) i x₀ κ z
  have hRfull : (run SR z (2 * tR + 5)).eval = PMF.pure (some true) := by
    rw [eval_run_ucGTypedPushSystem G π _ {i} _ κ z hZ1
      (gDummyAdversary_isExtQueryBounded n _ _ GSpec κ {i}) hπ (hfuel tR).le,
      eval_gExec_map_true G π _ {i} _ κ z _ rfl, PMF.pure_map]
  have hImid : (run SI z (2 * tR + 4)).eval = PMF.pure (some true) := by
    rw [eval_run_ucGTypedPushSystem G φ _ {i} _ κ z hZ2
      (gDummyAdversary_isExtQueryBounded n _ _ GSpec κ {i}) hφ
      (by
        rw [hfuel]
        omega),
      eval_gExec_map_true G φ _ {i} _ κ z _ rfl, PMF.pure_map]
  have hIfull := eval_run_ucGTypedPushSystem_none_eq_zero G φ _ {i} _ κ z hZ2
    (gDummyAdversary_isExtQueryBounded n _ _ GSpec κ {i}) hφ le_rfl
  refine ⟨by
      rw [hfuel] at hf₁
      rw [eval_run_eq_pure_none_of_le SR z (by omega) hRnone, PMF.pure_apply_self],
    by
      rw [hfuel, hRfull]
      simp,
    by
      rw [hfuel] at hf₂
      rw [eval_run_eq_pure_none_of_le SI z (by omega) hInone, PMF.pure_apply_self],
    hIfull,
    by simpa [typedPushGame] using advantage_typedPushGame_of_eval_run_eq_pure hRnone hImid,
    by simpa [typedPushGame] using advantage_typedPushGame_of_eval_run_eq_pure hRfull hInone⟩

/-- `bindTarget` specialization of `probe_fuel_sharpness_of_minExtQueries` for port-indexed
protocols sharing a binding `f : Q → R`. -/
theorem probe_fuel_sharpness_bindTarget {n : ℕ} {In Out NQ₁ NR₁ NQ₂ NR₂ Q R : Type} {B : R → Type}
    (f : Q → R) (G : UC.GlobalSetup B)
    {π : UC.GlobalProtocol n In Out NQ₁ NR₁ (fun q => B (f q))}
    {φ : UC.GlobalProtocol n In Out NQ₂ NR₂ (fun q => B (f q))}
    {i : Fin n} (x₀ : In) (κ : ℕ) (z : List Bool) (tR tI : ℕ) {fuel₁ fuel₂ : ℕ}
    (hlt : tI < tR) (hπ : (π κ {i}).IsExtQueryBounded tR) (hφ : (φ κ {i}).IsExtQueryBounded tI)
    (hRmin : ∀ sP ∈ (π κ {i}).init.eval.support,
      HasMinExtQueries (((π κ {i}).handle (.inl (i, x₀))).run sP) tR)
    (hImin : ∀ sP ∈ (φ κ {i}).init.eval.support,
      HasMinExtQueries (((φ κ {i}).handle (.inl (i, x₀))).run sP) tI)
    (hf₁ : fuel₁ < ucGPullBridgeFuel 1 1 tR) (hf₂ : fuel₂ < ucGPullBridgeFuel 1 1 tI) :
    let SR := ucGTypedPushSystem G (UC.GlobalPort.bindTarget (B := B) f π)
      (UC.gDummyAdversary n _ _ _) {i} (gAdvPartyProbeEnv i x₀) κ
    let SI := ucGTypedPushSystem G (UC.GlobalPort.bindTarget (B := B) f φ)
      (UC.gDummyAdversary n _ _ _) {i} (gAdvPartyProbeEnv i x₀) κ
    (run SR z fuel₁).eval none = 1 ∧ (run SR z (ucGPullBridgeFuel 1 1 tR)).eval none = 0 ∧
      (run SI z fuel₂).eval none = 1 ∧ (run SI z (ucGPullBridgeFuel 1 1 tI)).eval none = 0 ∧
      Game.advantage (exec SR z (2 * tR + 4)).eval (exec SI z (2 * tR + 4)).eval = 1 ∧
      Game.advantage (exec SR z (2 * tR + 5)).eval (exec SI z (2 * tI + 4)).eval = 1 :=
  probe_fuel_sharpness_of_minExtQueries G _ _ x₀ κ z tR tI hlt
    (extQueryBounded_bindTarget (B := B) f hπ) (extQueryBounded_bindTarget (B := B) f hφ)
    (fun sP hsP => hasMinExtQueries_bindTarget (B := B) f (hRmin sP hsP))
    (fun sP hsP => hasMinExtQueries_bindTarget (B := B) f (hImin sP hsP)) hf₁ hf₂

end FuelSharpness

end Cslib.Crypto.Protocols.UC.TypedPush
