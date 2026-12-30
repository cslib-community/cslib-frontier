/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.ProgrammableROExecCut
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.GlobalSetupBridge
import CslibFrontier.Crypto.Protocols.UC.TypedPush.GlobalSetup
import CslibFrontier.Crypto.Protocols.UC.TypedPush.PartyOnly

/-!
# Typed-Push (`UC.TypedPush`) Lift of `ProgrammableRO`

Original library infrastructure (no cited theorem, no hardness assumption) lifting
`UC.ProgrammableRO` into `ucTypedPushSystem` and `ucGTypedPushSystem`. Quantifies strictly over
embedded pull-model wrappers, not arbitrary native push components; adversary-free separations hold
for all embedded `A`, `S` with no query bound. `progROFreshProgProto` makes at most `2` external
setup queries per activation (its fresh uniform sample is a private coin draw). No equivalence with
ITM UC [Canetti2020] or GUC [CanettiDPW2007] is claimed.

## Main results

* `progROReinstallProto_isExtQueryBounded_iff`: exact `2`-query characterization.
* `localProgROProto_typedPush_indistinguishableWithin`, `localProgRO_typedPush_execCut_runtime`,
  `localProgRO_typedPush_execCut`, `isPPT_real_exec_localProgRO_typedPush_execCut`,
  `isPPT_ideal_exec_indepTypedRO_typedPush_execCut`,
  `localProgRO_typedPush_drift_indistinguishableWithin`, `localProgRO_typedPush_drift_advantage_eq`:
  plain-UC realization, strict-PPT laws, and sharp `(card Val)⁻¹` drift bounds.
* `progROReinstall_typedPush_eq_reader`, `progROReinstall_typedPush_compose`,
  `isPPT_globalExec_progROReinstall_typedPush_of_fixedFinite`,
  `progRO_typedPush_auth_indep_within_one_eq_zero`,
  `progRO_typedPush_auth_freshProg_within_one_eq_zero`,
  `progRO_typedPush_auth_derangeProg_within_one_eq_zero`,
  `progRO_typedPush_reader_indepTypedRO_advantage_eq`,
  `progRO_typedPush_reader_freshProg_advantage_eq`,
  `progRO_typedPush_reader_derangeProg_advantage_eq`: shared `resource` realization, composition,
  fixed-finite strict-PPT law, and `1`-vs-`2` separations.
* `progROReinstall_typedPush_probe_fuel_sharpness`, `localProgRO_typedPush_fuel_sharpness`: exact
  fuel-timeout sharpness witnesses.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2.
* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007] (ePrint 2006/432).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC.GlobalPort
open Cslib.Crypto.Protocols.UC.ProgrammableRO
open scoped ENNReal NNReal

local notation "Pos" => Position
local notation:max "PRep " S:max X:max V:max => Reply S (fun _ : X => V)
local notation:max "PSt " S:max n:max X:max V:max =>
  Stamped (Position S n) (Reply S (fun _ : X => V))
local notation:max "PSt1 " S:max X:max V:max =>
  Stamped (Position S 1) (Reply S (fun _ : X => V))
local notation:max "PRes " n:max S:max V:max => resource n S (fun _ => V)

/-! ### Per-activation call budgets -/

section ProgBudgets

variable {n : ℕ} {Sid X Val : Type}

private theorem progROReaderProto_isBounded (t : Sid) (D : Set (Pos Sid n))
    (hp : ∀ i : Fin n, (⟨t, some i⟩ : Pos Sid n) ∈ D) (κ : ℕ) (C : Finset (Fin n)) :
    (progROReaderProto X Val t D hp κ C).IsBounded 1 :=
  ⟨.pure _ 1, fun
    | .inl _, _ => (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0
    | .inr _, _ => .pure _ 1⟩

private theorem progROReinstallProto_isBounded (t : Sid) (D : Set (Pos Sid n))
    (hc : (⟨t, none⟩ : Pos Sid n) ∈ D) (hp : ∀ i : Fin n, (⟨t, some i⟩ : Pos Sid n) ∈ D)
    (κ : ℕ) (C : Finset (Fin n)) :
    (progROReinstallProto X Val t D hc hp κ C).IsBounded 2 :=
  ⟨.pure _ 2, fun
    | .inl (i, x), _ => ((OracleComp.IsCostBounded.query (spec := probOracleSpec
        (Inside D (PRep Sid X Val))) (Sum.inr (⟨⟨t, some i⟩, hp i⟩, .read t x))).bind fun v =>
        (OracleComp.IsCostBounded.query (spec := probOracleSpec (Inside D (PRep Sid X Val)))
          (Sum.inr (⟨⟨t, none⟩, hc⟩, .program [⟨x, (v : Val)⟩]))).bind fun _ =>
          .pure _ 0).mono (by decide)
    | .inr _, _ => .pure _ 2⟩

/-- Exact external-query characterization of `progROReinstallProto` (`0 < n`, `Nonempty X`,
`Nonempty Val`). -/
theorem progROReinstallProto_isExtQueryBounded_iff [Nonempty X] [Nonempty Val] (hn : 0 < n)
    (t : Sid) (D : Set (Pos Sid n)) (hc : (⟨t, none⟩ : Pos Sid n) ∈ D)
    (hp : ∀ i : Fin n, (⟨t, some i⟩ : Pos Sid n) ∈ D) (κ : ℕ) (C : Finset (Fin n)) (q : ℕ) :
    (progROReinstallProto X Val t D hc hp κ C).IsExtQueryBounded q ↔ 2 ≤ q :=
  ⟨fun h => by
      obtain ⟨h1, hk1⟩ := OracleComp.IsCostBounded.liftBind_iff.mp
        (h (.inl (⟨0, hn⟩, Classical.arbitrary X)) ())
      obtain ⟨h2, _⟩ := OracleComp.IsCostBounded.liftBind_iff.mp (hk1 (Classical.arbitrary Val))
      simp only [Sum.elim_inr] at h1 h2
      omega,
    (progROReinstallProto_isBounded t D hc hp κ C).isExtQueryBounded.mono⟩

end ProgBudgets

/-! ### Plain-UC `localProgROProto` realization, `Profile.execCut`, and drift separation -/

section ProgPlainUC

variable {X Val : Type} [DecidableEq X] [Fintype Val] [Nonempty Val]

/-- Zero-error embedded typed-push realization of `indepTypedROFunc` by `localProgROProto`. -/
theorem localProgROProto_typedPush_indistinguishableWithin {Q R : Type}
    (A : UC.ExecAdversary 1 X Val Unit Unit Q R) {Resource : Type*}
    (Within : ℕ → Resource → UCTest 1 X Val Q R → Prop) {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hsuff : ∀ κ r t, Within κ r t → ∃ bZ tA,
      ProbOracleComp.IsQueryBounded (t.env κ t.aux) bZ ∧
        (A κ t.corrupted).IsExtQueryBounded tA ∧
        ucPullBridgeFuel bZ tA ≤ fuel₁ κ t.aux ∧ ucPullBridgeFuel bZ tA ≤ fuel₂ κ t.aux) :
    Game.IndistinguishableWithin (ucTypedPushGame (localProgROProto X Val) A fuel₁)
      (ucTypedPushGame (indepTypedROFunc X Val).toProtocol A fuel₂) Within 0 :=
  ucTypedPushGame_indistinguishableWithin
    (fun κ _ t _ => by
      dsimp only [ucGame]
      rw [eval_exec_localProgROProto, Game.advantage_self]
      exact le_rfl)
    (fun κ r t hw => match hsuff κ r t hw with | ⟨b, a, hZ, hA, hf₁, _⟩ => ⟨b, a, hZ, hA, hf₁⟩)
    (fun κ r t hw => match hsuff κ r t hw with | ⟨b, a, hZ, hA, _, hf₂⟩ => ⟨b, a, hZ, hA, hf₂⟩)

variable {Q R : Type} (party : UC.WordPort (Fin 1 × X) (Option Val))
  (back : UC.WordPort Unit Unit) (control : UC.WordPort Q R)

/-- Zero-error `RuntimeBudget` `Profile.execCut` lift of `localProgRO_execCut_concreteWitness`. -/
theorem localProgRO_typedPush_execCut_runtime (minCap : ℕ → ℕ)
    {A : UC.ExecAdversary 1 X Val Unit Unit Q R}
    (hA : (progROExecCutSource X Val party back control).Eligible control A) (κ : ℕ)
    (b : UC.Computational.RuntimeBudget) (C : Finset (Fin 1)) (Z : UC.Environment 1 X Val Q R)
    (draw : UC.Computational.Sampler)
    (htest : (progROExecCutRuntimeSource X Val party back control minCap).tester κ b A C Z draw)
    {tA : ℕ} {bZ : List Bool → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hAb : (A κ C).IsExtQueryBounded tA)
    (hZb : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z))
    (hf₁ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel₁ κ z)
    (hf₂ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel₂ κ z) :
    (progROExecCutRuntimeTarget X Val party back control minCap).adversary A ∧
      (progROExecCutRuntimeTarget X Val party back control minCap).tester κ b A C Z draw ∧
      Game.advantage
        (UC.Computational.sampled (fun κ' z => exec (ucTypedPushSystem (localProgROProto X Val)
          A C Z κ') z (fuel₁ κ' z)) draw κ)
        (UC.Computational.sampled (fun κ' z => exec (ucTypedPushSystem
          (indepTypedROFunc X Val).toProtocol A C Z κ') z (fuel₂ κ' z)) draw κ) = 0 := by
  have hw := localProgRO_execCut_concreteWitness X Val party back control minCap hA
  exact ⟨hw.eligible, hw.carry κ b C Z draw htest, le_antisymm
    ((congrArg₂ Game.advantage
      (ucTypedPushSampled_eq_sampled _ A C Z fuel₁ draw hAb fun z hz => ⟨bZ z, hZb z hz, hf₁ z hz⟩)
      (ucTypedPushSampled_eq_sampled _ A C Z fuel₂ draw hAb fun z hz => ⟨bZ z, hZb z hz, hf₂ z hz⟩))
      |>.trans_le (hw.bound κ b C Z draw htest)) zero_le⟩

/-- Asymptotic `Profile.execCut` lift of `localProgRO_execCut_witness`. -/
theorem localProgRO_typedPush_execCut {A : UC.ExecAdversary 1 X Val Unit Unit Q R}
    (hA : (progROExecCutSource X Val party back control).Eligible control A) :
    (progROExecCutTarget X Val party back control).Eligible control A ∧
      ∀ C Z, (progROExecCutSource X Val party back control).Tests party control A C Z →
        (progROExecCutTarget X Val party back control).Tests party control A C Z ∧
          ∀ {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA : ℕ → ℕ},
            (∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z)) →
            (∀ κ, (A κ C).IsExtQueryBounded (tA κ)) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z) →
            (∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₂ κ z) →
            UC.Computational.Close
              (fun κ z => exec (ucTypedPushSystem (localProgROProto X Val) A C Z κ) z (fuel₁ κ z))
              (fun κ z => exec (ucTypedPushSystem (indepTypedROFunc X Val).toProtocol A C Z κ) z
                (fuel₂ κ z)) := by
  have hw := localProgRO_execCut_witness X Val party back control hA
  exact ⟨hw.eligible, fun C Z hZ => ⟨hw.carry C Z hZ, fun hZb hAb hf₁ hf₂ =>
    typedPush_of_close_two_fuel (hw.close C Z hZ) hZb hAb hAb hf₁ hf₂⟩⟩

/-- Closed strict-PPT (`IsPPT encBool`) law for the fueled real `localProgROProto` run. -/
theorem isPPT_real_exec_localProgRO_typedPush_execCut (hdyad : ∃ k, Fintype.card Val = 2 ^ k)
    {A : UC.ExecAdversary 1 X Val Unit Unit Q R}
    (hA : (progROExecCutSource X Val party back control).Eligible control A) (C : Finset (Fin 1))
    {Z : UC.Environment 1 X Val Q R}
    (hZ : (progROExecCutSource X Val party back control).Tests party control A C Z)
    {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAb : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel κ z) :
    IsPPT Turing.MultiTapeTM.encBool fun κ z =>
      exec (ucTypedPushSystem (localProgROProto X Val) A C Z κ) z (fuel κ z) :=
  isPPT_typedPush_of_eq
    (isPPT_real_exec_localProgRO_execCut X Val party back hdyad control hA C hZ) hZb hAb hfuel

/-- Closed strict-PPT (`IsPPT encBool`) law for the fueled ideal `indepTypedROFunc` run. -/
theorem isPPT_ideal_exec_indepTypedRO_typedPush_execCut (hdyad : ∃ k, Fintype.card Val = 2 ^ k)
    {S : UC.ExecAdversary 1 X Val Unit Unit Q R}
    (hS : (progROExecCutTarget X Val party back control).Eligible control S) (C : Finset (Fin 1))
    {Z : UC.Environment 1 X Val Q R}
    (hZ : (progROExecCutTarget X Val party back control).Tests party control S C Z)
    {bZ fuel : ℕ → List Bool → ℕ} {tS : ℕ → ℕ}
    (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hSb : ∀ κ, (S κ C).IsExtQueryBounded (tS κ))
    (hfuel : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tS κ) ≤ fuel κ z) :
    IsPPT Turing.MultiTapeTM.encBool fun κ z =>
      exec (ucTypedPushSystem (indepTypedROFunc X Val).toProtocol S C Z κ) z (fuel κ z) :=
  isPPT_typedPush_of_eq
    (isPPT_ideal_exec_indepTypedRO_execCut X Val party back hdyad control hS C hZ) hZb hSb hfuel

/-- Sharp drift upper bound `(card Val)⁻¹` (strictly `< 1` when `2 ≤ Fintype.card Val`) in
`ucTypedPushGame`. -/
theorem localProgRO_typedPush_drift_indistinguishableWithin [DecidableEq Val] (x₀ : X) (v₀ v₁ : Val)
    (A : UC.ExecAdversary 1 X Val Unit Unit Q R) {Resource : Type*}
    (Within : ℕ → Resource → UCTest 1 X Val Q R → Prop) {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hsuff : ∀ κ r t, Within κ r t → ∃ bZ tA,
      ProbOracleComp.IsQueryBounded (t.env κ t.aux) bZ ∧
        (A κ t.corrupted).IsExtQueryBounded tA ∧
        ucPullBridgeFuel bZ tA ≤ fuel₁ κ t.aux ∧ ucPullBridgeFuel bZ tA ≤ fuel₂ κ t.aux) :
    Game.IndistinguishableWithin (ucTypedPushGame (localProgROProto X Val) A fuel₁)
      (ucTypedPushGame (localProgRODriftProto X Val x₀ v₀ v₁) A fuel₂) Within
      (fun _ _ => (Fintype.card Val : ℝ≥0)⁻¹) :=
  ucTypedPushGame_indistinguishableWithin
    (fun κ _ t _ => localProgROProto_drift_advantage_le X Val x₀ v₀ v₁ A t.corrupted t.env κ t.aux)
    (fun κ r t hw => match hsuff κ r t hw with | ⟨b, a, hZ, hA, hf₁, _⟩ => ⟨b, a, hZ, hA, hf₁⟩)
    (fun κ r t hw => match hsuff κ r t hw with | ⟨b, a, hZ, hA, _, hf₂⟩ => ⟨b, a, hZ, hA, hf₂⟩)

end ProgPlainUC

section ProgDrift

private theorem driftCheckEnv_partyOnly {X Val Q R : Type} [DecidableEq Val] (x₀ : X) (κ : ℕ)
    (z : List Bool) :
    ProbOracleComp.QueriesSatisfy (fun q => q.isLeft)
      (localProgRODriftCheckEnv X Val (AdvQ := Q) (AdvR := R) x₀ κ z) :=
  OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query rfl) fun _ =>
    OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query rfl) fun _ => .pure _

/-- Exact `(card Val)⁻¹` drift separation at minimal fuel `5`, for every `A` and `S`. -/
theorem localProgRO_typedPush_drift_advantage_eq {X Val Q R : Type} [DecidableEq X] [Fintype Val]
    [Nonempty Val] [DecidableEq Val] (x₀ : X) (v₀ v₁ : Val) (hv : v₁ ≠ v₀)
    (A S : UC.ExecAdversary 1 X Val Unit Unit Q R) (κ : ℕ) (z : List Bool)
    {fuel₁ fuel₂ : ℕ} (hf₁ : 5 ≤ fuel₁) (hf₂ : 5 ≤ fuel₂) :
    Game.advantage
      (exec (ucTypedPushSystem (localProgROProto X Val) A ∅
        (localProgRODriftCheckEnv X Val x₀) κ) z fuel₁).eval
      (exec (ucTypedPushSystem (localProgRODriftProto X Val x₀ v₀ v₁) S ∅
        (localProgRODriftCheckEnv X Val x₀) κ) z fuel₂).eval = (Fintype.card Val : ℝ≥0)⁻¹ := by
  have hp := ext_of_total
    (localProgRODriftCheckEnv_isQueryBounded X Val (AdvQ := Q) (AdvR := R) x₀ κ z)
  have hpo := driftCheckEnv_partyOnly (Val := Val) (Q := Q) (R := R) x₀ κ z
  rw [ucTypedPushSystem, ucTypedPushSystem,
    eval_exec_execSystem_of_partyOnly _ _ ∅ _ κ z A hpo hp hf₁,
    eval_exec_execSystem_of_partyOnly _ _ ∅ _ κ z S hpo hp hf₂]
  exact localProgROProto_drift_advantage_eq X Val x₀ v₀ v₁ hv A S κ z

end ProgDrift

/-! ### Shared `ProgrammableRO.resource` realization, PPT, and `1`-vs-`2` separations -/

section ProgGlobal

variable {n : ℕ} {Sid X Val : Type} [DecidableEq Sid] [DecidableEq X] [Fintype Val] [Nonempty Val]

/-- Exact execution equality between `progROReinstallProto` (`2`) and `progROReaderProto` (`1`). -/
theorem progROReinstall_typedPush_eq_reader (t : Sid) (D : Set (Pos Sid n))
    (hc : (⟨t, none⟩ : Pos Sid n) ∈ D) (hp : ∀ i : Fin n, (⟨t, some i⟩ : Pos Sid n) ∈ D)
    {Q R : Type} (A : UC.GlobalExecAdversary n X Val Unit Unit Q R (PSt Sid n X Val))
    (C : Finset (Fin n)) (Z : UC.GlobalEnvironment n X Val Q R (PSt Sid n X Val))
    {κ bZ tA fuel₁ fuel₂ : ℕ} (z : List Bool)
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hf₁ : ucGPullBridgeFuel bZ tA 2 ≤ fuel₁) (hf₂ : ucGPullBridgeFuel bZ tA 1 ≤ fuel₂) :
    (exec (ucGTypedPushSystem (PRes n Sid Val)
      (bindTarget (inside D) (progROReinstallProto X Val t D hc hp)) A C Z κ) z fuel₁).eval =
    (exec (ucGTypedPushSystem (PRes n Sid Val)
      (bindTarget (inside D) (progROReaderProto X Val t D hp)) A C Z κ) z fuel₂).eval := by
  have hb₁ := extQueryBounded_bindTarget (B := PSt Sid n X Val) (inside D)
    (progROReinstallProto_isBounded t D hc hp κ C).isExtQueryBounded
  have hb₂ := extQueryBounded_bindTarget (B := PSt Sid n X Val) (inside D)
    (progROReaderProto_isBounded t D hp κ C).isExtQueryBounded
  rw [eval_exec_ucGTypedPushSystem (PRes n Sid Val) _ A C Z κ z hZ hA hb₁ hf₁,
      eval_exec_ucGTypedPushSystem (PRes n Sid Val) _ A C Z κ z hZ hA hb₂ hf₂]
  exact globalExec_progROReinstall_eq_reader t D hc hp A C Z κ z

/-- Authenticated zero-error composition lift of `progROReinstall_compose`. -/
theorem progROReinstall_typedPush_compose {In Out NQ NR Aq Ar : Type} (t : Sid)
    (D E : Set (Pos Sid n)) (hc : (⟨t, none⟩ : Pos Sid n) ∈ D)
    (hp : ∀ i : Fin n, (⟨t, some i⟩ : Pos Sid n) ∈ D)
    (ρ : UC.GlobalHybridProtocol n In Out NQ NR X Val (Inside E (PRep Sid X Val)))
    {tρ : ℕ → ℕ} (hρ : ∀ κ C, (ρ κ C).IsExtQueryBounded (tρ κ))
    (A : ScopedAdv (D ∪ E) Position.party Aq Ar
      (UC.RoutedNetQ n In (NQ ⊕ UC.RoutedNetQ n X Unit))
      (UC.RoutedNetR Out (NR ⊕ UC.RoutedNetR Val Unit)) (PRep Sid X Val))
    {pA : Polynomial ℕ} (hA : A.PolyBounded pA) :
    ∃ (S : ScopedAdv (D ∪ E) Position.party Aq Ar
        (UC.RoutedNetQ n In (NQ ⊕ UC.RoutedNetQ n X Unit))
        (UC.RoutedNetR Out (NR ⊕ UC.RoutedNetR Val Unit)) (PRep Sid X Val))
      (pS : Polynomial ℕ), S.PolyBounded pS ∧ UC.SimPolyBound Polynomial.X pA pS ∧
      ∀ (C : Finset (Fin n)) (Z : UC.GlobalEnvironment n In Out Aq Ar
          (Inside (outside (D ∪ E) Position.party C) (PRep Sid X Val)))
        {pZ : Polynomial ℕ}, Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool) {fuel₁ fuel₂ : ℕ},
          ucGPullBridgeFuel (pZ.eval κ) (pA.eval κ) (max (tρ κ) 1 * 2) ≤ fuel₁ →
          ucGPullBridgeFuel (pZ.eval κ) (pS.eval κ) (max (tρ κ) 1) ≤ fuel₂ →
          Game.advantage
            (exec (ucGTypedPushSystem (PRes n Sid Val)
              (bindTarget (inside (D ∪ E)) (GlobalPort.compose ρ
                (progROReinstallProto X Val t D hc hp))) (routeAccess A) C
              (bindEnv (install (outside (D ∪ E) Position.party C)) Z) κ) z fuel₁).eval
            (exec (ucGTypedPushSystem (PRes n Sid Val)
              (bindTarget (inside (D ∪ E)) (GlobalPort.compose ρ
                (progROReaderProto X Val t D hp))) (routeAccess S) C
              (bindEnv (install (outside (D ∪ E) Position.party C)) Z) κ) z fuel₂).eval = 0 := by
  simpa only [show max 2 1 = 2 from rfl, max_self, Nat.mul_one] using
    typedPush_compose_auth_zero (progROReinstall_compose t D E hc hp ρ) hρ
      (fun κ C => (progROReinstallProto_isBounded t D hc hp κ C).isExtQueryBounded)
      (fun κ C => (progROReaderProto_isBounded t D hp κ C).isExtQueryBounded) A hA

/-- Strict-PPT (`IsPPT encBool`) law for fueled `progROReinstallProto` (fixed finite `X`). -/
theorem isPPT_globalExec_progROReinstall_typedPush_of_fixedFinite [Finite X]
    {encSid : Sid ↪ List Bool} {encX : X ↪ List Bool} {encVal : Val ↪ List Bool}
    {t : Sid} {D : Set (Pos Sid n)} (decSid : Turing.MultiTapeTM.Decoder encSid)
    (decX : Turing.MultiTapeTM.Decoder encX) (decVal : Turing.MultiTapeTM.Decoder encVal)
    (party : UC.WordPort (Fin n × X) (Option Val)) (back : UC.WordPort Unit Unit)
    {Q R : Type} (adv : UC.WordPort Q R) (hdyad : ∃ k, Fintype.card Val = 2 ^ k)
    (hc : (⟨t, none⟩ : Pos Sid n) ∈ D) (hp : ∀ i : Fin n, (⟨t, some i⟩ : Pos Sid n) ∈ D)
    {A : UC.GlobalExecAdversary n X Val Unit Unit Q R (PSt Sid n X Val)}
    {Z : UC.GlobalEnvironment n X Val Q R (PSt Sid n X Val)}
    (hA : A.IsPPT (UC.WordPort.sum party back) adv (progROGlobalInterface n decSid decX decVal))
    (hAR : Machine.IsReplyBounded A
      ((UC.WordInterface.net (UC.WordPort.sum party back)).sum
        (progROGlobalInterface n decSid decX decVal)) (UC.WordInterface.net adv))
    (hZ : Z.IsPPT party adv (progROGlobalInterface n decSid decX decVal)) (C : Finset (Fin n))
    {bZ fuel : ℕ → List Bool → ℕ} {tA : ℕ → ℕ}
    (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAb : ∀ κ, (A κ C).IsExtQueryBounded (tA κ))
    (hfuel : ∀ κ z, ucGPullBridgeFuel (bZ κ z) (tA κ) 2 ≤ fuel κ z) :
    IsPPT Turing.MultiTapeTM.encBool fun κ z =>
      exec (ucGTypedPushSystem (PRes n Sid Val)
        (bindTarget (inside D) (progROReinstallProto X Val t D hc hp)) A C Z κ) z (fuel κ z) :=
  (isPPT_globalExec_progROReinstall_of_fixedFinite t D decSid decX decVal party back adv hdyad
    hc hp hA hAR hZ C).congr fun κ z =>
      (eval_exec_ucGTypedPushSystem (PRes n Sid Val) _ A C Z κ z (hZb κ z) (hAb κ)
        (extQueryBounded_bindTarget (B := PSt Sid n X Val) (inside D)
          (progROReinstallProto_isBounded t D hc hp κ C).isExtQueryBounded) (hfuel κ z)).symm

private theorem progRO_within_one_lift (t : Sid) (D : Set (Pos Sid 1))
    (hp : ∀ i : Fin 1, (⟨t, some i⟩ : Pos Sid 1) ∈ D)
    (φ : UC.GlobalProtocol 1 X Val Unit Unit (Inside D (PRep Sid X Val)))
    (C : Finset (Fin 1)) (Z : UC.GlobalEnvironment 1 X Val (UC.RoutedNetQ 1 X Unit)
      (UC.RoutedNetR Val Unit) (PSt1 Sid X Val)) (κ : ℕ) (z : List Bool)
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) 1) {tφ fuel₁ fuel₂ : ℕ}
    (hφ : (φ κ C).IsExtQueryBounded tφ) (hf₁ : ucGPullBridgeFuel 1 1 1 ≤ fuel₁)
    (hf₂ : ucGPullBridgeFuel 1 1 tφ ≤ fuel₂)
    (hpull : UC.gAdvantage (PRes 1 Sid Val)
      (bindTarget (inside D) (progROReaderProto X Val t D hp)) (bindTarget (inside D) φ)
      (UC.gDummyAdversary 1 _ _ _) (UC.gDummyAdversary 1 _ _ _) C Z κ z = 0) :
    Game.advantage
      (exec (ucGTypedPushSystem (PRes 1 Sid Val)
        (bindTarget (inside D) (progROReaderProto X Val t D hp))
        (UC.gDummyAdversary 1 _ _ _) C Z κ) z fuel₁).eval
      (exec (ucGTypedPushSystem (PRes 1 Sid Val) (bindTarget (inside D) φ)
        (UC.gDummyAdversary 1 _ _ _) C Z κ) z fuel₂).eval = 0 := by
  have hD := gDummyAdversary_isExtQueryBounded 1 (UC.RoutedNetQ 1 X Unit)
    (UC.RoutedNetR Val Unit) (PSt1 Sid X Val) κ C
  rw [eval_exec_ucGTypedPushSystem (PRes 1 Sid Val) _ _ C Z κ z hZ hD
        (extQueryBounded_bindTarget (B := PSt1 Sid X Val) (inside D)
          (progROReaderProto_isBounded t D hp κ C).isExtQueryBounded) hf₁,
      eval_exec_ucGTypedPushSystem (PRes 1 Sid Val) _ _ C Z κ z hZ hD
        (extQueryBounded_bindTarget (B := PSt1 Sid X Val) (inside D) hφ) hf₂]
  exact hpull

/-- Query minimality (`q = 1`): `progROReaderProto` (`≥ 7`) vs. `indepTypedROFunc` (`≥ 5`). -/
theorem progRO_typedPush_auth_indep_within_one_eq_zero (t : Sid) (D : Set (Pos Sid 1))
    (hp : ∀ i : Fin 1, (⟨t, some i⟩ : Pos Sid 1) ∈ D) (C : Finset (Fin 1))
    (Z : UC.GlobalEnvironment 1 X Val (UC.RoutedNetQ 1 X Unit) (UC.RoutedNetR Val Unit)
      (PSt1 Sid X Val)) (κ : ℕ) (z : List Bool) (hZ : ProbOracleComp.IsQueryBounded (Z κ z) 1)
    {fuel₁ fuel₂ : ℕ} (hf₁ : ucGPullBridgeFuel 1 1 1 ≤ fuel₁)
    (hf₂ : ucGPullBridgeFuel 1 1 0 ≤ fuel₂) :
    Game.advantage
      (exec (ucGTypedPushSystem (PRes 1 Sid Val)
        (bindTarget (inside D) (progROReaderProto X Val t D hp))
        (UC.gDummyAdversary 1 _ _ _) C Z κ) z fuel₁).eval
      (exec (ucGTypedPushSystem (PRes 1 Sid Val)
        (bindTarget (inside D) ((indepTypedROFunc X Val).toGlobalProtocol (GSpec := Inside D _)))
        (UC.gDummyAdversary 1 _ _ _) C Z κ) z fuel₂).eval = 0 :=
  progRO_within_one_lift t D hp _ C Z κ z hZ
    (toGlobalProtocol_isExtQueryBounded_zero (indepTypedROFunc X Val) κ C) hf₁ hf₂
    (progRO_auth_indep_within_one_eq_zero t D hp C Z κ z hZ)

/-- Query minimality (`q = 1`): `progROReaderProto` (`≥ 7`) vs. `progROFreshProgProto` (`≥ 9`). -/
theorem progRO_typedPush_auth_freshProg_within_one_eq_zero (t : Sid) (D : Set (Pos Sid 1))
    (hc : (⟨t, none⟩ : Pos Sid 1) ∈ D) (hp : (⟨t, some 0⟩ : Pos Sid 1) ∈ D) (C : Finset (Fin 1))
    (Z : UC.GlobalEnvironment 1 X Val (UC.RoutedNetQ 1 X Unit) (UC.RoutedNetR Val Unit)
      (PSt1 Sid X Val)) (κ : ℕ) (z : List Bool) (hZ : ProbOracleComp.IsQueryBounded (Z κ z) 1)
    {fuel₁ fuel₂ : ℕ} (hf₁ : ucGPullBridgeFuel 1 1 1 ≤ fuel₁)
    (hf₂ : ucGPullBridgeFuel 1 1 2 ≤ fuel₂) :
    Game.advantage
      (exec (ucGTypedPushSystem (PRes 1 Sid Val)
        (bindTarget (inside D) (progROReaderProto X Val t D fun i => Fin.eq_zero i ▸ hp))
        (UC.gDummyAdversary 1 _ _ _) C Z κ) z fuel₁).eval
      (exec (ucGTypedPushSystem (PRes 1 Sid Val)
        (bindTarget (inside D) (progROFreshProgProto X Val t D hc hp))
        (UC.gDummyAdversary 1 _ _ _) C Z κ) z fuel₂).eval = 0 :=
  progRO_within_one_lift t D _ _ C Z κ z hZ
    (progROFreshProgProto_isExtQueryBounded X Val t D hc hp κ C) hf₁ hf₂
    (progRO_auth_freshProg_within_one_eq_zero t D hc hp C Z κ z hZ)

/-- Query minimality (`q = 1`): `progROReaderProto` (`≥ 7`) vs. `progRODerangeProgProto` (`≥ 9`). -/
theorem progRO_typedPush_auth_derangeProg_within_one_eq_zero (t : Sid) (D : Set (Pos Sid 1))
    (hc : (⟨t, none⟩ : Pos Sid 1) ∈ D) (hp : (⟨t, some 0⟩ : Pos Sid 1) ∈ D) (f : Val → Val)
    (C : Finset (Fin 1)) (Z : UC.GlobalEnvironment 1 X Val (UC.RoutedNetQ 1 X Unit)
      (UC.RoutedNetR Val Unit) (PSt1 Sid X Val)) (κ : ℕ) (z : List Bool)
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) 1) {fuel₁ fuel₂ : ℕ}
    (hf₁ : ucGPullBridgeFuel 1 1 1 ≤ fuel₁) (hf₂ : ucGPullBridgeFuel 1 1 2 ≤ fuel₂) :
    Game.advantage
      (exec (ucGTypedPushSystem (PRes 1 Sid Val)
        (bindTarget (inside D) (progROReaderProto X Val t D fun i => Fin.eq_zero i ▸ hp))
        (UC.gDummyAdversary 1 _ _ _) C Z κ) z fuel₁).eval
      (exec (ucGTypedPushSystem (PRes 1 Sid Val)
        (bindTarget (inside D) (progRODerangeProgProto X Val t D hc hp f))
        (UC.gDummyAdversary 1 _ _ _) C Z κ) z fuel₂).eval = 0 :=
  progRO_within_one_lift t D _ _ C Z κ z hZ
    (progRODerangeProgProto_isBounded X Val t D hc hp f κ C).isExtQueryBounded hf₁ hf₂
    (progRO_auth_derangeProg_within_one_eq_zero t D hc hp f C Z κ z hZ)

private theorem progRO_mismatch_lift [DecidableEq Val] (t : Sid) (x₀ : X) (D : Set (Pos Sid 1))
    (hp : ∀ i : Fin 1, (⟨t, some i⟩ : Pos Sid 1) ∈ D)
    (φ : UC.GlobalProtocol 1 X Val Unit Unit (Inside D (PRep Sid X Val))) {Q R : Type}
    (A S : UC.GlobalExecAdversary 1 X Val Unit Unit Q R (PSt1 Sid X Val))
    (κ : ℕ) (z : List Bool) {tφ fuel₁ fuel₂ : ℕ} {ε : ℝ≥0}
    (hφ : (φ κ ∅).IsExtQueryBounded tφ) (hf₁ : 7 ≤ fuel₁) (hf₂ : 2 * tφ + 5 ≤ fuel₂)
    (hpull : UC.gAdvantage (PRes 1 Sid Val)
      (bindTarget (inside D) (progROReaderProto X Val t D hp)) (bindTarget (inside D) φ)
      A S ∅ (progROMismatchEnv X Val t x₀) κ z = ε) :
    Game.advantage
      (exec (ucGTypedPushSystem (PRes 1 Sid Val)
        (bindTarget (inside D) (progROReaderProto X Val t D hp)) A ∅
        (progROMismatchEnv X Val t x₀) κ) z fuel₁).eval
      (exec (ucGTypedPushSystem (PRes 1 Sid Val) (bindTarget (inside D) φ) S ∅
        (progROMismatchEnv X Val t x₀) κ) z fuel₂).eval = ε := by
  have hno : ProbOracleComp.QueriesSatisfy (Sum.elim (fun q => q.isLeft) (fun _ => True))
      (progROMismatchEnv X Val (AdvQ := Q) (AdvR := R) t x₀ κ z) := by
    rw [progROMismatchEnv_eq]
    exact OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query rfl) fun _ =>
      OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.query trivial) fun _ => .pure _
  have hc (tP : ℕ) : OracleComp.IsCostBounded (ucGNoAdvCost tP)
      (progROMismatchEnv X Val (AdvQ := Q) (AdvR := R) t x₀ κ z) (2 * tP + 4) := by
    rw [progROMismatchEnv_eq]
    refine ((OracleComp.IsCostBounded.query (cost := ucGNoAdvCost tP) _).bind fun _ =>
      (OracleComp.IsCostBounded.query (cost := ucGNoAdvCost tP) _).bind fun _ =>
        .pure _ 0).mono ?_
    simp only [ucGNoAdvCost, Sum.elim_inr, Sum.elim_inl]
    omega
  rw [eval_exec_ucGTypedPushSystem_of_noAdv (PRes 1 Sid Val) _ A ∅ _ κ z hno (hc 1)
        (extQueryBounded_bindTarget (B := PSt1 Sid X Val) (inside D)
          (progROReaderProto_isBounded t D hp κ ∅).isExtQueryBounded) hf₁,
      eval_exec_ucGTypedPushSystem_of_noAdv (PRes 1 Sid Val) _ S ∅ _ κ z hno (hc tφ)
        (extQueryBounded_bindTarget (B := PSt1 Sid X Val) (inside D) hφ) (by omega)]
  exact hpull

/-- Exact `2`-query separation of `progROReaderProto` vs. `indepTypedROFunc` on `progROMismatchEnv`
at minimal fuels `7` and `5`, for all `A`, `S`. -/
theorem progRO_typedPush_reader_indepTypedRO_advantage_eq [DecidableEq Val] (t : Sid) (x₀ : X)
    (D : Set (Pos Sid 1)) (hp : ∀ i : Fin 1, (⟨t, some i⟩ : Pos Sid 1) ∈ D) {Q R : Type}
    (A S : UC.GlobalExecAdversary 1 X Val Unit Unit Q R (PSt1 Sid X Val))
    (κ : ℕ) (z : List Bool) {fuel₁ fuel₂ : ℕ} (hf₁ : 7 ≤ fuel₁) (hf₂ : 5 ≤ fuel₂) :
    Game.advantage
      (exec (ucGTypedPushSystem (PRes 1 Sid Val)
        (bindTarget (inside D) (progROReaderProto X Val t D hp)) A ∅
        (progROMismatchEnv X Val t x₀) κ) z fuel₁).eval
      (exec (ucGTypedPushSystem (PRes 1 Sid Val)
        (bindTarget (inside D) ((indepTypedROFunc X Val).toGlobalProtocol (GSpec := Inside D _)))
        S ∅ (progROMismatchEnv X Val t x₀) κ) z fuel₂).eval =
      1 - (Fintype.card Val : ℝ≥0)⁻¹ :=
  progRO_mismatch_lift t x₀ D hp _ A S κ z
    (toGlobalProtocol_isExtQueryBounded_zero (indepTypedROFunc X Val) κ ∅) hf₁ hf₂
    (gAdvantage_progROReader_indepTypedRO_eq t x₀ D hp A S κ z)

/-- Exact `2`-query separation of `progROReaderProto` vs. `progROFreshProgProto` on
`progROMismatchEnv` at minimal fuels `7` and `9`, for all `A`, `S`. -/
theorem progRO_typedPush_reader_freshProg_advantage_eq [DecidableEq Val] (t : Sid) (x₀ : X)
    (D : Set (Pos Sid 1)) (hc : (⟨t, none⟩ : Pos Sid 1) ∈ D) (hp : (⟨t, some 0⟩ : Pos Sid 1) ∈ D)
    {Q R : Type} (A S : UC.GlobalExecAdversary 1 X Val Unit Unit Q R (PSt1 Sid X Val))
    (κ : ℕ) (z : List Bool) {fuel₁ fuel₂ : ℕ} (hf₁ : 7 ≤ fuel₁) (hf₂ : 9 ≤ fuel₂) :
    Game.advantage
      (exec (ucGTypedPushSystem (PRes 1 Sid Val)
        (bindTarget (inside D) (progROReaderProto X Val t D fun i => Fin.eq_zero i ▸ hp)) A ∅
        (progROMismatchEnv X Val t x₀) κ) z fuel₁).eval
      (exec (ucGTypedPushSystem (PRes 1 Sid Val)
        (bindTarget (inside D) (progROFreshProgProto X Val t D hc hp)) S ∅
        (progROMismatchEnv X Val t x₀) κ) z fuel₂).eval =
      1 - (Fintype.card Val : ℝ≥0)⁻¹ :=
  progRO_mismatch_lift t x₀ D _ _ A S κ z
    (progROFreshProgProto_isExtQueryBounded X Val t D hc hp κ ∅) hf₁ hf₂
    (gAdvantage_progROReader_freshProg_eq t x₀ D hc hp A S κ z)

/-- Exact-`1` `2`-query separation of `progROReaderProto` vs. `progRODerangeProgProto` on
`progROMismatchEnv` at minimal fuels `7` and `9`, for any fixed-point-free `f` and all `A`, `S`. -/
theorem progRO_typedPush_reader_derangeProg_advantage_eq [DecidableEq Val] (t : Sid) (x₀ : X)
    (D : Set (Pos Sid 1)) (hc : (⟨t, none⟩ : Pos Sid 1) ∈ D) (hp : (⟨t, some 0⟩ : Pos Sid 1) ∈ D)
    (f : Val → Val) (hf : ∀ v, f v ≠ v) {Q R : Type}
    (A S : UC.GlobalExecAdversary 1 X Val Unit Unit Q R (PSt1 Sid X Val))
    (κ : ℕ) (z : List Bool) {fuel₁ fuel₂ : ℕ} (hf₁ : 7 ≤ fuel₁) (hf₂ : 9 ≤ fuel₂) :
    Game.advantage
      (exec (ucGTypedPushSystem (PRes 1 Sid Val)
        (bindTarget (inside D) (progROReaderProto X Val t D fun i => Fin.eq_zero i ▸ hp)) A ∅
        (progROMismatchEnv X Val t x₀) κ) z fuel₁).eval
      (exec (ucGTypedPushSystem (PRes 1 Sid Val)
        (bindTarget (inside D) (progRODerangeProgProto X Val t D hc hp f)) S ∅
        (progROMismatchEnv X Val t x₀) κ) z fuel₂).eval = 1 :=
  progRO_mismatch_lift t x₀ D _ _ A S κ z
    (progRODerangeProgProto_isBounded X Val t D hc hp f κ ∅).isExtQueryBounded hf₁ hf₂
    (gAdvantage_progROReader_derangeProg_eq t x₀ D hc hp f hf A S κ z)

end ProgGlobal

/-! ### Exact fuel-timeout sharpness witnesses -/

section ProgSharpness

/-- **Exact `(1, 1, 2)` vs. `(1, 1, 1)` probe fuel sharpness (`9` vs. `8` and `7` vs. `6`).** -/
theorem progROReinstall_typedPush_probe_fuel_sharpness {n : ℕ} {Sid X Val : Type}
    [DecidableEq Sid] [DecidableEq X] [Fintype Val] [Nonempty Val] (t : Sid) (i : Fin n) (x₀ : X)
    (D : Set (Pos Sid n)) (hc : (⟨t, none⟩ : Pos Sid n) ∈ D)
    (hp : ∀ j : Fin n, (⟨t, some j⟩ : Pos Sid n) ∈ D) (κ : ℕ) (z : List Bool)
    {fuel₁ fuel₂ : ℕ} (hf₁ : fuel₁ < ucGPullBridgeFuel 1 1 2)
    (hf₂ : fuel₂ < ucGPullBridgeFuel 1 1 1) :
    let SR := ucGTypedPushSystem (PRes n Sid Val)
      (bindTarget (inside D) (progROReinstallProto X Val t D hc hp))
      (UC.gDummyAdversary n _ _ _) {i} (gAdvPartyProbeEnv i x₀) κ
    let SI := ucGTypedPushSystem (PRes n Sid Val)
      (bindTarget (inside D) (progROReaderProto X Val t D hp))
      (UC.gDummyAdversary n _ _ _) {i} (gAdvPartyProbeEnv i x₀) κ
    (run SR z fuel₁).eval none = 1 ∧ (run SR z (ucGPullBridgeFuel 1 1 2)).eval none = 0 ∧
      (run SI z fuel₂).eval none = 1 ∧ (run SI z (ucGPullBridgeFuel 1 1 1)).eval none = 0 ∧
      Game.advantage (exec SR z 8).eval (exec SI z 8).eval = 1 ∧
      Game.advantage (exec SR z 9).eval (exec SI z 6).eval = 1 := by
  simpa only [Nat.reduceMul, Nat.reduceAdd] using
    probe_fuel_sharpness_bindTarget (B := PSt Sid n X Val) (inside D) (PRes n Sid Val)
      x₀ κ z 2 1 (by decide) (progROReinstallProto_isBounded t D hc hp κ {i}).isExtQueryBounded
      (progROReaderProto_isBounded t D hp κ {i}).isExtQueryBounded (fun _ _ _ _ => trivial)
      (fun _ _ _ => trivial) hf₁ hf₂

/-- **Exact plain-UC fuel sharpness (`5` vs. `4`)** on `localProgRODriftCheckEnv x₀` at `C = ∅`. -/
theorem localProgRO_typedPush_fuel_sharpness {X Val Q R : Type} [DecidableEq X] [Fintype Val]
    [Nonempty Val] [DecidableEq Val] (x₀ : X) (A : UC.ExecAdversary 1 X Val Unit Unit Q R)
    (κ : ℕ) (z : List Bool) {fuel : ℕ} (hf : fuel < 5) :
    let S := ucTypedPushSystem (localProgROProto X Val) A ∅ (localProgRODriftCheckEnv X Val x₀) κ
    (run S z fuel).eval none = 1 ∧ (run S z 5).eval none = 0 := by
  refine ⟨?_, ?_⟩
  · rw [ucTypedPushSystem, eval_run_execSystem_party_party_eq_none _ _ ∅ κ rfl hf,
      PMF.pure_apply_self]
  · rw [ucTypedPushSystem, eval_run_execSystem_of_partyOnly _ _ ∅ _ κ z A (fuel := 5)
      (driftCheckEnv_partyOnly x₀ κ z)
      (ext_of_total (localProgRODriftCheckEnv_isQueryBounded X Val x₀ κ z)) le_rfl, PMF.map_apply]
    simp

end ProgSharpness

/-! ### Closed non-vacuity witnesses -/

-- Witness: closed plain-UC drift sharpness (`1/2` on `Bool`) and `5`-vs-`4` timeout witness.
private example (A S : UC.ExecAdversary 1 Bool Bool Unit Unit Unit Unit) :
    Game.advantage
      (exec (ucTypedPushSystem (localProgROProto Bool Bool) A ∅
        (localProgRODriftCheckEnv Bool Bool false) 0) [] 5).eval
      (exec (ucTypedPushSystem (localProgRODriftProto Bool Bool false false true) S ∅
        (localProgRODriftCheckEnv Bool Bool false) 0) [] 5).eval = 1 / 2 ∧
      (run (ucTypedPushSystem (localProgROProto Bool Bool) A ∅
        (localProgRODriftCheckEnv Bool Bool false) 0) [] 4).eval none = 1 := by
  refine ⟨?_, (localProgRO_typedPush_fuel_sharpness false A 0 [] (by decide)).1⟩
  rw [localProgRO_typedPush_drift_advantage_eq false false true (by decide) A S 0 [] le_rfl le_rfl]
  norm_num

-- Witness: split mismatch theorems instantiate at `Val = Unit` (`card = 1`, no derangement) and
-- without `⟨(), none⟩ ∈ D` for `indepTypedROFunc`, plus `Val = Bool` with `Bool.not`.
private example :
    let D₀ : Set (Pos Unit 1) := {⟨(), some 0⟩}
    let hp₀ : ∀ i : Fin 1, (⟨(), some i⟩ : Pos Unit 1) ∈ D₀ := fun i => by
      simp [D₀, Fin.eq_zero i]
    let DU := UC.gDummyAdversary 1 (UC.RoutedNetQ 1 Unit Unit) (UC.RoutedNetR Unit Unit)
      (PSt1 Unit Unit Unit)
    let DB := UC.gDummyAdversary 1 (UC.RoutedNetQ 1 Bool Unit) (UC.RoutedNetR Bool Unit)
      (PSt1 Unit Bool Bool)
    Game.advantage
        (exec (ucGTypedPushSystem (PRes 1 Unit Unit)
          (bindTarget (inside D₀) (progROReaderProto Unit Unit () D₀ hp₀)) DU ∅
          (progROMismatchEnv Unit Unit () ()) 0) [] 7).eval
        (exec (ucGTypedPushSystem (PRes 1 Unit Unit)
          (bindTarget (inside D₀)
            ((indepTypedROFunc Unit Unit).toGlobalProtocol (GSpec := Inside D₀ _))) DU ∅
          (progROMismatchEnv Unit Unit () ()) 0) [] 5).eval = 0 ∧
      Game.advantage
        (exec (ucGTypedPushSystem (PRes 1 Unit Unit)
          (bindTarget (inside Set.univ)
            (progROReaderProto Unit Unit () Set.univ fun _ => trivial)) DU ∅
          (progROMismatchEnv Unit Unit () ()) 0) [] 7).eval
        (exec (ucGTypedPushSystem (PRes 1 Unit Unit)
          (bindTarget (inside Set.univ)
            (progROFreshProgProto Unit Unit () Set.univ trivial trivial)) DU ∅
          (progROMismatchEnv Unit Unit () ()) 0) [] 9).eval = 0 ∧
      Game.advantage
        (exec (ucGTypedPushSystem (PRes 1 Unit Bool)
          (bindTarget (inside Set.univ)
            (progROReaderProto Bool Bool () Set.univ fun _ => trivial)) DB ∅
          (progROMismatchEnv Bool Bool () false) 0) [] 7).eval
        (exec (ucGTypedPushSystem (PRes 1 Unit Bool)
          (bindTarget (inside Set.univ)
            (progRODerangeProgProto Bool Bool () Set.univ trivial trivial Bool.not)) DB ∅
          (progROMismatchEnv Bool Bool () false) 0) [] 9).eval = 1 := by
  refine ⟨?_, ?_, progRO_typedPush_reader_derangeProg_advantage_eq () false Set.univ trivial trivial
    Bool.not (by decide) _ _ 0 [] le_rfl le_rfl⟩
  · simpa using progRO_typedPush_reader_indepTypedRO_advantage_eq (Val := Unit) () ()
      {⟨(), some 0⟩} (fun i => by simp [Fin.eq_zero i])
      (UC.gDummyAdversary 1 _ _ _) (UC.gDummyAdversary 1 _ _ _) 0 [] le_rfl le_rfl
  · simpa using progRO_typedPush_reader_freshProg_advantage_eq (Val := Unit) () () Set.univ trivial
      trivial (UC.gDummyAdversary 1 _ _ _) (UC.gDummyAdversary 1 _ _ _) 0 [] le_rfl le_rfl

end Cslib.Crypto.Protocols.UC.TypedPush
