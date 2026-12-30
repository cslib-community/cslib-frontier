/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.ProgrammableROExecCut
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.TypedPush.Bridge

/-!
# Typed-Push (`UC.TypedPush`) Lift of `ProgrammableRO`

Original library infrastructure (no cited theorem, no hardness assumption) lifting
`UC.ProgrammableRO` into `ucTypedPushSystem` and `ucGTypedPushSystem`. Quantifies strictly over
embedded pull-model wrappers, not arbitrary native push components; adversary-free separations hold
for all embedded `A`, `S` with no query bound. `progROFreshProgProto` has a `3`-call total bound and
a tight `2`-query external bound. No equivalence with ITM UC [Canetti2020] or GUC [CanettiDPW2007]
is claimed.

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

private theorem isQueryBounded_read {Sid X Val : Type} [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] (sid : Sid) (x : X)
    (s : UC.ProgrammableRO.State (X := X) Sid (fun _ => Val)) :
    (UC.ProgrammableRO.read (X := X) (V := fun _ => Val) sid x s).IsQueryBounded 1 := by
  cases h : s.cells sid x with
  | some v =>
    rw [UC.ProgrammableRO.read_hit sid x s v h]
    exact .pure _ 1
  | none =>
    rw [UC.ProgrammableRO.read_miss sid x s h]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _))

/-! ### Per-activation call budgets -/

section ProgBudgets

variable {n : ℕ} {Sid X Val : Type} [DecidableEq X] [Fintype Val] [Nonempty Val]

/-- `(indepTypedROFunc X Val).toProtocol` makes at most `1` total call per activation. -/
theorem indepTypedROFunc_isBounded (κ : ℕ) (C : Finset (Fin 1)) :
    ((indepTypedROFunc X Val).toProtocol κ C).IsBounded 1 :=
  ⟨.pure _ 1, fun
    | .inl (_, x), s => Machine.isQueryBounded_sample
        ((OracleComp.isCostBounded_map_iff _ _ _).mpr (isQueryBounded_read () x s))
    | .inr _, _ => .pure _ 1⟩

/-- `localProgROProto X Val` makes at most `1` total call per activation. -/
theorem localProgROProto_isBounded (κ : ℕ) (C : Finset (Fin 1)) :
    (localProgROProto X Val κ C).IsBounded 1 :=
  isBounded_hybridClose_liftQuery _ _ rfl rfl (fun _ _ _ => rfl) (fun _ _ => rfl) fun x s =>
    Machine.isQueryBounded_sample (isQueryBounded_read () x s)

/-- `localProgRODriftProto X Val x₀ v₀ v₁` makes at most `1` total call per activation. -/
theorem localProgRODriftProto_isBounded [DecidableEq Val] (x₀ : X) (v₀ v₁ : Val)
    (κ : ℕ) (C : Finset (Fin 1)) :
    (localProgRODriftProto X Val x₀ v₀ v₁ κ C).IsBounded 1 :=
  isBounded_hybridClose_liftQuery _ _ rfl rfl (fun _ _ _ => rfl) (fun _ _ => rfl) fun x s => by
    refine Machine.isQueryBounded_sample (((isQueryBounded_read () x s).bind fun ⟨_, _⟩ => ?_).mono
      (Nat.add_zero 1).le)
    dsimp only
    split_ifs <;> exact .pure _ 0

omit [DecidableEq X] [Fintype Val] [Nonempty Val] in
/-- `progROReaderProto` makes at most `1` total call per activation. -/
theorem progROReaderProto_isBounded (t : Sid) (D : Set (Pos Sid n))
    (hp : ∀ i : Fin n, (⟨t, some i⟩ : Pos Sid n) ∈ D) (κ : ℕ) (C : Finset (Fin n)) :
    (progROReaderProto X Val t D hp κ C).IsBounded 1 :=
  ⟨.pure _ 1, fun | .inl _, _ => isCostBounded_seq_one _ _ | .inr _, _ => .pure _ 1⟩

omit [DecidableEq X] [Fintype Val] [Nonempty Val] in
/-- `progROReinstallProto` makes at most `2` total calls per activation. -/
theorem progROReinstallProto_isBounded (t : Sid) (D : Set (Pos Sid n))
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

omit [DecidableEq X] [Fintype Val] in
/-- Exact external-query characterization of `progROReinstallProto` (`0 < n`, `Nonempty X`). -/
theorem progROReinstallProto_isExtQueryBounded_iff [Nonempty X] (hn : 0 < n) (t : Sid)
    (D : Set (Pos Sid n)) (hc : (⟨t, none⟩ : Pos Sid n) ∈ D)
    (hp : ∀ i : Fin n, (⟨t, some i⟩ : Pos Sid n) ∈ D) (κ : ℕ) (C : Finset (Fin n)) (q : ℕ) :
    (progROReinstallProto X Val t D hc hp κ C).IsExtQueryBounded q ↔ 2 ≤ q :=
  ⟨fun h => two_le_of_isQueryBounded_seq_two (h (.inl (⟨0, hn⟩, Classical.arbitrary X)) ())
      (Classical.arbitrary Val),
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
  typedPush_sameAdv_indistinguishableWithin A
    (fun κ _ t _ => by
      dsimp only [ucGame]
      rw [eval_exec_localProgROProto, Game.advantage_self]
      exact le_rfl) hsuff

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
    (typedPush_sampled_advantage_le (hw.bound κ b C Z draw htest) hZb hAb hAb hf₁ hf₂) zero_le⟩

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
    typedPush_close_two_fuel (hw.close C Z hZ) hZb hAb hAb hf₁ hf₂⟩⟩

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
  (isPPT_real_exec_localProgRO_execCut X Val party back hdyad control hA C hZ).congr fun κ z =>
    (eval_exec_ucTypedPushSystem _ A C Z κ z (hZb κ z) (hAb κ) (hfuel κ z)).symm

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
  (isPPT_ideal_exec_indepTypedRO_execCut X Val party back hdyad control hS C hZ).congr fun κ z =>
    (eval_exec_ucTypedPushSystem _ S C Z κ z (hZb κ z) (hSb κ) (hfuel κ z)).symm

/-- Sharp `< 1` drift upper bound `(card Val)⁻¹` in `ucTypedPushGame`. -/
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
  typedPush_sameAdv_indistinguishableWithin A
    (fun κ _ t _ => localProgROProto_drift_advantage_le X Val x₀ v₀ v₁ A t.corrupted t.env κ t.aux)
    hsuff

end ProgPlainUC

section ProgDrift

private def driftCheckParty {X Val : Type} [DecidableEq Val] (x₀ : X) :
    ProbOracleComp (UC.partySpec 1 X Val) Bool := do
  let r₁ ← ProbOracleComp.query (spec := UC.partySpec 1 X Val) ((0 : Fin 1), x₀)
  let r₂ ← ProbOracleComp.query (spec := UC.partySpec 1 X Val) ((0 : Fin 1), x₀)
  return decide (r₁ = r₂)

private theorem driftCheckEnv_eq_lift {X Val Q R : Type} [DecidableEq Val] (x₀ : X) (κ : ℕ)
    (z : List Bool) :
    localProgRODriftCheckEnv X Val (AdvQ := Q) (AdvR := R) x₀ κ z =
      liftPartyOnly (driftCheckParty x₀) := by
  simp only [localProgRODriftCheckEnv, driftCheckParty, liftPartyOnly, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure]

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
  have hp : ProbOracleComp.IsQueryBounded (driftCheckParty (Val := Val) x₀) 2 :=
    isCostBounded_seq_two (spec := UC.partySpec 1 X Val) ((0 : Fin 1), x₀) (fun _ => (0, x₀))
      (fun r₁ r₂ => decide (r₁ = r₂)) fun _ => le_rfl
  rw [eval_exec_ucTypedPush_of_partyOnly _ A ∅ _ κ z _ (driftCheckEnv_eq_lift x₀ κ z) hp hf₁,
      eval_exec_ucTypedPush_of_partyOnly _ S ∅ _ κ z _ (driftCheckEnv_eq_lift x₀ κ z) hp hf₂]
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
          ucGPullBridgeFuel (pZ.eval κ) (pA.eval κ) (max (tρ κ) 1 * max 2 1) ≤ fuel₁ →
          ucGPullBridgeFuel (pZ.eval κ) (pS.eval κ) (max (tρ κ) 1 * max 1 1) ≤ fuel₂ →
          Game.advantage
            (exec (ucGTypedPushSystem (PRes n Sid Val)
              (bindTarget (inside (D ∪ E)) (GlobalPort.compose ρ
                (progROReinstallProto X Val t D hc hp))) (routeAccess A) C
              (bindEnv (install (outside (D ∪ E) Position.party C)) Z) κ) z fuel₁).eval
            (exec (ucGTypedPushSystem (PRes n Sid Val)
              (bindTarget (inside (D ∪ E)) (GlobalPort.compose ρ
                (progROReaderProto X Val t D hp))) (routeAccess S) C
              (bindEnv (install (outside (D ∪ E) Position.party C)) Z) κ) z fuel₂).eval = 0 :=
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

omit [DecidableEq Sid] [DecidableEq X] [Fintype Val] [Nonempty Val] in
private def progROMismatchPG [DecidableEq Val] (t : Sid) (x₀ : X) :
    ProbOracleComp (UC.partySpec 1 X Val ⊕ₒ PSt Sid 1 X Val) Bool := do
  let r₁ : Option Val ← ProbOracleComp.query
    (spec := UC.partySpec 1 X Val ⊕ₒ PSt Sid 1 X Val) (.inl (0, x₀))
  let r₂ : Val ← ProbOracleComp.query
    (spec := UC.partySpec 1 X Val ⊕ₒ PSt Sid 1 X Val) (.inr (.environment, .read t x₀))
  return decide (r₁ = some r₂)

omit [DecidableEq Sid] [DecidableEq X] [Fintype Val] [Nonempty Val] in
private theorem progROMismatchEnv_eq_lift [DecidableEq Val] {Q R : Type} (t : Sid) (x₀ : X)
    (κ : ℕ) (z : List Bool) :
    progROMismatchEnv X Val t x₀ (AdvQ := Q) (AdvR := R) κ z =
      liftPartyGlobal (progROMismatchPG t x₀) := by
  rw [progROMismatchEnv_eq]
  simp only [progROMismatchPG, liftPartyGlobal, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query]
  refine (congrArg _ (funext fun r₁ => ?_)).symm
  refine (ProbOracleComp.simulate_bind _
    (ProbOracleComp.query (spec := UC.partySpec 1 X Val ⊕ₒ PSt1 Sid X Val)
      (.inr (.environment, .read t x₀))) (fun (r₂ : Val) => pure (decide (r₁ = some r₂)))).trans ?_
  rw [ProbOracleComp.simulate_query]
  simp only [ProbOracleComp.simulate_pure]

omit [DecidableEq Sid] [DecidableEq X] [Fintype Val] [Nonempty Val] in
private theorem progROMismatchPG_cost [DecidableEq Val] (t : Sid) (x₀ : X) (tP : ℕ) :
    OracleComp.IsCostBounded (noAdvEnvCost tP) (progROMismatchPG (Val := Val) t x₀) (2 * tP + 4) :=
  (isCostBounded_seq_two (w := noAdvEnvCost tP) (spec := UC.partySpec 1 X Val ⊕ₒ PSt1 Sid X Val)
    (c₂ := 2) (.inl (0, x₀)) (fun _ => .inr (.environment, .read t x₀))
    (fun (r₁ : Option Val) (r₂ : Val) => decide (r₁ = some r₂)) fun _ => le_rfl).mono (by
      simp only [noAdvEnvCost]
      omega)

/-- Query minimality (`q = 1`) for `progROReaderProto` vs. ideal, fresh, and deranged (`7`/`5`/`9`).
-/
theorem progRO_typedPush_auth_within_one_eq_zero (t : Sid) (D : Set (Pos Sid 1))
    (hc : (⟨t, none⟩ : Pos Sid 1) ∈ D) (hp : (⟨t, some 0⟩ : Pos Sid 1) ∈ D) (f : Val → Val)
    (C : Finset (Fin 1)) (Z : UC.GlobalEnvironment 1 X Val (UC.RoutedNetQ 1 X Unit)
      (UC.RoutedNetR Val Unit) (PSt1 Sid X Val)) (κ : ℕ) (z : List Bool)
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) 1) {fR fI fF : ℕ}
    (hfR : ucGPullBridgeFuel 1 1 1 ≤ fR) (hfI : ucGPullBridgeFuel 1 1 0 ≤ fI)
    (hfF : ucGPullBridgeFuel 1 1 2 ≤ fF) :
    let G := PRes 1 Sid Val
    let DAdv := UC.gDummyAdversary 1 (UC.RoutedNetQ 1 X Unit) (UC.RoutedNetR Val Unit) _
    let rR := (exec (ucGTypedPushSystem G (bindTarget (inside D)
      (progROReaderProto X Val t D fun i => Fin.eq_zero i ▸ hp)) DAdv C Z κ) z fR).eval
    Game.advantage rR (exec (ucGTypedPushSystem G (bindTarget (inside D)
        ((indepTypedROFunc X Val).toGlobalProtocol (GSpec := Inside D _))) DAdv C Z κ) z fI).eval
        = 0 ∧
      Game.advantage rR (exec (ucGTypedPushSystem G (bindTarget (inside D)
        (progROFreshProgProto X Val t D hc hp)) DAdv C Z κ) z fF).eval = 0 ∧
      Game.advantage rR (exec (ucGTypedPushSystem G (bindTarget (inside D)
        (progRODerangeProgProto X Val t D hc hp f)) DAdv C Z κ) z fF).eval = 0 := by
  dsimp only
  let B := PSt Sid 1 X Val
  have hD := gDummyAdversary_isExtQueryBounded 1 (UC.RoutedNetQ 1 X Unit)
    (UC.RoutedNetR Val Unit) B κ C
  have hrR := eval_exec_ucGTypedPushSystem (PRes 1 Sid Val) _ _ C Z κ z hZ hD
    (extQueryBounded_bindTarget (B := B) (inside D) (progROReaderProto_isBounded (X := X)
      (Val := Val) t D (fun i => Fin.eq_zero i ▸ hp) κ C).isExtQueryBounded) hfR
  have hrI := eval_exec_ucGTypedPushSystem (PRes 1 Sid Val) _ _ C Z κ z hZ hD
    (extQueryBounded_bindTarget (B := B) (inside D)
      (toGlobalProtocol_isExtQueryBounded_zero (GSpec := Inside D (PRep Sid X Val))
        (indepTypedROFunc X Val) κ C)) hfI
  have hrF := eval_exec_ucGTypedPushSystem (PRes 1 Sid Val) _ _ C Z κ z hZ hD
    (extQueryBounded_bindTarget (B := B) (inside D)
      (progROFreshProgProto_isExtQueryBounded X Val t D hc hp κ C)) hfF
  have hrD := eval_exec_ucGTypedPushSystem (PRes 1 Sid Val) _ _ C Z κ z hZ hD
    (extQueryBounded_bindTarget (B := B) (inside D)
      (progRODerangeProgProto_isBounded X Val t D hc hp f κ C).isExtQueryBounded) hfF
  exact ⟨(congrArg₂ Game.advantage hrR hrI).trans
      (progRO_auth_indep_within_one_eq_zero t D _ C Z κ z hZ),
    (congrArg₂ Game.advantage hrR hrF).trans
      (progRO_auth_freshProg_within_one_eq_zero t D hc hp C Z κ z hZ),
    (congrArg₂ Game.advantage hrR hrD).trans
      (progRO_auth_derangeProg_within_one_eq_zero t D hc hp f C Z κ z hZ)⟩

/-- `2`-query authenticated separations on `progROMismatchEnv` (`7`/`5`/`9`), for all `A`, `S`. -/
theorem progRO_typedPush_mismatch_advantages [DecidableEq Val] (t : Sid) (x₀ : X)
    (D : Set (Pos Sid 1)) (hc : (⟨t, none⟩ : Pos Sid 1) ∈ D) (hp : (⟨t, some 0⟩ : Pos Sid 1) ∈ D)
    (f : Val → Val) (hf : ∀ v, f v ≠ v) {Q R : Type}
    (A S : UC.GlobalExecAdversary 1 X Val Unit Unit Q R (PSt1 Sid X Val))
    (κ : ℕ) (z : List Bool) {fR fI fF : ℕ} (hfR : 7 ≤ fR) (hfI : 5 ≤ fI) (hfF : 9 ≤ fF) :
    let G := PRes 1 Sid Val
    let Z := progROMismatchEnv X Val (AdvQ := Q) (AdvR := R) t x₀
    let rR := (exec (ucGTypedPushSystem G (bindTarget (inside D)
      (progROReaderProto X Val t D fun i => Fin.eq_zero i ▸ hp)) A ∅ Z κ) z fR).eval
    Game.advantage rR (exec (ucGTypedPushSystem G (bindTarget (inside D)
        ((indepTypedROFunc X Val).toGlobalProtocol (GSpec := Inside D _))) S ∅ Z κ) z fI).eval
        = 1 - (Fintype.card Val : ℝ≥0)⁻¹ ∧
      Game.advantage rR (exec (ucGTypedPushSystem G (bindTarget (inside D)
        (progROFreshProgProto X Val t D hc hp)) S ∅ Z κ) z fF).eval
        = 1 - (Fintype.card Val : ℝ≥0)⁻¹ ∧
      Game.advantage rR (exec (ucGTypedPushSystem G (bindTarget (inside D)
        (progRODerangeProgProto X Val t D hc hp f)) S ∅ Z κ) z fF).eval = 1 := by
  dsimp only
  let B := PSt Sid 1 X Val
  have hZ := progROMismatchEnv_eq_lift (Q := Q) (R := R) (Val := Val) t x₀ κ z
  have hrR := eval_exec_ucGTypedPush_of_partyGlobal (PRes 1 Sid Val) _ A ∅ _ κ z _ hZ
    (extQueryBounded_bindTarget (B := B) (inside D) (progROReaderProto_isBounded (X := X)
      (Val := Val) t D (fun i => Fin.eq_zero i ▸ hp) κ ∅).isExtQueryBounded)
    (progROMismatchPG_cost t x₀ 1) hfR
  have hrI := eval_exec_ucGTypedPush_of_partyGlobal (PRes 1 Sid Val) _ S ∅ _ κ z _ hZ
    (extQueryBounded_bindTarget (B := B) (inside D)
      (toGlobalProtocol_isExtQueryBounded_zero (GSpec := Inside D (PRep Sid X Val))
        (indepTypedROFunc X Val) κ ∅))
    (progROMismatchPG_cost t x₀ 0) hfI
  have hrF := eval_exec_ucGTypedPush_of_partyGlobal (PRes 1 Sid Val) _ S ∅ _ κ z _ hZ
    (extQueryBounded_bindTarget (B := B) (inside D)
      (progROFreshProgProto_isExtQueryBounded X Val t D hc hp κ ∅))
    (progROMismatchPG_cost t x₀ 2) hfF
  have hrD := eval_exec_ucGTypedPush_of_partyGlobal (PRes 1 Sid Val) _ S ∅ _ κ z _ hZ
    (extQueryBounded_bindTarget (B := B) (inside D)
      (progRODerangeProgProto_isBounded X Val t D hc hp f κ ∅).isExtQueryBounded)
    (progROMismatchPG_cost t x₀ 2) hfF
  exact ⟨(congrArg₂ Game.advantage hrR hrI).trans
      (gAdvantage_progROReader_indepTypedRO_eq t x₀ D _ A S κ z),
    (congrArg₂ Game.advantage hrR hrF).trans
      (gAdvantage_progROReader_freshProg_eq t x₀ D hc hp A S κ z),
    (congrArg₂ Game.advantage hrR hrD).trans
      (gAdvantage_progROReader_derangeProg_eq t x₀ D hc hp f hf A S κ z)⟩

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
      Game.advantage (exec SR z 9).eval (exec SI z 6).eval = 1 :=
  probe_fuel_sharpness_of_none (PRes n Sid Val)
    (bindTarget (inside D) (progROReinstallProto X Val t D hc hp))
    (bindTarget (inside D) (progROReaderProto X Val t D hp)) x₀ κ z (fR := 9) (fRm := 8) (fI := 7)
    (fIm := 6) (by decide) rfl rfl rfl rfl
    (extQueryBounded_bindTarget (B := PSt Sid n X Val) (inside D)
      (progROReinstallProto_isBounded t D hc hp κ {i}).isExtQueryBounded)
    (extQueryBounded_bindTarget (B := PSt Sid n X Val) (inside D)
      (progROReaderProto_isBounded t D hp κ {i}).isExtQueryBounded)
    (eval_run_gAdvPartyProbe_eight_none _ _ (Finset.mem_singleton_self i) x₀ κ z
      (.component ⟨t, some i⟩, .read t x₀) (fun v => (.component ⟨t, none⟩, .program [⟨x₀, v⟩]))
      (fun v ok s => (cond ok (some v) none, s)) fun _ => by
        simp [bindTarget, progROReinstallProto, inside, StateT.run, ProbOracleComp.simulate_map])
    (eval_run_gAdvPartyProbe_six_none _ _ (Finset.mem_singleton_self i) x₀ κ z
      (.component ⟨t, some i⟩, .read t x₀) (fun v s => (some v, s)) fun _ => by
        simp [bindTarget, progROReaderProto, inside, StateT.run, ProbOracleComp.simulate_map])
    hf₁ hf₂

/-- **Exact plain-UC fuel sharpness (`5` vs. `4`)** on `localProgRODriftCheckEnv x₀` at `C = ∅`. -/
theorem localProgRO_typedPush_fuel_sharpness {X Val Q R : Type} [DecidableEq X] [Fintype Val]
    [Nonempty Val] [DecidableEq Val] (x₀ : X) (A : UC.ExecAdversary 1 X Val Unit Unit Q R)
    (κ : ℕ) (z : List Bool) {fuel : ℕ} (hf : fuel < 5) :
    let S := ucTypedPushSystem (localProgROProto X Val) A ∅ (localProgRODriftCheckEnv X Val x₀) κ
    (run S z fuel).eval none = 1 ∧ (run S z 5).eval none = 0 := by
  let S := ucTypedPushSystem (localProgROProto X Val) A ∅ (localProgRODriftCheckEnv X Val x₀) κ
  have h4 := eval_run_twoParty_four_none (localProgROProto X Val) A ∅
    (localProgRODriftCheckEnv X Val x₀) κ z rfl fun _ => rfl
  exact ⟨by rw [eval_run_eq_pure_none_of_le S z (Nat.le_of_lt_succ hf) h4, PMF.pure_apply_self],
    eval_run_partyOnly_none_zero _ A ∅ _ κ z _ (driftCheckEnv_eq_lift x₀ κ z)
      (isCostBounded_seq_two (spec := UC.partySpec 1 X Val) ((0 : Fin 1), x₀) (fun _ => (0, x₀))
        (fun r₁ r₂ => decide (r₁ = r₂)) fun _ => le_rfl) le_rfl⟩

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

end Cslib.Crypto.Protocols.UC.TypedPush
