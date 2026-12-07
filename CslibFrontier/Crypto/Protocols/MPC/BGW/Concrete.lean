/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.BGW

/-!
# Concrete-Security Bounds and `t + 1` Threshold Sharpness for Semi-Honest BGW Protocols

This module lifts the exact `t`-privacy and degree-reduction view-privacy theorems of
`CslibFrontier.Crypto.Protocols.MPC.BGW` into concrete `0`-error `Game.IndistinguishableWithin`
statements parameterized by coalition size `|I| ≤ params.threshold` (`threshold < m`) and
arbitrary distinguisher admissibility predicates `Within`, and pairs both bounds with exact
advantage-`1` attacks showing that privacy fails completely for every authorized coalition
(`params.threshold + 1 ≤ |I|`).

## Scope and gaps

* **Coalition size vs multiplication correctness (`threshold < m` vs `2 * threshold < m`):** Both
  `bgwSumProtocol` joint privacy and `bgwDegreeReductionProtocol` view privacy require only the
  Shamir parameter invariant `params.threshold < m` (`Params.threshold_lt_card`); the stronger
  `2 * threshold < m` condition is needed only for degree-reduction multiplication output
  correctness (not claimed here).
* **View-only degree reduction and uncertified simulators (`#5293`):**
  `bgwDegreeReduction_indistinguishableWithin` bounds only the coalition view marginal (without
  concatenated outputs), and both `bgwSumSim` and `bgwDegreeReductionViewSim` are unrestricted
  `noncomputable` `ProbComp` simulators without polynomial-time efficiency certificates (`#5293`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.BGW.bgwSumReconstructDistinguisher`: explicit coalition
  distinguisher reconstructing party `s`'s private input in `bgwSumProtocol` from Round-1
  incoming Shamir shares via `Shamir.reconstruct`.
* `Cslib.Crypto.Protocols.MPC.BGW.bgwDegreeReductionReconstructDistinguisher`: explicit coalition
  distinguisher reconstructing party `s`'s intermediate product `u_s * v_s` in
  `bgwDegreeReductionProtocol` from Round-1 incoming sub-shares via `Shamir.reconstruct`.

## Main results

* `Cslib.Crypto.Protocols.MPC.BGW.bgwSum_indistinguishableWithin`: concrete `0`-error
  `Game.IndistinguishableWithin` joint security of `bgwSumProtocol` against every static coalition
  with `(I κ).card ≤ (params κ).threshold`.
* `Cslib.Crypto.Protocols.MPC.BGW.bgwDegreeReduction_indistinguishableWithin`: concrete `0`-error
  `Game.IndistinguishableWithin` marginal view privacy of `bgwDegreeReductionProtocol` against
  every static coalition with `(I κ).card ≤ (params κ).threshold`.
* `Cslib.Crypto.Protocols.MPC.BGW.advantage_bgwSumReal_reconstruct_eq_one`,
  `Cslib.Crypto.Protocols.MPC.BGW.not_bgwSumReal_indistinguishableWithin_of_authorized`,
  `Cslib.Crypto.Protocols.MPC.BGW.not_bgwSum_indistinguishableWithin_of_authorized`: exact
  advantage-`1` real-execution distinguisher and `< 1 / 2` impossibility against arbitrary
  simulators for `bgwSumProtocol` once `params.threshold + 1 ≤ I.card`.
* `Cslib.Crypto.Protocols.MPC.BGW.advantage_bgwDegreeReductionReal_reconstruct_eq_one`,
  `Cslib.Crypto.Protocols.MPC.BGW.not_bgwDegreeReductionReal_indistinguishableWithin_of_authorized`,
  `Cslib.Crypto.Protocols.MPC.BGW.not_bgwDegreeReduction_indistinguishableWithin_of_authorized`:
  exact advantage-`1` real-view distinguisher and `< 1 / 2` impossibility against arbitrary view
  simulators for `bgwDegreeReductionProtocol` once `params.threshold + 1 ≤ I.card`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.BGW

open Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.SecretSharing.Shamir
open Cslib.Probability
open scoped NNReal

/-! ### Positive `0`-error concrete privacy (`|I| ≤ params.threshold`) -/

/-- **Concrete `0`-error `Game.IndistinguishableWithin` security of `bgwSumProtocol`:** for a
security-parameter-indexed family of Shamir parameters `params : ∀ κ, Params (F κ) (Fin m)`
(`(params κ).threshold < m`), coalitions `I : ℕ → Finset (Fin m)` with
`(I κ).card ≤ (params κ).threshold`, and arbitrary input schedules `x`, the ideal joint execution
with uncertified `noncomputable` simulator `bgwSumSim` and the real joint execution are concretely
`0`-indistinguishable against any distinguisher class `Within` (`#5293`). -/
theorem bgwSum_indistinguishableWithin {Resource : Type*} {F : ℕ → Type}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    {m : ℕ} (params : ∀ κ, Params (F κ) (Fin m)) (I : ℕ → Finset (Fin m))
    (hI : ∀ κ, (I κ).card ≤ (params κ).threshold) (x : ∀ κ, Fin m → F κ)
    (Within : ℕ → Resource →
      (∀ κ, ((i : I κ) → PartyView (fun _ => F κ) (fun _ => Randomness (params κ))
        (bgwSumSchedule m (F κ)) i) × (Fin m → F κ) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ =>
        ProbComp.eval (idealJoint (bgwSumFunctionality m) (I κ) (bgwSumSim (params κ) (I κ)) (x κ)
          >>= D κ))
      (fun D κ =>
        ((bgwSumProtocol (params κ)).realJoint noOracleWorld (I κ) (x κ)).bind
          fun r => ProbComp.eval (D κ r))
      Within (fun _ _ => 0) :=
  fun κ _ D _ => by
    dsimp only
    rw [ProbComp.eval_bind, perfectSemiHonestPrivateLe_bgwSum (params κ) (I κ) (hI κ) (x κ)]
    exact (Game.advantage_self _).le

/-- **Concrete `0`-error `Game.IndistinguishableWithin` view privacy of
`bgwDegreeReductionProtocol`:** against any coalition `I` with `(I κ).card ≤ (params κ).threshold`
and any distinguisher class `Within`, distinguishing the real coalition view marginal of
`bgwDegreeReductionProtocol` from the uncertified `noncomputable` view simulator
`bgwDegreeReductionViewSim` has exact concrete advantage `0` (`#5293`). -/
theorem bgwDegreeReduction_indistinguishableWithin {Resource : Type*} {F : ℕ → Type}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
    {m : ℕ} (params : ∀ κ, Params (F κ) (Fin m)) (I : ℕ → Finset (Fin m))
    (hI : ∀ κ, (I κ).card ≤ (params κ).threshold) (uv : ∀ κ, Fin m → F κ × F κ)
    (Within : ℕ → Resource →
      (∀ κ, ((i : I κ) → PartyView (fun _ => F κ × F κ) (fun _ => Randomness (params κ))
        (allToAllSchedule m (spec := noOracleSpec) (F κ)) i) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D κ =>
        (((bgwDegreeReductionProtocol (params κ)).evalWith noOracleWorld (uv κ)).map
          (fun r => (I κ).restrict r.1)).bind fun v => ProbComp.eval (D κ v))
      (fun D κ =>
        ProbComp.eval (bgwDegreeReductionViewSim (params κ) (I κ) ((I κ).restrict (uv κ)) >>= D κ))
      Within (fun _ _ => 0) :=
  fun κ _ D _ => by
    dsimp only
    rw [ProbComp.eval_bind,
      map_restrict_evalWith_bgwDegreeReductionProtocol (params κ) (I κ) (hI κ) (uv κ)]
    exact (Game.advantage_self _).le

/-! ### Threshold `t + 1` breakdown for `bgwSumProtocol` and `bgwDegreeReductionProtocol` -/

/-- Explicit coalition distinguisher for `bgwSumProtocol`: reconstructs party `s`'s private input
from coalition `I`'s Round-1 incoming Shamir shares via `Shamir.reconstruct` and tests equality
with `target` (never inspecting `(v i).input`). -/
@[expose] noncomputable def bgwSumReconstructDistinguisher {F : Type} [Field F]
    [DecidableEq F] {m : ℕ} (params : Params F (Fin m)) (I : Finset (Fin m))
    (s : Fin m) (target : F) :
    ((i : I) → PartyView (fun _ => F) (fun _ => Randomness params) (bgwSumSchedule m F) i) ×
      (Fin m → F) → ProbComp Bool :=
  fun r =>
    let shareOf (i : I) : F :=
      ((allToAllStepsWith m (spec := noOracleSpec) (Msg := F)
        (State := fun _ => Unit) (Out := fun _ => Fin m → F)
        (fun _ _ _ => 0) (fun _ _ inbox => inbox)).outputAt i.val ()
        (Schedule.Received.split (sc₁ := allToAllSchedule m (spec := noOracleSpec) F)
          (r.1 i).received).1) s
    pure (decide (reconstruct params I shareOf = target))

/-- Explicit coalition distinguisher for `bgwDegreeReductionProtocol`: reconstructs party `s`'s
local product `u_s * v_s` from coalition `I`'s Round-1 incoming sub-shares via `Shamir.reconstruct`
and tests equality with `target` (never inspecting `(v i).input`). -/
@[expose] noncomputable def bgwDegreeReductionReconstructDistinguisher {F : Type} [Field F]
    [DecidableEq F] {m : ℕ} (params : Params F (Fin m)) (I : Finset (Fin m))
    (s : Fin m) (target : F) :
    ((i : I) → PartyView (fun _ => F × F) (fun _ => Randomness params)
      (allToAllSchedule m (spec := noOracleSpec) F) i) → ProbComp Bool :=
  fun v =>
    let shareOf (i : I) : F :=
      ((allToAllStepsWith m (spec := noOracleSpec) (Msg := F)
        (State := fun _ => Unit) (Out := fun _ => Fin m → F)
        (fun _ _ _ => 0) (fun _ _ inbox => inbox)).outputAt i.val () (v i).received) s
    pure (decide (reconstruct params I shareOf = target))

private theorem bind_bgwSumReconstructDistinguisher {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {m : ℕ} (params : Params F (Fin m)) {I : Finset (Fin m)}
    (hI : authorized params I) (s : Fin m) (target : F) (x : Fin m → F) :
    ((bgwSumProtocol params).realJoint noOracleWorld I x).bind
        (fun r => ProbComp.eval (bgwSumReconstructDistinguisher params I s target r)) =
      PMF.pure (decide (x s = target)) := by
  simp only [Protocol.realJoint, evalWith_bgwSumProtocol, PMF.map_comp, PMF.bind_map,
    Function.comp_def, bgwSumReconstructDistinguisher, ProbComp.eval_pure]
  have hfn :
      (fun r : Fin m → Randomness params =>
        PMF.pure (decide (reconstruct params I (fun i =>
          ((allToAllStepsWith m (spec := noOracleSpec) (Msg := F) (State := fun _ => Unit)
            (Out := fun _ => Fin m → F) (fun _ _ _ => 0) (fun _ _ inbox => inbox)).outputAt
              i.val () (Schedule.Received.split
                (sc₁ := allToAllSchedule m (spec := noOracleSpec) F)
                (bgwSumViewOf params i.val (x i.val) (r i.val)
                  (fun s' => share params (r s') (x s') i.val)
                  (fun k => ∑ s' : Fin m, share params (r s') (x s') k)).received).1) s) =
          target))) =
        fun _ => PMF.pure (decide (x s = target)) := by
    funext r
    have hrec :
        (fun i : I =>
          ((allToAllStepsWith m (spec := noOracleSpec) (Msg := F) (State := fun _ => Unit)
            (Out := fun _ => Fin m → F) (fun _ _ _ => 0) (fun _ _ inbox => inbox)).outputAt
              i.val () (Schedule.Received.split
                (sc₁ := allToAllSchedule m (spec := noOracleSpec) F)
                (bgwSumViewOf params i.val (x i.val) (r i.val)
                  (fun s' => share params (r s') (x s') i.val)
                  (fun k => ∑ s' : Fin m, share params (r s') (x s') k)).received).1) s) =
          fun i : I => share params (r s) (x s) i.val := by
      ext i
      simp [bgwSumViewOf]
    rw [hrec, reconstruct_share_eq_secret params (r s) (x s) hI]
  exact (congrArg (PMF.bind (PMF.uniformOfFintype (Fin m → Randomness params))) hfn).trans
    (PMF.bind_const _ _)

private theorem bind_bgwDegreeReductionReconstructDistinguisher {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {m : ℕ} (params : Params F (Fin m)) {I : Finset (Fin m)}
    (hI : authorized params I) (s : Fin m) (target : F) (uv : Fin m → F × F) :
    (((bgwDegreeReductionProtocol params).evalWith noOracleWorld uv).map
        (fun r => I.restrict r.1)).bind
        (fun v => ProbComp.eval (bgwDegreeReductionReconstructDistinguisher params I s target v)) =
      PMF.pure (decide ((uv s).1 * (uv s).2 = target)) := by
  simp only [evalWith_bgwDegreeReductionProtocol, PMF.map_comp, PMF.bind_map,
    Function.comp_def, bgwDegreeReductionReconstructDistinguisher, ProbComp.eval_pure]
  have hfn :
      (fun r : Fin m → Randomness params =>
        PMF.pure (decide (reconstruct params I (fun i =>
          ((allToAllStepsWith m (spec := noOracleSpec) (Msg := F) (State := fun _ => Unit)
            (Out := fun _ => Fin m → F) (fun _ _ _ => 0) (fun _ _ inbox => inbox)).outputAt
              i.val () (bgwDegreeReductionViewOf params i.val (uv i.val) (r i.val)
                (fun s' => share params (r s') ((uv s').1 * (uv s').2) i.val)).received) s) =
          target))) =
        fun _ => PMF.pure (decide ((uv s).1 * (uv s).2 = target)) := by
    funext r
    have hrec :
        (fun i : I =>
          ((allToAllStepsWith m (spec := noOracleSpec) (Msg := F) (State := fun _ => Unit)
            (Out := fun _ => Fin m → F) (fun _ _ _ => 0) (fun _ _ inbox => inbox)).outputAt
              i.val () (bgwDegreeReductionViewOf params i.val (uv i.val) (r i.val)
                (fun s' => share params (r s') ((uv s').1 * (uv s').2) i.val)).received) s) =
          fun i : I => share params (r s) ((uv s).1 * (uv s).2) i.val := by
      ext i
      simp [bgwDegreeReductionViewOf]
    rw [hrec, reconstruct_share_eq_secret params (r s) ((uv s).1 * (uv s).2) hI]
  exact (congrArg (PMF.bind (PMF.uniformOfFintype (Fin m → Randomness params))) hfn).trans
    (PMF.bind_const _ _)

/-- **Exact advantage-`1` input recovery above threshold for `bgwSumProtocol`:** whenever `I` is an
authorized coalition (`params.threshold + 1 ≤ I.card`) and `x₀ s ≠ x₁ s`,
`bgwSumReconstructDistinguisher` distinguishes the real joint executions on `x₀` and `x₁` with
exact advantage `1`. -/
theorem advantage_bgwSumReal_reconstruct_eq_one {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (params : Params F (Fin m)) {I : Finset (Fin m)} (hI : authorized params I)
    (s : Fin m) (x₀ x₁ : Fin m → F) (hne : x₀ s ≠ x₁ s) :
    Game.advantage
      (((bgwSumProtocol params).realJoint noOracleWorld I x₀).bind
        fun r => ProbComp.eval (bgwSumReconstructDistinguisher params I s (x₀ s) r))
      (((bgwSumProtocol params).realJoint noOracleWorld I x₁).bind
        fun r => ProbComp.eval (bgwSumReconstructDistinguisher params I s (x₀ s) r)) = 1 := by
  rw [bind_bgwSumReconstructDistinguisher params hI,
    bind_bgwSumReconstructDistinguisher params hI]
  simp [Game.advantage, Game.succProbability, hne.symm]

/-- **Refutation of real-execution indistinguishability above threshold (`bgwSumProtocol`):** over
arbitrary `{Resource, Within, ε}` admitting `bgwSumReconstructDistinguisher`, no `ε κ₀ r₀ < 1`
bound can hold between real executions differing at `s` when `authorized (params κ₀) (I κ₀)`. -/
theorem not_bgwSumReal_indistinguishableWithin_of_authorized {Resource : Type*} {F : ℕ → Type}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {m : ℕ} (params : ∀ κ, Params (F κ) (Fin m)) (I : ℕ → Finset (Fin m))
    (s : Fin m) (x₀ x₁ : ∀ κ, Fin m → F κ)
    (Within : ℕ → Resource →
      (∀ κ, ((i : I κ) → PartyView (fun _ => F κ) (fun _ => Randomness (params κ))
        (bgwSumSchedule m (F κ)) i) × (Fin m → F κ) → ProbComp Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (κ₀ : ℕ) (r₀ : Resource)
    (hI : authorized (params κ₀) (I κ₀)) (hne : x₀ κ₀ s ≠ x₁ κ₀ s)
    (hD : Within κ₀ r₀ fun κ => bgwSumReconstructDistinguisher (params κ) (I κ) s (x₀ κ s))
    (hε : ε κ₀ r₀ < 1) :
    ¬ Game.IndistinguishableWithin
      (fun D κ =>
        ((bgwSumProtocol (params κ)).realJoint noOracleWorld (I κ) (x₀ κ)).bind
          fun r => ProbComp.eval (D κ r))
      (fun D κ =>
        ((bgwSumProtocol (params κ)).realJoint noOracleWorld (I κ) (x₁ κ)).bind
          fun r => ProbComp.eval (D κ r))
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt κ₀ r₀ _ hD (by
    simpa only [advantage_bgwSumReal_reconstruct_eq_one (params κ₀) hI s _ _ hne] using hε)

/-- **Simulation impossibility above threshold for arbitrary simulators (`bgwSumProtocol`):** if
`I κ₀` is authorized (`params.threshold + 1 ≤ |I κ₀|`), `s ∉ I κ₀`, `x₀ κ₀` and `x₁ κ₀` agree on
`I κ₀` and have equal ideal sum `∑ j, x₀ κ₀ j = ∑ j, x₁ κ₀ j` while `x₀ κ₀ s ≠ x₁ κ₀ s`, then no
simulator `S` can make both `x₀` and `x₁` concretely `ε`-indistinguishable from real at any
`ε κ₀ r₀ < 1 / 2`. -/
theorem not_bgwSum_indistinguishableWithin_of_authorized {Resource : Type*} {F : ℕ → Type}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {m : ℕ} (params : ∀ κ, Params (F κ) (Fin m)) (I : ℕ → Finset (Fin m))
    (S : ∀ κ, CoalitionSimulator (bgwSumSchedule m (F κ))
      (fun _ => F κ) (fun _ => Randomness (params κ)) (fun _ => F κ) (I κ))
    (s : Fin m) (x₀ x₁ : ∀ κ, Fin m → F κ)
    (Within : ℕ → Resource →
      (∀ κ, ((i : I κ) → PartyView (fun _ => F κ) (fun _ => Randomness (params κ))
        (bgwSumSchedule m (F κ)) i) × (Fin m → F κ) → ProbComp Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (κ₀ : ℕ) (r₀ : Resource)
    (hI : authorized (params κ₀) (I κ₀))
    (hres : (I κ₀).restrict (x₀ κ₀) = (I κ₀).restrict (x₁ κ₀))
    (hsum : (∑ j : Fin m, x₀ κ₀ j) = ∑ j : Fin m, x₁ κ₀ j)
    (hne : x₀ κ₀ s ≠ x₁ κ₀ s)
    (hD : Within κ₀ r₀ fun κ => bgwSumReconstructDistinguisher (params κ) (I κ) s (x₀ κ s))
    (hε : ε κ₀ r₀ < 1 / 2) :
    ¬ (Game.IndistinguishableWithin
        (fun D κ =>
          ProbComp.eval (idealJoint (bgwSumFunctionality m) (I κ) (S κ) (x₀ κ) >>= D κ))
        (fun D κ =>
          ((bgwSumProtocol (params κ)).realJoint noOracleWorld (I κ) (x₀ κ)).bind
            fun r => ProbComp.eval (D κ r))
        Within ε ∧
      Game.IndistinguishableWithin
        (fun D κ =>
          ProbComp.eval (idealJoint (bgwSumFunctionality m) (I κ) (S κ) (x₁ κ) >>= D κ))
        (fun D κ =>
          ((bgwSumProtocol (params κ)).realJoint noOracleWorld (I κ) (x₁ κ)).bind
            fun r => ProbComp.eval (D κ r))
        Within ε) := by
  rintro ⟨h0, h1⟩
  let D : ∀ κ, ((i : I κ) → PartyView (fun _ => F κ) (fun _ => Randomness (params κ))
      (bgwSumSchedule m (F κ)) i) × (Fin m → F κ) → ProbComp Bool :=
    fun κ => bgwSumReconstructDistinguisher (params κ) (I κ) s (x₀ κ s)
  have hid :
      idealJoint (bgwSumFunctionality m) (I κ₀) (S κ₀) (x₀ κ₀) =
        idealJoint (bgwSumFunctionality m) (I κ₀) (S κ₀) (x₁ κ₀) := by
    simp [idealJoint, bgwSumFunctionality, Functionality.ofDeterministic, hres, hsum]
  have htri :
      Game.advantage
        (((bgwSumProtocol (params κ₀)).realJoint noOracleWorld (I κ₀) (x₀ κ₀)).bind
          fun r => ProbComp.eval (D κ₀ r))
        (((bgwSumProtocol (params κ₀)).realJoint noOracleWorld (I κ₀) (x₁ κ₀)).bind
          fun r => ProbComp.eval (D κ₀ r)) ≤
        ε κ₀ r₀ + ε κ₀ r₀ := by
    refine (Game.advantage_triangle _
      (ProbComp.eval (idealJoint (bgwSumFunctionality m) (I κ₀) (S κ₀) (x₀ κ₀) >>= D κ₀))
      _).trans (add_le_add ?_ ?_)
    · exact (Game.advantage_comm _ _).trans_le (h0 κ₀ r₀ D hD)
    · rw [hid]
      exact h1 κ₀ r₀ D hD
  rw [advantage_bgwSumReal_reconstruct_eq_one (params κ₀) hI s _ _ hne] at htri
  have hsum_lt : ε κ₀ r₀ + ε κ₀ r₀ < 1 := by
    have h2 := add_lt_add hε hε
    norm_num at h2
    exact h2
  exact lt_irrefl _ (htri.trans_lt hsum_lt)

/-- **Exact advantage-`1` product-share recovery above threshold (`bgwDegreeReductionProtocol`):**
whenever `I` is authorized and `(uv₀ s).1 * (uv₀ s).2 ≠ (uv₁ s).1 * (uv₁ s).2`,
`bgwDegreeReductionReconstructDistinguisher` distinguishes real views with exact advantage `1`. -/
theorem advantage_bgwDegreeReductionReal_reconstruct_eq_one {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {m : ℕ} (params : Params F (Fin m)) {I : Finset (Fin m)}
    (hI : authorized params I) (s : Fin m) (uv₀ uv₁ : Fin m → F × F)
    (hne : (uv₀ s).1 * (uv₀ s).2 ≠ (uv₁ s).1 * (uv₁ s).2) :
    Game.advantage
      (((bgwDegreeReductionProtocol params).evalWith noOracleWorld uv₀).map
          (fun r => I.restrict r.1) |>.bind
        fun v => ProbComp.eval (bgwDegreeReductionReconstructDistinguisher params I s
          ((uv₀ s).1 * (uv₀ s).2) v))
      (((bgwDegreeReductionProtocol params).evalWith noOracleWorld uv₁).map
          (fun r => I.restrict r.1) |>.bind
        fun v => ProbComp.eval (bgwDegreeReductionReconstructDistinguisher params I s
          ((uv₀ s).1 * (uv₀ s).2) v)) = 1 := by
  rw [bind_bgwDegreeReductionReconstructDistinguisher params hI,
    bind_bgwDegreeReductionReconstructDistinguisher params hI]
  simp [Game.advantage, Game.succProbability, hne.symm]

/-- **Refutation of real-view indistinguishability above threshold (`bgwDegreeReductionProtocol`):**
for arbitrary `{Resource, Within, ε}`, no `ε κ₀ r₀ < 1` bound holds between real views whose
party-`s` products differ when `authorized (params κ₀) (I κ₀)`. -/
theorem not_bgwDegreeReductionReal_indistinguishableWithin_of_authorized {Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {m : ℕ} (params : ∀ κ, Params (F κ) (Fin m)) (I : ℕ → Finset (Fin m))
    (s : Fin m) (uv₀ uv₁ : ∀ κ, Fin m → F κ × F κ)
    (Within : ℕ → Resource →
      (∀ κ, ((i : I κ) → PartyView (fun _ => F κ × F κ) (fun _ => Randomness (params κ))
        (allToAllSchedule m (spec := noOracleSpec) (F κ)) i) → ProbComp Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (κ₀ : ℕ) (r₀ : Resource)
    (hI : authorized (params κ₀) (I κ₀))
    (hne : (uv₀ κ₀ s).1 * (uv₀ κ₀ s).2 ≠ (uv₁ κ₀ s).1 * (uv₁ κ₀ s).2)
    (hD : Within κ₀ r₀ fun κ => bgwDegreeReductionReconstructDistinguisher (params κ) (I κ) s
      ((uv₀ κ s).1 * (uv₀ κ s).2))
    (hε : ε κ₀ r₀ < 1) :
    ¬ Game.IndistinguishableWithin
      (fun D κ =>
        (((bgwDegreeReductionProtocol (params κ)).evalWith noOracleWorld (uv₀ κ)).map
          (fun r => (I κ).restrict r.1)).bind fun v => ProbComp.eval (D κ v))
      (fun D κ =>
        (((bgwDegreeReductionProtocol (params κ)).evalWith noOracleWorld (uv₁ κ)).map
          (fun r => (I κ).restrict r.1)).bind fun v => ProbComp.eval (D κ v))
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt κ₀ r₀ _ hD (by
    simpa only [advantage_bgwDegreeReductionReal_reconstruct_eq_one (params κ₀) hI s _ _ hne]
      using hε)

/-- **View-simulation impossibility above threshold for arbitrary simulators
(`bgwDegreeReductionProtocol`):** if `I κ₀` is authorized, `I.restrict (uv₀ κ₀) = I.restrict
(uv₁ κ₀)`, and `(uv₀ κ₀ s).1 * (uv₀ κ₀ s).2 ≠ (uv₁ κ₀ s).1 * (uv₁ κ₀ s).2`, then no simulator
`S` taking only `I.restrict uv` makes both executions concretely `ε`-indistinguishable at any
`ε κ₀ r₀ < 1 / 2`. -/
theorem not_bgwDegreeReduction_indistinguishableWithin_of_authorized {Resource : Type*}
    {F : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, DecidableEq (F κ)]
    {m : ℕ} (params : ∀ κ, Params (F κ) (Fin m)) (I : ℕ → Finset (Fin m))
    (S : ∀ κ, ((i : I κ) → F κ × F κ) → ProbComp ((i : I κ) →
      PartyView (fun _ => F κ × F κ) (fun _ => Randomness (params κ))
        (allToAllSchedule m (spec := noOracleSpec) (F κ)) i))
    (s : Fin m) (uv₀ uv₁ : ∀ κ, Fin m → F κ × F κ)
    (Within : ℕ → Resource →
      (∀ κ, ((i : I κ) → PartyView (fun _ => F κ × F κ) (fun _ => Randomness (params κ))
        (allToAllSchedule m (spec := noOracleSpec) (F κ)) i) → ProbComp Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (κ₀ : ℕ) (r₀ : Resource)
    (hI : authorized (params κ₀) (I κ₀))
    (hres : (I κ₀).restrict (uv₀ κ₀) = (I κ₀).restrict (uv₁ κ₀))
    (hne : (uv₀ κ₀ s).1 * (uv₀ κ₀ s).2 ≠ (uv₁ κ₀ s).1 * (uv₁ κ₀ s).2)
    (hD : Within κ₀ r₀ fun κ => bgwDegreeReductionReconstructDistinguisher (params κ) (I κ) s
      ((uv₀ κ s).1 * (uv₀ κ s).2))
    (hε : ε κ₀ r₀ < 1 / 2) :
    ¬ (Game.IndistinguishableWithin
        (fun D κ =>
          (((bgwDegreeReductionProtocol (params κ)).evalWith noOracleWorld (uv₀ κ)).map
            (fun r => (I κ).restrict r.1)).bind fun v => ProbComp.eval (D κ v))
        (fun D κ => ProbComp.eval (S κ ((I κ).restrict (uv₀ κ)) >>= D κ)) Within ε ∧
      Game.IndistinguishableWithin
        (fun D κ =>
          (((bgwDegreeReductionProtocol (params κ)).evalWith noOracleWorld (uv₁ κ)).map
            (fun r => (I κ).restrict r.1)).bind fun v => ProbComp.eval (D κ v))
        (fun D κ => ProbComp.eval (S κ ((I κ).restrict (uv₁ κ)) >>= D κ)) Within ε) := by
  rintro ⟨h0, h1⟩
  let D : ∀ κ, ((i : I κ) → PartyView (fun _ => F κ × F κ) (fun _ => Randomness (params κ))
      (allToAllSchedule m (spec := noOracleSpec) (F κ)) i) → ProbComp Bool :=
    fun κ => bgwDegreeReductionReconstructDistinguisher (params κ) (I κ) s
      ((uv₀ κ s).1 * (uv₀ κ s).2)
  have htri :
      Game.advantage
        ((((bgwDegreeReductionProtocol (params κ₀)).evalWith noOracleWorld (uv₀ κ₀)).map
          (fun r => (I κ₀).restrict r.1)).bind fun v => ProbComp.eval (D κ₀ v))
        ((((bgwDegreeReductionProtocol (params κ₀)).evalWith noOracleWorld (uv₁ κ₀)).map
          (fun r => (I κ₀).restrict r.1)).bind fun v => ProbComp.eval (D κ₀ v)) ≤
        ε κ₀ r₀ + ε κ₀ r₀ := by
    refine (Game.advantage_triangle _
      (ProbComp.eval (S κ₀ ((I κ₀).restrict (uv₀ κ₀)) >>= D κ₀)) _).trans
      (add_le_add (h0 κ₀ r₀ D hD) ?_)
    rw [hres]
    exact (Game.advantage_comm _ _).trans_le (h1 κ₀ r₀ D hD)
  rw [advantage_bgwDegreeReductionReal_reconstruct_eq_one (params κ₀) hI s _ _ hne] at htri
  have hsum_lt : ε κ₀ r₀ + ε κ₀ r₀ < 1 := by
    have h2 := add_lt_add hε hε
    norm_num at h2
    exact h2
  exact lt_irrefl _ (htri.trans_lt hsum_lt)

end Cslib.Crypto.Protocols.MPC.BGW
