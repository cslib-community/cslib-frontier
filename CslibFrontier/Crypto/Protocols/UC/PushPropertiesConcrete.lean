/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.PushProperties
import CslibFrontier.Languages.Probabilistic.Iteration.Add
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete Fuel-Truncation Bounds, Pull-to-Push Transfers, and Sharpness for UC Push Execution

This module lifts the fuel-monotonicity, truncation-error, halting-stability, and 3-node
pull-to-push theorems of `CslibFrontier.Crypto.Protocols.UC.PushProperties` to explicit concrete
`Game.IndistinguishableWithin` and `Game.SuccWithin` bounds over arbitrary resource types
`{Resource : Type*}` and explicit fuel budgets `f : ℕ`, with sharp concrete separations proved
against `Game.IndistinguishableWithin.not_of_lt` and `Game.SuccWithin.not_of_lt`:

- **Fuel-indexed concrete push games (`pushGame`, `pushTimeoutGame`, `pushFuelGame`,
  `pushFuelTimeoutGame`, `pushWithinFuel`, `ucPushGame`, `ucPushTimeoutGame`)**: wraps
  `Push.pushExec` and the `none`-timeout event of `Push.pushRun` as `Game`-valued experiments.
- **Concrete truncation and halting stability**: lifts `eval_pushRun_some_mono`,
  `eval_pushRun_some_le_add_none`, `abs_toReal_pushExec_sub_le`, and
  `eval_pushExec_eq_of_none_eq_zero` to `Game.IndistinguishableWithin` and `Game.SuccWithin` over
  arbitrary `{Resource : Type*}`, bounding two-fuel divergence by the earlier timeout probability
  and specializing to exact `0` error when timeout mass vanishes.
- **Concrete pull-to-push transfers for `ucPushSystem`**: lifts `eval_pushExec_ucPushSystem` and
  `eval_pushExec_ucPushSystem_of_polyBounded` to exact `0`-error transfer against `UC.ucGame`
  whenever query bounds imply `2 * bZ * (qA + 1) + 1 ≤ fuel` (or whenever reachable timeout mass
  is zero against bounded participants), plus a two-stage truncation transfer against `UC.ucGame`
  controlled by `ucPushTimeoutGame`.
- **Three concrete sharpness separations**:
  - `thresholdSystem k`: deterministic `k + 1`-step push system achieving exact distinguishing
    advantage `1` and timeout probability `1` for every fuel budget `≤ k`.
  - `tailSharpSystem a d`: randomized push system halting w.p. `1 - a / (d + 1)` in step `1` and
    w.p. `1` by step `2`, attaining exact two-fuel distinguishing advantage `= a / (d + 1)` equal
    to `pushTimeoutGame`'s timeout probability.
  - `ucFuelProto`, `ucFuelAdv`, `ucFuelEnv`: 1-query UC triple matching `UC.exec` w.p. `1` at the
    bridge threshold `fuel = 3 = 2 * 1 * (0 + 1) + 1` while attaining advantage `1` at `fuel = 0`.

All UC pull-to-push bounds remain in the statistical, call-bounded, fixed-node-set port model of
`PushExecution`, `PushProperties`, and `ConcreteCalls` (`#6043`, `#11047`), disjoint from
`TypedPush`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Push.pushGame`, `Cslib.Crypto.Protocols.UC.Push.pushTimeoutGame`,
  `Cslib.Crypto.Protocols.UC.Push.pushFuelGame`,
  `Cslib.Crypto.Protocols.UC.Push.pushFuelTimeoutGame`,
  `Cslib.Crypto.Protocols.UC.Push.pushWithinFuel`: fuel-indexed `Game` wrappers and fuel-budget
  resource predicate over arbitrary `PushSystem m Msg`.
* `Cslib.Crypto.Protocols.UC.Push.ucPushGame`, `Cslib.Crypto.Protocols.UC.Push.ucPushTimeoutGame`:
  concrete `UCTest`-indexed push and timeout games for `ucPushSystem`.
* `Cslib.Crypto.Protocols.UC.Push.thresholdSystem`,
  `Cslib.Crypto.Protocols.UC.Push.tailSharpSystem`: concrete fuel-threshold and timeout-tail
  sharpness push systems.
* `Cslib.Crypto.Protocols.UC.Push.ucFuelProto`, `Cslib.Crypto.Protocols.UC.Push.ucFuelAdv`,
  `Cslib.Crypto.Protocols.UC.Push.ucFuelEnv`: 1-query UC triple witnessing exactness of
  `2 * bZ * (tA + 1) + 1`.

## Main results

* `Cslib.Crypto.Protocols.UC.Push.pushGame_succProbability_mono`,
  `Cslib.Crypto.Protocols.UC.Push.pushGame_eval_true_le_add_timeout`,
  `Cslib.Crypto.Protocols.UC.Push.advantage_pushGame_le_timeout`,
  `Cslib.Crypto.Protocols.UC.Push.pushTimeoutGame_succWithin_mono`,
  `Cslib.Crypto.Protocols.UC.Push.pushGame_indistinguishableWithin_of_timeout`,
  `Cslib.Crypto.Protocols.UC.Push.pushGame_indistinguishableWithin_zero_of_timeout_zero`,
  `Cslib.Crypto.Protocols.UC.Push.pushFuelGame_indistinguishableWithin`: concrete monotonicity,
  halting stability, and two-fuel truncation bounds over arbitrary `{Resource : Type*}`.
* `Cslib.Crypto.Protocols.UC.Push.ucPushGame_indistinguishableWithin_ucGame_of_within`,
  `Cslib.Crypto.Protocols.UC.Push.ucPushGame_indistinguishableWithin_ucGame_of_timeout_zero`,
  `Cslib.Crypto.Protocols.UC.Push.ucPushGame_indistinguishableWithin_ucGame_of_ucWithinCalls`,
  `Cslib.Crypto.Protocols.UC.Push.ucPushGame_indistinguishableWithin_ucGame_of_polyBounded`,
  `Cslib.Crypto.Protocols.UC.Push.ucPushGame_indistinguishableWithin_ucGame_of_timeout`:
  concrete `0`-error and timeout-truncated pull-to-push transfers against `UC.ucGame`.
* `Cslib.Crypto.Protocols.UC.Push.advantage_thresholdSystem`,
  `Cslib.Crypto.Protocols.UC.Push.advantage_tailSharpSystem`,
  `Cslib.Crypto.Protocols.UC.Push.advantage_ucFuel_zero`: exact sharpness identities for
  fuel thresholds, timeout tail mass, and pull-to-push fuel exhaustion.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Push

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### Fuel-Indexed Concrete Push Games and Timeout Predicates -/

section ConcreteGames

variable {m : ℕ} {Msg : Type}

/-- Concrete `Game` wrapper for the Boolean output of `pushExec S κ z (fuel κ)`. -/
@[expose] noncomputable def pushGame (S : PushSystem m Msg) (fuel : ℕ → ℕ) (z : List Bool)
    (κ : ℕ) : Game :=
  (pushExec S κ z (fuel κ)).eval

/-- Concrete `Game` tracking whether `pushRun S κ z (fuel κ)` timed out (`none`). -/
@[expose] noncomputable def pushTimeoutGame (S : PushSystem m Msg) (fuel : ℕ → ℕ)
    (z : List Bool) (κ : ℕ) : Game :=
  ((fun r : Option Bool => r.isNone) <$> pushRun S κ z (fuel κ)).eval

/-- Concrete `Game` wrapper for `pushExec` when the fuel schedule `cfg.1` is supplied per
adversarial trial `cfg : (ℕ → ℕ) × List Bool`. -/
@[expose] noncomputable def pushFuelGame (S : PushSystem m Msg) (cfg : (ℕ → ℕ) × List Bool)
    (κ : ℕ) : Game :=
  (pushExec S κ cfg.2 (cfg.1 κ)).eval

/-- Concrete timeout `Game` for a trial `cfg : (ℕ → ℕ) × List Bool`. -/
@[expose] noncomputable def pushFuelTimeoutGame (S : PushSystem m Msg)
    (cfg : (ℕ → ℕ) × List Bool) (κ : ℕ) : Game :=
  ((fun r : Option Bool => r.isNone) <$> pushRun S κ cfg.2 (cfg.1 κ)).eval

/-- Fuel-budget admissibility predicate on `(fuel, aux)` trials requiring `cfg.1 κ ≤ bound`. -/
@[expose] def pushWithinFuel (κ bound : ℕ) (cfg : (ℕ → ℕ) × List Bool) : Prop :=
  cfg.1 κ ≤ bound

/-- Concrete `UCTest`-indexed `Game` for executing `ucPushSystem π A test.corrupted test.env` with
fuel schedule `fuel`. -/
@[expose] noncomputable def ucPushGame {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol n In Out NetQ NetR) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (fuel : ℕ → ℕ) (test : UCTest n In Out AdvQ AdvR) (κ : ℕ) : Game :=
  (pushExec (ucPushSystem π A test.corrupted test.env) κ test.aux (fuel κ)).eval

/-- Concrete `UCTest`-indexed timeout `Game` tracking `none` for
`pushRun (ucPushSystem π A test.corrupted test.env)`. -/
@[expose] noncomputable def ucPushTimeoutGame {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol n In Out NetQ NetR) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (fuel : ℕ → ℕ) (test : UCTest n In Out AdvQ AdvR) (κ : ℕ) : Game :=
  ((fun r : Option Bool => r.isNone) <$>
    pushRun (ucPushSystem π A test.corrupted test.env) κ test.aux (fuel κ)).eval

@[simp] theorem pushTimeoutGame_apply_true (S : PushSystem m Msg) (fuel : ℕ → ℕ)
    (z : List Bool) (κ : ℕ) :
    pushTimeoutGame S fuel z κ true = (pushRun S κ z (fuel κ)).eval none := by
  rw [pushTimeoutGame, ProbComp.eval_map, PMF.map_apply, tsum_eq_single none]
  · simp
  · intro r hr
    cases r <;> simp_all

@[simp] theorem pushFuelTimeoutGame_apply_true (S : PushSystem m Msg)
    (cfg : (ℕ → ℕ) × List Bool) (κ : ℕ) :
    pushFuelTimeoutGame S cfg κ true = (pushRun S κ cfg.2 (cfg.1 κ)).eval none :=
  pushTimeoutGame_apply_true S cfg.1 cfg.2 κ

@[simp] theorem ucPushTimeoutGame_apply_true {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol n In Out NetQ NetR) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (fuel : ℕ → ℕ) (test : UCTest n In Out AdvQ AdvR) (κ : ℕ) :
    ucPushTimeoutGame π A fuel test κ true =
      (pushRun (ucPushSystem π A test.corrupted test.env) κ test.aux (fuel κ)).eval none :=
  pushTimeoutGame_apply_true (ucPushSystem π A test.corrupted test.env) fuel test.aux κ

end ConcreteGames

/-! ### Concrete Fuel Monotonicity and Truncation Bounds -/

section TruncationBounds

variable {m : ℕ} {Msg : Type}

/-- Increasing fuel never decreases the success probability of `pushGame`. -/
theorem pushGame_succProbability_mono (S : PushSystem m Msg) {f₁ f₂ : ℕ → ℕ}
    (z : List Bool) {κ : ℕ} (hf : f₁ κ ≤ f₂ κ) :
    Game.succProbability (pushGame S f₁ z κ) ≤ Game.succProbability (pushGame S f₂ z κ) := by
  apply NNReal.coe_le_coe.mp
  rw [Game.coe_succProbability, Game.coe_succProbability, pushGame, pushGame,
    eval_pushExec_true_eq, eval_pushExec_true_eq]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (eval_pushRun_some_mono S κ z hf true)

/-- Extra fuel shifts at most the earlier timeout mass into acceptance probability. -/
theorem pushGame_eval_true_le_add_timeout (S : PushSystem m Msg) {f₁ f₂ : ℕ → ℕ}
    (z : List Bool) {κ : ℕ} (hf : f₁ κ ≤ f₂ κ) :
    pushGame S f₂ z κ true ≤ pushGame S f₁ z κ true + pushTimeoutGame S f₁ z κ true := by
  rw [pushGame, pushGame, eval_pushExec_true_eq, eval_pushExec_true_eq,
    pushTimeoutGame_apply_true]
  exact eval_pushRun_some_le_add_none S κ z hf true

/-- Concrete advantage between two fuel budgets is bounded by the earlier timeout probability. -/
theorem advantage_pushGame_le_timeout (S : PushSystem m Msg) {f₁ f₂ : ℕ → ℕ}
    (z : List Bool) {κ : ℕ} (hf : f₁ κ ≤ f₂ κ) :
    Game.advantage (pushGame S f₁ z κ) (pushGame S f₂ z κ) ≤
      Game.succProbability (pushTimeoutGame S f₁ z κ) := by
  apply NNReal.coe_le_coe.mp
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    Game.coe_succProbability, pushGame, pushGame, pushTimeoutGame_apply_true]
  exact abs_toReal_pushExec_sub_le S κ z hf

/-- Increasing fuel preserves any `Game.SuccWithin` bound on `pushTimeoutGame`. -/
theorem pushTimeoutGame_succWithin_mono {Resource : Type*} (S : PushSystem m Msg)
    {f₁ f₂ : ℕ → ℕ} {Within : ℕ → Resource → List Bool → Prop} {δ : ℕ → Resource → ℝ≥0}
    (hf : ∀ κ, f₁ κ ≤ f₂ κ)
    (hnone : Game.SuccWithin (pushTimeoutGame S f₁) Within δ) :
    Game.SuccWithin (pushTimeoutGame S f₂) Within δ := by
  intro κ r z hw
  refine le_trans (NNReal.coe_le_coe.mp ?_) (hnone κ r z hw)
  rw [Game.coe_succProbability, Game.coe_succProbability, pushTimeoutGame_apply_true,
    pushTimeoutGame_apply_true]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (eval_pushRun_none_antitone S κ z (hf κ))

/-- Concrete two-fuel truncation bound over arbitrary `{Resource : Type*}`: whenever `f₁ ≤ f₂`
and `pushTimeoutGame S f₁` satisfies `Game.SuccWithin` with bound `δ`, `pushGame S f₁` and
`pushGame S f₂` are `(Within, δ)`-indistinguishable. -/
theorem pushGame_indistinguishableWithin_of_timeout {Resource : Type*} (S : PushSystem m Msg)
    {f₁ f₂ : ℕ → ℕ} {Within : ℕ → Resource → List Bool → Prop} {δ : ℕ → Resource → ℝ≥0}
    (hf : ∀ κ, f₁ κ ≤ f₂ κ)
    (hnone : Game.SuccWithin (pushTimeoutGame S f₁) Within δ) :
    Game.IndistinguishableWithin (pushGame S f₁) (pushGame S f₂) Within δ :=
  fun κ r z hw => (advantage_pushGame_le_timeout S z (hf κ)).trans (hnone κ r z hw)

/-- Concrete `0`-error halting stability over arbitrary `{Resource : Type*}`: once timeout mass at
`f₀ κ` vanishes on all `Within`-admissible inputs, all `f ≥ f₀` agree with `f₀` cleanly. -/
theorem pushGame_indistinguishableWithin_zero_of_timeout_zero {Resource : Type*}
    (S : PushSystem m Msg) {f₀ f : ℕ → ℕ} {Within : ℕ → Resource → List Bool → Prop}
    (hf : ∀ κ, f₀ κ ≤ f κ)
    (hzero : ∀ κ r z, Within κ r z → (pushRun S κ z (f₀ κ)).eval none = 0) :
    Game.IndistinguishableWithin (pushGame S f) (pushGame S f₀) Within (fun _ _ => 0) := by
  intro κ r z hw
  rw [pushGame, pushGame, eval_pushExec_eq_of_none_eq_zero S κ z (hzero κ r z hw) (hf κ),
    Game.advantage_self]

/-- Admissible-trial concrete truncation bound for `pushFuelGame` over arbitrary
`{Resource : Type*}`: any trial `cfg` satisfying `Within κ r cfg` with `cfg.1 κ ≤ targetFuel κ`
and timeout probability at most `δ κ r` is `δ κ r`-close to running at `targetFuel`. -/
theorem pushFuelGame_indistinguishableWithin {Resource : Type*} (S : PushSystem m Msg)
    (targetFuel : ℕ → ℕ) {Within : ℕ → Resource → (ℕ → ℕ) × List Bool → Prop}
    {δ : ℕ → Resource → ℝ≥0}
    (htarg : ∀ κ r cfg, Within κ r cfg → cfg.1 κ ≤ targetFuel κ)
    (hnone : Game.SuccWithin (pushFuelTimeoutGame S) Within δ) :
    Game.IndistinguishableWithin (pushFuelGame S)
      (fun cfg κ => pushGame S targetFuel cfg.2 κ) Within δ := by
  intro κ r cfg hw
  exact (advantage_pushGame_le_timeout S cfg.2 (htarg κ r cfg hw)).trans
    (hnone κ r cfg hw)

end TruncationBounds

/-! ### Concrete Pull-to-Push Transfers for `ucPushSystem` -/

section PullToPushTransfers

open Cslib.Crypto.Protocols.UC

/-- Concrete `0`-error pull-to-push transfer over arbitrary `{Resource : Type*}`: whenever every
`Within`-admissible `UCTest` has an activation-bounded adversary `qA κ` and environment query bound
`bZ` satisfying `2 * bZ * (qA κ + 1) + 1 ≤ fuel κ`, `ucPushGame π A fuel` equals `ucGame π A`
with `0` distinguishing advantage. -/
theorem ucPushGame_indistinguishableWithin_ucGame_of_within {n : ℕ}
    {In Out NetQ NetR AdvQ AdvR : Type} {Resource : Type*}
    (π : Protocol n In Out NetQ NetR) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    {fuel qA : ℕ → ℕ} {Within : ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop}
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    (hsuff : ∀ κ r test, Within κ r test →
      ∃ bZ, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        2 * bZ * (qA κ + 1) + 1 ≤ fuel κ) :
    Game.IndistinguishableWithin (ucPushGame π A fuel) (ucGame π A) Within (fun _ _ => 0) := by
  intro κ r test hw
  obtain ⟨bZ, hZ, hfuel⟩ := hsuff κ r test hw
  rw [ucPushGame, ucGame, eval_pushExec_ucPushSystem π A test.corrupted test.env κ test.aux
    hZ (hA κ test.corrupted) hfuel, Game.advantage_self]

/-- Concrete `0`-error pull-to-push transfer driven directly by zero timeout mass: if
`pushRun (ucPushSystem ...)` has timeout mass `0` at fuel `f₀ κ` on all `Within`-admissible
bounded tests, then every `f ≥ f₀` matches `ucGame π A` with `0` error even before reaching
`2 * bZ * (tA + 1) + 1`. -/
theorem ucPushGame_indistinguishableWithin_ucGame_of_timeout_zero {n : ℕ}
    {In Out NetQ NetR AdvQ AdvR : Type} {Resource : Type*}
    (π : Protocol n In Out NetQ NetR) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    {f₀ f : ℕ → ℕ} {Within : ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop}
    (hf : ∀ κ, f₀ κ ≤ f κ)
    (hbdd : ∀ κ r test, Within κ r test →
      (∃ bZ, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ) ∧
        (∃ tA, (A κ test.corrupted).IsBounded tA))
    (hzero : ∀ κ r test, Within κ r test →
      (pushRun (ucPushSystem π A test.corrupted test.env) κ test.aux (f₀ κ)).eval none = 0) :
    Game.IndistinguishableWithin (ucPushGame π A f) (ucGame π A) Within (fun _ _ => 0) := by
  intro κ r test hw
  obtain ⟨⟨bZ, hZ⟩, ⟨tA, hA⟩⟩ := hbdd κ r test hw
  let bigFuel := max (f₀ κ) (2 * bZ * (tA + 1) + 1)
  have h1 : (pushExec (ucPushSystem π A test.corrupted test.env) κ test.aux (f κ)).eval =
      (pushExec (ucPushSystem π A test.corrupted test.env) κ test.aux (f₀ κ)).eval :=
    eval_pushExec_eq_of_none_eq_zero _ κ test.aux (hzero κ r test hw) (hf κ)
  have h2 : (pushExec (ucPushSystem π A test.corrupted test.env) κ test.aux bigFuel).eval =
      (pushExec (ucPushSystem π A test.corrupted test.env) κ test.aux (f₀ κ)).eval :=
    eval_pushExec_eq_of_none_eq_zero _ κ test.aux (hzero κ r test hw) (le_max_left _ _)
  have h3 : (pushExec (ucPushSystem π A test.corrupted test.env) κ test.aux bigFuel).eval =
      (exec π A test.corrupted test.env κ test.aux).eval :=
    eval_pushExec_ucPushSystem π A test.corrupted test.env κ test.aux hZ hA (le_max_right _ _)
  rw [ucPushGame, ucGame, h1, ← h2, h3, Game.advantage_self]

/-- Specialization of `ucPushGame_indistinguishableWithin_ucGame_of_within` to `UC.ucWithinCalls`
with concrete call-budget cap `cap κ`: any `UCTest` making at most `qZ ≤ cap κ` calls executes
identically under `ucPushGame` whenever `2 * cap κ * (qA κ + 1) + 1 ≤ fuel κ`. -/
theorem ucPushGame_indistinguishableWithin_ucGame_of_ucWithinCalls {n : ℕ}
    {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol n In Out NetQ NetR) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    {fuel qA cap : ℕ → ℕ} (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    (hfuel : ∀ κ, 2 * cap κ * (qA κ + 1) + 1 ≤ fuel κ) :
    Game.IndistinguishableWithin (ucPushGame π A fuel) (ucGame π A)
      (fun κ qZ test => qZ ≤ cap κ ∧ ucWithinCalls κ qZ test) (fun _ _ => 0) := by
  refine ucPushGame_indistinguishableWithin_ucGame_of_within π A hA ?_
  intro κ qZ test ⟨hqZ, htest⟩
  refine ⟨qZ, htest.of_le fun q => by cases q <;> simp, ?_⟩
  exact le_trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hqZ)) 1) (hfuel κ)

/-- Pull-to-push transfer specialized to `Adversary.PolyBounded`: for any `pA`-bounded adversary
and `Within`-admissible `UCTest` whose environment query count at `(κ, r)` satisfies
`2 * bZ * (pA.eval κ + 1) + 1 ≤ fuel κ`, `ucPushGame π A fuel` equals `ucGame π A`. -/
theorem ucPushGame_indistinguishableWithin_ucGame_of_polyBounded {n : ℕ}
    {In Out NetQ NetR AdvQ AdvR : Type} {Resource : Type*}
    (π : Protocol n In Out NetQ NetR) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    {pA : Polynomial ℕ} (hA : A.PolyBounded pA)
    {fuel : ℕ → ℕ} {Within : ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop}
    (hsuff : ∀ κ r test, Within κ r test →
      ∃ bZ, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ ∧
        2 * bZ * (pA.eval κ + 1) + 1 ≤ fuel κ) :
    Game.IndistinguishableWithin (ucPushGame π A fuel) (ucGame π A) Within (fun _ _ => 0) :=
  ucPushGame_indistinguishableWithin_ucGame_of_within π A hA hsuff

/-- Two-stage concrete pull-to-push truncation bound: if every `Within`-admissible `UCTest` has a
sufficient fuel bridge bound against `UC.exec` and timeout probability at most `δ` under `fuel`,
then `ucPushGame π A fuel` is `(Within, δ)`-indistinguishable from `ucGame π A`. -/
theorem ucPushGame_indistinguishableWithin_ucGame_of_timeout {n : ℕ}
    {In Out NetQ NetR AdvQ AdvR : Type} {Resource : Type*}
    (π : Protocol n In Out NetQ NetR) (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    {fuel qA : ℕ → ℕ} {Within : ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop}
    {δ : ℕ → Resource → ℝ≥0}
    (hA : ∀ κ C, (A κ C).IsBounded (qA κ))
    (hbdd : ∀ κ r test, Within κ r test →
      ∃ bZ, ProbOracleComp.IsQueryBounded (test.env κ test.aux) bZ)
    (hnone : Game.SuccWithin (ucPushTimeoutGame π A fuel) Within δ) :
    Game.IndistinguishableWithin (ucPushGame π A fuel) (ucGame π A) Within δ := by
  intro κ r test hw
  obtain ⟨bZ, hZ⟩ := hbdd κ r test hw
  let bigFuel := max (fuel κ) (2 * bZ * (qA κ + 1) + 1)
  have htrunc := advantage_pushGame_le_timeout
    (ucPushSystem π A test.corrupted test.env) test.aux (f₁ := fuel) (f₂ := fun _ => bigFuel)
    (κ := κ) (le_max_left _ _)
  have heq : pushGame (ucPushSystem π A test.corrupted test.env) (fun _ => bigFuel) test.aux κ =
      ucGame π A test κ := by
    rw [pushGame, ucGame]
    exact eval_pushExec_ucPushSystem π A test.corrupted test.env κ test.aux hZ
      (hA κ test.corrupted) (le_max_right _ _)
  rw [heq] at htrunc
  exact htrunc.trans (hnone κ r test hw)

end PullToPushTransfers

/-! ### Minimal-Fuel and Tail-Mass Sharpness Separations -/

section Sharpness

/-- Concrete 1-node push system that yields for `k` scheduler steps and halts with `true` on step
`k + 1`, witnessing exact fuel-threshold sharpness (`f ≤ k` fails vs `f ≥ k + 1`). -/
@[expose] def thresholdSystem (k : ℕ) : PushSystem 1 Unit where
  node _ _ :=
    { State := ℕ
      init := pure k
      handle _ n := match n with
        | 0 => pure (.halt true, 0)
        | n + 1 => pure (.yield, n) }
  initial := 0
  control _ _ := false

private def threshState (k κ n : ℕ) : (SSP.parFin ((thresholdSystem k).node κ)).State :=
  fun _ => n

private theorem thresh_initial (k : ℕ) : (thresholdSystem k).initial = 0 := rfl

private theorem runFrom_threshold_step (k f rem : ℕ) (κ : ℕ) (d : Delivery 1 Unit)
    (l : List (Envelope 1 Unit)) (h : Finset (Fin 1)) (hh : (0 : Fin 1) ∉ h) (hf : f ≤ rem) :
    (SSP.parFin ((thresholdSystem k).node κ)).runFrom
        (OracleComp.iterate f (step (thresholdSystem k)) ⟨0, d, l, h, none⟩)
        (threshState k κ rem) =
      pure (⟨0, match f with | 0 => d | _ + 1 => .resume, l, h, none⟩,
        threshState k κ (rem - f)) := by
  induction f generalizing rem d with
  | zero => simp [OracleComp.iterate_zero]
  | succ f ih =>
    obtain ⟨r, rfl⟩ : ∃ r, rem = r + 1 := ⟨rem - 1, by omega⟩
    have hstep : (((thresholdSystem k).node κ 0).handle d).run (threshState k κ (r + 1) 0) =
        pure (.yield, r) := rfl
    have hupd : (Function.update (threshState k κ (r + 1)) (0 : Fin 1) r :
        (SSP.parFin ((thresholdSystem k).node κ)).State) = threshState k κ r := by
      funext j; fin_cases j; rfl
    rw [runFrom_iterate_step_succ_of_handle_eq_pure (thresholdSystem k) κ f rfl (by simp [hh])
      hstep hupd, TokenState.next_yield, thresh_initial, ih r .resume (by omega)]
    cases f <;> simp [Nat.succ_sub_succ_eq_sub]

/-- Below `k + 1` steps, `thresholdSystem k` times out with probability `1` and `pushExec` outputs
`false` with probability `1`. -/
theorem eval_pushRun_thresholdSystem_of_le (k : ℕ) (κ : ℕ) (z : List Bool) {f : ℕ}
    (hf : f ≤ k) :
    (pushRun (thresholdSystem k) κ z f).eval = PMF.pure none := by
  rw [eval_pushRun_of_init_pure (thresholdSystem k) κ z f (threshState k κ k) (fun _ => rfl),
    TokenState.initialFor, thresh_initial,
    runFrom_threshold_step k f k κ (.start z) [] ∅ (by simp) hf]
  cases f <;> simp

/-- For `f ≤ k`, `pushExec (thresholdSystem k)` outputs `false` deterministically. -/
theorem eval_pushExec_thresholdSystem_of_le (k : ℕ) (κ : ℕ) (z : List Bool) {f : ℕ}
    (hf : f ≤ k) :
    (pushExec (thresholdSystem k) κ z f).eval = PMF.pure false := by
  rw [pushExec, ProbComp.eval_map, eval_pushRun_thresholdSystem_of_le k κ z hf, PMF.pure_map]
  rfl

/-- At `k + 1` steps or more, `thresholdSystem k` halts with `some true` deterministically. -/
theorem eval_pushRun_thresholdSystem_of_gt (k : ℕ) (κ : ℕ) (z : List Bool) {f : ℕ}
    (hf : k + 1 ≤ f) :
    (pushRun (thresholdSystem k) κ z f).eval = PMF.pure (some true) := by
  obtain ⟨r, rfl⟩ : ∃ r, f = k + 1 + r := ⟨f - (k + 1), by omega⟩
  rw [eval_pushRun_of_init_pure (thresholdSystem k) κ z (k + 1 + r) (threshState k κ k)
    (fun _ => rfl), TokenState.initialFor, thresh_initial, Nat.add_assoc, OracleComp.iterate_add,
    Machine.runFrom_bind]
  erw [runFrom_threshold_step k k k κ (.start z) [] ∅ (by simp) le_rfl]
  simp only [Nat.sub_self, pure_bind]
  have hstep : (((thresholdSystem k).node κ 0).handle
      (match k with | 0 => .start z | _ + 1 => .resume)).run (threshState k κ 0 0) =
      pure (.halt true, (0 : ℕ)) := rfl
  have hupd : (Function.update (threshState k κ 0) (0 : Fin 1) (0 : ℕ) :
      (SSP.parFin ((thresholdSystem k).node κ)).State) = threshState k κ 0 := by
    funext j; fin_cases j; rfl
  rw [Nat.add_comm 1 r]
  erw [runFrom_iterate_step_succ_of_handle_eq_pure (thresholdSystem k) κ r rfl (by simp) hstep
    hupd]
  rw [TokenState.next_halt_of_target_eq (thresholdSystem k) _ true rfl,
    runFrom_iterate_step_of_output_isSome (thresholdSystem k) κ r rfl]
  simp

/-- For `f ≥ k + 1`, `pushExec (thresholdSystem k)` outputs `true` deterministically. -/
theorem eval_pushExec_thresholdSystem_of_gt (k : ℕ) (κ : ℕ) (z : List Bool) {f : ℕ}
    (hf : k + 1 ≤ f) :
    (pushExec (thresholdSystem k) κ z f).eval = PMF.pure true := by
  rw [pushExec, ProbComp.eval_map, eval_pushRun_thresholdSystem_of_gt k κ z hf, PMF.pure_map]
  rfl

/-- Concrete fuel-threshold sharpness (`= 1`): any fuel `f₁ ≤ k` achieves full distinguishing
advantage `1` against any halted fuel `f₂ ≥ k + 1` on `thresholdSystem k`, while
`pushTimeoutGame` at `f₁` has success probability `1`. -/
theorem advantage_thresholdSystem (k : ℕ) (κ : ℕ) (z : List Bool) {f₁ f₂ : ℕ}
    (hf₁ : f₁ ≤ k) (hf₂ : k + 1 ≤ f₂) :
    Game.advantage (pushFuelGame (thresholdSystem k) (fun _ => f₁, z) κ)
        (pushGame (thresholdSystem k) (fun _ => f₂) z κ) = 1 ∧
      Game.succProbability (pushFuelTimeoutGame (thresholdSystem k) (fun _ => f₁, z) κ) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [pushFuelGame, pushGame, eval_pushExec_thresholdSystem_of_le k κ z hf₁,
      eval_pushExec_thresholdSystem_of_gt k κ z hf₂, Game.advantage_pure_false_left]
    apply NNReal.eq
    rw [Game.coe_succProbability, PMF.pure_apply]
    simp
  · apply NNReal.eq
    rw [Game.coe_succProbability, pushFuelTimeoutGame_apply_true,
      eval_pushRun_thresholdSystem_of_le k κ z hf₁, PMF.pure_apply]
    simp

/-- Randomized 1-node push system that yields at step `1` with probability `a / (d + 1)` (for
`a ≤ d + 1`) and halts with `true` by step `2`, witnessing that the `eval_pushRun ... none`
truncation term in `pushGame_indistinguishableWithin_of_timeout` is exact. -/
@[expose] def tailSharpSystem (a d : ℕ) : PushSystem 1 Unit where
  node _ _ :=
    { State := Bool
      init := pure false
      handle del _ := match del with
        | .start _ => do
          let x ← ProbOracleComp.sample (ProbComp.unifFin d)
          return (if x.val < a then Outcome.yield else Outcome.halt true, decide (x.val < a))
        | _ => pure (.halt true, true) }
  initial := 0
  control _ _ := false

private def tailState (a d κ : ℕ) (b : Bool) :
    (SSP.parFin ((tailSharpSystem a d).node κ)).State :=
  fun _ => b

private theorem tailSharp_initial (a d : ℕ) : (tailSharpSystem a d).initial = 0 := rfl

private theorem tailSharp_handle_start (a d κ : ℕ) (z : List Bool) :
    (((tailSharpSystem a d).node κ 0).handle (.start z)).run (tailState a d κ false 0) =
      (ProbOracleComp.sample (ProbComp.unifFin d) >>= fun x =>
        (pure (if x.val < a then Outcome.yield else Outcome.halt true, decide (x.val < a)) :
          ProbOracleComp OracleSpec.empty
            (netSpec (Delivery 1 Unit) (Outcome 1 Unit) (.start z) ×
              ((tailSharpSystem a d).node κ 0).State))) := rfl

private theorem eval_pushRun_tailSharpSystem_step (a d κ f : ℕ) (z : List Bool) :
    (pushRun (tailSharpSystem a d) κ z (f + 1)).eval =
      (ProbComp.unifFin d).eval.bind fun x =>
        ((TokenState.output ∘ Prod.fst) <$> Machine.closeProgram
          ((SSP.parFin ((tailSharpSystem a d).node κ)).runFrom
            (OracleComp.iterate f (step (tailSharpSystem a d))
              (TokenState.next (tailSharpSystem a d) ⟨0, .start z, [], ∅, none⟩
                (if x.val < a then Outcome.yield else Outcome.halt true)))
            (tailState a d κ (decide (x.val < a))))).eval := by
  rw [eval_pushRun_of_init_pure (tailSharpSystem a d) κ z (f + 1) (tailState a d κ false)
    (fun _ => rfl), TokenState.initialFor, tailSharp_initial,
    runFrom_iterate_step_succ_of_not_mem_halted (tailSharpSystem a d) κ f rfl (by simp)]
  dsimp only
  rw [tailSharp_handle_start, bind_assoc]
  simp only [Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_pure,
    map_bind, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  refine congrArg ((ProbComp.unifFin d).eval.bind) (funext fun x => ?_)
  have hupd : (Function.update (tailState a d κ false) (0 : Fin 1) (decide (x.val < a)) :
        (SSP.parFin ((tailSharpSystem a d).node κ)).State) =
      tailState a d κ (decide (x.val < a)) := by
    funext j; fin_cases j; rfl
  rw [hupd]

/-- At `fuel = 1`, `tailSharpSystem a d` times out with exact probability `a / (d + 1)` when
`a ≤ d + 1`. -/
theorem eval_pushRun_tailSharpSystem_one (a d : ℕ) (ha : a ≤ d + 1) (κ : ℕ) (z : List Bool) :
    (pushRun (tailSharpSystem a d) κ z 1).eval none = (a : ℝ≥0∞) / (d + 1) := by
  rw [eval_pushRun_tailSharpSystem_step]
  simp only [OracleComp.iterate_zero, Machine.runFrom_pure, Machine.closeProgram_pure, map_pure,
    Function.comp_apply, ProbComp.eval_pure, ProbComp.eval_unifFin, PMF.bind_apply]
  calc (∑' x : Fin (d + 1), PMF.uniformOfFintype (Fin (d + 1)) x *
        PMF.pure (TokenState.next (tailSharpSystem a d)
          ⟨0, .start z, [], ∅, none⟩
          (if x.val < a then Outcome.yield else Outcome.halt true)).output none)
      = ∑ x : Fin (d + 1), if x.val < a then (d + 1 : ℝ≥0∞)⁻¹ else 0 := by
        rw [tsum_fintype]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x.val < a <;> simp [hx, tailSharp_initial, TokenState.next,
          PMF.uniformOfFintype_apply, Fintype.card_fin, PMF.pure_apply]
    _ = ((Finset.univ.filter fun x : Fin (d + 1) => x.val < a).card : ℝ≥0∞) *
          (d + 1 : ℝ≥0∞)⁻¹ := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ = (a : ℝ≥0∞) / (d + 1) := by
        have hcard : (Finset.univ.filter fun x : Fin (d + 1) => x.val < a).card = a := by
          have hsub : Finset.univ.filter (fun x : Fin (d + 1) => x.val < a) =
              (Finset.range a).attachFin
                (fun m hm => lt_of_lt_of_le (Finset.mem_range.mp hm) ha) := by
            ext x
            simp
          rw [hsub, Finset.card_attachFin, Finset.card_range]
        rw [hcard, div_eq_mul_inv]

/-- At `fuel = 2`, `tailSharpSystem a d` halts with `true` deterministically. -/
theorem eval_pushExec_tailSharpSystem_two (a d κ : ℕ) (z : List Bool) :
    (pushExec (tailSharpSystem a d) κ z 2).eval = PMF.pure true := by
  have hrun : (pushRun (tailSharpSystem a d) κ z 2).eval = PMF.pure (some true) := by
    rw [eval_pushRun_tailSharpSystem_step]
    have hstep : ∀ x : Fin (d + 1),
        ((TokenState.output ∘ Prod.fst) <$> Machine.closeProgram
          ((SSP.parFin ((tailSharpSystem a d).node κ)).runFrom
            (OracleComp.iterate 1 (step (tailSharpSystem a d))
              (TokenState.next (tailSharpSystem a d) ⟨0, .start z, [], ∅, none⟩
                (if x.val < a then Outcome.yield else Outcome.halt true)))
            (tailState a d κ (decide (x.val < a))))).eval =
          PMF.pure (some true) := by
      intro x
      by_cases hx : x.val < a
      · have hupd₂ : (Function.update (tailState a d κ true) (0 : Fin 1) true :
            (SSP.parFin ((tailSharpSystem a d).node κ)).State) = tailState a d κ true := by
          funext j; fin_cases j; rfl
        have h2 : (((tailSharpSystem a d).node κ 0).handle .resume).run
            (tailState a d κ true 0) = pure (.halt true, true) := rfl
        simp only [hx, ↓reduceIte, decide_true, TokenState.next_yield]
        erw [runFrom_iterate_step_succ_of_handle_eq_pure (tailSharpSystem a d) κ 0 rfl (by simp)
          h2 hupd₂]
        rw [TokenState.next_halt_of_target_eq (tailSharpSystem a d) _ true rfl,
          runFrom_iterate_step_of_output_isSome (tailSharpSystem a d) κ 0 rfl,
          Machine.closeProgram_pure, map_pure, Function.comp_apply, ProbComp.eval_pure]
      · simp only [hx, ↓reduceIte, decide_false]
        rw [TokenState.next_halt_of_target_eq (tailSharpSystem a d) ⟨0, .start z, [], ∅, none⟩
            true rfl,
          runFrom_iterate_step_of_output_isSome (tailSharpSystem a d) κ 1 rfl,
          Machine.closeProgram_pure, map_pure, Function.comp_apply, ProbComp.eval_pure]
    simp_rw [hstep, PMF.bind_const]
  rw [pushExec, ProbComp.eval_map, hrun, PMF.pure_map]
  rfl

private theorem eval_pushRun_tailSharpSystem_one_some_false (a d κ : ℕ) (z : List Bool) :
    (pushRun (tailSharpSystem a d) κ z 1).eval (some false) = 0 := by
  rw [eval_pushRun_tailSharpSystem_step]
  simp only [OracleComp.iterate_zero, Machine.runFrom_pure, Machine.closeProgram_pure, map_pure,
    Function.comp_apply, ProbComp.eval_pure, PMF.bind_apply, tsum_eq_zero_iff]
  intro x
  by_cases hx : x.val < a <;> simp [hx, tailSharp_initial, TokenState.next, PMF.pure_apply]

/-- Concrete timeout-tail sharpness (`= a / (d + 1)`): for `a ≤ d + 1`, `tailSharpSystem a d`
between `fuel = 1` and `fuel = 2` achieves distinguishing advantage equal to its `fuel = 1` timeout
probability `(a : ℝ≥0) / (d + 1)`. -/
theorem advantage_tailSharpSystem (a d : ℕ) (ha : a ≤ d + 1) (κ : ℕ) (z : List Bool) :
    Game.advantage (pushGame (tailSharpSystem a d) (fun _ => 1) z κ)
        (pushGame (tailSharpSystem a d) (fun _ => 2) z κ) = (a : ℝ≥0) / (d + 1) ∧
      Game.succProbability (pushTimeoutGame (tailSharpSystem a d) (fun _ => 1) z κ) =
        (a : ℝ≥0) / (d + 1) := by
  have hdiv : ((((a : ℝ≥0∞) / (d + 1)).toReal)) = ((a : ℝ≥0) / (d + 1) : ℝ≥0) := by
    rw [← Nat.cast_succ d, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    push_cast
    rfl
  have htout : Game.succProbability (pushTimeoutGame (tailSharpSystem a d) (fun _ => 1) z κ) =
      (a : ℝ≥0) / (d + 1) := by
    apply NNReal.eq
    rw [Game.coe_succProbability, pushTimeoutGame_apply_true,
      eval_pushRun_tailSharpSystem_one a d ha κ z, hdiv]
  have hnone_eq : (pushGame (tailSharpSystem a d) (fun _ => 1) z κ) false =
      (pushRun (tailSharpSystem a d) κ z 1).eval none := by
    rw [pushGame, pushExec, ProbComp.eval_map, PMF.map_apply, tsum_eq_single none]
    · simp
    · intro r hr
      cases r with
      | none => contradiction
      | some b => cases b <;> simp [eval_pushRun_tailSharpSystem_one_some_false]
  have hfail : Game.failProbability (pushGame (tailSharpSystem a d) (fun _ => 1) z κ) =
      (a : ℝ≥0) / (d + 1) := by
    apply NNReal.eq
    rw [Game.coe_failProbability, hnone_eq, eval_pushRun_tailSharpSystem_one a d ha κ z, hdiv]
  refine ⟨?_, htout⟩
  rw [pushGame, pushGame, eval_pushExec_tailSharpSystem_two a d κ z, Game.advantage_pure_true]
  exact hfail

/-- Trivial 1-party UC protocol returning `some true` on any party input and `()` on network. -/
@[expose] def ucFuelProto : Protocol 1 Unit Bool Unit Unit :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle
        | .inl (_, _), s => pure (some true, s)
        | .inr (), s => pure ((), s) }

/-- Trivial stateless UC adversary making `0` queries per activation. -/
@[expose] def ucFuelAdv : ExecAdversary 1 Unit Bool Unit Unit Unit Unit :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle := fun () s => pure ((), s) }

/-- Single-query UC environment calling party `0` once and outputting `o.getD false`. -/
@[expose] def ucFuelEnv : Environment 1 Unit Bool Unit Unit :=
  fun _ _ => do
    let o ← queryParty (n := 1) 0 ()
    return o.getD false

/-- `ucFuelAdv` makes `0` queries per activation (`tA = 0`). -/
theorem ucFuelAdv_isBounded (κ : ℕ) (C : Finset (Fin 1)) : (ucFuelAdv κ C).IsBounded 0 :=
  ⟨OracleComp.IsCostBounded.pure _ 0, fun () _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- `ucFuelEnv` makes `1` external query (`bZ = 1`). -/
theorem ucFuelEnv_isQueryBounded (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (ucFuelEnv κ z) 1 := by
  rw [ucFuelEnv, queryParty]
  have hq : ProbOracleComp.IsQueryBounded
      (ProbOracleComp.query (spec := execSpec 1 Unit Bool Unit Unit) (.inl ((0 : Fin 1), ()))) 1 :=
    ProbOracleComp.isCostBounded_query (fun _ => 1) _
  simpa only [add_zero] using hq.bind fun o => OracleComp.IsCostBounded.pure (o.getD false) 0

/-- Against honest party `0` (`0 ∉ C`), pull execution `UC.exec ucFuelProto ucFuelAdv` outputs
`true` deterministically, matching `ucPushGame` with `0` error at `fuel = 3 = 2 * 1 * (0 + 1) + 1`.
-/
theorem ucFuel_pull_eq_pure_true {C : Finset (Fin 1)} (h0 : (0 : Fin 1) ∉ C) (κ : ℕ)
    (z : List Bool) :
    ucGame ucFuelProto ucFuelAdv ⟨C, ucFuelEnv, z⟩ κ = PMF.pure true := by
  dsimp only [ucGame, exec, Machine.run, Machine.link, ucFuelEnv, queryParty]
  rw [Machine.closeProgram_bind, Machine.closeProgram_sample]
  have hinit : (execMachine ucFuelProto ucFuelAdv κ C).init = pure ((), ()) := rfl
  erw [hinit, pure_bind, Machine.runFrom_bind, Machine.runFrom_query,
    execMachine_handle_inl_of_notMem ucFuelProto ucFuelAdv κ C h0]
  simp [ucFuelProto, StateT.run]

/-- Concrete pull-to-push fuel exhaustion separation on `ucPushSystem`: with `bZ = 1` and
`tA = 0`, `fuel = 0` yields `pushExec = PMF.pure false` and distinguishing advantage `1` against
`ucGame` whenever `0 ∉ C`, whereas `fuel ≥ 3 = 2 * 1 * (0 + 1) + 1` matches `ucGame` w.p. `1`. -/
theorem advantage_ucFuel_zero {C : Finset (Fin 1)} (h0 : (0 : Fin 1) ∉ C) (κ : ℕ)
    (z : List Bool) :
    Game.advantage (ucPushGame ucFuelProto ucFuelAdv (fun _ => 0) ⟨C, ucFuelEnv, z⟩ κ)
      (ucGame ucFuelProto ucFuelAdv ⟨C, ucFuelEnv, z⟩ κ) = 1 := by
  have hfalse : ucPushGame ucFuelProto ucFuelAdv (fun _ => 0) ⟨C, ucFuelEnv, z⟩ κ =
      PMF.pure false := by
    rw [ucPushGame, pushExec, ProbComp.eval_map, eval_pushRun_zero, PMF.pure_map]
    rfl
  rw [hfalse, ucFuel_pull_eq_pure_true h0 κ z, Game.advantage_pure_false_left]
  apply NNReal.eq
  rw [Game.coe_succProbability, PMF.pure_apply]
  simp

end Sharpness

end Cslib.Crypto.Protocols.UC.Push
