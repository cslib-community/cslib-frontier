/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Game.Automation.Init
public import CslibFrontier.Crypto.Game.CloseTo
public import CslibFrontier.Crypto.Game.Eval
public import CslibFrontier.Crypto.Game.Order
public import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event

/-!
# Automation spine for security games, statistical closeness, and negligibility

This companion module equips the canonical game-based security spine (`Game.advantage`,
`Game.succProbability`, `Game.failProbability`, `Game.Indistinguishable`,
`Game.IndistinguishableWithError`, `CloseTo`, and `Negligible`) with a 4-tier automation API
without modifying `CslibFrontier.Crypto.Game`:

* **Domain simp set (`game_norm`)**: confluent normal-form reductions for `simp only [game_norm]`
  — self-advantage, comparison with `PMF.pure false` / `PMF.pure true`, `Bool.not` complementation,
  complementary probability sums, reflexive indistinguishability, reflexive `CloseTo`, and
  `negligible_zero`.
* **Scoped `grind` equations and patterns (`open scoped Cslib.Crypto.Game`)**: Tier 2 equations
  for `ℝ≥0` and `ℝ`-coerced game probabilities and advantages together with Tier 3
  `scoped grind_pattern` inequality and transitivity rules (`0 ≤`, `≤ 1`, symmetry, triangle
  inequality, `CloseTo` symmetry/monotonicity/transitivity, `Indistinguishable` and
  `IndistinguishableWithError` symmetry/monotonicity/transitivity, and `Negligible` monotonicity).

## Main results

* `Cslib.Crypto.Game.succProbability_pure_true`, `Cslib.Crypto.Game.succProbability_pure_false`,
  `Cslib.Crypto.Game.failProbability_pure_true`, `Cslib.Crypto.Game.failProbability_pure_false`,
  `Cslib.Crypto.Game.succProbability_pure`, `Cslib.Crypto.Game.failProbability_pure`: exact
  success and failure probabilities of deterministic games.
* `Cslib.Crypto.Game.failProbability_not`, `Cslib.Crypto.Game.failProbability_le_one`,
  `Cslib.Crypto.Game.failProbability_add_succProbability`,
  `Cslib.Crypto.Game.advantage_eq_zero_iff`: complementation, upper bound, and zero-advantage
  characterization.
* `Cslib.Crypto.Game.coe_advantage_self`, `Cslib.Crypto.Game.coe_advantage_nonneg`,
  `Cslib.Crypto.Game.coe_advantage_le_one`, `Cslib.Crypto.Game.coe_advantage_comm`,
  `Cslib.Crypto.Game.coe_advantage_triangle`, `Cslib.Crypto.Game.coe_succProbability_nonneg`,
  `Cslib.Crypto.Game.coe_succProbability_le_one`, `Cslib.Crypto.Game.coe_failProbability_nonneg`,
  `Cslib.Crypto.Game.coe_failProbability_le_one`,
  `Cslib.Crypto.Game.coe_succProbability_add_failProbability`,
  `Cslib.Crypto.Game.coe_succProbability_sub_le_advantage`,
  `Cslib.Crypto.Game.coe_advantage_le_of_closeTo`: `ℝ`-valued bounds and identities
  enabling linear-arithmetic closure in `grind`.
* `Cslib.Crypto.Game.IndistinguishableWithError.refl`,
  `Cslib.Crypto.Game.IndistinguishableWithError.trans_le`,
  `Cslib.Crypto.Game.IndistinguishableWithError.congr`,
  `Cslib.Crypto.Game.IndistinguishableWithError.symm_iff`,
  `Cslib.Crypto.Game.Indistinguishable.congr`, `Cslib.Crypto.Game.Indistinguishable.symm_iff`:
  reflexivity, monotone transitivity, congruence, and symmetry equivalences for game families.
* `Cslib.Probability.CloseTo.refl_any`, `Cslib.Probability.CloseTo.of_eq`,
  `Cslib.Probability.CloseTo.symm_iff`, `Cslib.Probability.CloseTo.of_one_le`,
  `Cslib.Probability.CloseTo.trans_le`: reflexivity at any budget, equality, symmetry equivalence,
  unit-budget closeness, and monotone transitivity.
* `Cslib.Crypto.Negligible.congr_iff`, `Cslib.Crypto.Negligible.of_eventually_zero`: pointwise
  congruence equivalence and eventual-zero negligibility.
-/

public section

namespace Cslib.Crypto.Game

open Cslib.Probability
open scoped ENNReal NNReal

/-! ### Deterministic games, complementation, and zero-advantage characterization -/

/-- Certain success has success probability `1`. -/
@[game_norm] theorem succProbability_pure_true :
    succProbability (PMF.pure true) = 1 := by
  simp [succProbability]

/-- Certain failure has success probability `0`. -/
@[game_norm] theorem succProbability_pure_false :
    succProbability (PMF.pure false) = 0 := by
  simp [succProbability]

/-- Certain success has failure probability `0`. -/
@[game_norm] theorem failProbability_pure_true :
    failProbability (PMF.pure true) = 0 := by
  simp [failProbability]

/-- Certain failure has failure probability `1`. -/
@[game_norm] theorem failProbability_pure_false :
    failProbability (PMF.pure false) = 1 := by
  simp [failProbability]

/-- A deterministic game `PMF.pure b` succeeds with probability `1` if `b` is `true` and `0`
otherwise. -/
theorem succProbability_pure (b : Bool) :
    succProbability (PMF.pure b) = if b then 1 else 0 := by
  cases b <;> simp [succProbability]

/-- A deterministic game `PMF.pure b` fails with probability `0` if `b` is `true` and `1`
otherwise. -/
theorem failProbability_pure (b : Bool) :
    failProbability (PMF.pure b) = if b then 0 else 1 := by
  cases b <;> simp [failProbability]

/-- Complementing a game's answer sends failure probability to success probability. -/
@[game_norm] theorem failProbability_not (game : Game) :
    failProbability (game.map Bool.not) = succProbability game := by
  simp [failProbability, succProbability]

/-- Failure probability is at most one. -/
theorem failProbability_le_one (game : Game) : failProbability game ≤ 1 := by
  simpa using ENNReal.toNNReal_mono ENNReal.one_ne_top (PMF.coe_le_one game false)

/-- Failure probability and success probability sum to one. -/
@[game_norm] theorem failProbability_add_succProbability (game : Game) :
    failProbability game + succProbability game = 1 := by
  rw [add_comm, succProbability_add_failProbability]

/-- Two Boolean games have distinguishing advantage `0` if and only if they have the same output
distribution. -/
@[game_norm] theorem advantage_eq_zero_iff {g₁ g₂ : Game} :
    advantage g₁ g₂ = 0 ↔ g₁ = g₂ := by
  constructor
  · intro h
    have hsucc : succProbability g₁ = succProbability g₂ := nnDist_eq_zero.mp h
    have htrue : g₁ true = g₂ true := by
      rw [← coe_succProbability_ennreal, ← coe_succProbability_ennreal, hsucc]
    exact Probability.PMF.ext_bool htrue
  · rintro rfl
    exact advantage_self g₁

/-! ### Real-valued bounds and identities for linear arithmetic -/

/-- As a real number, the advantage of a game against itself is `0`. -/
theorem coe_advantage_self (g : Game) :
    (advantage g g : ℝ) = 0 := by
  rw [advantage_self, NNReal.coe_zero]

/-- As a real number, distinguishing advantage is nonnegative. -/
theorem coe_advantage_nonneg (g₁ g₂ : Game) :
    (0 : ℝ) ≤ advantage g₁ g₂ :=
  NNReal.coe_nonneg _

/-- As a real number, distinguishing advantage is at most one. -/
theorem coe_advantage_le_one (g₁ g₂ : Game) :
    (advantage g₁ g₂ : ℝ) ≤ 1 :=
  NNReal.coe_le_one.mpr (advantage_le_one g₁ g₂)

/-- As a real number, swapping the two games preserves advantage. -/
theorem coe_advantage_comm (g₁ g₂ : Game) :
    (advantage g₁ g₂ : ℝ) = advantage g₂ g₁ :=
  congrArg NNReal.toReal (advantage_comm g₁ g₂)

/-- As a real number, distinguishing advantage obeys the triangle inequality. -/
theorem coe_advantage_triangle (g₁ g₂ g₃ : Game) :
    (advantage g₁ g₃ : ℝ) ≤ advantage g₁ g₂ + advantage g₂ g₃ := by
  exact_mod_cast advantage_triangle g₁ g₂ g₃

/-- As a real number, success probability is nonnegative. -/
theorem coe_succProbability_nonneg (g : Game) :
    (0 : ℝ) ≤ succProbability g :=
  NNReal.coe_nonneg _

/-- As a real number, success probability is at most one. -/
theorem coe_succProbability_le_one (g : Game) :
    (succProbability g : ℝ) ≤ 1 :=
  NNReal.coe_le_one.mpr (succProbability_le_one g)

/-- As a real number, failure probability is nonnegative. -/
theorem coe_failProbability_nonneg (g : Game) :
    (0 : ℝ) ≤ failProbability g :=
  NNReal.coe_nonneg _

/-- As a real number, failure probability is at most one. -/
theorem coe_failProbability_le_one (g : Game) :
    (failProbability g : ℝ) ≤ 1 :=
  NNReal.coe_le_one.mpr (failProbability_le_one g)

/-- As real numbers, success probability and failure probability sum to one. -/
theorem coe_succProbability_add_failProbability (g : Game) :
    (succProbability g : ℝ) + failProbability g = 1 := by
  exact_mod_cast succProbability_add_failProbability g

/-- The signed real difference of two success probabilities is bounded above by their
distinguishing advantage. -/
theorem coe_succProbability_sub_le_advantage (g₁ g₂ : Game) :
    (succProbability g₁ : ℝ) - succProbability g₂ ≤ advantage g₁ g₂ := by
  rw [coe_advantage]
  exact le_abs_self _

/-- If two games are `ε`-close with finite `ε : ℝ≥0∞`, then their real-valued distinguishing
advantage is at most `ε.toReal`. -/
theorem coe_advantage_le_of_closeTo {g₁ g₂ : Game} {ε : ℝ≥0∞}
    (h : CloseTo g₁ g₂ ε) (hε : ε ≠ ⊤) :
    (advantage g₁ g₂ : ℝ) ≤ ε.toReal := by
  have hnn : CloseTo g₁ g₂ (ε.toNNReal : ℝ≥0∞) := by
    rwa [ENNReal.coe_toNNReal hε]
  exact NNReal.coe_le_coe.mpr (closeTo_iff_advantage_le.mp hnn)

/-! ### Reflexivity, congruence, and symmetry for `Indistinguishable` and
`IndistinguishableWithError` -/

/-- Every family of games is concretely indistinguishable from itself at any nonnegative error
budget `ε`. -/
@[game_norm] theorem IndistinguishableWithError.refl {Adversary : Type*}
    (game : Adversary → ℕ → Game) (Admissible : Adversary → Prop) (ε : ℕ → ℝ≥0) :
    IndistinguishableWithError game game Admissible ε :=
  fun _ _ _ => (advantage_self _).trans_le zero_le

/-- Monotone transitivity for `IndistinguishableWithError`: chains two concrete error budgets into
any pointwise upper bound `η`. -/
theorem IndistinguishableWithError.trans_le {Adversary : Type*}
    {first middle last : Adversary → ℕ → Game} {Admissible : Adversary → Prop}
    {ε δ η : ℕ → ℝ≥0}
    (h₁ : IndistinguishableWithError first middle Admissible ε)
    (h₂ : IndistinguishableWithError middle last Admissible δ)
    (hle : ∀ n, ε n + δ n ≤ η n) :
    IndistinguishableWithError first last Admissible η :=
  (h₁.trans h₂).mono hle

/-- Replacing either family by a game family that agrees on every admissible adversary preserves
`IndistinguishableWithError`. -/
theorem IndistinguishableWithError.congr {Adversary : Type*}
    {game₁ game₂ game₁' game₂' : Adversary → ℕ → Game} {Admissible : Adversary → Prop}
    {ε : ℕ → ℝ≥0}
    (h₁ : ∀ a, Admissible a → ∀ n, game₁ a n = game₁' a n)
    (h₂ : ∀ a, Admissible a → ∀ n, game₂ a n = game₂' a n) :
    IndistinguishableWithError game₁ game₂ Admissible ε ↔
      IndistinguishableWithError game₁' game₂' Admissible ε := by
  constructor <;> intro h a ha n
  · rw [← h₁ a ha n, ← h₂ a ha n]
    exact h a ha n
  · rw [h₁ a ha n, h₂ a ha n]
    exact h a ha n

/-- Swapping the two families gives an equivalent `IndistinguishableWithError` statement. -/
theorem IndistinguishableWithError.symm_iff {Adversary : Type*}
    {game₁ game₂ : Adversary → ℕ → Game} {Admissible : Adversary → Prop} {ε : ℕ → ℝ≥0} :
    IndistinguishableWithError game₁ game₂ Admissible ε ↔
      IndistinguishableWithError game₂ game₁ Admissible ε :=
  ⟨IndistinguishableWithError.symm, IndistinguishableWithError.symm⟩

/-- Replacing either family by a game family that agrees on every admissible adversary preserves
`Indistinguishable`. -/
theorem Indistinguishable.congr {Adversary : Type*}
    {game₁ game₂ game₁' game₂' : Adversary → ℕ → Game} {Admissible : Adversary → Prop}
    (h₁ : ∀ a, Admissible a → ∀ n, game₁ a n = game₁' a n)
    (h₂ : ∀ a, Admissible a → ∀ n, game₂ a n = game₂' a n) :
    Indistinguishable game₁ game₂ Admissible ↔
      Indistinguishable game₁' game₂' Admissible := by
  constructor <;> intro h a ha
  · exact (h a ha).congr fun n => by rw [h₁ a ha n, h₂ a ha n]
  · exact (h a ha).congr fun n => by rw [h₁ a ha n, h₂ a ha n]

/-- Swapping the two families gives an equivalent `Indistinguishable` statement. -/
theorem Indistinguishable.symm_iff {Adversary : Type*}
    {game₁ game₂ : Adversary → ℕ → Game} {Admissible : Adversary → Prop} :
    Indistinguishable game₁ game₂ Admissible ↔
      Indistinguishable game₂ game₁ Admissible :=
  ⟨Indistinguishable.symm, Indistinguishable.symm⟩

end Cslib.Crypto.Game

/-! ### `CloseTo` and `Negligible` normalization helpers -/

namespace Cslib.Probability.CloseTo

open scoped ENNReal

/-- Every distribution is `ε`-close to itself for any budget `ε : ℝ≥0∞`. -/
@[game_norm] theorem refl_any {α : Type*} (μ : PMF α) (ε : ℝ≥0∞) : CloseTo μ μ ε :=
  (CloseTo.refl μ).mono zero_le

/-- Equal distributions are `ε`-close for any budget `ε : ℝ≥0∞`. -/
theorem of_eq {α : Type*} {μ ν : PMF α} (h : μ = ν) (ε : ℝ≥0∞) : CloseTo μ ν ε :=
  h ▸ refl_any μ ε

/-- Statistical closeness is symmetric as a logical equivalence. -/
theorem symm_iff {α : Type*} {μ ν : PMF α} {ε : ℝ≥0∞} :
    CloseTo μ ν ε ↔ CloseTo ν μ ε :=
  ⟨CloseTo.symm, CloseTo.symm⟩

/-- Any two distributions are within statistical distance `ε` whenever `1 ≤ ε`. -/
theorem of_one_le {α : Type*} (μ ν : PMF α) {ε : ℝ≥0∞} (hε : 1 ≤ ε) :
    CloseTo μ ν ε := fun event =>
  (Cslib.Probability.PMF.toOuterMeasure_le_one μ event).trans (hε.trans le_add_self)

/-- Monotone transitivity for `CloseTo`: chains `CloseTo μ ν ε` and `CloseTo ν ρ δ` into any
upper bound `ε + δ ≤ η`. -/
theorem trans_le {α : Type*} {μ ν ρ : PMF α} {ε δ η : ℝ≥0∞}
    (h₁ : CloseTo μ ν ε) (h₂ : CloseTo ν ρ δ) (hle : ε + δ ≤ η) :
    CloseTo μ ρ η :=
  (h₁.trans h₂).mono hle

end Cslib.Probability.CloseTo

namespace Cslib.Crypto.Negligible

open scoped NNReal

/-- Pointwise equal functions are equally negligible. -/
theorem congr_iff {ε δ : ℕ → ℝ≥0} (h : ∀ n, ε n = δ n) :
    Negligible ε ↔ Negligible δ :=
  ⟨fun hε => hε.congr h, fun hδ => hδ.congr fun n => (h n).symm⟩

/-- Any function that is eventually zero is negligible. -/
theorem of_eventually_zero {ε : ℕ → ℝ≥0} (h : ∀ᶠ n in Filter.atTop, ε n = 0) :
    Negligible ε :=
  negligible_zero.congr' (h.mono fun _ hn => hn.symm)

end Cslib.Crypto.Negligible

/-! ### Tier 4 (`game_norm`) and Tier 2/3 (`scoped grind`) registrations -/

attribute [game_norm]
  Cslib.Crypto.Game.advantage_self
  Cslib.Crypto.Game.advantage_pure_false
  Cslib.Crypto.Game.advantage_pure_false_left
  Cslib.Crypto.Game.advantage_pure_true
  Cslib.Crypto.Game.advantage_pure_true_left
  Cslib.Crypto.Game.advantage_not
  Cslib.Crypto.Game.succProbability_not
  Cslib.Crypto.Game.succProbability_add_failProbability
  Cslib.Crypto.Game.Indistinguishable.refl
  Cslib.Probability.CloseTo.refl
  Cslib.Crypto.negligible_zero
  NNReal.coe_zero
  NNReal.coe_one

namespace Cslib.Crypto.Game

open Cslib.Probability
open scoped ENNReal NNReal

attribute [scoped grind =]
  advantage_self
  advantage_pure_false
  advantage_pure_false_left
  advantage_pure_true
  advantage_pure_true_left
  advantage_not
  succProbability_not
  failProbability_not
  succProbability_pure_true
  succProbability_pure_false
  failProbability_pure_true
  failProbability_pure_false
  succProbability_add_failProbability
  failProbability_add_succProbability
  advantage_eq_zero_iff
  coe_advantage_self
  coe_succProbability_add_failProbability

scoped grind_pattern Indistinguishable.refl => Indistinguishable game game Admissible
scoped grind_pattern IndistinguishableWithError.refl =>
  IndistinguishableWithError game game Admissible ε
scoped grind_pattern CloseTo.refl_any => CloseTo μ μ ε
scoped grind_pattern negligible_zero => Negligible (fun _ => 0)

scoped grind_pattern succProbability_le_one => succProbability game
scoped grind_pattern failProbability_le_one => failProbability game
scoped grind_pattern advantage_le_one => advantage game1 game2
scoped grind_pattern advantage_comm => advantage game1 game2
scoped grind_pattern advantage_triangle => advantage first middle, advantage middle last

scoped grind_pattern coe_advantage_nonneg => (advantage g₁ g₂ : ℝ)
scoped grind_pattern coe_advantage_le_one => (advantage g₁ g₂ : ℝ)
scoped grind_pattern coe_advantage_comm => (advantage g₁ g₂ : ℝ)
scoped grind_pattern coe_advantage_triangle => (advantage g₁ g₂ : ℝ), (advantage g₂ g₃ : ℝ)
scoped grind_pattern coe_succProbability_nonneg => (succProbability g : ℝ)
scoped grind_pattern coe_succProbability_le_one => (succProbability g : ℝ)
scoped grind_pattern coe_failProbability_nonneg => (failProbability g : ℝ)
scoped grind_pattern coe_failProbability_le_one => (failProbability g : ℝ)
scoped grind_pattern coe_succProbability_sub_le_advantage =>
  (succProbability g₁ : ℝ), (succProbability g₂ : ℝ)
scoped grind_pattern coe_advantage_le_of_closeTo => CloseTo g₁ g₂ ε, (advantage g₁ g₂ : ℝ)

scoped grind_pattern CloseTo.symm => CloseTo μ ν ε
scoped grind_pattern CloseTo.trans_le => CloseTo μ ν ε, CloseTo ν ρ δ, CloseTo μ ρ η
scoped grind_pattern CloseTo.mono => CloseTo μ ν ε, CloseTo μ ν δ
scoped grind_pattern CloseTo.of_one_le => CloseTo μ ν ε
scoped grind_pattern CloseTo.map => CloseTo μ ν ε, CloseTo (μ.map f) (ν.map f) ε
scoped grind_pattern CloseTo.bind_left => CloseTo μ ν ε, CloseTo (μ.bind f) (ν.bind f) ε
scoped grind_pattern advantage_map_le_of_closeTo => CloseTo μ ν ε, advantage (μ.map f) (ν.map f)
scoped grind_pattern advantage_bind_le_of_closeTo =>
  CloseTo μ ν ε, advantage (μ.bind test) (ν.bind test)

scoped grind_pattern Indistinguishable.symm => Indistinguishable game1 game2 Admissible
scoped grind_pattern Indistinguishable.trans =>
  Indistinguishable first middle Admissible, Indistinguishable middle last Admissible
scoped grind_pattern IndistinguishableWithError.symm =>
  IndistinguishableWithError game1 game2 Admissible ε
scoped grind_pattern IndistinguishableWithError.trans_le =>
  IndistinguishableWithError first middle Admissible ε,
  IndistinguishableWithError middle last Admissible δ,
  IndistinguishableWithError first last Admissible η
scoped grind_pattern IndistinguishableWithError.mono =>
  IndistinguishableWithError game1 game2 Admissible ε,
  IndistinguishableWithError game1 game2 Admissible δ
scoped grind_pattern IndistinguishableWithError.indistinguishable =>
  IndistinguishableWithError game1 game2 Admissible ε, Negligible ε

scoped grind_pattern negligible_of_le => Negligible δ, Negligible ε
scoped grind_pattern Negligible.add_fun => Negligible ε, Negligible δ

end Cslib.Crypto.Game

end
