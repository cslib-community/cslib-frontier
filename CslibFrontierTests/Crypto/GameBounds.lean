/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Game
import CslibFrontier.Crypto.Game.Multiplicative
import Mathlib.Analysis.SpecialFunctions.Exp
import CslibFrontier.Languages.Probabilistic.Forking
import CslibFrontier.Probability.Forking
import CslibFrontier.Probability.PMF

/-!
# Game-Hopping Bounds, Multiplicative Games, Forking, and Repeated-Inversion Tests

Consolidated tests for game bounds, multiplicative game composition, forking, and
repeated-inversion games.
-/

set_option linter.privateModule false

section

section

namespace CslibFrontierTests.GameBounds

open Cslib Cslib.Crypto
open scoped NNReal ENNReal

-- Mutual probability bounds compose through an arbitrary common first-stage sampler.
example {α : Type*} (d : PMF α) (game1 game2 : α → Game) (ε : ℝ≥0)
    (h1 : ∀ a, game1 a true ≤ game2 a true + (ε : ℝ≥0∞))
    (h2 : ∀ a, game2 a true ≤ game1 a true + (ε : ℝ≥0∞)) :
    (Game.advantage (d.bind game1) (d.bind game2) : ℝ) ≤ ε := by
  apply Game.advantage_bind_le
  intro a
  simpa using Game.advantage_le_of_apply_le (B := (ε : ℝ≥0∞)) (by simp) (h1 a) (h2 a)

-- Zero advantage is preserved without requiring a finite first-stage type.
example (d : PMF ℕ) (game : ℕ → Game) :
    (Game.advantage (d.bind game) (d.bind game) : ℝ) ≤ 0 := by
  apply Game.advantage_bind_le
  intro n
  simp

-- The finite-error premise matters: top has real value zero, but these games differ maximally.
example : ¬ ((Game.advantage (PMF.pure true) (PMF.pure false) : ℝ) ≤ (⊤ : ℝ≥0∞).toReal) := by
  simp [Game.succProbability]

open Cslib.Probability in
-- NNReal mixture, pointwise error-averaging, support, and bind-commutativity bounds on `Bool`.
example (game1 game2 err : Bool → Game) {ε : ℝ≥0}
    (h : ∀ a, Game.advantage (game1 a) (game2 a) ≤ ε)
    (herr : ∀ x, game1 x true ≤ game2 x true + err x true ∧
      game2 x true ≤ game1 x true + err x true)
    (f g : Bool → Bool → Game) :
    Game.advantage ((PMF.uniformOfFintype Bool).bind game1)
        ((PMF.uniformOfFintype Bool).bind game2) ≤ ε ∧
      Game.advantage ((PMF.pure true).bind game1) ((PMF.pure true).bind game2) ≤ ε ∧
      Game.advantage ((PMF.uniformOfFintype Bool).bind game1)
        ((PMF.uniformOfFintype Bool).bind game2) ≤
        Game.succProbability ((PMF.uniformOfFintype Bool).bind err) ∧
      Game.advantage
        ((PMF.uniformOfFintype Bool).bind fun a =>
          (PMF.pure true).bind fun b => f a b)
        ((PMF.uniformOfFintype Bool).bind fun a =>
          (PMF.pure true).bind fun b => g a b) =
      Game.advantage
        ((PMF.pure true).bind fun b =>
          (PMF.uniformOfFintype Bool).bind fun a => f a b)
        ((PMF.pure true).bind fun b =>
          (PMF.uniformOfFintype Bool).bind fun a => g a b) :=
  ⟨Game.advantage_bind_le_nnreal _ game1 game2 h,
   Game.advantage_bind_le_of_support _ game1 game2 (fun a _ => h a),
   Game.advantage_bind_le_succProbability_bind _ game1 game2 err herr,
   Game.advantage_bind_comm _ _ f g⟩

-- The two continuations agree on `pure true`'s support but disagree at `false`.
example : Game.advantage
    ((PMF.pure true).bind fun bit => PMF.pure bit)
    ((PMF.pure true).bind fun _ => PMF.pure true) ≤ 0 := by
  apply Game.advantage_bind_le_of_support
  intro bit hbit
  have hbit : bit = true := by simpa only [PMF.support_pure, Set.mem_singleton_iff] using hbit
  subst bit
  simp

open Cslib.Probability in
-- Concrete check of `succProbability_uniform_bool_xor`: when `g false = PMF.pure true` and
-- `g true = PMF.pure false`, `guess ^^ bit` is always `true`, so the success probability is `1`.
example :
    (Game.succProbability
      ((PMF.uniformOfFintype Bool).bind fun bit =>
        ((if bit then PMF.pure false else PMF.pure true : Game)).map
          (fun guess => guess ^^ bit)) : ℝ) = 1 := by
  rw [Game.succProbability_uniform_bool_xor]
  simp [Game.succProbability]

open Cslib.Probability in
-- Concrete application of `advantage_le_two_mul_uniform_bool_xor` on `g₀ bit = PMF.pure (!bit)` and
-- `g₁ _ = PMF.pure false` (where the inequality holds with equality `1 ≤ 2 * (1 / 2) + 0`).
example :
    let g₀ : Bool → Game := fun bit => PMF.pure (!bit)
    let g₁ : Bool → Game := fun _ => PMF.pure false
    Game.advantage (g₀ false) (g₀ true) ≤
      2 * Game.advantage
        ((PMF.uniformOfFintype Bool).bind fun bit => (g₀ bit).map (fun guess => guess ^^ bit))
        ((PMF.uniformOfFintype Bool).bind fun bit => (g₁ bit).map (fun guess => guess ^^ bit)) +
      Game.advantage (g₁ false) (g₁ true) :=
  Game.advantage_le_two_mul_uniform_bool_xor (fun bit => PMF.pure (!bit)) (fun _ => PMF.pure false)

open Cslib.Probability in
-- Tightness / refutation test: the factor `2` in `advantage_le_two_mul_uniform_bool_xor` cannot be
-- replaced by `1`. For `g₀ bit = PMF.pure (!bit)` and `g₁ _ = PMF.pure false`, the game gap of `g₀`
-- is `1`, the game gap of `g₁` is `0`, and the hidden-bit XOR mixture advantage is `1 / 2`.
example :
    let g₀ : Bool → Game := fun bit => PMF.pure (!bit)
    let g₁ : Bool → Game := fun _ => PMF.pure false
    ¬ (Game.advantage (g₀ false) (g₀ true) ≤
      1 * Game.advantage
        ((PMF.uniformOfFintype Bool).bind fun bit => (g₀ bit).map (fun guess => guess ^^ bit))
        ((PMF.uniformOfFintype Bool).bind fun bit => (g₁ bit).map (fun guess => guess ^^ bit)) +
      Game.advantage (g₁ false) (g₁ true)) := by
  dsimp only
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_one, Game.coe_advantage,
    Game.succProbability_uniform_bool_xor, Game.succProbability]
  norm_num

end CslibFrontierTests.GameBounds

end

section

namespace CslibFrontierTests.Crypto.GameMultiplicative

open Cslib.Crypto
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)
open scoped ENNReal NNReal

/-- Even two-sided comparisons with multiplier two allow a constant gap. -/
private theorem multiplicative_two_has_constant_advantage :
    let real : Game := PMF.pure true
    let ideal : Game := uniformOfFintype Bool
    (real.succProbability : ℝ) ≤ 2 * (ideal.succProbability : ℝ) ∧
    (real.failProbability : ℝ) ≤ 2 * (ideal.failProbability : ℝ) ∧
    (Game.advantage real ideal : ℝ) = 1 / 2 := by
  dsimp only
  rw [Game.coe_advantage]
  simp [Game.succProbability, Game.failProbability, uniformOfFintype_apply]
  norm_num [ENNReal.toNNReal_ofNat]

example : (Game.advantage (PMF.pure true) (uniformOfFintype Bool) : ℝ) ≤ 2 - 1 + 0 := by
  obtain ⟨hYes, hNo, _⟩ := multiplicative_two_has_constant_advantage
  exact Game.advantage_le_of_output_comparisons _ _ (by norm_num)
    (by simpa only [add_zero] using hYes) (by simpa only [add_zero] using hNo)

private noncomputable def idealWithProgrammingFailure : PMF (Option Bool) :=
  (uniformOfFintype Bool).map fun b => if b then some true else none

private theorem abortGame_accept :
    idealWithProgrammingFailure.map (· == some true) = uniformOfFintype Bool := by
  rw [idealWithProgrammingFailure, PMF.map_comp]
  convert PMF.map_id (uniformOfFintype Bool) using 2
  funext b
  cases b <;> rfl

private theorem abortGame_reject :
    idealWithProgrammingFailure.map (· == some false) = PMF.pure false := by
  rw [idealWithProgrammingFailure, PMF.map_comp]
  convert PMF.map_const (uniformOfFintype Bool) false using 2
  funext b
  cases b <;> rfl

private theorem abortGame_advantage_le {ρ : ℝ} (hρ : 1 ≤ ρ) :
    (Game.advantage (PMF.pure true)
      (idealWithProgrammingFailure.map (· == some true)) : ℝ) ≤ ρ - 1 + 1 / 2 := by
  apply Game.advantage_le_of_multiplicative_comparisons _ _ hρ
  · rw [abortGame_accept]
    have hap : (Game.succProbability (uniformOfFintype Bool) : ℝ) = 1 / 2 := by
      norm_num [Game.succProbability, uniformOfFintype_apply, ENNReal.toNNReal_ofNat]
    rw [hap]
    simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one, NNReal.coe_one]
    linarith
  · rw [abortGame_reject]
    norm_num [Game.failProbability, Game.succProbability]

-- Rejecting after negation still requires `some false`; the ideal abort never counts as a hit.
example :
    (Game.advantage (PMF.pure true)
      (idealWithProgrammingFailure.map (· == some true)) : ℝ) = 1 / 2 := by
  apply le_antisymm (by simpa using abortGame_advantage_le (ρ := 1) le_rfl)
  rw [abortGame_accept, multiplicative_two_has_constant_advantage.2.2]

-- Illustrative FAEST-EM Spend with CRT witness reuse: sHide = 54,069 and Q = 2^64.
-- Only the exponent is taken from the example; the accept/abort games above are finite fixtures.
example :
    let x := (2 : ℝ) ^ 64 * 54069 / (2 : ℝ) ^ 128
    (Game.advantage (PMF.pure true)
      (idealWithProgrammingFailure.map (· == some true)) : ℝ) ≤ x + x ^ 2 + 1 / 2 := by
  intro x
  have hx : |x| ≤ 1 := by norm_num [x, abs_of_nonneg]
  have hρ : 1 ≤ Real.exp x := Real.one_le_exp_iff.mpr (by dsimp [x]; positivity)
  have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
  refine (abortGame_advantage_le hρ).trans ?_
  calc Real.exp x - 1 + 1 / 2 = (Real.exp x - 1 - x) + (x + 1 / 2) := by ring
    _ ≤ x ^ 2 + (x + 1 / 2) := add_le_add_left h _
    _ = x + x ^ 2 + 1 / 2 := by ring

end CslibFrontierTests.Crypto.GameMultiplicative

end

section

namespace CslibFrontierTests.Crypto.Forking

open Cslib Cslib.Probability

/-- Always name the only answer. -/
def always (_ : Unit) (_ : Fin 1 → Bool) : Option (Fin 1) × Unit := (some 0, ())

example : (Forking.accept (PMF.pure ()) always true) = 1 := by
  simp [Forking.accept, always]

/-- The general forking lemma for `always`: `1 - 1 / 2 ≤ frk`. -/
example : (1 : ℝ) / 2 ≤ ((Forking.fork (PMF.pure ()) always).map Option.isSome true).toReal := by
  have h := Forking.sq_div_sub_le_fork one_pos (PMF.pure ()) always
  have hacc : (Forking.accept (PMF.pure ()) always true).toReal = 1 := by
    simp [Forking.accept, always]
  rw [hacc] at h
  simp only [Fintype.card_bool, Nat.cast_ofNat, Nat.cast_one, one_pow, div_one] at h
  linarith

/- ### Oracle programs -/

/-- Ask one query and name it. -/
def askOnce (_ : Unit) : OracleComp (fun _ : Unit => Bool) (Option ℕ × Bool) := do
  let a ← OracleComp.query (spec := fun _ : Unit => Bool) ()
  return (some 0, a)

/-- `askOnce` asks one query. -/
theorem askOnce_queries (s : Unit) : (askOnce s).IsQueryBounded 1 :=
  (OracleComp.IsCostBounded.query ()).bind fun a => OracleComp.IsCostBounded.pure (some 0, a) 0

/-- Forking `askOnce`, which always names its query, succeeds with probability at least
`1 / 4`. -/
example : (1 : ℝ) / 4 ≤ ((Forking.fork (PMF.pure ())
    (OracleComp.forkingAlgorithm false 1 askOnce)).map Option.isSome true).toReal := by
  have h := OracleComp.le_add_sqrt_fork (PMF.pure ()) askOnce false askOnce_queries
  have hacc : ((do
      let s ← PMF.pure ()
      let run ← (OracleComp.interpret OracleComp.countingUniform (askOnce s)).run 0
      return (OracleComp.validIndex 1 run.2 run.1.1).isSome : PMF Bool) true).toReal = 1 := by
    rw [Probability.PMF.monad_bind_eq_bind, PMF.pure_bind, Probability.PMF.monad_bind_eq_bind,
      OracleComp.run_interpret_countingUniform_eq false (askOnce ()) (askOnce_queries ()),
      PMF.bind_map]
    simp [Function.comp_def, askOnce, OracleComp.validIndex]
  rw [hacc] at h
  simp only [Fintype.card_bool, Nat.cast_ofNat, Nat.cast_one, one_mul] at h
  have hsqrt : (1 : ℝ) / 2 ≤ √(((Forking.fork (PMF.pure ())
      (OracleComp.forkingAlgorithm false 1 askOnce)).map Option.isSome true).toReal) := by
    linarith
  nlinarith [Real.sq_sqrt (ENNReal.toReal_nonneg (a := ((Forking.fork (PMF.pure ())
    (OracleComp.forkingAlgorithm false 1 askOnce)).map Option.isSome true))), Real.sqrt_nonneg
    (((Forking.fork (PMF.pure ()) (OracleComp.forkingAlgorithm false 1 askOnce)).map
      Option.isSome true).toReal)]

/-- Both runs of a successful fork of `askOnce` ask the same query. -/
example {j : Fin 1} {out out' : (Option ℕ × Bool) × List Unit}
    (hfork : some (j, out, out') ∈
      (Forking.fork (PMF.pure ()) (OracleComp.forkingAlgorithm false 1 askOnce)).support) :
    out.2.take (j + 1) = out'.2.take (j + 1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, htake, -⟩ := OracleComp.mem_support_fork hfork
  exact htake

/-- Name position `0` without asking any query. -/
def nameWithoutAsking (_ : Unit) : OracleComp (fun _ : Unit => Bool) (Option ℕ × Unit) :=
  pure (some 0, ())

/-- A program that names position `0` without asking any query does not validly name it, so its
fork never succeeds. -/
example : (Forking.fork (PMF.pure ()) (OracleComp.forkingAlgorithm false 1
    nameWithoutAsking)).map Option.isSome true = 0 := by
  simp [Forking.fork, Forking.onTapes,
    OracleComp.forkingAlgorithm, OracleComp.validIndex, nameWithoutAsking]

end CslibFrontierTests.Crypto.Forking

end

end

section

end
