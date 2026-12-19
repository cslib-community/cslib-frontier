/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (edge-case and negative diagnostic tests for GameHop tactics)

import CslibFrontier.Tactic.GameHop.HybridStep
import CslibFrontier.Tactic.GameHop.ROReprogram
import CslibFrontier.Tactic.GameHop.UntilBad

/-!
# Edge-case and diagnostic tests for `until_bad`, `ro_reprogram`, and `hybrid_step`

Concise regression suite verifying argument validation, symmetry and coercion edge cases,
`game_trans` / `peel_binds` interoperability, sibling-goal preservation, and negative `#guard_msgs`
diagnostics. Library usage is exercised directly by migrated callers in `CslibFrontier/Crypto/`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Tactic.GameHopTactics

open Cslib Cslib.Crypto Cslib.Interactive Cslib.OracleComp Cslib.Probability Cslib.RandomOracle
open scoped ENNReal NNReal

/-! ### `until_bad` edge cases and argument-validation regressions -/

section UntilBadTests

-- Prefix peeling + `OracleComp.IdenticalUntilBad` → `ProbOracleComp` lift + symmetry + sibling-goal
-- preservation + explicit `bad` not swallowed by outer `PMF.bind`.
set_option linter.style.multiGoal false in
example {Key Query State α : Type} {spec : Query → Type}
    (keygen : PMF Key)
    (h₁ h₂ : Key → (q : Query) → StateT State PMF (spec q))
    (bad : State → Prop)
    (hiub : ∀ k, OracleComp.IdenticalUntilBad (h₂ k) (h₁ k) bad)
    (prog : ProbOracleComp spec α) (s : State) (next : Key → α × State → Game)
    (B : ℝ≥0) (hB : ∀ k ∈ keygen.support,
      Pr[ProbOracleComp.runWith (h₂ k) prog s, {x | bad x.2}] ≤ (B : ℝ)) :
    Game.advantage
      (keygen.bind fun k => (ProbOracleComp.runWith (h₁ k) prog s).bind (next k))
      (keygen.bind fun k => (ProbOracleComp.runWith (h₂ k) prog s).bind (next k)) ≤ B ∧
      Nonempty ℕ := by
  constructor
  until_bad bad using [hiub, hB]
  exact ⟨0⟩

/-- `Bool` predicate coercion + reversed `using [hB, hagree]` ordering. -/
example {α β : Type} (μ : PMF α) (f g : α → PMF β) (isBad : α → Bool) (B : ℝ≥0∞)
    (hagree : ∀ a ∈ μ.support, isBad a ≠ true → f a = g a)
    (hB : μ.toOuterMeasure {a | isBad a = true} ≤ B) :
    CloseTo (μ.bind f) (μ.bind g) B := by
  until_bad isBad using [hB, hagree]

/-- Explicit `bad₁` is not silently overridden by a `using` proof for `bad₂`. -/
example {Query State α : Type} {spec : Query → Type}
    {h₁ h₂ : (q : Query) → StateT State PMF (spec q)} {bad₁ bad₂ : State → Prop}
    (hiub₁ : OracleComp.IdenticalUntilBad h₁ h₂ bad₁)
    (_hiub₂ : OracleComp.IdenticalUntilBad h₁ h₂ bad₂)
    (prog : ProbOracleComp spec α) (s : State) (next : α × State → Game) :
    (Game.advantage
      ((ProbOracleComp.runWith h₁ prog s).bind next)
      ((ProbOracleComp.runWith h₂ prog s).bind next) : ℝ) ≤
      Pr[ProbOracleComp.runWith h₁ prog s, {x | bad₁ x.2}] := by
  until_bad bad₁ using _hiub₂
  exact hiub₁

/--
error: until_bad: could not align an identical-until-bad hop in goal
  ↑(Game.advantage ((ProbOracleComp.runWith h₁ prog s).bind next) ((ProbOracleComp.runWith h₂ prog s).bind next)) ≤
    Pr[ProbOracleComp.runWith h₁ prog s, {x | bad x.2}]
Expected stateful `OracleComp.interpret` / `ProbOracleComp.runWith` runs or a `PMF.bind` mixture with a bad event `bad`.
-/
#guard_msgs in
example {Query State α : Type} {spec : Query → Type}
    {h₁ h₂ : (q : Query) → StateT State PMF (spec q)} {bad : State → Prop}
    (hiub : OracleComp.IdenticalUntilBad h₁ h₂ bad)
    (prog : ProbOracleComp spec α) (s : State) (next : α × State → Game) :
    (Game.advantage
      ((ProbOracleComp.runWith h₁ prog s).bind next)
      ((ProbOracleComp.runWith h₂ prog s).bind next) : ℝ) ≤
      Pr[ProbOracleComp.runWith h₁ prog s, {x | bad x.2}] := by
  until_bad (fun _ : ℕ => True) using hiub

/--
error: until_bad: could not align an identical-until-bad hop in goal
  CloseTo (μ.bind f) (μ.bind g) B
Expected stateful `OracleComp.interpret` / `ProbOracleComp.runWith` runs or a `PMF.bind` mixture with a bad event `bad`.
-/
#guard_msgs in
example {α β : Type} (μ : PMF α) (f g : α → PMF β) (bad : Set α) (B : ℝ≥0∞)
    (hagree : ∀ a ∈ μ.support, a ∉ bad → f a = g a)
    (hB : μ.toOuterMeasure bad ≤ B) :
    CloseTo (μ.bind f) (μ.bind g) B := by
  until_bad (fun _ : ℕ => True) using [hagree, hB]

/--
error: until_bad: expected a `Game.advantage`, `(Game.advantage : ℝ)`, `Encryption.advantage`, `Experiment.advantage`, `Game.succProbability`, or `CloseTo` goal
  1 ≤ 2
-/
#guard_msgs in
example : (1 : ℕ) ≤ 2 := by
  until_bad

end UntilBadTests

/-! ### `ro_reprogram` edge cases and argument-validation regressions -/

section ROReprogramTests

/-- Prefix peeling + reversed/unrelated `using [_hwrong, hne]` + exact eager/lazy zero hop. -/
example {Key : Type} (keygen : PMF Key) (q target : Key → Fin 3) (w : Key → Bool)
    (cache : Cache (fun _ : Fin 3 => Bool))
    (_hwrong : ∀ _ : Key, True) (hne : ∀ key, q key ≠ target key) :
    let dist := fun _ : Fin 3 => PMF.uniformOfFintype Bool
    (keygen.bind fun key => answer dist (q key) (Function.update cache (target key) (some (w key))))
      =
    (keygen.bind fun key => (answer dist (q key) cache).map fun p =>
      (p.1, Function.update p.2 (target key) (some (w key)))) := by
  intro dist
  ro_reprogram using [_hwrong, hne]

example (prog : ProbOracleComp (fun _ : Fin 2 => Bool) Bool) :
    let dist := fun _ : Fin 2 => PMF.uniformOfFintype Bool
    Game.advantage
      ((ProbOracleComp.runWith (memoize dist) prog []).map Prod.fst)
      (do
        let table ← PMF.pi dist
        OracleComp.interpret
          (sumHandler ProbComp.unifOracle (fun q => PMF.pure (table q))) prog) ≤ 0 := by
  intro dist
  ro_reprogram

/--
error: ro_reprogram: could not match a lazy random-oracle commutation or reprogramming rule in goal
  ((answer dist 0 cache).bind fun p₁ => (answer dist 1 p₁.2).bind fun p₂ => k p₁.1 p₂.1 p₂.2) =
    (answer dist 1 cache).bind fun p₂ => (answer dist 0 p₂.2).bind fun p₁ => k p₁.1 p₂.1 p₁.2
-/
#guard_msgs in
example (cache : Cache (fun _ : Fin 3 => Bool))
    (k : Bool → Bool → Cache (fun _ : Fin 3 => Bool) → PMF Bool) :
    let dist := fun _ : Fin 3 => PMF.uniformOfFintype Bool
    ((answer dist 0 cache).bind fun p₁ =>
      (answer dist 1 p₁.2).bind fun p₂ => k p₁.1 p₂.1 p₂.2) =
    ((answer dist 1 cache).bind fun p₂ =>
      (answer dist 0 p₂.2).bind fun p₁ => k p₁.1 p₂.1 p₁.2) := by
  intro dist
  ro_reprogram (42 : ℕ)

/--
error: ro_reprogram: expected a `PMF` equality, `Game.advantage`, `(Game.advantage : ℝ)`, `Encryption.advantage`, `Experiment.advantage`, `Game.succProbability`, or `CloseTo` goal
  1 ≤ 2
-/
#guard_msgs in
example : (1 : ℕ) ≤ 2 := by
  ro_reprogram

end ROReprogramTests

/-! ### `hybrid_step` edge cases and argument-validation regressions -/

section HybridStepTests

/-- Reversed `using [hB, hstep]` recognizes `hstep` and discharges `hB`, including `ℝ≥0 → ℝ`. -/
example (G₀ G₁ : Game) (H : ℕ → Game) (q : ℕ) (ε B : ℝ≥0)
    (h0 : G₀ = H 0) (hq : G₁ = H q)
    (hstep : ∀ i < q, Game.advantage (H (i + 1)) (H i) ≤ ε)
    (hB : ((q : ℝ) * (ε : ℝ)) ≤ (B : ℝ)) :
    (Game.advantage G₀ G₁ : ℝ) ≤ (B : ℝ) := by
  hybrid_step H, q using [hB, hstep]

/-- Explicit `hybrid_step H, q` handles reversed `(H q, H 0)` on `advantage_hybrid_average`. -/
example (H : ℕ → Game) (q : ℕ) [NeZero q] :
    Game.advantage (H q) (H 0) ≤ (q : ℝ≥0) *
      Game.advantage
        ((PMF.uniformOfFintype (Fin q)).bind
          (fun i => if i.val < q then H i.val else PMF.pure false))
        ((PMF.uniformOfFintype (Fin q)).bind
          (fun i => if i.val < q then H (i.val + 1) else PMF.pure false)) := by
  hybrid_step H, q

/-- Regression: a 0-argument `using` term and a mismatched-mode (`ℝ` on `ℝ≥0`) step bound are
skipped cleanly without crashing `mkAppM` or misreading the 0-arg proof as a uniform per-step
bound, falling through to the exact `Fin q` telescope bound. -/
example (H : ℕ → Game) (q : ℕ) (g₀ g₁ : Game) (ε B : ℝ≥0) (εR : ℝ)
    (_hZeroArg : Game.advantage g₀ g₁ ≤ ε)
    (_hWrongMode : ∀ i < q, (Game.advantage (H i) (H (i + 1)) : ℝ) ≤ εR)
    (hSum : ∑ i : Fin q, Game.advantage (H i.val) (H (i.val + 1)) ≤ B) :
    Game.advantage (H 0) (H q) ≤ B := by
  hybrid_step H, q using [_hZeroArg, _hWrongMode, hSum]

/-- `Game.hybridFamily` auto-endpoint simplification + `game_trans` metavariable interop. -/
example {R : Type} {m : ℕ} (run : (Fin m → PMF R) → Game) (d₁ d₂ : PMF R) (ε : ℝ≥0)
    (hstep : ∀ i : Fin m,
      Game.advantage
        (run (Game.hybridFamily (fun _ => d₁) (fun _ => d₂) i.val))
        (run (Game.hybridFamily (fun _ => d₁) (fun _ => d₂) (i.val + 1))) ≤ ε) :
    Game.advantage (run (fun _ => d₁)) (run (fun _ => d₂)) ≤ (m : ℝ≥0) * ε := by
  hybrid_step (fun k => run (Game.hybridFamily (fun _ => d₁) (fun _ => d₂) k)) using hstep

/--
error: hybrid_step: could not infer hybrid family `H`; supply it via `hybrid_step H`
-/
#guard_msgs in
example (g₀ g₁ : Game) (B : ℝ≥0) : Game.advantage g₀ g₁ ≤ B := by
  hybrid_step

/--
error: hybrid_step: expected a `Game.advantage`, `(Game.advantage : ℝ)`, `Encryption.advantage`, `Experiment.advantage`, `Game.succProbability` goal
  1 ≤ 2
-/
#guard_msgs in
example : (1 : ℕ) ≤ 2 := by
  hybrid_step

end HybridStepTests

end CslibFrontierTests.Tactic.GameHopTactics
