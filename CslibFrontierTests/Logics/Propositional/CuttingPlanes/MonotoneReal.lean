/-
Copyright (c) 2026 Michael Amir, Alexey Cherepanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Alexey Cherepanov
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.CuttingPlanes.MonotoneReal
import Mathlib.Basic.Real.Basic

set_option linter.privateModule false

/-!
# Tests for `CslibFrontier.Logics.Propositional.CuttingPlanes.MonotoneReal`

Concrete witnesses exercising `MonRealDAG`, `binCount`, `evalWire_*`, `eval_mono`,
`monRealDAG_clique_coloring_exp_lb`, `monRealDAG_clique_coloring_log_lb`, and
`not_exists_polynomiallyBounded_monRealDAG_cliqueColoring` over `ℤ` and `ℝ`.
-/

namespace CslibFrontierTests.CuttingPlanesMonotoneReal

open Cslib Cslib.BitString.Graph Cslib.Circuits Cslib.Circuits.Clique
open Cslib.Logic.PL.CuttingPlanes

/-- 4-gate `MonRealDAG` over `ℤ` computing `2 * x₀ + x₁` with 1 binary gate. -/
private def sampleDAG : MonRealDAG 2 ℤ where
  size := 4
  hPos := by decide
  gates
    | ⟨0, _⟩ => .var 0 0 1 (by omega)
    | ⟨1, _⟩ => .var 1 0 1 (by omega)
    | ⟨2, _⟩ => .unary ⟨0, Nat.zero_lt_two⟩ (fun v => 2 * v) fun _ _ h => by
        dsimp only
        omega
    | ⟨3, _⟩ => .bin ⟨2, Nat.lt_succ_self 2⟩ ⟨1, Nat.lt_succ_of_lt (Nat.lt_succ_self 1)⟩
        (· + ·) fun _ _ _ _ h1 h2 => by omega

example : sampleDAG.binCount = 1 := by
  decide

example : sampleDAG.binCount ≤ sampleDAG.size :=
  sampleDAG.binCount_le_size

private theorem eval_sampleDAG (x : Fin 2 → Bool) :
    sampleDAG.eval x = 2 * (if x 0 then (1 : ℤ) else 0) + (if x 1 then 1 else 0) := by
  change sampleDAG.evalWire x ⟨3, by decide⟩ = _
  rw [sampleDAG.evalWire_bin x ⟨3, by decide⟩ ⟨2, Nat.lt_succ_self 2⟩
      ⟨1, Nat.lt_succ_of_lt (Nat.lt_succ_self 1)⟩ (· + ·) _ rfl,
    sampleDAG.evalWire_unary x ⟨2, by decide⟩ ⟨0, Nat.zero_lt_two⟩ (fun v => 2 * v) _ rfl,
    sampleDAG.evalWire_var x ⟨0, by decide⟩ 0 0 1 _ rfl,
    sampleDAG.evalWire_var x ⟨1, by decide⟩ 1 0 1 _ rfl]

example : sampleDAG.eval ![false, false] = 0 := by
  rw [eval_sampleDAG]
  decide

example : sampleDAG.eval ![true, false] = 2 := by
  rw [eval_sampleDAG]
  decide

example : sampleDAG.eval ![true, true] = 3 := by
  rw [eval_sampleDAG]
  decide

example : sampleDAG.eval ![false, true] ≤ sampleDAG.eval ![true, true] :=
  sampleDAG.eval_mono fun i => by fin_cases i <;> decide

/-- Parameter schedule check at `t = 1`. -/
example : rpR 1 = 2 ∧ rpK 1 = 17 :=
  ⟨rfl, rfl⟩

/-- Instantiation of Pudlák's exponential lower bound over `ℝ` at `t = 1`: any `MonRealDAG` over
`ℝ` separating `17`-cliques from `16`-colorable graphs on `rpN 1` vertices has `≥ 16` binary
gates. -/
example (D : MonRealDAG (edgeCount (rpN 1)) ℝ) (tau : ℝ)
    (hPos : ∀ x, clique (rpN 1) (rpK 1) x = true → tau ≤ D.eval x)
    (hNeg : ∀ x, (graph x).Colorable (rpK 1 - 1) → ¬ tau ≤ D.eval x) :
    16 ≤ D.binCount :=
  monRealDAG_clique_coloring_exp_lb (t := 1) le_rfl D tau hPos hNeg

/-- Instantiation of the logarithmic-clique lower bound over `ℤ` at `m = 11`. -/
example (D : MonRealDAG (edgeCount (2 ^ (4 * 11 ^ 2 + 1))) ℤ) (tau : ℤ)
    (hPos : ∀ x, clique (2 ^ (4 * 11 ^ 2 + 1)) (4 * 11 ^ 2 + 1) x = true → tau ≤ D.eval x)
    (hNeg : ∀ x, (graph x).Colorable (4 * 11 ^ 2) → ¬ tau ≤ D.eval x) :
    2 ^ (11 ^ 3) ≤ D.binCount :=
  monRealDAG_clique_coloring_log_lb (m := 11) le_rfl D tau hPos hNeg

/-- Superpolynomial separation holds across all `[LinearOrder V]`. -/
example : ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧
    ∀ t ≥ 1, ∃ (V : Type) (_ : LinearOrder V)
      (D : MonRealDAG (edgeCount (rpN t)) V) (tau : V),
      D.binCount ≤ f (edgeCount (rpN t)) ∧
      (∀ x, clique (rpN t) (rpK t) x = true → tau ≤ D.eval x) ∧
      (∀ x, (graph x).Colorable (rpK t - 1) → ¬ tau ≤ D.eval x) :=
  not_exists_polynomiallyBounded_monRealDAG_cliqueColoring

end CslibFrontierTests.CuttingPlanesMonotoneReal
