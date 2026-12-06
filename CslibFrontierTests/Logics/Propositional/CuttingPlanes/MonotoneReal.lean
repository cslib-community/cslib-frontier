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

Concrete witnesses exercising `MonRealPrefix`, `MonRealDAG`, `binCount`, `eval_mono`,
`monRealDAG_clique_coloring_exp_lb`, `monRealDAG_clique_coloring_log_lb`, and
`not_exists_polynomiallyBounded_monRealDAG_cliqueColoring` over `ℤ` and `ℝ`.
-/

namespace CslibFrontierTests.CuttingPlanesMonotoneReal

open Cslib Cslib.BitString.Graph Cslib.Circuits Cslib.Circuits.Clique
open Cslib.Logic.PL.CuttingPlanes

/-- 4-gate `MonRealPrefix` over `ℤ` computing `2 * x₀ + x₁` with 1 binary gate. -/
private def p0 : MonRealPrefix 2 ℤ := ⟨0, fun t => Fin.elim0 t⟩
private def g0 : MonRealGate 2 ℤ p0.size := .var 0 0 1 (by omega)
private def p1 : MonRealPrefix 2 ℤ := p0.snoc g0
private def g1 : MonRealGate 2 ℤ p1.size := .var 1 0 1 (by omega)
private def p2 : MonRealPrefix 2 ℤ := p1.snoc g1
private def g2 : MonRealGate 2 ℤ p2.size :=
  .unary ⟨0, by decide⟩ (fun v => 2 * v) fun _ _ h => by
    dsimp only
    omega
private def p3 : MonRealPrefix 2 ℤ := p2.snoc g2
private def g3 : MonRealGate 2 ℤ p3.size :=
  .bin ⟨2, by decide⟩ ⟨1, by decide⟩ (· + ·) fun _ _ _ _ h1 h2 => by omega
private def samplePrefix : MonRealPrefix 2 ℤ := p3.snoc g3

private def sampleDAG : MonRealDAG 2 ℤ :=
  samplePrefix.toDAG 3 (by decide)

example : sampleDAG.binCount = 1 := by
  decide

example : sampleDAG.binCount ≤ sampleDAG.size :=
  sampleDAG.binCount_le_size

private theorem eval_sampleDAG (x : Fin 2 → Bool) :
    sampleDAG.eval x = 2 * (if x 0 then (1 : ℤ) else 0) + (if x 1 then 1 else 0) := by
  rw [sampleDAG, MonRealPrefix.eval_toDAG]
  change (p3.snoc g3).evalWire x p3.size (Nat.lt_succ_self p3.size) = _
  rw [MonRealPrefix.evalWire_snoc_last p3 g3 x]
  dsimp only [g3]
  have h2 : p3.evalWire x 2 (by decide) = 2 * (if x 0 then (1 : ℤ) else 0) := by
    change (p2.snoc g2).evalWire x p2.size (Nat.lt_succ_self p2.size) = _
    rw [MonRealPrefix.evalWire_snoc_last p2 g2 x]
    dsimp only [g2]
    change 2 * (p1.snoc g1).evalWire x 0 (Nat.lt_succ_of_lt (by decide)) = _
    rw [MonRealPrefix.evalWire_snoc_lt p1 g1 x 0 (by decide)]
    change 2 * (p0.snoc g0).evalWire x p0.size (Nat.lt_succ_self p0.size) = _
    rw [MonRealPrefix.evalWire_snoc_last p0 g0 x]
    rfl
  have h1 : p3.evalWire x 1 (by decide) = if x 1 then (1 : ℤ) else 0 := by
    change (p2.snoc g2).evalWire x 1 (Nat.lt_succ_of_lt (by decide)) = _
    rw [MonRealPrefix.evalWire_snoc_lt p2 g2 x 1 (by decide)]
    change (p1.snoc g1).evalWire x p1.size (Nat.lt_succ_self p1.size) = _
    rw [MonRealPrefix.evalWire_snoc_last p1 g1 x]
    rfl
  rw [h2, h1]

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
example : rpR 1 = 2 ∧ rpK 1 = 17 ∧ rpK 1 ≤ rpN 1 :=
  ⟨rfl, rfl, rpK_le_rpN 1⟩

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
