/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazLowerBound
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazParams
import Mathlib.Tactic.NormNum

/-!
# Strict-`module` tests for `RealWPluck.HarnikRazLowerBound`

Exercises YES/NO separation and monotonicity of `harnikRazFn`, boundary behavior outside the active
parameter regime, and non-trivial quantitative size lower bounds (`> 10^6`) at `N = hrN 2 10` for
both `MonotoneRealCircuit 2` and `Cslib.Logic.PL.CuttingPlanes.MonRealDAG`.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Monotone.RealWPluck.HarnikRazLowerBound

open Cslib.Circuits.Monotone.RealWPluck

/-- At `N = hrN 2 10`, `harnikRazFn 2 N` accepts every padded polynomial graph and `Finset.univ`,
and rejects `∅`; outside the active regime (`k = 1`), `harnikRazFn 1 0` rejects `Finset.univ`. -/
example :
    let N := hrN 2 10
    let P₀ : Fin (hrD 2 (hrEll 2 N)) → Fin (hrQ 2 (hrEll 2 N)) := fun _ => ⟨0, hrQ_pos 2 _⟩
    harnikRazFn 2 N (padToN N (hrGraph 2 (hrEll 2 N) P₀)) ∧
      harnikRazFn 2 N Finset.univ ∧
      ¬ harnikRazFn 2 N ∅ ∧
      ¬ harnikRazFn 1 0 Finset.univ := by
  intro N P₀
  have hyes := harnikRazFn_padToN_hrGraph (k := 2) (N := N) le_rfl
    (by decide : hrN 2 (max 10 2) ≤ N) P₀
  refine ⟨hyes, harnikRazFn_mono (Finset.subset_univ _) hyes, not_harnikRazFn_empty 2 N, ?_⟩
  unfold harnikRazFn
  simp

/-- Quantitative non-vacuity at `N = hrN 2 10` (`hrEll 2 N = 10`): any fan-in-2 monotone real
circuit computing `harnikRazFn 2 N` has strictly more than `1000000` gates (in particular, no
size-`0` circuit computes it). -/
example {S : ℕ} (C : MonotoneRealCircuit 2 (hrN 2 10) S)
    (hcomp : ComputesBoolFn C (harnikRazFn 2 (hrN 2 10))) :
    1000000 < S := by
  have hmax : max 10 2 = 10 := by decide
  have hN : hrN 2 (max 10 2) ≤ hrN 2 10 := by rw [hmax]
  have hlb := (harnikRaz_exact_size_lb (k := 2) le_rfl hN C hcomp).right
  have hell : hrEll 2 (hrN 2 10) = 10 := hrEll_hrN (k := 2) le_rfl (by omega)
  rw [hell] at hlb
  have hnum : (1000000 : ℝ) < (1 - (2 : ℝ) ^ (-(20 : ℤ))) * (4 : ℝ) ^ (10 : ℕ) := by norm_num
  have hreal : (1000000 : ℝ) < (S : ℝ) := lt_of_lt_of_le hnum hlb
  exact_mod_cast hreal

/-- Quantitative non-vacuity for `MonRealDAG` at `N = hrN 2 10`: any `MonRealDAG` computing
`harnikRazFn 2 (hrN 2 10)` at threshold `1` has strictly more than `1000000` gates. -/
example (D : Cslib.Logic.PL.CuttingPlanes.MonRealDAG (hrN 2 10) ℝ)
    (hD : ∀ x : Finset (Fin (hrN 2 10)),
      (harnikRazFn 2 (hrN 2 10) x → 1 ≤ D.eval (fun i => decide (i ∈ x))) ∧
      (¬ harnikRazFn 2 (hrN 2 10) x → D.eval (fun i => decide (i ∈ x)) < 1)) :
    1000000 < D.size := by
  have hlb := (monRealDAG_harnikRaz_exact_size_lb le_rfl D hD).right
  have hell : hrEll 2 (hrN 2 10) = 10 := hrEll_hrN (k := 2) le_rfl (by omega)
  rw [hell] at hlb
  have hnum : (1000000 : ℝ) < (1 - (2 : ℝ) ^ (-(20 : ℤ))) * (4 : ℝ) ^ (10 : ℕ) := by norm_num
  have hreal : (1000000 : ℝ) < (D.size : ℝ) := lt_of_lt_of_le hnum hlb
  exact_mod_cast hreal

end CslibFrontierTests.Computability.Circuit.Monotone.RealWPluck.HarnikRazLowerBound
