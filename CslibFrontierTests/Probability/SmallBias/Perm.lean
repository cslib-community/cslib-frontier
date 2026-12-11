/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.SmallBias.Perm

/-!
# Tests for Coordinate-Permutation Invariance of Small-Bias Distributions

Concrete witnesses for `CslibFrontier.Probability.SmallBias.Perm`:
* non-uniform point mass `PMF.pure ![true, false]` where swapping coordinates `0` and `1`
  maps `bias ... {0}` (`1`) to `bias X {1}` (`1`, distinct from `bias X {0} = -1`);
* permutation of coordinates on a uniform distribution over `Fin 2 → Bool`
  preserving `IsSmallBias 0`.
-/

namespace CslibFrontierTests.Probability.SmallBias.Perm

open Cslib Cslib.BitString Cslib.Probability

/-- Swapping coordinates on the point mass `![true, false]` moves character `{0}` (`bias = -1`)
to `{1}` (`bias = 1`), witnessing that `bias_map_perm` tracks the nontrivial relabeling. -/
example :
    let X : PMF (Fin 2 → Bool) := PMF.pure ![true, false]
    let π : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    bias (X.map (fun x i => x (π i))) ({0} : Finset (Fin 2)) = 1 ∧
      bias X ({0} : Finset (Fin 2)) = -1 := by
  intro X π
  refine ⟨?_, ?_⟩
  · rw [bias_map_perm]
    simp [X, π, bias, chi, apply_ite ENNReal.toReal]
  · simp [X, bias, chi, apply_ite ENNReal.toReal]

/-- Coordinate permutation invariance of `IsSmallBias` on a 2-bit uniform distribution. -/
example :
    let X : PMF (Fin 2 → Bool) := Probability.PMF.uniformOfFintype (Fin 2 → Bool)
    let π : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    IsSmallBias 0 (X.map (fun x i => x (π i))) := by
  intro X π
  exact (isSmallBias_uniformOfFintype (ι := Fin 2)).map_perm π

end CslibFrontierTests.Probability.SmallBias.Perm
