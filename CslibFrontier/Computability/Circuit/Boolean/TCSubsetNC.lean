/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
import CslibFrontier.Computability.Circuit.Boolean.WeightedThresholdNC

/-!
# `TCⁱ ⊆ NCⁱ⁺¹`

For the nonuniform gate-counted classes, a polynomial-size majority circuit of depth
`O((log n)^i)` has an equivalent polynomial-size De Morgan circuit of depth `O((log n)^(i+1))`,
even when a majority gate reads a wire arbitrarily many times. Both the per-circuit simulation and
the hierarchy inclusions are obtained by embedding majority gates into real-weight threshold gates
via `Threshold.ofMajority` and applying `WeightedThresholdNC`.

## Main results

* `Cslib.Circuits.Boolean.Unbounded.exists_deMorgan_simulation_tc` bounds the size and depth
  of the simulation of each circuit, including circuits on empty input.
* `Cslib.Circuits.Boolean.TC_subset_NC_succ` and `Cslib.Circuits.Boolean.TC0_subset_NC_one`
  give the nonuniform class containments.
-/

public section

namespace Cslib.Circuits.Boolean

namespace Unbounded

/-- **De Morgan circuits simulate `TC` circuits**: a `TC` circuit with `n` inputs, `s` gates and
depth `d` has an equivalent De Morgan circuit with at most
`s · 70 (K + 1) ((K + 2) ^ 2 + 2) ^ 2` gates and depth at most
`(9 + 2 ⌈log₂ ((K + 2) ^ 2 + 2)⌉ + 12 ⌈log₂ (K + 1)⌉) d`, where `K = n + s`. -/
theorem exists_deMorgan_simulation_tc {n m : ℕ} (C : Circuit extSignature n m) :
    ∃ D : Circuit Boolean.signature n m,
      D.eval Boolean.interpretation = C.eval (extInterpretation majority) ∧
      D.size ≤ C.size * (70 * (n + C.size + 1) * ((n + C.size + 2) ^ 2 + 2) ^ 2) ∧
      D.depth ≤ (9 + 2 * Nat.clog 2 ((n + C.size + 2) ^ 2 + 2) +
        12 * Nat.clog 2 (n + C.size + 1)) * C.depth := by
  obtain ⟨D, hDe, hDs, hDd⟩ := Threshold.exists_deMorgan_simulation (C.mapOp Threshold.ofMajority)
  exact ⟨D, hDe.trans (funext fun x => Circuit.eval_mapOp C x),
    by simpa only [Circuit.size_mapOp] using hDs,
    by simpa only [Circuit.size_mapOp, Circuit.depth_mapOp] using hDd⟩

end Unbounded

/-- For gate-counted nonuniform families, a polynomial-size majority circuit of depth
`O((log n)^i)` on each input length has a polynomial-size De Morgan simulation of depth
`O((log n)^(i+1))`, even when gates read the same wire arbitrarily many times. -/
theorem TC_subset_NC_succ (i : ℕ) : TC i ⊆ NC (i + 1) :=
  (PolylogDepth.mono (J := Threshold.interpretation) Threshold.ofMajority).trans
    (Threshold.polylogDepth_subset_NC_succ i)

/-- **TC⁰ ⊆ NC¹**. -/
theorem TC0_subset_NC_one : TC0 ⊆ NC 1 :=
  TC_zero.symm.subset.trans (TC_subset_NC_succ 0)

end Cslib.Circuits.Boolean
