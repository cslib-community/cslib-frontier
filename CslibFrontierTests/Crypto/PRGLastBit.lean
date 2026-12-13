/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Computational.PseudorandomGenerator.Parallel
import CslibFrontier.Crypto.Computational.Stretch.Prefix
import CslibFrontier.Crypto.Primitives.PRG.Parallel

set_option linter.privateModule false

/-!
# Concrete Tests for Iterative and Parallel PRG Stretch

Consolidates concrete evaluations for Goldreich's iterative last-bit stretch (`PRGStretch`) and
parallel PRG composition (`PseudorandomGenerator.Parallel`, `Primitives.PRG.Parallel`):
1. Rotation generator emitting cyclic last bits (`forwardIterate` vs `emitBit` recurrence) and
   quadratic stretch instantiation `ℓ(n) = n * n + 1`.
2. `parallelGenerator` evaluations (`count = 2`, `count = 0`, short-seed zero padding) and
   finite `PRG.Generator.parallel`.
-/

namespace CslibFrontierTests.PRGLastBit

open Cslib Cslib.Crypto Cslib.Crypto.PRGStretch Turing.MultiTapeTM

/-! ### 1. Iterative last-bit stretch (Goldreich Construction 8.7 / Proposition 8.8) -/

private def rotate (s : List Bool) : List Bool := s.drop 1 ++ s.take 1 ++ [s.headD false]

private theorem length_rotate (s : List Bool) : (rotate s).length = s.length + 1 := by
  cases s <;> simp [rotate]

example : (forwardIterate rotate 5 [true, false, false]).take 5 =
    [true, false, false, true, false] ∧
    ((List.range 5).map fun i => emitBit rotate (seedAt rotate [true, false, false] i)).flatten =
      [true, false, false, true, false] := by
  refine ⟨by decide, ?_⟩
  rw [← take_forwardIterate_eq_flatten_emitBit length_rotate]
  decide

example {generator : List Bool → List Bool}
    (hgenerator : PseudorandomGenerator generator (fun n => n + 1)) :
    PseudorandomGenerator
      (fun seed => (forwardIterate generator (seed.length * seed.length + 1) seed).take
        (seed.length * seed.length + 1))
      (fun n => n * n + 1) :=
  pseudorandomGenerator_take_forwardIterate hgenerator (ℓ := fun n => n * n + 1) (by fun_prop)
    fun n => by nlinarith

/-! ### 2. Parallel PRG composition (word-level and finite) -/

private def dupGenerator : PRG.Generator Bool (Bool × Bool) := ⟨fun b => (b, b)⟩

example :
    parallelGenerator (fun s => s ++ [true]) 2 2 [true, false, false, true] =
      [true, false, true, false, true, true] ∧
    parallelGenerator (fun s => s ++ [true]) 0 2 [true, false] = [] ∧
    parallelGenerator (fun s => s ++ [true]) 2 2 [true] =
      [true, false, true, false, false, true] ∧
    (dupGenerator.parallel 2) ![true, false] = ![(true, true), (false, false)] := by
  decide

end CslibFrontierTests.PRGLastBit
