/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Init
import CslibFrontier.Algorithms.Lean.Freivalds.Powering
meta import CslibFrontier.Algorithms.Lean.Freivalds.Powering
meta import Mathlib.Algebra.Field.ZMod

/-!
# Jointly small-bias Freivalds tests

The finite counting examples distinguish two uniform independent probes from one uniform probe
copied twice: on the same incorrect `1 × 1` product, their acceptance probabilities are `1/4`
and `1/2`, respectively. The rank-two example accepts exactly one of sixteen full probe blocks.
Executable checks cover rectangular matrices, no probes, zero columns, and a concrete powering
seed. The probabilistic specification is also used as an ordinary-module client.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.FreivaldsSmallBias

open Cslib Cslib.Algorithms.Lean.Freivalds Cslib.Probability
open scoped Matrix

private def A : Matrix (Fin 2) (Fin 3) (ZMod 2) := !![1, 0, 1; 0, 1, 1]
private def B : Matrix (Fin 3) (Fin 2) (ZMod 2) := !![1, 0; 0, 1; 1, 1]
private def C : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 0]
private def wrong : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 1]

-- The standard basis probes accept the correct rectangular product and expose its changed entry.
#guard checkBlock A B C (fun p : Fin 2 × Fin 2 => if p.1 = p.2 then 1 else 0)
#guard !checkBlock A B wrong (fun p : Fin 2 × Fin 2 => if p.1 = p.2 then 1 else 0)

-- An empty block accepts even an incorrect product; a zero-column instance also accepts.
#guard checkBlock A B wrong (fun p : Fin 0 × Fin 2 => Fin.elim0 p.1)
#guard checkBlock A (0 : Matrix (Fin 3) (Fin 0) (ZMod 2)) 0
  (fun p : Fin 2 × Fin 0 => Fin.elim0 p.2)

-- One shared fair bit gives exactly one accepting seed out of two, even with two probes.
example : (Finset.univ.filter fun b : Bool =>
    checkBlock (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) 1 0
      (fun _ : Fin 2 × Fin 1 => bit b) = true).card = 1 := by
  decide

-- Two independent fair bits give exactly one accepting block out of four.
example : (Finset.univ.filter fun x : Fin 2 × Fin 1 → Bool =>
    checkBlock (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) 1 0
      (fun p => bit (x p)) = true).card = 1 := by
  decide

-- A rank-two error and two probes give exactly one accepting block out of sixteen.
example : (Finset.univ.filter fun x : Fin 2 × Fin 2 → Bool =>
    checkBlock (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0
      (fun p => bit (x p)) = true).card = 1 := by
  decide

-- With a zero first field seed, the powers are 1, 0, ... . This seed selects the first bit.
#guard poweringProbes 1 2 1 (![false, false], ![true, false]) (0, 0)
#guard !poweringProbes 1 2 1 (![false, false], ![true, false]) (0, 1)

-- Completeness needs no pseudorandomness assumption and holds for every precision parameter.
example (k h : ℕ) :
    ProbComp.eval (verifySeeded (poweringProbes k 2 h) A B C) = PMF.pure true :=
  eval_verifySeeded_of_mul_eq _ (by decide)

-- The rank-one 1 × 1 error and two probes yield 1/4 + 3/(4*h), including the bias floor.
example {h : ℕ} (hh : 0 < h) :
    (ProbComp.eval (verifySeeded (poweringProbes 2 1 h)
      (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) 1 0) true).toReal ≤
      (1 + 3 / (h : ℝ)) / 4 := by
  simpa using eval_verifySeeded_poweringProbes_true_le 2 hh
    (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) 1 0

end CslibFrontierTests.FreivaldsSmallBias
