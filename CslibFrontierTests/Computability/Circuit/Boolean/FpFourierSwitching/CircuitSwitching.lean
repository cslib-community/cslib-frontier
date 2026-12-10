/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.FpFourierSwitching.CircuitSwitching
import Mathlib.Tactic.NormNum

/-!
# Tests for `FpFourierSwitching.CircuitSwitching`

Concrete `p = 3` witnesses exercising `FpCircuit` evaluation and depth, `FpTree.toDNF`,
non-shallowness of `genParityZero`, the multi-stage switching theorem, and the
Linial–Mansour–Nisan `L₂` Fourier tail bound.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.FpFourierSwitching.CircuitSwitching

open Finset Cslib.Fourier Cslib.Circuits.Boolean.FpFourierSwitching

/-- Depth-1 `FpCircuit 3 2` computing `(x₀ ∈ {1, 2}) ∧ ¬(x₁ ∈ {0})`. -/
private def sampleCircuit : FpCircuit 3 2 where
  size := 4
  gate
    | ⟨0, _⟩ => .lit 0 {1, 2}
    | ⟨1, _⟩ => .lit 1 {0}
    | ⟨2, _⟩ => .not ⟨1, Nat.one_lt_two⟩
    | ⟨3, _⟩ => .and [⟨0, Nat.zero_lt_succ 2⟩, ⟨2, Nat.lt_succ_self 2⟩]
  out := ⟨3, by decide⟩

/-- Concrete evaluation of `sampleCircuit` on accepting and rejecting inputs over `(ZMod 3)²`. -/
example :
    sampleCircuit.eval ![1, 2] = true ∧
    sampleCircuit.eval ![0, 2] = false ∧
    sampleCircuit.eval ![2, 0] = false := by
  have hev0 (x : Fin 2 → ZMod 3) :
      sampleCircuit.evalGate x ⟨0, by decide⟩ = decide (x 0 ∈ ({1, 2} : Finset (ZMod 3))) := by
    rw [FpCircuit.evalGate.eq_def]; rfl
  have hev1 (x : Fin 2 → ZMod 3) :
      sampleCircuit.evalGate x ⟨1, by decide⟩ = decide (x 1 ∈ ({0} : Finset (ZMod 3))) := by
    rw [FpCircuit.evalGate.eq_def]; rfl
  have hev2 (x : Fin 2 → ZMod 3) :
      sampleCircuit.evalGate x ⟨2, by decide⟩ = !decide (x 1 ∈ ({0} : Finset (ZMod 3))) := by
    rw [FpCircuit.evalGate.eq_def]
    exact congrArg (!·) (hev1 x)
  have hev (x : Fin 2 → ZMod 3) :
      sampleCircuit.eval x = (decide (x 0 ∈ ({1, 2} : Finset (ZMod 3))) &&
        !decide (x 1 ∈ ({0} : Finset (ZMod 3)))) := by
    rw [FpCircuit.eval, FpCircuit.evalGate.eq_def]
    have hgate : sampleCircuit.gate sampleCircuit.out =
        .and [⟨0, Nat.zero_lt_succ 2⟩, ⟨2, Nat.lt_succ_self 2⟩] := rfl
    rw [hgate]
    simp only [List.attach_cons, List.attach_nil, List.map_cons, List.map_nil,
      List.all_cons, List.all_nil, Bool.and_true]
    exact congrArg₂ (· && ·) (hev0 x) (hev2 x)
  simp only [hev]
  decide

/-- `FpTree.toDNF` preserves evaluation and width on a depth-1 ternary decision tree. -/
example :
    let t : FpTree 3 2 := .branch 0 fun | 0 => .leaf 1 | 1 => .leaf 0 | 2 => .leaf 1
    (t.toDNF 1).WellFormed t.depth ∧
    (t.toDNF 1).eval ![0, 1] = true ∧
    (t.toDNF 1).eval ![1, 2] = false := by
  intro t
  refine ⟨t.toDNF_wellFormed 1, ?_, ?_⟩
  · exact (t.toDNF_eval 1 ![0, 1]).2 rfl
  · rw [Bool.eq_false_iff]
    intro h
    have h1 := (t.toDNF_eval 1 ![1, 2]).1 h
    norm_num [t, FpTree.eval] at h1

/-- Generalized parity on `(ZMod 3)²` is not `2`-shallow under the empty restriction. -/
example :
    ¬ ShallowFp 2 (fun _ : Fin 2 => (none : Option (ZMod 3)))
      (fun x => decide (∑ i, x i = 0)) :=
  not_shallowFp_genParityZero (p := 3) (n := 2) (by decide) (by decide) (by decide)

/-- Concrete instantiation of the LMN `L₂` Fourier tail bound on a trivial depth-0 literal circuit
over `(ZMod 3)^8` (`s = 2, k = 8, ℓ = 8`): `W^{≥8}[C] ≤ 2 * 1 / 4 = 1 / 2`. -/
private def litCircuit8 : FpCircuit 3 8 where
  size := 1
  gate | ⟨0, _⟩ => .lit 0 {1}
  out := ⟨0, by decide⟩

example :
    fourierTail (fun x => if litCircuit8.eval x then (1 : ℂ) else 0) 8 ≤ 1 / 2 := by
  have hdepth : litCircuit8.depth = 0 := by
    rw [FpCircuit.depth, FpCircuit.gateDepth]
    rfl
  have h := fpCircuit_fpFourierTail_le (p := 3) (n := 8) (s := 2) (k := 8)
    (by decide) (by decide) litCircuit8 (by rw [hdepth]; decide)
  exact h.trans_eq (by simp [litCircuit8]; norm_num)

end CslibFrontierTests.Computability.Circuit.Boolean.FpFourierSwitching.CircuitSwitching
