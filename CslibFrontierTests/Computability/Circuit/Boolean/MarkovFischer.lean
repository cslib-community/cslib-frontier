/-
Copyright (c) 2026 Michael Amir, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.MarkovFischer

/-!
# Tests for canonical Markov–Fischer negation-limited circuit compilation

Non-vacuous concrete witnesses verifying:
* the constant-free `Boolean.DeMorgan.signature` boundary
  (`one_le_deMorgan_notCost_of_inverts_const`);
* `fischerCompile` on a genuinely non-monotone 3-bit parity (XOR) circuit using multiple `NOT`s;
* `compileBand` across all four boundary polarities `(false, true)`, `(false, false)`,
  `(true, true)`, `(true, false)` with concrete evaluations in all three Hamming-weight regions
  (`weight x < t₁`, `t₁ ≤ weight x < t₂`, `t₂ ≤ weight x`).
-/

@[expose] public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.MarkovFischer

open Cslib
open Cslib.BitString
open Cslib.Circuits
open Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.MarkovFischer

/-! ### Constant-free `DeMorgan.signature` boundary witness -/

example : 1 ≤
    (Circuit.oneGate (σ := DeMorgan.signature) .not id).program.cost
      (notCost ∘ DeMorgan.toBoolean) :=
  one_le_deMorgan_notCost_of_inverts_const (n := 1) le_rfl false
    (Circuit.oneGate (σ := DeMorgan.signature) .not id)
    (fun i => by fin_cases i; rfl)

/-! ### `fischerCompile` on a genuinely non-monotone 3-bit XOR circuit (4 `NOT`s → 2 `NOT`s) -/

/-- Two-bit XOR circuit with 2 negation gates. -/
def xor2 : Circuit signature 2 1 :=
  let na := Circuit.oneGate (σ := signature) .not ![0]
  let nb := Circuit.oneGate (σ := signature) .not ![1]
  let t1 := (Circuit.oneGate (σ := signature) .and id).comp
    ((Circuit.wiring signature ![0]).append nb)
  let t2 := (Circuit.oneGate (σ := signature) .and id).comp
    (na.append (Circuit.wiring signature ![1]))
  (Circuit.oneGate (σ := signature) .or id).comp (t1.append t2)

/-- Three-bit parity circuit built from two `xor2` blocks (4 negation gates). -/
def parity3 : Circuit signature 3 1 :=
  let xy := xor2.comp (Circuit.wiring signature ![0, 1])
  xor2.comp (xy.append (Circuit.wiring signature ![2]))

example :
    parity3.program.cost notCost = 4 ∧
    (fischerCompile parity3).program.cost notCost = 2 ∧
    (fischerCompile parity3).Computes interpretation (parity3.eval interpretation) := by
  have h := fischerCompile_spec parity3
  refine ⟨by decide, h.1, h.2.2.2.2⟩

/-! ### `compileBand` across all four boundary polarities -/

example :
    (compileBand false true 1 3 parity3).program.cost notCost = 1 ∧
    (compileBand false false 1 3 parity3).program.cost notCost = 2 ∧
    (compileBand true true 1 3 parity3).program.cost notCost = 2 ∧
    (compileBand true false 1 3 parity3).program.cost notCost = 2 ∧
    (compileBand false false 1 3 parity3).eval interpretation ![false, false, false] 0 = false ∧
    (compileBand false false 1 3 parity3).eval interpretation ![true, false, false] 0 = true ∧
    (compileBand false false 1 3 parity3).eval interpretation ![true, true, false] 0 = false ∧
    (compileBand false false 1 3 parity3).eval interpretation ![true, true, true] 0 = false ∧
    (compileBand true false 1 3 parity3).eval interpretation ![false, false, false] 0 = true ∧
    (compileBand true false 1 3 parity3).eval interpretation ![true, false, false] 0 = true ∧
    (compileBand true false 1 3 parity3).eval interpretation ![true, true, false] 0 = false ∧
    (compileBand true false 1 3 parity3).eval interpretation ![true, true, true] 0 = false ∧
    (compileBand false true 1 3 parity3).eval interpretation ![false, false, false] 0 = false ∧
    (compileBand false true 1 3 parity3).eval interpretation ![true, true, true] 0 = true ∧
    (compileBand true true 1 3 parity3).eval interpretation ![false, false, false] 0 = true ∧
    (compileBand true true 1 3 parity3).eval interpretation ![true, true, true] 0 = true := by
  have h1 := compileBand_spec (n := 3) false true (t₁ := 1) (t₂ := 3)
    (by decide) (by decide) parity3
  have h2 := compileBand_spec (n := 3) false false (t₁ := 1) (t₂ := 3)
    (by decide) (by decide) parity3
  have h3 := compileBand_spec (n := 3) true true (t₁ := 1) (t₂ := 3)
    (by decide) (by decide) parity3
  have h4 := compileBand_spec (n := 3) true false (t₁ := 1) (t₂ := 3)
    (by decide) (by decide) parity3
  refine ⟨h1.1.trans (by decide), h2.1.trans (by decide), h3.1.trans (by decide),
    h4.1.trans (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h2.2.2.2.2, bandEval_of_weight_lt _ _ _ (by decide)]
  · rw [h2.2.2.2.2, bandEval_of_le_of_lt _ _ _ (by decide) (by decide)]
    decide
  · rw [h2.2.2.2.2, bandEval_of_le_of_lt _ _ _ (by decide) (by decide)]
    decide
  · rw [h2.2.2.2.2, bandEval_of_le_weight _ _ (by decide) _ (by decide)]
  · rw [h4.2.2.2.2, bandEval_of_weight_lt _ _ _ (by decide)]
  · rw [h4.2.2.2.2, bandEval_of_le_of_lt _ _ _ (by decide) (by decide)]
    decide
  · rw [h4.2.2.2.2, bandEval_of_le_of_lt _ _ _ (by decide) (by decide)]
    decide
  · rw [h4.2.2.2.2, bandEval_of_le_weight _ _ (by decide) _ (by decide)]
  · rw [h1.2.2.2.2, bandEval_of_weight_lt _ _ _ (by decide)]
  · rw [h1.2.2.2.2, bandEval_of_le_weight _ _ (by decide) _ (by decide)]
  · rw [h3.2.2.2.2, bandEval_of_weight_lt _ _ _ (by decide)]
  · rw [h3.2.2.2.2, bandEval_of_le_weight _ _ (by decide) _ (by decide)]

end CslibFrontierTests.Computability.Circuit.Boolean.MarkovFischer
