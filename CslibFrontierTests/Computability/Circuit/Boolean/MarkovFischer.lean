/-
Copyright (c) 2026 Michael Amir, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Samuel Schlesinger
-/

module
-- upstream: local-only (tests of candidate modules)

import CslibFrontier.Init
import CslibFrontier.Computability.Circuit.Boolean.MarkovFischer

/-!
# Tests for canonical Markov–Fischer negation-limited circuit compilation

Non-vacuous concrete witnesses verifying:
* `windowedInverter` on `n = 0, 1, 2, 3, 4` across boundary slices `(0, 1)`, `(n, n + 1)`,
  interior slices, and full `[0, n + 1)` windows with exact `Nat.clog 2 (t₂ - t₁)` `NOT` count;
* the constant-free `Boolean.DeMorgan.signature` boundary
  (`one_le_deMorgan_notCost_of_inverts_const`);
* `fischerCompile` on a genuinely non-monotone 3-bit parity (XOR) circuit using multiple `NOT`s;
* `compileBand` across all four boundary polarities `(false, true)`, `(false, false)`,
  `(true, true)`, `(true, false)` with concrete evaluations in all three Hamming-weight regions
  (`weight x < t₁`, `t₁ ≤ weight x < t₂`, `t₂ ≤ weight x`), plus the masked-band Markov lower bound
  (`clog_le_notCost_of_maskedBandInverter`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.MarkovFischer

open Cslib
open Cslib.BitString
open Cslib.Circuits
open Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.MarkovFischer

/-! ### Windowed inverter concrete witnesses -/

example : (windowedInverter 0 0 1).program.cost notCost = 0 :=
  (windowedInverter_spec (n := 0) (t₁ := 0) (t₂ := 1) (by decide) (by decide)).1

example : (windowedInverter 3 0 1).program.cost notCost = 0 ∧
    ∀ i : Fin 3, (windowedInverter 3 0 1).eval interpretation (fun _ => false) i = true := by
  have h := berkowitz_slice_inverter (n := 3) (t₁ := 0) (Nat.zero_le 3)
  refine ⟨h.1, fun i => ?_⟩
  have hwt : weight (fun _ : Fin 3 => false) = 0 := by decide
  simpa using h.2 (fun _ => false) hwt i

example : (windowedInverter 3 3 4).program.cost notCost = 0 ∧
    ∀ i : Fin 3, (windowedInverter 3 3 4).eval interpretation (fun _ => true) i = false := by
  have h := berkowitz_slice_inverter (n := 3) (t₁ := 3) le_rfl
  refine ⟨h.1, fun i => ?_⟩
  have hwt : weight (fun _ : Fin 3 => true) = 3 := by decide
  simpa using h.2 (fun _ => true) hwt i

example : (windowedInverter 4 1 3).program.cost notCost = 1 ∧
    ∀ x : BitString 4, 1 ≤ weight x → weight x < 3 →
      ∀ i : Fin 4, (windowedInverter 4 1 3).eval interpretation x i = !(x i) := by
  have h := windowedInverter_spec (n := 4) (t₁ := 1) (t₂ := 3) (by decide) (by decide)
  exact ⟨h.1, h.2.2.2.2⟩

example : (windowedInverter 4 0 5).program.cost notCost = 3 ∧
    (windowedInverter 4 0 5).Computes interpretation (fun x i => !(x i)) := by
  have h := markovFischer_inverter 4
  exact ⟨h.1, h.2.2.2.2⟩

example : ∀ c : Circuit signature 4 4,
    (∀ x : BitString 4, 1 ≤ weight x → weight x < 4 →
      ∀ i : Fin 4, c.eval interpretation x i = !(x i)) →
    2 ≤ c.program.cost notCost := fun c hinv =>
  clog_le_notCost_of_invertsOn (n := 4) (t₁ := 1) (t₂ := 4) (by decide) (by decide) c hinv

/-! ### Constant-free `DeMorgan.signature` boundary witness -/

example : 1 ≤
    (Circuit.oneGate (σ := DeMorgan.signature) .not id).program.cost
      (notCost ∘ DeMorgan.toBoolean) :=
  one_le_deMorgan_notCost_of_inverts_const (n := 1) le_rfl false
    (Circuit.oneGate (σ := DeMorgan.signature) .not id)
    (fun i => by fin_cases i; rfl)

/-! ### `fischerCompile` on a genuinely non-monotone 3-bit XOR circuit (4 `NOT`s → 2 `NOT`s) -/

private def xor2 : Circuit signature 2 1 :=
  let na := Circuit.oneGate (σ := signature) .not ![0]
  let nb := Circuit.oneGate (σ := signature) .not ![1]
  let t1 := (Circuit.oneGate (σ := signature) .and id).comp
    ((Circuit.wiring signature ![0]).append nb)
  let t2 := (Circuit.oneGate (σ := signature) .and id).comp
    (na.append (Circuit.wiring signature ![1]))
  (Circuit.oneGate (σ := signature) .or id).comp (t1.append t2)

private def parity3 : Circuit signature 3 1 :=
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
    -- Concrete input evaluations across all three regions: weight 0 (< 1), weights 1, 2 (∈ [1, 3)),
    -- and weight 3 (≥ 3), using exposed `bandEval` and its branch lemmas.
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
  · rw [h2.2.2.2.2, bandEval_of_le_of_lt _ _ _ (by decide) (by decide)]; decide
  · rw [h2.2.2.2.2, bandEval_of_le_of_lt _ _ _ (by decide) (by decide)]; decide
  · rw [h2.2.2.2.2, bandEval_of_le_weight _ _ (by decide) _ (by decide)]
  · rw [h4.2.2.2.2, bandEval_of_weight_lt _ _ _ (by decide)]
  · rw [h4.2.2.2.2, bandEval_of_le_of_lt _ _ _ (by decide) (by decide)]; decide
  · rw [h4.2.2.2.2, bandEval_of_le_of_lt _ _ _ (by decide) (by decide)]; decide
  · rw [h4.2.2.2.2, bandEval_of_le_weight _ _ (by decide) _ (by decide)]
  · rw [h1.2.2.2.2, bandEval_of_weight_lt _ _ _ (by decide)]
  · rw [h1.2.2.2.2, bandEval_of_le_weight _ _ (by decide) _ (by decide)]
  · rw [h3.2.2.2.2, bandEval_of_weight_lt _ _ _ (by decide)]
  · rw [h3.2.2.2.2, bandEval_of_le_weight _ _ (by decide) _ (by decide)]

example : ∀ c : Circuit signature 4 4,
    (∀ x : BitString 4, 1 ≤ weight x → weight x < 3 →
      ∀ i : Fin 4, c.eval interpretation x i = !(x i)) →
    (∀ x : BitString 4, weight x = 3 → ∀ i : Fin 4, c.eval interpretation x i = false) →
    2 ≤ c.program.cost notCost := fun c hinv hzero =>
  clog_le_notCost_of_maskedBandInverter (n := 4) (t₁ := 1) (t₂ := 3)
    (by decide) (by decide) c hinv hzero

/-! ### Standard-axiom `#print axioms` guards -/

/--
info: 'Cslib.Circuits.Boolean.MarkovFischer.windowedInverter_spec' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms windowedInverter_spec

/--
info: 'Cslib.Circuits.Boolean.MarkovFischer.berkowitz_slice_inverter' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms berkowitz_slice_inverter

/--
info: 'Cslib.Circuits.Boolean.MarkovFischer.markovFischer_inverter' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms markovFischer_inverter

/--
info: 'Cslib.Circuits.Boolean.MarkovFischer.clog_le_notCost_of_invertsOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms clog_le_notCost_of_invertsOn

/--
info: 'Cslib.Circuits.Boolean.MarkovFischer.one_le_deMorgan_notCost_of_inverts_const' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms one_le_deMorgan_notCost_of_inverts_const

/--
info: 'Cslib.Circuits.Boolean.MarkovFischer.depth_dualRail_le' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms depth_dualRail_le

/--
info: 'Cslib.Circuits.Boolean.MarkovFischer.fischerCompile' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fischerCompile

/--
info: 'Cslib.Circuits.Boolean.MarkovFischer.fischerCompile_spec' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fischerCompile_spec

/--
info: 'Cslib.Circuits.Boolean.MarkovFischer.bandEval_of_weight_lt' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bandEval_of_weight_lt

/--
info: 'Cslib.Circuits.Boolean.MarkovFischer.bandEval_of_le_of_lt' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bandEval_of_le_of_lt

/--
info: 'Cslib.Circuits.Boolean.MarkovFischer.bandEval_of_le_weight' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bandEval_of_le_weight

/--
info: 'Cslib.Circuits.Boolean.MarkovFischer.compileBand' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms compileBand

/--
info: 'Cslib.Circuits.Boolean.MarkovFischer.compileBand_spec' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms compileBand_spec

/--
info: 'Cslib.Circuits.Boolean.MarkovFischer.clog_le_notCost_of_maskedBandInverter' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms clog_le_notCost_of_maskedBandInverter

end CslibFrontierTests.Computability.Circuit.Boolean.MarkovFischer
