/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Automata.SuccinctNFA.Complexity

/-!
# Tests for `SuccinctNFA` and `PSPACE`-Completeness of `SuccinctNFANonempty`

Kernel-checked strict-`module` tests (without `import all`, `sorry`, `axiom`, or `native_decide`)
exercising `CslibFrontier.Computability.Automata.SuccinctNFA.{Basic,Complexity}`:

1. **Concrete constant-free De Morgan `SuccinctNFA` witnesses:**
   * `nonemptyNFA`: 1-bit state, 1-bit symbol NFA with `init = accept = (x₀ ∨ ¬x₀)` and
     `trans = (x₀ ∨ ¬x₀)`, verifying `nonemptyNFA ∈ SuccinctNFANonempty` via upstream
     `toNA`/`language`.
   * `unaryStepNFA`: 1-bit state, 0-bit (unary) symbol NFA with `init = ¬x₀`, `accept = x₀`, and
     transition `(x₀ → x₁)` matching `¬x₀ ∧ x₁` (`false → true`), verifying `[Fin.elim0]` is
     accepted while `[]` is rejected, exercising the `symWidth = 0` boundary.
   * `emptyNFA`: 1-bit state, 1-bit symbol NFA with `accept = (x₀ ∧ ¬x₀)`, verifying
     `emptyNFA ∉ SuccinctNFANonempty`.
2. **Short-input padding consistency on `evalTransLists`:**
   * Verifies `evalTransLists` pads short `q`, `a`, `q'` independently with `false` (matching
     `evalInitList` and `evalAcceptList` without shifting `q'` left when `q` is short).
-/

public section

namespace CslibFrontierTests.Computability.Automata.SuccinctNFA

open Cslib Cslib.Automata Cslib.Automata.SuccinctNFA Cslib.Circuits Cslib.Circuits.Boolean

/-- Constant-`true` 1-input De Morgan circuit `x₀ ∨ ¬x₀`. -/
@[expose] def trueCirc1 : Circuit signature 1 1 :=
  ⟨((Program.empty (σ := signature)).gate ⟨Op.not, ![.input 0]⟩).gate
      ⟨Op.or, ![.input 0, .gate 0]⟩,
    ![.gate 1]⟩

/-- Constant-`false` 1-input De Morgan circuit `x₀ ∧ ¬x₀`. -/
@[expose] def falseCirc1 : Circuit signature 1 1 :=
  ⟨((Program.empty (σ := signature)).gate ⟨Op.not, ![.input 0]⟩).gate
      ⟨Op.and, ![.input 0, .gate 0]⟩,
    ![.gate 1]⟩

/-- Constant-`true` 3-input De Morgan circuit `x₀ ∨ ¬x₀`. -/
@[expose] def trueCirc3 : Circuit signature (1 + 1 + 1) 1 :=
  ⟨((Program.empty (σ := signature)).gate ⟨Op.not, ![.input 0]⟩).gate
      ⟨Op.or, ![.input 0, .gate 0]⟩,
    ![.gate 1]⟩

/-- 1-bit state, 1-bit symbol `SuccinctNFA` where every state is initial and accepting. -/
@[expose] def nonemptyNFA : SuccinctNFA where
  stateWidth := 1
  symWidth := 1
  init := trueCirc1
  accept := trueCirc1
  trans := trueCirc3

/-- 1-bit state, 0-bit (unary) symbol `SuccinctNFA` recognizing `[Fin.elim0]` via
`false → true`. -/
@[expose] def unaryStepNFA : SuccinctNFA where
  stateWidth := 1
  symWidth := 0
  init := ⟨(Program.empty (σ := signature)).gate ⟨Op.not, ![.input 0]⟩, ![.gate 0]⟩
  accept := ⟨Program.empty (σ := signature), ![.input 0]⟩
  trans :=
    ⟨((Program.empty (σ := signature)).gate ⟨Op.not, ![.input 0]⟩).gate
        ⟨Op.and, ![.gate 0, .input 1]⟩,
      ![.gate 1]⟩

/-- 1-bit state, 1-bit symbol `SuccinctNFA` with no accepting states. -/
@[expose] def emptyNFA : SuccinctNFA where
  stateWidth := 1
  symWidth := 1
  init := trueCirc1
  accept := falseCirc1
  trans := trueCirc3

private theorem bitString1_eq (q : BitString 1) : q = ![false] ∨ q = ![true] := by
  cases h : q 0
  · left
    funext i
    fin_cases i
    exact h
  · right
    funext i
    fin_cases i
    exact h

private theorem trueCirc1_eval (q : BitString 1) :
    trueCirc1.eval interpretation q 0 = true := by
  rcases bitString1_eq q with rfl | rfl <;> decide

private theorem falseCirc1_eval (q : BitString 1) :
    falseCirc1.eval interpretation q 0 = false := by
  rcases bitString1_eq q with rfl | rfl <;> decide

/-- Concrete non-empty, unary single-step (`symWidth = 0`), and empty `SuccinctNFA` witnesses
exercising `toNA`, `language`, and `SuccinctNFANonempty`. -/
example :
    nonemptyNFA ∈ SuccinctNFANonempty ∧
    unaryStepNFA ∈ SuccinctNFANonempty ∧
    ([] : List (BitString 0)) ∉ unaryStepNFA.language ∧
    emptyNFA ∉ SuccinctNFANonempty := by
  refine ⟨⟨[], ![false], trueCirc1_eval ![false], ![false], trueCirc1_eval ![false], .refl⟩,
    ⟨[Fin.elim0], ![false],
      by change unaryStepNFA.init.eval interpretation ![false] 0 = true; decide,
      ![true],
      by change unaryStepNFA.accept.eval interpretation ![true] 0 = true; decide,
      @LTS.MTr.single _ _ unaryStepNFA.toNA.toLTS ![false] Fin.elim0 ![true]
        (by
          change unaryStepNFA.trans.eval interpretation
            (packTransInput ![false] Fin.elim0 ![true]) 0 = true
          decide)⟩, ?_, ?_⟩
  · rintro ⟨q₀, hi, qf, ha, hmtr⟩
    obtain rfl := hmtr.nil_eq
    rcases bitString1_eq q₀ with rfl | rfl
    · change unaryStepNFA.accept.eval interpretation ![false] 0 = true at ha
      exact absurd ha (by decide)
    · change unaryStepNFA.init.eval interpretation ![true] 0 = true at hi
      exact absurd hi (by decide)
  · rintro ⟨_, _, _, qf, ha, _⟩
    have hfalse := falseCirc1_eval qf
    change falseCirc1.eval interpretation qf 0 = true at ha
    rw [hfalse] at ha
    cases ha

/-- Short-input boundary: `evalTransLists` right-pads short `q` and `a` independently with `false`
rather than shifting `q'` left into earlier bit positions. -/
example :
    evalTransLists unaryStepNFA [] [] [true] = true ∧
    evalTransLists unaryStepNFA [false] [] [true] = true ∧
    evalTransLists unaryStepNFA [true] [] [true] = false ∧
    evalTransLists unaryStepNFA [] [] [] = false := by
  decide

end CslibFrontierTests.Computability.Automata.SuccinctNFA
