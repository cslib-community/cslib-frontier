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
     `trans = (x₀ ∨ ¬x₀)`, verifying `nonemptyNFA ∈ SuccinctNFANonempty` and Savitch reachability
     via `mem_nonempty_iff_savitch`.
   * `emptyNFA`: 1-bit state, 1-bit symbol NFA with `accept = (x₀ ∧ ¬x₀)`, verifying
     `emptyNFA ∉ SuccinctNFANonempty`.
2. **Intersection and union closure (`inter`, `union`):**
   * `inter (nonemptyNFA, emptyNFA)` rejects `[]` while `union (nonemptyNFA, emptyNFA)` accepts
     `[]`.
3. **Fooling-set lower bound (`card_foolingSet_le_two_pow`):**
   * Concrete 2-pair fooling set `{([], [![false]]), ([![false]], [])}` on a 1-bit NFA accepting
     only `[! [false]]` (`S.card = 2 ≤ 2 ^ 1`, achieving the tight bound).
4. **Complexity endpoints:**
   * `SuccinctNFANonempty ∈ PSPACE encSuccinctNFA`, `PSPACEHard encSuccinctNFA SuccinctNFANonempty`,
     and `PSPACEComplete encSuccinctNFA SuccinctNFANonempty`.
-/

public section

namespace CslibFrontierTests.Computability.Automata.SuccinctNFA

open Cslib Cslib.Automata Cslib.Automata.SuccinctNFA Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity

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

/-- Non-empty 1-bit-state, 1-bit-symbol succinct NFA accepting all words. -/
@[expose] def nonemptyNFA : SuccinctNFA where
  stateWidth := 1
  symWidth := 1
  init := trueCirc1
  accept := trueCirc1
  trans := trueCirc3

/-- Empty 1-bit-state, 1-bit-symbol succinct NFA with no accepting states. -/
@[expose] def emptyNFA : SuccinctNFA where
  stateWidth := 1
  symWidth := 1
  init := trueCirc1
  accept := falseCirc1
  trans := trueCirc3

private theorem trueCirc1_eval (q : BitString 1) :
    trueCirc1.eval interpretation q 0 = true := by
  have hq : q = ![false] ∨ q = ![true] := by
    cases h : q 0
    · left
      funext i
      fin_cases i
      exact h
    · right
      funext i
      fin_cases i
      exact h
  rcases hq with rfl | rfl <;> decide

private theorem falseCirc1_eval (q : BitString 1) :
    falseCirc1.eval interpretation q 0 = false := by
  have hq : q = ![false] ∨ q = ![true] := by
    cases h : q 0
    · left
      funext i
      fin_cases i
      exact h
    · right
      funext i
      fin_cases i
      exact h
  rcases hq with rfl | rfl <;> decide

/-- `nonemptyNFA` accepts the empty word (hence lies in `SuccinctNFANonempty` and satisfies the
Savitch reachability characterization), whereas `emptyNFA` rejects every word. -/
theorem nonempty_and_empty_witnesses :
    nonemptyNFA ∈ SuccinctNFANonempty ∧
    Cslib.Reachability.reach (savitchEdge nonemptyNFA) (savitchWidth nonemptyNFA)
      (savitchDepth nonemptyNFA) (startVertex nonemptyNFA) (acceptVertex nonemptyNFA) = true ∧
    emptyNFA ∉ SuccinctNFANonempty := by
  have hne : nonemptyNFA ∈ SuccinctNFANonempty :=
    ⟨[], ![false], ![false], trueCirc1_eval ![false], .nil _, trueCirc1_eval ![false]⟩
  have hemp : emptyNFA ∉ SuccinctNFANonempty := by
    rintro ⟨_, _, qf, -, -, hacc⟩
    have hfalse := falseCirc1_eval qf
    change falseCirc1.eval interpretation qf 0 = true at hacc
    rw [hfalse] at hacc
    cases hacc
  exact ⟨hne, (mem_nonempty_iff_savitch nonemptyNFA).mp hne, hemp⟩

private theorem eqRec_nil {m n : ℕ} (h : m = n) :
    (h ▸ ([] : List (BitString m))) = ([] : List (BitString n)) := by
  subst h
  rfl

/-- Product intersection rejects `[]` when one factor is empty, while tagged union accepts `[]`. -/
theorem inter_and_union_witnesses :
    ¬(inter (nonemptyNFA, emptyNFA)).AcceptsWord [] ∧
    (union (nonemptyNFA, emptyNFA)).AcceptsWord [] := by
  have hne : nonemptyNFA.AcceptsWord [] :=
    ⟨![false], ![false], trueCirc1_eval ![false], .nil _, trueCirc1_eval ![false]⟩
  have hemp : ¬emptyNFA.AcceptsWord [] := by
    rintro ⟨_, qf, -, -, hacc⟩
    have hfalse := falseCirc1_eval qf
    change falseCirc1.eval interpretation qf 0 = true at hacc
    rw [hfalse] at hacc
    cases hacc
  refine ⟨?_, ?_⟩
  · have h := (acceptsWord_inter_iff nonemptyNFA emptyNFA rfl []).mp
    rw [eqRec_nil] at h
    exact fun hacc => hemp (h hacc).2
  · have h := (acceptsWord_union_iff nonemptyNFA emptyNFA rfl []).mpr (.inl hne)
    rwa [eqRec_nil] at h

/-- 1-bit-state, 1-bit-symbol succinct NFA accepting only `[! [false]]`: initial state `0`,
accepting state `1`, unique transition `0 --0--> 1`. -/
@[expose] def singleFalseNFA : SuccinctNFA where
  stateWidth := 1
  symWidth := 1
  init := ⟨(Program.empty (σ := signature)).gate ⟨Op.not, ![.input 0]⟩, ![.gate 0]⟩
  accept := ⟨Program.empty (σ := signature), ![.input 0]⟩
  trans :=
    ⟨((((Program.empty (σ := signature)).gate ⟨Op.not, ![.input 0]⟩).gate
        ⟨Op.not, ![.input 1]⟩).gate
      ⟨Op.and, ![.gate 0, .gate 1]⟩).gate
      ⟨Op.and, ![.gate 2, .input 2]⟩,
      ![.gate 3]⟩

private theorem singleFalseNFA_accepts_singleton :
    singleFalseNFA.AcceptsWord [![false]] := by
  refine ⟨![false], ![true], ?_, .cons ?_ (.nil _), ?_⟩
  · change singleFalseNFA.init.eval interpretation ![false] 0 = true
    decide
  · change singleFalseNFA.trans.eval interpretation
      (packTransInput ![false] ![false] ![true]) 0 = true
    decide
  · change singleFalseNFA.accept.eval interpretation ![true] 0 = true
    decide

private theorem singleFalseNFA_not_accepts_nil :
    ¬singleFalseNFA.AcceptsWord [] := by
  rintro ⟨q₀, qf, hi, hr, ha⟩
  obtain rfl := runFrom_nil_iff.mp hr
  have hq : q₀ = ![false] ∨ q₀ = ![true] := by
    cases h : q₀ (0 : Fin 1)
    · left
      funext i
      fin_cases i
      exact h
    · right
      funext i
      fin_cases i
      exact h
  rcases hq with rfl | rfl
  · change singleFalseNFA.accept.eval interpretation ![false] 0 = true at ha
    exact absurd ha (by decide)
  · change singleFalseNFA.init.eval interpretation ![true] 0 = true at hi
    exact absurd hi (by decide)

/-- Tight 2-pair fooling-set check (`S.card = 2 ≤ 2 ^ 1`) exercising `card_foolingSet_le_two_pow`
on `singleFalseNFA`. -/
theorem foolingSet_witness :
    let S : Finset (List (BitString 1) × List (BitString 1)) :=
      {([], [![false]]), ([![false]], [])}
    S.card = 2 ∧ S.card ≤ 2 ^ singleFalseNFA.stateWidth := by
  intro S
  refine ⟨by decide, card_foolingSet_le_two_pow singleFalseNFA S ?_ ?_⟩
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact singleFalseNFA_accepts_singleton
    · rcases Finset.mem_singleton.mp hp' with rfl
      exact singleFalseNFA_accepts_singleton
  · intro p hp r hr hne
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact absurd rfl hne
      · rcases Finset.mem_singleton.mp hr' with rfl
        exact Or.inl singleFalseNFA_not_accepts_nil
    · rcases Finset.mem_singleton.mp hp' with rfl
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact Or.inr singleFalseNFA_not_accepts_nil
      · rcases Finset.mem_singleton.mp hr' with rfl
        exact absurd rfl hne

/-- Complexity class endpoints: `SuccinctNFANonempty` is `PSPACE`-complete. -/
theorem pspaceComplete_witness :
    SuccinctNFANonempty ∈ PSPACE encSuccinctNFA ∧
    PSPACEHard encSuccinctNFA SuccinctNFANonempty ∧
    PSPACEComplete encSuccinctNFA SuccinctNFANonempty :=
  ⟨mem_PSPACE, pspaceHard, pspaceComplete⟩

end CslibFrontierTests.Computability.Automata.SuccinctNFA
