/-
Copyright (c) 2026 Sparsa Roychowdhury. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sparsa Roychowdhury
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Automata.MPDA.OneHole
import CslibFrontier.Computability.Automata.MPDA.PhaseSeparation
import CslibFrontier.Computability.Automata.MPDA.Separation
import CslibFrontier.Computability.Automata.MPDA.SeparationAutomaton
import CslibFrontier.Computability.Automata.MPDA.WellNested
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # Tests for MPDA definitions, holes, and hierarchy separations -/

set_option linter.privateModule false

/-! ## MPDA/Basic.lean -/

section
namespace CslibFrontierTests.MPDA

open Cslib Cslib.Automata Cslib.Automata.MPDA

/-- One control state; `'a'` pushes `()` onto the only stack and `'b'` pops it. -/
private def pushPopAB : MPDA 1 Unit Char Unit where
  Tr _ μ _ := μ = ('a', .push 0 ()) ∨ μ = ('b', .pop 0 ())
  start := {()}
  accept := {()}

private theorem pushPopAB_run :
    pushPopAB.MTr () [('a', .push 0 ()), ('b', .pop 0 ())] () :=
  .stepL (s2 := ()) (Or.inl rfl) (.stepL (s2 := ()) (Or.inr rfl) .refl)

/-- The pair push/pop is well-nested, so Lemma 1 gives well-nested reachability. -/
example : pushPopAB.WellNestedReach () () :=
  wellNestedReach_iff.mpr ⟨_, .pushPop .nil .nil, pushPopAB_run⟩

/-- `ab` is accepted: its run is well-nested, so it lifts from the empty stacks to themselves. -/
example : Acceptor.Accepts pushPopAB ['a', 'b'] :=
  ⟨(), rfl, (), rfl, _, rfl,
    WellNested.configLTS_mTr (.pushPop .nil .nil) pushPopAB_run Stacks.empty⟩

/-- `b` is rejected: its only transition pops from an empty stack. -/
example : ¬Acceptor.Accepts pushPopAB ['b'] := by
  rintro ⟨_, -, _, -, μs, hμs, hrun⟩
  obtain ⟨μ, rfl⟩ : ∃ μ, μs = [μ] := by
    rcases μs with _ | ⟨μ, _ | ⟨_, _⟩⟩ <;> simp_all
  rw [LTS.MTr.singleton_iff, configLTS_tr] at hrun
  obtain ⟨htr, happ⟩ := hrun
  rcases htr with rfl | rfl
  · simp at hμs
  · have := congrFun (Op.apply_pop.mp happ) 0
    simp [Stacks.empty] at this

end CslibFrontierTests.MPDA
end

/-! ## MPDA/Holes.lean -/

section
namespace CslibFrontierTests.MPDA.Holes

open Cslib Cslib.Automata Cslib.Automata.MPDA

/-- One control state, one input letter, and every stack operation on two stacks. -/
private def anyOp : MPDA 2 Unit Unit Unit where
  Tr _ _ _ := True
  start := {()}
  accept := {()}

/-- Crossing pushes and pops on two stacks: `↓₀ ↓₁ ↑₀ ↑₁`. -/
private def crossing : List (Unit × Op 2 Unit) :=
  [((), .push 0 ()), ((), .push 1 ()), ((), .pop 0 ()), ((), .pop 1 ())]

/-- Nested pushes and pops on two stacks: `↓₀ ↓₁ ↑₁ ↑₀`. -/
private def nested : List (Unit × Op 2 Unit) :=
  [((), .push 0 ()), ((), .push 1 ()), ((), .pop 1 ()), ((), .pop 0 ())]

private theorem crossing_run :
    anyOp.configLTS.MTr ⟨(), Stacks.empty⟩ crossing ⟨(), Stacks.empty⟩ := by
  refine .stepL (s2 := ⟨(), Function.update Stacks.empty 0 [()]⟩) ?_ <|
    .stepL (s2 := ⟨(), Function.update (Function.update Stacks.empty 0 [()]) 1 [()]⟩) ?_ <|
    .stepL (s2 := ⟨(), Function.update Stacks.empty 1 [()]⟩) ?_ <|
    .stepL ?_ .refl <;>
  refine configLTS_tr.mpr ⟨trivial, ?_⟩ <;>
  simp only [Op.apply_push, Op.apply_pop] <;>
  funext k <;> fin_cases k <;> simp [Stacks.empty]

/-- The push on stack `0` is matched by the pop at position `2`, and the push on stack `1` in
between is still pending there. -/
private theorem crossing_crossing : Crossing crossing :=
  ⟨0, 1, 0, 1, 2, by decide, by decide, by decide, ⟨(), (), rfl⟩, ⟨(), (), rfl⟩,
    ⟨by decide, 0, ⟨(), (), rfl⟩, ⟨(), (), rfl⟩,
      fun k => by rcases k with _ | _ | k <;> simp [crossing, List.extract, net, Op.net], rfl⟩,
    by decide, by decide, 1, ⟨(), (), rfl⟩,
      fun k => by rcases k with _ | _ | k <;> simp [crossing, List.extract, net, Op.net]⟩

example : ¬HoleBounded 1 crossing := crossing_crossing.not_holeBounded_one

/-- The one-hole theorem turns the crossing into a proof that the complete run is not
well-nested. -/
example : ¬WellNested crossing := fun hw =>
  crossing_crossing.not_holeBounded_one ((holeBounded_one_iff_wellNested crossing_run).mpr hw)

example : HoleBounded 0 nested := (WellNested.pushPop (.pushPop .nil .nil) .nil).holeBounded_zero

end CslibFrontierTests.MPDA.Holes
end

/-! ## MPDA/PhaseSeparation.lean -/

section
namespace CslibFrontierTests.MPDA.PhaseSeparation

open Cslib Cslib.Automata Cslib.Automata.MPDA Cslib.Automata.MPDA.HoleSeparation

/-- One control state, and every transition whose operation has the kind of its letter. -/
private def visible : MPDA 2 Unit Letter Unit where
  Tr _ μ _ := μ.2.kind = kind μ.1
  start := {()}
  accept := {()}

private theorem visible_isVisibly : visible.IsVisibly kind := fun _ _ _ _ h => h

/-- The run on `(a b)² c² d²`. -/
private def abab : List (Letter × Op 2 Unit) :=
  [(.a, .push 0 ()), (.b, .push 1 ()), (.a, .push 0 ()), (.b, .push 1 ()),
    (.c, .pop 0 ()), (.c, .pop 0 ()), (.d, .pop 1 ()), (.d, .pop 1 ())]

private theorem abab_run :
    visible.configLTS.MTr ⟨(), Stacks.empty⟩ abab ⟨(), Stacks.empty⟩ := by
  refine .stepL (s2 := ⟨(), ![[()], []]⟩) ?_ <|
    .stepL (s2 := ⟨(), ![[()], [()]]⟩) ?_ <|
    .stepL (s2 := ⟨(), ![[(), ()], [()]]⟩) ?_ <|
    .stepL (s2 := ⟨(), ![[(), ()], [(), ()]]⟩) ?_ <|
    .stepL (s2 := ⟨(), ![[()], [(), ()]]⟩) ?_ <|
    .stepL (s2 := ⟨(), ![[], [(), ()]]⟩) ?_ <|
    .stepL (s2 := ⟨(), ![[], [()]]⟩) ?_ <|
    .stepL ?_ .refl <;>
  refine configLTS_tr.mpr ⟨rfl, ?_⟩ <;>
  simp only [Op.apply_push, Op.apply_pop] <;>
  funext k <;> fin_cases k <;> simp [Stacks.empty]

private theorem abab_word : abab.map Prod.fst = phaseWord 2 := rfl

/-- The run on `(a b)² c² d²` is accepting. -/
example : Acceptor.Accepts visible (phaseWord 2) :=
  ⟨(), rfl, (), rfl, abab, abab_word, abab_run⟩

/-- It is `2`-phase-bounded. -/
example : PhaseBounded 2 abab :=
  phaseBounded_two visible_isVisibly abab_run ⟨2, abab_word⟩

/-- It is not `1`-hole-bounded: after `(a b)²`, both `a`s are first pending pushes of holes. -/
example : ¬HoleBounded 1 abab :=
  not_holeBounded visible_isVisibly abab_run abab_word (by decide)

/-- The run on `a b c d ∈ L_bh`. -/
private def abcd : List (Letter × Op 2 Unit) :=
  [(.a, .push 0 ()), (.b, .push 1 ()), (.c, .pop 0 ()), (.d, .pop 1 ())]

private theorem abcd_run :
    visible.configLTS.MTr ⟨(), Stacks.empty⟩ abcd ⟨(), Stacks.empty⟩ := by
  refine .stepL (s2 := ⟨(), ![[()], []]⟩) ?_ <|
    .stepL (s2 := ⟨(), ![[()], [()]]⟩) ?_ <|
    .stepL (s2 := ⟨(), ![[], [()]]⟩) ?_ <|
    .stepL ?_ .refl <;>
  refine configLTS_tr.mpr ⟨rfl, ?_⟩ <;>
  simp only [Op.apply_push, Op.apply_pop] <;>
  funext k <;> fin_cases k <;> simp [Stacks.empty]

/-- The run on `a b c d` is not `1`-phase-bounded: it pops from both stacks. -/
example : ¬PhaseBounded 1 abcd :=
  not_phaseBounded visible_isVisibly abcd_run (m := 1) rfl (by decide)

/-- With zero stacks, a single no-op step is one phase: a sequence without pops is a phase. -/
example : PhaseBounded 1 [((), (.nop : Op 0 Unit))] :=
  ⟨[[((), .nop)]], le_rfl, rfl, by simp [IsPhase]⟩

/-- The automaton for `L'` accepts `(a b)ⁿ cⁿ dⁿ`. -/
example (n : ℕ) : phaseWord n ∈ Acceptor.language phaseAutomaton :=
  language_phaseAutomaton ▸ ⟨n, rfl⟩

/-- It rejects `a b c`, which has fewer `d`s than `c`s. -/
example : [Letter.a, .b, .c] ∉ Acceptor.language phaseAutomaton := by
  rw [language_phaseAutomaton]
  rintro ⟨n, h⟩
  have := congrArg List.length h
  simp [phaseWord] at this
  omega

end CslibFrontierTests.MPDA.PhaseSeparation
end

/-! ## MPDA/Separation.lean -/

section
namespace CslibFrontierTests.MPDA.Separation

open Cslib Cslib.Automata Cslib.Automata.MPDA Cslib.Automata.MPDA.HoleSeparation

/-- One control state, and every transition whose operation has the kind of its letter. -/
private def visible : MPDA 2 Unit Letter Unit where
  Tr _ μ _ := μ.2.kind = kind μ.1
  start := {()}
  accept := {()}

private theorem visible_isVisibly : visible.IsVisibly kind := fun _ _ _ _ h => h

/-- The run on `a b c d`: push on stacks `0` and `1`, then pop from them. -/
private def abcd : List (Letter × Op 2 Unit) :=
  [(.a, .push 0 ()), (.b, .push 1 ()), (.c, .pop 0 ()), (.d, .pop 1 ())]

private theorem abcd_run :
    visible.configLTS.MTr ⟨(), Stacks.empty⟩ abcd ⟨(), Stacks.empty⟩ := by
  refine .stepL (s2 := ⟨(), ![[()], []]⟩) ?_ <|
    .stepL (s2 := ⟨(), ![[()], [()]]⟩) ?_ <|
    .stepL (s2 := ⟨(), ![[], [()]]⟩) ?_ <|
    .stepL ?_ .refl <;>
  refine configLTS_tr.mpr ⟨rfl, ?_⟩ <;>
  simp only [Op.apply_push, Op.apply_pop] <;>
  funext k <;> fin_cases k <;> simp [Stacks.empty]

private theorem abcd_word : abcd.map Prod.fst = word 1 := rfl

/-- The run is accepting, on a word of `L_bh`. -/
example : Acceptor.Accepts visible (word 1) :=
  ⟨(), rfl, (), rfl, abcd, abcd_word, abcd_run⟩

example : word 1 ∈ language := word_mem_language 1

/-- The run is `2`-hole-bounded. -/
example : HoleBounded 2 abcd :=
  holeBounded_two visible_isVisibly abcd_run (abcd_word ▸ word_mem_language 1)

/-- The run is not `1`-scope-bounded: the first `a` is popped two context switches later. -/
example : ¬ScopeBounded 1 abcd :=
  not_scopeBounded visible_isVisibly abcd_run abcd_word (by decide)

end CslibFrontierTests.MPDA.Separation
end

/-! ## MPDA/SeparationAutomaton.lean -/

section
namespace CslibFrontierTests.MPDA.SeparationAutomaton

open Cslib Cslib.Automata Cslib.Automata.MPDA Cslib.Automata.MPDA.HoleSeparation

example (m : ℕ) : word m ∈ Acceptor.language automaton :=
  language_automaton ▸ word_mem_language m

/-- `a c` is not in `L_bh`: a nonempty word of `L_bh` starts with `a b` or `a a`. -/
example : [Letter.a, .c] ∉ Acceptor.language automaton := by
  rw [language_automaton]
  rintro ⟨n, gs, hlen, -, h⟩
  rcases n with _ | _ | n
  · obtain rfl := List.eq_nil_of_length_eq_zero hlen
    simp at h
  · simp at h
  · simp [List.replicate_succ] at h

end CslibFrontierTests.MPDA.SeparationAutomaton
end
