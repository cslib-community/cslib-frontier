/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Automata.Omega.BuchiHierarchyAndClosure

/-!
# Tests for `BuchiHierarchyAndClosure`

Concrete non-vacuous witnesses, computable `decideNonempty` / `GenBuchiAutomaton.toBuchi`
evaluations, boundary cases (`Empty` state type, `k = 0` generalized Büchi, unreachable accept
cycles), strict `0 ℝ / 0 ℂ` verification, and `#print axioms` audits for every public theorem in
`CslibFrontier.Computability.Automata.Omega.BuchiHierarchyAndClosure`.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace CslibFrontierTests.BuchiHierarchyAndClosure

open Cslib.Automata.Omega

/-! ### Computable `DecidablePred` instances and `decideNonempty` checks -/

@[nolint defsWithUnderscore]
instance : DecidablePred (· ∈ eventuallyAllTrueNBA.init) := fun q =>
  inferInstanceAs (Decidable (q = false))

@[nolint defsWithUnderscore]
instance : DecidablePred (· ∈ eventuallyAllTrueNBA.accept) := fun q =>
  inferInstanceAs (Decidable (q = true))

@[nolint defsWithUnderscore]
instance (q a : Bool) : DecidablePred (· ∈ eventuallyAllTrueNBA.step q a) := fun q' =>
  inferInstanceAs (Decidable (if q = false then q' = false ∨ (a = true ∧ q' = true)
    else a = true ∧ q' = true))

/-- `eventuallyAllTrueNBA` is computably decided to be nonempty. -/
example : eventuallyAllTrueNBA.decideNonempty = true := by decide

/-- Nonemptiness of `eventuallyAllTrueNBA.omegaLang` from `decideNonempty_eq_true_iff`. -/
example : eventuallyAllTrueNBA.omegaLang.Nonempty :=
  (BuchiAutomaton.decideNonempty_eq_true_iff eventuallyAllTrueNBA).mp (by decide)

/-- A 2-state NBA that can reach its accepting state `true`, but has no cycle back to `true`. -/
@[expose] def noAcceptCycleNBA : BuchiAutomaton Bool Bool where
  init := {q | q = false}
  step q _ := {q' | q = false ∧ q' = true}
  accept := {q | q = true}

@[nolint defsWithUnderscore]
instance : DecidablePred (· ∈ noAcceptCycleNBA.init) := fun q =>
  inferInstanceAs (Decidable (q = false))

@[nolint defsWithUnderscore]
instance : DecidablePred (· ∈ noAcceptCycleNBA.accept) := fun q =>
  inferInstanceAs (Decidable (q = true))

@[nolint defsWithUnderscore]
instance (q a : Bool) : DecidablePred (· ∈ noAcceptCycleNBA.step q a) := fun q' =>
  inferInstanceAs (Decidable (q = false ∧ q' = true))

/-- `noAcceptCycleNBA` is computably decided to be empty. -/
example : noAcceptCycleNBA.decideNonempty = false := by decide

/-- `noAcceptCycleNBA.omegaLang` is genuinely empty. -/
example : ¬ noAcceptCycleNBA.omegaLang.Nonempty := by
  intro h
  have hd := (BuchiAutomaton.decideNonempty_eq_true_iff noAcceptCycleNBA).mpr h
  exact Bool.false_ne_true ((by decide : noAcceptCycleNBA.decideNonempty = false).symm.trans hd)

/-- Empty state space boundary case: 0-state NBA is computably empty. -/
@[expose] def emptyStateNBA : BuchiAutomaton Empty Bool where
  init := ∅
  step _ _ := ∅
  accept := ∅

@[nolint defsWithUnderscore]
instance : DecidablePred (· ∈ emptyStateNBA.init) := fun _ => isFalse id
@[nolint defsWithUnderscore]
instance : DecidablePred (· ∈ emptyStateNBA.accept) := fun _ => isFalse id
@[nolint defsWithUnderscore]
instance (q : Empty) (a : Bool) : DecidablePred (· ∈ emptyStateNBA.step q a) :=
  q.elim

example : emptyStateNBA.decideNonempty = false := by decide

/-! ### Computable `GenBuchiAutomaton.toBuchi` forwarding (`k = 2` and `k = 0`) -/

/-- A 2-state, 2-condition NGBA accepting alternating words visiting both `false` and `true`. -/
@[expose] def alternatingGBA : GenBuchiAutomaton Bool (Fin 2) Bool where
  init := {q | q = false}
  step q a := {q' | q' = a ∧ q' ≠ q}
  accept
    | ⟨0, _⟩ => {q | q = false}
    | ⟨1, _⟩ => {q | q = true}

@[nolint defsWithUnderscore]
instance : DecidablePred (· ∈ alternatingGBA.init) := fun q =>
  inferInstanceAs (Decidable (q = false))

@[nolint defsWithUnderscore]
instance (q a : Bool) : DecidablePred (· ∈ alternatingGBA.step q a) := fun q' =>
  inferInstanceAs (Decidable (q' = a ∧ q' ≠ q))

@[nolint defsWithUnderscore]
instance (i : Fin 2) : DecidablePred (· ∈ alternatingGBA.accept i) :=
  match i with
  | ⟨0, _⟩ => fun q => inferInstanceAs (Decidable (q = false))
  | ⟨1, _⟩ => fun q => inferInstanceAs (Decidable (q = true))

/-- `GenBuchiAutomaton.toBuchi` forwards computable `DecidablePred` instances to
`decideNonempty`. -/
example : alternatingGBA.toBuchi.decideNonempty = true := by decide

/-- A 2-condition NGBA whose second acceptance set is empty (hence empty ω-language). -/
@[expose] def unsatisfiableGBA : GenBuchiAutomaton Bool (Fin 2) Bool where
  init := {q | q = false}
  step _ _ := {q' | q' = false}
  accept
    | ⟨0, _⟩ => {q | q = false}
    | ⟨1, _⟩ => {q | q = true}

@[nolint defsWithUnderscore]
instance : DecidablePred (· ∈ unsatisfiableGBA.init) := fun q =>
  inferInstanceAs (Decidable (q = false))

@[nolint defsWithUnderscore]
instance (q a : Bool) : DecidablePred (· ∈ unsatisfiableGBA.step q a) := fun q' =>
  inferInstanceAs (Decidable (q' = false))

@[nolint defsWithUnderscore]
instance (i : Fin 2) : DecidablePred (· ∈ unsatisfiableGBA.accept i) :=
  match i with
  | ⟨0, _⟩ => fun q => inferInstanceAs (Decidable (q = false))
  | ⟨1, _⟩ => fun q => inferInstanceAs (Decidable (q = true))

example : unsatisfiableGBA.toBuchi.decideNonempty = false := by decide

/-- Boundary case `k = 0`: vacuous generalized acceptance accepts every infinite run. -/
@[expose] def zeroCondGBA : GenBuchiAutomaton Unit (Fin 0) Bool where
  init := Set.univ
  step _ _ := Set.univ
  accept i := i.elim0

@[nolint defsWithUnderscore]
instance : DecidablePred (· ∈ zeroCondGBA.init) := fun _ => isTrue trivial
@[nolint defsWithUnderscore]
instance (q : Unit) (a : Bool) : DecidablePred (· ∈ zeroCondGBA.step q a) :=
  fun _ => isTrue trivial
@[nolint defsWithUnderscore]
instance (i : Fin 0) : DecidablePred (· ∈ zeroCondGBA.accept i) := i.elim0

example : zeroCondGBA.toBuchi.decideNonempty = true := by decide

/-! ### Non-vacuous witnesses for hierarchy, separations, closure, and bounded lassos -/

/-- Concrete lasso word `[false, false] ++ [true]^ω` belongs to `eventuallyAllTrueNBA.omegaLang`. -/
example : lassoWord [false, false] [true] (List.cons_ne_nil _ _) ∈
    eventuallyAllTrueNBA.omegaLang := by
  rw [landweber_detBuchi_separation.{0}.1]
  refine ⟨2, fun k hk => ?_⟩
  have hnot : ¬ k < ([false, false] : List Bool).length := by change ¬ k < 2; omega
  simp only [lassoWord, prependWord, cycleWord, hnot, ↓reduceDIte, List.length_singleton,
    Nat.mod_one, List.getElem_singleton]

/-- Concrete alternating word `[true, false]^ω` does not belong to `eventuallyAllTrue`. -/
example : cycleWord [true, false] (List.cons_ne_nil _ _) ∉ eventuallyAllTrueNBA.omegaLang := by
  rw [landweber_detBuchi_separation.{0}.1]
  rintro ⟨N, hN⟩
  have hfalse : cycleWord [true, false] (List.cons_ne_nil _ _) (2 * N + 1) = false := by
    have hmod : (2 * N + 1) % ([true, false] : List Bool).length = 1 := by
      change (2 * N + 1) % 2 = 1
      omega
    simp only [cycleWord, hmod, List.getElem_cons_succ, List.getElem_cons_zero]
  exact Bool.false_ne_true (hfalse.symm.trans (hN (2 * N + 1) (by omega)))

/-- Concrete witness for Choueka's intersection and its exact `2 * |Q₁| * |Q₂|` state count. -/
example :
    (fun _ : ℕ => true) ∈ (eventuallyAllTrueNBA.inter eventuallyAllTrueNBA).omegaLang ∧
    Fintype.card (Bool × Bool × Bool) = 2 * Fintype.card Bool * Fintype.card Bool := by
  have h := BuchiAutomaton.inter_omegaLang_and_card eventuallyAllTrueNBA eventuallyAllTrueNBA
  refine ⟨?_, h.2⟩
  rw [h.1, landweber_detBuchi_separation.{0}.1]
  exact ⟨⟨0, fun _ _ => rfl⟩, ⟨0, fun _ _ => rfl⟩⟩

/-- Concrete witness for disjoint-sum union. -/
@[expose] def allFalseNBA : BuchiAutomaton Unit Bool where
  init := Set.univ
  step _ a := {q' | a = false ∧ q' = ()}
  accept := Set.univ

example : (fun _ : ℕ => false) ∈ (eventuallyAllTrueNBA.union allFalseNBA).omegaLang := by
  rw [BuchiAutomaton.union_omegaLang]
  right
  exact ⟨fun _ => (), ⟨trivial, fun _ => ⟨rfl, rfl⟩⟩, fun N => ⟨N, le_rfl, trivial⟩⟩

/-- Concrete witness for `BuchiAutomaton.ofOmegaConcat_omegaLang` (`[false] · [true]^ω`). -/
@[expose] def singleFalseNFA : FinWordNFA Bool Bool where
  init := {q | q = false}
  step q a := {q' | q = false ∧ a = false ∧ q' = true}
  accept := {q | q = true}

/-- Concrete second component witness for `BuchiAutomaton.ofOmegaConcat_omegaLang`. -/
@[expose] def singleTrueNFA : FinWordNFA Bool Bool where
  init := {q | q = false}
  step q a := {q' | q = false ∧ a = true ∧ q' = true}
  accept := {q | q = true}

example : lassoWord [false] [true] (List.cons_ne_nil _ _) ∈
    (BuchiAutomaton.ofOmegaConcat singleFalseNFA singleTrueNFA).omegaLang := by
  rw [BuchiAutomaton.ofOmegaConcat_omegaLang]
  refine ⟨[false], fun _ => [true], fun m => m + 1, ?_, fun _ => ?_, rfl, fun _ => rfl,
    fun i hi => ?_, fun m j hj => ?_⟩
  · exact ⟨false, rfl, true, rfl, ⟨true, ⟨rfl, rfl, rfl⟩, rfl⟩⟩
  · exact ⟨⟨⟨false, rfl, true, rfl, ⟨true, ⟨rfl, rfl, rfl⟩, rfl⟩⟩, List.cons_ne_nil _ _⟩,
      List.cons_ne_nil _ _⟩
  · have hi0 : i = 0 := by simp only [List.length_singleton] at hi; omega
    subst hi0
    rfl
  · have hj0 : j = 0 := by simp only [List.length_singleton] at hj; omega
    subst hj0
    have hnot : ¬ (m + 1 + 0 < 1) := by omega
    simp only [lassoWord, prependWord, cycleWord, List.length_singleton, hnot, ↓reduceDIte,
      Nat.mod_one, List.getElem_singleton]

/-- Concrete witness for `CoBuchiAutomaton.toBuchi_omegaLang`. -/
@[expose] def eventuallyTrueCoBuchi : CoBuchiAutomaton Bool Bool where
  init := {q | q = false}
  step _ a := {q' | q' = a}
  safe := {q | q = true}

example : (fun _ : ℕ => true) ∈ eventuallyTrueCoBuchi.toBuchi.omegaLang := by
  rw [CoBuchiAutomaton.toBuchi_omegaLang]
  refine ⟨fun k => if k = 0 then false else true, rfl, fun k => ?_, 1, fun k hk => ?_⟩
  · simp only [eventuallyTrueCoBuchi, Set.mem_ofPred_eq, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte]
  · have hk0 : k ≠ 0 := by omega
    simp only [eventuallyTrueCoBuchi, Set.mem_ofPred_eq, hk0, ↓reduceIte]

/-- Concrete witness for `omegaAutomata_hierarchy_equiv` applied to `eventuallyAllTrue`. -/
example :
    (∃ (Q : Type) (_ : Fintype Q) (P : ParityAutomaton Q Bool), P.omegaLang = eventuallyAllTrue) ∧
    (∃ (Q : Type) (_ : Fintype Q) (R : RabinAutomaton Q Bool), R.omegaLang = eventuallyAllTrue) ∧
    (∃ (Q : Type) (_ : Fintype Q) (S : StreettAutomaton Q Bool), S.omegaLang = eventuallyAllTrue) ∧
    (∃ (Q : Type) (_ : Fintype Q) (M : MullerAutomaton Q Bool), M.omegaLang = eventuallyAllTrue) :=
  by
  have hreg : IsOmegaRegular eventuallyAllTrue :=
    ⟨Bool, inferInstance, eventuallyAllTrueNBA, landweber_detBuchi_separation.{0}.1⟩
  have heq := omegaAutomata_hierarchy_equiv eventuallyAllTrue
  exact ⟨heq.1.mp hreg, heq.2.1.mp hreg, heq.2.2.1.mp hreg, heq.2.2.2.mp hreg⟩

/-- Concrete non-vacuous instantiation of Landweber's separation on an infinite-state DBA (`ℕ`). -/
example (D : DetBuchiAutomaton ℕ Bool) : D.omegaLang ≠ eventuallyAllTrue :=
  landweber_detBuchi_separation.2 ℕ D

/-- Concrete non-vacuous instantiation of co-Büchi separation on `Bool`. -/
example : eventuallyTrueCoBuchi.omegaLang ≠ {w : OmegaWord Bool | ∀ N : ℕ, ∃ k ≥ N, w k = true} :=
  coBuchi_strict_separation.2 Bool eventuallyTrueCoBuchi

/-- Concrete bounded lasso witness from `BuchiAutomaton.nonempty_iff_bounded_lasso`. -/
example :
    ∃ (u v : List Bool) (hv : v ≠ []),
      u.length ≤ Fintype.card Bool ∧ v.length ≤ max (Fintype.card Bool) 1 ∧
      lassoWord u v hv ∈ eventuallyAllTrueNBA.omegaLang :=
  (BuchiAutomaton.nonempty_iff_bounded_lasso eventuallyAllTrueNBA).mp
    ((BuchiAutomaton.decideNonempty_eq_true_iff eventuallyAllTrueNBA).mp (by decide))

/-! ### Standard-axiom audits (`#print axioms`) on every public theorem -/

/--
info: 'Cslib.Automata.Omega.visitsInf_iff_infSet_inter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Automata.Omega.visitsInf_iff_infSet_inter

/--
info: 'Cslib.Automata.Omega.eventually_mem_infSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Automata.Omega.eventually_mem_infSet

/--
info: 'Cslib.Automata.Omega.BuchiAutomaton.reindex_omegaLang' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Automata.Omega.BuchiAutomaton.reindex_omegaLang

/--
info: 'Cslib.Automata.Omega.DetBuchiAutomaton.toBuchi_omegaLang' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Automata.Omega.DetBuchiAutomaton.toBuchi_omegaLang

/--
info: 'Cslib.Automata.Omega.GenBuchiAutomaton.toBuchi_omegaLang' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Automata.Omega.GenBuchiAutomaton.toBuchi_omegaLang

/--
info: 'Cslib.Automata.Omega.CoBuchiAutomaton.toBuchi_omegaLang' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Automata.Omega.CoBuchiAutomaton.toBuchi_omegaLang

/--
info: 'Cslib.Automata.Omega.omegaAutomata_hierarchy_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Automata.Omega.omegaAutomata_hierarchy_equiv

/--
info: 'Cslib.Automata.Omega.landweber_detBuchi_separation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Automata.Omega.landweber_detBuchi_separation

/--
info: 'Cslib.Automata.Omega.coBuchi_strict_separation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Automata.Omega.coBuchi_strict_separation

/--
info: 'Cslib.Automata.Omega.BuchiAutomaton.union_omegaLang' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Automata.Omega.BuchiAutomaton.union_omegaLang

/--
info: 'Cslib.Automata.Omega.BuchiAutomaton.ofOmegaConcat_omegaLang' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Automata.Omega.BuchiAutomaton.ofOmegaConcat_omegaLang

/--
info: 'Cslib.Automata.Omega.BuchiAutomaton.inter_omegaLang_and_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Automata.Omega.BuchiAutomaton.inter_omegaLang_and_card

/--
info: 'Cslib.Automata.Omega.BuchiAutomaton.nonempty_iff_bounded_lasso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Automata.Omega.BuchiAutomaton.nonempty_iff_bounded_lasso

/--
info: 'Cslib.Automata.Omega.BuchiAutomaton.decideNonempty_eq_true_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Automata.Omega.BuchiAutomaton.decideNonempty_eq_true_iff

end CslibFrontierTests.BuchiHierarchyAndClosure
