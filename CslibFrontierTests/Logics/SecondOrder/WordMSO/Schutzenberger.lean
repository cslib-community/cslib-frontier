/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Logics.SecondOrder.WordMSO.Schutzenberger
public import CslibFrontier.Computability.Circuit.Boolean.BarringtonAperiodic

/-!
# Smoke Tests for Schützenberger's Theorem

Concrete positive and negative witnesses for `FO[<] = star-free = aperiodic`: the language "all
letters are `true`" is recognized by the aperiodic monoid `BoolAnd`, hence star-free and
first-order definable, while the even-length language has no aperiodic recognizer, no aperiodic
index and a non-aperiodic syntactic monoid. The DFA decision procedure `starFreeTest` is evaluated
by `decide` on a two-state all-true DFA (star-free) and a two-state parity DFA (not star-free).
-/

@[expose] public section

namespace CslibFrontierTests.Logics.SecondOrder.WordMSO.Schutzenberger

open Cslib Cslib.Language Cslib.Logic.WordMSO Cslib.BranchingPrograms Cslib.Automata

/-! ### Aperiodic index -/

example : IsAperiodicOfIndex 2 ({[true]} : Language Bool) := isAperiodicOfIndex_singleton true

example : IsAperiodicOfIndex 5 ({[true]} : Language Bool) :=
  (isAperiodicOfIndex_singleton true).mono (by norm_num)

example : IsAperiodicOfIndex 5 ({[true]} * {[false]} : Language Bool) :=
  (isAperiodicOfIndex_singleton true).mul (isAperiodicOfIndex_singleton false)

/-! ### Positive witness: the all-`true` language, recognized by `BoolAnd` -/

/-- The letter map into the aperiodic monoid `BoolAnd`. -/
def andHom : FreeMonoid Bool →* BoolAnd := FreeMonoid.lift fun b => ⟨b⟩

/-- Words all of whose letters are `true`, as the `BoolAnd`-preimage of `⟨true⟩`. -/
def allTrue : Language Bool := (andHom ∘ FreeMonoid.ofList) ⁻¹' {⟨true⟩}

example : [true, true, true] ∈ allTrue := rfl
example : [] ∈ allTrue := rfl
example : [true, false, true] ∉ allTrue := by
  change ¬ andHom (FreeMonoid.ofList [true, false, true]) = ⟨true⟩
  rw [andHom, FreeMonoid.lift_ofList, BoolAnd.ext_iff, BoolAnd.list_prod_val_eq_true]
  decide

example : IsStarFree allTrue :=
  isStarFree_preimage_of_isAperiodicMonoid BoolAnd.isAperiodic _ _

example : IsStarFree allTrue :=
  isStarFree_iff_exists_isAperiodicMonoid.2
    ⟨BoolAnd, inferInstance, inferInstance, BoolAnd.isAperiodic, andHom, {⟨true⟩}, rfl⟩

example : FODefinable allTrue :=
  foDefinable_iff_exists_isAperiodicMonoid.2
    ⟨BoolAnd, inferInstance, inferInstance, BoolAnd.isAperiodic, andHom, {⟨true⟩}, rfl⟩

example : allTrue.IsRegular ∧ IsAperiodicMonoid allTrue.SyntacticMonoid :=
  foDefinable_iff_isRegular_and_isAperiodicMonoid_syntacticMonoid.1
    (foDefinable_iff_exists_isAperiodicMonoid.2
      ⟨BoolAnd, inferInstance, inferInstance, BoolAnd.isAperiodic, andHom, {⟨true⟩}, rfl⟩)

/-! ### Negative witness: even length -/

/-- Words of even length. -/
def evenLen : Language Bool := {w | Even w.length}

example : [true, false] ∈ evenLen := ⟨1, rfl⟩
example : [true] ∉ evenLen := by
  change ¬ Even 1
  decide

example : ¬ ∃ (M : Type) (_ : Monoid M) (_ : Finite M), IsAperiodicMonoid M ∧
    ∃ (f : FreeMonoid Bool →* M) (S : Set M), (f ∘ FreeMonoid.ofList) ⁻¹' S = evenLen :=
  fun h => not_isStarFree_even (isStarFree_iff_exists_isAperiodicMonoid.2 h)

/-! ### DFAs and the decision procedure -/

/-- A two-state DFA for "all letters are `true`": state `false` is a dead state. -/
def allTrueDFA : DA.FinAcc Bool Bool where
  tr s b := s && b
  start := true
  accept := {s | s = true}

/-- A two-state DFA for even length. -/
def parityDFA : DA.FinAcc Bool Bool where
  tr s _ := !s
  start := true
  accept := {s | s = true}

instance : DecidablePred (· ∈ allTrueDFA.accept) := fun s =>
  inferInstanceAs (Decidable (s = true))

instance : DecidablePred (· ∈ parityDFA.accept) := fun s =>
  inferInstanceAs (Decidable (s = true))

example : [true, true] ∈ Acceptor.language allTrueDFA := rfl
example : [true, false] ∉ Acceptor.language allTrueDFA := by
  change ¬ allTrueDFA.mtr true [true, false] = true
  decide
example : [true, false] ∈ Acceptor.language parityDFA := rfl
example : [true] ∉ Acceptor.language parityDFA := by
  change ¬ parityDFA.mtr true [true] = true
  decide

example : starFreeTest allTrueDFA = true := by decide

example : starFreeTest parityDFA = false := by decide

example : IsStarFree (Acceptor.language allTrueDFA) :=
  (starFreeTest_eq_true_iff allTrueDFA).1 (by decide)

example : ¬ IsStarFree (Acceptor.language parityDFA) := fun h => by
  have := (starFreeTest_eq_true_iff parityDFA).2 h
  revert this
  decide

/-- The parity DFA recognizes exactly the even-length words. -/
theorem language_parityDFA : Acceptor.language parityDFA = evenLen := by
  refine Set.ext fun w => ?_
  change parityDFA.mtr true w = true ↔ Even w.length
  induction w using List.reverseRecOn with
  | nil => exact iff_of_true rfl ⟨0, rfl⟩
  | append_singleton w a ih =>
    rw [FLTS.mtr_concat_eq, List.length_append, List.length_singleton, Nat.even_add_one, ← ih]
    change (!parityDFA.mtr true w) = true ↔ ¬ parityDFA.mtr true w = true
    cases parityDFA.mtr true w <;> decide

/-- Completeness of `starFreeTest` agrees with the independent proof that even length is not
star-free. -/
example : starFreeTest parityDFA = false := by
  rw [Bool.eq_false_iff, ne_eq, starFreeTest_eq_true_iff, language_parityDFA]
  exact not_isStarFree_even

theorem isRegular_evenLen : evenLen.IsRegular := by
  rw [← language_parityDFA]
  exact IsRegular.iff_dfa.2 ⟨Bool, inferInstance, parityDFA, rfl⟩

example : ¬ IsAperiodicMonoid evenLen.SyntacticMonoid := fun h =>
  not_isStarFree_even (isStarFree_iff_isRegular_and_isAperiodicMonoid_syntacticMonoid.2
    ⟨isRegular_evenLen, h⟩)

example : ¬ ∃ n, IsAperiodicOfIndex n evenLen := fun ⟨n, h⟩ =>
  not_isStarFree_even (isStarFree_iff_isRegular_and_exists_isAperiodicOfIndex.2
    ⟨isRegular_evenLen, n, h⟩)

example : ¬ FODefinable evenLen := fun h =>
  not_isStarFree_even (foDefinable_iff_isStarFree.1 h)

example : Decidable (IsStarFree (Acceptor.language parityDFA)) := inferInstance

end CslibFrontierTests.Logics.SecondOrder.WordMSO.Schutzenberger
