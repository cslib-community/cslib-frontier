/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Automata.Omega.KupfermanVardiAndMichel

public section

set_option linter.privateModule false

/-!
# Tests for `KupfermanVardiAndMichel`

Concrete non-vacuous witnesses, boundary regimes (`Empty` state space, infinite alphabet `ℕ`,
`n = 0`, `n = 2`, `n = 3`, `m = 4`), strict `0 ℝ / 0 ℂ` verification, and `#print axioms` audits
for every public theorem in
`CslibFrontier.Computability.Automata.Omega.KupfermanVardiAndMichel`.
-/

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.KupfermanVardiAndMichel

open Cslib.Automata.Omega

/-! ### Exact `KVState` cardinalities -/

example : Fintype.card (KVState Empty) = 1 := by
  rw [card_kvState]
  decide

example : Fintype.card (KVState Unit) = 8 := by
  rw [card_kvState]
  decide

example : Fintype.card (KVState Bool) = 144 := by
  rw [card_kvState]
  decide

example : Fintype.card (KVState (Option (Fin 2))) = 4096 := by
  rw [card_kvState]
  decide

/-! ### Kupferman–Vardi complementation witnesses & boundary regimes -/

/-- `[true, false]^ω` has infinitely many `false`s, so it is accepted by
`eventuallyAllTrueNBA.kvComplement`. -/
example : cycleWord [true, false] (List.cons_ne_nil _ _) ∈
    eventuallyAllTrueNBA.kvComplement.omegaLang := by
  rw [BuchiAutomaton.kvComplement_omegaLang, Set.mem_compl_iff, landweber_detBuchi_separation.{0}.1]
  rintro ⟨N, hN⟩
  have hfalse : cycleWord [true, false] (List.cons_ne_nil _ _) (2 * N + 1) = false := by
    have hmod : (2 * N + 1) % ([true, false] : List Bool).length = 1 := by
      change (2 * N + 1) % 2 = 1
      omega
    simp only [cycleWord, hmod, List.getElem_cons_succ, List.getElem_cons_zero]
  exact Bool.false_ne_true (hfalse.symm.trans (hN (2 * N + 1) (by omega)))

/-- The all-`true` word is rejected by `eventuallyAllTrueNBA.kvComplement`. -/
example : (fun _ : ℕ => true) ∉ eventuallyAllTrueNBA.kvComplement.omegaLang := by
  rw [BuchiAutomaton.kvComplement_omegaLang, Set.mem_compl_iff, not_not,
    landweber_detBuchi_separation.{0}.1]
  exact ⟨0, fun _ _ => rfl⟩

/-- Boundary case `Q = Empty`: complementing the 0-state NBA accepts every ω-word. -/
private def emptyStateNBA : BuchiAutomaton Empty Bool where
  init := ∅
  step _ _ := ∅
  accept := ∅

example : (fun _ : ℕ => true) ∈ emptyStateNBA.kvComplement.omegaLang := by
  rw [BuchiAutomaton.kvComplement_omegaLang, Set.mem_compl_iff]
  rintro ⟨r, _, _⟩
  exact (r 0).elim

/-- Boundary case infinite alphabet `α = ℕ`: complementing a 2-state NBA accepting words with
infinitely many `0`s accepts `fun k => k + 1`. -/
private def infZeroNatNBA : BuchiAutomaton Bool ℕ where
  init := {q | q = false}
  step _ a := {q' | q' = decide (a = 0)}
  accept := {q | q = true}

example : (fun k : ℕ => k + 1) ∈ infZeroNatNBA.kvComplement.omegaLang := by
  rw [BuchiAutomaton.kvComplement_omegaLang, Set.mem_compl_iff]
  rintro ⟨r, ⟨_, hstep⟩, hinf⟩
  obtain ⟨k, hk, hacc⟩ := hinf 1
  cases k with
  | zero => omega
  | succ k =>
    have hs := hstep k
    simp only [infZeroNatNBA, Set.mem_ofPred_eq] at hs hacc
    rw [hacc] at hs
    have h0 : k + 1 = 0 := of_decide_eq_true hs.symm
    omega

/-- Complement closure of `IsOmegaRegular` on `eventuallyAllTrue`. -/
example : IsOmegaRegular eventuallyAllTrueᶜ :=
  IsOmegaRegular.compl ⟨Bool, inferInstance, eventuallyAllTrueNBA,
    landweber_detBuchi_separation.{0}.1⟩

/-- Lasso extensionality applied to `eventuallyAllTrueNBA` and its trivial reindexing. -/
example : eventuallyAllTrueNBA.omegaLang =
    (eventuallyAllTrueNBA.reindex (Equiv.refl Bool)).omegaLang := by
  rw [BuchiAutomaton.omegaLang_eq_iff_lasso]
  intro u v hv
  rw [BuchiAutomaton.reindex_omegaLang]

/-! ### Michel's factorial lower bound & tight pincer witnesses -/

/-- `michelNBA 2` is genuinely nontrivial: it accepts the constant word `fun _ => some 0`. -/
example : (fun _ : ℕ => some (0 : Fin 2)) ∈ (michelNBA 2).omegaLang := by
  let r : ℕ → Option (Fin 2) := fun k => if k % 2 = 0 then none else some 0
  refine ⟨r, ⟨trivial, fun k => ?_⟩, fun N => ?_⟩
  · by_cases hk : k % 2 = 0
    · have hk1 : ¬ (k + 1) % 2 = 0 := by omega
      simp only [r, hk, hk1, ↓reduceIte, michelNBA, Set.mem_ofPred_eq]
      exact ⟨0, rfl, rfl⟩
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp only [r, hk, hk1, ↓reduceIte, michelNBA, Set.mem_ofPred_eq]
      exact Or.inr ⟨trivial, trivial⟩
  · refine ⟨2 * N, by omega, ?_⟩
    have hmod : (2 * N) % 2 = 0 := by omega
    simp only [r, hmod, ↓reduceIte, michelNBA, Set.mem_ofPred_eq]

/-- Permutation fooling words belong to `(michelNBA n).omegaLangᶜ` for `n = 0`, `1`, and `2`. -/
example : michelPermWord (Equiv.refl (Fin 0)) ∈ (michelNBA 0).omegaLangᶜ :=
  michelPermWord_mem_compl (Equiv.refl (Fin 0))

example : michelPermWord (Equiv.refl (Fin 1)) ∈ (michelNBA 1).omegaLangᶜ :=
  michelPermWord_mem_compl (Equiv.refl (Fin 1))

example : michelPermWord (Equiv.swap (0 : Fin 2) 1) ∈ (michelNBA 2).omegaLangᶜ :=
  michelPermWord_mem_compl (Equiv.swap (0 : Fin 2) 1)

/-- Concrete instantiation of Michel's lower bound at `n = 3`:
`6 ≤ |(michelNBA 3).kvComplement|`. -/
example : 6 ≤ Fintype.card (KVState (Option (Fin 3))) :=
  michel_complement_card_ge_factorial 3 (michelNBA 3).kvComplement
    (michelNBA 3).kvComplement_omegaLang

/-- Concrete instantiation of `exists_fin_nba_complement_ge_pred_factorial` at `m = 4`. -/
example : ∃ A : BuchiAutomaton (Fin 4) (Fin 4),
    ∀ (Q : Type) [Fintype Q] (B : BuchiAutomaton Q (Fin 4)),
      B.omegaLang = A.omegaLangᶜ → 6 ≤ Fintype.card Q :=
  exists_fin_nba_complement_ge_pred_factorial (m := 4) (by decide)

/-- Concrete instantiation of the tight pincer at `n = 2` (`2 ≤ sc ≤ 4096`) and `n = 0`. -/
example :
    (∃ (Q : Type) (_ : Fintype Q) (B : BuchiAutomaton Q (Option (Fin 2))),
      B.omegaLang = (michelNBA 2).omegaLangᶜ ∧ Fintype.card Q = 4096) ∧
    ∀ (Q : Type) [Fintype Q] (B : BuchiAutomaton Q (Option (Fin 2))),
      B.omegaLang = (michelNBA 2).omegaLangᶜ → 2 ≤ Fintype.card Q :=
  buchi_complementation_tight_pincer 2

example :
    (∃ (Q : Type) (_ : Fintype Q) (B : BuchiAutomaton Q (Option (Fin 0))),
      B.omegaLang = (michelNBA 0).omegaLangᶜ ∧ Fintype.card Q = 8) ∧
    ∀ (Q : Type) [Fintype Q] (B : BuchiAutomaton Q (Option (Fin 0))),
      B.omegaLang = (michelNBA 0).omegaLangᶜ → 1 ≤ Fintype.card Q :=
  buchi_complementation_tight_pincer 0

/-! ### Standard-axiom audits (`#print axioms`) on every public theorem -/

/--
info: 'Cslib.Automata.Omega.card_kvState' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Automata.Omega.card_kvState

/--
info: 'Cslib.Automata.Omega.BuchiAutomaton.kvComplement_omegaLang' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Automata.Omega.BuchiAutomaton.kvComplement_omegaLang

/--
info: 'Cslib.Automata.Omega.IsOmegaRegular.compl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Automata.Omega.IsOmegaRegular.compl

/--
info: 'Cslib.Automata.Omega.BuchiAutomaton.omegaLang_eq_iff_lasso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Automata.Omega.BuchiAutomaton.omegaLang_eq_iff_lasso

/--
info: 'Cslib.Automata.Omega.michelPermWord_mem_compl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Automata.Omega.michelPermWord_mem_compl

/--
info: 'Cslib.Automata.Omega.michel_complement_card_ge_factorial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Automata.Omega.michel_complement_card_ge_factorial

/--
info: 'Cslib.Automata.Omega.exists_fin_nba_complement_ge_pred_factorial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Automata.Omega.exists_fin_nba_complement_ge_pred_factorial

/--
info: 'Cslib.Automata.Omega.buchi_complementation_tight_pincer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Automata.Omega.buchi_complementation_tight_pincer

end CslibFrontierTests.KupfermanVardiAndMichel
