/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.SecondOrder.WordMSO.BuchiOmega
import CslibFrontier.Logics.SecondOrder.WordMSO.NonElementaryLowerBound
import CslibFrontier.Logics.SecondOrder.WordMSO.Schutzenberger

/-! # Tests for Büchi's theorem, S1S, star-free test, and counter encodings -/

set_option linter.privateModule false

/-! ## Logics/SecondOrder/WordMSO/BuchiOmega.lean -/

section
namespace CslibFrontierTests.Logics.SecondOrder.WordMSO.BuchiOmega

open Set Filter Cslib Cslib.ωSequence Cslib.ωLanguage Cslib.Automata Cslib.Automata.ωAcceptor
open Cslib.Logic.WordMSO

/-! ### 1. Infinitely often `true` and its complement (eventually always `false`) -/

private def infOftenTrueNBA : FinBuchi Bool where
  numStates := 2
  start s := s.val == 0
  accept s := s.val == 1
  step _ a t := t.val == (if a then 1 else 0)

private theorem infOftenTrueNBA_language :
    language infOftenTrueNBA.toBuchi = ⟨{w : ωSequence Bool | ∃ᶠ k in atTop, w k = true}⟩ := by
  apply ωLanguage.mem_ext
  intro w
  simp only [ωLanguage.mem_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ss, ⟨-, htr⟩, hinf⟩
    rw [Filter.frequently_atTop] at hinf ⊢
    intro n
    obtain ⟨m, hm_ge, hm_acc⟩ := hinf (n + 1)
    have hm1 : (ss m).val = 1 := beq_iff_eq.1 hm_acc
    cases hm_eq : m with
    | zero => omega
    | succ k =>
      have hstep := htr k
      change ((ss (k + 1)).val == (if w k then 1 else 0)) = true at hstep
      rw [← hm_eq, hm1] at hstep
      refine ⟨k, by omega, ?_⟩
      cases hw : w k
      · rw [hw] at hstep
        simp at hstep
      · rfl
  · intro hinf
    let ss : ωSequence (Fin 2) :=
      ⟨fun k => match k with | 0 => 0 | k + 1 => if w k then 1 else 0⟩
    refine ⟨ss, ⟨rfl, fun k => ?_⟩, ?_⟩
    · change ((if w k then (1 : Fin 2) else 0).val == (if w k then 1 else 0)) = true
      cases w k <;> rfl
    · rw [Filter.frequently_atTop] at hinf ⊢
      intro n
      obtain ⟨k, hk_ge, hwk⟩ := hinf n
      refine ⟨k + 1, by omega, ?_⟩
      change ((if w k then (1 : Fin 2) else 0).val == 1) = true
      simp [hwk]

private def infOftenTrueSentence : Sentence Bool :=
  Formula.all (.ex (Formula.and (.lt (Fin.castSucc (Fin.last 0)) (Fin.last 1))
    (.letter true (Fin.last 1))))

private theorem infOftenTrueSentence_language :
    Sentence.omegaLanguage infOftenTrueSentence = language infOftenTrueNBA.toBuchi := by
  rw [infOftenTrueNBA_language]
  apply ωLanguage.mem_ext
  intro w
  rw [Sentence.mem_omegaLanguage, ωLanguage.mem_def, Set.mem_ofPred_eq, Filter.frequently_atTop]
  simp only [infOftenTrueSentence, Formula.omegaRealize_all, Formula.omegaRealize_ex,
    Formula.omegaRealize_and, Formula.omegaRealize_lt, Formula.omegaRealize_letter,
    Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · intro h a
    obtain ⟨b, hab, hwb⟩ := h a
    exact ⟨b, by omega, hwb⟩
  · intro h a
    obtain ⟨b, hba, hwb⟩ := h (a + 1)
    exact ⟨b, by omega, hwb⟩

/-- Concrete membership and non-membership witnesses for `infOftenTrueSentence`. -/
theorem witness_infOftenTrue_membership :
    ∃ φ : Sentence Bool,
      ωSequence.const true ∈ φ.omegaLanguage ∧ ωSequence.const false ∉ φ.omegaLanguage := by
  refine ⟨infOftenTrueSentence, ?_, ?_⟩
  · rw [infOftenTrueSentence_language, infOftenTrueNBA_language]
    exact Filter.Frequently.of_forall fun _ => rfl
  · rw [infOftenTrueSentence_language, infOftenTrueNBA_language]
    simp only [ωLanguage.mem_def, Set.mem_ofPred_eq, ωSequence.const, Filter.frequently_atTop]
    push Not
    exact ⟨0, fun _ _ => Bool.noConfusion⟩

private def eventuallyAlwaysFalseNBA : FinBuchi Bool where
  numStates := 2
  start s := s.val == 0
  accept s := s.val == 1
  step s a t :=
    if s.val == 0 then
      if t.val == 0 then true else !a
    else
      if t.val == 1 then !a else false

private theorem eventuallyAlwaysFalseNBA_language :
    language eventuallyAlwaysFalseNBA.toBuchi = (language infOftenTrueNBA.toBuchi)ᶜ := by
  rw [infOftenTrueNBA_language]
  apply ωLanguage.mem_ext
  intro w
  rw [ωLanguage.mem_compl]
  change w ∈ language eventuallyAlwaysFalseNBA.toBuchi ↔ ¬ ∃ᶠ k in atTop, w k = true
  rw [Filter.frequently_atTop]
  push Not
  constructor
  · rintro ⟨ss, ⟨-, htr⟩, hinf⟩
    obtain ⟨m, -, hm⟩ := Filter.frequently_atTop.1 hinf 0
    have hm1 : (ss m).val = 1 := beq_iff_eq.1 hm
    have hstay : ∀ k ≥ m, (ss k).val = 1 := by
      intro k hk
      induction k with
      | zero =>
        have : m = 0 := by omega
        rwa [← this]
      | succ k ih =>
        by_cases hmk : m ≤ k
        · have hprev := ih hmk
          have hstep := htr k
          change (if (ss k).val == 0 then _
            else if (ss (k + 1)).val == 1 then !w k else false) = true at hstep
          rw [hprev] at hstep
          simp only [show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at hstep
          by_cases h1 : (ss (k + 1)).val = 1
          · exact h1
          · simp [beq_false_of_ne h1] at hstep
        · have : k + 1 = m := by omega
          rwa [this]
    refine ⟨m, fun k hk => ?_⟩
    have hstep := htr k
    change (if (ss k).val == 0 then _
      else if (ss (k + 1)).val == 1 then !w k else false) = true at hstep
    rw [hstay k hk, hstay (k + 1) (by omega)] at hstep
    simp only [show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true, Bool.not_eq_true'] at hstep
    rw [hstep]
    exact Bool.noConfusion
  · rintro ⟨N, hN⟩
    let ss : ωSequence (Fin 2) := ⟨fun k => if k ≤ N then 0 else 1⟩
    refine ⟨ss, ⟨?_, fun k => ?_⟩, ?_⟩
    · change ((if 0 ≤ N then (0 : Fin 2) else 1).val == 0) = true
      simp
    · change (if (if k ≤ N then (0 : Fin 2) else 1).val == 0 then
          if (if k + 1 ≤ N then (0 : Fin 2) else 1).val == 0 then true else !w k
        else if (if k + 1 ≤ N then (0 : Fin 2) else 1).val == 1 then !w k else false) = true
      by_cases h1 : k ≤ N
      · by_cases h2 : k + 1 ≤ N
        · simp [h1, h2]
        · have hwk : w k = false := Bool.eq_false_iff.2 (hN k (by omega))
          simp [h1, h2, hwk]
      · have h2 : ¬ k + 1 ≤ N := by omega
        have hwk : w k = false := Bool.eq_false_iff.2 (hN k (by omega))
        simp [h1, h2, hwk]
    · rw [Filter.frequently_atTop]
      intro n
      refine ⟨max n (N + 1), le_max_left _ _, ?_⟩
      change ((if max n (N + 1) ≤ N then (0 : Fin 2) else 1).val == 1) = true
      have hgt : ¬ max n (N + 1) ≤ N := by omega
      simp [hgt]

/-- Computable Büchi complementation matches `eventuallyAlwaysFalseNBA`, distinguishes
`const false` from `const true`, and yields `S1S`-definability via `omegaDefinable_iff_isRegular`.
-/
theorem witness_compl_and_definable :
    ∃ A B : FinBuchi Bool,
      language A.compl.toBuchi = language B.toBuchi ∧
      ωSequence.const false ∈ language A.compl.toBuchi ∧
      ωSequence.const true ∉ language A.compl.toBuchi ∧
      OmegaDefinable (language A.toBuchi)ᶜ := by
  refine ⟨infOftenTrueNBA, eventuallyAlwaysFalseNBA, ?_, ?_, ?_, ?_⟩
  · rw [FinBuchi.compl_language_eq, eventuallyAlwaysFalseNBA_language]
  · rw [FinBuchi.compl_language_eq, ωLanguage.mem_compl, infOftenTrueNBA_language]
    simp only [ωLanguage.mem_def, Set.mem_ofPred_eq, ωSequence.const, Filter.frequently_atTop]
    push Not
    exact ⟨0, fun _ _ => Bool.noConfusion⟩
  · rw [FinBuchi.compl_language_eq, ωLanguage.mem_compl, not_not, infOftenTrueNBA_language]
    exact Filter.Frequently.of_forall fun _ => rfl
  · rw [omegaDefinable_iff_isRegular]
    have hreg : (language infOftenTrueNBA.toBuchi).IsRegular :=
      ⟨Fin 2, inferInstance, infOftenTrueNBA.toBuchi, rfl⟩
    exact hreg.compl'

/-! ### 2. Kernel-evaluated lasso emptiness witnesses and counterexamples -/

private def noAcceptLoopNBA : FinBuchi Bool where
  numStates := 2
  start s := s.val == 0
  accept s := s.val == 1
  step s a t := s.val == 0 && a && t.val == 1

/-- Kernel-evaluated nonemptiness (`decide`) on a nonempty NBA (paired with a bounded lasso via
`NA.Buchi.nonempty_iff_bounded_lasso`), an empty reachable-accepting-state NBA, and the empty
8-state 2-flag intersection `infOftenTrueNBA.inter eventuallyAlwaysFalseNBA`. -/
theorem witness_kernel_emptiness :
    (∃ A : FinBuchi Bool, A.isNonempty = true ∧
      (language A.toBuchi).toSet.Nonempty ∧
      ∃ (u v : List Bool) (hv : v ≠ []),
        u.length < A.numStates ∧ v.length ≤ A.numStates ∧
        u ++ω ωSequence.cycle v hv ∈ language A.toBuchi) ∧
    (∃ A : FinBuchi Bool, A.isNonempty = false ∧ language A.toBuchi = ⊥) ∧
    (∃ A B : FinBuchi Bool,
      A.isNonempty = true ∧ B.isNonempty = true ∧
      (A.inter B).isNonempty = false ∧ language (A.inter B).toBuchi = ⊥) := by
  have h1 : infOftenTrueNBA.isNonempty = true := by decide
  have h1_ne : (language infOftenTrueNBA.toBuchi).toSet.Nonempty :=
    (FinBuchi.isNonempty_eq_true_iff infOftenTrueNBA).1 h1
  have h1_lasso := (NA.Buchi.nonempty_iff_bounded_lasso infOftenTrueNBA.toBuchi).1 h1_ne
  have h2 : noAcceptLoopNBA.isNonempty = false := by decide
  have h2_bot : language noAcceptLoopNBA.toBuchi = ⊥ := by
    have hne : ¬ (language noAcceptLoopNBA.toBuchi).toSet.Nonempty := by
      rw [← FinBuchi.isNonempty_eq_true_iff, h2]
      exact Bool.noConfusion
    exact ωLanguage.mem_ext fun w => by
      simp only [ωLanguage.notMem_bot, iff_false]
      exact fun hw => hne ⟨w, hw⟩
  have h3a : eventuallyAlwaysFalseNBA.isNonempty = true := by decide
  have h3 : (infOftenTrueNBA.inter eventuallyAlwaysFalseNBA).isNonempty = false := by decide
  have h3_bot : language (infOftenTrueNBA.inter eventuallyAlwaysFalseNBA).toBuchi = ⊥ := by
    have hne : ¬ (language (infOftenTrueNBA.inter eventuallyAlwaysFalseNBA).toBuchi).toSet.Nonempty
        := by
      rw [← FinBuchi.isNonempty_eq_true_iff, h3]
      exact Bool.noConfusion
    exact ωLanguage.mem_ext fun w => by
      simp only [ωLanguage.notMem_bot, iff_false]
      exact fun hw => hne ⟨w, hw⟩
  exact ⟨⟨infOftenTrueNBA, h1, h1_ne, by simpa using h1_lasso⟩,
    ⟨noAcceptLoopNBA, h2, h2_bot⟩,
    ⟨infOftenTrueNBA, eventuallyAlwaysFalseNBA, h1, h3a, h3, h3_bot⟩⟩

/-! ### 3. Kernel-evaluated computable `S1S` satisfiability and validity tests -/

/-- Kernel-evaluated (`decide`) `S1S` satisfiability and validity checks exercising
`FinBuchi.compl`, `FinBuchi.inter`, `FinBuchi.projVar`, and `FinBuchi.unext`. -/
theorem witness_s1s_decision :
    s1sSatTest (Formula.falsum : Sentence Bool) = false ∧
    s1sSatTest (Formula.ex (.letter true (Fin.last 0)) : Sentence Bool) = true ∧
    (Sentence.omegaLanguage
      (Formula.ex (.letter true (Fin.last 0)) : Sentence Bool)).toSet.Nonempty ∧
    s1sSatTest (Formula.imp .falsum .falsum : Sentence Bool) = true ∧
    s1sValidTest (Formula.falsum : Sentence Bool) = false ∧
    s1sValidTest (Formula.imp .falsum .falsum : Sentence Bool) = true := by
  refine ⟨by decide, by decide, ?_, by decide, by decide, ?_⟩
  · exact (s1sSatTest_eq_true_iff
      (Formula.ex (.letter true (Fin.last 0)) : Sentence Bool)).1 (by decide)
  · exact (s1sValidTest_eq_true_iff (Formula.imp .falsum .falsum : Sentence Bool)).2 (by
      apply ωLanguage.mem_ext
      intro w
      simp [Sentence.mem_omegaLanguage])

end CslibFrontierTests.Logics.SecondOrder.WordMSO.BuchiOmega
end

/-! ## Logics/SecondOrder/WordMSO/NonElementaryLowerBound.lean -/

section
namespace CslibFrontierTests.Logics.SecondOrder.WordMSO.NonElementaryLowerBound

open Cslib.Logic.WordMSO

example : encWord 0 ⟨0, by decide⟩ = [.bit0] := by decide
example : encWord 0 ⟨1, by decide⟩ = [.bit1] := by decide
example : counterLeft 0 ⟨1, by decide⟩ = [.hash, .bit1, .hash] := by decide
example : counterRight 0 ⟨1, by decide⟩ = [.bit1, .hash] := by decide
example : encWord 1 ⟨2, by decide⟩ =
    [.bar, .mark, .bit0, .bit0, .bar, .mark, .bit1, .bit1] := by decide
example : (counterLeft 1 ⟨2, by decide⟩ ++ counterRight 1 ⟨3, by decide⟩).length = 19 := by decide
example : (encWord 2 ⟨5, by decide⟩).length = 48 := by decide
example : (counterLeft 2 ⟨5, by decide⟩ ++ counterRight 2 ⟨5, by decide⟩).length = 99 := by decide

end CslibFrontierTests.Logics.SecondOrder.WordMSO.NonElementaryLowerBound
end

/-! ## Logics/SecondOrder/WordMSO/Schutzenberger.lean -/

section
namespace CslibFrontierTests.Logics.SecondOrder.WordMSO.Schutzenberger

open Cslib Cslib.Language Cslib.Logic.WordMSO Cslib.Automata

private def allTrueDFA : DA.FinAcc Bool Bool where
  tr s b := s && b
  start := true
  accept := {s | s = true}

private def parityDFA : DA.FinAcc Bool Bool where
  tr s _ := !s
  start := true
  accept := {s | s = true}

private local instance : DecidablePred (· ∈ allTrueDFA.accept) := fun s =>
  inferInstanceAs (Decidable (s = true))

private local instance : DecidablePred (· ∈ parityDFA.accept) := fun s =>
  inferInstanceAs (Decidable (s = true))

example : starFreeTest allTrueDFA = true := by decide
example : starFreeTest parityDFA = false := by decide

end CslibFrontierTests.Logics.SecondOrder.WordMSO.Schutzenberger
end
