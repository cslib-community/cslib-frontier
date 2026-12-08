/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.AgnosticAnytime
import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.AgnosticLowerBound
import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Thresholds

/-!
# Client tests for sharp, anytime, and adaptive-adversary agnostic online learning

Concrete boundary and witness checks for `MistakeBound/AgnosticAnytime.lean`:
* Hoeffding–Hedge in the `log N > T` regime (`N = 4`, `T = 1`) and exact zero-regret singleton
  (`N = 1`) boundary;
* explicit epoch-reset boundaries of `doublingLearner` at rounds `t = 0, 1, 2, 3`;
* `optMistakes` witnesses on consistent vs contradictory sequences;
* a genuinely non-oblivious adaptive adversary whose round-1 label flips the learner's realized
  round-0 prediction, exhibiting distinct realized example sequences and distinct `optMistakes`
  values on positive-probability transcripts of `AdaptiveAdversary.play`;
* sharp fixed-horizon, two-sided `Θ(√(d T))` sandwich, and adaptive unknown-horizon instantiations
  on `thresholdClassUpTo 15` (`littlestoneDim = 4`) and `Set.univ : ConceptClass (Fin 2) Bool`
  (`|C| = 4`, `littlestoneDim = 2`).
-/

open Cslib.MachineLearning.OnlineLearning.MistakeBound
open Cslib.MachineLearning.PACLearning (ConceptClass)

namespace CslibFrontierTests.MachineLearning.OnlineLearning.MistakeBound.AgnosticAnytime

/-! ### Hoeffding–Hedge boundary cases (`log N > T`, `N = 1`) -/

/-- `expectedMistakes_hedgeLearner_half_sqrt_le` applies even when `log N > T` (here `N = 4`,
`T = 1`, where `log 4 > 1`). -/
example (E : Fin 4 → OnlineLearner Unit Bool) (S : List (Unit × Bool)) (hS : S.length ≤ 1)
    (i : Fin 4) :
    expectedMistakes (hedgeLearner (√(8 * Real.log 4 / 1)) E) S ≤
      mistakes (E i) S + √(Real.log 4 / 2) := by
  have h := expectedMistakes_hedgeLearner_half_sqrt_le E S hS i
  simpa only [Fintype.card_fin, Nat.cast_ofNat, Nat.cast_one, one_mul] using h

/-- For a single expert (`N = 1`), Hoeffding–Hedge achieves exact zero regret on every sequence. -/
example (E : Fin 1 → OnlineLearner Unit Bool) (S : List (Unit × Bool)) :
    expectedMistakes (hedgeLearner (√(8 * Real.log 1 / S.length)) E) S ≤ mistakes (E 0) S := by
  have h := expectedMistakes_hedgeLearner_half_sqrt_le E S le_rfl 0
  simpa only [Fintype.card_fin, Nat.cast_one, Real.log_one, mul_zero, zero_div, Real.sqrt_zero,
    add_zero] using h

/-! ### Doubling-trick epoch reset witnesses -/

/-- `doublingLearner` resets at `t = 0` (`2^0 - 1`), resets fresh at `t = 1` (`2^1 - 1`), keeps the
epoch-1 history of length `1` at `t = 2`, and resets fresh again at `t = 3` (`2^2 - 1`). -/
example (L : ℕ → RandomizedLearner Unit) :
    doublingLearner L [] () = L 1 [] () ∧
    doublingLearner L [((), true)] () = L 2 [] () ∧
    doublingLearner L [((), true), ((), false)] () = L 2 [((), false)] () ∧
    doublingLearner L [((), true), ((), false), ((), true)] () = L 4 [] () := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using doublingLearner_epoch L (k := 0) (h := []) (by decide) (by decide) ()
  · simpa using doublingLearner_epoch L (k := 1) (h := [((), true)]) (by decide) (by decide) ()
  · simpa using
      doublingLearner_epoch L (k := 1) (h := [((), true), ((), false)]) (by decide) (by decide) ()
  · simpa using
      doublingLearner_epoch L (k := 2) (h := [((), true), ((), false), ((), true)])
        (by decide) (by decide) ()

/-! ### `optMistakes` and genuine non-oblivious adaptive adversary witnesses -/

/-- Under a genuinely non-oblivious adaptive adversary `flipAdv` whose round-1 label flips the
learner's realized round-0 prediction, two positive-probability 2-round transcripts against a fair
coin learner yield distinct realized example sequences with distinct `optMistakes` (`1` vs `0`) for
the constant concept class `{false, true}`. -/
example :
    let constConcepts : ConceptClass Unit Bool := {fun _ => false, fun _ => true}
    let flipAdv : AdaptiveAdversary Unit :=
      { next := fun _ => ()
        label := fun τ => match τ.getLast? with
          | none => false
          | some (_, pred, _) => !pred }
    let fairCoin : RandomizedLearner Unit :=
      fun _ _ => PMF.ofFintype (fun _ : Bool => (2 : ENNReal)⁻¹) (by
        simp [ENNReal.mul_inv_cancel])
    let τ₀ : List (Unit × Bool × Bool) := [((), false, false), ((), false, true)]
    let τ₁ : List (Unit × Bool × Bool) := [((), true, false), ((), false, false)]
    transcriptExamples τ₀ ≠ transcriptExamples τ₁ ∧
    transcriptMistakes τ₀ = 1 ∧
    transcriptMistakes τ₁ = 1 ∧
    optMistakes constConcepts (transcriptExamples τ₀) = 1 ∧
    optMistakes constConcepts (transcriptExamples τ₁) = 0 ∧
    flipAdv.play fairCoin 2 τ₀ ≠ 0 ∧
    flipAdv.play fairCoin 2 τ₁ ≠ 0 := by
  intro constConcepts flipAdv fairCoin τ₀ τ₁
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · have h := optMistakes_le (C := constConcepts) (c := fun _ => false) (by simp [constConcepts])
        (transcriptExamples τ₀)
      simpa [τ₀, transcriptExamples] using h
    · obtain ⟨c, hc, hopt⟩ := exists_eq_optMistakes (C := constConcepts)
        ⟨fun _ => false, by simp [constConcepts]⟩ (transcriptExamples τ₀)
      rw [← hopt]
      rcases hc with rfl | rfl <;> decide
  · refine Nat.eq_zero_of_le_zero ?_
    have h := optMistakes_le (C := constConcepts) (c := fun _ => false) (by simp [constConcepts])
      (transcriptExamples τ₁)
    simpa [τ₁, transcriptExamples] using h
  · intro h0
    have hmem : τ₀ ∈ (flipAdv.play fairCoin 2).support := by
      simp only [AdaptiveAdversary.play, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
        PMF.support_pure, Set.mem_singleton_iff, exists_eq_left]
      refine ⟨[((), false, false)], ⟨false, ?_, ?_⟩, false, ?_, ?_⟩
      · simp [fairCoin]
      · simp [flipAdv]
      · simp [fairCoin]
      · simp [flipAdv, τ₀]
    exact (PMF.mem_support_iff _ _).mp hmem h0
  · intro h0
    have hmem : τ₁ ∈ (flipAdv.play fairCoin 2).support := by
      simp only [AdaptiveAdversary.play, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
        PMF.support_pure, Set.mem_singleton_iff, exists_eq_left]
      refine ⟨[((), true, false)], ⟨true, ?_, ?_⟩, false, ?_, ?_⟩
      · simp [fairCoin]
      · simp [flipAdv]
      · simp [fairCoin]
      · simp [flipAdv, τ₁]
    exact (PMF.mem_support_iff _ _).mp hmem h0

/-! ### Sharp, two-sided `Θ(√(d T))`, and adaptive unknown-horizon bounds -/

/-- Sharp fixed-horizon Littlestone bound on `thresholdClassUpTo 15` (`littlestoneDim = 4`). -/
example (T : ℕ) (S : List (ℕ × Bool)) (hS : S.length ≤ T)
    {c : ℕ → Bool} (hc : c ∈ thresholdClassUpTo 15) :
    expectedMistakes (agnosticSOASharp (thresholdClassUpTo 15) T 4) S ≤
      (S.countP fun p => c p.1 ≠ p.2) + √((T : ℝ) * 4 * Real.log (T + 1) / 2) := by
  have hdim : littlestoneDim (thresholdClassUpTo 15) ≤ (4 : ℕ) := by
    rw [littlestoneDim_thresholdClassUpTo]
    exact Nat.cast_le.mpr (by decide : Nat.log 2 (15 + 1) ≤ 4)
  exact expectedMistakes_agnosticSOASharp_le hdim S hS hc

/-- Two-sided `Θ(√(d T))` sandwich on `Set.univ : ConceptClass (Fin 2) Bool` (`|C| = 4`,
`littlestoneDim = 2`): combining the `AgnosticLowerBound` lower bound with the sharp finite-class
upper bound `agnosticFinite`. -/
example (T : ℕ) (hT : 2 ≤ T) :
    let C : ConceptClass (Fin 2) Bool := Set.univ
    letI : Nonempty C := ⟨⟨fun _ => false, trivial⟩⟩
    (∀ S : List (Fin 2 × Bool), S.length ≤ T → ∀ c ∈ C,
      expectedMistakes (agnosticFinite C T) S ≤
        (S.countP fun p => c p.1 ≠ p.2) + √((T : ℝ) * Real.log 4 / 2)) ∧
    (∀ A : RandomizedLearner (Fin 2), ∃ S : List (Fin 2 × Bool), S.length = T ∧
      ∃ c ∈ C, (S.countP fun p => c p.1 ≠ p.2) + √((2 * T : ℝ) / 16) ≤ expectedMistakes A S) := by
  intro C
  let _ : Nonempty C := ⟨⟨fun _ => false, trivial⟩⟩
  refine ⟨fun S hS c hc => ?_, fun A => ?_⟩
  · have hcard : Fintype.card C = 4 := by
      simp [C]
    simpa only [hcard, Nat.cast_ofNat] using expectedMistakes_agnosticFinite_le (C := C) S hS hc
  · have htree : HasMistakeTree 2 C := by
      rw [hasMistakeTree_succ_bool]
      refine ⟨0, fun y₀ => ?_⟩
      rw [hasMistakeTree_succ_bool]
      refine ⟨1, fun y₁ => ?_⟩
      refine ⟨fun x => if x = 0 then y₀ else y₁, ?_⟩
      simp [C, versionSpace]
    exact exists_expectedMistakes_ge_of_hasMistakeTree (by decide : 1 ≤ 2) htree hT A

/-- Adaptive unknown-horizon finite-class bound on `Set.univ : ConceptClass (Fin 2) Bool`
(`|C| = 4`) against a genuinely non-oblivious adaptive adversary. -/
example (T : ℕ) :
    let Adv : AdaptiveAdversary (Fin 2) :=
      { next := fun τ => ⟨τ.length % 2, Nat.mod_lt _ (by decide)⟩
        label := fun τ => match τ.getLast? with
          | none => false
          | some (_, pred, _) => !pred }
    letI : Nonempty (Set.univ : ConceptClass (Fin 2) Bool) := ⟨⟨fun _ => false, trivial⟩⟩
    ∑' τ, (Adv.play (agnosticFiniteAnytime (Set.univ : ConceptClass (Fin 2) Bool)) T τ).toReal *
        (transcriptMistakes τ : ℝ) ≤
      (∑' τ, (Adv.play (agnosticFiniteAnytime (Set.univ : ConceptClass (Fin 2) Bool)) T τ).toReal *
        (optMistakes (Set.univ : ConceptClass (Fin 2) Bool) (transcriptExamples τ) : ℝ)) +
        (√2 + 1) * √((T : ℝ) * Real.log 4) := by
  intro Adv
  let _ : Nonempty (Set.univ : ConceptClass (Fin 2) Bool) := ⟨⟨fun _ => false, trivial⟩⟩
  have hcard : Fintype.card (Set.univ : ConceptClass (Fin 2) Bool) = 4 := by
    simp
  simpa only [hcard, Nat.cast_ofNat] using
    adaptive_expectedMistakes_agnosticFiniteAnytime_le
      (C := (Set.univ : ConceptClass (Fin 2) Bool)) Adv T

/-- Adaptive unknown-horizon Littlestone bound on `thresholdClassUpTo 15` (`littlestoneDim = 4`). -/
example (Adv : AdaptiveAdversary ℕ) (T : ℕ) :
    ∑' τ, (Adv.play (agnosticSOAAnytime (thresholdClassUpTo 15) 4) T τ).toReal *
        (transcriptMistakes τ : ℝ) ≤
      (∑' τ, (Adv.play (agnosticSOAAnytime (thresholdClassUpTo 15) 4) T τ).toReal *
        (optMistakes (thresholdClassUpTo 15) (transcriptExamples τ) : ℝ)) +
        (√2 + 1) * √((T : ℝ) * 4 * Real.log (T + 1)) := by
  have hne : (thresholdClassUpTo 15).Nonempty :=
    ⟨thresholdConcept 0, mem_thresholdClassUpTo.mpr ⟨0, Nat.zero_le 15, rfl⟩⟩
  have hdim : littlestoneDim (thresholdClassUpTo 15) ≤ (4 : ℕ) := by
    rw [littlestoneDim_thresholdClassUpTo]
    exact Nat.cast_le.mpr (by decide : Nat.log 2 (15 + 1) ≤ 4)
  exact adaptive_expectedMistakes_agnosticSOAAnytime_le Adv hne hdim T

end CslibFrontierTests.MachineLearning.OnlineLearning.MistakeBound.AgnosticAnytime
