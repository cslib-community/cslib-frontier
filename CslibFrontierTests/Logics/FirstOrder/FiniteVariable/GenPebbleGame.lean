/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.FiniteVariable.BijectiveGame
public import CslibFrontierTests.CountingPebbleGames
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Tests for Generalized-Quantifier Pebble Games (`GenPebbleGame`)

Exercises `QuantGameStep`, `GenPebbleWins`, `GenPebbleWinsForever`,
`GenPebbleWinsForever.of_step_imp`, and `GenPebbleWins.realize_iff` on a concrete third quantifier
kind beyond `ExistentialQuant` and `CountingQuant`:

1. The **bounded-threshold counting quantifier** `ThresholdQuant t` (`∃^{≥ m}` for `m ≤ t`),
   equipped with Hella's monotone subset-matching step (`QuantGameStep`) and the monotonicity chain
   `BijPebbleWinsForever` → `ThresholdQuant (t + 1)` → `PebbleWinsForever`.
2. Strict 3-level hierarchy on finite sets (`FO^1 ⊊ C^1_2 ⊊ C^1`):
   * `Fin 1` vs `Fin 2` (empty language, `1` pebble): `PebbleWinsForever` holds, while
     `GenPebbleWins (ThresholdQuant 2)` fails in 1 round (`∃^{≥ 2} x₀ ⊤`).
   * `Fin 2` vs `Fin 3` (empty language, `1` pebble): `GenPebbleWinsForever (ThresholdQuant 2)`
     holds, while `BijPebbleWins` fails in 1 round.
-/

@[expose] public section

open FirstOrder Language Structure Cslib.Logic.FO Cslib.Logic.FO.FiniteVariable
open Cslib.Tests.CountingPebbleGames

namespace CslibFrontierTests.Logics.FirstOrder.FiniteVariable.GenPebbleGame

/-! ### 1. Bounded-threshold counting quantifier `ThresholdQuant t` -/

/-- Bounded-threshold counting quantifier tags `∃^{≥ m}` for `m ≤ t`. -/
structure ThresholdQuant (t : ℕ) : Type where
  /-- Threshold bound `m ≤ t`. -/
  bound : Fin (t + 1)

instance (t : ℕ) {M : Type*} : Quantifier (ThresholdQuant t) M where
  eval q p := (q.bound.val : ℕ∞) ≤ {c | p c}.encard
  eval_congr _ {_ _} h := by rw [Set.ext h]

@[simp] theorem ThresholdQuant.eval_mk {t : ℕ} {M : Type*} (m : Fin (t + 1)) (p : M → Prop) :
    Quantifier.eval (ThresholdQuant.mk m) p ↔ (m.val : ℕ∞) ≤ {c | p c}.encard :=
  Iff.rfl

/-- Hella's monotone subset-matching step for `ThresholdQuant t`: every subset of size at least
`m ≤ t` on either side can be matched by a subset of size at least `m` on the other side whose
elements are all `R`-related to elements of the chosen subset. -/
instance (t : ℕ) {M N : Type*} : QuantGameStep (ThresholdQuant t) M N where
  Step R := ∀ m : Fin (t + 1),
    (∀ A : Set M, (m.val : ℕ∞) ≤ A.encard →
      ∃ B : Set N, (m.val : ℕ∞) ≤ B.encard ∧ ∀ d ∈ B, ∃ c ∈ A, R c d) ∧
    (∀ B : Set N, (m.val : ℕ∞) ≤ B.encard →
      ∃ A : Set M, (m.val : ℕ∞) ≤ A.encard ∧ ∀ c ∈ A, ∃ d ∈ B, R c d)
  step_mono hR h m :=
    ⟨fun A hA => let ⟨B, hB, hAB⟩ := (h m).1 A hA
      ⟨B, hB, fun d hd => let ⟨c, hc, hcd⟩ := hAB d hd; ⟨c, hc, hR c d hcd⟩⟩,
     fun B hB => let ⟨A, hA, hBA⟩ := (h m).2 B hB
      ⟨A, hA, fun c hc => let ⟨d, hd, hcd⟩ := hBA c hc; ⟨d, hd, hR c d hcd⟩⟩⟩
  step_of_equiv f h m :=
    ⟨fun A hA => ⟨f '' A, by rwa [f.injective.encard_image],
        fun _ ⟨c, hc, hd⟩ => ⟨c, hc, hd ▸ h c⟩⟩,
     fun B hB => ⟨f ⁻¹' B, by rwa [Set.encard_preimage_of_bijective f.bijective],
        fun c hc => ⟨f c, hc, h c⟩⟩⟩
  eval_iff_of_step q hstep ih := by
    rcases q with ⟨m⟩
    simp only [ThresholdQuant.eval_mk]
    constructor
    · intro hM
      obtain ⟨B, hB, hAB⟩ := (hstep m).1 _ hM
      refine hB.trans (Set.encard_le_encard fun d hd => ?_)
      obtain ⟨c, hc, hcd⟩ := hAB d hd
      exact (ih hcd).1 hc
    · intro hN
      obtain ⟨A, hA, hBA⟩ := (hstep m).2 _ hN
      refine hA.trans (Set.encard_le_encard fun c hc => ?_)
      obtain ⟨d, hd, hcd⟩ := hBA c hc
      exact (ih hcd).2 hd

/-- Every bijective step implies a `ThresholdQuant t` step (via `QuantGameStep.step_of_equiv`). -/
theorem step_threshold_of_counting (t : ℕ) {M N : Type*} {R : M → N → Prop}
    (h : QuantGameStep.Step (Q := CountingQuant) R) :
    QuantGameStep.Step (Q := ThresholdQuant t) R :=
  let ⟨f, hf⟩ := h
  QuantGameStep.step_of_equiv f hf

/-- Every `ThresholdQuant (t + 1)` step implies an existential step
(testing `m = 1` on singletons). -/
theorem step_existential_of_threshold (t : ℕ) {M N : Type*} {R : M → N → Prop}
    (h : QuantGameStep.Step (Q := ThresholdQuant (t + 1)) R) :
    QuantGameStep.Step (Q := ExistentialQuant) R := by
  have h1 := h ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ t)⟩
  refine ⟨fun c => ?_, fun d => ?_⟩
  · obtain ⟨B, hB, hAB⟩ := h1.1 {c} (by simp only [Set.encard_singleton, Nat.cast_one, le_rfl])
    obtain ⟨d, hd⟩ := Set.one_le_encard_iff_nonempty.1 (by simpa only [Nat.cast_one] using hB)
    obtain ⟨c', hc', hcd⟩ := hAB d hd
    exact ⟨d, (Set.mem_singleton_iff.1 hc') ▸ hcd⟩
  · obtain ⟨A, hA, hBA⟩ := h1.2 {d} (by simp only [Set.encard_singleton, Nat.cast_one, le_rfl])
    obtain ⟨c, hc⟩ := Set.one_le_encard_iff_nonempty.1 (by simpa only [Nat.cast_one] using hA)
    obtain ⟨d', hd', hcd⟩ := hBA c hc
    exact ⟨c, (Set.mem_singleton_iff.1 hd') ▸ hcd⟩

/-- Monotonicity chain for infinite games: `BijPebbleWinsForever` → `ThresholdQuant (t + 1)` →
`PebbleWinsForever`, exercising `GenPebbleWinsForever.of_step_imp`. -/
theorem bijPebbleWinsForever_to_threshold_to_pebble {L : Language} {M N : Type*}
    [L.Structure M] [L.Structure N] {k t : ℕ} {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N}
    (h : BijPebbleWinsForever L S a b) :
    GenPebbleWinsForever (ThresholdQuant (t + 1)) L S a b ∧ PebbleWinsForever L S a b :=
  let ht := GenPebbleWinsForever.of_step_imp h (step_threshold_of_counting (t + 1))
  ⟨ht, GenPebbleWinsForever.of_step_imp ht (step_existential_of_threshold t)⟩

/-! ### 2. Strict hierarchy `FO^1 ⊊ C^1_2 ⊊ C^1` on `Fin 1`, `Fin 2`, `Fin 3` -/

/-- Helper: on finite sets of size at least `2`, the all-true relation satisfies the
`ThresholdQuant 2` step. -/
private theorem thresholdTwo_step_true {M N : Type*} (hM : 2 ≤ (Set.univ : Set M).encard)
    (hN : 2 ≤ (Set.univ : Set N).encard) :
    QuantGameStep.Step (Q := ThresholdQuant 2) (fun (_ : M) (_ : N) => True) := by
  intro m
  have hm : (m.val : ℕ∞) ≤ 2 := by
    have := m.isLt
    exact_mod_cast (show m.val ≤ 2 by omega)
  refine ⟨fun A hA => ?_, fun B hB => ?_⟩
  · rcases eq_or_ne m.val 0 with hm0 | hm0
    · exact ⟨∅, by simp [hm0], fun _ hd => False.elim hd⟩
    · obtain ⟨c, hc⟩ := Set.one_le_encard_iff_nonempty.1
        (le_trans (by exact_mod_cast (show 1 ≤ m.val by omega)) hA)
      exact ⟨Set.univ, hm.trans hN, fun _ _ => ⟨c, hc, trivial⟩⟩
  · rcases eq_or_ne m.val 0 with hm0 | hm0
    · exact ⟨∅, by simp [hm0], fun _ hc => False.elim hc⟩
    · obtain ⟨d, hd⟩ := Set.one_le_encard_iff_nonempty.1
        (le_trans (by exact_mod_cast (show 1 ≤ m.val by omega)) hB)
      exact ⟨Set.univ, hm.trans hM, fun _ _ => ⟨d, hd, trivial⟩⟩

/-- **Level 1 vs Level 2:** On `Fin 1` vs `Fin 2` (empty language, `1` pebble), Duplicator wins
`PebbleWinsForever`, yet Spoiler wins the `1`-round `ThresholdQuant 2` game (via `∃^{≥ 2} x₀ ⊤`). -/
theorem fo1_holds_threshold2_fails_fin_one_two (a : Fin 1 → Fin 1) (b : Fin 1 → Fin 2) :
    PebbleWinsForever Language.empty ∅ a b ∧
      ¬GenPebbleWins (ThresholdQuant 2) Language.empty 1 ∅ a b := by
  refine ⟨(show IsPebbleBackAndForth Language.empty (fun _ _ _ => True) from
      ⟨fun {S x y} _ => partialIsoOn_empty_one S x y,
        fun _ _ => ⟨fun _ => ⟨0, trivial⟩, fun _ => ⟨0, trivial⟩⟩⟩).genPebbleWinsForever trivial,
    fun h => ?_⟩
  let φ : GenFormula (ThresholdQuant 2) Language.empty 1 := .quant ⟨⟨2, by decide⟩⟩ 0 ⊤
  have hiff := h.realize_iff (φ := φ) (by simp [φ]) (by simp [φ])
  have hfalse : ¬φ.Realize a := by
    simp only [φ, GenFormula.realize_quant, ThresholdQuant.eval_mk, GenFormula.realize_top,
      Set.ofPred_true, Set.encard_univ, ENat.card_eq_coe_natCard, Nat.card_fin]
    decide
  have htrue : φ.Realize b := by
    simp only [φ, GenFormula.realize_quant, ThresholdQuant.eval_mk, GenFormula.realize_top,
      Set.ofPred_true, Set.encard_univ, ENat.card_eq_coe_natCard, Nat.card_fin]
    decide
  exact hfalse (hiff.2 htrue)

/-- **Level 2 vs Level 3:** On `Fin 2` vs `Fin 3` (empty language, `1` pebble), Duplicator wins
`GenPebbleWinsForever (ThresholdQuant 2)`, yet Spoiler wins the `1`-round bijective game. -/
theorem threshold2_holds_bij_fails_fin_two_three (a : Fin 1 → Fin 2) (b : Fin 1 → Fin 3) :
    GenPebbleWinsForever (ThresholdQuant 2) Language.empty ∅ a b ∧
      ¬BijPebbleWins Language.empty 1 ∅ a b := by
  have h2 : (2 : ℕ∞) ≤ (Set.univ : Set (Fin 2)).encard := by
    rw [Set.encard_univ, ENat.card_eq_coe_natCard, Nat.card_fin]
    decide
  have h3 : (2 : ℕ∞) ≤ (Set.univ : Set (Fin 3)).encard := by
    rw [Set.encard_univ, ENat.card_eq_coe_natCard, Nat.card_fin]
    decide
  refine ⟨(show IsGenPebbleBackAndForth (ThresholdQuant 2) Language.empty (fun _ _ _ => True) from
      ⟨fun {S x y} _ => partialIsoOn_empty_one S x y,
        fun _ _ => thresholdTwo_step_true h2 h3⟩).genPebbleWinsForever trivial,
    fun h => ?_⟩
  have hcard := card_eq_of_bijPebbleWins h 0
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
  omega

end CslibFrontierTests.Logics.FirstOrder.FiniteVariable.GenPebbleGame
