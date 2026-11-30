/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.FiniteVariable.Infinitary
public import CslibFrontierTests.CountingPebbleGames
import CslibFrontier.Foundations.Order.AntitoneSwap
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases

/-!
# Tests for Generalized-Quantifier Pebble Games (`GenPebbleGame`)

Exercises `QuantGameStep`, `QuantGameSymm`, `QuantGameTrans`, `QuantGameCompact`, `GenPebbleWins`,
`GenPebbleWinsForever`, and `GenPebbleWinsForever.realize_infinitaryGenFormula_iff` on:

1. A concrete third quantifier kind beyond `ExistentialQuant` and `CountingQuant`: the
   **bounded-threshold counting quantifier** `ThresholdQuant t` (`∃^{≥ m}` for `m ≤ t`), equipped
   with Hella's monotone subset-matching step (`QuantGameStep`, `QuantGameSymm`, `QuantGameTrans`,
   `QuantGameCompact`).
2. Strict 3-level hierarchy on finite sets (`FO^1 ⊊ C^1_2 ⊊ C^1`):
   * `Fin 1` vs `Fin 2` (empty language, `1` pebble): `PebbleWinsForever` holds, while
     `GenPebbleWins (ThresholdQuant 2)` fails in 1 round (`∃^{≥ 2} x₀ ⊤`).
   * `Fin 2` vs `Fin 3` (empty language, `1` pebble): `GenPebbleWinsForever (ThresholdQuant 2)`
     holds (so `Fin 2` and `Fin 3` agree on all `GenFormula (ThresholdQuant 2)` and
     `InfinitaryGenFormula (ThresholdQuant 2)` sentences), while `BijPebbleWins` fails in 1 round.
3. Same-cardinality 2-variable graph witness (`C₆` vs `K_{3,3}` on 6 vertices):
   * `PebbleWinsForever` and `GenPebbleWinsForever (ThresholdQuant 2)` both hold on `C₆` vs
     `K_{3,3}` (every vertex has 1 equal vertex, `≥ 2` neighbors, and `≥ 2` distinct non-neighbors
     in both graphs), so `C₆` and `K_{3,3}` agree on all `FO^2`, `L^2_{∞ω}`, `C^2_2`, and
     `C^2_{2,∞ω}` sentences.
   * `BijPebbleWins` holds at round `1` (both graphs have 6 vertices), yet fails at round `2`
     because the rank-`2` `C^2` sentence `∃ x₀ ∃^{≥ 3} x₁ adj(x₀, x₁)` holds in `K_{3,3}` and fails
     in `C₆`.
-/

@[expose] public section

open FirstOrder Language Structure Cslib.Logic.FO Cslib.Logic.FO.FiniteVariable
open Cslib.Tests.FOPebbleGames Cslib.Tests.CountingPebbleGames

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

instance (t : ℕ) {M N : Type*} : QuantGameSymm (ThresholdQuant t) M N where
  step_symm h m := ⟨(h m).2, (h m).1⟩

instance (t : ℕ) {M N P : Type*} : QuantGameTrans (ThresholdQuant t) M N P where
  step_trans h₁ h₂ hcomp m :=
    ⟨fun A hA =>
      let ⟨B, hB, hAB⟩ := (h₁ m).1 A hA
      let ⟨C, hC, hBC⟩ := (h₂ m).1 B hB
      ⟨C, hC, fun e he =>
        let ⟨d, hd, hde⟩ := hBC e he
        let ⟨c, hc, hcd⟩ := hAB d hd
        ⟨c, hc, hcomp c d e hcd hde⟩⟩,
     fun C hC =>
      let ⟨B, hB, hCB⟩ := (h₂ m).2 C hC
      let ⟨A, hA, hBA⟩ := (h₁ m).2 B hB
      ⟨A, hA, fun c hc =>
        let ⟨d, hd, hcd⟩ := hBA c hc
        let ⟨e, he, hde⟩ := hCB d hd
        ⟨e, he, hcomp c d e hcd hde⟩⟩⟩

instance (t : ℕ) {M N : Type*} [Finite M] [Finite N] :
    QuantGameCompact (ThresholdQuant t) M N where
  step_iInf_of_antitone {R} hanti h m := by
    refine ⟨fun A hA => ?_, fun B hB => ?_⟩
    · obtain ⟨B, hB⟩ := (Finite.forall_exists_iff_exists_forall_of_antitone
        (p := fun (B : Set N) n => (m.val : ℕ∞) ≤ B.encard ∧ ∀ d ∈ B, ∃ c ∈ A, R n c d)
        fun B _ _ hmn ⟨hBm, hAB⟩ =>
          ⟨hBm, fun d hd => let ⟨c, hc, hcd⟩ := hAB d hd; ⟨c, hc, hanti c d hmn hcd⟩⟩).1
        fun n => (h n m).1 A hA
      refine ⟨B, (hB 0).1, fun d hd => ?_⟩
      obtain ⟨c, hc⟩ := (Finite.forall_exists_iff_exists_forall_of_antitone
        (p := fun c n => c ∈ A ∧ R n c d)
        fun c _ _ hmn ⟨hc, hcd⟩ => ⟨hc, hanti c d hmn hcd⟩).1 fun n => (hB n).2 d hd
      exact ⟨c, (hc 0).1, fun n => (hc n).2⟩
    · obtain ⟨A, hA⟩ := (Finite.forall_exists_iff_exists_forall_of_antitone
        (p := fun (A : Set M) n => (m.val : ℕ∞) ≤ A.encard ∧ ∀ c ∈ A, ∃ d ∈ B, R n c d)
        fun A _ _ hmn ⟨hAm, hBA⟩ =>
          ⟨hAm, fun c hc => let ⟨d, hd, hcd⟩ := hBA c hc; ⟨d, hd, hanti c d hmn hcd⟩⟩).1
        fun n => (h n m).2 B hB
      refine ⟨A, (hA 0).1, fun c hc => ?_⟩
      obtain ⟨d, hd⟩ := (Finite.forall_exists_iff_exists_forall_of_antitone
        (p := fun d n => d ∈ B ∧ R n c d)
        fun d _ _ hmn ⟨hd, hcd⟩ => ⟨hd, hanti c d hmn hcd⟩).1 fun n => (hA n).2 c hc
      exact ⟨d, (hd 0).1, fun n => (hd n).2⟩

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
  refine ⟨IsPebbleBackAndForth.pebbleWinsForever (I := fun _ _ _ => True)
      ⟨fun {S x y} _ => partialIsoOn_empty_one S x y,
        fun _ _ => ⟨fun _ => ⟨0, trivial⟩, fun _ => ⟨0, trivial⟩⟩⟩ trivial,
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
`GenPebbleWinsForever (ThresholdQuant 2)` (hence all `C^1_2` and `C^1_{2,∞ω}` sentences agree, and
by `GenPebbleWins.symm` / `genPebbleWinsForever_iff_forall_genPebbleWins` so do all finite rounds),
yet Spoiler wins the `1`-round bijective game. -/
theorem threshold2_holds_bij_fails_fin_two_three (a : Fin 1 → Fin 2) (b : Fin 1 → Fin 3) :
    GenPebbleWinsForever (ThresholdQuant 2) Language.empty ∅ a b ∧
      ¬BijPebbleWins Language.empty 1 ∅ a b := by
  have h2 : (2 : ℕ∞) ≤ (Set.univ : Set (Fin 2)).encard := by
    rw [Set.encard_univ, ENat.card_eq_coe_natCard, Nat.card_fin]
    decide
  have h3 : (2 : ℕ∞) ≤ (Set.univ : Set (Fin 3)).encard := by
    rw [Set.encard_univ, ENat.card_eq_coe_natCard, Nat.card_fin]
    decide
  refine ⟨IsGenPebbleBackAndForth.genPebbleWinsForever (I := fun _ _ _ => True)
      ⟨fun {S x y} _ => partialIsoOn_empty_one S x y, fun _ _ => thresholdTwo_step_true h2 h3⟩
      trivial,
    fun h => ?_⟩
  have hcard := card_eq_of_bijPebbleWins h 0
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
  omega

/-- Consequence via `GenPebbleWinsForever.realize_infinitaryGenFormula_iff`: `Fin 2` and `Fin 3`
satisfy the same closed `InfinitaryGenFormula (ThresholdQuant 2)` formulas. -/
example (a : Fin 1 → Fin 2) (b : Fin 1 → Fin 3)
    (φ : InfinitaryGenFormula.{0, 0, 0} (ThresholdQuant 2) Language.empty 1)
    (hφ : φ.freeVars = ∅) : φ.Realize a ↔ φ.Realize b :=
  (threshold2_holds_bij_fails_fin_two_three a b).1.realize_infinitaryGenFormula_iff
    (by simp [hφ])

/-- Exercises `GenPebbleWins.symm`, `GenPebbleWins.trans`, `genPebbleWins_comp_equiv_iff`, and
`genPebbleWinsForever_iff_forall_genPebbleWins` on `ThresholdQuant 2`. -/
example (a : Fin 1 → Fin 2) (b : Fin 1 → Fin 3) (n : ℕ) :
    GenPebbleWins (ThresholdQuant 2) Language.empty n ∅ b a ∧
      GenPebbleWins (ThresholdQuant 2) Language.empty n ∅ a a := by
  have hfin : ∀ m, GenPebbleWins (ThresholdQuant 2) Language.empty m ∅ a b :=
    genPebbleWinsForever_iff_forall_genPebbleWins.1
      (threshold2_holds_bij_fails_fin_two_three a b).1
  have hsymm := (hfin n).symm
  exact ⟨(genPebbleWins_comp_equiv_iff (Equiv.refl (Fin 1))).2 hsymm, (hfin n).trans hsymm⟩

/-! ### 3. Same-cardinality 2-variable graph separation: `C₆` vs `K_{3,3}` (`FO²`/`C²_2` vs `C²`) -/

/-- The complete bipartite graph `K_{3,3}` on `Bool × Fin 3` (6 vertices, 3-regular). -/
def k33 : SimpleGraph (Bool × Fin 3) where
  Adj x y := x.1 ≠ y.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

instance : DecidableRel k33.Adj := fun x y => inferInstanceAs (Decidable (x.1 ≠ y.1))

private theorem irrefl_k33 (y : Bool × Fin 3) :
    (letI := k33.structure; ¬RelMap adj ![y, y]) :=
  k33.irrefl

private theorem symm_k33 (x y : Bool × Fin 3) :
    (letI := k33.structure; RelMap adj ![x, y] → RelMap adj ![y, x]) :=
  fun h => h.symm

private theorem ext2_c6_k33 :
    ∀ (x : Fin 6) (y : Bool × Fin 3) (c₁ c₂ : Fin 6), c₁ ≠ c₂ →
      ∃ d₁ d₂ : Bool × Fin 3, d₁ ≠ d₂ ∧
        ((c₁ = x ↔ d₁ = y) ∧ ((SimpleGraph.cycleGraph 6).Adj c₁ x ↔ k33.Adj d₁ y)) ∧
        ((c₂ = x ↔ d₂ = y) ∧ ((SimpleGraph.cycleGraph 6).Adj c₂ x ↔ k33.Adj d₂ y)) := by
  decide

private theorem ext2_k33_c6 :
    ∀ (x : Fin 6) (y : Bool × Fin 3) (d₁ d₂ : Bool × Fin 3), d₁ ≠ d₂ →
      ∃ c₁ c₂ : Fin 6, c₁ ≠ c₂ ∧
        ((c₁ = x ↔ d₁ = y) ∧ ((SimpleGraph.cycleGraph 6).Adj c₁ x ↔ k33.Adj d₁ y)) ∧
        ((c₂ = x ↔ d₂ = y) ∧ ((SimpleGraph.cycleGraph 6).Adj c₂ x ↔ k33.Adj d₂ y)) := by
  have h : ∀ (x : Fin 6) (by_ : Bool) (ry : Fin 3) (b₁ : Bool) (r₁ : Fin 3)
      (b₂ : Bool) (r₂ : Fin 3), (b₁, r₁) ≠ (b₂, r₂) →
      ∃ c₁ c₂ : Fin 6, c₁ ≠ c₂ ∧
        ((c₁ = x ↔ (b₁, r₁) = (by_, ry)) ∧
          ((SimpleGraph.cycleGraph 6).Adj c₁ x ↔ k33.Adj (b₁, r₁) (by_, ry))) ∧
        ((c₂ = x ↔ (b₂, r₂) = (by_, ry)) ∧
          ((SimpleGraph.cycleGraph 6).Adj c₂ x ↔ k33.Adj (b₂, r₂) (by_, ry))) := by
    decide
  rintro x ⟨by_, ry⟩ ⟨b₁, r₁⟩ ⟨b₂, r₂⟩ hne
  exact h x by_ ry b₁ r₁ b₂ r₂ hne

private theorem ext1_c6_k33 :
    ∀ (x : Fin 6) (y : Bool × Fin 3) (c : Fin 6),
      ∃ d : Bool × Fin 3,
        (c = x ↔ d = y) ∧ ((SimpleGraph.cycleGraph 6).Adj c x ↔ k33.Adj d y) := by
  decide

private theorem ext1_k33_c6 :
    ∀ (x : Fin 6) (y : Bool × Fin 3) (d : Bool × Fin 3),
      ∃ c : Fin 6,
        (c = x ↔ d = y) ∧ ((SimpleGraph.cycleGraph 6).Adj c x ↔ k33.Adj d y) := by
  decide

private theorem two_le_encard_iff_exists_ne {α : Type*} {A : Set α} :
    (2 : ℕ∞) ≤ A.encard ↔ ∃ x ∈ A, ∃ y ∈ A, x ≠ y := by
  rw [show (2 : ℕ∞) = 1 + 1 from rfl, ENat.add_one_le_iff (by decide : (1 : ℕ∞) ≠ ⊤),
    Set.one_lt_encard_iff]
  exact ⟨fun ⟨a, b, ha, hb, hne⟩ => ⟨a, ha, b, hb, hne⟩,
    fun ⟨a, ha, b, hb, hne⟩ => ⟨a, b, ha, hb, hne⟩⟩

/-- **Duplicator wins the infinite `ThresholdQuant 2` (and hence `FO^2` / `L^2_{∞ω}`) 2-pebble
game between `C₆` and `K_{3,3}`.** Both graphs have 6 vertices, and relative to any single vertex
each graph has 1 equal vertex, `≥ 2` neighbors, and `≥ 2` distinct non-neighbors. -/
theorem threshold2WinsForever_c6_k33 (a : Fin 2 → Fin 6) (b : Fin 2 → Bool × Fin 3) :
    letI := k33.structure
    GenPebbleWinsForever (ThresholdQuant 2) Language.graph ∅ a b := by
  let _ := k33.structure
  refine IsGenPebbleBackAndForth.genPebbleWinsForever
    (I := fun S a b => PartialIsoOn Language.graph S a b)
    ⟨id, fun {S a b} h i m => ?_⟩ (partialIsoOn_empty a b)
  fin_cases m
  · exact ⟨fun _ _ => ⟨∅, by simp, fun _ hd => False.elim hd⟩,
      fun _ _ => ⟨∅, by simp, fun _ hc => False.elim hc⟩⟩
  · refine ⟨fun A hA => ?_, fun B hB => ?_⟩
    · obtain ⟨c, hc⟩ := Set.one_le_encard_iff_nonempty.1 (by simpa using hA)
      obtain ⟨d, hdeq, hdadj⟩ := ext1_c6_k33 (a (i + 1)) (b (i + 1)) c
      refine ⟨{d}, by simp, fun d' hd' => ⟨c, hc, ?_⟩⟩
      rw [Set.mem_singleton_iff.1 hd']
      exact partialIsoOn_update_graph irrefl_fin irrefl_k33 symm_fin symm_k33 h i c d hdeq hdadj
    · obtain ⟨d, hd⟩ := Set.one_le_encard_iff_nonempty.1 (by simpa using hB)
      obtain ⟨c, hceq, hcadj⟩ := ext1_k33_c6 (a (i + 1)) (b (i + 1)) d
      refine ⟨{c}, by simp, fun c' hc' => ⟨d, hd, ?_⟩⟩
      rw [Set.mem_singleton_iff.1 hc']
      exact partialIsoOn_update_graph irrefl_fin irrefl_k33 symm_fin symm_k33 h i c d hceq hcadj
  · refine ⟨fun A hA => ?_, fun B hB => ?_⟩
    · obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := two_le_encard_iff_exists_ne.1 (by simpa using hA)
      obtain ⟨d₁, d₂, hdne, ⟨heq₁, hadj₁⟩, ⟨heq₂, hadj₂⟩⟩ :=
        ext2_c6_k33 (a (i + 1)) (b (i + 1)) c₁ c₂ hne
      refine ⟨{d₁, d₂}, by rw [Set.encard_pair hdne]; simp, fun d hd => ?_⟩
      rcases Set.mem_insert_iff.1 hd with hd₁ | hd₂
      · rw [hd₁]
        exact ⟨c₁, hc₁, partialIsoOn_update_graph irrefl_fin irrefl_k33 symm_fin symm_k33
          h i c₁ d₁ heq₁ hadj₁⟩
      · rw [Set.mem_singleton_iff.1 hd₂]
        exact ⟨c₂, hc₂, partialIsoOn_update_graph irrefl_fin irrefl_k33 symm_fin symm_k33
          h i c₂ d₂ heq₂ hadj₂⟩
    · obtain ⟨d₁, hd₁, d₂, hd₂, hne⟩ := two_le_encard_iff_exists_ne.1 (by simpa using hB)
      obtain ⟨c₁, c₂, hcne, ⟨heq₁, hadj₁⟩, ⟨heq₂, hadj₂⟩⟩ :=
        ext2_k33_c6 (a (i + 1)) (b (i + 1)) d₁ d₂ hne
      refine ⟨{c₁, c₂}, by rw [Set.encard_pair hcne]; simp, fun c hc => ?_⟩
      rcases Set.mem_insert_iff.1 hc with hc₁ | hc₂
      · rw [hc₁]
        exact ⟨d₁, hd₁, partialIsoOn_update_graph irrefl_fin irrefl_k33 symm_fin symm_k33
          h i c₁ d₁ heq₁ hadj₁⟩
      · rw [Set.mem_singleton_iff.1 hc₂]
        exact ⟨d₂, hd₂, partialIsoOn_update_graph irrefl_fin irrefl_k33 symm_fin symm_k33
          h i c₂ d₂ heq₂ hadj₂⟩

/-- Therefore `C₆` and `K_{3,3}` win the infinite `FO^2` pebble game (via `of_step_imp`) and agree
on all closed `FO^2` and `L^2_{∞ω}` formulas. -/
theorem pebbleWinsForever_c6_k33 (a : Fin 2 → Fin 6) (b : Fin 2 → Bool × Fin 3) :
    letI := k33.structure
    PebbleWinsForever Language.graph ∅ a b := by
  let _ := k33.structure
  exact GenPebbleWinsForever.of_step_imp (threshold2WinsForever_c6_k33 a b)
    (step_existential_of_threshold 1)

/-- The closed `C^2` sentence of quantifier rank `2` asserting that some vertex has degree at least
`3`: `∃ x₀ ∃^{≥ 3} x₁ adj(x₀, x₁)`. -/
def hasDegAtLeast3 : CountingFormula Language.graph 2 :=
  .ex 0 (CountingFormula.atLeast 3 1 (.rel adj ![0, 1]))

theorem realize_hasDegAtLeast3 {V : Type*} (G : SimpleGraph V) [Finite V] (a : Fin 2 → V) :
    (letI := G.structure; hasDegAtLeast3.Realize a) ↔
      ∃ v : V, 3 ≤ {w : V | G.Adj v w}.ncard := by
  let _ := G.structure
  simp only [hasDegAtLeast3, GenFormula.realize_ex, CountingFormula.realize_atLeast_iff_ncard,
    GenFormula.realize_rel]
  refine exists_congr fun v => ?_
  have hset : {w : V | RelMap adj (Function.update (Function.update a 0 v) 1 w ∘ ![0, 1])} =
      {w : V | G.Adj v w} :=
    Set.ext fun w => by
      change G.Adj (Function.update (Function.update a 0 v) 1 w 0)
        (Function.update (Function.update a 0 v) 1 w 1) ↔ G.Adj v w
      simp [Function.update_of_ne]
  rw [hset]

/-- **`C₆` vs `K_{3,3}` separates `FO^2` (and `C^2_2`) from `C^2` on equal-size graphs:**
Duplicator wins the 1-round bijective 2-pebble game (both graphs have 6 vertices), yet Spoiler
wins the 2-round bijective 2-pebble game via `hasDegAtLeast3`. -/
theorem bij1_holds_bij2_fails_c6_k33 (a : Fin 2 → Fin 6) (b : Fin 2 → Bool × Fin 3) :
    letI := k33.structure
    BijPebbleWins Language.graph 1 ∅ a b ∧ ¬BijPebbleWins Language.graph 2 ∅ a b := by
  let _ := k33.structure
  constructor
  · refine bijPebbleWins_succ.2 ⟨partialIsoOn_empty a b, fun i => ?_⟩
    refine ⟨Fintype.equivOfCardEq (by decide), fun c => bijPebbleWins_zero.2 ?_⟩
    refine partialIsoOn_graph_iff.2 fun p hp q hq => ?_
    rw [Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at hp hq
    subst hp hq
    simp only [Function.update_self]
    exact ⟨trivial, iff_of_false (irrefl_fin _) (irrefl_k33 _)⟩
  · intro h
    have hrank : hasDegAtLeast3.quantifierRank ≤ 2 := by
      simp [hasDegAtLeast3]
    have hfree_eq : hasDegAtLeast3.freeVars = ∅ := by
      simp only [hasDegAtLeast3, GenFormula.freeVars_ex, CountingFormula.freeVars_atLeast,
        GenFormula.freeVars_rel]
      decide
    have hiff := h.realize_iff hrank (by simp [hfree_eq])
    have hk33 : hasDegAtLeast3.Realize b := by
      rw [realize_hasDegAtLeast3 k33 b]
      refine ⟨(false, 0), ?_⟩
      have hcard : {w : Bool × Fin 3 | k33.Adj (false, 0) w}.ncard =
          (Finset.univ.filter fun w : Bool × Fin 3 => k33.Adj (false, 0) w).card := by
        rw [← Set.ncard_coe_finset]
        congr 1
        ext w
        simp
      rw [hcard]
      decide
    have hc6 : ¬hasDegAtLeast3.Realize a := by
      rw [realize_hasDegAtLeast3 (SimpleGraph.cycleGraph 6) a]
      rintro ⟨v, hv⟩
      have hcard : {w : Fin 6 | (SimpleGraph.cycleGraph 6).Adj v w}.ncard =
          (Finset.univ.filter fun w : Fin 6 => (SimpleGraph.cycleGraph 6).Adj v w).card := by
        rw [← Set.ncard_coe_finset]
        congr 1
        ext w
        simp
      rw [hcard] at hv
      revert v hv
      decide
    exact hc6 (hiff.2 hk33)

end CslibFrontierTests.Logics.FirstOrder.FiniteVariable.GenPebbleGame
