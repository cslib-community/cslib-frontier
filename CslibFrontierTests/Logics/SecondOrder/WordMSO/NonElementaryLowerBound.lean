/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Logics.SecondOrder.WordMSO.NonElementaryLowerBound

/-!
# Smoke Tests for Non-Elementary Lower Bounds

Concrete witnesses for `Nat.twoTower`, counter encodings `encWord`, fooling pairs `counterLeft`
and `counterRight`, AST sizes and membership semantics of `sfCounterExpr` and
`foCounterSentence`, concrete fooling-set automata lower bounds, and an explicit elementary-bounded
function beaten at small tower height.
-/

public section

namespace CslibFrontierTests.Logics.SecondOrder.WordMSO.NonElementaryLowerBound

open Cslib Cslib.Automata Cslib.Language Cslib.Logic.WordMSO

/-! ### Tower sizes and `CounterSym` -/

example : Nat.twoTower 1 = 2 := by decide
example : Nat.twoTower 2 = 4 := by decide
example : Nat.twoTower 3 = 16 := by decide

example : Fintype.card CounterSym = 5 := by decide
example : counterSymEquivFin .hash = 4 := rfl
example : bitSym false = .bit0 := rfl
example : bitSym true = .bit1 := rfl
example : bitSym true ≠ .mark := bitSym_ne_mark true
example : bitSym false ≠ .bar := bitSym_ne_bar false
example : bitSym true ≠ .hash := bitSym_ne_hash true
example {b₁ b₂ : Bool} (h : bitSym b₁ = bitSym b₂) : b₁ = b₂ := bitSym_inj h

/-! ### Concrete counter words for `k = 0, 1, 2` -/

example : encWord 0 ⟨0, by decide⟩ = [.bit0] := by decide
example : encWord 0 ⟨1, by decide⟩ = [.bit1] := by decide
example : counterLeft 0 ⟨1, by decide⟩ = [.hash, .bit1, .hash] := by decide
example : counterRight 0 ⟨1, by decide⟩ = [.bit1, .hash] := by decide

example : encWord 1 ⟨2, by decide⟩ =
    [.bar, .mark, .bit0, .bit0, .bar, .mark, .bit1, .bit1] := by
  decide
example : (counterLeft 1 ⟨2, by decide⟩ ++ counterRight 1 ⟨3, by decide⟩).length = 19 := by
  decide

example : (encWord 2 ⟨5, by decide⟩).length = 48 := by decide
example : (counterLeft 2 ⟨5, by decide⟩ ++ counterRight 2 ⟨5, by decide⟩).length = 99 := by
  decide

/-! ### Concrete fooling-set bounds on small parity automata -/

private def parityStep (s b : Bool) : Bool := xor s b

private def parityDFA : DA.FinAcc Bool Bool where
  tr := parityStep
  start := false
  accept := {s | s = false}

private def parityMathlibDFA : DFA Bool Bool where
  step := parityStep
  start := false
  accept := {s | s = false}

private def parityEpsNA : εNA.FinAcc Bool Bool where
  Tr s o s' := o.elim False (fun b => s' = parityStep s b)
  start := {false}
  accept := {s | s = false}

private theorem mem_parityDFA (w : List Bool) :
    w ∈ Acceptor.language parityDFA ↔ Even (w.count true) := by
  change parityDFA.mtr false w = false ↔ Even (w.count true)
  induction w using List.reverseRecOn with
  | nil => exact iff_of_true rfl ⟨0, rfl⟩
  | append_singleton w a ih =>
    cases a
    · rw [FLTS.mtr_concat_eq, List.count_append,
        show ([false] : List Bool).count true = 0 from rfl, add_zero]
      change parityStep (parityDFA.mtr false w) false = false ↔ Even (w.count true)
      simpa [parityStep] using ih
    · rw [FLTS.mtr_concat_eq, List.count_append,
        show ([true] : List Bool).count true = 1 from rfl, Nat.even_add_one, ← ih]
      change xor (parityDFA.mtr false w) true = false ↔ parityDFA.mtr false w ≠ false
      cases parityDFA.mtr false w <;> decide

private theorem parityEpsNA_mtr :
    ∀ {s t : Bool} {μs : List (Option Bool)},
      parityEpsNA.MTr s μs t → t = parityDFA.mtr s μs.reduceOption
  | _, _, _, .refl => rfl
  | _, _, _, .stepL (μ := none) htr _ => False.elim htr
  | _, _, _, .stepL (μ := some c) htr hrest => by
    subst htr
    simpa [List.reduceOption, parityDFA, FLTS.mtr] using parityEpsNA_mtr hrest

private theorem parityEpsNA_mtr_of (s : Bool) (w : List Bool) :
    parityEpsNA.MTr s (w.map some) (parityDFA.mtr s w) := by
  induction w generalizing s with
  | nil => exact LTS.MTr.refl
  | cons a w ih =>
    exact LTS.MTr.stepL (s2 := parityStep s a) rfl (ih (parityStep s a))

private theorem reduceOption_map_some (w : List Bool) : (w.map some).reduceOption = w := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (a :: ·) ih

private theorem mem_parityEpsNA (w : List Bool) :
    w ∈ Acceptor.language parityEpsNA ↔ w ∈ Acceptor.language parityDFA := by
  rw [εNA.FinAcc.mem_language_iff]
  constructor
  · rintro ⟨s, hs, t, ht, μs, rfl, htr⟩
    obtain rfl : s = false := hs
    rw [parityEpsNA_mtr htr] at ht
    exact ht
  · intro hw
    exact ⟨false, rfl, parityDFA.mtr false w, hw, w.map some,
      reduceOption_map_some w, parityEpsNA_mtr_of false w⟩

example : Fintype.card (Fin 2) ≤ Fintype.card Bool :=
  DA.FinAcc.card_le_of_foolingSet parityDFA
    (fun i : Fin 2 => if i = 0 then [] else [true])
    (fun i : Fin 2 => if i = 0 then [] else [true])
    (fun i => by fin_cases i <;> rw [mem_parityDFA] <;> simp)
    (fun i j hij => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact .inl fun hm => by rw [mem_parityDFA] at hm; simp at hm
      · exact .inl fun hm => by rw [mem_parityDFA] at hm; simp at hm
      · exact absurd rfl hij)

example : Fintype.card (Fin 2) ≤ Fintype.card Bool :=
  NA.FinAcc.card_le_of_foolingSet parityDFA.toNAFinAcc
    (fun i : Fin 2 => if i = 0 then [] else [true])
    (fun i : Fin 2 => if i = 0 then [] else [true])
    (fun i => by
      rw [DA.FinAcc.toNAFinAcc_language_eq, mem_parityDFA]
      fin_cases i <;> simp)
    (fun i j hij => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact .inl fun hm => by
          rw [DA.FinAcc.toNAFinAcc_language_eq, mem_parityDFA] at hm
          simp at hm
      · exact .inl fun hm => by
          rw [DA.FinAcc.toNAFinAcc_language_eq, mem_parityDFA] at hm
          simp at hm
      · exact absurd rfl hij)

example : Fintype.card (Fin 2) ≤ Fintype.card Bool :=
  εNA.FinAcc.card_le_of_foolingSet parityEpsNA
    (fun i : Fin 2 => if i = 0 then [] else [true])
    (fun i : Fin 2 => if i = 0 then [] else [true])
    (fun i => by
      rw [mem_parityEpsNA, mem_parityDFA]
      fin_cases i <;> simp)
    (fun i j hij => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact .inl fun hm => by
          rw [mem_parityEpsNA, mem_parityDFA] at hm
          simp at hm
      · exact .inl fun hm => by
          rw [mem_parityEpsNA, mem_parityDFA] at hm
          simp at hm
      · exact absurd rfl hij)

example : Fintype.card (Fin 2) ≤ Fintype.card Bool :=
  dfa_card_le_of_foolingSet parityMathlibDFA
    (fun i : Fin 2 => if i = 0 then [] else [true])
    (fun i : Fin 2 => if i = 0 then [] else [true])
    (fun i => by
      have h : (if i = 0 then [] else [true]) ++ (if i = 0 then [] else [true]) ∈
          Acceptor.language parityDFA := by
        fin_cases i <;> rw [mem_parityDFA] <;> simp
      exact h)
    (fun i j hij => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact .inl fun hm => by
          have hm' : ([] ++ [true]) ∈ Acceptor.language parityDFA := hm
          rw [mem_parityDFA] at hm'
          simp at hm'
      · exact .inl fun hm => by
          have hm' : ([true] ++ []) ∈ Acceptor.language parityDFA := hm
          rw [mem_parityDFA] at hm'
          simp at hm'
      · exact absurd rfl hij)

/-! ### Star-free and `FO[<]` counter families for `k = 0, 1, 2` -/

example : (sfCounterExpr 0).size ≤ 255 := sfCounterExpr_size_le 0
example : (sfCounterExpr 1).size ≤ 1020 := sfCounterExpr_size_le 1
example : (sfCounterExpr 2).size ≤ 2295 := sfCounterExpr_size_le 2

example : (foCounterSentence 0).size ≤ 550 := foCounterSentence_size_le 0
example : (foCounterSentence 1).size ≤ 1600 := foCounterSentence_size_le 1
example : (foCounterSentence 2).size ≤ 3350 := foCounterSentence_size_le 2

example : (foCounterSentence 0).IsFO := isFO_foCounterSentence 0
example : (foCounterSentence 1).IsFO := isFO_foCounterSentence 1
example : (foCounterSentence 2).IsFO := isFO_foCounterSentence 2

example : counterLeft 0 ⟨1, by decide⟩ ++ counterRight 0 ⟨1, by decide⟩ ∈
    (sfCounterExpr 0).matches' :=
  (mem_sfCounterExpr_iff 0 ⟨1, by decide⟩ ⟨1, by decide⟩).2 rfl
example : counterLeft 0 ⟨0, by decide⟩ ++ counterRight 0 ⟨1, by decide⟩ ∉
    (sfCounterExpr 0).matches' := fun h => by
  have heq := (mem_sfCounterExpr_iff 0 ⟨0, by decide⟩ ⟨1, by decide⟩).1 h
  revert heq; decide

example : counterLeft 1 ⟨2, by decide⟩ ++ counterRight 1 ⟨2, by decide⟩ ∈
    (sfCounterExpr 1).matches' :=
  (mem_sfCounterExpr_iff 1 ⟨2, by decide⟩ ⟨2, by decide⟩).2 rfl
example : counterLeft 1 ⟨2, by decide⟩ ++ counterRight 1 ⟨3, by decide⟩ ∉
    (sfCounterExpr 1).matches' := fun h => by
  have heq := (mem_sfCounterExpr_iff 1 ⟨2, by decide⟩ ⟨3, by decide⟩).1 h
  revert heq; decide

example : counterLeft 2 ⟨5, by decide⟩ ++ counterRight 2 ⟨5, by decide⟩ ∈
    (sfCounterExpr 2).matches' :=
  (mem_sfCounterExpr_iff 2 ⟨5, by decide⟩ ⟨5, by decide⟩).2 rfl
example : counterLeft 2 ⟨5, by decide⟩ ++ counterRight 2 ⟨11, by decide⟩ ∉
    (sfCounterExpr 2).matches' := fun h => by
  have heq := (mem_sfCounterExpr_iff 2 ⟨5, by decide⟩ ⟨11, by decide⟩).1 h
  revert heq; decide

example : counterLeft 0 ⟨1, by decide⟩ ++ counterRight 0 ⟨1, by decide⟩ ∈
    (foCounterSentence 0).language :=
  (mem_foCounterSentence_iff 0 ⟨1, by decide⟩ ⟨1, by decide⟩).2 rfl
example : counterLeft 0 ⟨0, by decide⟩ ++ counterRight 0 ⟨1, by decide⟩ ∉
    (foCounterSentence 0).language := fun h => by
  have heq := (mem_foCounterSentence_iff 0 ⟨0, by decide⟩ ⟨1, by decide⟩).1 h
  revert heq; decide

example : counterLeft 1 ⟨2, by decide⟩ ++ counterRight 1 ⟨2, by decide⟩ ∈
    (foCounterSentence 1).language :=
  (mem_foCounterSentence_iff 1 ⟨2, by decide⟩ ⟨2, by decide⟩).2 rfl
example : counterLeft 1 ⟨2, by decide⟩ ++ counterRight 1 ⟨3, by decide⟩ ∉
    (foCounterSentence 1).language := fun h => by
  have heq := (mem_foCounterSentence_iff 1 ⟨2, by decide⟩ ⟨3, by decide⟩).1 h
  revert heq; decide

example : counterLeft 2 ⟨5, by decide⟩ ++ counterRight 2 ⟨5, by decide⟩ ∈
    WordFO.language (foCounterSentence 2).toWordFO := by
  rw [wordFO_foCounter_language]
  exact (mem_foCounterSentence_iff 2 ⟨5, by decide⟩ ⟨5, by decide⟩).2 rfl
example : counterLeft 2 ⟨5, by decide⟩ ++ counterRight 2 ⟨11, by decide⟩ ∉
    WordFO.language (foCounterSentence 2).toWordFO := fun h => by
  rw [wordFO_foCounter_language] at h
  have heq := (mem_foCounterSentence_iff 2 ⟨5, by decide⟩ ⟨11, by decide⟩).1 h
  revert heq; decide

example : FODefinable (foCounterSentence 2).language := foDefinable_foCounter 2

example {Q : Type*} [Fintype Q] (dfa : DA.FinAcc Q CounterSym)
    (hdfa : Acceptor.language dfa = (sfCounterExpr 2).matches') : 16 ≤ Fintype.card Q := by
  rw [show (16 : ℕ) = Nat.twoTower 3 by decide]
  exact sfCounterExpr_dfa_card_ge dfa hdfa

example {Q : Type*} [Fintype Q] (dfa : DA.FinAcc Q CounterSym)
    (hdfa : Acceptor.language dfa = (foCounterSentence 2).language) : 16 ≤ Fintype.card Q := by
  rw [show (16 : ℕ) = Nat.twoTower 3 by decide]
  exact foCounterSentence_dfa_card_ge dfa hdfa

/-! ### Elementary-function counterexamples -/

private theorem isElementaryBounded_pow2 : IsElementaryBounded (fun n => 2 ^ n) :=
  ⟨1, 1, 1, fun n => by
    simpa only [Function.iterate_one, one_mul, pow_one] using
      Nat.pow_le_pow_right Nat.two_pos (Nat.le_succ n)⟩

/-- Concrete elementary bound `2 ^ n` is beaten by the `FO[<]` counter family. -/
theorem foCounter_beats_pow2 : ∃ k : ℕ, (foCounterSentence k).IsFO ∧
    (∃ (Q₀ : Type) (_ : Fintype Q₀) (d : DA.FinAcc Q₀ CounterSym),
      Acceptor.language d = (foCounterSentence k).language) ∧
    ∀ (Q : Type*) [Fintype Q] (na : NA.FinAcc Q CounterSym),
      Acceptor.language na = (foCounterSentence k).language →
        2 ^ (foCounterSentence k).size < Fintype.card Q :=
  not_isElementaryBounded_foCounter isElementaryBounded_pow2

/-- Concrete elementary bound `2 ^ n` is beaten by the star-free counter family. -/
theorem sfCounter_beats_pow2 : ∃ k : ℕ,
    (∃ (Q₀ : Type) (_ : Fintype Q₀) (d : DA.FinAcc Q₀ CounterSym),
      Acceptor.language d = (sfCounterExpr k).matches') ∧
    ∀ (Q : Type*) [Fintype Q] (na : NA.FinAcc Q CounterSym),
      Acceptor.language na = (sfCounterExpr k).matches' →
        2 ^ (sfCounterExpr k).size < Fintype.card Q :=
  not_isElementaryBounded_sfCounter isElementaryBounded_pow2

end CslibFrontierTests.Logics.SecondOrder.WordMSO.NonElementaryLowerBound
