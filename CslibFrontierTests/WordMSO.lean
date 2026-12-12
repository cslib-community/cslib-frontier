/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (tests)

import CslibFrontier.Logics.SecondOrder.WordMSO.Composition
import CslibFrontier.Logics.SecondOrder.WordMSO.Separation
import Mathlib.Computability.MyhillNerode

/-! Concrete tests for `WordMSO`, Mathlib `WordFO`, Büchi–Elgot–Trakhtenbrot, empty-alphabet
sharpness of `FO[<] ⊊ MSO`, and Ehrenfeucht–Fraïssé game composition on words. -/

namespace CslibFrontierTests.WordMSO

section Separation

open Cslib.Logic.WordMSO Cslib.Logic.WordMSO.Formula

private def trueBeforeFalse : Sentence Bool :=
  ex (ex (and (lt (Fin.castSucc (Fin.last 0)) (Fin.last 1))
    (and (letter true (Fin.castSucc (Fin.last 0))) (letter false (Fin.last 1)))))

private theorem mem_trueBeforeFalse (w : List Bool) :
    w ∈ trueBeforeFalse.language ↔ ∃ i j : Fin w.length, i < j ∧ w[i] = true ∧ w[j] = false := by
  change trueBeforeFalse.Realize (fun i : Fin w.length => w[i]) Fin.elim0 Fin.elim0 ↔ _
  simp only [trueBeforeFalse, realize_ex, realize_and, realize_lt, realize_letter, Fin.snoc_last,
    Fin.snoc_castSucc]

private def parity : DFA Bool Bool := ⟨fun s a => xor s a, false, {false}⟩

example : [true, false] ∈ trueBeforeFalse.language ∧
    [false, true] ∉ trueBeforeFalse.language ∧ [] ∉ trueBeforeFalse.language ∧
    FODefinable trueBeforeFalse.language ∧
    [(), ()] ∈ (evenSentence : Sentence Unit).language ∧
    [()] ∉ (evenSentence : Sentence Unit).language ∧
    [] ∈ (evenSentence : Sentence Unit).language ∧
    ¬ (evenSentence : Sentence Unit).IsFO ∧
    [true, true] ∈ (dfaSentence parity).language ∧
    [true, false] ∉ (dfaSentence parity).language :=
  ⟨(mem_trueBeforeFalse _).2 ⟨0, 1, by decide, rfl, rfl⟩,
    by rw [mem_trueBeforeFalse]; decide, by rw [mem_trueBeforeFalse]; decide,
    ⟨trueBeforeFalse, by simp [trueBeforeFalse], rfl⟩,
    by rw [evenSentence_language]; exact ⟨1, rfl⟩,
    by rw [evenSentence_language]; exact Nat.not_even_one,
    by rw [evenSentence_language]; exact ⟨0, rfl⟩,
    not_isFO_exSet _,
    by rw [dfaSentence_language, DFA.mem_accepts]; rfl,
    by rw [dfaSentence_language, DFA.mem_accepts]; change parity.eval [true, false] ≠ false; decide⟩

example : Language.IsRegular {w : List ℕ | 0 ∈ w} := by
  refine Definable.isRegular ⟨ex (letter 0 (Fin.last 0)), ?_⟩
  ext w
  change (∃ i : Fin w.length, w[i] = 0) ↔ 0 ∈ w
  rw [List.mem_iff_getElem]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, i.isLt, hi⟩, fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩⟩

example (φ : Formula Bool 1 0) :
    [⟨true, fun _ => true, fun _ => true⟩] ∈
      (mem (Fin.last 0) (Fin.last 0) : Formula Bool 1 1).extLanguage ∧
    [⟨true, fun _ => true, Fin.elim0⟩, ⟨true, fun _ => true, Fin.elim0⟩] ∉ φ.extLanguage := by
  refine ⟨mem_extLanguage.2 ⟨fun _ => 0, fun i _ => by
      rw [Fin.fin_one_eq_zero i]; exact ⟨fun _ => rfl, fun _ => rfl⟩, rfl⟩, ?_⟩
  rintro ⟨v, hv, -⟩
  have h0 := (hv ⟨0, by decide⟩ 0).1 rfl
  have h1 := (hv ⟨1, by decide⟩ 0).1 rfl
  exact absurd (h0.symm.trans h1) (by decide)

open FirstOrder Language in
example :
    let someTrue : (wordLanguage Bool).Sentence :=
      ((wordLanguage.letterSymb true).boundedFormula₁ (Term.var (Sum.inr 0))).ex
    [false, true] ∈ WordFO.language someTrue ∧ [false, false] ∉ WordFO.language someTrue ∧
    FODefinable {w : List Empty | Even w.length} := by
  intro someTrue
  have hmem (w : List Bool) :
      w ∈ WordFO.language someTrue ↔ ∃ i : Fin w.length, w[i] = true := by
    let := wordStructure w
    change BoundedFormula.Realize someTrue (default : Empty → Fin w.length) default ↔ _
    simp only [someTrue, BoundedFormula.realize_ex, BoundedFormula.realize_rel₁, Term.realize_var,
      Sum.elim_inr, wordStructure.relMap_letterSymb, Matrix.cons_val_fin_one, Fin.snoc_zero]
  refine ⟨(hmem _).2 ⟨1, rfl⟩, by rw [hmem]; decide, ⟨top, by simp, Set.ext fun w => ?_⟩⟩
  match w with
  | [] => exact iff_of_true realize_top ⟨0, rfl⟩

end Separation

section Composition

open Cslib.Logic.WordMSO

private theorem wordDuplicatorWins_zero (u v : List Bool) :
    WordDuplicatorWins 0 u v Fin.elim0 Fin.elim0 := by
  rw [WordDuplicatorWins.zero_iff, wordStructure.partialIso_iff]
  exact ⟨fun i => i.elim0, fun i => i.elim0⟩

private theorem b_equiv₁_bb : WordDuplicatorWins 1 [true] [true, true] Fin.elim0 Fin.elim0 := by
  have hb : ∀ (w : List Bool), (∀ a ∈ w, a = true) → ∀ x : Fin w.length, w[x] = true :=
    fun w hw x => hw _ (List.getElem_mem _)
  have key : ∀ (c : Fin [true].length) (d : Fin [true, true].length),
      WordDuplicatorWins 0 [true] [true, true]
        (Fin.snoc Fin.elim0 c : Fin 1 → Fin [true].length)
        (Fin.snoc Fin.elim0 d : Fin 1 → Fin [true, true].length) := fun c d => by
    rw [WordDuplicatorWins.zero_iff, wordStructure.partialIso_iff]
    refine ⟨fun i j => ?_, fun _ =>
      (hb [true] (by simp) _).trans (hb [true, true] (by simp) _).symm⟩
    obtain rfl : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
    exact iff_of_false (lt_irrefl _) (lt_irrefl _)
  exact WordDuplicatorWins.succ_iff.2 ⟨(wordDuplicatorWins_zero _ _).partialIso,
    fun c => ⟨0, key c 0⟩, fun d => ⟨0, key 0 d⟩⟩

example : ¬ WordDuplicatorWins 1 ([] : List Bool) [true] Fin.elim0 Fin.elim0 ∧
    ¬ WordDuplicatorWins 2 [true] [true, true] Fin.elim0 Fin.elim0 ∧
    WordDuplicatorWins 1 [true, false] [true, true, false] Fin.elim0 Fin.elim0 ∧
    WordDuplicatorWins 1 ([true] ++ false :: [true]) ([true, true] ++ false :: [true, true])
      ![⟨1, by decide⟩] ![⟨2, by decide⟩] := by
  refine ⟨fun h => by obtain ⟨c, -⟩ := h.back 0; exact c.elim0, ?_,
    b_equiv₁_bb.append_elim0 (WordDuplicatorWins.refl 1 [false] Fin.elim0),
    WordDuplicatorWins.append_cons false b_equiv₁_bb b_equiv₁_bb⟩
  intro h
  obtain ⟨c₀, h₁⟩ := h.back 0
  obtain ⟨c₁, h₂⟩ := h₁.back 1
  have hp := (wordStructure.partialIso_iff.1 h₂.partialIso).1 (Fin.castSucc (Fin.last 0))
    (Fin.last 1)
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hp
  obtain rfl : c₀ = c₁ := Fin.ext (by
    have := c₀.isLt; have := c₁.isLt; simp only [List.length_singleton] at *; omega)
  exact lt_irrefl _ (hp.2 (by decide))

example (φ : (Cslib.Logic.WordMSO.wordLanguage Bool).Sentence) :
    (WordFO.language φ).IsRegular := by
  let c := wordCon Bool (Cslib.Logic.FO.quantifierRank φ)
  let g : c.Quotient → Language Bool :=
    Quotient.lift (fun x : FreeMonoid Bool => (WordFO.language φ).leftQuotient x.toList)
      fun x x' h => by
        ext y
        exact mem_language_iff_of_wordCon (c.mul (show c x x' from h) (c.refl (.ofList y))) le_rfl
  refine Language.isRegular_iff_finite_range_leftQuotient.2 ((Set.finite_range g).subset ?_)
  rintro _ ⟨x, rfl⟩
  exact ⟨Quotient.mk _ (FreeMonoid.ofList x), rfl⟩

end Composition

end CslibFrontierTests.WordMSO
