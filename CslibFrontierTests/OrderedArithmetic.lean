/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.FirstOrder.Ordered.Addition
import CslibFrontier.Logics.FirstOrder.Ordered.BitArithmetic
import CslibFrontier.Logics.FirstOrder.Ordered.BitSum
import CslibFrontier.Logics.FirstOrder.Ordered.BitSum.Encoding
import CslibFrontier.Logics.FirstOrder.Ordered.Multiplication
import CslibFrontier.Logics.FirstOrder.Ordered.Packing
import CslibFrontier.Logics.FirstOrder.Ordered.Radix.Arithmetic
import CslibFrontier.Logics.FirstOrder.Ordered.Radix.Bit
import CslibFrontier.Logics.FirstOrder.Ordered.Successor
import CslibFrontier.Logics.FirstOrder.Ordered.TupleBit
import CslibFrontier.Logics.FirstOrder.Ordered.TupleInterpretation
import CslibFrontier.Logics.FirstOrder.Ordered.TupleSuccessor
import CslibFrontier.Tactic.FirstOrder

/-! # Ordered arithmetic, successor, and tuple boundary tests -/

set_option linter.privateModule false

namespace CslibFrontierTests.OrderedArithmetic

open FirstOrder Language Structure Cslib.Logic.FO.Ordered

private abbrev L : Language := Language.empty

private instance {n : ℕ} : L.Structure (Fin n) := Language.emptyStructure
private instance : Fact (2 ≤ 2) := ⟨by decide⟩
private instance : Fact (2 ≤ 3) := ⟨by decide⟩
private instance : Fact (2 ≤ 5) := ⟨by decide⟩
private instance : Fact (2 ≤ 8) := ⟨by decide⟩
private instance : Fact (2 ≤ 9) := ⟨by decide⟩
private instance : Fact (2 ≤ 64) := ⟨by decide⟩
private instance : Fact (2 ≤ 256) := ⟨by decide⟩
private instance : Fact (2 ≤ 257) := ⟨by decide⟩
private instance : Fact (2 ≤ 512) := ⟨by decide⟩
private instance : Fact (2 ≤ 513) := ⟨by decide⟩
private instance : Fact (2 ≤ 1000) := ⟨by decide⟩
private instance : Fact (2 ≤ 262145) := ⟨by decide⟩

/-! ### Addition -/

/-- Exact addition and overflow rejection across `Fin 2`, `Fin 3`, `Fin 5`, and `Fin 9`. -/
example (z₂ : Fin 2) (z₃ : Fin 3) (z₅ : Fin 5) :
    (addition L).Realize (![0, 1, 1] : Fin 3 → Fin 2) ∧
    ¬(addition L).Realize ![1, 1, z₂] ∧
    (addition L).Realize (![1, 1, 2] : Fin 3 → Fin 3) ∧
    ¬(addition L).Realize ![2, 2, z₃] ∧
    (addition L).Realize (![3, 1, 4] : Fin 3 → Fin 5) ∧
    ¬(addition L).Realize ![4, 1, z₅] ∧
    (addition L).Realize (![7, 1, 8] : Fin 3 → Fin 9) ∧
    (addition L).Realize (![1, 1, 2] : Fin 3 → Fin 9) ∧
    ¬(addition L).Realize (![1, 1, 6] : Fin 3 → Fin 9) ∧
    (addition L).Realize (![0, 0, 0] : Fin 3 → Fin 3) :=
  ⟨by rw [realize_addition]; decide,
    not_realize_addition_of_le _ (by change 2 ≤ 1 + 1; decide),
    by rw [realize_addition]; decide,
    not_realize_addition_of_le _ (by change 3 ≤ 2 + 2; decide),
    by rw [realize_addition]; decide,
    not_realize_addition_of_le _ (by change 5 ≤ 4 + 1; decide),
    by rw [realize_addition]; decide,
    by rw [realize_addition]; decide,
    by rw [realize_addition]; decide,
    by rw [realize_addition]; decide⟩

/-! ### Bit sum and exact shifts -/

/-- Realization of `bitSum L` and `shiftLeft L` across power-of-two and non-power-of-two sizes. -/
example :
    (bitSum L).Realize (![0, 0] : Fin 2 → Fin 2) ∧
    (bitSum L).Realize (![1, 1] : Fin 2 → Fin 2) ∧
    ¬(bitSum L).Realize (![1, 0] : Fin 2 → Fin 2) ∧
    (bitSum L).Realize (![2, 1] : Fin 2 → Fin 3) ∧
    (bitSum L).Realize (![7, 3] : Fin 2 → Fin 9) ∧
    (bitSum L).Realize (![8, 1] : Fin 2 → Fin 9) ∧
    (bitSum L).Realize (![255, 8] : Fin 2 → Fin 256) ∧
    (bitSum L).Realize (![256, 1] : Fin 2 → Fin 257) ∧
    (bitSum L).Realize (![511, 9] : Fin 2 → Fin 512) ∧
    (bitSum L).Realize (![512, 1] : Fin 2 → Fin 513) ∧
    ¬(bitSum L).Realize (![511, 8] : Fin 2 → Fin 512) ∧
    ¬(shiftLeft L (.var 0) (.var 1) (.var 2)).Realize (![4, 7, 0] : Fin 3 → Fin 8) ∧
    (shiftLeft L (.var 0) (.var 1) (.var 2)).Realize (![0, 7, 0] : Fin 3 → Fin 8) :=
  ⟨by rw [realize_bitSum]; decide,
    by rw [realize_bitSum]; decide,
    by rw [realize_bitSum]; decide,
    by rw [realize_bitSum]; decide,
    by rw [realize_bitSum]; decide,
    by rw [realize_bitSum]; decide,
    by rw [realize_bitSum]; decide,
    by rw [realize_bitSum]; decide,
    by rw [realize_bitSum]; decide,
    by rw [realize_bitSum]; decide,
    by rw [realize_bitSum]; decide,
    by rw [realize_shiftLeft]; decide,
    by rw [realize_shiftLeft]; decide⟩

/-- Fixed numerals outside the universe, overflowing shifts, and leaf-decoder high-bit rejection. -/
example (x : Fin 2) (z : Fin 5) (w : Fin 8 → ℕ) :
    ¬(natEq L 256 (.var ())).Realize (fun _ => x) ∧
    ¬(shiftLeft L (.var 0) (.var 1) (.var 2)).Realize (![3, 1, z] : Fin 3 → Fin 5) ∧
    ¬BitSum.EncodesNode 1 8 w 0 0 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [realize_natEq]
    have := x.isLt
    change ¬x.val = 256
    lia
  · rw [realize_shiftLeft]
    have := z.isLt
    change ¬6 = z.val
    lia
  · intro h
    have := ((h 1).mp (by decide)).1
    lia

/-! ### Multiplication -/

/-- Realization, overflow rejection, and uniqueness of `multiplication L`. -/
example (z₃ : Fin 3) (z₂₅₇ : Fin 257) (z₁₀₀₀ : Fin 1000) :
    (multiplication L).Realize (![0, 1, 0] : Fin 3 → Fin 2) ∧
    (multiplication L).Realize (![1, 0, 0] : Fin 3 → Fin 2) ∧
    (multiplication L).Realize (![1, 1, 1] : Fin 3 → Fin 2) ∧
    ¬(multiplication L).Realize (![1, 1, 0] : Fin 3 → Fin 2) ∧
    (multiplication L).Realize (![2, 2, 4] : Fin 3 → Fin 5) ∧
    ¬(multiplication L).Realize ![2, 2, z₃] ∧
    (multiplication L).Realize (![255, 1, 255] : Fin 3 → Fin 256) ∧
    (multiplication L).Realize (![256, 1, 256] : Fin 3 → Fin 257) ∧
    (multiplication L).Realize (![256, 0, 0] : Fin 3 → Fin 257) ∧
    ¬(multiplication L).Realize ![256, 2, z₂₅₇] ∧
    (multiplication L).Realize (![300, 3, 900] : Fin 3 → Fin 1000) ∧
    ¬(multiplication L).Realize ![300, 4, z₁₀₀₀] ∧
    (multiplication L).Realize (![511, 511, 261121] : Fin 3 → Fin 262145) ∧
    (∃! z : Fin 1000, (multiplication L).Realize ![300, 3, z]) :=
  ⟨by rw [realize_multiplication]; decide,
    by rw [realize_multiplication]; decide,
    by rw [realize_multiplication]; decide,
    by rw [realize_multiplication]; decide,
    by rw [realize_multiplication]; decide,
    not_realize_multiplication_of_le _ (by change 3 ≤ 4; decide),
    by rw [realize_multiplication]; decide,
    by rw [realize_multiplication]; decide,
    by rw [realize_multiplication]; decide,
    not_realize_multiplication_of_le _ (by change 257 ≤ 512; decide),
    by rw [realize_multiplication]; decide,
    not_realize_multiplication_of_le _ (by change 1000 ≤ 1200; decide),
    by rw [realize_multiplication]; decide,
    existsUnique_multiplication 300 3 (by decide)⟩

/-- A one-bit packed field rejects a high set bit even for arbitrary packed words. -/
example (w : Fin 8 → Fin 257) :
    ¬(packedField L (.var (.inl 0)) (fun r => .var (.inr r)) (.var (.inl 1))
      (.var (.inl 2)) (.var (.inl 3))).Realize (Sum.elim (![8, 0, 1, 2] : Fin 4 → Fin 257) w) := by
  rw [realize_packedField _ _ _ _ _ _ (by change 8 * 8 < 257; decide)]
  intro he
  have hb := Cslib.BitString.readPackedField_lt 8 (fun r => (w r).val) 0 1
  change 2 = Cslib.BitString.readPackedField 8 (fun r => (w r).val) 0 1 at he
  rw [← he] at hb
  contradiction

/-! ### Tuple numbering, order, and constants -/

private def tupX : Fin 2 → Fin 3 := ![0, 2]
private def tupY : Fin 2 → Fin 3 := ![1, 0]

/-- Lexicographic vs. colexicographic numbering, base-five decoding, and `tupleConstants`. -/
example :
    lexRank tupX = 2 ∧
    lexRank tupY = 3 ∧
    Cslib.Logic.tupleIndex tupX = 6 ∧
    Cslib.Logic.tupleIndex tupY = 1 ∧
    Pi.Lex (· < ·) (· < ·) tupX tupY ∧
    lexRank (![3, 2] : Fin 2 → Fin 5) = 17 ∧
    ((lexEquiv.symm (17 : Fin (5 ^ 2))) 0).val = 3 ∧
    ((lexEquiv.symm (17 : Fin (5 ^ 2))) 1).val = 2 ∧
    lexRank (Fin.elim0 : Fin 0 → Fin 0) = 0 ∧
    (tupleLt L 2).Realize (fun p => if p.1 = 0 then tupX p.2 else tupY p.2) ∧
    ¬(tupleLe L 2).Realize (fun p => if p.1 = 0 then tupY p.2 else tupX p.2) ∧
    (tupleLe L 0).Realize (fun p => p.2.elim0 : Fin 2 × Fin 0 → Fin 3) ∧
    ((tupleConstants L 1).constant .one).Realize (![0, 1] : Fin 2 → Fin 3) :=
  ⟨by decide, by decide, by decide, by decide,
    (lexRank_lt_iff_lex tupX tupY).mp (by decide),
    by decide,
    by rw [lexEquiv_symm_apply_val]; decide,
    by rw [lexEquiv_symm_apply_val]; decide,
    by rw [lexRank_apply]; simp,
    by rw [realize_tupleLt]; decide,
    by rw [realize_tupleLe]; decide,
    by rw [realize_tupleLe],
    by rw [realize_tupleConstants]; decide⟩

private def separated : Language.empty[[NumericFunction 0]].Sentence :=
  ((Language.empty.con .zero).term.equal (Language.empty.con .one).term).not

/-- A sentence with target constants pulls back through the full tuple interpretation. -/
example : Fin 3 ⊨ (tupleConstants L 1).onSentence separated := by
  rw [(tupleConstants L 1).realize_onSentence tupleConstants_valid]
  simp only [separated, Sentence.Realize, Formula.realize_not, Formula.realize_equal,
    Term.realize_constants]
  intro h
  have hr := congrArg (fun z : (fullTuple L 2).Model (Fin 3) => lexRank z.val) h
  change lexRank ((tupleConstants L 1).value tupleConstants_valid .zero).val =
    lexRank ((tupleConstants L 1).value tupleConstants_valid .one).val at hr
  simp only [lexRank_tupleConstants_value] at hr
  contradiction

/-! ### Tuple successor and successor elimination -/

private def tuplePair {n k : ℕ} (x y : Fin k → Fin n) : Fin 2 × Fin k → Fin n :=
  fun p => ![x, y] p.1 p.2

private def atomicSuccessor : (language (succLanguage L)).Formula (Fin 2) :=
  succ L (.var 0) (.var 1)

private theorem atomicSuccessor_correct (v : Fin 2 → Fin 3) :
    atomicSuccessor.Realize v ↔ (v 1).val = (v 0).val + 1 := by
  rw [atomicSuccessor, realize_succ]
  exact eq_comm

/-- Non-wrapping arbitrary-base successor, carry successor, and atomic `tupleSuccOf`. -/
example :
    (tupleSucc L 2).Realize (tuplePair (![1, 0] : Fin 2 → Fin 3) ![1, 1]) ∧
    (tupleSucc L 2).Realize (tuplePair (![0, 2] : Fin 2 → Fin 3) ![1, 0]) ∧
    IsCarrySuccessor (![0, 2, 2] : Fin 3 → Fin 3) ![1, 0, 0] ∧
    (tupleSucc L 3).Realize (tuplePair (![2, 4, 4] : Fin 3 → Fin 5) ![3, 0, 0]) ∧
    ¬(tupleSucc L 2).Realize (tuplePair (![0, 2] : Fin 2 → Fin 3) ![1, 1]) ∧
    ¬(tupleSucc L 2).Realize (tuplePair (tupleMax (n := 3)) tupleZero) ∧
    (successor L).Realize (![1, 2] : Fin 2 → Fin 3) ∧
    ¬(successor L).Realize (![2, 0] : Fin 2 → Fin 3) ∧
    (tupleSuccOf atomicSuccessor 2).IsQF ∧
    (tupleSuccOf atomicSuccessor 2).Realize (tuplePair (![0, 2] : Fin 2 → Fin 3) ![1, 0]) :=
  ⟨by rw [realize_tupleSucc]; decide,
    by rw [realize_tupleSucc]; decide,
    by rw [isCarrySuccessor_iff]; decide,
    by rw [realize_tupleSucc]; decide,
    by rw [realize_tupleSucc]; decide,
    by apply not_realize_tupleSucc_of_max; rfl,
    by rw [realize_successor]; decide,
    by rw [realize_successor]; decide,
    isQF_tupleSuccOf (isQF_succ L _ _) 2,
    by rw [realize_tupleSuccOf atomicSuccessor_correct]; decide⟩

/-- `fo_qf` closes successor atoms and quantifier-free `elimSuccWith` formulas. -/
example {σ : (language L).Formula (Fin 2)} (hσ : σ.IsQF)
    (x y : (language (succLanguage L)).Term (Fin 2)) :
    (succ L x y ⊓ (Term.equal x y).not).IsQF ∧
    (elimSuccWith σ (succ L x y ⊓ (Term.equal x y).not)).IsQF :=
  ⟨by fo_qf, by fo_qf⟩

private noncomputable def maxNoSucc : (language (succLanguage L)).Formula Empty :=
  Formula.iAlls Unit (succ L (max _) (.var (.inr ()))).not

private noncomputable def addSucc : (language L).Formula (Fin 2) :=
  addEq L (.var 0) (one L) (.var 1)

private theorem realize_addSucc {n : ℕ} [Fact (2 ≤ n)] (v : Fin 2 → Fin n) :
    addSucc.Realize v ↔ (v 1).val = (v 0).val + 1 := by
  simp only [addSucc, realize_addEq, realize_one_val, Term.realize_var]
  exact eq_comm

private def succAtom : (language (succLanguage L)).Formula (Fin 2) :=
  succ L (.var 0) (.var 1)

private theorem realize_elimSucc_maxNoSucc {n : ℕ} [Fact (2 ≤ n)] (v : Empty → Fin n) :
    Formula.Realize (elimSucc maxNoSucc) v := by
  rw [realize_elimSucc_formula, maxNoSucc, Formula.realize_iAlls]
  intro i
  simp only [Formula.realize_not, realize_succ, realize_max_val, Term.realize_var, Sum.elim_inr]
  have := (i ()).isLt
  omega

/-- Successor vocabulary inclusion and elimination via `successor L` and `addSucc`. -/
example :
    Formula.Realize
      (succ L (zero _) (one _) ⊓ le _ (zero _) (max _) : (language (succLanguage L)).Formula Empty)
      (default : Empty → Fin 3) ∧
    ¬Formula.Realize ((succInclusion L).onFormula (le L (max L) (zero L)))
      (default : Empty → Fin 3) ∧
    Formula.Realize (elimSucc (succ L (zero _) (one _)) : (language L).Formula Empty)
      (default : Empty → Fin 2) ∧
    ¬Formula.Realize (elimSucc (succ L (zero _) (max _)) : (language L).Formula Empty)
      (default : Empty → Fin 3) ∧
    Formula.Realize (elimSucc succAtom) (![0, 1] : Fin 2 → Fin 2) ∧
    ¬Formula.Realize (elimSuccWith addSucc succAtom) (![1, 0] : Fin 2 → Fin 2) ∧
    Formula.Realize (elimSuccWith addSucc succAtom) (![1, 2] : Fin 2 → Fin 3) ∧
    ¬Formula.Realize (elimSuccWith addSucc succAtom) (![2, 0] : Fin 2 → Fin 3) ∧
    ¬Formula.Realize (elimSuccWith addSucc succAtom) (![0, 2] : Fin 2 → Fin 3) ∧
    Formula.Realize (elimSucc maxNoSucc) (default : Empty → Fin 2) ∧
    Formula.Realize (elimSuccWith addSucc maxNoSucc) (default : Empty → Fin 3) := by
  refine ⟨by simp only [Formula.realize_inf, realize_succ, realize_le]; decide,
    by rw [realize_succInclusion, realize_le]; decide,
    by rw [realize_elimSucc_formula, realize_succ]; decide,
    by rw [realize_elimSucc_formula, realize_succ]; decide,
    by simp only [realize_elimSucc_formula, succAtom, realize_succ, Term.realize_var]; decide,
    by simp only [realize_elimSuccWith_formula realize_addSucc, succAtom, realize_succ,
      Term.realize_var]; decide,
    by simp only [realize_elimSuccWith_formula realize_addSucc, succAtom, realize_succ,
      Term.realize_var]; decide,
    by simp only [realize_elimSuccWith_formula realize_addSucc, succAtom, realize_succ,
      Term.realize_var]; decide,
    by simp only [realize_elimSuccWith_formula realize_addSucc, succAtom, realize_succ,
      Term.realize_var]; decide,
    realize_elimSucc_maxNoSucc _,
    ?_⟩
  rw [realize_elimSuccWith_formula realize_addSucc, ← realize_elimSucc_formula]
  exact realize_elimSucc_maxNoSucc _

/-! ### Arbitrary-base tuple BIT and bounded radix arithmetic -/

/-- Valid carry equal to radix (`2*3+3=9`) and 3-digit overflow rejection for `2*4=8`. -/
example (z : Fin 3 → Fin 9) :
    (Radix.affine L (.var (.inl 0)) (.var (.inl 1))
      (fun i => .var (.inr (0, i))) (fun i => .var (.inr (1, i)))
      (fun i => .var (.inr (2, i)))).Realize
      (Sum.elim (![2, 2] : Fin 2 → Fin 9)
        (fun p : Fin 3 × Fin 4 => (![![1, 1, 0, 0], ![1, 1, 0, 0], ![1, 0, 0, 1] ] p.1) p.2)) ∧
    ¬(Radix.affine L (.var (.inl 0)) (.var (.inl 1))
      (fun i => .var (.inr (0, i))) (fun i => .var (.inr (1, i)))
      (fun i => .var (.inr (2, i)))).Realize
      (Sum.elim (![2, 2] : Fin 2 → Fin 9)
        (fun p : Fin 3 × Fin 3 => (![![0, 0, 1], ![0, 0, 0], z] p.1) p.2)) := by
  refine ⟨?_, ?_⟩
  · rw [Radix.realize_affine _ _ _ _ _ _ (by change 1 < 2; decide)
      (by change 2 ^ 3 < 9; decide)]
    decide
  · rw [Radix.realize_affine _ _ _ _ _ _ (by change 1 < 2; decide)
      (by change 2 ^ 3 < 9; decide)]
    rintro ⟨_, _, _, hz, he⟩
    change ∀ i, (z i).val < 2 at hz
    change 8 = Nat.ofDigits 2 (List.ofFn fun i => (z i).val) at he
    have := Nat.ofDigits_ofFn_lt (fun i => (z i).val) hz
    lia

/-- Radix decode/cardinality boundaries and `tupleBit` realizations across sizes 2, 8, 9, and 64. -/
example (x : Fin 2 → Fin 9) (v0 : Fin 2 × Fin 0 → Fin 9) :
    ¬(Radix.decode L (.var (.inl 0)) (.var (.inl 1))
      (fun i => .var (.inr i))).Realize
      (Sum.elim (![2, 8] : Fin 2 → Fin 9) (![0, 0, 0] : Fin 3 → Fin 9)) ∧
    (Radix.affine L (.var 0) (.var 1) (fun i : Fin 0 => i.elim0)
      (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0)).Realize
      (![2, 2] : Fin 2 → Fin 9) ∧
    (tupleBit L 1).Realize
      (fun p : Fin 2 × Fin 1 => (![![1], ![0] ] p.1) p.2 : _ → Fin 2) ∧
    ¬(tupleBit L 1).Realize
      (fun p : Fin 2 × Fin 1 => (![![1], ![1] ] p.1) p.2 : _ → Fin 2) ∧
    (tupleBit L 2).Realize
      (fun p : Fin 2 × Fin 2 => (![![1, 0], ![0, 3] ] p.1) p.2 : _ → Fin 8) ∧
    (tupleBit L 3).Realize
      (fun p : Fin 2 × Fin 3 => (![![6, 2, 8], ![0, 1, 0] ] p.1) p.2 : _ → Fin 9) ∧
    (tupleBit L 2).Realize
      (fun p : Fin 2 × Fin 2 => (![![1, 2], ![0, 3] ] p.1) p.2 : _ → Fin 9) ∧
    (Radix.cardinality L (.var (.inl ()))
      (fun i => .var (.inr i))).Realize
      (Sum.elim (fun _ : Unit => (2 : Fin 64)) (![0, 0, 0, 0, 0, 0, 1] : Fin 7 → Fin 64)) ∧
    (tupleBit L 2).Realize
      (fun p : Fin 2 × Fin 2 => (![![1, 0], ![0, 6] ] p.1) p.2 : _ → Fin 64) ∧
    ¬(tupleBit L 3).Realize
      (fun p : Fin 2 × Fin 3 => (![![0, 0, 0], ![0, 0, 0] ] p.1) p.2 : _ → Fin 9) ∧
    ¬(tupleBit L 2).Realize (fun p => (![x, ![8, 8] ] p.1) p.2) ∧
    ¬(tupleBit L 0).Realize v0 :=
  ⟨by rw [Radix.realize_decode _ _ _ _ (by decide)]; decide,
    by rw [Radix.realize_affine _ _ _ _ _ _ (by decide) (by decide)]; decide,
    by rw [realize_tupleBit]; decide,
    by rw [realize_tupleBit]; decide,
    by rw [realize_tupleBit]; decide,
    by rw [realize_tupleBit]; decide,
    by rw [realize_tupleBit]; decide,
    by rw [Radix.realize_cardinality _ _ _ (by decide) (by decide)]; decide,
    by rw [realize_tupleBit]; decide,
    by rw [realize_tupleBit]; decide,
    by
      apply not_realize_tupleBit_of_lt
      have hx := lexRank_lt x
      change lexRank x < 2 ^ 80
      exact lt_trans hx (by decide),
    by simp [lexRank_apply]⟩

end CslibFrontierTests.OrderedArithmetic
