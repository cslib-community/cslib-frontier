/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.UniformNC.FormulaBalance.PrefixBalance
import CslibFrontier.Computability.Circuit.Boolean.UniformNC.FormulaBalance.HeavyPath
import CslibFrontier.Computability.Circuit.Boolean.UniformNC.FormulaBalance.FlatDefs
import CslibFrontier.Computability.Circuit.Boolean.UniformNC.FormulaBalance.FlatSyntax
import CslibFrontier.Computability.Circuit.Boolean.UniformNC.FormulaBalance.FlatEval

/-!
# Tests for `CslibFrontier/Computability/Circuit/Boolean/UniformNC/FormulaBalance/`

Concrete witnesses exercising kernel reduction on exposed flat definitions (`validSyntax`,
`evalSpec`), prefix-token balance (`formula_tokens_balance`, `exists_formula_of_balance`),
heavy-path dyadic tree evaluation (`recEmbed`, `evalTreeB`, `evalTreeB_recEmbed_eq_eval`),
and `validSyntax_eq_true_iff`, `evalSpec_eq_true_iff`, `evalSpec_monotone_eq_true_iff`
on malformed, positive monotone, positive non-monotone, and negative valid-syntax instances.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.UniformNC.FormulaBalance

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.UniformNCFormulaBalance
open Cslib.Complexity

private def wordOf (x : FormulaValueInstance) : BitString (encFormulaValue x).length :=
  fun i => (encFormulaValue x)[i.val]

private theorem ofFn_wordOf (x : FormulaValueInstance) :
    List.ofFn (wordOf x) = encFormulaValue x :=
  List.ofFn_getElem

private def monotoneAndInst : FormulaValueInstance :=
  ⟨2, Formula.and (.input 0) (.input 1), ![true, true]⟩

private def nonMonotoneInst : FormulaValueInstance :=
  ⟨1, Formula.not (.input 0), ![false]⟩

private def falseAndInst : FormulaValueInstance :=
  ⟨2, Formula.and (.input 0) (.input 1), ![true, false]⟩

private theorem monotoneAndInst_spec :
    validSyntax (wordOf monotoneAndInst) = true ∧
    evalSpec false (wordOf monotoneAndInst) = true ∧
    evalSpec true (wordOf monotoneAndInst) = true := by
  refine ⟨(validSyntax_eq_true_iff _).mpr ⟨monotoneAndInst, (ofFn_wordOf _).symm⟩, ?_, ?_⟩
  · exact (evalSpec_eq_true_iff _).mpr ⟨monotoneAndInst, rfl, (ofFn_wordOf _).symm⟩
  · exact (evalSpec_monotone_eq_true_iff _).mpr
      ⟨monotoneAndInst, ⟨rfl, ⟨trivial, trivial⟩⟩, (ofFn_wordOf _).symm⟩

private theorem nonMonotoneInst_spec :
    evalSpec false (wordOf nonMonotoneInst) = true ∧
    evalSpec true (wordOf nonMonotoneInst) = false := by
  refine ⟨(evalSpec_eq_true_iff _).mpr ⟨nonMonotoneInst, rfl, (ofFn_wordOf _).symm⟩, ?_⟩
  rw [Bool.eq_false_iff, ne_eq, evalSpec_monotone_eq_true_iff]
  rintro ⟨y, ⟨_, hmono⟩, hy⟩
  rw [ofFn_wordOf] at hy
  obtain rfl := encFormulaValue.injective hy
  exact hmono

private theorem falseAndInst_spec :
    validSyntax (wordOf falseAndInst) = true ∧
    evalSpec false (wordOf falseAndInst) = false := by
  refine ⟨(validSyntax_eq_true_iff _).mpr ⟨falseAndInst, (ofFn_wordOf _).symm⟩, ?_⟩
  rw [Bool.eq_false_iff, ne_eq, evalSpec_eq_true_iff]
  rintro ⟨y, hev, hy⟩
  rw [ofFn_wordOf] at hy
  obtain rfl := encFormulaValue.injective hy
  exact Bool.false_ne_true hev

/-- Kernel `decide` witness verifying `@[expose]` transparency of `validSyntax`, `evalSpec`,
`treeHeight`, `dyadicK`, and `DecidableEq TreeTag` downstream. -/
example :
    treeHeight 0 = 2 ∧
    dyadicK 1 1 = 1 ∧
    TreeTag.none ≠ TreeTag.const0 ∧
    validSyntax (Fin.elim0 : BitString 0) = false ∧
    evalSpec false (Fin.elim0 : BitString 0) = false ∧
    evalSpec true (Fin.elim0 : BitString 0) = false := by
  decide

/-- Concrete prefix-token balance and converse reconstruction witness from a raw token list. -/
example :
    let F : Formula Boolean.signature 2 := Formula.and (.input 0) (.not (.input 1))
    let toks : List FormulaToken := [.and, .input 0, .not, .input 1]
    (listBalSum F.tokens + 1 = F.tokens.length ∧
      ∀ u, 0 < u → u < F.tokens.length → u ≤ listBalSum (F.tokens.take u)) ∧
    ∃ G : Formula Boolean.signature 2, G.tokens = toks := by
  intro F toks
  have hvar : ∀ t ∈ toks, ∀ i, t = .input i → i < 2 := by
    intro t ht i hti
    simp only [toks, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> cases hti <;> omega
  have hpre : ∀ u, 0 < u → u < toks.length → u ≤ listBalSum (toks.take u) := by
    intro u hu hlt
    change u < 4 at hlt
    rcases (by omega : u = 1 ∨ u = 2 ∨ u = 3) with rfl | rfl | rfl <;> decide
  exact ⟨formula_tokens_balance F, exists_formula_of_balance toks hvar (by decide) hpre⟩

/-- Concrete heavy-path decomposition, kernel `evalTreeB` witness, and
`evalTreeB_recEmbed_eq_eval` witness on `x₀ ∧ ¬ x₁`. -/
example :
    let v : BitString 2 := ![true, false]
    let F : Formula Boolean.signature 2 := Formula.and (.input 0) (.not (.input 1))
    let rem := 4 * Nat.log 2 F.tokens.length + 2
    let tag : List Bool → TreeTag := fun p =>
      ((recEmbed v F []).find? (fun e => decide (e.1 = p))).map Prod.snd |>.getD .none
    (heavyChain v F 0).length = 3 ∧
    evalTreeB (fun p => if p = [] then .orLeft else if p = [false] then .const1 else .none)
      1 [] = t2Const true ∧
    evalTreeB (fun p => if p = [] then .andLeft else if p = [false] then .const1 else .none)
      1 [] = t2Id ∧
    evalTreeB tag rem [] = t2Const (F.eval interpretation v) ∧
    (evalTreeB tag rem []).1 = true := by
  intro v F rem tag
  refine ⟨by decide, by decide, by decide, ?_⟩
  have hmatch : ∀ e ∈ recEmbed v F [], tag e.1 = e.2 := by
    intro e he
    have hne : (recEmbed v F []).find? (fun e' => decide (e'.1 = e.1)) ≠ none := by
      intro hnone
      exact (List.find?_eq_none.mp hnone e he) (decide_eq_true rfl)
    obtain ⟨e', he'⟩ := Option.ne_none_iff_exists'.mp hne
    have hmem' : e' ∈ recEmbed v F [] := List.mem_of_find?_eq_some he'
    have heq1 : e'.1 = e.1 := of_decide_eq_true
      (List.find?_some (p := fun x : List Bool × TreeTag => decide (x.1 = e.1)) he')
    have heq2 : e'.2 = e.2 := recEmbed_uniq v F [] e' hmem' e he heq1
    simp [tag, he', heq2]
  have hnone : ∀ q : List Bool, q.length ≤ rem →
      (∀ e ∈ recEmbed v F [], e.1 ≠ [] ++ q) → tag ([] ++ q) = .none := by
    intro q _ hno
    have hfind : (recEmbed v F []).find? (fun e => decide (e.1 = [] ++ q)) = none :=
      List.find?_eq_none.mpr fun e he hdec => hno e he (of_decide_eq_true hdec)
    simp only [List.nil_append] at hfind ⊢
    simp [tag, hfind]
  have hev := evalTreeB_recEmbed_eq_eval v tag F rem [] (by dsimp only [rem]; omega) hmatch hnone
  have hval : F.eval interpretation v = true := by decide
  refine ⟨hev, ?_⟩
  rw [hev, hval]
  rfl

end CslibFrontierTests.Computability.Circuit.Boolean.UniformNC.FormulaBalance
