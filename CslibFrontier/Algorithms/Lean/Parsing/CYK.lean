/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.CYK.Basic
public import CslibFrontier.Algorithms.Lean.Parsing.Schema
public import CslibFrontier.Foundations.Computability.ContextFreeParseTree
import CslibFrontier.Foundations.Data.List.Extract

/-!
# The CYK parsing schema and compatibility with executable CYK

Formulates the Cocke–Younger–Kasami recognizer as a deductive `ParsingSchema` in the sense of
Sikkel and Nijholt [SikkelNijholt1997] [Sikkel1997] over `ChomskyNormalFormGrammar`, and proves
exact compatibility with the existing dynamic-programming table `Cslib.Algorithms.Lean.CYK.table`
and boolean recognizer `Cslib.Algorithms.Lean.CYK.cyk`, as well as with
`ContextFreeGrammar.ParseTree` and `ContextFreeGrammar.Derives`.

## Main definitions

* `Cslib.Algorithms.Lean.Parsing.CYKItem`: terminal hypotheses `[a, i, i + 1]` and constituent
  items `[A, i, j]`.
* `Cslib.Algorithms.Lean.Parsing.CYKStep`: the leaf, binary node, and optional empty-word deduction
  rules of a Chomsky normal form grammar.
* `Cslib.Algorithms.Lean.Parsing.cykSchema`: the CYK parsing schema for a
  `ChomskyNormalFormGrammar`.

## Main results

* `Cslib.Algorithms.Lean.Parsing.derivable_cyk_nonterminal_iff`: for `i < j ≤ w.length`,
  `[A, i, j]` is derivable in `cykSchema G` iff `A` derives `w.extract i j` in `G.toCFG`.
* `Cslib.Algorithms.Lean.Parsing.derivable_cyk_nonterminal_iff_mem_table`: exact chart
  compatibility between `cykSchema G` and `Cslib.Algorithms.Lean.CYK.table G`.
* `Cslib.Algorithms.Lean.Parsing.derivable_cyk_nonterminal_iff_nonempty_parseTree`: compatibility
  between `cykSchema G` items and `ContextFreeGrammar.ParseTree G.toCFG`.
* `Cslib.Algorithms.Lean.Parsing.language_cykSchema`: `(cykSchema G).language = G.toCFG.language`.
* `Cslib.Algorithms.Lean.Parsing.recognizes_cykSchema_iff_cyk`: exact agreement between
  `cykSchema G` and `Cslib.Algorithms.Lean.CYK.cyk G`.

## References

* [K. Sikkel and A. Nijholt, *Parsing of Context-Free Languages*, Handbook of Formal Languages,
  Vol. 2, Ch. 2, pp. 61–100][SikkelNijholt1997]
* [K. Sikkel, *Parsing Schemata*][Sikkel1997]
-/

public section

namespace Cslib.Algorithms.Lean.Parsing

open Cslib

/-- Items of the CYK parsing schema: input token hypotheses `[a, pos, pos + 1]` and constituent
items `[nt, start, stop]`. -/
inductive CYKItem (T N : Type*)
  /-- Input hypothesis recording terminal `a` at position `pos`. -/
  | terminal (a : T) (pos : ℕ)
  /-- Constituent item asserting nonterminal `nt` spans `w.extract start stop`. -/
  | nonterminal (nt : N) (start stop : ℕ)
  deriving DecidableEq, Repr

/-- Deduction steps of the CYK parsing schema for a grammar in Chomsky normal form. -/
inductive CYKStep {T : Type*} (G : ChomskyNormalFormGrammar T) :
    DeductionStep (CYKItem T G.NT) → Prop
  /-- Unary lexical step: from `a` at `i` and rule `A → a`, deduce `[A, i, i + 1]`. -/
  | leaf {A : G.NT} {a : T} {i : ℕ} (hr : .leaf A a ∈ G.rules) :
      CYKStep G ⟨[.terminal a i], .nonterminal A i (i + 1)⟩
  /-- Binary combination step: from `[B, i, k]`, `[C, k, j]`, and `A → B C`, deduce `[A, i, j]`. -/
  | node {A B C : G.NT} {i k j : ℕ} (hr : .node A B C ∈ G.rules) (hik : i < k) (hkj : k < j) :
      CYKStep G ⟨[.nonterminal B i k, .nonterminal C k j], .nonterminal A i j⟩
  /-- Optional empty-word step: when `G.nilRule = true`, deduce `[S, 0, 0]`. -/
  | nil (hn : G.nilRule = true) :
      CYKStep G ⟨[], .nonterminal G.initial 0 0⟩

/-- The CYK parsing schema for a Chomsky normal form grammar `G`. -/
@[expose] def cykSchema {T : Type*} (G : ChomskyNormalFormGrammar T) :
    ParsingSchema T (CYKItem T G.NT) where
  system w :=
    { hypotheses := { x | ∃ a i, x = .terminal a i ∧ w[i]? = some a }
      steps := { s | CYKStep G s } }
  isFinal w x := x = .nonterminal G.initial 0 w.length

variable {T : Type*} {G : ChomskyNormalFormGrammar T} {w : List T}

private theorem derivable_cyk_sound {x : CYKItem T G.NT}
    (hx : ((cykSchema G).system w).Derivable x) :
    match x with
    | .terminal a i => w[i]? = some a
    | .nonterminal A i j =>
        ((i < j ∧ j ≤ w.length) ∨ (i = 0 ∧ j = 0 ∧ A = G.initial ∧ G.nilRule = true)) ∧
          G.toCFG.Derives [.nonterminal A] ((w.extract i j).map .terminal) := by
  induction hx with
  | hyp h =>
    obtain ⟨a, i, rfl, hwi⟩ := h
    exact hwi
  | deduce hs _ ih =>
    cases hs with
    | leaf hr =>
      have hwi : w[_]? = some _ := ih _ List.mem_cons_self
      obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hwi
      refine ⟨Or.inl ⟨Nat.lt_succ_self _, hi⟩, ?_⟩
      rw [List.extract_eq_singleton hwi, List.map_singleton]
      exact ContextFreeGrammar.Produces.single
        ⟨_, G.mem_toCFG_rules.mpr (Or.inl ⟨_, hr, rfl⟩), .input_output⟩
    | @node A B C i k j hr hik hkj =>
      obtain ⟨hBspan, hB⟩ := ih _ List.mem_cons_self
      obtain ⟨hCspan, hC⟩ := ih _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hj : j ≤ w.length := by rcases hCspan with ⟨-, hj⟩ | ⟨-, rfl, -⟩ <;> omega
      refine ⟨Or.inl ⟨hik.trans hkj, hj⟩, ?_⟩
      rw [← List.extract_append_extract w hik.le hkj.le, List.map_append]
      have hstep : G.toCFG.Produces [.nonterminal A] ([.nonterminal B] ++ [.nonterminal C]) :=
        ⟨⟨A, [.nonterminal B, .nonterminal C]⟩,
          G.mem_toCFG_rules.mpr (Or.inl ⟨_, hr, rfl⟩), .input_output⟩
      exact hstep.trans_derives (hB.append hC)
    | nil hn =>
      refine ⟨Or.inr ⟨rfl, rfl, rfl, hn⟩, ?_⟩
      simpa using ChomskyNormalFormGrammar.derives_nil_iff.mpr ⟨hn, rfl⟩

private theorem derivable_cyk_nonterminal_of_derives :
    ∀ l i j, i < j → j ≤ w.length → j - i = l → ∀ A : G.NT,
      G.toCFG.Derives [.nonterminal A] ((w.extract i j).map .terminal) →
      ((cykSchema G).system w).Derivable (.nonterminal A i j) := by
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro i j hij hj hl A hder
    have hlen : (w.extract i j).length = l := by
      simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]
      omega
    have hne : w.extract i j ≠ [] := List.ne_nil_of_length_pos (by omega)
    rcases (ChomskyNormalFormGrammar.derives_iff_of_ne_nil hne).mp hder with
      ⟨a, ha, hr⟩ | ⟨B, C, u, v, hr, hu, hv, huv, hB, hC⟩
    · have hj1 : j = i + 1 := by
        have := congrArg List.length ha
        rw [hlen, List.length_singleton] at this
        omega
      subst hj1
      have hwi : w[i]? = some a := by
        have hi : i < w.length := by omega
        have heq := List.extract_eq_singleton (l := w) (List.getElem?_eq_getElem hi)
        rw [heq, List.singleton_inj] at ha
        exact ha ▸ List.getElem?_eq_getElem hi
      exact ParsingSystem.Derivable.deduce (P := (cykSchema G).system w)
        (s := ⟨[CYKItem.terminal a i], CYKItem.nonterminal A i (i + 1)⟩)
        (CYKStep.leaf hr) (by
          intro x hx
          rw [List.mem_singleton.mp hx]
          exact .hyp ⟨a, i, rfl, hwi⟩)
    · have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu
      have hv_pos : 0 < v.length := List.length_pos_of_ne_nil hv
      have huv_len : u.length + v.length = l := by
        rw [← List.length_append, ← huv, hlen]
      set k := i + u.length
      have hik : i < k := by omega
      have hkj : k < j := by omega
      have hwk : w.extract i k = u := by
        have h1 : (w.extract i j).take (k - i) = w.extract i k :=
          List.take_extract w hik.le hkj.le
        rw [huv, show k - i = u.length by omega, List.take_left] at h1
        exact h1.symm
      have hkj_eq : w.extract k j = v := by
        have hcat := List.extract_append_extract w hik.le hkj.le
        rw [hwk, huv] at hcat
        exact List.append_cancel_left hcat
      have hdB := ih (k - i) (by omega) i k hik (by omega) rfl B (hwk.symm ▸ hB)
      have hdC := ih (j - k) (by omega) k j hkj hj rfl C (hkj_eq.symm ▸ hC)
      exact ParsingSystem.Derivable.deduce (P := (cykSchema G).system w)
        (s := ⟨[CYKItem.nonterminal B i k, CYKItem.nonterminal C k j], CYKItem.nonterminal A i j⟩)
        (CYKStep.node hr hik hkj) (by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hdB
          · rw [List.mem_singleton.mp hx]
            exact hdC)

/-- **CYK chart invariant**: for a nonempty subword `w.extract i j` (`i < j ≤ w.length`),
`[A, i, j]` is derivable in `cykSchema G` iff `A` derives `w.extract i j` in `G.toCFG`. -/
theorem derivable_cyk_nonterminal_iff {i j : ℕ} (hij : i < j) (hj : j ≤ w.length) (A : G.NT) :
    ((cykSchema G).system w).Derivable (.nonterminal A i j) ↔
      G.toCFG.Derives [.nonterminal A] ((w.extract i j).map .terminal) :=
  ⟨fun h => (derivable_cyk_sound h).2,
    derivable_cyk_nonterminal_of_derives (j - i) i j hij hj rfl A⟩

/-- **Compatibility with executable CYK table**: `cykSchema G` derives `[A, i, j]` on nonempty
spans iff `A` belongs to the corresponding cell of `Cslib.Algorithms.Lean.CYK.table G`. -/
theorem derivable_cyk_nonterminal_iff_mem_table [DecidableEq T] [DecidableEq G.NT]
    {L i j : ℕ} (hij : i < j) (hj : j ≤ w.length) (hL : j - i ≤ L) (A : G.NT) :
    ((cykSchema G).system w).Derivable (.nonterminal A i j) ↔
      A ∈ Cslib.Algorithms.Lean.CYK.table G w L i (j - i) := by
  rw [derivable_cyk_nonterminal_iff hij hj, List.extract_eq_take_drop,
    ← Cslib.Algorithms.Lean.CYK.mem_table_iff (by omega) hL (by omega)]

/-- **Compatibility with shared CFG parse trees**: `cykSchema G` derives `[A, i, j]` on nonempty
spans iff there exists a `ParseTree` of `G.toCFG` rooted at `A` yielding `w.extract i j`. -/
theorem derivable_cyk_nonterminal_iff_nonempty_parseTree {i j : ℕ} (hij : i < j) (hj : j ≤ w.length)
    (A : G.NT) :
    ((cykSchema G).system w).Derivable (.nonterminal A i j) ↔
      Nonempty (ContextFreeGrammar.ParseTree G.toCFG (.nonterminal A) (w.extract i j)) :=
  (derivable_cyk_nonterminal_iff hij hj A).trans
    ContextFreeGrammar.nonempty_parseTree_iff_derives.symm

/-- **Correctness of the CYK parsing schema**: `(cykSchema G).language = G.toCFG.language`. -/
theorem language_cykSchema (G : ChomskyNormalFormGrammar T) :
    (cykSchema G).language = G.toCFG.language := by
  ext w
  change (∃ x, x = .nonterminal G.initial 0 w.length ∧ ((cykSchema G).system w).Derivable x) ↔
    w ∈ G.toCFG.language
  simp only [exists_eq_left]
  cases w with
  | nil =>
    simp only [List.length_nil, ChomskyNormalFormGrammar.mem_language_nil_iff]
    constructor
    · intro h
      rcases (derivable_cyk_sound h).1 with ⟨h0, -⟩ | ⟨-, -, -, hn⟩
      · omega
      · exact hn
    · intro hn
      exact ParsingSystem.Derivable.deduce (P := (cykSchema G).system [])
        (s := ⟨[], CYKItem.nonterminal G.initial 0 0⟩) (CYKStep.nil hn) (by simp)
  | cons a w' =>
    have hpos : 0 < (a :: w').length := Nat.succ_pos _
    rw [derivable_cyk_nonterminal_iff hpos le_rfl, List.extract_eq_take_drop, List.drop_zero,
      Nat.sub_zero, List.take_length, ContextFreeGrammar.mem_language_iff]

/-- **Compatibility with executable `CYK.cyk`**: the deductive CYK schema recognizes `w` iff
`Cslib.Algorithms.Lean.CYK.cyk G w = true`. -/
theorem recognizes_cykSchema_iff_cyk [DecidableEq T]
    (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] (w : List T) :
    (cykSchema G).Recognizes w ↔ Cslib.Algorithms.Lean.CYK.cyk G w = true := by
  rw [Cslib.Algorithms.Lean.CYK.cyk_eq_true_iff, ← language_cykSchema]
  rfl

end Cslib.Algorithms.Lean.Parsing
