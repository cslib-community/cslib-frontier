/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Computability.DFA
public import Mathlib.Computability.RegularExpressions
import Cslib.Computability.Languages.RegularLanguage
import CslibFrontier.Computability.Languages.RegularSubstitution
import Mathlib.Data.Fintype.Option

/-!
# Extended finite automata and state elimination

An extended finite automaton (EFA) labels every transition with a regular expression
[Yu1997, §3.3, Definition 3.1]. It accepts `w` when `w = w₁ ⋯ wₙ` and some state sequence
`q₀ q₁ ⋯ qₙ` from the starting state to a final state has `wᵢ` in the language of the label from
`qᵢ₋₁` to `qᵢ`. Absent transitions are labelled by `0`.

The state elimination technique turns a finite automaton into a regular expression by deleting
one state at a time [Yu1997, §3.3, pp. 75–77]. Deleting a state `q` that is neither the starting
state nor a final state relabels the transition from `p` to `r` by `e_pr + e_pq e_qq* e_qr`, and
the resulting EFA accepts the same language (`EFA.language_eliminate`). Every EFA with finitely
many states over a finite alphabet accepts the language of some regular expression
(`EFA.exists_regularExpression`).

## Main definitions

* `Cslib.Automata.EFA`: an extended finite automaton.
* `Cslib.Automata.EFA.Reads`, `language`: its runs and the language it accepts.
* `Cslib.Automata.EFA.eliminate`: the EFA obtained by eliminating one state.

## Main results

* `Cslib.Automata.EFA.reads_eliminate_iff`: eliminating `q` preserves the words read between
  states other than `q`.
* `Cslib.Automata.EFA.language_eliminate`: eliminating a state that is neither starting nor final
  preserves the language.
* `Cslib.Automata.EFA.isRegular_language`, `exists_regularExpression`: the language of an EFA with
  finitely many states is regular, and over a finite alphabet it is denoted by a regular
  expression.

## Implementation notes

`isRegular_language` does not run the elimination algorithm: the language of an EFA is the image
of the regular language of state sequences under the substitution sending a pair of states to the
language of its label, and regular languages are closed under regular substitution.

## References

* [S. Yu, *Regular Languages*, Handbook of Formal Languages, Vol. 1, Chapter 2,
  pp. 41–110][Yu1997]
-/

public section

namespace Cslib.Automata

/-- An extended finite automaton `(Q, Σ, δ, s, F)` [Yu1997, §3.3, Definition 3.1]: every pair of
states carries a regular expression, `0` for an absent transition. -/
structure EFA (α Q : Type*) where
  /-- The label `δ(p, q)` of the transition from `p` to `q`. -/
  label : Q → Q → RegularExpression α
  /-- The starting state. -/
  start : Q
  /-- The final states. -/
  accept : Set Q

namespace EFA

open scoped Computability

variable {α Q : Type*} (A : EFA α Q)

/-- `A.Reads p w r`: `w = w₁ ⋯ wₙ` for a state sequence `p = q₀, …, qₙ = r` with each `wᵢ` in
the language of the label from `qᵢ₋₁` to `qᵢ`. -/
inductive Reads : Q → List α → Q → Prop
  | refl (q : Q) : Reads q [] q
  | step {p q r : Q} {u v : List α} : u ∈ (A.label p q).matches' → Reads q v r →
      Reads p (u ++ v) r

/-- The language accepted by `A` [Yu1997, §3.3, p. 75]. -/
def language : Language α := {w | ∃ f ∈ A.accept, A.Reads A.start w f}

theorem mem_language {w : List α} : w ∈ A.language ↔ ∃ f ∈ A.accept, A.Reads A.start w f :=
  Iff.rfl

variable {A}

theorem Reads.trans {p q r : Q} {u v : List α} (h₁ : A.Reads p u q) (h₂ : A.Reads q v r) :
    A.Reads p (u ++ v) r := by
  induction h₁ with
  | refl => exact h₂
  | step hu _ ih => rw [List.append_assoc]; exact .step hu (ih h₂)

theorem reads_of_mem_kstar {q : Q} {u : List α} (hu : u ∈ (A.label q q).matches'∗) :
    A.Reads q u q := by
  obtain ⟨l, rfl, hl⟩ := Language.mem_kstar.mp hu
  clear hu
  induction l with
  | nil => exact .refl q
  | cons x l ih =>
    rw [List.flatten_cons]
    exact .step (hl x List.mem_cons_self) (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))

variable (A)

/-- The EFA obtained from `A` by eliminating the state `q`: the transition from `p` to `r` is
relabelled `e_pr + e_pq e_qq* e_qr` [Yu1997, §3.3, p. 75]. -/
def eliminate (q : Q) (hs : A.start ≠ q) : EFA α {p // p ≠ q} where
  label p r := A.label p r + A.label p q * (A.label q q).star * A.label q r
  start := ⟨A.start, hs⟩
  accept := {p | p.val ∈ A.accept}

variable {A}

theorem reads_of_reads_eliminate {q : Q} {hs : A.start ≠ q} {x y : {p // p ≠ q}} {w : List α}
    (h : (A.eliminate q hs).Reads x w y) : A.Reads x w y := by
  induction h with
  | refl => exact .refl _
  | @step x z y u v hu _ ih =>
    simp only [eliminate, RegularExpression.matches'_add, RegularExpression.matches'_mul,
      RegularExpression.matches'_star] at hu
    rcases (Language.mem_add _ _ _).mp hu with hu | hu
    · exact .step hu ih
    · obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩ := Language.mem_mul.mp hu
      rw [List.append_assoc, List.append_assoc]
      exact .step ha ((reads_of_mem_kstar hb).trans (.step hc ih))

/-- A run of `A` ending outside `q` either starts outside `q` and is a run of the EFA with `q`
eliminated, or starts at `q`, loops at `q`, and then leaves `q` for a state `r` from which a run of
the EFA with `q` eliminated continues. -/
private theorem reads_eliminate_aux {q : Q} {hs : A.start ≠ q} {x y : Q} {w : List α}
    (h : A.Reads x w y) (hy : y ≠ q) :
    (∀ hx : x ≠ q, (A.eliminate q hs).Reads ⟨x, hx⟩ w ⟨y, hy⟩) ∧
      (x = q → ∃ u v w' r, ∃ hr : r ≠ q, u ∈ (A.label q q).matches'∗ ∧
        v ∈ (A.label q r).matches' ∧ (A.eliminate q hs).Reads ⟨r, hr⟩ w' ⟨y, hy⟩ ∧
          w = u ++ v ++ w') := by
  induction h with
  | refl => exact ⟨fun _ => .refl _, fun hx => (hy hx).elim⟩
  | @step x z y u v hu _ ih =>
    obtain ⟨ih₁, ih₂⟩ := ih hy
    by_cases hz : z = q
    · obtain ⟨u', v', w', r, hr, hu', hv', hw', rfl⟩ := ih₂ hz
      subst hz
      refine ⟨fun hx => ?_, fun hxq => ⟨u ++ u', v', w', r, hr, ?_, hv', hw', by simp⟩⟩
      · have : u ++ u' ++ v' ∈ ((A.eliminate z hs).label ⟨x, hx⟩ ⟨r, hr⟩).matches' := by
          simp only [eliminate, RegularExpression.matches'_add, RegularExpression.matches'_mul,
            RegularExpression.matches'_star]
          exact Or.inr (Language.append_mem_mul (Language.append_mem_mul hu hu') hv')
        simpa using Reads.step this hw'
      · obtain ⟨l, rfl, hl⟩ := Language.mem_kstar.mp hu'
        refine Language.mem_kstar.mpr ⟨u :: l, by simp, ?_⟩
        rintro y (_ | ⟨_, hy⟩)
        · exact hxq ▸ hu
        · exact hl y hy
    · refine ⟨fun hx => ?_, fun hx => ⟨[], u, v, z, hz, Language.nil_mem_kstar _, hx ▸ hu,
        ih₁ hz, by simp⟩⟩
      have : u ∈ ((A.eliminate q hs).label ⟨x, hx⟩ ⟨z, hz⟩).matches' := by
        simp only [eliminate, RegularExpression.matches'_add]
        exact Or.inl hu
      exact .step this (ih₁ hz)

/-- Eliminating `q` preserves the words read between states other than `q`
[Yu1997, §3.3, p. 75]. -/
theorem reads_eliminate_iff {q : Q} {hs : A.start ≠ q} {x y : {p // p ≠ q}} {w : List α} :
    (A.eliminate q hs).Reads x w y ↔ A.Reads x w y :=
  ⟨reads_of_reads_eliminate, fun h => (reads_eliminate_aux h y.property).1 x.property⟩

variable (A)

/-- **State elimination** [Yu1997, §3.3, p. 75]: eliminating a state that is neither the starting
state nor a final state preserves the accepted language. -/
theorem language_eliminate (q : Q) (hs : A.start ≠ q) (hF : q ∉ A.accept) :
    (A.eliminate q hs).language = A.language := by
  ext w
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨f, hf, reads_eliminate_iff.mp h⟩
  · rintro ⟨f, hf, h⟩
    have hfq : f ≠ q := fun h => hF (h ▸ hf)
    exact ⟨⟨f, hfq⟩, hf, (reads_eliminate_iff (x := ⟨A.start, hs⟩) (y := ⟨f, hfq⟩)).mpr h⟩

open Classical in
/-- The DFA over pairs of states accepting the state sequences from the starting state to a final
state; the state `none` is a dead state. -/
private noncomputable def pathDFA : DFA (Q × Q) (Option Q) where
  step
    | some p, e => if e.1 = p then some e.2 else none
    | none, _ => none
  start := some A.start
  accept := some '' A.accept

/-- The substitution sending a pair of states to the language of its label. -/
private def labelSubst (e : Q × Q) : Language α := (A.label e.1 e.2).matches'

private theorem pathDFA_evalFrom_none (u : List (Q × Q)) : A.pathDFA.evalFrom none u = none := by
  induction u with
  | nil => rfl
  | cons e u ih => exact ih

private theorem reads_of_evalFrom {u : List (Q × Q)} {p r : Q}
    (h : A.pathDFA.evalFrom (some p) u = some r) {w : List α}
    (hw : w ∈ Language.substWord A.labelSubst u) : A.Reads p w r := by
  induction u generalizing p w with
  | nil =>
    cases h
    rw [Language.substWord_nil, Language.mem_one] at hw
    exact hw ▸ .refl _
  | cons e u ih =>
    rw [Language.substWord_cons] at hw
    obtain ⟨a, ha, b, hb, rfl⟩ := Language.mem_mul.mp hw
    change A.pathDFA.evalFrom (A.pathDFA.step (some p) e) u = some r at h
    obtain ⟨e₁, e₂⟩ := e
    by_cases he : e₁ = p
    · subst he
      rw [show A.pathDFA.step (some e₁) (e₁, e₂) = some e₂ by simp [pathDFA]] at h
      exact .step ha (ih h hb)
    · rw [show A.pathDFA.step (some p) (e₁, e₂) = none by simp [pathDFA, he],
        A.pathDFA_evalFrom_none] at h
      cases h

private theorem exists_evalFrom_of_reads {p r : Q} {w : List α} (h : A.Reads p w r) :
    ∃ u, A.pathDFA.evalFrom (some p) u = some r ∧ w ∈ Language.substWord A.labelSubst u := by
  induction h with
  | refl q => exact ⟨[], rfl, by simp⟩
  | @step p q r a b ha _ ih =>
    obtain ⟨u, hu, hb⟩ := ih
    refine ⟨(p, q) :: u, ?_, ?_⟩
    · change A.pathDFA.evalFrom (A.pathDFA.step (some p) (p, q)) u = some r
      simpa [pathDFA] using hu
    · rw [Language.substWord_cons]
      exact Language.append_mem_mul ha hb

/-- The language of an EFA with finitely many states is regular. -/
theorem isRegular_language [Finite Q] : A.language.IsRegular := by
  have : A.language = Language.subst A.labelSubst A.pathDFA.accepts := by
    ext w
    rw [Language.mem_subst]
    constructor
    · rintro ⟨f, hf, h⟩
      obtain ⟨u, hu, hw⟩ := A.exists_evalFrom_of_reads h
      exact ⟨u, (DFA.mem_accepts _).mpr (by rw [DFA.eval]; exact hu ▸ ⟨f, hf, rfl⟩), hw⟩
    · rintro ⟨u, hu, hw⟩
      obtain ⟨f, hf, hfu⟩ := (DFA.mem_accepts _).mp hu
      exact ⟨f, hf, A.reads_of_evalFrom hfu.symm hw⟩
  rw [this]
  exact Language.IsRegular.subst (fun e => Cslib.Language.IsRegular.regex _)
    (Language.isRegular_iff.mpr ⟨_, Fintype.ofFinite _, _, rfl⟩)

/-- The language of an EFA with finitely many states over a finite alphabet is denoted by a
regular expression [Yu1997, §3.3, p. 74]. -/
theorem exists_regularExpression [Finite α] [Finite Q] :
    ∃ e : RegularExpression α, e.matches' = A.language := by
  obtain ⟨e, he⟩ := Cslib.Language.IsRegular.iff_regex.mp A.isRegular_language
  exact ⟨e, he.symm⟩

end EFA

end Cslib.Automata
