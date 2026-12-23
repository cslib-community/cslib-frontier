/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.PCPDependence
public import CslibFrontier.Computability.Languages.LinearGrammar
public import CslibFrontier.Computability.Languages.RightLinearGrammar
import CslibFrontier.Foundations.Computability.ComputablePred

/-!
# Undecidability of independence for regular languages given by right-linear grammars

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, Theorem 9.1, p. 577] (attributed to
their reference [114]) show that there is an `n`-dependence system `D` such that membership in `D`
is decidable for every set with fewer than `n` elements, while it is undecidable whether a given
regular language is `D`-independent. `CslibFrontier.Computability.Languages.Code.PCPDependence`
defines the `4`-dependence system `pcpDependence` of the proof, proves part (a), and proves that
no computable predicate on PCP instances decides `pcpDependence`-independence of the regular
languages `L_{U,V}` (`pcpLanguage`). This file proves part (b) as stated, with the regular
language as input.

**Input presentation.** A regular language is given by a right-linear grammar
(`Cslib.ForMathlib.ContextFreeGrammar.IsRightLinear`) presented as a
`Cslib.Language.ListGrammar` (nonterminals `ℕ`, a list of rules), which has a `Primcodable`
instance. Right-linear grammars generate exactly the regular languages over a finite alphabet
(`Cslib.ForMathlib.Language.isRegular_iff_exists_rightLinear`). As in
`CslibFrontier.Computability.Languages.Code.PCPGrammar`, the theorem states that no computable
predicate `p` on grammars satisfies `p G ↔ L(G) ∉ D` for every right-linear `G`, so `p` may
behave arbitrarily on other grammars.

**Construction.** `pcpLanguageGrammar P` has the rules `0 → 1`, `0 → @ 1`,
`0 → u₀¢v₀$⋯$u_{n-1}¢v_{n-1}`, `1 → ε`, and `1 → x 1` for every letter `x` of `α` and `x = $`.
It is computed primitive recursively from the instance `P`, so a decision procedure for
independence on grammars would solve PCP.

**Alphabet.** The PCP alphabet `{0, 1}` of the proof is a finite `Primcodable` type `α` with two
distinct letters, and `X = α ⊕ {¢, $, @}`; for `α = Bool` this is the alphabet
`X = {0, 1, ¢, $, @}` of the proof. The chapter assumes a finite alphabet (p. 522), and
finiteness is needed: `L_{U,V}` contains every word over `α`, which no grammar with finitely many
rules generates when `α` is infinite.

## Main definitions

* `Cslib.Language.PCPDependence.pcpLanguageGrammar`: a right-linear grammar generating
  `L_{U,V}`.

## Main results

* `Cslib.Language.PCPDependence.isRightLinear_pcpLanguageGrammar`,
  `Cslib.Language.PCPDependence.language_pcpLanguageGrammar`,
  `Cslib.Language.PCPDependence.primrec_pcpLanguageGrammar`: the grammar is right-linear,
  generates `L_{U,V}`, and is computed primitive recursively from the instance.
* `Cslib.Language.PCPDependence.not_exists_computablePred_notMem_pcpDependence_language`: no
  computable predicate on right-linear grammars decides `pcpDependence`-independence of the
  generated language, Theorem 9.1(b).
* `Cslib.Language.PCPDependence.exists_isNDependenceSystem_not_exists_computablePred_rightLinear`:
  Theorem 9.1 with `n = 4`.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language.PCPDependence

open Cslib.PostCorrespondence Cslib.ForMathlib
open _root_.ContextFreeGrammar (derives_map_terminal_iff mem_language_iff)

variable {α : Type*}

/-- The rules `1 → ε` and `1 → x 1` for `x = $` and the letters `x` of `letters`. -/
private def starRules (letters : List α) : List (ContextFreeRule (α ⊕ Mark) ℕ) :=
  ⟨1, []⟩ :: (.inr .dollar :: letters.map .inl).map fun x => ⟨1, [.terminal x, .nonterminal 1]⟩

/-- The rules `0 → 1`, `0 → @ 1`, and `0 → u₀¢v₀$⋯$u_{n-1}¢v_{n-1}`. -/
private def startRules (P : List (Domino α)) : List (ContextFreeRule (α ⊕ Mark) ℕ) :=
  [⟨0, [.nonterminal 1]⟩, ⟨0, [.terminal (.inr .atSign), .nonterminal 1]⟩,
    ⟨0, (instanceWord P).map .terminal⟩]

/-- The right-linear grammar of `L_{U,V}` (`pcpLanguage`): initial nonterminal `0`, rules
`0 → 1`, `0 → @ 1`, `0 → u₀¢v₀$⋯$u_{n-1}¢v_{n-1}`, `1 → ε`, and `1 → x 1` for `x = $` and every
letter `x` of `α`. -/
noncomputable def pcpLanguageGrammar [Fintype α] (P : List (Domino α)) :
    ListGrammar (α ⊕ Mark) :=
  ⟨0, startRules P ++ starRules Finset.univ.toList⟩

/-- The grammar `pcpLanguageGrammar P` is right-linear. -/
theorem isRightLinear_pcpLanguageGrammar [Fintype α] (P : List (Domino α)) :
    ContextFreeGrammar.IsRightLinear (pcpLanguageGrammar P).toGrammar := by
  classical
  intro r hr
  simp only [ListGrammar.toGrammar, pcpLanguageGrammar, startRules, starRules,
    List.mem_toFinset, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil,
    or_false] at hr
  rcases hr with (rfl | rfl | rfl) | rfl | ⟨x, -, rfl⟩
  · exact Or.inr ⟨[], 1, rfl⟩
  · exact Or.inr ⟨[.inr .atSign], 1, rfl⟩
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inl ⟨[], rfl⟩
  · exact Or.inr ⟨[x], 1, rfl⟩

section Language

variable [Fintype α] {P : List (Domino α)}

private theorem mem_starLetters {x : α ⊕ Mark} :
    (x = .inr .dollar ∨ ∃ a ∈ (Finset.univ.toList : List α), .inl a = x) ↔
      x.isLeft ∨ x = .inr .dollar := by
  rcases x with a | m <;> simp

private theorem mem_rules_iff {r : ContextFreeRule (α ⊕ Mark) ℕ} :
    r ∈ (pcpLanguageGrammar P).rules ↔ (r ∈ startRules P ∨ r = ⟨1, []⟩) ∨
      ∃ x, (x.isLeft ∨ x = .inr .dollar) ∧ r = ⟨1, [.terminal x, .nonterminal 1]⟩ := by
  simp only [pcpLanguageGrammar, starRules, List.mem_append, List.mem_cons, List.mem_map,
    mem_starLetters]
  constructor
  · rintro (h | h | ⟨x, hx, rfl⟩)
    exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr ⟨x, hx, rfl⟩]
  · rintro ((h | h) | ⟨x, hx, rfl⟩)
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr ⟨x, hx, rfl⟩)]

/-- Nonterminal `1` derives exactly the words over `α ∪ {$}`. -/
private theorem derives_one_iff (w : List (α ⊕ Mark)) :
    (pcpLanguageGrammar P).toGrammar.Derives [.nonterminal 1] (w.map .terminal) ↔
      ∀ x ∈ w, x.isLeft ∨ x = .inr .dollar := by
  induction w with
  | nil =>
    simp only [List.not_mem_nil, false_imp_iff, implies_true, iff_true]
    exact ListGrammar.derives_nonterminal_map_terminal_iff.mpr
      ⟨⟨1, []⟩, mem_rules_iff.mpr (Or.inl (Or.inr rfl)), rfl, .refl _⟩
  | cons c w ih =>
    rw [List.forall_mem_cons, ← ih, ListGrammar.derives_nonterminal_map_terminal_iff]
    constructor
    · rintro ⟨r, hr, h1, hd⟩
      rcases mem_rules_iff.mp hr with (hr | rfl) | ⟨x, hx, rfl⟩
      · simp only [startRules, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> simp at h1
      · simpa using (derives_map_terminal_iff (w := [])).mp hd
      · obtain ⟨y, hy, hd⟩ :=
          (ContextFreeGrammar.derives_terminal_nonterminal_terminal_iff (u := [x]) (v := [])).mp
            hd
        obtain ⟨rfl, rfl⟩ : c = x ∧ w = y := by simpa using hy
        exact ⟨hx, hd⟩
    · rintro ⟨hc, hw⟩
      exact ⟨_, mem_rules_iff.mpr (Or.inr ⟨c, hc, rfl⟩), rfl,
        (ContextFreeGrammar.derives_terminal_nonterminal_terminal_iff (u := [c]) (v := [])).mpr
          ⟨w, by simp, hw⟩⟩

/-- **[JurgensenKonstantinidis1997, proof of Theorem 9.1]** The right-linear grammar
`pcpLanguageGrammar P` generates `L_{U,V}` (`pcpLanguage P`). -/
theorem language_pcpLanguageGrammar (P : List (Domino α)) :
    (pcpLanguageGrammar P).toGrammar.language = (pcpLanguage P : Language (α ⊕ Mark)) := by
  ext w
  rw [mem_language_iff, ListGrammar.derives_nonterminal_map_terminal_iff]
  have hstart : ∀ r ∈ startRules P, r ∈ (pcpLanguageGrammar P).rules :=
    fun r hr => mem_rules_iff.mpr (Or.inl (Or.inl hr))
  constructor
  · rintro ⟨r, hr, h0, hd⟩
    rcases mem_rules_iff.mp hr with (hr | rfl) | ⟨x, -, rfl⟩
    · simp only [startRules, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · obtain ⟨y, hy, hd⟩ :=
          (ContextFreeGrammar.derives_terminal_nonterminal_terminal_iff (u := []) (v := [])).mp
            hd
        obtain rfl : w = y := by simpa using hy
        exact Or.inl (Or.inl ((derives_one_iff w).mp hd))
      · obtain ⟨y, hy, hd⟩ := (ContextFreeGrammar.derives_terminal_nonterminal_terminal_iff
          (u := [Sum.inr Mark.atSign]) (v := [])).mp hd
        exact Or.inl (Or.inr ⟨y, by simpa using hy, (derives_one_iff y).mp hd⟩)
      · exact Or.inr (List.map_injective_iff.mpr (fun _ _ => Symbol.terminal.inj)
          (derives_map_terminal_iff.mp hd))
    · simp [pcpLanguageGrammar] at h0
    · simp [pcpLanguageGrammar] at h0
  · rintro ((h | ⟨w', rfl, h⟩) | rfl)
    · exact ⟨⟨0, [.nonterminal 1]⟩, hstart _ (by simp [startRules]), rfl,
        (ContextFreeGrammar.derives_terminal_nonterminal_terminal_iff (u := []) (v := [])).mpr
          ⟨w, by simp, (derives_one_iff w).mpr h⟩⟩
    · exact ⟨⟨0, [.terminal (.inr .atSign), .nonterminal 1]⟩, hstart _ (by simp [startRules]),
        rfl, (ContextFreeGrammar.derives_terminal_nonterminal_terminal_iff
          (u := [Sum.inr Mark.atSign]) (v := [])).mpr ⟨w', by simp, (derives_one_iff w').mpr h⟩⟩
    · exact ⟨⟨0, (instanceWord P).map .terminal⟩, hstart _ (by simp [startRules]), rfl,
        .refl _⟩

end Language

/-- The grammar `pcpLanguageGrammar P` is computed primitive recursively from `P`. -/
theorem primrec_pcpLanguageGrammar [Primcodable α] [Fintype α] :
    Primrec (pcpLanguageGrammar (α := α)) :=
  ListGrammar.primrec₂_mk.comp (Primrec.const 0) (Primrec.list_append.comp
    (Primrec.list_cons.comp (Primrec.const _) (Primrec.list_cons.comp (Primrec.const _)
      (Primrec.list_cons.comp (ContextFreeRule.primrec₂_mk.comp (Primrec.const 0)
        (Primrec.list_map primrec_instanceWord (Symbol.primrec_terminal.comp Primrec.snd).to₂))
        (Primrec.const []))))
    (Primrec.const _))

/-- **[JurgensenKonstantinidis1997, Theorem 9.1(b)]** It is undecidable whether a given regular
language is `pcpDependence`-independent: over the alphabet `α ⊕ Mark` (a finite alphabet `α` with
two distinct letters and the marker letters `¢`, `$`, `@`), no computable predicate on grammars
agrees with `pcpDependence`-independence of the generated language for every right-linear
grammar. -/
theorem not_exists_computablePred_notMem_pcpDependence_language [Primcodable α] [Finite α]
    {a b : α} (hab : a ≠ b) :
    ¬∃ p : ListGrammar (α ⊕ Mark) → Prop, ComputablePred p ∧
      ∀ G : ListGrammar (α ⊕ Mark), ContextFreeGrammar.IsRightLinear G.toGrammar →
        (p G ↔ (G.toGrammar.language : Set (List (α ⊕ Mark))) ∉ pcpDependence) := by
  rintro ⟨p, hp, hpD⟩
  have := Fintype.ofFinite α
  refine not_computablePred_pcpLanguage_notMem_pcpDependence hab
    ((ComputablePred.comp hp primrec_pcpLanguageGrammar.to_comp).of_eq fun P => ?_)
  rw [hpD _ (isRightLinear_pcpLanguageGrammar P), language_pcpLanguageGrammar]
  rfl

/-- **[JurgensenKonstantinidis1997, Theorem 9.1]** There is a `4`-dependence system `D` on the
words over `α ⊕ Mark` (a finite alphabet `α` with two distinct letters and three marker letters)
such that (a) membership in `D` of every finite set of words, given as a list, is decidable, and
(b) no computable predicate on grammars decides `D`-independence of the generated language for
every right-linear grammar. -/
theorem exists_isNDependenceSystem_not_exists_computablePred_rightLinear [Primcodable α]
    [Finite α] {a b : α} (hab : a ≠ b) :
    ∃ D : Set (Set (List (α ⊕ Mark))), IsNDependenceSystem 4 D ∧
      ComputablePred (fun l : List (List (α ⊕ Mark)) => {w | w ∈ l} ∈ D) ∧
      ¬∃ p : ListGrammar (α ⊕ Mark) → Prop, ComputablePred p ∧
        ∀ G : ListGrammar (α ⊕ Mark), ContextFreeGrammar.IsRightLinear G.toGrammar →
          (p G ↔ (G.toGrammar.language : Set (List (α ⊕ Mark))) ∉ D) :=
  ⟨pcpDependence, isLeast_pcpDependence.1.1, computablePred_mem_pcpDependence,
    not_exists_computablePred_notMem_pcpDependence_language hab⟩

end Cslib.Language.PCPDependence
