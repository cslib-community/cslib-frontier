/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextSensitive.Grammar
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum

/-!
# Equivalence of noncontracting and context-sensitive grammars

Every noncontracting (length-increasing) grammar under the `S → ε` convention generates the same
language as a context-sensitive grammar (`u A v → u w v` with `w ≠ []`, plus optional `S → ε`
with `S` absent from all right-hand sides)
[Mateescu and Salomaa, Sections 2.1–2.2][MateescuSalomaa1997].

The translation proceeds in four elementary stages, each preserving the generated language and
finite nonterminal alphabet:

1. **Start-symbol isolation (`freshInitial`)**: introduce a fresh start nonterminal `none` that
   never appears on any right-hand side and appears on a left-hand side only in `[none] → [some S]`
   and (when `[] ∈ G.language`) `[none] → []`.
2. **Terminal isolation (`isolateTerminals`)**: replace every terminal appearing in any rule by a
   fresh wrapper nonterminal `wrap a` with rule `wrap a → a`, so all left-hand sides of length at
   least `2` consist solely of nonterminals.
3. **Left-hand-side length reduction (`reduceLongLhs`)**: repeatedly split a rule
   `X₁ X₂ rest → Y₁ Y₂ rhsRest` (`rest ≠ []`) into three rules using fresh nonterminals `A, B, C`
   (`X₁ X₂ → A B`, `B rest → C rhsRest`, `A C → Y₁ Y₂`), reducing every left-hand side to length at
   most `2`.
4. **Context-sensitive compilation (`twoSymbolToContextSensitive`)**: compile each binary rule
   `A B → y₀ yRest` (`yRest ≠ []`) into five context-sensitive rules using three fresh nonterminals
   `P₁, P₂, Q₁` (`A B → P₁ B`, `P₁ B → P₁ P₂`, `P₁ P₂ → Q₁ P₂`, `Q₁ P₂ → Q₁ yRest`, `Q₁ → y₀`).

## Main results

* `Cslib.PhraseStructureGrammar.IsNoncontracting.exists_contextSensitive`: every noncontracting
  grammar has an equivalent context-sensitive grammar.
* `Cslib.Language.isNoncontracting_iff_isContextSensitive`: a language is noncontracting if and
  only if it is context-sensitive.

## References

* [A. Mateescu and A. Salomaa, *Aspects of Classical Language Theory*,
  Sections 2.1–2.2][MateescuSalomaa1997]
-/

public section

namespace Cslib

open PostCorrespondence Relation

namespace PhraseStructureGrammar

variable {T : Type*}

/-! ### Shared helper for lifting symbols across a nonterminal map -/

private def mapSym {N₁ N₂ : Type*} (f : N₁ → N₂) : Symbol T N₁ → Symbol T N₂
  | .terminal a => .terminal a
  | .nonterminal n => .nonterminal (f n)

private def mapDom {N₁ N₂ : Type*} (f : N₁ → N₂) (d : Domino (Symbol T N₁)) :
    Domino (Symbol T N₂) :=
  ⟨d.top.map (mapSym f), d.bottom.map (mapSym f)⟩

private theorem mapSym_injective {N₁ N₂ : Type*} {f : N₁ → N₂} (hf : Function.Injective f) :
    Function.Injective (mapSym (T := T) f) := by
  intro x y h
  cases x <;> cases y <;> simp only [mapSym] at h
  · exact congrArg Symbol.terminal (Symbol.terminal.inj h)
  · cases h
  · cases h
  · exact congrArg Symbol.nonterminal (hf (Symbol.nonterminal.inj h))

private theorem map_mapSym_terminal {N₁ N₂ : Type*} (f : N₁ → N₂) (w : List T) :
    (w.map (Symbol.terminal (N := N₁))).map (mapSym f) = w.map Symbol.terminal := by
  simp [mapSym]

/-! ### Stage 1: Isolate the start symbol -/

/-- A noncontracting grammar in start-isolated form: `initial` never appears on any right-hand side
and never appears in any rule of left-hand-side length at least `2`, and every non-`ε` rule has
`|top| ≤ |bottom|`. -/
private structure StartIsolated (G : PhraseStructureGrammar T) : Prop where
  nc : G.IsNoncontracting
  noInitRhs : ∀ d ∈ G.rules, Symbol.nonterminal G.initial ∉ d.bottom
  noInitLong : ∀ d ∈ G.rules, 2 ≤ d.top.length → Symbol.nonterminal G.initial ∉ d.top
  noInitShort : ∀ d ∈ G.rules, d.top = [Symbol.nonterminal G.initial] →
    d.bottom = [] ∨ d.bottom.length ≥ 1

@[reducible] private noncomputable def freshInitial (G : PhraseStructureGrammar T) :
    PhraseStructureGrammar T :=
  open Classical in
  let kept := (G.rules.filter fun d => decide (d.top.length ≤ d.bottom.length)).map
    (mapDom Option.some)
  let startRule : Domino (Symbol T (Option G.NT)) :=
    ⟨[.nonterminal none], [.nonterminal (some G.initial)]⟩
  let epsRules : List (Domino (Symbol T (Option G.NT))) :=
    if ⟨[.nonterminal G.initial], []⟩ ∈ G.rules then [⟨[.nonterminal none], []⟩] else []
  { NT := Option G.NT
    finiteNT := by
      have := G.finiteNT
      exact Finite.of_injective
        (fun x : Option G.NT => match x with | none => Sum.inl () | some n => Sum.inr n)
        (fun a b h => by cases a <;> cases b <;> simp_all)
    initial := none
    rules := epsRules ++ startRule :: kept
    hasNonterminal := by
      intro d hd
      simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_filter,
        decide_eq_true_eq, epsRules, startRule, kept] at hd
      rcases hd with heps | rfl | ⟨d₀, ⟨hd₀, _⟩, rfl⟩
      · split_ifs at heps with h
        · simp only [List.mem_singleton] at heps
          rw [heps]
          exact ⟨none, by simp⟩
        · cases heps
      · exact ⟨none, by simp⟩
      · obtain ⟨n, hn⟩ := G.hasNonterminal d₀ hd₀
        exact ⟨some n, List.mem_map.mpr ⟨.nonterminal n, hn, rfl⟩⟩ }

private theorem mem_freshInitial_rules {G : PhraseStructureGrammar T}
    {d : Domino (Symbol T (Option G.NT))} :
    d ∈ (freshInitial G).rules ↔
      (d = ⟨[.nonterminal none], []⟩ ∧ ⟨[.nonterminal G.initial], []⟩ ∈ G.rules) ∨
      d = ⟨[.nonterminal none], [.nonterminal (some G.initial)]⟩ ∨
      ∃ d₀ ∈ G.rules, d₀.top.length ≤ d₀.bottom.length ∧ mapDom Option.some d₀ = d := by
  classical
  change d ∈ (if ⟨[.nonterminal G.initial], []⟩ ∈ G.rules then
      [⟨[.nonterminal none], []⟩] else []) ++
    ⟨[.nonterminal none], [.nonterminal (some G.initial)]⟩ ::
      (G.rules.filter fun d => decide (d.top.length ≤ d.bottom.length)).map (mapDom Option.some) ↔ _
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (heps | rfl | ⟨d₀, ⟨hd₀, hlen⟩, rfl⟩)
    · split_ifs at heps with h
      · exact Or.inl ⟨List.mem_singleton.mp heps, h⟩
      · cases heps
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨d₀, hd₀, hlen, rfl⟩)
  · rintro (⟨rfl, h⟩ | rfl | ⟨d₀, hd₀, hlen, rfl⟩)
    · exact Or.inl (by simp [h])
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨d₀, ⟨hd₀, hlen⟩, rfl⟩)

private theorem freshInitial_startIsolated (G : PhraseStructureGrammar T) :
    StartIsolated (freshInitial G) := by
  have hnoRhs : ∀ d ∈ (freshInitial G).rules,
      Symbol.nonterminal (freshInitial G).initial ∉ d.bottom := by
    intro d hd
    rcases mem_freshInitial_rules.mp hd with ⟨rfl, _⟩ | rfl | ⟨d₀, -, -, rfl⟩
    · simp
    · simp [freshInitial]
    · intro hmem
      obtain ⟨x, -, hx⟩ := List.mem_map.mp hmem
      cases x <;> simp [mapSym, freshInitial] at hx
  refine ⟨⟨?_, fun _ => hnoRhs⟩, hnoRhs, ?_, ?_⟩
  · intro d hd
    rcases mem_freshInitial_rules.mp hd with ⟨rfl, _⟩ | rfl | ⟨d₀, -, hlen, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl le_rfl
    · exact Or.inl (by simpa [mapDom] using hlen)
  · intro d hd hlen
    rcases mem_freshInitial_rules.mp hd with ⟨rfl, _⟩ | rfl | ⟨d₀, -, -, rfl⟩
    · simp at hlen
    · simp at hlen
    · intro hmem
      obtain ⟨x, -, hx⟩ := List.mem_map.mp hmem
      cases x <;> simp [mapSym, freshInitial] at hx
  · intro d hd htop
    rcases mem_freshInitial_rules.mp hd with ⟨rfl, _⟩ | rfl | ⟨d₀, -, -, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (by simp)
    · have : Symbol.nonterminal (none : Option G.NT) ∈ (mapDom Option.some d₀).top := by
        rw [htop]; simp [freshInitial]
      obtain ⟨x, -, hx⟩ := List.mem_map.mp this
      cases x <;> simp [mapSym] at hx

private theorem freshInitial_language {G : PhraseStructureGrammar T} (hG : G.IsNoncontracting) :
    (freshInitial G).language = G.language := by
  have hSI := freshInitial_startIsolated G
  ext w
  cases w with
  | nil =>
    rw [hSI.nc.mem_language_nil_iff, hG.mem_language_nil_iff]
    constructor
    · intro hd
      rcases mem_freshInitial_rules.mp hd with ⟨_, h⟩ | hstart | ⟨d₀, -, -, hd₀⟩
      · exact h
      · cases hstart
      · have hmem : Symbol.nonterminal (none : Option G.NT) ∈ (mapDom Option.some d₀).top := by
          rw [hd₀]; simp [freshInitial]
        obtain ⟨x, -, hx⟩ := List.mem_map.mp hmem
        cases x <;> simp [mapSym] at hx
    · intro h
      exact mem_freshInitial_rules.mpr (Or.inl ⟨rfl, h⟩)
  | cons a rest =>
    set w := a :: rest
    have hw : w ≠ [] := List.cons_ne_nil a rest
    constructor
    · intro hder
      have hnc := hSI.nc.derives_noncontracting_of_ne_nil (by simp [w]) hder
      rcases ReflTransGen.cases_head hnc with hnil | ⟨u, hstep, hrest⟩
      · have : Symbol.nonterminal (freshInitial G).initial ∈ w.map Symbol.terminal := by
          rw [← hnil]; simp
        obtain ⟨b, -, hb⟩ := List.mem_map.mp this
        cases hb
      · obtain ⟨p, d, s, ⟨hd, hlen⟩, heq, rfl⟩ := hstep
        have hpos : 0 < d.top.length := by
          obtain ⟨_, hn⟩ := (freshInitial G).hasNonterminal d hd
          exact List.length_pos_of_mem hn
        have hle := congrArg List.length heq
        simp only [List.length_singleton, List.length_append] at hle
        have hp : p = [] := List.length_eq_zero_iff.mp (by omega)
        have hs : s = [] := List.length_eq_zero_iff.mp (by omega)
        subst hp hs
        simp only [List.nil_append, List.append_nil] at heq hrest
        have hdbot : d.bottom = [.nonterminal (some G.initial)] := by
          rcases mem_freshInitial_rules.mp hd with ⟨rfl, _⟩ | rfl | ⟨d₀, -, -, rfl⟩
          · simp at hlen
          · rfl
          · have hmem : Symbol.nonterminal (none : Option G.NT) ∈ (mapDom Option.some d₀).top := by
              rw [← heq]; simp
            obtain ⟨x, -, hx⟩ := List.mem_map.mp hmem
            cases x <;> simp [mapSym] at hx
        rw [hdbot] at hrest
        have hlift : ∀ u v, ReflTransGen (freshInitial G).ProducesNoncontracting
            (u.map (mapSym Option.some)) v →
            ∃ v₀, v = v₀.map (mapSym Option.some) ∧ G.Derives u v₀ := by
          intro u v h
          induction h with
          | refl => exact ⟨u, rfl, ReflTransGen.refl⟩
          | @tail b c _ hs' ih =>
            obtain ⟨u₀, rfl, hder₀⟩ := ih
            obtain ⟨p', d', s', ⟨hd', _⟩, htop', rfl⟩ := hs'
            rcases mem_freshInitial_rules.mp hd' with ⟨rfl, _⟩ | rfl | ⟨d₀, hd₀, _, rfl⟩
            · exfalso
              have hmem : Symbol.nonterminal (none : Option G.NT) ∈
                  u₀.map (mapSym Option.some) := by rw [htop']; simp
              obtain ⟨x, -, hx⟩ := List.mem_map.mp hmem
              cases x <;> simp [mapSym] at hx
            · exfalso
              have hmem : Symbol.nonterminal (none : Option G.NT) ∈
                  u₀.map (mapSym Option.some) := by rw [htop']; simp
              obtain ⟨x, -, hx⟩ := List.mem_map.mp hmem
              cases x <;> simp [mapSym] at hx
            · have hinj := mapSym_injective (T := T) (Option.some_injective G.NT)
              have hsplit : ∃ p₀ s₀, p' = p₀.map (mapSym Option.some) ∧
                  s' = s₀.map (mapSym Option.some) ∧ u₀ = p₀ ++ d₀.top ++ s₀ := by
                have hp_len : p'.length ≤ u₀.length := by
                  have := congrArg List.length htop'; simp [mapDom] at this; omega
                refine ⟨u₀.take p'.length, u₀.drop (p'.length + d₀.top.length), ?_, ?_, ?_⟩
                · have := congrArg (List.take p'.length) htop'
                  simpa [List.take_append_of_le_length, List.map_take] using this.symm
                · have := congrArg (List.drop (p'.length + d₀.top.length)) htop'
                  simpa [List.drop_append_of_le_length, List.map_drop, List.append_assoc, mapDom]
                    using this.symm
                · apply List.map_injective_iff.mpr hinj
                  rw [List.map_append, List.map_append, htop']
                  have h1 := congrArg (List.take p'.length) htop'
                  have h2 := congrArg (List.drop (p'.length + d₀.top.length)) htop'
                  simp only [List.map_take, List.map_drop]
                  rw [h1, h2]
                  simp [List.append_assoc, mapDom]
              obtain ⟨p₀, s₀, rfl, rfl, rfl⟩ := hsplit
              refine ⟨p₀ ++ d₀.bottom ++ s₀, by simp [mapDom],
                hder₀.tail ⟨p₀, d₀, s₀, hd₀, rfl, rfl⟩⟩
        obtain ⟨v₀, hv₀, hder₀⟩ := hlift [.nonterminal G.initial] (w.map Symbol.terminal) hrest
        have hv₀' : w.map (Symbol.terminal (N := Option G.NT)) = v₀.map (mapSym Option.some) := hv₀
        rw [← map_mapSym_terminal Option.some] at hv₀'
        have hv : v₀ = w.map Symbol.terminal :=
          (List.map_injective_iff.mpr (mapSym_injective (Option.some_injective G.NT)) hv₀').symm
        change G.Derives [.nonterminal G.initial] (w.map Symbol.terminal)
        rwa [← hv]
    · intro hder
      have hnc := hG.derives_noncontracting_of_ne_nil (by simp [w]) hder
      have hstart : (freshInitial G).Produces [.nonterminal none] [.nonterminal (some G.initial)] :=
        ⟨[], ⟨[.nonterminal none], [.nonterminal (some G.initial)]⟩, [],
          mem_freshInitial_rules.mpr (Or.inr (Or.inl rfl)), rfl, rfl⟩
      have hbody : (freshInitial G).Derives [.nonterminal (some G.initial)]
          ((w.map Symbol.terminal).map (mapSym Option.some)) := by
        refine ReflTransGen.lift (List.map (mapSym Option.some)) (fun u v h => ?_) _ _ hnc
        obtain ⟨p, d, s, ⟨hd, hlen⟩, rfl, rfl⟩ := h
        exact ⟨p.map (mapSym Option.some), mapDom Option.some d, s.map (mapSym Option.some),
          mem_freshInitial_rules.mpr (Or.inr (Or.inr ⟨d, hd, hlen, rfl⟩)),
          by simp [mapDom], by simp [mapDom]⟩
      have hfull := ReflTransGen.head hstart hbody
      rw [map_mapSym_terminal Option.some] at hfull
      exact hfull

/-! ### Stage 2: Isolate terminals from left-hand sides of length `≥ 2` -/

private def symTerminals {N : Type*} : Symbol T N → List T
  | .terminal a => [a]
  | .nonterminal _ => []

private def usedTerminals (G : PhraseStructureGrammar T) : List T :=
  G.rules.flatMap fun d => d.top.flatMap symTerminals ++ d.bottom.flatMap symTerminals

private theorem mem_usedTerminals_of_top {G : PhraseStructureGrammar T}
    {d : Domino (Symbol T G.NT)} (hd : d ∈ G.rules) {a : T}
    (ha : Symbol.terminal a ∈ d.top) : a ∈ usedTerminals G :=
  List.mem_flatMap.mpr ⟨d, hd, List.mem_append_left _
    (List.mem_flatMap.mpr ⟨.terminal a, ha, by simp [symTerminals]⟩)⟩

private theorem mem_usedTerminals_of_bottom {G : PhraseStructureGrammar T}
    {d : Domino (Symbol T G.NT)} (hd : d ∈ G.rules) {a : T}
    (ha : Symbol.terminal a ∈ d.bottom) : a ∈ usedTerminals G :=
  List.mem_flatMap.mpr ⟨d, hd, List.mem_append_right _
    (List.mem_flatMap.mpr ⟨.terminal a, ha, by simp [symTerminals]⟩)⟩

private noncomputable def termIdx (G : PhraseStructureGrammar T) (a : T)
    (ha : a ∈ usedTerminals G) : Fin (usedTerminals G).length :=
  Classical.choose (List.mem_iff_get.mp ha)

private theorem get_termIdx (G : PhraseStructureGrammar T) {a : T}
    (ha : a ∈ usedTerminals G) : (usedTerminals G)[(termIdx G a ha).val] = a :=
  Classical.choose_spec (List.mem_iff_get.mp ha)

private noncomputable def wrapSym (G : PhraseStructureGrammar T) :
    (s : Symbol T G.NT) → (∀ a, s = .terminal a → a ∈ usedTerminals G) →
      Symbol T (G.NT ⊕ Fin (usedTerminals G).length)
  | .terminal a, h => .nonterminal (.inr (termIdx G a (h a rfl)))
  | .nonterminal n, _ => .nonterminal (.inl n)

private noncomputable def wrapList (G : PhraseStructureGrammar T) (xs : List (Symbol T G.NT))
    (h : ∀ a, Symbol.terminal a ∈ xs → a ∈ usedTerminals G) :
    List (Symbol T (G.NT ⊕ Fin (usedTerminals G).length)) :=
  xs.attach.map fun ⟨s, hs⟩ => wrapSym G s fun a ha => h a (ha ▸ hs)

private theorem length_wrapList (G : PhraseStructureGrammar T) (xs : List (Symbol T G.NT))
    (h : ∀ a, Symbol.terminal a ∈ xs → a ∈ usedTerminals G) :
    (wrapList G xs h).length = xs.length := by
  simp [wrapList]

private def eraseWrap (G : PhraseStructureGrammar T) :
    Symbol T (G.NT ⊕ Fin (usedTerminals G).length) → Symbol T G.NT
  | .terminal a => .terminal a
  | .nonterminal (.inl n) => .nonterminal n
  | .nonterminal (.inr i) => .terminal (usedTerminals G)[i]

private theorem map_eraseWrap_wrapList (G : PhraseStructureGrammar T) (xs : List (Symbol T G.NT))
    (h : ∀ a, Symbol.terminal a ∈ xs → a ∈ usedTerminals G) :
    (wrapList G xs h).map (eraseWrap G) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [wrapList, List.attach_cons, List.map_cons, List.map_map]
    congr 1
    · cases x with
      | terminal a => simp [wrapSym, eraseWrap, get_termIdx]
      | nonterminal n => rfl
    · exact by
        simpa only [wrapList, List.map_map, Function.comp_def] using
          ih fun a ha => h a (List.mem_cons_of_mem _ ha)

private theorem wrapList_cons (G : PhraseStructureGrammar T) (x : Symbol T G.NT)
    (xs : List (Symbol T G.NT)) (h : ∀ a, Symbol.terminal a ∈ x :: xs → a ∈ usedTerminals G) :
    wrapList G (x :: xs) h =
      wrapSym G x (fun a ha => h a (by simp [ha])) ::
      wrapList G xs (fun a ha => h a (List.mem_cons_of_mem _ ha)) := by
  simp only [wrapList, List.attach_cons, List.map_cons, List.map_map]
  rfl

@[reducible] private noncomputable def isolateTerminals (G : PhraseStructureGrammar T) :
    PhraseStructureGrammar T where
  NT := G.NT ⊕ Fin (usedTerminals G).length
  finiteNT := by have := G.finiteNT; exact inferInstance
  initial := .inl G.initial
  rules :=
    (G.rules.attach.map fun ⟨d, hd⟩ =>
      ⟨wrapList G d.top fun _ ha => mem_usedTerminals_of_top hd ha,
       wrapList G d.bottom fun _ ha => mem_usedTerminals_of_bottom hd ha⟩) ++
    ((List.finRange (usedTerminals G).length).map fun i =>
      Domino.mk [.nonterminal (.inr i)] [.terminal (usedTerminals G)[i]])
  hasNonterminal := by
    intro d hd
    simp only [List.mem_append, List.mem_map, List.mem_attach, List.mem_finRange,
      true_and, Subtype.exists] at hd
    rcases hd with ⟨d₀, hd₀, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨n, hn⟩ := G.hasNonterminal d₀ hd₀
      refine ⟨.inl n, ?_⟩
      simp only [wrapList, List.mem_map, List.mem_attach, true_and, Subtype.exists]
      exact ⟨.nonterminal n, hn, rfl⟩
    · refine ⟨.inr i, ?_⟩
      exact List.mem_singleton_self _

private theorem mem_isolateTerminals_rules {G : PhraseStructureGrammar T}
    {d : Domino (Symbol T (G.NT ⊕ Fin (usedTerminals G).length))} :
    d ∈ (isolateTerminals G).rules ↔
      (∃ (d₀ : Domino (Symbol T G.NT)) (hd₀ : d₀ ∈ G.rules),
        ⟨wrapList G d₀.top fun _ ha => mem_usedTerminals_of_top hd₀ ha,
         wrapList G d₀.bottom fun _ ha => mem_usedTerminals_of_bottom hd₀ ha⟩ = d) ∨
      ∃ i : Fin (usedTerminals G).length,
        ⟨[.nonterminal (.inr i)], [.terminal (usedTerminals G)[i]]⟩ = d := by
  change d ∈ (G.rules.attach.map fun ⟨d₀, hd₀⟩ =>
      ⟨wrapList G d₀.top fun _ ha => mem_usedTerminals_of_top hd₀ ha,
       wrapList G d₀.bottom fun _ ha => mem_usedTerminals_of_bottom hd₀ ha⟩) ++
    ((List.finRange (usedTerminals G).length).map fun i =>
      Domino.mk [.nonterminal (.inr i)] [.terminal (usedTerminals G)[i]]) ↔ _
  simp only [List.mem_append, List.mem_map, List.mem_attach, List.mem_finRange,
    true_and, Subtype.exists]

/-- A start-isolated grammar whose length-`≥ 2` left-hand sides contain only nonterminals. -/
private structure TermIsolated (G : PhraseStructureGrammar T) : Prop extends StartIsolated G where
  ntOnlyLong : ∀ d ∈ G.rules, 2 ≤ d.top.length → ∀ x ∈ d.top, ∃ n, x = Symbol.nonterminal n

private theorem isolateTerminals_termIsolated {G : PhraseStructureGrammar T}
    (hG : StartIsolated G) : TermIsolated (isolateTerminals G) := by
  have hnoRhs : ∀ d ∈ (isolateTerminals G).rules,
      Symbol.nonterminal (.inl G.initial) ∉ d.bottom := by
    intro d hd
    rcases mem_isolateTerminals_rules.mp hd with ⟨d₀, hd₀, rfl⟩ | ⟨i, rfl⟩
    · intro hmem
      simp only [wrapList, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hmem
      obtain ⟨s, hs, hsEq⟩ := hmem
      cases s with
      | terminal _ => cases hsEq
      | nonterminal n =>
        simp only [wrapSym, Symbol.nonterminal.injEq, Sum.inl.injEq] at hsEq
        exact hG.noInitRhs d₀ hd₀ (hsEq ▸ hs)
    · simp
  refine ⟨⟨⟨?_, fun _ => hnoRhs⟩, hnoRhs, ?_, ?_⟩, ?_⟩
  · intro d hd
    rcases mem_isolateTerminals_rules.mp hd with ⟨d₀, hd₀, rfl⟩ | ⟨i, rfl⟩
    · rcases hG.nc.1 d₀ hd₀ with hlen | ⟨htop, hbot⟩
      · exact Or.inl (by simpa [length_wrapList] using hlen)
      · right
        cases d₀ with
        | mk t b =>
          dsimp only at htop hbot
          subst htop hbot
          exact ⟨rfl, rfl⟩
    · exact Or.inl le_rfl
  · intro d hd hlen hmem
    rcases mem_isolateTerminals_rules.mp hd with ⟨d₀, hd₀, rfl⟩ | ⟨i, rfl⟩
    · rw [length_wrapList] at hlen
      simp only [wrapList, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hmem
      obtain ⟨s, hs, hsEq⟩ := hmem
      cases s with
      | terminal _ => cases hsEq
      | nonterminal n =>
        simp only [wrapSym, Symbol.nonterminal.injEq, Sum.inl.injEq] at hsEq
        exact hG.noInitLong d₀ hd₀ hlen (hsEq ▸ hs)
    · simp at hlen
  · intro d hd htop
    rcases mem_isolateTerminals_rules.mp hd with ⟨d₀, hd₀, rfl⟩ | ⟨i, rfl⟩
    · have h1 : d₀.top = [.nonterminal G.initial] := by
        have := congrArg (List.map (eraseWrap G)) htop
        rw [map_eraseWrap_wrapList] at this
        simpa [eraseWrap, isolateTerminals] using this
      rcases hG.noInitShort d₀ hd₀ h1 with hbot | hge
      · exact Or.inl (by simp [wrapList, hbot])
      · exact Or.inr (by simpa [length_wrapList] using hge)
    · cases htop
  · intro d hd hlen x hx
    rcases mem_isolateTerminals_rules.mp hd with ⟨d₀, hd₀, rfl⟩ | ⟨i, rfl⟩
    · simp only [wrapList, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hx
      obtain ⟨s, -, rfl⟩ := hx
      cases s with
      | terminal a => exact ⟨.inr _, rfl⟩
      | nonterminal n => exact ⟨.inl n, rfl⟩
    · simp at hlen

private theorem isolateTerminals_language (G : PhraseStructureGrammar T) :
    (isolateTerminals G).language = G.language := by
  ext w
  constructor
  · intro hder
    have hmap : ∀ u v, (isolateTerminals G).Derives u v →
        G.Derives (u.map (eraseWrap G)) (v.map (eraseWrap G)) := by
      intro u v h
      induction h with
      | refl => exact ReflTransGen.refl
      | @tail b c _ hstep ih =>
        obtain ⟨p, d, s, hd, rfl, rfl⟩ := hstep
        rcases mem_isolateTerminals_rules.mp hd with ⟨d₀, hd₀, rfl⟩ | ⟨i, rfl⟩
        · refine ih.tail ⟨p.map (eraseWrap G), d₀, s.map (eraseWrap G), hd₀, ?_, ?_⟩
          · simp [map_eraseWrap_wrapList]
          · simp [map_eraseWrap_wrapList]
        · simpa [eraseWrap] using ih
    have h := hmap _ _ hder
    have hw : (w.map Symbol.terminal).map (eraseWrap G) = w.map Symbol.terminal := by
      simp [eraseWrap]
    change G.Derives [.nonterminal G.initial] (w.map Symbol.terminal)
    simpa [isolateTerminals, eraseWrap, hw] using h
  · intro hder
    have hterms : ∀ u, G.Derives [.nonterminal G.initial] u →
        ∀ a, Symbol.terminal a ∈ u → a ∈ usedTerminals G := by
      intro u hu
      induction hu with
      | refl => intro a ha; simp at ha
      | @tail b c _ hstep ih =>
        obtain ⟨p, d, s, hd, rfl, rfl⟩ := hstep
        intro a ha
        simp only [List.mem_append] at ha
        rcases ha with (hp | hbot) | hs
        · exact ih a (by simp [hp])
        · exact mem_usedTerminals_of_bottom hd hbot
        · exact ih a (by simp [hs])
    have hlift : ∀ u (hu : ∀ a, Symbol.terminal a ∈ u → a ∈ usedTerminals G),
        G.Derives [.nonterminal G.initial] u →
        (isolateTerminals G).Derives [.nonterminal (.inl G.initial)] (wrapList G u hu) := by
      intro u hu h
      induction h with
      | refl => exact ReflTransGen.refl
      | @tail b c hprev hstep ih =>
        obtain ⟨p, d, s, hd, rfl, rfl⟩ := hstep
        have hb : ∀ a, Symbol.terminal a ∈ p ++ d.top ++ s → a ∈ usedTerminals G :=
          hterms _ hprev
        have hp : ∀ a, Symbol.terminal a ∈ p → a ∈ usedTerminals G := fun a ha =>
          hb a (by simp [ha])
        have hs : ∀ a, Symbol.terminal a ∈ s → a ∈ usedTerminals G := fun a ha =>
          hb a (by simp [ha])
        have hpt : ∀ a, Symbol.terminal a ∈ p ++ d.top → a ∈ usedTerminals G := fun a ha =>
          hb a (List.mem_append_left _ ha)
        have hpb : ∀ a, Symbol.terminal a ∈ p ++ d.bottom → a ∈ usedTerminals G := fun a ha =>
          hu a (List.mem_append_left _ ha)
        have hwrapEq : ∀ (xs ys : List (Symbol T G.NT)) hx hy hxy,
            wrapList G (xs ++ ys) hxy = wrapList G xs hx ++ wrapList G ys hy := by
          intro xs ys hx hy hxy
          induction xs with
          | nil => rfl
          | cons x xs ihxs =>
            simp only [wrapList, List.cons_append, List.attach_cons, List.map_cons, List.map_map]
            congr 1
            exact ihxs (fun a ha => hx a (List.mem_cons_of_mem _ ha))
              (fun a ha => hxy a (List.mem_cons_of_mem _ ha))
        have hstep' : (isolateTerminals G).Produces
            (wrapList G (p ++ d.top ++ s) hb) (wrapList G (p ++ d.bottom ++ s) hu) := by
          refine ⟨wrapList G p hp, ⟨wrapList G d.top (fun _ ha => mem_usedTerminals_of_top hd ha),
            wrapList G d.bottom (fun _ ha => mem_usedTerminals_of_bottom hd ha)⟩,
            wrapList G s hs, mem_isolateTerminals_rules.mpr (Or.inl ⟨d, hd, rfl⟩), ?_, ?_⟩
          · rw [hwrapEq (p ++ d.top) s hpt hs hb,
              hwrapEq p d.top hp (fun _ ha => mem_usedTerminals_of_top hd ha) hpt]
          · rw [hwrapEq (p ++ d.bottom) s hpb hs hu,
              hwrapEq p d.bottom hp (fun _ ha => mem_usedTerminals_of_bottom hd ha) hpb]
        exact (ih hb).tail hstep'
    have hwTerms : ∀ a, Symbol.terminal a ∈ w.map Symbol.terminal → a ∈ usedTerminals G :=
      hterms _ hder
    refine (hlift _ hwTerms hder).trans ?_
    have hunwrap : ∀ (v : List T) (hv : ∀ a, Symbol.terminal a ∈ v.map Symbol.terminal →
        a ∈ usedTerminals G),
        (isolateTerminals G).Derives (wrapList G (v.map Symbol.terminal) hv)
          (v.map Symbol.terminal) := by
      intro v hv
      induction v with
      | nil => exact ReflTransGen.refl
      | cons a v ih =>
        have ha : a ∈ usedTerminals G := hv a (by simp)
        have hv' : ∀ b, Symbol.terminal b ∈ v.map Symbol.terminal → b ∈ usedTerminals G :=
          fun b hb => hv b (by simp only [List.map_cons, List.mem_cons]; exact Or.inr hb)
        have hv1 : ∀ b, Symbol.terminal b ∈ .terminal a :: v.map Symbol.terminal →
            b ∈ usedTerminals G := fun b hb => by
          simpa only [List.map_cons] using hv b (by simpa only [List.map_cons] using hb)
        have hcons : wrapList G ((a :: v).map Symbol.terminal) hv =
            .nonterminal (.inr (termIdx G a ha)) :: wrapList G (v.map Symbol.terminal) hv' := by
          change wrapList G (.terminal a :: v.map Symbol.terminal) hv1 = _
          rw [wrapList_cons]
          rfl
        rw [hcons, List.map_cons]
        have h1 : (isolateTerminals G).Produces
            (.nonterminal (.inr (termIdx G a ha)) :: wrapList G (v.map Symbol.terminal) hv')
            (.terminal a :: wrapList G (v.map Symbol.terminal) hv') := by
          refine ⟨[], ⟨[.nonterminal (.inr (termIdx G a ha))], [.terminal a]⟩,
            wrapList G (v.map Symbol.terminal) hv', ?_, rfl, rfl⟩
          exact mem_isolateTerminals_rules.mpr
            (Or.inr ⟨termIdx G a ha, by simp [get_termIdx]⟩)
        exact ReflTransGen.head h1 (reflTransGen_rewrites_append_left (ih hv') [.terminal a])
    exact hunwrap w hwTerms

/-! ### Stage 3: Reduce left-hand-side lengths to at most `2` -/

private def lhsExcess (G : PhraseStructureGrammar T) : ℕ :=
  (G.rules.map fun d => d.top.length - 2).sum

private inductive SplitBlock (T N : Type*) where
  | orig (s : Symbol T N)
  | pairAB
  | pairAC

private def decodeSplitBlock {N : Type*} : SplitBlock T N → List (Symbol T (N ⊕ Fin 3))
  | .orig s => [mapSym Sum.inl s]
  | .pairAB => [.nonterminal (.inr 0), .nonterminal (.inr 1)]
  | .pairAC => [.nonterminal (.inr 0), .nonterminal (.inr 2)]

private def evalSplitBlock {N : Type*} (x₁ x₂ y₁ y₂ : Symbol T N) :
    SplitBlock T N → List (Symbol T N)
  | .orig s => [s]
  | .pairAB => [x₁, x₂]
  | .pairAC => [y₁, y₂]

private theorem flatMap_decodeSplitBlock_map_orig {N : Type*} (u : List (Symbol T N)) :
    (u.map SplitBlock.orig).flatMap decodeSplitBlock = u.map (mapSym Sum.inl) := by
  induction u with
  | nil => rfl
  | cons x xs ih => simp [decodeSplitBlock, ih]

private theorem flatMap_evalSplitBlock_map_orig {N : Type*} (x₁ x₂ y₁ y₂ : Symbol T N)
    (u : List (Symbol T N)) :
    (u.map SplitBlock.orig).flatMap (evalSplitBlock x₁ x₂ y₁ y₂) = u := by
  induction u with
  | nil => rfl
  | cons x xs ih => simp [evalSplitBlock, ih]

private theorem splitBlocks_of_eq_append_map {N : Type*}
    {bs : List (SplitBlock T N)} {p s : List (Symbol T (N ⊕ Fin 3))} {u : List (Symbol T N)}
    (hu : u ≠ [])
    (heq : bs.flatMap decodeSplitBlock = p ++ u.map (mapSym Sum.inl) ++ s) :
    ∃ b₁ b₂, bs = b₁ ++ u.map SplitBlock.orig ++ b₂ ∧
      p = b₁.flatMap decodeSplitBlock ∧ s = b₂.flatMap decodeSplitBlock := by
  induction bs generalizing p u with
  | nil =>
    have h1 := congrArg List.length heq
    have h2 := List.length_pos_of_ne_nil hu
    simp only [List.flatMap_nil, List.length_nil, List.length_append, List.length_map] at h1
    omega
  | cons b bs ih =>
    cases p with
    | nil =>
      cases b with
      | orig x =>
        cases u with
        | nil => exact absurd rfl hu
        | cons u₀ us =>
          simp only [List.flatMap_cons, decodeSplitBlock, List.nil_append, List.cons_append,
            List.map_cons, List.cons.injEq] at heq
          obtain ⟨hx, hrest⟩ := heq
          have hx' : x = u₀ := mapSym_injective Sum.inl_injective hx
          subst hx'
          cases us with
          | nil =>
            exact ⟨[], bs, rfl, rfl, by simpa using hrest.symm⟩
          | cons u₁ us' =>
            obtain ⟨b₁, b₂, hcat, hp1, hs1⟩ := ih (p := []) (u := u₁ :: us')
              (List.cons_ne_nil _ _) (by simpa using hrest)
            have hb₁ : b₁ = [] := by
              cases b₁ with
              | nil => rfl
              | cons b' _ => cases b' <;> simp [decodeSplitBlock] at hp1
            subst hb₁
            exact ⟨[], b₂, by simpa using hcat, rfl, hs1⟩
      | pairAB =>
        cases u with
        | nil => exact absurd rfl hu
        | cons u₀ _ =>
          simp only [List.flatMap_cons, decodeSplitBlock, List.nil_append, List.cons_append,
            List.map_cons, List.cons.injEq] at heq
          cases u₀ <;> simp [mapSym] at heq
      | pairAC =>
        cases u with
        | nil => exact absurd rfl hu
        | cons u₀ _ =>
          simp only [List.flatMap_cons, decodeSplitBlock, List.nil_append, List.cons_append,
            List.map_cons, List.cons.injEq] at heq
          cases u₀ <;> simp [mapSym] at heq
    | cons p₀ ps =>
      cases b with
      | orig x =>
        simp only [List.flatMap_cons, decodeSplitBlock, List.cons_append, List.nil_append,
          List.cons.injEq] at heq
        obtain ⟨rfl, hrest⟩ := heq
        obtain ⟨b₁, b₂, hcat, hp1, hs1⟩ := ih hu hrest
        exact ⟨.orig x :: b₁, b₂, by simp [hcat], by simp [decodeSplitBlock, hp1], hs1⟩
      | pairAB =>
        cases ps with
        | nil =>
          cases u with
          | nil => exact absurd rfl hu
          | cons u₀ _ =>
            simp only [List.flatMap_cons, decodeSplitBlock, List.cons_append, List.nil_append,
              List.map_cons, List.cons.injEq] at heq
            cases u₀ <;> simp [mapSym] at heq
        | cons p₁ ps' =>
          simp only [List.flatMap_cons, decodeSplitBlock, List.cons_append, List.nil_append,
            List.cons.injEq] at heq
          obtain ⟨rfl, rfl, hrest⟩ := heq
          obtain ⟨b₁, b₂, hcat, hp1, hs1⟩ := ih hu hrest
          exact ⟨.pairAB :: b₁, b₂, by simp [hcat], by simp [decodeSplitBlock, hp1], hs1⟩
      | pairAC =>
        cases ps with
        | nil =>
          cases u with
          | nil => exact absurd rfl hu
          | cons u₀ _ =>
            simp only [List.flatMap_cons, decodeSplitBlock, List.cons_append, List.nil_append,
              List.map_cons, List.cons.injEq] at heq
            cases u₀ <;> simp [mapSym] at heq
        | cons p₁ ps' =>
          simp only [List.flatMap_cons, decodeSplitBlock, List.cons_append, List.nil_append,
            List.cons.injEq] at heq
          obtain ⟨rfl, rfl, hrest⟩ := heq
          obtain ⟨b₁, b₂, hcat, hp1, hs1⟩ := ih hu hrest
          exact ⟨.pairAC :: b₁, b₂, by simp [hcat], by simp [decodeSplitBlock, hp1], hs1⟩

private theorem splitBlocks_of_eq_append_B {N : Type*}
    {bs : List (SplitBlock T N)} {p s : List (Symbol T (N ⊕ Fin 3))} {u : List (Symbol T N)}
    (heq : bs.flatMap decodeSplitBlock =
      p ++ (.nonterminal (.inr 1) :: u.map (mapSym Sum.inl)) ++ s) :
    ∃ b₁ b₂, bs = b₁ ++ .pairAB :: u.map SplitBlock.orig ++ b₂ ∧
      p = b₁.flatMap decodeSplitBlock ++ [.nonterminal (.inr 0)] ∧
      s = b₂.flatMap decodeSplitBlock := by
  induction bs generalizing p with
  | nil => simp at heq
  | cons b bs ih =>
    cases p with
    | nil =>
      cases b with
      | orig x =>
        simp only [List.flatMap_cons, decodeSplitBlock, List.nil_append, List.cons_append,
          List.cons.injEq] at heq
        cases x <;> simp [mapSym] at heq
      | pairAB | pairAC =>
        simp [decodeSplitBlock] at heq
    | cons p₀ ps =>
      cases b with
      | orig x =>
        simp only [List.flatMap_cons, decodeSplitBlock, List.cons_append, List.nil_append,
          List.cons.injEq] at heq
        obtain ⟨rfl, hrest⟩ := heq
        obtain ⟨b₁, b₂, hcat, hp1, hs1⟩ := ih hrest
        exact ⟨.orig x :: b₁, b₂, by simp [hcat], by simp [decodeSplitBlock, hp1], hs1⟩
      | pairAB =>
        cases ps with
        | nil =>
          simp only [List.flatMap_cons, decodeSplitBlock, List.cons_append, List.nil_append,
            List.cons.injEq] at heq
          obtain ⟨rfl, -, hrest⟩ := heq
          cases u with
          | nil => exact ⟨[], bs, rfl, rfl, by simpa using hrest.symm⟩
          | cons u₀ us =>
            obtain ⟨b₁, b₂, hcat, hp1, hs1⟩ := splitBlocks_of_eq_append_map (p := [])
              (u := u₀ :: us) (List.cons_ne_nil _ _) (by simpa using hrest)
            have hb₁ : b₁ = [] := by
              cases b₁ with
              | nil => rfl
              | cons b' _ => cases b' <;> simp [decodeSplitBlock] at hp1
            subst hb₁
            exact ⟨[], b₂, by simpa using hcat, rfl, hs1⟩
        | cons p₁ ps' =>
          simp only [List.flatMap_cons, decodeSplitBlock, List.cons_append, List.nil_append,
            List.cons.injEq] at heq
          obtain ⟨rfl, rfl, hrest⟩ := heq
          obtain ⟨b₁, b₂, hcat, hp1, hs1⟩ := ih hrest
          exact ⟨.pairAB :: b₁, b₂, by simp [hcat], by simp [decodeSplitBlock, hp1], hs1⟩
      | pairAC =>
        cases ps with
        | nil => simp [decodeSplitBlock] at heq
        | cons p₁ ps' =>
          simp only [List.flatMap_cons, decodeSplitBlock, List.cons_append, List.nil_append,
            List.cons.injEq] at heq
          obtain ⟨rfl, rfl, hrest⟩ := heq
          obtain ⟨b₁, b₂, hcat, hp1, hs1⟩ := ih hrest
          exact ⟨.pairAC :: b₁, b₂, by simp [hcat], by simp [decodeSplitBlock, hp1], hs1⟩

private theorem splitBlocks_of_eq_append_AC {N : Type*}
    {bs : List (SplitBlock T N)} {p s : List (Symbol T (N ⊕ Fin 3))}
    (heq : bs.flatMap decodeSplitBlock =
      p ++ [.nonterminal (.inr 0), .nonterminal (.inr 2)] ++ s) :
    ∃ b₁ b₂, bs = b₁ ++ [.pairAC] ++ b₂ ∧
      p = b₁.flatMap decodeSplitBlock ∧ s = b₂.flatMap decodeSplitBlock := by
  induction bs generalizing p with
  | nil => simp at heq
  | cons b bs ih =>
    cases p with
    | nil =>
      cases b with
      | orig x =>
        simp only [List.flatMap_cons, decodeSplitBlock, List.nil_append, List.cons_append,
          List.cons.injEq] at heq
        cases x <;> simp [mapSym] at heq
      | pairAB => simp [decodeSplitBlock] at heq
      | pairAC =>
        simp only [List.flatMap_cons, decodeSplitBlock, List.nil_append, List.cons_append,
          List.cons.injEq] at heq
        exact ⟨[], bs, rfl, rfl, heq.2.2.symm⟩
    | cons p₀ ps =>
      cases b with
      | orig x =>
        simp only [List.flatMap_cons, decodeSplitBlock, List.cons_append, List.nil_append,
          List.cons.injEq] at heq
        obtain ⟨rfl, hrest⟩ := heq
        obtain ⟨b₁, b₂, hcat, hp1, hs1⟩ := ih hrest
        exact ⟨.orig x :: b₁, b₂, by simp [hcat], by simp [decodeSplitBlock, hp1], hs1⟩
      | pairAB =>
        cases ps with
        | nil => simp [decodeSplitBlock] at heq
        | cons p₁ ps' =>
          simp only [List.flatMap_cons, decodeSplitBlock, List.cons_append, List.nil_append,
            List.cons.injEq] at heq
          obtain ⟨rfl, rfl, hrest⟩ := heq
          obtain ⟨b₁, b₂, hcat, hp1, hs1⟩ := ih hrest
          exact ⟨.pairAB :: b₁, b₂, by simp [hcat], by simp [decodeSplitBlock, hp1], hs1⟩
      | pairAC =>
        cases ps with
        | nil => simp [decodeSplitBlock] at heq
        | cons p₁ ps' =>
          simp only [List.flatMap_cons, decodeSplitBlock, List.cons_append, List.nil_append,
            List.cons.injEq] at heq
          obtain ⟨rfl, rfl, hrest⟩ := heq
          obtain ⟨b₁, b₂, hcat, hp1, hs1⟩ := ih hrest
          exact ⟨.pairAC :: b₁, b₂, by simp [hcat], by simp [decodeSplitBlock, hp1], hs1⟩

@[reducible] private def splitOneGrammar (G : PhraseStructureGrammar T)
    (before after : List (Domino (Symbol T G.NT)))
    (x₁ x₂ y₁ y₂ : Symbol T G.NT) (rest rhsRest : List (Symbol T G.NT))
    (hsplit : G.rules = before ++ ⟨x₁ :: x₂ :: rest, y₁ :: y₂ :: rhsRest⟩ :: after)
    (hnt : ∃ n, x₁ = .nonterminal n) : PhraseStructureGrammar T where
  NT := G.NT ⊕ Fin 3
  finiteNT := haveI := G.finiteNT; inferInstance
  initial := .inl G.initial
  rules :=
    let r₁ : Domino (Symbol T (G.NT ⊕ Fin 3)) :=
      ⟨[mapSym Sum.inl x₁, mapSym Sum.inl x₂], [.nonterminal (.inr 0), .nonterminal (.inr 1)]⟩
    let r₂ : Domino (Symbol T (G.NT ⊕ Fin 3)) :=
      ⟨.nonterminal (.inr 1) :: rest.map (mapSym Sum.inl),
       .nonterminal (.inr 2) :: rhsRest.map (mapSym Sum.inl)⟩
    let r₃ : Domino (Symbol T (G.NT ⊕ Fin 3)) :=
      ⟨[.nonterminal (.inr 0), .nonterminal (.inr 2)], [mapSym Sum.inl y₁, mapSym Sum.inl y₂]⟩
    (before ++ after).map (mapDom Sum.inl) ++ [r₁, r₂, r₃]
  hasNonterminal := by
    intro d hd
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with ⟨d₀, hd₀, rfl⟩ | rfl | rfl | rfl
    · have hd₀' : d₀ ∈ G.rules := by
        rw [hsplit]; simp only [List.mem_append, List.mem_cons]; tauto
      obtain ⟨n, hn⟩ := G.hasNonterminal d₀ hd₀'
      exact ⟨.inl n, List.mem_map.mpr ⟨.nonterminal n, hn, rfl⟩⟩
    · obtain ⟨n, rfl⟩ := hnt
      exact ⟨.inl n, by simp [mapSym]⟩
    · exact ⟨.inr 1, by simp⟩
    · exact ⟨.inr 0, by simp⟩

private theorem mem_splitOneGrammar_rules {G : PhraseStructureGrammar T}
    {before after : List (Domino (Symbol T G.NT))}
    {x₁ x₂ y₁ y₂ : Symbol T G.NT} {rest rhsRest : List (Symbol T G.NT)}
    {hsplit : G.rules = before ++ ⟨x₁ :: x₂ :: rest, y₁ :: y₂ :: rhsRest⟩ :: after}
    {hnt : ∃ n, x₁ = .nonterminal n} {d : Domino (Symbol T (G.NT ⊕ Fin 3))} :
    d ∈ (splitOneGrammar G before after x₁ x₂ y₁ y₂ rest rhsRest hsplit hnt).rules ↔
      (∃ d' ∈ before ++ after, mapDom Sum.inl d' = d) ∨
      d = ⟨[mapSym Sum.inl x₁, mapSym Sum.inl x₂], [.nonterminal (.inr 0), .nonterminal (.inr 1)]⟩ ∨
      d = ⟨.nonterminal (.inr 1) :: rest.map (mapSym Sum.inl),
           .nonterminal (.inr 2) :: rhsRest.map (mapSym Sum.inl)⟩ ∨
      d = ⟨[.nonterminal (.inr 0), .nonterminal (.inr 2)],
           [mapSym Sum.inl y₁, mapSym Sum.inl y₂]⟩ := by
  change d ∈ (before ++ after).map (mapDom Sum.inl) ++
    [⟨[mapSym Sum.inl x₁, mapSym Sum.inl x₂], [.nonterminal (.inr 0), .nonterminal (.inr 1)]⟩,
     ⟨.nonterminal (.inr 1) :: rest.map (mapSym Sum.inl),
      .nonterminal (.inr 2) :: rhsRest.map (mapSym Sum.inl)⟩,
     ⟨[.nonterminal (.inr 0), .nonterminal (.inr 2)],
      [mapSym Sum.inl y₁, mapSym Sum.inl y₂]⟩] ↔ _
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]

private theorem splitOneGrammar_termIsolated {G : PhraseStructureGrammar T}
    (hG : TermIsolated G) {before after : List (Domino (Symbol T G.NT))}
    {x₁ x₂ y₁ y₂ : Symbol T G.NT} {rest rhsRest : List (Symbol T G.NT)}
    (hsplit : G.rules = before ++ ⟨x₁ :: x₂ :: rest, y₁ :: y₂ :: rhsRest⟩ :: after)
    (hrest : rest ≠ []) (hlen : rest.length ≤ rhsRest.length)
    (hnt : ∃ n, x₁ = .nonterminal n) :
    let G' := splitOneGrammar G before after x₁ x₂ y₁ y₂ rest rhsRest hsplit hnt
    TermIsolated G' ∧ lhsExcess G' < lhsExcess G := by
  have hd₀ : ⟨x₁ :: x₂ :: rest, y₁ :: y₂ :: rhsRest⟩ ∈ G.rules := by rw [hsplit]; simp
  have htop_len : 2 ≤ (x₁ :: x₂ :: rest).length := by simp
  have hnoRhs : ∀ d ∈ (splitOneGrammar G before after x₁ x₂ y₁ y₂ rest rhsRest hsplit hnt).rules,
      Symbol.nonterminal (.inl G.initial) ∉ d.bottom := by
    intro d hd
    rcases mem_splitOneGrammar_rules.mp hd with ⟨d', hd', rfl⟩ | rfl | rfl | rfl
    · intro hmem
      obtain ⟨x, hx, hxEq⟩ := List.mem_map.mp hmem
      have hd'G : d' ∈ G.rules := by
        rw [hsplit]; simp only [List.mem_append, List.mem_cons] at hd' ⊢; tauto
      have : x = .nonterminal G.initial := mapSym_injective Sum.inl_injective hxEq
      exact hG.noInitRhs d' hd'G (this ▸ hx)
    · simp
    · intro hmem
      simp only [List.mem_cons, List.mem_map] at hmem
      rcases hmem with h0 | ⟨x, hx, hxEq⟩
      · cases h0
      · have : x = .nonterminal G.initial := mapSym_injective Sum.inl_injective hxEq
        exact hG.noInitRhs _ hd₀ (by simp [this ▸ hx])
    · intro hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h1 | h2
      · have : y₁ = .nonterminal G.initial := mapSym_injective Sum.inl_injective h1.symm
        exact hG.noInitRhs _ hd₀ (by simp [this])
      · have : y₂ = .nonterminal G.initial := mapSym_injective Sum.inl_injective h2.symm
        exact hG.noInitRhs _ hd₀ (by simp [this])
  refine ⟨⟨⟨⟨?_, fun _ => hnoRhs⟩, hnoRhs, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro d hd
    rcases mem_splitOneGrammar_rules.mp hd with ⟨d', hd', rfl⟩ | rfl | rfl | rfl
    · have hd'G : d' ∈ G.rules := by
        rw [hsplit]; simp only [List.mem_append, List.mem_cons] at hd' ⊢; tauto
      rcases hG.nc.1 d' hd'G with h | ⟨ht, hb⟩
      · exact Or.inl (by simpa [mapDom] using h)
      · exact Or.inr ⟨by simp [mapDom, ht, mapSym, splitOneGrammar], by simp [mapDom, hb]⟩
    · exact Or.inl le_rfl
    · exact Or.inl (by simp; omega)
    · exact Or.inl le_rfl
  · intro d hd hl hmem
    rcases mem_splitOneGrammar_rules.mp hd with ⟨d', hd', rfl⟩ | rfl | rfl | rfl
    · have hd'G : d' ∈ G.rules := by
        rw [hsplit]; simp only [List.mem_append, List.mem_cons] at hd' ⊢; tauto
      obtain ⟨x, hx, hxEq⟩ := List.mem_map.mp hmem
      have : x = .nonterminal G.initial := mapSym_injective Sum.inl_injective hxEq
      exact hG.noInitLong d' hd'G (by simpa [mapDom] using hl) (this ▸ hx)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h1 | h2
      · have : x₁ = .nonterminal G.initial := mapSym_injective Sum.inl_injective h1.symm
        exact hG.noInitLong _ hd₀ htop_len (by simp [this])
      · have : x₂ = .nonterminal G.initial := mapSym_injective Sum.inl_injective h2.symm
        exact hG.noInitLong _ hd₀ htop_len (by simp [this])
    · simp only [List.mem_cons, List.mem_map] at hmem
      rcases hmem with h0 | ⟨x, hx, hxEq⟩
      · cases h0
      · have : x = .nonterminal G.initial := mapSym_injective Sum.inl_injective hxEq
        exact hG.noInitLong _ hd₀ htop_len (by simp [this ▸ hx])
    · simp [splitOneGrammar] at hmem
  · intro d hd htop
    rcases mem_splitOneGrammar_rules.mp hd with ⟨d', hd', rfl⟩ | rfl | rfl | rfl
    · have hd'G : d' ∈ G.rules := by
        rw [hsplit]; simp only [List.mem_append, List.mem_cons] at hd' ⊢; tauto
      have h1 : d'.top = [.nonterminal G.initial] := by
        apply List.map_injective_iff.mpr (mapSym_injective Sum.inl_injective)
        simpa [mapDom, mapSym, splitOneGrammar] using htop
      rcases hG.noInitShort d' hd'G h1 with hb | hge
      · exact Or.inl (by simp [mapDom, hb])
      · exact Or.inr (by simpa [mapDom] using hge)
    · have := congrArg List.length htop; simp at this
    · have hlen : rest.length = 0 := by simpa using congrArg List.length htop
      exact absurd (List.eq_nil_of_length_eq_zero hlen) hrest
    · have := congrArg List.length htop; simp at this
  · intro d hd hl x hx
    rcases mem_splitOneGrammar_rules.mp hd with ⟨d', hd', rfl⟩ | rfl | rfl | rfl
    · have hd'G : d' ∈ G.rules := by
        rw [hsplit]; simp only [List.mem_append, List.mem_cons] at hd' ⊢; tauto
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨n, rfl⟩ := hG.ntOnlyLong d' hd'G (by simpa [mapDom] using hl) y hy
      exact ⟨.inl n, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · obtain ⟨n, rfl⟩ := hG.ntOnlyLong _ hd₀ htop_len x₁ (by simp)
        exact ⟨.inl n, rfl⟩
      · obtain ⟨n, rfl⟩ := hG.ntOnlyLong _ hd₀ htop_len x₂ (by simp)
        exact ⟨.inl n, rfl⟩
    · simp only [List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨y, hy, rfl⟩
      · exact ⟨.inr 1, rfl⟩
      · obtain ⟨n, rfl⟩ := hG.ntOnlyLong _ hd₀ htop_len y (by simp [hy])
        exact ⟨.inl n, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨.inr 0, rfl⟩
      · exact ⟨.inr 2, rfl⟩
  · have hpos : 0 < rest.length := List.length_pos_of_ne_nil hrest
    simp only [lhsExcess, splitOneGrammar, hsplit, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, List.map_map, Function.comp_def, mapDom,
      List.length_map, List.length_cons, List.length_nil]
    omega

private theorem splitOneGrammar_language {G : PhraseStructureGrammar T}
    {before after : List (Domino (Symbol T G.NT))}
    {x₁ x₂ y₁ y₂ : Symbol T G.NT} {rest rhsRest : List (Symbol T G.NT)}
    (hsplit : G.rules = before ++ ⟨x₁ :: x₂ :: rest, y₁ :: y₂ :: rhsRest⟩ :: after)
    (hnt : ∃ n, x₁ = .nonterminal n) :
    (splitOneGrammar G before after x₁ x₂ y₁ y₂ rest rhsRest hsplit hnt).language = G.language := by
  let G' := splitOneGrammar G before after x₁ x₂ y₁ y₂ rest rhsRest hsplit hnt
  have hd₀ : ⟨x₁ :: x₂ :: rest, y₁ :: y₂ :: rhsRest⟩ ∈ G.rules := by rw [hsplit]; simp
  ext w
  constructor
  · intro hder
    have hinv : ∀ v, G'.Derives [.nonterminal (.inl G.initial)] v →
        ∃ bs : List (SplitBlock T G.NT), v = bs.flatMap decodeSplitBlock ∧
          G.Derives [.nonterminal G.initial] (bs.flatMap (evalSplitBlock x₁ x₂ y₁ y₂)) := by
      intro v hv
      induction hv with
      | refl =>
        exact ⟨[.orig (.nonterminal G.initial)], rfl, ReflTransGen.refl⟩
      | @tail b c _ hstep ih =>
        obtain ⟨bs, rfl, hder₀⟩ := ih
        obtain ⟨p, d, s, hd, heq, rfl⟩ := hstep
        rcases mem_splitOneGrammar_rules.mp hd with ⟨d', hd', rfl⟩ | rfl | rfl | rfl
        · have hd'G : d' ∈ G.rules := by
            rw [hsplit]; simp only [List.mem_append, List.mem_cons] at hd' ⊢; tauto
          have hne : d'.top ≠ [] := by
            obtain ⟨_, hn⟩ := G.hasNonterminal d' hd'G
            exact List.ne_nil_of_mem hn
          obtain ⟨b₁, b₂, rfl, rfl, rfl⟩ := splitBlocks_of_eq_append_map hne heq
          refine ⟨b₁ ++ d'.bottom.map SplitBlock.orig ++ b₂, ?_, ?_⟩
          · simp [flatMap_decodeSplitBlock_map_orig, mapDom]
          · simp only [List.flatMap_append, flatMap_evalSplitBlock_map_orig] at hder₀ ⊢
            exact hder₀.tail ⟨b₁.flatMap (evalSplitBlock x₁ x₂ y₁ y₂), d',
              b₂.flatMap (evalSplitBlock x₁ x₂ y₁ y₂), hd'G, rfl, rfl⟩
        · have hmap : ([mapSym (T := T) (Sum.inl (β := Fin 3)) x₁,
              mapSym (T := T) (Sum.inl (β := Fin 3)) x₂] : List _) =
              ([x₁, x₂] : List _).map (mapSym Sum.inl) := rfl
          rw [hmap] at heq
          obtain ⟨b₁, b₂, rfl, rfl, rfl⟩ :=
            splitBlocks_of_eq_append_map (List.cons_ne_nil _ _) heq
          refine ⟨b₁ ++ [.pairAB] ++ b₂, ?_, ?_⟩
          · simp [decodeSplitBlock]
          · simpa [evalSplitBlock] using hder₀
        · obtain ⟨b₁, b₂, rfl, rfl, rfl⟩ := splitBlocks_of_eq_append_B heq
          refine ⟨b₁ ++ .pairAC :: rhsRest.map SplitBlock.orig ++ b₂, ?_, ?_⟩
          · simp [decodeSplitBlock, flatMap_decodeSplitBlock_map_orig, List.append_assoc]
          · simp only [List.flatMap_append, List.flatMap_cons, evalSplitBlock,
              flatMap_evalSplitBlock_map_orig] at hder₀ ⊢
            exact hder₀.tail ⟨b₁.flatMap (evalSplitBlock x₁ x₂ y₁ y₂),
              ⟨x₁ :: x₂ :: rest, y₁ :: y₂ :: rhsRest⟩,
              b₂.flatMap (evalSplitBlock x₁ x₂ y₁ y₂), hd₀,
              by simp [List.append_assoc], by simp [List.append_assoc]⟩
        · obtain ⟨b₁, b₂, rfl, rfl, rfl⟩ := splitBlocks_of_eq_append_AC heq
          refine ⟨b₁ ++ [.orig y₁, .orig y₂] ++ b₂, ?_, ?_⟩
          · simp [decodeSplitBlock]
          · simpa [evalSplitBlock] using hder₀
    obtain ⟨bs, hbs, hder₀⟩ := hinv _ hder
    have hw : (w.map (Symbol.terminal (N := G.NT ⊕ Fin 3))) =
        (w.map (Symbol.terminal (N := G.NT))).map (mapSym Sum.inl) := by simp [mapSym]
    have huniq : bs = (w.map Symbol.terminal).map SplitBlock.orig := by
      have hgo : ∀ (bs : List (SplitBlock T G.NT)) (u : List (Symbol T G.NT)),
          bs.flatMap decodeSplitBlock = u.map (mapSym Sum.inl) →
          bs = u.map SplitBlock.orig := by
        intro bs
        induction bs with
        | nil =>
          intro u hu
          cases u with
          | nil => rfl
          | cons _ _ => simp at hu
        | cons b bs ih =>
          intro u hu
          cases b with
          | orig x =>
            cases u with
            | nil => simp [decodeSplitBlock] at hu
            | cons u₀ us =>
              simp only [List.flatMap_cons, decodeSplitBlock, List.cons_append, List.nil_append,
                List.map_cons, List.cons.injEq] at hu
              rw [mapSym_injective Sum.inl_injective hu.1, ih us hu.2]
              rfl
          | pairAB | pairAC =>
            cases u with
            | nil => simp [decodeSplitBlock] at hu
            | cons u₀ _ =>
              simp only [List.flatMap_cons, decodeSplitBlock, List.cons_append, List.map_cons,
                List.cons.injEq] at hu
              cases u₀ <;> simp [mapSym] at hu
      exact hgo bs (w.map Symbol.terminal) (hbs.symm.trans hw)
    rw [huniq, flatMap_evalSplitBlock_map_orig] at hder₀
    exact hder₀
  · intro hder
    have hlift : ∀ v, G.Derives [.nonterminal G.initial] v →
        G'.Derives ([Symbol.nonterminal G.initial].map (mapSym Sum.inl))
          (v.map (mapSym Sum.inl)) := by
      intro v hv
      induction hv with
      | refl => exact ReflTransGen.refl
      | @tail b c _ hstep ih =>
        obtain ⟨p, d, s, hd, rfl, rfl⟩ := hstep
        have hd' : d ∈ before ++ after ∨ d = ⟨x₁ :: x₂ :: rest, y₁ :: y₂ :: rhsRest⟩ := by
          rw [hsplit] at hd
          simp only [List.mem_append, List.mem_cons] at hd ⊢
          tauto
        rcases hd' with hd' | rfl
        · refine ih.tail ⟨p.map (mapSym Sum.inl), mapDom Sum.inl d, s.map (mapSym Sum.inl),
            mem_splitOneGrammar_rules.mpr (Or.inl ⟨d, hd', rfl⟩),
            by simp [mapDom], by simp [mapDom]⟩
        · have h1 : G'.Produces
              ((p ++ (x₁ :: x₂ :: rest) ++ s).map (mapSym Sum.inl))
              (p.map (mapSym Sum.inl) ++ [.nonterminal (.inr 0), .nonterminal (.inr 1)] ++
                rest.map (mapSym Sum.inl) ++ s.map (mapSym Sum.inl)) :=
            ⟨p.map (mapSym Sum.inl),
              ⟨[mapSym Sum.inl x₁, mapSym Sum.inl x₂],
               [.nonterminal (.inr 0), .nonterminal (.inr 1)]⟩,
              rest.map (mapSym Sum.inl) ++ s.map (mapSym Sum.inl),
              mem_splitOneGrammar_rules.mpr (Or.inr (Or.inl rfl)),
              by simp [List.append_assoc], by simp [List.append_assoc]⟩
          have h2 : G'.Produces
              (p.map (mapSym Sum.inl) ++ [.nonterminal (.inr 0), .nonterminal (.inr 1)] ++
                rest.map (mapSym Sum.inl) ++ s.map (mapSym Sum.inl))
              (p.map (mapSym Sum.inl) ++ [.nonterminal (.inr 0), .nonterminal (.inr 2)] ++
                rhsRest.map (mapSym Sum.inl) ++ s.map (mapSym Sum.inl)) :=
            ⟨p.map (mapSym Sum.inl) ++ [.nonterminal (.inr 0)],
              ⟨.nonterminal (.inr 1) :: rest.map (mapSym Sum.inl),
               .nonterminal (.inr 2) :: rhsRest.map (mapSym Sum.inl)⟩,
              s.map (mapSym Sum.inl),
              mem_splitOneGrammar_rules.mpr (Or.inr (Or.inr (Or.inl rfl))),
              by simp [List.append_assoc], by simp [List.append_assoc]⟩
          have h3 : G'.Produces
              (p.map (mapSym Sum.inl) ++ [.nonterminal (.inr 0), .nonterminal (.inr 2)] ++
                rhsRest.map (mapSym Sum.inl) ++ s.map (mapSym Sum.inl))
              ((p ++ (y₁ :: y₂ :: rhsRest) ++ s).map (mapSym Sum.inl)) :=
            ⟨p.map (mapSym Sum.inl),
              ⟨[.nonterminal (.inr 0), .nonterminal (.inr 2)],
               [mapSym Sum.inl y₁, mapSym Sum.inl y₂]⟩,
              rhsRest.map (mapSym Sum.inl) ++ s.map (mapSym Sum.inl),
              mem_splitOneGrammar_rules.mpr (Or.inr (Or.inr (Or.inr rfl))),
              by simp [List.append_assoc], by simp [List.append_assoc]⟩
          exact ((ih.tail h1).tail h2).tail h3
    have h := hlift (w.map Symbol.terminal) hder
    rw [map_mapSym_terminal (N₁ := G.NT) Sum.inl w] at h
    exact h

private theorem exists_lhs_le_two {G : PhraseStructureGrammar T} (hG : TermIsolated G) :
    ∃ G' : PhraseStructureGrammar T, TermIsolated G' ∧
      (∀ d ∈ G'.rules, d.top.length ≤ 2) ∧ G'.language = G.language := by
  suffices ∀ n (G : PhraseStructureGrammar T), TermIsolated G → lhsExcess G = n →
      ∃ G' : PhraseStructureGrammar T, TermIsolated G' ∧
        (∀ d ∈ G'.rules, d.top.length ≤ 2) ∧ G'.language = G.language by
    exact this (lhsExcess G) G hG rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G hG hn
    by_cases hall : ∀ d ∈ G.rules, d.top.length ≤ 2
    · exact ⟨G, hG, hall, rfl⟩
    · push Not at hall
      obtain ⟨d, hd, hgt⟩ := hall
      obtain ⟨before, after, hsplit⟩ := List.append_of_mem hd
      rcases d with ⟨top, bot⟩
      rcases top with _ | ⟨x₁, _ | ⟨x₂, rest⟩⟩
      · simp at hgt
      · simp at hgt
      · have hrest : rest ≠ [] := by
          intro hnil; subst hnil; simp at hgt
        have hlen_le : (x₁ :: x₂ :: rest).length ≤ bot.length := by
          rcases hG.nc.1 _ hd with h | ⟨ht, _⟩
          · exact h
          · simp at ht
        rcases bot with _ | ⟨y₁, _ | ⟨y₂, rhsRest⟩⟩
        · simp at hlen_le
        · simp at hlen_le
        · have hrest_le : rest.length ≤ rhsRest.length := by simp at hlen_le; omega
          have hnt : ∃ m, x₁ = .nonterminal m :=
            hG.ntOnlyLong _ hd (by simp) x₁ (by simp)
          obtain ⟨hTI', hlt⟩ := splitOneGrammar_termIsolated hG hsplit hrest hrest_le hnt
          have hlang := splitOneGrammar_language hsplit hnt
          obtain ⟨G'', hTI'', hle'', hlang''⟩ :=
            ih (lhsExcess _) (hn ▸ hlt) _ hTI' rfl
          exact ⟨G'', hTI'', hle'', hlang''.trans hlang⟩

/-! ### Stage 4: Compile binary noncontracting rules to context-sensitive rules -/

private inductive CSStage where
  | p1 | p2 | q1
  deriving DecidableEq

private theorem finite_csStage : Finite CSStage :=
  Finite.of_injective (fun | .p1 => (0 : Fin 3) | .p2 => 1 | .q1 => 2)
    (fun a b h => by cases a <;> cases b <;> simp_all)

private def csRulesOf (G : PhraseStructureGrammar T) (r : Fin G.rules.length) :
    List (Domino (Symbol T (G.NT ⊕ (Fin G.rules.length × CSStage)))) :=
  match G.rules[r].top, G.rules[r].bottom with
  | [.nonterminal A, .nonterminal B], y₀ :: y₁ :: ys =>
    [ ⟨[.nonterminal (.inl A), .nonterminal (.inl B)],
        [.nonterminal (.inr (r, .p1)), .nonterminal (.inl B)]⟩,
      ⟨[.nonterminal (.inr (r, .p1)), .nonterminal (.inl B)],
        [.nonterminal (.inr (r, .p1)), .nonterminal (.inr (r, .p2))]⟩,
      ⟨[.nonterminal (.inr (r, .p1)), .nonterminal (.inr (r, .p2))],
        [.nonterminal (.inr (r, .q1)), .nonterminal (.inr (r, .p2))]⟩,
      ⟨[.nonterminal (.inr (r, .q1)), .nonterminal (.inr (r, .p2))],
        .nonterminal (.inr (r, .q1)) :: (y₁ :: ys).map (mapSym Sum.inl)⟩,
      ⟨[.nonterminal (.inr (r, .q1))], [mapSym Sum.inl y₀]⟩ ]
  | _, _ => [mapDom Sum.inl G.rules[r]]

@[reducible] private def twoSymbolToCS (G : PhraseStructureGrammar T) :
    PhraseStructureGrammar T where
  NT := G.NT ⊕ (Fin G.rules.length × CSStage)
  finiteNT := by have := G.finiteNT; have := finite_csStage; exact inferInstance
  initial := .inl G.initial
  rules := (List.finRange G.rules.length).flatMap (csRulesOf G)
  hasNonterminal := by
    intro d hd
    obtain ⟨r, -, hr⟩ := List.mem_flatMap.mp hd
    unfold csRulesOf at hr
    split at hr
    · rename_i A B y₀ y₁ ys _ _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact ⟨.inl A, by simp⟩
      · exact ⟨.inr (r, .p1), by simp⟩
      · exact ⟨.inr (r, .p1), by simp⟩
      · exact ⟨.inr (r, .q1), by simp⟩
      · exact ⟨.inr (r, .q1), by simp⟩
    · simp only [List.mem_singleton] at hr
      subst hr
      obtain ⟨n, hn⟩ := G.hasNonterminal G.rules[r] (List.getElem_mem _)
      exact ⟨.inl n, List.mem_map.mpr ⟨.nonterminal n, hn, rfl⟩⟩

private theorem twoSymbolToCS_isContextSensitive {G : PhraseStructureGrammar T}
    (hG : TermIsolated G) (hle : ∀ d ∈ G.rules, d.top.length ≤ 2) :
    (twoSymbolToCS G).IsContextSensitive := by
  have hnoRhs : ∀ d ∈ (twoSymbolToCS G).rules,
      Symbol.nonterminal (.inl G.initial) ∉ d.bottom := by
    intro d hd
    obtain ⟨r, -, hr⟩ := List.mem_flatMap.mp hd
    have hrmem : G.rules[r] ∈ G.rules := List.getElem_mem _
    unfold csRulesOf at hr
    split at hr
    · rename_i A B y₀ y₁ ys htop hbot
      simp only [Fin.getElem_fin] at hrmem htop hbot
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · intro hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h0 | h1
        · cases h0
        · simp only [Symbol.nonterminal.injEq, Sum.inl.injEq] at h1
          exact hG.noInitLong _ hrmem (by simp [htop]) (by simp [htop, h1])
      · simp
      · simp
      · intro hmem
        simp only [List.mem_cons, List.mem_map] at hmem
        rcases hmem with h0 | ⟨x, hx, hxEq⟩
        · cases h0
        · have : x = .nonterminal G.initial := mapSym_injective Sum.inl_injective hxEq
          exact hG.noInitRhs _ hrmem (by simp [hbot, this ▸ hx])
      · intro hmem
        simp only [List.mem_singleton] at hmem
        have : y₀ = .nonterminal G.initial := mapSym_injective Sum.inl_injective hmem.symm
        exact hG.noInitRhs _ hrmem (by simp [hbot, this])
    · simp only [List.mem_singleton] at hr
      subst hr
      intro hmem
      obtain ⟨x, hx, hxEq⟩ := List.mem_map.mp hmem
      have : x = .nonterminal G.initial := mapSym_injective Sum.inl_injective hxEq
      exact hG.noInitRhs _ hrmem (this ▸ hx)
  refine ⟨?_, fun _ => hnoRhs⟩
  intro d hd
  obtain ⟨r, -, hr⟩ := List.mem_flatMap.mp hd
  have hrmem : G.rules[r] ∈ G.rules := List.getElem_mem _
  unfold csRulesOf at hr
  split at hr
  · rename_i A B y₀ y₁ ys htop hbot
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨[], .inl A, [.nonterminal (.inl B)], [.nonterminal (.inr (r, .p1))],
        by simp, rfl, rfl⟩
    · exact Or.inl ⟨[.nonterminal (.inr (r, .p1))], .inl B, [], [.nonterminal (.inr (r, .p2))],
        by simp, rfl, rfl⟩
    · exact Or.inl ⟨[], .inr (r, .p1), [.nonterminal (.inr (r, .p2))],
        [.nonterminal (.inr (r, .q1))], by simp, rfl, rfl⟩
    · exact Or.inl ⟨[.nonterminal (.inr (r, .q1))], .inr (r, .p2), [],
        (y₁ :: ys).map (mapSym Sum.inl), by simp, rfl, by simp⟩
    · exact Or.inl ⟨[], .inr (r, .q1), [], [mapSym Sum.inl y₀], by simp, rfl, rfl⟩
  · rename_i hnot
    simp only [List.mem_singleton] at hr
    subst hr
    simp only [Fin.getElem_fin] at hrmem hnot
    have htopLe := hle G.rules[r.val] hrmem
    rcases hG.nc.1 G.rules[r.val] hrmem with hlen | ⟨htop, hbot⟩
    · rcases htop : G.rules[r.val].top with _ | ⟨x₁, _ | ⟨x₂, rest⟩⟩
      · obtain ⟨_, hn⟩ := G.hasNonterminal G.rules[r.val] hrmem
        rw [htop] at hn; cases hn
      · obtain ⟨n, hn⟩ := G.hasNonterminal G.rules[r.val] hrmem
        rw [htop] at hn
        have hx₁ : x₁ = .nonterminal n := (List.mem_singleton.mp hn).symm
        subst hx₁
        have hbotNe : G.rules[r.val].bottom ≠ [] := by
          rw [htop] at hlen
          exact List.ne_nil_of_length_pos (by simp at hlen; omega)
        exact Or.inl ⟨[], .inl n, [], G.rules[r.val].bottom.map (mapSym Sum.inl),
          by simp [hbotNe], by simp [mapDom, htop, mapSym], by simp [mapDom]⟩
      · have hrest : rest = [] := by
          rw [htop] at htopLe; simpa using htopLe
        subst hrest
        obtain ⟨A, rfl⟩ := hG.ntOnlyLong _ hrmem (by simp [htop]) x₁ (by simp [htop])
        obtain ⟨B, rfl⟩ := hG.ntOnlyLong _ hrmem (by simp [htop]) x₂ (by simp [htop])
        rcases hbot : G.rules[r.val].bottom with _ | ⟨y₀, _ | ⟨y₁, ys⟩⟩
        · rw [htop, hbot] at hlen; simp at hlen
        · rw [htop, hbot] at hlen; simp at hlen
        · exact False.elim (hnot A B y₀ y₁ ys htop hbot)
    · exact Or.inr ⟨by simp [mapDom, htop, mapSym, twoSymbolToCS], by simp [mapDom, hbot]⟩

/-- Pair-aware decoding from `twoSymbolToCS G` back to `G`: only a `P₂` token combines with an
immediately preceding `P₁` or `Q₁` of the same rule. -/
private def decodeCS (G : PhraseStructureGrammar T) :
    List (Symbol T (G.NT ⊕ (Fin G.rules.length × CSStage))) → List (Symbol T G.NT)
  | [] => []
  | .nonterminal (.inr (r, .p1)) :: .nonterminal (.inr (r', .p2)) :: xs =>
      if r = r' then G.rules[r].top ++ decodeCS G xs
      else G.rules[r].top.take 1 ++ decodeCS G (.nonterminal (.inr (r', .p2)) :: xs)
  | .nonterminal (.inr (r, .q1)) :: .nonterminal (.inr (r', .p2)) :: xs =>
      if r = r' then G.rules[r].bottom ++ decodeCS G xs
      else G.rules[r].bottom.take 1 ++ decodeCS G (.nonterminal (.inr (r', .p2)) :: xs)
  | .nonterminal (.inr (r, .p1)) :: xs => G.rules[r].top.take 1 ++ decodeCS G xs
  | .nonterminal (.inr (r, .p2)) :: xs => G.rules[r].bottom.drop 1 ++ decodeCS G xs
  | .nonterminal (.inr (r, .q1)) :: xs => G.rules[r].bottom.take 1 ++ decodeCS G xs
  | .nonterminal (.inl n) :: xs => .nonterminal n :: decodeCS G xs
  | .terminal a :: xs => .terminal a :: decodeCS G xs

private def notStartsWithP2 {G : PhraseStructureGrammar T} :
    List (Symbol T (G.NT ⊕ (Fin G.rules.length × CSStage))) → Prop
  | .nonterminal (.inr (_, .p2)) :: _ => False
  | _ => True

private theorem decodeCS_append {G : PhraseStructureGrammar T} :
    ∀ (p w : List (Symbol T (G.NT ⊕ (Fin G.rules.length × CSStage)))),
      notStartsWithP2 (G := G) w →
      decodeCS G (p ++ w) = decodeCS G p ++ decodeCS G w
  | [], _, _ => rfl
  | [x], w, hw => by
    cases x with
    | terminal a => simp [decodeCS]
    | nonterminal n =>
      rcases n with n | ⟨r, k⟩
      · simp [decodeCS]
      · cases k with
        | p1 =>
          cases w with
          | nil => simp [decodeCS]
          | cons y ys =>
            cases y with
            | terminal _ => simp [decodeCS]
            | nonterminal m =>
              rcases m with m | ⟨r', k'⟩
              · simp [decodeCS]
              · cases k' with
                | p1 => simp [decodeCS]
                | p2 => exact absurd hw id
                | q1 => simp [decodeCS]
        | p2 => simp [decodeCS]
        | q1 =>
          cases w with
          | nil => simp [decodeCS]
          | cons y ys =>
            cases y with
            | terminal _ => simp [decodeCS]
            | nonterminal m =>
              rcases m with m | ⟨r', k'⟩
              · simp [decodeCS]
              · cases k' with
                | p1 => simp [decodeCS]
                | p2 => exact absurd hw id
                | q1 => simp [decodeCS]
  | x :: y :: ys, w, hw => by
    have ih1 := decodeCS_append (y :: ys) w hw
    have ih2 := decodeCS_append ys w hw
    rw [List.cons_append] at ih1
    cases x with
    | terminal a =>
      simp only [List.cons_append, decodeCS]
      rw [ih1]
    | nonterminal n =>
      rcases n with n | ⟨r, k⟩
      · simp only [List.cons_append, decodeCS]
        rw [ih1]
      · cases k with
        | p1 =>
          cases y with
          | terminal _ =>
            simp only [List.cons_append, decodeCS, List.append_assoc] at ih1 ⊢
            rw [ih1]
          | nonterminal m =>
            rcases m with m | ⟨r', k'⟩
            · simp only [List.cons_append, decodeCS, List.append_assoc] at ih1 ⊢
              rw [ih1]
            · cases k' with
              | p1 =>
                simp only [List.cons_append, decodeCS, List.append_assoc]
                rw [ih1]
              | p2 =>
                by_cases hrr : r = r'
                · subst hrr
                  simp only [List.cons_append, decodeCS, ↓reduceIte, List.append_assoc]
                  rw [ih2]
                · simp only [List.cons_append, decodeCS, hrr, ↓reduceIte, List.append_assoc]
                  rw [ih2]
              | q1 =>
                simp only [List.cons_append, decodeCS, List.append_assoc]
                rw [ih1]
        | p2 =>
          simp only [List.cons_append, decodeCS, List.append_assoc]
          rw [ih1]
        | q1 =>
          cases y with
          | terminal _ =>
            simp only [List.cons_append, decodeCS, List.append_assoc] at ih1 ⊢
            rw [ih1]
          | nonterminal m =>
            rcases m with m | ⟨r', k'⟩
            · simp only [List.cons_append, decodeCS, List.append_assoc] at ih1 ⊢
              rw [ih1]
            · cases k' with
              | p1 =>
                simp only [List.cons_append, decodeCS, List.append_assoc]
                rw [ih1]
              | p2 =>
                by_cases hrr : r = r'
                · subst hrr
                  simp only [List.cons_append, decodeCS, ↓reduceIte, List.append_assoc]
                  rw [ih2]
                · simp only [List.cons_append, decodeCS, hrr, ↓reduceIte, List.append_assoc]
                  rw [ih2]
              | q1 =>
                simp only [List.cons_append, decodeCS, List.append_assoc]
                rw [ih1]

private theorem decodeCS_map_inl (G : PhraseStructureGrammar T) (u : List (Symbol T G.NT))
    (s : List (Symbol T (G.NT ⊕ (Fin G.rules.length × CSStage)))) :
    decodeCS G (u.map (mapSym Sum.inl) ++ s) = u ++ decodeCS G s := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [mapSym, decodeCS, ih]

private theorem twoSymbolToCS_producesNoncontracting_decode {G : PhraseStructureGrammar T}
    {u v : List (Symbol T (G.NT ⊕ (Fin G.rules.length × CSStage)))}
    (h : (twoSymbolToCS G).ProducesNoncontracting u v) :
    decodeCS G u = decodeCS G v ∨ G.Produces (decodeCS G u) (decodeCS G v) := by
  obtain ⟨p, d, s, ⟨hd, hlen⟩, rfl, rfl⟩ := h
  obtain ⟨r, -, hr⟩ := List.mem_flatMap.mp hd
  have hrmem : G.rules[r] ∈ G.rules := List.getElem_mem _
  unfold csRulesOf at hr
  split at hr
  · rename_i A B y₀ y₁ ys htop hbot
    simp only [Fin.getElem_fin] at htop hbot hrmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · left
      rw [List.append_assoc, List.append_assoc, decodeCS_append p, decodeCS_append p]
      · simp [decodeCS, htop]
      · trivial
      · trivial
    · left
      rw [List.append_assoc, List.append_assoc, decodeCS_append p, decodeCS_append p]
      · simp [decodeCS, htop]
      · trivial
      · trivial
    · right
      rw [List.append_assoc, List.append_assoc, decodeCS_append p, decodeCS_append p]
      · refine ⟨decodeCS G p, G.rules[r], decodeCS G s, hrmem, ?_, ?_⟩
        · simp [decodeCS, List.append_assoc]
        · simp [decodeCS, List.append_assoc]
      · trivial
      · trivial
    · left
      rw [List.append_assoc, List.append_assoc, decodeCS_append p, decodeCS_append p]
      · cases y₁ <;> simp [decodeCS, hbot, decodeCS_map_inl, mapSym]
      · trivial
      · trivial
    · left
      rw [List.append_assoc, List.append_assoc, decodeCS_append p, decodeCS_append p]
      · cases s with
        | nil => cases y₀ <;> simp [decodeCS, hbot, mapSym]
        | cons z zs =>
          cases z with
          | terminal _ =>
            cases y₀ <;> simp [decodeCS, hbot, mapSym]
          | nonterminal m =>
            rcases m with m | ⟨r', k'⟩
            · cases y₀ <;> simp [decodeCS, hbot, mapSym]
            · cases k' with
              | p1 => cases y₀ <;> simp [decodeCS, hbot, mapSym]
              | p2 =>
                by_cases hrr : r = r'
                · subst hrr
                  cases y₀ <;> simp [decodeCS, hbot, mapSym]
                · cases y₀ <;> simp [decodeCS, hbot, mapSym, hrr]
              | q1 => cases y₀ <;> simp [decodeCS, hbot, mapSym]
      · cases y₀ <;> trivial
      · trivial
  · simp only [List.mem_singleton] at hr
    subst hr
    right
    simp only [Fin.getElem_fin] at hrmem
    obtain ⟨_, hn⟩ := G.hasNonterminal G.rules[r.val] hrmem
    have htopPos : 0 < G.rules[r.val].top.length := List.length_pos_of_mem hn
    have hbotPos : 0 < G.rules[r.val].bottom.length := by
      simp only [mapDom, List.length_map, Fin.getElem_fin] at hlen
      omega
    have hnot1 : notStartsWithP2 (G := G) ((mapDom Sum.inl G.rules[r]).top ++ s) := by
      simp only [Fin.getElem_fin]
      cases h : G.rules[r.val].top with
      | nil => rw [h] at htopPos; simp at htopPos
      | cons x _ => rw [mapDom, h]; cases x <;> simp [mapSym, notStartsWithP2]
    have hnot2 : notStartsWithP2 (G := G) ((mapDom Sum.inl G.rules[r]).bottom ++ s) := by
      simp only [Fin.getElem_fin]
      cases h : G.rules[r.val].bottom with
      | nil => rw [h] at hbotPos; simp at hbotPos
      | cons x _ => rw [mapDom, h]; cases x <;> simp [mapSym, notStartsWithP2]
    change G.Produces (decodeCS G (p ++ (mapDom Sum.inl G.rules[r]).top ++ s))
      (decodeCS G (p ++ (mapDom Sum.inl G.rules[r]).bottom ++ s))
    rw [List.append_assoc, List.append_assoc, decodeCS_append p _ hnot1,
      decodeCS_append p _ hnot2]
    simp only [mapDom, decodeCS_map_inl]
    exact ⟨decodeCS G p, G.rules[r], decodeCS G s, hrmem, by simp [List.append_assoc],
      by simp [List.append_assoc]⟩

private theorem twoSymbolToCS_language {G : PhraseStructureGrammar T}
    (hG : TermIsolated G) (hle : ∀ d ∈ G.rules, d.top.length ≤ 2) :
    (twoSymbolToCS G).language = G.language := by
  have hCS := twoSymbolToCS_isContextSensitive hG hle
  ext w
  cases w with
  | nil =>
    rw [hCS.isNoncontracting.mem_language_nil_iff, hG.nc.mem_language_nil_iff]
    constructor
    · intro hmem
      obtain ⟨r, -, hr⟩ := List.mem_flatMap.mp hmem
      have hrmem : G.rules[r] ∈ G.rules := List.getElem_mem _
      unfold csRulesOf at hr
      split at hr
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h1 | h2 | h3 | h4 | h5
        · cases congrArg Domino.bottom h1
        · cases congrArg Domino.bottom h2
        · cases congrArg Domino.bottom h3
        · cases congrArg Domino.bottom h4
        · cases congrArg Domino.bottom h5
      · simp only [List.mem_singleton] at hr
        have htop : G.rules[r].top = [.nonterminal G.initial] := by
          apply List.map_injective_iff.mpr (mapSym_injective Sum.inl_injective)
          simpa [mapDom, mapSym, twoSymbolToCS] using congrArg Domino.top hr.symm
        have hbot : G.rules[r].bottom = [] := by
          simpa [mapDom] using congrArg Domino.bottom hr.symm
        cases hrEq : G.rules[r] with
        | mk t b =>
          rw [hrEq] at htop hbot hrmem
          simp only at htop hbot
          subst htop hbot
          exact hrmem
    · intro hmem
      obtain ⟨r, hr_lt, hr⟩ := List.getElem_of_mem hmem
      refine List.mem_flatMap.mpr ⟨⟨r, hr_lt⟩, List.mem_finRange _, ?_⟩
      unfold csRulesOf
      split
      · rename_i A B y₀ y₁ ys htop hbot
        simp [hr] at hbot
      · exact List.mem_singleton.mpr (by simp [hr, mapDom, mapSym, twoSymbolToCS])
  | cons a rest =>
    set w := a :: rest
    constructor
    · intro hder
      have hnc := hCS.isNoncontracting.derives_noncontracting_of_ne_nil (by simp [w]) hder
      have hdec : ∀ u v, ReflTransGen (twoSymbolToCS G).ProducesNoncontracting u v →
          G.Derives (decodeCS G u) (decodeCS G v) := by
        intro u v h
        induction h with
        | refl => exact ReflTransGen.refl
        | tail _ hstep ih =>
          rcases twoSymbolToCS_producesNoncontracting_decode hstep with heq | hprod
          · rwa [← heq]
          · exact ih.tail hprod
      have h := hdec _ _ hnc
      have hterm : decodeCS G (w.map (Symbol.terminal (N := G.NT ⊕ _))) =
          w.map Symbol.terminal := by
        rw [← map_mapSym_terminal (N₁ := G.NT) Sum.inl w]
        simpa [decodeCS] using decodeCS_map_inl G (w.map Symbol.terminal) []
      change G.Derives [.nonterminal G.initial] (w.map Symbol.terminal)
      simpa [twoSymbolToCS, decodeCS, hterm] using h
    · intro hder
      have hlift : ∀ v, G.Derives [.nonterminal G.initial] v →
          (twoSymbolToCS G).Derives
            ([Symbol.nonterminal G.initial].map (mapSym Sum.inl))
            (v.map (mapSym Sum.inl)) := by
        intro v hv
        induction hv with
        | refl => exact ReflTransGen.refl
        | @tail b c _ hstep ih =>
          obtain ⟨p, d, s, hd, rfl, rfl⟩ := hstep
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
          let r : Fin G.rules.length := ⟨i, hi⟩
          have hrMem : ∀ d' ∈ csRulesOf G r, d' ∈ (twoSymbolToCS G).rules := fun d' hd' =>
            List.mem_flatMap.mpr ⟨r, List.mem_finRange _, hd'⟩
          unfold csRulesOf at hrMem
          split at hrMem
          · rename_i A B y₀ y₁ ys htop hbot
            have htop' : G.rules[i].top = [.nonterminal A, .nonterminal B] := htop
            have hbot' : G.rules[i].bottom = y₀ :: y₁ :: ys := hbot
            let p' := p.map (mapSym (T := T) (Sum.inl (β := Fin G.rules.length × CSStage)))
            let s' := s.map (mapSym (T := T) (Sum.inl (β := Fin G.rules.length × CSStage)))
            let p1 : Symbol T (G.NT ⊕ Fin G.rules.length × CSStage) := .nonterminal (.inr (r, .p1))
            let p2 : Symbol T (G.NT ⊕ Fin G.rules.length × CSStage) := .nonterminal (.inr (r, .p2))
            let q1 : Symbol T (G.NT ⊕ Fin G.rules.length × CSStage) := .nonterminal (.inr (r, .q1))
            have h1 : (twoSymbolToCS G).Produces
                ((p ++ G.rules[i].top ++ s).map (mapSym Sum.inl))
                (p' ++ [p1, .nonterminal (.inl B)] ++ s') :=
              ⟨p', ⟨[.nonterminal (.inl A), .nonterminal (.inl B)],
                [p1, .nonterminal (.inl B)]⟩, s',
                hrMem _ (by simp [p1]), by simp [p', s', htop', mapSym], rfl⟩
            have h2 : (twoSymbolToCS G).Produces
                (p' ++ [p1, .nonterminal (.inl B)] ++ s')
                (p' ++ [p1, p2] ++ s') :=
              ⟨p', ⟨[p1, .nonterminal (.inl B)], [p1, p2]⟩, s',
                hrMem _ (by simp [p1, p2]), rfl, rfl⟩
            have h3 : (twoSymbolToCS G).Produces
                (p' ++ [p1, p2] ++ s')
                (p' ++ [q1, p2] ++ s') :=
              ⟨p', ⟨[p1, p2], [q1, p2]⟩, s',
                hrMem _ (by simp [p1, p2, q1]), rfl, rfl⟩
            have h4 : (twoSymbolToCS G).Produces
                (p' ++ [q1, p2] ++ s')
                (p' ++ (q1 :: (y₁ :: ys).map (mapSym Sum.inl)) ++ s') :=
              ⟨p', ⟨[q1, p2], q1 :: (y₁ :: ys).map (mapSym Sum.inl)⟩, s',
                hrMem _ (by simp [p2, q1]), rfl, rfl⟩
            have h5 : (twoSymbolToCS G).Produces
                (p' ++ (q1 :: (y₁ :: ys).map (mapSym Sum.inl)) ++ s')
                ((p ++ G.rules[i].bottom ++ s).map (mapSym Sum.inl)) :=
              ⟨p', ⟨[q1], [mapSym Sum.inl y₀]⟩, (y₁ :: ys).map (mapSym Sum.inl) ++ s',
                hrMem _ (by simp [q1]),
                by simp [List.append_assoc], by simp [p', s', hbot', List.append_assoc]⟩
            exact ((((ih.tail h1).tail h2).tail h3).tail h4).tail h5
          · exact ih.tail ⟨p.map (mapSym Sum.inl), mapDom Sum.inl G.rules[i],
              s.map (mapSym Sum.inl), hrMem _ (by simp [r]), by simp [mapDom], by simp [mapDom]⟩
      have h := hlift (w.map Symbol.terminal) hder
      rw [map_mapSym_terminal (N₁ := G.NT) Sum.inl w] at h
      exact h

/-- **Equivalence of noncontracting and context-sensitive grammars**
[Mateescu and Salomaa, Sections 2.1–2.2][MateescuSalomaa1997]: every noncontracting grammar under
the `S → ε` convention has an equivalent context-sensitive grammar generating the same language. -/
theorem IsNoncontracting.exists_contextSensitive {G : PhraseStructureGrammar T}
    (hG : G.IsNoncontracting) :
    ∃ G' : PhraseStructureGrammar T, G'.IsContextSensitive ∧ G'.language = G.language := by
  have hSI := freshInitial_startIsolated G
  have hLang1 := freshInitial_language hG
  have hTI := isolateTerminals_termIsolated hSI
  have hLang2 := isolateTerminals_language (freshInitial G)
  obtain ⟨G₂, hTI₂, hle₂, hLang3⟩ := exists_lhs_le_two hTI
  exact ⟨twoSymbolToCS G₂, twoSymbolToCS_isContextSensitive hTI₂ hle₂,
    (twoSymbolToCS_language hTI₂ hle₂).trans (hLang3.trans (hLang2.trans hLang1))⟩

end PhraseStructureGrammar

namespace Language

/-- A language is generated by a noncontracting grammar if and only if it is generated by a
context-sensitive grammar [Mateescu and Salomaa, Sections 2.1–2.2][MateescuSalomaa1997]. -/
theorem isNoncontracting_iff_isContextSensitive {T : Type*} {L : Language T} :
    IsNoncontracting L ↔ IsContextSensitive L := by
  constructor
  · rintro ⟨G, hG, rfl⟩
    exact hG.exists_contextSensitive
  · exact IsContextSensitive.isNoncontracting

end Language

end Cslib
