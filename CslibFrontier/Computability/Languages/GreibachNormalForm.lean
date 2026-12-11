/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ProperGrammar

/-!
# Grammars in quadratic Greibach normal form

Following [Autebert, Berstel and Boasson, Section 3.2][AutebertBerstelBoasson1997], a context-free
grammar is in *Greibach normal form* ([Greibach][Greibach1965]) when every production starts with
a single terminal followed by a (possibly empty) string of nonterminals, and in *quadratic Greibach
normal form* when every production has at most two nonterminals on its right-hand side:

* `A → a` (`QuadraticGreibachRule.leaf`),
* `A → a B` (`QuadraticGreibachRule.unary`), or
* `A → a B C` (`QuadraticGreibachRule.binary`).

Every grammar in quadratic Greibach normal form is proper
(`QuadraticGreibachGrammar.isProper_toCFG`) and never generates the empty word `ε`
(`QuadraticGreibachGrammar.nil_notMem_language`).

This module formalizes **Theorem 3.2** of
[Autebert, Berstel and Boasson, Section 3.2][AutebertBerstelBoasson1997] via Rosenkrantz's
construction ([Rosenkrantz][Rosenkrantz1967]; sketched in
[Autebert, Berstel and Boasson, Section 3.2, pp. 16–17][AutebertBerstelBoasson1997]):

1. Starting from any `ChomskyNormalFormGrammar`, `ChomskyNormalFormGrammar.toQuadraticGreibach`
   computably constructs a `QuadraticGreibachGrammar` over `GreibachNT G.NT` (`orig A` for each
   original nonterminal `A`, and `after B A` representing the nonempty suffix following a leftmost
   occurrence of `B` in a derivation from `A`). Its language is `G.toCFG.language \ {[]}`, hence
   equals `G.toCFG.language` whenever `G.nilRule = false`.
2. Combining `ContextFreeGrammar.exists_cnf_of_isProper` with `toQuadraticGreibach` yields
   **Theorem 3.2** (`ContextFreeGrammar.exists_quadraticGreibach_of_isProper`): every proper
   context-free grammar admits an equivalent grammar in quadratic Greibach normal form.
3. For arbitrary context-free grammars (possibly containing `ε`-rules or unit rules), composing
   `ContextFreeGrammar.exists_proper_sdiff_nil` with Theorem 3.2 gives an equivalent quadratic
   Greibach grammar for `g.language \ {[]}` (and for `g.language` when `[] ∉ g.language`).
   The empty word is handled separately by `QuadraticGreibachGrammar.withNil`, which introduces a
   fresh start symbol `none` with `none → ε` (absent from every right-hand side) and lifts all
   initial quadratic Greibach rules to `none`, generating `insert [] Q.toCFG.language`.

Double Greibach normal form (Theorems 3.3–3.4 of [AutebertBerstelBoasson1997]) is not treated here.

## Main definitions

* `Cslib.QuadraticGreibachRule`: a rule `A → a`, `A → a B`, or `A → a B C`.
* `Cslib.QuadraticGreibachGrammar`: a grammar in quadratic Greibach normal form, with `toCFG`.
* `ContextFreeGrammar.IsQuadraticGreibach`: predicate that every rule of a `ContextFreeGrammar` is
  in quadratic Greibach normal form.
* `Cslib.ChomskyNormalFormGrammar.toQuadraticGreibach`: effective Rosenkrantz conversion from
  Chomsky normal form to quadratic Greibach normal form.
* `Cslib.QuadraticGreibachGrammar.withNil`: separate `S' → ε` extension for languages with `ε`.

## Main results

* `Cslib.QuadraticGreibachGrammar.nil_notMem_language`: no quadratic Greibach grammar derives `[]`.
* `Cslib.QuadraticGreibachGrammar.derives_iff`: structural characterization of derivations in
  quadratic Greibach normal form.
* `Cslib.ChomskyNormalFormGrammar.language_toQuadraticGreibach`: `G.toQuadraticGreibach` generates
  `G.toCFG.language \ {[]}` (and `G.toCFG.language` when `G.nilRule = false`).
* `ContextFreeGrammar.exists_quadraticGreibach_of_isProper`: Theorem 3.2 of
  [Autebert, Berstel and Boasson, Section 3.2][AutebertBerstelBoasson1997].
* `ContextFreeGrammar.exists_quadraticGreibach_sdiff_nil`,
  `ContextFreeGrammar.exists_quadraticGreibach_of_nil_notMem`,
  `ContextFreeGrammar.exists_quadraticGreibach_withNil`: arbitrary CFGs and separate `ε` handling.

## References

* [J.-M. Autebert, J. Berstel and L. Boasson, *Context-Free Languages and Pushdown
  Automata*][AutebertBerstelBoasson1997]
* [S. A. Greibach, *A New Normal-Form Theorem for Context-Free Phrase Structure
  Grammars*][Greibach1965]
* [D. J. Rosenkrantz, *Matrix Equations and Normal Forms for Context-Free
  Grammars*][Rosenkrantz1967]
-/

public section

namespace Cslib

/-- A rule of a grammar in quadratic Greibach normal form, over terminals `T` and nonterminals
`N`. -/
inductive QuadraticGreibachRule (T N : Type*)
  /-- The rule `A → a`. -/
  | leaf (A : N) (a : T)
  /-- The rule `A → a B`. -/
  | unary (A : N) (a : T) (B : N)
  /-- The rule `A → a B C`. -/
  | binary (A : N) (a : T) (B C : N)
deriving DecidableEq, Repr

namespace QuadraticGreibachRule

variable {T N : Type*}

/-- The left-hand side of a quadratic Greibach rule. -/
@[expose] def input : QuadraticGreibachRule T N → N
  | leaf A _ => A
  | unary A _ _ => A
  | binary A _ _ _ => A

/-- The right-hand side of a quadratic Greibach rule. -/
@[expose] def output : QuadraticGreibachRule T N → List (Symbol T N)
  | leaf _ a => [.terminal a]
  | unary _ a B => [.terminal a, .nonterminal B]
  | binary _ a B C => [.terminal a, .nonterminal B, .nonterminal C]

/-- A rule in quadratic Greibach normal form as a Mathlib `ContextFreeRule`. -/
@[expose] def toContextFreeRule (r : QuadraticGreibachRule T N) : ContextFreeRule T N :=
  ⟨r.input, r.output⟩

@[simp] theorem input_toContextFreeRule (r : QuadraticGreibachRule T N) :
    r.toContextFreeRule.input = r.input := rfl

@[simp] theorem output_toContextFreeRule (r : QuadraticGreibachRule T N) :
    r.toContextFreeRule.output = r.output := rfl

end QuadraticGreibachRule

/-- A context-free grammar in quadratic Greibach normal form over terminals `T`: every rule has
the form `A → a`, `A → a B`, or `A → a B C`. -/
structure QuadraticGreibachGrammar (T : Type*) where
  /-- The type of nonterminals. -/
  NT : Type
  /-- The start symbol. -/
  initial : NT
  /-- The rules `A → a`, `A → a B`, and `A → a B C`. -/
  rules : List (QuadraticGreibachRule T NT)

end Cslib

namespace ContextFreeGrammar

variable {T : Type*}

/-- A context-free grammar is in quadratic Greibach normal form when every rule has the form
`A → a`, `A → a B`, or `A → a B C`. -/
@[expose] def IsQuadraticGreibach (g : ContextFreeGrammar T) : Prop :=
  ∀ r ∈ g.rules, ∃ r' : Cslib.QuadraticGreibachRule T g.NT, r'.toContextFreeRule = r

/-- Explicit rule-shape characterization of quadratic Greibach normal form. -/
theorem isQuadraticGreibach_iff {g : ContextFreeGrammar T} :
    g.IsQuadraticGreibach ↔
      ∀ r ∈ g.rules,
        (∃ a, r.output = [.terminal a]) ∨
        (∃ a B, r.output = [.terminal a, .nonterminal B]) ∨
        (∃ a B C, r.output = [.terminal a, .nonterminal B, .nonterminal C]) := by
  constructor
  · intro h r hr
    obtain ⟨r', rfl⟩ := h r hr
    cases r' with
    | leaf _ a => exact Or.inl ⟨a, rfl⟩
    | unary _ a B => exact Or.inr (Or.inl ⟨a, B, rfl⟩)
    | binary _ a B C => exact Or.inr (Or.inr ⟨a, B, C, rfl⟩)
  · intro h r hr
    rcases h r hr with ⟨a, ha⟩ | ⟨a, B, hB⟩ | ⟨a, B, C, hBC⟩
    · exact ⟨.leaf r.input a, by
        cases r
        simpa [Cslib.QuadraticGreibachRule.toContextFreeRule,
          Cslib.QuadraticGreibachRule.input, Cslib.QuadraticGreibachRule.output] using ha.symm⟩
    · exact ⟨.unary r.input a B, by
        cases r
        simpa [Cslib.QuadraticGreibachRule.toContextFreeRule,
          Cslib.QuadraticGreibachRule.input, Cslib.QuadraticGreibachRule.output] using hB.symm⟩
    · exact ⟨.binary r.input a B C, by
        cases r
        simpa [Cslib.QuadraticGreibachRule.toContextFreeRule,
          Cslib.QuadraticGreibachRule.input, Cslib.QuadraticGreibachRule.output] using hBC.symm⟩

/-- Every grammar in quadratic Greibach normal form is proper. -/
theorem IsQuadraticGreibach.isProper {g : ContextFreeGrammar T} (h : g.IsQuadraticGreibach) :
    g.IsProper := fun r hr => by
  obtain ⟨r', rfl⟩ := h r hr
  cases r' <;> simp [Cslib.QuadraticGreibachRule.toContextFreeRule,
    Cslib.QuadraticGreibachRule.output]

end ContextFreeGrammar

namespace Cslib

namespace QuadraticGreibachGrammar

variable {T : Type*} (G : QuadraticGreibachGrammar T)

open Classical in
/-- A grammar in quadratic Greibach normal form as a Mathlib `ContextFreeGrammar`. -/
noncomputable abbrev toCFG : ContextFreeGrammar T where
  NT := G.NT
  initial := G.initial
  rules := (G.rules.map QuadraticGreibachRule.toContextFreeRule).toFinset

@[simp] theorem toCFG_initial : G.toCFG.initial = G.initial := rfl

/-- The rules of `G.toCFG` are precisely the images of `G.rules`. -/
theorem mem_toCFG_rules {r : ContextFreeRule T G.NT} :
    r ∈ G.toCFG.rules ↔ ∃ r' ∈ G.rules, r'.toContextFreeRule = r := by
  classical
  simp [toCFG]

/-- `G.toCFG` is in quadratic Greibach normal form. -/
theorem isQuadraticGreibach_toCFG : G.toCFG.IsQuadraticGreibach := fun _ hr => by
  obtain ⟨r', _, rfl⟩ := G.mem_toCFG_rules.mp hr
  exact ⟨r', rfl⟩

/-- Every quadratic Greibach grammar is proper. -/
theorem isProper_toCFG : G.toCFG.IsProper :=
  G.isQuadraticGreibach_toCFG.isProper

/-- No nonterminal of a quadratic Greibach grammar derives the empty word. -/
theorem not_derives_nil (A : G.NT) : ¬ G.toCFG.Derives [.nonterminal A] [] :=
  G.isProper_toCFG.not_derives_nil A

/-- A quadratic Greibach grammar never generates the empty word. -/
theorem nil_notMem_language : [] ∉ G.toCFG.language :=
  G.isProper_toCFG.nil_notMem_language

/-- Structural characterization of terminal-word derivations from a nonterminal in a quadratic
Greibach grammar. -/
theorem derives_iff {G : QuadraticGreibachGrammar T} {A : G.NT} {w : List T} :
    G.toCFG.Derives [.nonterminal A] (w.map .terminal) ↔
      (∃ a, w = [a] ∧ .leaf A a ∈ G.rules) ∨
      (∃ a B v, w = a :: v ∧ .unary A a B ∈ G.rules ∧
        G.toCFG.Derives [.nonterminal B] (v.map .terminal)) ∨
      (∃ a B C u v, w = a :: (u ++ v) ∧ .binary A a B C ∈ G.rules ∧
        G.toCFG.Derives [.nonterminal B] (u.map .terminal) ∧
        G.toCFG.Derives [.nonterminal C] (v.map .terminal)) := by
  rw [ContextFreeGrammar.derives_nonterminal_iff]
  constructor
  · rintro (h | ⟨r, hr, rfl, hd⟩)
    · cases w with
      | nil => simp at h
      | cons a ws => simp at h
    · obtain ⟨r', hr', rfl⟩ := G.mem_toCFG_rules.mp hr
      cases r' with
      | leaf A a =>
        have hw' := (ContextFreeGrammar.derives_map_terminal_iff (w := [a])).mp hd
        exact Or.inl ⟨a, List.map_injective_iff.mpr (fun _ _ => Symbol.terminal.inj) hw', hr'⟩
      | unary A a B =>
        obtain ⟨x, y, hx, hy, hxy⟩ :=
          (show G.toCFG.Derives ([.terminal a] ++ [.nonterminal B]) _ from hd).append_split
        have hx' := (ContextFreeGrammar.derives_map_terminal_iff (w := [a])).mp hx
        subst hx'
        cases w with
        | nil => simp at hxy
        | cons a' v =>
          have hpair : a' = a ∧ v.map Symbol.terminal = y := by
            simpa only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
              List.cons.injEq, Symbol.terminal.injEq] using hxy
          obtain ⟨rfl, hv⟩ := hpair
          exact Or.inr (Or.inl ⟨a', B, v, rfl, hr', hv ▸ hy⟩)
      | binary A a B C =>
        obtain ⟨x, yz, hx, hyz, hxyz⟩ :=
          (show G.toCFG.Derives ([.terminal a] ++ ([.nonterminal B] ++ [.nonterminal C])) _
            from hd).append_split
        have hx' := (ContextFreeGrammar.derives_map_terminal_iff (w := [a])).mp hx
        subst hx'
        obtain ⟨y, z, hy, hz, rfl⟩ := hyz.append_split
        cases w with
        | nil => simp at hxyz
        | cons a' w' =>
          have hpair : a' = a ∧ w'.map Symbol.terminal = y ++ z := by
            simpa only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
              List.cons.injEq, Symbol.terminal.injEq] using hxyz
          obtain ⟨rfl, hmap⟩ := hpair
          obtain ⟨u, v, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp hmap
          exact Or.inr (Or.inr ⟨a', B, C, u, v, rfl, hr', hy, hz⟩)
  · rintro (⟨a, rfl, hr⟩ | ⟨a, B, v, rfl, hr, hv⟩ | ⟨a, B, C, u, v, rfl, hr, hu, hv⟩)
    · exact Or.inr ⟨_, G.mem_toCFG_rules.mpr ⟨_, hr, rfl⟩, rfl, .refl _⟩
    · refine Or.inr ⟨_, G.mem_toCFG_rules.mpr ⟨_, hr, rfl⟩, rfl, ?_⟩
      simpa only [QuadraticGreibachRule.output_toContextFreeRule, QuadraticGreibachRule.output,
        List.map_cons, List.singleton_append] using
        ContextFreeGrammar.Derives.append (u := [.terminal a]) (v := [.nonterminal B]) (.refl _) hv
    · refine Or.inr ⟨_, G.mem_toCFG_rules.mpr ⟨_, hr, rfl⟩, rfl, ?_⟩
      have huv : G.toCFG.Derives ([.nonterminal B] ++ [.nonterminal C])
          ((u ++ v).map Symbol.terminal) := by
        rw [List.map_append]
        exact hu.append hv
      simpa only [QuadraticGreibachRule.output_toContextFreeRule, QuadraticGreibachRule.output,
        List.map_cons, List.singleton_append] using
        ContextFreeGrammar.Derives.append (u := [.terminal a]) (.refl _) huv

end QuadraticGreibachGrammar

/-! ### Rosenkrantz construction: Chomsky normal form to quadratic Greibach normal form -/

/-- Nonterminals of the Rosenkrantz quadratic Greibach grammar built from a CNF grammar over `N`.
`orig A` corresponds to the original nonterminal `A`, while `after B A` generates the nonempty
terminal suffixes `v` such that `A ⇒* B v` in the CNF grammar. -/
private inductive GreibachNT (N : Type)
  | orig (A : N)
  | after (B A : N)
deriving DecidableEq, Repr

namespace ChomskyNormalFormGrammar

variable {T : Type*}

/-- Drop any `S → ε` rule from a CNF grammar, keeping all `leaf` and `node` rules unchanged. -/
private abbrev withoutNil (G : ChomskyNormalFormGrammar T) : ChomskyNormalFormGrammar T where
  NT := G.NT
  initial := G.initial
  rules := G.rules
  nilRule := false
  initial_notMem_output h := by cases h

private theorem derives_withoutNil_iff_of_ne_nil {G : ChomskyNormalFormGrammar T} {A : G.NT}
    {w : List T} (hw : w ≠ []) :
    G.withoutNil.toCFG.Derives [.nonterminal A] (w.map .terminal) ↔
      G.toCFG.Derives [.nonterminal A] (w.map .terminal) := by
  suffices ∀ n (w : List T), w.length = n → w ≠ [] → ∀ A : G.NT,
      G.withoutNil.toCFG.Derives [.nonterminal A] (w.map .terminal) ↔
        G.toCFG.Derives [.nonterminal A] (w.map .terminal) from this w.length w rfl hw A
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen hne A
    rw [G.withoutNil.derives_iff_of_ne_nil hne, G.derives_iff_of_ne_nil hne]
    simp only [withoutNil]
    refine or_congr Iff.rfl (exists_congr fun B => exists_congr fun C =>
      exists_congr fun u => exists_congr fun v =>
      and_congr_right fun _ => and_congr_right fun hu => and_congr_right fun hv =>
      and_congr_right fun hwuv => ?_)
    have hulen : u.length < n := by
      have : 0 < v.length := List.length_pos_iff.mpr hv
      have := congrArg List.length hwuv
      simp only [List.length_append] at this
      omega
    have hvlen : v.length < n := by
      have : 0 < u.length := List.length_pos_iff.mpr hu
      have := congrArg List.length hwuv
      simp only [List.length_append] at this
      omega
    exact and_congr (ih u.length hulen u rfl hu B) (ih v.length hvlen v rfl hv C)

private theorem language_withoutNil (G : ChomskyNormalFormGrammar T) :
    G.withoutNil.toCFG.language = G.toCFG.language \ {[]} := by
  ext w
  change G.withoutNil.toCFG.Derives [.nonterminal G.initial] (w.map .terminal) ↔
    w ∈ G.toCFG.language ∧ w ≠ []
  by_cases hw : w = []
  · subst hw
    simp only [List.map_nil, ne_eq, not_true_eq_false, and_false, iff_false]
    rw [derives_nil_iff]
    simp [withoutNil]
  · simp [derives_withoutNil_iff_of_ne_nil hw, hw]

/-- Finite list of all nonterminals occurring in `G` (including `G.initial`). -/
private def activeNTs (G : ChomskyNormalFormGrammar T) : List G.NT :=
  G.initial :: G.rules.flatMap fun r => match r with
    | .leaf A _ => [A]
    | .node A B C => [A, B, C]

private theorem mem_activeNTs_of_leaf {G : ChomskyNormalFormGrammar T} {A : G.NT} {a : T}
    (h : .leaf A a ∈ G.rules) : A ∈ activeNTs G :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨.leaf A a, h, List.mem_singleton_self _⟩)

private theorem mem_activeNTs_of_node {G : ChomskyNormalFormGrammar T} {A B C : G.NT}
    (h : .node A B C ∈ G.rules) : A ∈ activeNTs G :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨.node A B C, h, List.mem_cons_self⟩)

private abbrev toQuadraticGreibachInternal (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] :
    QuadraticGreibachGrammar T where
  NT := GreibachNT G.NT
  initial := .orig G.initial
  rules :=
    (G.rules.filterMap fun
      | .leaf A a => some (.leaf (.orig A) a)
      | .node _ _ _ => none) ++
    ((activeNTs G).flatMap fun A => G.rules.filterMap fun
      | .leaf B a => some (.unary (.orig A) a (.after B A))
      | .node _ _ _ => none) ++
    (G.rules.flatMap fun
      | .node A B C => G.rules.filterMap fun
        | .leaf C' a => if C' = C then some (.leaf (.after B A) a) else none
        | .node _ _ _ => none
      | .leaf _ _ => []) ++
    (G.rules.flatMap fun
      | .node A B C => G.rules.filterMap fun
        | .leaf E a => some (.unary (.after B A) a (.after E C))
        | .node _ _ _ => none
      | .leaf _ _ => []) ++
    ((activeNTs G).flatMap fun A => G.rules.flatMap fun
      | .node D B C => G.rules.filterMap fun
        | .leaf C' a => if C' = C then some (.unary (.after B A) a (.after D A)) else none
        | .node _ _ _ => none
      | .leaf _ _ => []) ++
    ((activeNTs G).flatMap fun A => G.rules.flatMap fun
      | .node D B C => G.rules.filterMap fun
        | .leaf E a => some (.binary (.after B A) a (.after E C) (.after D A))
        | .node _ _ _ => none
      | .leaf _ _ => [])

/-- Effective Rosenkrantz conversion from a `ChomskyNormalFormGrammar` to a
`QuadraticGreibachGrammar` generating `G.toCFG.language \ {[]}` (and `G.toCFG.language` whenever
`G.nilRule = false`). -/
def toQuadraticGreibach (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] :
    QuadraticGreibachGrammar T :=
  G.toQuadraticGreibachInternal

private theorem leaf_orig_mem_toQuadraticGreibach {G : ChomskyNormalFormGrammar T}
    [DecidableEq G.NT] {A : G.NT} {a : T} :
    .leaf (.orig A) a ∈ G.toQuadraticGreibachInternal.rules ↔ .leaf A a ∈ G.rules := by
  simp only [toQuadraticGreibachInternal, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (((((h | ⟨_, _, h⟩) | ⟨r, _, h⟩) | ⟨r, _, h⟩) | ⟨_, _, r, _, h⟩) | ⟨_, _, r, _, h⟩)
    · obtain ⟨r, hr, h⟩ := List.mem_filterMap.mp h
      cases r with
      | leaf A' a' =>
        simp only [Option.some.injEq, QuadraticGreibachRule.leaf.injEq,
          GreibachNT.orig.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact hr
      | node _ _ _ => simp at h
    · obtain ⟨r, _, h⟩ := List.mem_filterMap.mp h
      cases r <;> simp at h
    · cases r with
      | leaf _ _ => simp at h
      | node _ _ _ =>
        obtain ⟨r', _, h⟩ := List.mem_filterMap.mp h
        cases r' <;> simp at h
    · cases r with
      | leaf _ _ => simp at h
      | node _ _ _ =>
        obtain ⟨r', _, h⟩ := List.mem_filterMap.mp h
        cases r' <;> simp at h
    · cases r with
      | leaf _ _ => simp at h
      | node _ _ _ =>
        obtain ⟨r', _, h⟩ := List.mem_filterMap.mp h
        cases r' <;> simp at h
    · cases r with
      | leaf _ _ => simp at h
      | node _ _ _ =>
        obtain ⟨r', _, h⟩ := List.mem_filterMap.mp h
        cases r' <;> simp at h
  · intro h
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (List.mem_filterMap.mpr ⟨.leaf A a, h, rfl⟩)))))

private theorem unary_orig_mem_toQuadraticGreibach {G : ChomskyNormalFormGrammar T}
    [DecidableEq G.NT] {A : G.NT} {a : T} {Y : GreibachNT G.NT} :
    .unary (.orig A) a Y ∈ G.toQuadraticGreibachInternal.rules ↔
      A ∈ activeNTs G ∧ ∃ B, Y = .after B A ∧ .leaf B a ∈ G.rules := by
  simp only [toQuadraticGreibachInternal, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (((((h | ⟨A', hA', h⟩) | ⟨r, _, h⟩) | ⟨r, _, h⟩) | ⟨_, _, r, _, h⟩) | ⟨_, _, r, _, h⟩)
    · obtain ⟨r, _, h⟩ := List.mem_filterMap.mp h
      cases r <;> simp at h
    · obtain ⟨r, hr, h⟩ := List.mem_filterMap.mp h
      cases r with
      | leaf B a' =>
        simp only [Option.some.injEq, QuadraticGreibachRule.unary.injEq, GreibachNT.orig.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hA', B, rfl, hr⟩
      | node _ _ _ => simp at h
    · cases r with
      | leaf _ _ => simp at h
      | node _ _ _ =>
        obtain ⟨r', _, h⟩ := List.mem_filterMap.mp h
        cases r' <;> simp at h
    · cases r with
      | leaf _ _ => simp at h
      | node _ _ _ =>
        obtain ⟨r', _, h⟩ := List.mem_filterMap.mp h
        cases r' <;> simp at h
    · cases r with
      | leaf _ _ => simp at h
      | node _ _ _ =>
        obtain ⟨r', _, h⟩ := List.mem_filterMap.mp h
        cases r' <;> simp at h
    · cases r with
      | leaf _ _ => simp at h
      | node _ _ _ =>
        obtain ⟨r', _, h⟩ := List.mem_filterMap.mp h
        cases r' <;> simp at h
  · rintro ⟨hA, B, rfl, hB⟩
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨A, hA,
      List.mem_filterMap.mpr ⟨.leaf B a, hB, rfl⟩⟩))))

private theorem binary_orig_notMem_toQuadraticGreibach {G : ChomskyNormalFormGrammar T}
    [DecidableEq G.NT] {A : G.NT} {a : T} {Y Z : GreibachNT G.NT} :
    .binary (.orig A) a Y Z ∉ G.toQuadraticGreibachInternal.rules := by
  simp only [toQuadraticGreibachInternal, List.mem_append, List.mem_flatMap]
  rintro (((((h | ⟨_, _, h⟩) | ⟨r, _, h⟩) | ⟨r, _, h⟩) | ⟨_, _, r, _, h⟩) | ⟨_, _, r, _, h⟩)
  · obtain ⟨r, _, h⟩ := List.mem_filterMap.mp h
    cases r <;> simp at h
  · obtain ⟨r, _, h⟩ := List.mem_filterMap.mp h
    cases r <;> simp at h
  · cases r with
    | leaf _ _ => simp at h
    | node _ _ _ =>
      obtain ⟨r', _, h⟩ := List.mem_filterMap.mp h
      cases r' <;> simp at h
  · cases r with
    | leaf _ _ => simp at h
    | node _ _ _ =>
      obtain ⟨r', _, h⟩ := List.mem_filterMap.mp h
      cases r' <;> simp at h
  · cases r with
    | leaf _ _ => simp at h
    | node _ _ _ =>
      obtain ⟨r', _, h⟩ := List.mem_filterMap.mp h
      cases r' <;> simp at h
  · cases r with
    | leaf _ _ => simp at h
    | node _ _ _ =>
      obtain ⟨r', _, h⟩ := List.mem_filterMap.mp h
      cases r' <;> simp at h

private theorem leaf_after_mem_toQuadraticGreibach {G : ChomskyNormalFormGrammar T}
    [DecidableEq G.NT] {B A : G.NT} {a : T} :
    .leaf (.after B A) a ∈ G.toQuadraticGreibachInternal.rules ↔
      ∃ C, .node A B C ∈ G.rules ∧ .leaf C a ∈ G.rules := by
  simp only [toQuadraticGreibachInternal, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (((((h | ⟨_, _, h⟩) | ⟨r, hr, h⟩) | ⟨r, _, h⟩) | ⟨_, _, r, _, h⟩) | ⟨_, _, r, _, h⟩)
    · obtain ⟨r, _, h⟩ := List.mem_filterMap.mp h
      cases r <;> simp at h
    · obtain ⟨r, _, h⟩ := List.mem_filterMap.mp h
      cases r <;> simp at h
    · cases r with
      | leaf _ _ => simp at h
      | node A' B' C =>
        obtain ⟨r', hr', h⟩ := List.mem_filterMap.mp h
        cases r' with
        | node _ _ _ => simp at h
        | leaf C' a' =>
          simp only [Option.ite_none_right_eq_some, Option.some.injEq,
            QuadraticGreibachRule.leaf.injEq, GreibachNT.after.injEq] at h
          obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := h
          exact ⟨C', hr, hr'⟩
    · cases r with
      | leaf _ _ => simp at h
      | node _ _ _ =>
        obtain ⟨r', _, h⟩ := List.mem_filterMap.mp h
        cases r' <;> simp at h
    · cases r with
      | leaf _ _ => simp at h
      | node _ _ _ =>
        obtain ⟨r', _, h⟩ := List.mem_filterMap.mp h
        cases r' <;> simp at h
    · cases r with
      | leaf _ _ => simp at h
      | node _ _ _ =>
        obtain ⟨r', _, h⟩ := List.mem_filterMap.mp h
        cases r' <;> simp at h
  · rintro ⟨C, hnode, hleaf⟩
    refine Or.inl (Or.inl (Or.inl (Or.inr ⟨.node A B C, hnode, ?_⟩)))
    exact List.mem_filterMap.mpr ⟨.leaf C a, hleaf, by simp⟩

private theorem unary_after_mem_toQuadraticGreibach {G : ChomskyNormalFormGrammar T}
    [DecidableEq G.NT] {B A : G.NT} {a : T} {Y : GreibachNT G.NT} :
    .unary (.after B A) a Y ∈ G.toQuadraticGreibachInternal.rules ↔
      (∃ C E, Y = .after E C ∧ .node A B C ∈ G.rules ∧ .leaf E a ∈ G.rules) ∨
      (A ∈ activeNTs G ∧ ∃ D C, Y = .after D A ∧ .node D B C ∈ G.rules ∧ .leaf C a ∈ G.rules) := by
  simp only [toQuadraticGreibachInternal, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (((((h | ⟨_, _, h⟩) | ⟨r, _, h⟩) | ⟨r, hr, h⟩) | ⟨A', hA', r, hr, h⟩) |
      ⟨_, _, r, _, h⟩)
    · obtain ⟨r, _, h⟩ := List.mem_filterMap.mp h
      cases r <;> simp at h
    · obtain ⟨r, _, h⟩ := List.mem_filterMap.mp h
      cases r <;> simp at h
    · cases r with
      | leaf _ _ => simp at h
      | node _ _ _ =>
        obtain ⟨r', _, h⟩ := List.mem_filterMap.mp h
        cases r' <;> simp at h
    · cases r with
      | leaf _ _ => simp at h
      | node A' B' C =>
        obtain ⟨r', hr', h⟩ := List.mem_filterMap.mp h
        cases r' with
        | node _ _ _ => simp at h
        | leaf E a' =>
          simp only [Option.some.injEq, QuadraticGreibachRule.unary.injEq,
            GreibachNT.after.injEq] at h
          obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
          exact Or.inl ⟨C, E, rfl, hr, hr'⟩
    · cases r with
      | leaf _ _ => simp at h
      | node D B' C =>
        obtain ⟨r', hr', h⟩ := List.mem_filterMap.mp h
        cases r' with
        | node _ _ _ => simp at h
        | leaf C' a' =>
          simp only [Option.ite_none_right_eq_some, Option.some.injEq,
            QuadraticGreibachRule.unary.injEq, GreibachNT.after.injEq] at h
          obtain ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩ := h
          exact Or.inr ⟨hA', D, C', rfl, hr, hr'⟩
    · cases r with
      | leaf _ _ => simp at h
      | node _ _ _ =>
        obtain ⟨r', _, h⟩ := List.mem_filterMap.mp h
        cases r' <;> simp at h
  · rintro (⟨C, E, rfl, hnode, hleaf⟩ | ⟨hA, D, C, rfl, hnode, hleaf⟩)
    · refine Or.inl (Or.inl (Or.inr ⟨.node A B C, hnode, ?_⟩))
      exact List.mem_filterMap.mpr ⟨.leaf E a, hleaf, rfl⟩
    · refine Or.inl (Or.inr ⟨A, hA, .node D B C, hnode, ?_⟩)
      exact List.mem_filterMap.mpr ⟨.leaf C a, hleaf, by simp⟩

private theorem binary_after_mem_toQuadraticGreibach {G : ChomskyNormalFormGrammar T}
    [DecidableEq G.NT] {B A : G.NT} {a : T} {Y Z : GreibachNT G.NT} :
    .binary (.after B A) a Y Z ∈ G.toQuadraticGreibachInternal.rules ↔
      A ∈ activeNTs G ∧ ∃ D C E, Y = .after E C ∧ Z = .after D A ∧
        .node D B C ∈ G.rules ∧ .leaf E a ∈ G.rules := by
  simp only [toQuadraticGreibachInternal, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (((((h | ⟨_, _, h⟩) | ⟨r, _, h⟩) | ⟨r, _, h⟩) | ⟨_, _, r, _, h⟩) | ⟨A', hA', r, hr, h⟩)
    · obtain ⟨r, _, h⟩ := List.mem_filterMap.mp h
      cases r <;> simp at h
    · obtain ⟨r, _, h⟩ := List.mem_filterMap.mp h
      cases r <;> simp at h
    · cases r with
      | leaf _ _ => simp at h
      | node _ _ _ =>
        obtain ⟨r', _, h⟩ := List.mem_filterMap.mp h
        cases r' <;> simp at h
    · cases r with
      | leaf _ _ => simp at h
      | node _ _ _ =>
        obtain ⟨r', _, h⟩ := List.mem_filterMap.mp h
        cases r' <;> simp at h
    · cases r with
      | leaf _ _ => simp at h
      | node _ _ _ =>
        obtain ⟨r', _, h⟩ := List.mem_filterMap.mp h
        cases r' <;> simp at h
    · cases r with
      | leaf _ _ => simp at h
      | node D B' C =>
        obtain ⟨r', hr', h⟩ := List.mem_filterMap.mp h
        cases r' with
        | node _ _ _ => simp at h
        | leaf E a' =>
          simp only [Option.some.injEq, QuadraticGreibachRule.binary.injEq,
            GreibachNT.after.injEq] at h
          obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := h
          exact ⟨hA', D, C, E, rfl, rfl, hr, hr'⟩
  · rintro ⟨hA, D, C, E, rfl, rfl, hnode, hleaf⟩
    refine Or.inr ⟨A, hA, .node D B C, hnode, ?_⟩
    exact List.mem_filterMap.mpr ⟨.leaf E a, hleaf, rfl⟩

private theorem withoutNil_produces_leaf {G : ChomskyNormalFormGrammar T} {A : G.NT} {a : T}
    (h : .leaf A a ∈ G.rules) :
    G.withoutNil.toCFG.Produces [.nonterminal A] [.terminal a] :=
  ContextFreeGrammar.produces_nonterminal_iff.mpr
    ⟨_, G.withoutNil.mem_toCFG_rules.mpr (Or.inl ⟨.leaf A a, h, rfl⟩), rfl, rfl⟩

private theorem withoutNil_produces_node {G : ChomskyNormalFormGrammar T} {A B C : G.NT}
    (h : .node A B C ∈ G.rules) :
    G.withoutNil.toCFG.Produces [.nonterminal A] [.nonterminal B, .nonterminal C] :=
  ContextFreeGrammar.produces_nonterminal_iff.mpr
    ⟨_, G.withoutNil.mem_toCFG_rules.mpr (Or.inl ⟨.node A B C, h, rfl⟩), rfl, rfl⟩

/-- Soundness of the Rosenkrantz construction: every derivation in `G.toQuadraticGreibach` simulates
a derivation in `G.withoutNil`. -/
private theorem toQuadraticGreibach_sound {G : ChomskyNormalFormGrammar T} [DecidableEq G.NT]
    (n : ℕ) :
    ∀ w : List T, w.length = n →
      (∀ A : G.NT, G.toQuadraticGreibachInternal.toCFG.Derives [.nonterminal (.orig A)]
        (w.map .terminal) →
        G.withoutNil.toCFG.Derives [.nonterminal A] (w.map .terminal)) ∧
      (∀ B A : G.NT, G.toQuadraticGreibachInternal.toCFG.Derives [.nonterminal (.after B A)]
        (w.map .terminal) →
        G.withoutNil.toCFG.Derives [.nonterminal A] (.nonterminal B :: w.map .terminal)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen
    have ih_after : ∀ {v : List T} {B A : G.NT}, v.length < n →
        G.toQuadraticGreibachInternal.toCFG.Derives [.nonterminal (.after B A)] (v.map .terminal) →
        G.withoutNil.toCFG.Derives [.nonterminal A] (.nonterminal B :: v.map .terminal) :=
      fun hlt hd => (ih _ hlt _ rfl).2 _ _ hd
    constructor
    · intro A hd
      rcases QuadraticGreibachGrammar.derives_iff.mp hd with
        ⟨a, rfl, hr⟩ | ⟨a, Y, v, rfl, hr, hv⟩ | ⟨a, Y, Z, u, v, rfl, hr, _, _⟩
      · exact (withoutNil_produces_leaf (leaf_orig_mem_toQuadraticGreibach.mp hr)).single
      · obtain ⟨_, B, rfl, hleaf⟩ := unary_orig_mem_toQuadraticGreibach.mp hr
        have hBA := ih_after (by simp at hlen; omega) hv
        have hstep : G.withoutNil.toCFG.Derives (.nonterminal B :: v.map .terminal)
            ((a :: v).map .terminal) :=
          (withoutNil_produces_leaf hleaf).single.append_right (v.map .terminal)
        exact hBA.trans hstep
      · exact absurd hr binary_orig_notMem_toQuadraticGreibach
    · intro B A hd
      rcases QuadraticGreibachGrammar.derives_iff.mp hd with
        ⟨a, rfl, hr⟩ | ⟨a, Y, v, rfl, hr, hv⟩ | ⟨a, Y, Z, u, v, rfl, hr, hu, hv⟩
      · obtain ⟨C, hnode, hleaf⟩ := leaf_after_mem_toQuadraticGreibach.mp hr
        exact (withoutNil_produces_node hnode).trans_derives
          ((withoutNil_produces_leaf hleaf).single.append_left [.nonterminal B])
      · rcases unary_after_mem_toQuadraticGreibach.mp hr with
          ⟨C, E, rfl, hnode, hleaf⟩ | ⟨_, D, C, rfl, hnode, hleaf⟩
        · have hEC := ih_after (by simp at hlen; omega) hv
          have hC : G.withoutNil.toCFG.Derives [.nonterminal C] ((a :: v).map .terminal) :=
            hEC.trans ((withoutNil_produces_leaf hleaf).single.append_right (v.map .terminal))
          exact (withoutNil_produces_node hnode).trans_derives (hC.append_left [.nonterminal B])
        · have hDA := ih_after (by simp at hlen; omega) hv
          have hD : G.withoutNil.toCFG.Derives [.nonterminal D]
              [.nonterminal B, .terminal a] :=
            (withoutNil_produces_node hnode).trans_derives
              ((withoutNil_produces_leaf hleaf).single.append_left [.nonterminal B])
          exact hDA.trans (by simpa using hD.append_right (v.map .terminal))
      · obtain ⟨_, D, C, E, rfl, rfl, hnode, hleaf⟩ := binary_after_mem_toQuadraticGreibach.mp hr
        have hulen : u.length < n := by simp [List.length_append] at hlen; omega
        have hvlen : v.length < n := by simp [List.length_append] at hlen; omega
        have hC : G.withoutNil.toCFG.Derives [.nonterminal C] ((a :: u).map .terminal) :=
          (ih_after hulen hu).trans
            ((withoutNil_produces_leaf hleaf).single.append_right (u.map .terminal))
        have hDA := ih_after hvlen hv
        have hD : G.withoutNil.toCFG.Derives [.nonterminal D]
            (.nonterminal B :: (a :: u).map .terminal) :=
          (withoutNil_produces_node hnode).trans_derives (hC.append_left [.nonterminal B])
        exact hDA.trans (by simpa [List.map_append] using hD.append_right (v.map .terminal))

/-- In `G.withoutNil` (no `ε`-rule, no unit rules), a single nonterminal derives only itself among
single nonterminals. -/
private theorem eq_of_withoutNil_derives_nonterminal {G : ChomskyNormalFormGrammar T} {A B : G.NT}
    (h : G.withoutNil.toCFG.Derives [.nonterminal A] [.nonterminal B]) : A = B := by
  rcases ContextFreeGrammar.derives_nonterminal_iff.mp h with heq | ⟨r, hr, hA, hd⟩
  · exact (Symbol.nonterminal.inj (List.singleton_inj.mp heq)).symm
  · rcases G.withoutNil.mem_toCFG_rules.mp hr with ⟨r', _, rfl⟩ | ⟨hn, _⟩
    · cases r' with
      | leaf _ a =>
        have := (ContextFreeGrammar.derives_map_terminal_iff (w := [a])).mp hd
        simp at this
      | node _ X Y =>
        obtain ⟨x, y, hx, hy, hxy⟩ :=
          (show G.withoutNil.toCFG.Derives ([.nonterminal X] ++ [.nonterminal Y]) _
            from hd).append_split
        have hxne : x ≠ [] := fun hnil => by
          rw [hnil, derives_nil_iff] at hx
          simp [withoutNil] at hx
        have hyne : y ≠ [] := fun hnil => by
          rw [hnil, derives_nil_iff] at hy
          simp [withoutNil] at hy
        have hlen := congrArg List.length hxy
        simp only [List.length_singleton, List.length_append] at hlen
        have hxpos : 0 < x.length := List.length_pos_iff.mpr hxne
        have hypos : 0 < y.length := List.length_pos_iff.mpr hyne
        omega
    · cases hn

/-- Top-of-spine decomposition of `A ⇒* B w` (for `w ≠ []`) in `G.withoutNil`. -/
private theorem withoutNil_spine_top {G : ChomskyNormalFormGrammar T} {A B : G.NT} {w : List T}
    (hw : w ≠ [])
    (h : G.withoutNil.toCFG.Derives [.nonterminal A] (.nonterminal B :: w.map .terminal)) :
    (∃ C, .node A B C ∈ G.rules ∧ G.withoutNil.toCFG.Derives [.nonterminal C] (w.map .terminal)) ∨
    (∃ E F u v, .node A E F ∈ G.rules ∧ u ≠ [] ∧ v ≠ [] ∧ w = u ++ v ∧
      G.withoutNil.toCFG.Derives [.nonterminal E] (.nonterminal B :: u.map .terminal) ∧
      G.withoutNil.toCFG.Derives [.nonterminal F] (v.map .terminal)) := by
  rcases ContextFreeGrammar.derives_nonterminal_iff.mp h with heq | ⟨r, hr, hA, hd⟩
  · simp [hw] at heq
  · rcases G.withoutNil.mem_toCFG_rules.mp hr with ⟨r', hr', rfl⟩ | ⟨hn, _⟩
    · cases r' with
      | leaf _ a =>
        have := (ContextFreeGrammar.derives_map_terminal_iff (w := [a])).mp hd
        simp at this
      | node A' E F =>
        simp only [ChomskyNormalFormRule.input_toContextFreeRule,
          ChomskyNormalFormRule.input] at hA
        subst hA
        obtain ⟨x, y, hx, hy, hxy⟩ :=
          (show G.withoutNil.toCFG.Derives ([.nonterminal E] ++ [.nonterminal F]) _
            from hd).append_split
        cases x with
        | nil =>
          rw [derives_nil_iff] at hx
          simp [withoutNil] at hx
        | cons s xs =>
          simp only [List.cons_append, List.cons.injEq] at hxy
          obtain ⟨rfl, htail⟩ := hxy
          obtain ⟨u, v, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp htail
          have hvne : v ≠ [] := fun hnil => by
            rw [hnil, List.map_nil, derives_nil_iff] at hy
            simp [withoutNil] at hy
          by_cases hune : u = []
          · subst hune
            simp only [List.map_nil] at hx
            have hEB := eq_of_withoutNil_derives_nonterminal hx
            subst hEB
            exact Or.inl ⟨F, hr', by simpa using hy⟩
          · exact Or.inr ⟨E, F, u, v, hr', hune, hvne, rfl, hx, hy⟩
    · cases hn

/-- Bottom-of-spine decomposition of `A ⇒* B w` (for `w ≠ []`) in `G.withoutNil`. -/
private theorem withoutNil_spine_bottom {G : ChomskyNormalFormGrammar T} :
    ∀ n (w : List T), w.length = n → w ≠ [] → ∀ A B : G.NT,
      G.withoutNil.toCFG.Derives [.nonterminal A] (.nonterminal B :: w.map .terminal) →
      A ∈ activeNTs G ∧
        ((∃ C, .node A B C ∈ G.rules ∧
            G.withoutNil.toCFG.Derives [.nonterminal C] (w.map .terminal)) ∨
          (∃ D C u v, .node D B C ∈ G.rules ∧ u ≠ [] ∧ v ≠ [] ∧ w = u ++ v ∧
            G.withoutNil.toCFG.Derives [.nonterminal C] (u.map .terminal) ∧
            G.withoutNil.toCFG.Derives [.nonterminal A] (.nonterminal D :: v.map .terminal))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen hw A B h
    rcases withoutNil_spine_top hw h with
      ⟨C, hnode, hC⟩ | ⟨E, F, u, v, hnode, hu, hv, rfl, hE, hF⟩
    · exact ⟨mem_activeNTs_of_node hnode, Or.inl ⟨C, hnode, hC⟩⟩
    · have hulen : u.length < n := by
        have : 0 < v.length := List.length_pos_iff.mpr hv
        simp only [List.length_append] at hlen
        omega
      refine ⟨mem_activeNTs_of_node hnode, Or.inr ?_⟩
      rcases (ih u.length hulen u rfl hu E B hE).2 with
        ⟨C, hEB, hC⟩ | ⟨D, C, u₁, u₂, hDB, hu₁, hu₂, rfl, hC, hED⟩
      · exact ⟨E, C, u, v, hEB, hu, hv, rfl, hC,
          (withoutNil_produces_node hnode).trans_derives (hF.append_left [.nonterminal E])⟩
      · refine ⟨D, C, u₁, u₂ ++ v, hDB, hu₁, List.append_ne_nil_of_right_ne_nil u₂ hv,
          List.append_assoc u₁ u₂ v, hC, ?_⟩
        have hEF : G.withoutNil.toCFG.Derives ([.nonterminal E] ++ [.nonterminal F])
            (.nonterminal D :: (u₂ ++ v).map .terminal) := by
          simpa [List.map_append] using hED.append hF
        exact (withoutNil_produces_node hnode).trans_derives hEF

/-- Leftmost-leaf decomposition of a terminal-word derivation `A ⇒* a :: v` in `G.withoutNil`. -/
private theorem withoutNil_leftmost_leaf {G : ChomskyNormalFormGrammar T} :
    ∀ n (v : List T), v.length = n → ∀ (A : G.NT) (a : T),
      G.withoutNil.toCFG.Derives [.nonterminal A] ((a :: v).map .terminal) →
      A ∈ activeNTs G ∧
        ((v = [] ∧ .leaf A a ∈ G.rules) ∨
          (v ≠ [] ∧ ∃ B, .leaf B a ∈ G.rules ∧
            G.withoutNil.toCFG.Derives [.nonterminal A] (.nonterminal B :: v.map .terminal))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hlen A a h
    rcases (G.withoutNil.derives_iff_of_ne_nil (List.cons_ne_nil a v)).mp h with
      ⟨a', ha', hleaf⟩ | ⟨D, C, u, w₂, hnode, hu, hw₂, huv, hD, hC⟩
    · simp only [List.cons.injEq] at ha'
      obtain ⟨rfl, rfl⟩ := ha'
      exact ⟨mem_activeNTs_of_leaf hleaf, Or.inl ⟨rfl, hleaf⟩⟩
    · cases u with
      | nil => exact absurd rfl hu
      | cons a' u' =>
        simp only [List.cons_append, List.cons.injEq] at huv
        obtain ⟨rfl, rfl⟩ := huv
        have hu'len : u'.length < n := by
          have : 0 < w₂.length := List.length_pos_iff.mpr hw₂
          simp only [List.length_append] at hlen
          omega
        refine ⟨mem_activeNTs_of_node hnode,
          Or.inr ⟨List.append_ne_nil_of_right_ne_nil u' hw₂, ?_⟩⟩
        rcases (ih u'.length hu'len u' rfl D a hD).2 with
          ⟨rfl, hleaf⟩ | ⟨_, B, hleaf, hDB⟩
        · exact ⟨D, hleaf, by
            simpa using (withoutNil_produces_node hnode).trans_derives
              (hC.append_left [.nonterminal D])⟩
        · exact ⟨B, hleaf, (withoutNil_produces_node hnode).trans_derives
            (by simpa [List.map_append] using hDB.append hC)⟩

/-- Completeness of the Rosenkrantz construction: every nonempty derivation in `G.withoutNil` is
realized in `G.toQuadraticGreibach`. -/
private theorem toQuadraticGreibach_complete {G : ChomskyNormalFormGrammar T} [DecidableEq G.NT]
    (n : ℕ) :
    ∀ w : List T, w.length = n →
      (∀ A : G.NT, G.withoutNil.toCFG.Derives [.nonterminal A] (w.map .terminal) →
        G.toQuadraticGreibachInternal.toCFG.Derives [.nonterminal (.orig A)] (w.map .terminal)) ∧
      (w ≠ [] → ∀ B A : G.NT,
        G.withoutNil.toCFG.Derives [.nonterminal A] (.nonterminal B :: w.map .terminal) →
        G.toQuadraticGreibachInternal.toCFG.Derives [.nonterminal (.after B A)]
          (w.map .terminal)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen
    have ih_after : ∀ {v : List T} {B A : G.NT}, v.length < n → v ≠ [] →
        G.withoutNil.toCFG.Derives [.nonterminal A] (.nonterminal B :: v.map .terminal) →
        G.toQuadraticGreibachInternal.toCFG.Derives [.nonterminal (.after B A)]
          (v.map .terminal) :=
      fun hlt hne hd => (ih _ hlt _ rfl).2 hne _ _ hd
    constructor
    · intro A hA
      cases w with
      | nil =>
        rw [List.map_nil, derives_nil_iff] at hA
        simp [withoutNil] at hA
      | cons a v =>
        obtain ⟨hactive, hleaf | ⟨hvne, B, hleaf, hBA⟩⟩ :=
          withoutNil_leftmost_leaf v.length v rfl A a hA
        · rcases hleaf with ⟨rfl, hleaf⟩
          exact QuadraticGreibachGrammar.derives_iff.mpr <|
            Or.inl ⟨a, rfl, leaf_orig_mem_toQuadraticGreibach.mpr hleaf⟩
        · refine QuadraticGreibachGrammar.derives_iff.mpr <| Or.inr (Or.inl ⟨a, .after B A, v, rfl,
            unary_orig_mem_toQuadraticGreibach.mpr ⟨hactive, B, rfl, hleaf⟩, ?_⟩)
          exact ih_after (by simp at hlen; omega) hvne hBA
    · intro hwne B A hBA
      obtain ⟨hactive, ⟨C, hnode, hC⟩ | ⟨D, C, u, v, hnode, hu, hv, rfl, hC, hDA⟩⟩ :=
        withoutNil_spine_bottom w.length w rfl hwne A B hBA
      · cases w with
        | nil => exact absurd rfl hwne
        | cons a w' =>
          rcases (withoutNil_leftmost_leaf w'.length w' rfl C a hC).2 with
            ⟨rfl, hleaf⟩ | ⟨hw'ne, E, hleaf, hCE⟩
          · exact QuadraticGreibachGrammar.derives_iff.mpr <|
              Or.inl ⟨a, rfl, leaf_after_mem_toQuadraticGreibach.mpr ⟨C, hnode, hleaf⟩⟩
          · refine QuadraticGreibachGrammar.derives_iff.mpr <| Or.inr (Or.inl ⟨a, .after E C, w',
              rfl, unary_after_mem_toQuadraticGreibach.mpr (Or.inl ⟨C, E, rfl, hnode, hleaf⟩), ?_⟩)
            exact ih_after (by simp at hlen; omega) hw'ne hCE
      · have hvlt : v.length < n := by
          have : 0 < u.length := List.length_pos_iff.mpr hu
          simp only [List.length_append] at hlen
          omega
        have hDA' := ih_after hvlt hv hDA
        cases u with
        | nil => exact absurd rfl hu
        | cons a u' =>
          rcases (withoutNil_leftmost_leaf u'.length u' rfl C a hC).2 with
            ⟨rfl, hleaf⟩ | ⟨hu'ne, E, hleaf, hCE⟩
          · exact QuadraticGreibachGrammar.derives_iff.mpr <| Or.inr (Or.inl ⟨a, .after D A, v, rfl,
              unary_after_mem_toQuadraticGreibach.mpr (Or.inr ⟨hactive, D, C, rfl, hnode, hleaf⟩),
              hDA'⟩)
          · have hu'lt : u'.length < n := by
              simp only [List.length_append, List.length_cons] at hlen
              omega
            refine QuadraticGreibachGrammar.derives_iff.mpr <|
              Or.inr (Or.inr ⟨a, .after E C, .after D A, u', v, rfl,
                binary_after_mem_toQuadraticGreibach.mpr
                  ⟨hactive, D, C, E, rfl, rfl, hnode, hleaf⟩,
                ih_after hu'lt hu'ne hCE, hDA'⟩)

/-- `G.toQuadraticGreibach` generates exactly the nonempty words of `G.toCFG.language`. -/
theorem language_toQuadraticGreibach (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT] :
    G.toQuadraticGreibach.toCFG.language = G.toCFG.language \ {[]} := by
  rw [← G.language_withoutNil]
  ext w
  exact ⟨(toQuadraticGreibach_sound w.length w rfl).1 G.initial,
    (toQuadraticGreibach_complete w.length w rfl).1 G.initial⟩

/-- When a Chomsky normal form grammar has no `S → ε` rule, `G.toQuadraticGreibach` is equivalent
to `G`. -/
theorem language_toQuadraticGreibach_of_nilRule_false (G : ChomskyNormalFormGrammar T)
    [DecidableEq G.NT] (h : G.nilRule = false) :
    G.toQuadraticGreibach.toCFG.language = G.toCFG.language := by
  rw [G.language_toQuadraticGreibach]
  ext w
  exact ⟨fun hw => hw.1, fun hw => ⟨hw, fun hnil => by
    rw [hnil, G.mem_language_nil_iff, h] at hw
    cases hw⟩⟩

end ChomskyNormalFormGrammar

/-! ### Separate empty-word handling for quadratic Greibach grammars -/

namespace QuadraticGreibachGrammar

variable {T : Type*}

private def liftRule {N : Type} (r : QuadraticGreibachRule T N) :
    QuadraticGreibachRule T (Option N) :=
  match r with
  | .leaf A a => .leaf (some A) a
  | .unary A a B => .unary (some A) a (some B)
  | .binary A a B C => .binary (some A) a (some B) (some C)

private def liftInitialRule {N : Type} (r : QuadraticGreibachRule T N) :
    QuadraticGreibachRule T (Option N) :=
  match r with
  | .leaf _ a => .leaf none a
  | .unary _ a B => .unary none a (some B)
  | .binary _ a B C => .binary none a (some B) (some C)

open Classical in
private noncomputable abbrev withNilInternal (G : QuadraticGreibachGrammar T) :
    ContextFreeGrammar T where
  NT := Option G.NT
  initial := none
  rules :=
    insert ⟨none, []⟩
      ((G.rules.map (fun r => (liftRule r).toContextFreeRule)).toFinset ∪
        ((G.rules.filter fun r => decide (r.input = G.initial)).map
          (fun r => (liftInitialRule r).toContextFreeRule)).toFinset)

/-- Extend a quadratic Greibach grammar with a fresh start symbol carrying the single `ε`-rule
`initial → ε` (with `initial` absent from every right-hand side) and copies of the initial
quadratic Greibach rules. This generates `insert [] G.toCFG.language`. -/
noncomputable def withNil (G : QuadraticGreibachGrammar T) : ContextFreeGrammar T :=
  G.withNilInternal

/-- The fresh start symbol of `G.withNil` never occurs on any right-hand side. -/
theorem withNil_initial_notMem_output (G : QuadraticGreibachGrammar T)
    {r : ContextFreeRule T G.withNil.NT} (hr : r ∈ G.withNil.rules) :
    Symbol.nonterminal G.withNil.initial ∉ r.output := by
  classical
  unfold withNil at r hr ⊢
  simp only [withNilInternal, Finset.mem_insert, Finset.mem_union, List.mem_toFinset, List.mem_map,
    List.mem_filter, decide_eq_true_eq] at hr ⊢
  rcases hr with rfl | ⟨r', _, rfl⟩ | ⟨r', _, rfl⟩
  · simp
  · cases r' <;> simp [liftRule, QuadraticGreibachRule.output]
  · cases r' <;> simp [liftInitialRule, QuadraticGreibachRule.output]

/-- Every rule of `G.withNil` is either `initial → ε` or a quadratic Greibach rule. -/
theorem withNil_rules_mem (G : QuadraticGreibachGrammar T)
    {r : ContextFreeRule T G.withNil.NT} (hr : r ∈ G.withNil.rules) :
    r = ⟨G.withNil.initial, []⟩ ∨
      ∃ r' : QuadraticGreibachRule T G.withNil.NT, r'.toContextFreeRule = r := by
  classical
  unfold withNil at r hr ⊢
  simp only [withNilInternal, Finset.mem_insert, Finset.mem_union, List.mem_toFinset, List.mem_map,
    List.mem_filter, decide_eq_true_eq] at hr ⊢
  rcases hr with rfl | ⟨r', _, rfl⟩ | ⟨r', _, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨liftRule r', rfl⟩
  · exact Or.inr ⟨liftInitialRule r', rfl⟩

private def liftSym {N : Type} : Symbol T N → Symbol T (Option N)
  | .terminal a => .terminal a
  | .nonterminal A => .nonterminal (some A)

private theorem liftRule_output {N : Type} (r : QuadraticGreibachRule T N) :
    (liftRule r).output = r.output.map liftSym := by
  cases r <;> rfl

private theorem liftInitialRule_output {N : Type} (r : QuadraticGreibachRule T N) :
    (liftInitialRule r).output = r.output.map liftSym := by
  cases r <;> rfl

private theorem withNil_derives_of_some {G : QuadraticGreibachGrammar T}
    {u v : List (Symbol T G.NT)} (h : G.toCFG.Derives u v) :
    G.withNilInternal.Derives (u.map liftSym) (v.map liftSym) := by
  classical
  induction h with
  | refl => exact .refl _
  | tail _ hp ih =>
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨r', hr', rfl⟩ := G.mem_toCFG_rules.mp hr
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    have hrule : (liftRule r').toContextFreeRule ∈ G.withNilInternal.rules := by
      simp only [withNilInternal, Finset.mem_insert, Finset.mem_union, List.mem_toFinset,
        List.mem_map]
      exact Or.inr (Or.inl ⟨r', hr', rfl⟩)
    have hstep : G.withNilInternal.Produces
        (p.map liftSym ++ [.nonterminal (some r'.input)] ++ q.map liftSym)
        (p.map liftSym ++ (liftRule r').output ++ q.map liftSym) :=
      ⟨(liftRule r').toContextFreeRule, hrule, by
        have hin : (liftRule r').input = some r'.input := by cases r' <;> rfl
        simpa [QuadraticGreibachRule.input_toContextFreeRule, hin] using
          ContextFreeRule.rewrites_of_exists_parts (liftRule r').toContextFreeRule
            (p.map liftSym) (q.map liftSym)⟩
    refine ih.trans_produces ?_
    simpa [List.map_append, liftSym, liftRule_output] using hstep

private theorem derives_of_withNil_some {G : QuadraticGreibachGrammar T}
    {u : List (Symbol T G.NT)} {v : List (Symbol T (Option G.NT))}
    (h : G.withNilInternal.Derives (u.map liftSym) v) :
    ∃ v', v = v'.map liftSym ∧ G.toCFG.Derives u v' := by
  classical
  induction h with
  | refl => exact ⟨u, rfl, .refl _⟩
  | tail _ hp ih =>
    obtain ⟨v', rfl, hv'⟩ := ih
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨p, q, hpq, rfl⟩ := hrw.exists_parts
    have hno : Symbol.nonterminal none ∉ v'.map liftSym := by
      simp only [List.mem_map, not_exists, not_and]
      intro s _
      cases s <;> simp [liftSym]
    have hrin : r.input ≠ none := fun hnone => by
      apply hno
      rw [hpq, hnone]
      simp
    simp only [withNilInternal, Finset.mem_insert, Finset.mem_union, List.mem_toFinset,
      List.mem_map, List.mem_filter, decide_eq_true_eq] at hr
    rcases hr with rfl | ⟨r', hr', rfl⟩ | ⟨r', _, rfl⟩
    · exact absurd rfl hrin
    · have hin : (liftRule r').input = some r'.input := by cases r' <;> rfl
      rw [QuadraticGreibachRule.input_toContextFreeRule, hin] at hpq
      obtain ⟨pm, q', rfl, hpm, hq⟩ := List.map_eq_append_iff.mp hpq
      obtain ⟨p', mid, rfl, hp', hmid⟩ := List.map_eq_append_iff.mp hpm
      cases mid with
      | nil => simp at hmid
      | cons s ms =>
        cases ms with
        | cons _ _ => simp at hmid
        | nil =>
          cases s with
          | terminal _ => simp [liftSym] at hmid
          | nonterminal A =>
            simp only [List.map_singleton, List.singleton_inj, liftSym,
              Symbol.nonterminal.injEq, Option.some.injEq] at hmid
            subst hmid
            refine ⟨p' ++ r'.output ++ q', by
              simp [hp', hq, liftRule_output,
                QuadraticGreibachRule.output_toContextFreeRule], ?_⟩
            have hstep : G.toCFG.Produces (p' ++ [.nonterminal r'.input] ++ q')
                (p' ++ r'.output ++ q') :=
              ⟨r'.toContextFreeRule, G.mem_toCFG_rules.mpr ⟨r', hr', rfl⟩,
                ContextFreeRule.rewrites_of_exists_parts r'.toContextFreeRule p' q'⟩
            exact hv'.trans_produces hstep
    · have hin : (liftInitialRule r').input = none := by cases r' <;> rfl
      exact absurd hin hrin

/-- `G.withNil` generates `insert [] G.toCFG.language`. -/
theorem language_withNil (G : QuadraticGreibachGrammar T) :
    G.withNil.language = insert [] G.toCFG.language := by
  classical
  change G.withNilInternal.language = insert [] G.toCFG.language
  ext w
  change G.withNilInternal.Derives [.nonterminal none] (w.map .terminal) ↔
    w = [] ∨ G.toCFG.Derives [.nonterminal G.initial] (w.map .terminal)
  have hmap : ∀ u : List T, (u.map Symbol.terminal).map (liftSym (T := T) (N := G.NT)) =
      u.map Symbol.terminal := fun u => by
    induction u with
    | nil => rfl
    | cons a us ih => simp [liftSym, ih]
  constructor
  · intro hw
    rcases ContextFreeGrammar.derives_nonterminal_iff.mp hw with heq | ⟨r, hr, hrin, hd⟩
    · cases w <;> simp at heq
    · simp only [withNilInternal, Finset.mem_insert, Finset.mem_union, List.mem_toFinset,
        List.mem_map, List.mem_filter, decide_eq_true_eq] at hr
      rcases hr with rfl | ⟨r', _, rfl⟩ | ⟨r', ⟨hr', hinit⟩, rfl⟩
      · have hnil := (ContextFreeGrammar.derives_map_terminal_iff (w := [])).mp hd
        exact Or.inl (List.map_eq_nil_iff.mp hnil)
      · have hin : (liftRule r').input = some r'.input := by cases r' <;> rfl
        simp [hin, withNilInternal] at hrin
      · rw [QuadraticGreibachRule.output_toContextFreeRule, liftInitialRule_output] at hd
        obtain ⟨v', hv', hder⟩ := derives_of_withNil_some hd
        have hwv : v' = w.map Symbol.terminal := by
          have hlift_inj : Function.Injective (liftSym (T := T) (N := G.NT)) := by
            intro x y hxy
            cases x <;> cases y <;> simp [liftSym] at hxy <;> simp [hxy]
          exact List.map_injective_iff.mpr hlift_inj (hv'.symm.trans (hmap w).symm)
        subst hwv
        exact Or.inr <| ContextFreeGrammar.Produces.trans_derives
          (ContextFreeGrammar.produces_nonterminal_iff.mpr
            ⟨r'.toContextFreeRule, G.mem_toCFG_rules.mpr ⟨r', hr', rfl⟩, hinit, rfl⟩) hder
  · rintro (rfl | hw)
    · exact ContextFreeGrammar.Produces.single <|
        ContextFreeGrammar.produces_nonterminal_iff.mpr
          ⟨⟨none, []⟩, by simp [withNilInternal], rfl, rfl⟩
    · rcases ContextFreeGrammar.derives_nonterminal_iff.mp hw with heq | ⟨r, hr, hrin, hd⟩
      · cases w <;> simp at heq
      · obtain ⟨r', hr', rfl⟩ := G.mem_toCFG_rules.mp hr
        have hrule : (liftInitialRule r').toContextFreeRule ∈ G.withNilInternal.rules := by
          simp only [withNilInternal, Finset.mem_insert, Finset.mem_union, List.mem_toFinset,
            List.mem_map, List.mem_filter, decide_eq_true_eq]
          exact Or.inr (Or.inr ⟨r', ⟨hr', hrin⟩, rfl⟩)
        have hin : (liftInitialRule r').input = none := by cases r' <;> rfl
        have hder' := withNil_derives_of_some hd
        rw [hmap w] at hder'
        exact ContextFreeGrammar.Produces.trans_derives
          (ContextFreeGrammar.produces_nonterminal_iff.mpr
            ⟨_, hrule, hin, by simp [liftInitialRule_output]⟩) hder'

end QuadraticGreibachGrammar

end Cslib

namespace ContextFreeGrammar

variable {T : Type*}

/-- **Theorem 3.2** of [Autebert, Berstel and Boasson, Section 3.2][AutebertBerstelBoasson1997]:
every proper context-free grammar admits an equivalent grammar in quadratic Greibach normal form
(every rule has the form `A → a`, `A → a B`, or `A → a B C`). -/
theorem exists_quadraticGreibach_of_isProper (g : ContextFreeGrammar T) (hg : g.IsProper) :
    ∃ Q : Cslib.QuadraticGreibachGrammar T, Q.toCFG.language = g.language := by
  classical
  obtain ⟨G, hnil, hlang⟩ := g.exists_cnf_of_isProper hg
  exact ⟨G.toQuadraticGreibach, (G.language_toQuadraticGreibach_of_nilRule_false hnil).trans hlang⟩

/-- Every context-free grammar admits a quadratic Greibach grammar generating its nonempty words
(via `ε`-rule and unit-rule elimination followed by Theorem 3.2). -/
theorem exists_quadraticGreibach_sdiff_nil (g : ContextFreeGrammar T) :
    ∃ Q : Cslib.QuadraticGreibachGrammar T, Q.toCFG.language = g.language \ {[]} := by
  obtain ⟨g', hprop, hlang⟩ := g.exists_proper_sdiff_nil
  obtain ⟨Q, hQ⟩ := g'.exists_quadraticGreibach_of_isProper hprop
  exact ⟨Q, hQ.trans hlang⟩

/-- Every context-free grammar whose language excludes `ε` admits an equivalent grammar in
quadratic Greibach normal form. -/
theorem exists_quadraticGreibach_of_nil_notMem (g : ContextFreeGrammar T) (h : [] ∉ g.language) :
    ∃ Q : Cslib.QuadraticGreibachGrammar T, Q.toCFG.language = g.language := by
  obtain ⟨Q, hQ⟩ := g.exists_quadraticGreibach_sdiff_nil
  refine ⟨Q, ?_⟩
  rw [hQ]
  ext w
  exact ⟨fun hw => hw.1, fun hw => ⟨hw, fun hnil => h (hnil ▸ hw)⟩⟩

/-- Separate empty-word handling: when `[] ∈ g.language`, no quadratic Greibach grammar can match
`g.language` (since `[] ∉ Q.toCFG.language`), but extending the quadratic Greibach grammar for
`g.language \ {[]}` with the single `initial → ε` rule recovers `g.language` exactly. -/
theorem exists_quadraticGreibach_withNil (g : ContextFreeGrammar T) (h : [] ∈ g.language) :
    ∃ Q : Cslib.QuadraticGreibachGrammar T, Q.withNil.language = g.language := by
  obtain ⟨Q, hQ⟩ := g.exists_quadraticGreibach_sdiff_nil
  refine ⟨Q, ?_⟩
  rw [Q.language_withNil, hQ]
  ext w
  change (w = [] ∨ w ∈ g.language ∧ w ≠ []) ↔ w ∈ g.language
  by_cases hw : w = []
  · subst hw
    simp [h]
  · simp [hw]

end ContextFreeGrammar

/-! ### Non-vacuity and boundary witnesses -/

section Witnesses

/-- Concrete left-recursive CNF grammar `S → S A | b, A → a` (`nilRule = false`, generating `b a*`):
verifies `toQuadraticGreibach` is non-vacuous, proper, excludes `[]`, and preserves
`[false, true]`. -/
private example :
    let G : Cslib.ChomskyNormalFormGrammar Bool :=
      { NT := Bool
        initial := false
        rules := [.node false false true, .leaf false false, .leaf true true]
        nilRule := false
        initial_notMem_output := fun h => by cases h }
    G.toCFG.IsProper ∧
    G.toQuadraticGreibach.toCFG.IsQuadraticGreibach ∧
    [] ∉ G.toQuadraticGreibach.toCFG.language ∧
    [false, true] ∈ G.toQuadraticGreibach.toCFG.language ∧
    G.toQuadraticGreibach.toCFG.language = G.toCFG.language := by
  intro G
  have hmem : [false, true] ∈ G.toCFG.language := by
    rw [ContextFreeGrammar.mem_language_iff]
    refine ContextFreeGrammar.Produces.trans_derives
      (ContextFreeGrammar.produces_nonterminal_iff.mpr
        ⟨_, G.mem_toCFG_rules.mpr (Or.inl ⟨.node false false true, by simp [G], rfl⟩), rfl, rfl⟩) ?_
    have h0 : G.toCFG.Derives [.nonterminal false] [.terminal false] :=
      ContextFreeGrammar.Produces.single <| ContextFreeGrammar.produces_nonterminal_iff.mpr
        ⟨_, G.mem_toCFG_rules.mpr (Or.inl ⟨.leaf false false, by simp [G], rfl⟩), rfl, rfl⟩
    have h1 : G.toCFG.Derives [.nonterminal true] [.terminal true] :=
      ContextFreeGrammar.Produces.single <| ContextFreeGrammar.produces_nonterminal_iff.mpr
        ⟨_, G.mem_toCFG_rules.mpr (Or.inl ⟨.leaf true true, by simp [G], rfl⟩), rfl, rfl⟩
    exact h0.append h1
  have heq := G.language_toQuadraticGreibach_of_nilRule_false rfl
  exact ⟨(G.isProper_toCFG_iff).mpr rfl, G.toQuadraticGreibach.isQuadraticGreibach_toCFG,
    G.toQuadraticGreibach.nil_notMem_language, heq.symm ▸ hmem, heq⟩

/-- Concrete non-proper grammar `S → A, A → a A | ε` (`¬ IsProper`, `[] ∈ language`):
verifies `toProper` removes both `ε`- and unit rules while dropping only `[]`, and `withNil`
recovers `[]`. -/
private example :
    let g : ContextFreeGrammar Unit :=
      { NT := Bool
        initial := false
        rules := {⟨false, [.nonterminal true]⟩,
                  ⟨true, [.terminal (), .nonterminal true]⟩,
                  ⟨true, []⟩} }
    ¬ g.IsProper ∧
    [] ∈ g.language ∧
    g.toProper.IsProper ∧
    [] ∉ g.toProper.language ∧
    [()] ∈ g.toProper.language ∧
    ∃ Q : Cslib.QuadraticGreibachGrammar Unit,
      Q.toCFG.language = g.language \ {[]} ∧ Q.withNil.language = g.language := by
  intro g
  have hnotprop : ¬ g.IsProper := fun h =>
    (h ⟨true, []⟩ (by simp [g])).1 rfl
  have hnil : [] ∈ g.language := by
    rw [ContextFreeGrammar.mem_language_iff, List.map_nil]
    refine ContextFreeGrammar.Produces.trans_derives
      (ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨⟨false, [.nonterminal true]⟩,
        by simp [g], rfl, rfl⟩) ?_
    exact ContextFreeGrammar.Produces.single <|
      ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨⟨true, []⟩, by simp [g], rfl, rfl⟩
  have hone : [()] ∈ g.language := by
    rw [ContextFreeGrammar.mem_language_iff]
    refine ContextFreeGrammar.Produces.trans_derives
      (ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨⟨false, [.nonterminal true]⟩,
        by simp [g], rfl, rfl⟩) ?_
    refine ContextFreeGrammar.Produces.trans_derives
      (ContextFreeGrammar.produces_nonterminal_iff.mpr
        ⟨⟨true, [.terminal (), .nonterminal true]⟩, by simp [g], rfl, rfl⟩) ?_
    have hε : g.Derives [.nonterminal true] [] :=
      ContextFreeGrammar.Produces.single <|
        ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨⟨true, []⟩, by simp [g], rfl, rfl⟩
    simpa using hε.append_left [.terminal ()]
  obtain ⟨Q, hQ⟩ := g.exists_quadraticGreibach_sdiff_nil
  have hwithNil : Q.withNil.language = g.language := by
    rw [Q.language_withNil, hQ]
    ext w
    change (w = [] ∨ w ∈ g.language ∧ w ≠ []) ↔ w ∈ g.language
    by_cases hw : w = []
    · subst hw
      simp [hnil]
    · simp [hw]
  refine ⟨hnotprop, hnil, g.isProper_toProper, g.isProper_toProper.nil_notMem_language, ?_,
    ⟨Q, hQ, hwithNil⟩⟩
  rw [g.language_toProper]
  exact ⟨hone, fun h => List.cons_ne_nil () [] h⟩

end Witnesses
