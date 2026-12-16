/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar.RegularIntersection
public import CslibFrontier.Computability.Languages.RegularLanguage
import Mathlib.Computability.MyhillNerode
import Mathlib.Data.Set.Finite.Lattice

/-!
# Contextual grammars with one-sided contexts

Section 4.2 of [Ehrenfeucht, Păun, and Rozenberg] [EhrenfeuchtPaunRozenberg1997] considers
grammars whose contexts are all of the form `$v` (right contexts, family prefix `r`), or each of the
form `u$` or `$v` (one-sided contexts, family prefix `rl`). An external grammar with right contexts
with regular selectors generates a regular language: a finite automaton reads the axiom and then the
adjoined contexts from left to right, tracking the left quotients of all selectors by the prefix
read so far, which decides whether the next context may be adjoined.

## Main results

* `Cslib.ContextualGrammar.isRegular_language_external_of_isRightSided`: `rECC(REG) ⊆ REG`
  (Theorem 4.3, item 4).
* `Cslib.ContextualGrammar.isRegular_language_external_of_isOneSided`: `rlEC ⊆ REG`
  (Theorem 4.3, item 2), via `Cslib.ContextualGrammar.language_external_eq_of_isOneSided`
  (such a grammar generates `U*BV*`).
* `Cslib.Language.starThen_mem_oneSided_not_mem_rightSided`: `rEC ⊂ rlEC`.
* `Cslib.ContextualGrammar.language_internal_withoutChoice_rightSided`: `rlIC = rIC`
  (Theorem 4.3, item 3, first equality).
-/

@[expose] public section

namespace Cslib

variable {T : Type*}

namespace ContextualGrammar

/-- All contexts of the grammar are right contexts `$v`. -/
def IsRightSided (G : ContextualGrammar T) : Prop :=
  ∀ r ∈ G.rules, r.context.left = []

open Automata Acceptor in
/-- **Theorem 4.3, item 4** (`rECC(REG) ⊆ REG`) [EhrenfeuchtPaunRozenberg1997]: an external
contextual grammar with regular selectors and right contexts only generates a regular language.
The automaton's states pair the left quotients of all selectors by the prefix read so far with
the part of the current axiom or context that remains to be read. -/
theorem isRegular_language_external_of_isRightSided (G : ContextualGrammar T)
    (hG : G.IsRightSided) (hreg : G.HasSelectorFamily _root_.Language.IsRegular) :
    (G.language .external).IsRegular := by
  classical
  let n := G.rules.length
  let D : Fin n → _root_.Language T := fun i => (G.rules.get i).selector
  let W : List (List T) :=
    [] :: (G.axioms ++ G.rules.map fun r => r.context.right).flatMap List.tails
  let S : Set ((Fin n → _root_.Language T) × List T) :=
    {p | (∀ i, p.1 i ∈ Set.range (D i).leftQuotient) ∧ p.2 ∈ W}
  have hS : S.Finite := by
    refine ((Set.Finite.pi (t := fun i => Set.range (D i).leftQuotient) fun i =>
      (hreg _ (List.get_mem _ _)).finite_range_leftQuotient).prod (List.finite_toSet W)).subset ?_
    rintro ⟨f, s⟩ ⟨hf, hs⟩
    exact ⟨fun i _ => hf i, hs⟩
  have : Finite S := hS.to_subtype
  have hnil : ([] : List T) ∈ W := List.mem_cons_self
  have hWtail : ∀ c s, c :: s ∈ W → s ∈ W := by
    intro c s h
    rcases List.mem_cons.mp h with h | h
    · exact absurd h (List.cons_ne_nil _ _)
    obtain ⟨x, hx, hs⟩ := List.mem_flatMap.mp h
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x, hx,
      (List.mem_tails _ _).mpr ((List.suffix_cons c s).trans ((List.mem_tails _ _).mp hs))⟩)
  have hWword : ∀ x ∈ G.axioms ++ G.rules.map fun r => r.context.right, x ∈ W := fun x hx =>
    List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨x, hx, (List.mem_tails _ _).mpr (List.suffix_refl x)⟩)
  let mk : ∀ (u s : List T), s ∈ W → S := fun u s hs =>
    ⟨(fun i => (D i).leftQuotient u, s), fun i => ⟨u, rfl⟩, hs⟩
  let na : NA.FinAcc S T :=
    { Tr := fun p c p' => (∀ i, p'.val.1 i = (p.val.1 i).leftQuotient [c]) ∧
        (p.val.2 = c :: p'.val.2 ∨
          (p.val.2 = [] ∧ ∃ i, [] ∈ p.val.1 i ∧ (G.rules.get i).context.right = c :: p'.val.2))
      start := {p | (∀ i, p.val.1 i = D i) ∧ p.val.2 ∈ G.axioms}
      accept := {p | p.val.2 = []} }
  -- Soundness: a run keeps track of the quotients, and the word read so far followed by the
  -- pending part is in the language.
  have hsound : ∀ (p p' : S) (w u : List T), na.MTr p w p' →
      (∀ i, p.val.1 i = (D i).leftQuotient u) → u ++ p.val.2 ∈ G.language .external →
      u ++ w ++ p'.val.2 ∈ G.language .external := by
    intro p p' w u h
    induction h generalizing u with
    | refl => intro _ hm; simpa using hm
    | @stepL p₁ c p₂ w p₃ htr _ ih =>
      intro hf hm
      obtain ⟨hq, hcase⟩ := htr
      have hf' : ∀ i, p₂.val.1 i = (D i).leftQuotient (u ++ [c]) := by
        intro i
        rw [hq i, hf i, _root_.Language.leftQuotient_append]
      have hm' : u ++ [c] ++ p₂.val.2 ∈ G.language .external := by
        rcases hcase with h | ⟨h0, i, hi, hright⟩
        · rw [h] at hm
          simpa using hm
        · rw [h0, List.append_nil] at hm
          rw [hf i] at hi
          have hu : u ∈ D i := by simpa using hi
          have := G.mem_language_of_step hm ⟨G.rules.get i, List.get_mem _ _, hu, rfl⟩
          rw [WordContext.adjoin, hG _ (List.get_mem _ _), hright] at this
          simpa using this
      simpa using ih (u ++ [c]) hf' hm'
  -- Reading the pending part of a state.
  have hread : ∀ (s u : List T) (hs : s ∈ W), na.MTr (mk u s hs) s (mk (u ++ s) [] hnil) := by
    intro s
    induction s with
    | nil =>
      intro u hs
      rw [LTS.MTr.nil_iff]
      exact Subtype.ext (by simp [mk])
    | cons c s ih =>
      intro u hs
      have h := ih (u ++ [c]) (hWtail c s hs)
      rw [show u ++ [c] ++ s = u ++ c :: s by simp] at h
      refine .stepL ⟨fun i => ?_, .inl rfl⟩ h
      exact _root_.Language.leftQuotient_append _ _ _
  -- Adjoining a right context.
  have hctx : ∀ (i : Fin n) (u : List T), u ∈ D i →
      na.MTr (mk u [] hnil) (G.rules.get i).context.right
        (mk (u ++ (G.rules.get i).context.right) [] hnil) := by
    intro i u hu
    have hmem : (G.rules.get i).context.right ∈ W :=
      hWword _ (List.mem_append_right _ (List.mem_map_of_mem (List.get_mem _ _)))
    generalize hv : (G.rules.get i).context.right = v at hmem
    cases v with
    | nil =>
      rw [LTS.MTr.nil_iff]
      exact Subtype.ext (by simp [mk])
    | cons c s =>
      have h := hread s (u ++ [c]) (hWtail c s hmem)
      rw [show u ++ [c] ++ s = u ++ c :: s by simp] at h
      refine .stepL ⟨fun j => ?_, .inr ⟨rfl, i, ?_, hv⟩⟩ h
      · exact _root_.Language.leftQuotient_append _ _ _
      · simpa [mk] using hu
  have hcomplete : ∀ w ∈ G.language .external, ∃ p ∈ na.start, na.MTr p w (mk w [] hnil) := by
    intro w hw
    refine G.language_ind (P := fun w => ∃ p ∈ na.start, na.MTr p w (mk w [] hnil))
      (fun a ha => ?_) (fun u v _ hstep ih => ?_) hw
    · have has : a ∈ W := hWword a (List.mem_append_left _ ha)
      exact ⟨mk [] a has, ⟨fun i => rfl, ha⟩, hread a [] has⟩
    · obtain ⟨p, hp, hrun⟩ := ih
      obtain ⟨r, hr, hsel, rfl⟩ := hstep
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
      refine ⟨p, hp, ?_⟩
      have h := LTS.MTr.comp (lts := na.toLTS) hrun (hctx i u hsel)
      rwa [WordContext.adjoin, hG _ hr, List.nil_append]
  convert Language.IsRegular.of_nfa na using 1
  ext w
  constructor
  · intro hw
    obtain ⟨p, hp, hrun⟩ := hcomplete w hw
    exact ⟨p, hp, mk w [] hnil, rfl, hrun⟩
  · rintro ⟨p, ⟨hp₁, hp₂⟩, p', hp', hrun⟩
    have h := hsound p p' w [] hrun (fun i => hp₁ i) (G.mem_language_of_mem_axioms hp₂)
    rw [show p'.val.2 = [] from hp'] at h
    simpa using h

/-- Every context of the grammar is one-sided: a left context `u$` or a right context `$v`. -/
def IsOneSided (G : ContextualGrammar T) : Prop :=
  ∀ r ∈ G.rules, r.context.left = [] ∨ r.context.right = []

/-- The left parts `u` of the left contexts `u$` of a grammar. -/
def leftContexts (G : ContextualGrammar T) : _root_.Language T :=
  {x | ∃ r ∈ G.rules, r.context.right = [] ∧ r.context.left = x}

/-- The right parts `v` of the right contexts `$v` of a grammar. -/
def rightContexts (G : ContextualGrammar T) : _root_.Language T :=
  {x | ∃ r ∈ G.rules, r.context.left = [] ∧ r.context.right = x}

/-- The axioms of a grammar, as a language. -/
def axiomLanguage (G : ContextualGrammar T) : _root_.Language T :=
  {x | x ∈ G.axioms}

private theorem append_flatten_mem {G : ContextualGrammar T}
    (hsel : G.HasSelectorFamily (· = ⊤)) {w : List T} (hw : w ∈ G.language .external)
    (vs : List (List T)) (hvs : ∀ v ∈ vs, v ∈ G.rightContexts) :
    w ++ vs.flatten ∈ G.language .external := by
  induction vs generalizing w with
  | nil => simpa using hw
  | cons v vs ih =>
    obtain ⟨r, hr, hl, rfl⟩ := hvs v List.mem_cons_self
    have hstep := G.mem_language_of_step hw
      ⟨r, hr, by rw [show r.selector = ⊤ from hsel r hr]; trivial, rfl⟩
    rw [WordContext.adjoin, hl, List.nil_append] at hstep
    simpa using ih hstep fun v hv => hvs v (List.mem_cons_of_mem _ hv)

private theorem flatten_append_mem {G : ContextualGrammar T}
    (hsel : G.HasSelectorFamily (· = ⊤)) {w : List T} (hw : w ∈ G.language .external)
    (us : List (List T)) (hus : ∀ u ∈ us, u ∈ G.leftContexts) :
    us.flatten ++ w ∈ G.language .external := by
  induction us with
  | nil => simpa using hw
  | cons u us ih =>
    obtain ⟨r, hr, hrt, rfl⟩ := hus u List.mem_cons_self
    have hstep := G.mem_language_of_step (ih fun u hu => hus u (List.mem_cons_of_mem _ hu))
      ⟨r, hr, by rw [show r.selector = ⊤ from hsel r hr]; trivial, rfl⟩
    rw [WordContext.adjoin, hrt, List.append_nil] at hstep
    simpa using hstep

/-- A grammar without choice whose contexts are one-sided generates `U* B V*`, where `B` is the
set of axioms, `U` the left contexts and `V` the right contexts. -/
theorem language_external_eq_of_isOneSided {G : ContextualGrammar T} (hG : G.IsOneSided)
    (hsel : G.HasSelectorFamily (· = ⊤)) :
    G.language .external =
      KStar.kstar G.leftContexts * G.axiomLanguage * KStar.kstar G.rightContexts := by
  ext w
  constructor
  · intro hw
    refine G.language_ind (fun a ha => ?_) (fun u v _ hstep ih => ?_) hw
    · exact _root_.Language.mem_mul.mpr ⟨[] ++ a, _root_.Language.mem_mul.mpr
        ⟨[], _root_.Language.nil_mem_kstar _, a, ha, rfl⟩, [],
        _root_.Language.nil_mem_kstar _, by simp⟩
    · obtain ⟨r, hr, -, rfl⟩ := hstep
      obtain ⟨pb, hpb, s, hs, rfl⟩ := _root_.Language.mem_mul.mp ih
      obtain ⟨p, hp, b, hb, rfl⟩ := _root_.Language.mem_mul.mp hpb
      obtain ⟨lp, rfl, hlp⟩ := _root_.Language.mem_kstar.mp hp
      obtain ⟨ls, rfl, hls⟩ := _root_.Language.mem_kstar.mp hs
      rcases hG r hr with hl | hrt
      · refine _root_.Language.mem_mul.mpr ⟨lp.flatten ++ b, _root_.Language.mem_mul.mpr
          ⟨_, _root_.Language.mem_kstar.mpr ⟨lp, rfl, hlp⟩, b, hb, rfl⟩,
          (ls ++ [r.context.right]).flatten, _root_.Language.mem_kstar.mpr
          ⟨_, rfl, fun y hy => ?_⟩, by simp [WordContext.adjoin, hl]⟩
        rcases List.mem_append.mp hy with hy | hy
        · exact hls y hy
        · rw [List.mem_singleton.mp hy]
          exact ⟨r, hr, hl, rfl⟩
      · refine _root_.Language.mem_mul.mpr ⟨(r.context.left :: lp).flatten ++ b,
          _root_.Language.mem_mul.mpr ⟨_, _root_.Language.mem_kstar.mpr
            ⟨_, rfl, fun y hy => ?_⟩, b, hb, rfl⟩,
          ls.flatten, _root_.Language.mem_kstar.mpr ⟨ls, rfl, hls⟩,
          by simp [WordContext.adjoin, hrt]⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨r, hr, hrt, rfl⟩
        · exact hlp y hy
  · intro hw
    obtain ⟨pb, hpb, s, hs, rfl⟩ := _root_.Language.mem_mul.mp hw
    obtain ⟨p, hp, b, hb, rfl⟩ := _root_.Language.mem_mul.mp hpb
    obtain ⟨lp, rfl, hlp⟩ := _root_.Language.mem_kstar.mp hp
    obtain ⟨ls, rfl, hls⟩ := _root_.Language.mem_kstar.mp hs
    have h := flatten_append_mem hsel
      (append_flatten_mem hsel (G.mem_language_of_mem_axioms hb) ls hls) lp hlp
    simpa using h

/-- **Theorem 4.3, item 2** (`rlEC ⊆ REG ∩ EC`) [EhrenfeuchtPaunRozenberg1997]: an external
contextual grammar without choice whose contexts are one-sided generates a regular language. -/
theorem isRegular_language_external_of_isOneSided {G : ContextualGrammar T} (hG : G.IsOneSided)
    (hsel : G.HasSelectorFamily (· = ⊤)) : (G.language .external).IsRegular := by
  have hfin : ∀ f : ContextualRule T → List T,
      Set.Finite (α := List T) {x | ∃ r ∈ G.rules, f r = x} := fun f =>
    (List.finite_toSet (G.rules.map f)).subset fun x ⟨r, hr, hx⟩ =>
      List.mem_map.mpr ⟨r, hr, hx⟩
  rw [language_external_eq_of_isOneSided hG hsel]
  refine Language.IsRegular.mul (Language.IsRegular.mul
    (Language.IsRegular.kstar (Language.IsRegular.of_finite ?_))
    (Language.IsRegular.of_finite (List.finite_toSet G.axioms)))
    (Language.IsRegular.kstar (Language.IsRegular.of_finite ?_))
  · exact (hfin fun r => r.context.left).subset fun x ⟨r, hr, _, hx⟩ => ⟨r, hr, hx⟩
  · exact (hfin fun r => r.context.right).subset fun x ⟨r, hr, _, hx⟩ => ⟨r, hr, hx⟩

/-- Every word generated externally with right contexts only has an axiom as a prefix. -/
theorem exists_axiom_prefix_of_isRightSided {G : ContextualGrammar T} (hG : G.IsRightSided)
    {w : List T} (hw : w ∈ G.language .external) : ∃ x ∈ G.axioms, x <+: w := by
  refine G.language_ind (P := fun w => ∃ x ∈ G.axioms, x <+: w)
    (fun a ha => ⟨a, ha, List.prefix_refl a⟩) (fun u v _ hstep ih => ?_) hw
  obtain ⟨x, hx, hpre⟩ := ih
  obtain ⟨r, hr, -, rfl⟩ := hstep
  refine ⟨x, hx, ?_⟩
  rw [WordContext.adjoin, hG r hr, List.nil_append]
  exact hpre.trans (List.prefix_append _ _)

/-- Every internal step of a grammar without choice whose contexts are one-sided is an internal
step of the grammar replacing each context `u$v` by `$uv`, and conversely: a left context `u$`
inserts `u` where the right context `$u` does around the empty factor before. -/
theorem internalStep_withoutChoice_rightSided_iff {B : List (List T)} {cs : List (WordContext T)}
    (hcs : ∀ c ∈ cs, c.left = [] ∨ c.right = []) {u v : List T} :
    (withoutChoice B (cs.map fun c => ⟨[], c.left ++ c.right⟩)).InternalStep u v ↔
      (withoutChoice B cs).InternalStep u v := by
  simp only [internalStep_iff, withoutChoice, List.map_map, List.mem_map, Function.comp_def]
  constructor
  · rintro ⟨p, x, s, rfl, r, ⟨c, hc, rfl⟩, -, rfl⟩
    rcases hcs c hc with hl | hr
    · exact ⟨p, x, s, rfl, _, ⟨c, hc, rfl⟩, trivial, by
        simp [ContextualRule.unrestricted, WordContext.adjoin, hl]⟩
    · exact ⟨p ++ x, [], s, by simp, _, ⟨c, hc, rfl⟩, trivial, by
        simp [ContextualRule.unrestricted, WordContext.adjoin, hr]⟩
  · rintro ⟨p, x, s, rfl, r, ⟨c, hc, rfl⟩, -, rfl⟩
    rcases hcs c hc with hl | hr
    · exact ⟨p, x, s, rfl, _, ⟨c, hc, rfl⟩, trivial, by
        simp [ContextualRule.unrestricted, WordContext.adjoin, hl]⟩
    · exact ⟨p, [], x ++ s, by simp, _, ⟨c, hc, rfl⟩, trivial, by
        simp [ContextualRule.unrestricted, WordContext.adjoin, hr]⟩

/-- **Theorem 4.3, item 3** (`rIC = rlIC`) [EhrenfeuchtPaunRozenberg1997]: an internal grammar
without choice whose contexts are one-sided generates the same language as the grammar with right
contexts only obtained by replacing each context `u$v` by `$uv`. -/
theorem language_internal_withoutChoice_rightSided {B : List (List T)}
    {cs : List (WordContext T)} (hcs : ∀ c ∈ cs, c.left = [] ∨ c.right = []) :
    (withoutChoice B (cs.map fun c => ⟨[], c.left ++ c.right⟩)).language .internal =
      (withoutChoice B cs).language .internal := by
  have h : (withoutChoice B (cs.map fun c => ⟨[], c.left ++ c.right⟩)).Step .internal =
      (withoutChoice B cs).Step .internal :=
    funext fun _ => funext fun _ => propext (internalStep_withoutChoice_rightSided_iff hcs)
  change {w | ∃ a ∈ B, Relation.ReflTransGen _ a w} =
    {w | ∃ a ∈ B, Relation.ReflTransGen _ a w}
  rw [h]

theorem isRightSided_withoutChoice_rightSided (B : List (List T)) (cs : List (WordContext T)) :
    (withoutChoice B (cs.map fun c => ⟨[], c.left ++ c.right⟩)).IsRightSided := by
  intro r hr
  simp only [withoutChoice, List.map_map, List.mem_map, Function.comp_def] at hr
  obtain ⟨c, -, rfl⟩ := hr
  rfl

end ContextualGrammar

namespace Language

/-- The language `a*b`. -/
def starThen (a b : T) : _root_.Language T :=
  KStar.kstar {[a]} * {[b]}

/-- **Theorem 4.3, item 2** (`rEC ⊂ rlEC`) [EhrenfeuchtPaunRozenberg1997]: for `a ≠ b`, `a*b` is
generated externally without choice by the axiom `b` and the left context `a$`, but by no
external grammar with right contexts only, with any choice. -/
theorem starThen_mem_oneSided_not_mem_rightSided {a b : T} (hab : a ≠ b) :
    (∃ G : ContextualGrammar T, G.IsOneSided ∧ G.HasSelectorFamily (· = ⊤) ∧
        G.language .external = starThen a b) ∧
      ¬ ∃ G : ContextualGrammar T, G.IsRightSided ∧ G.language .external = starThen a b := by
  refine ⟨⟨ContextualGrammar.withoutChoice [[b]] [⟨[a], []⟩], ?_,
    ContextualGrammar.hasSelectorFamily_withoutChoice _ _, ?_⟩, ?_⟩
  · intro r hr
    simp only [ContextualGrammar.withoutChoice, List.map_cons, List.map_nil,
      List.mem_singleton] at hr
    exact .inr (by rw [hr]; rfl)
  · rw [ContextualGrammar.language_external_eq_of_isOneSided
      (fun r hr => by
        simp only [ContextualGrammar.withoutChoice, List.map_cons, List.map_nil,
          List.mem_singleton] at hr
        exact .inr (by rw [hr]; rfl))
      (ContextualGrammar.hasSelectorFamily_withoutChoice _ _)]
    have hU : (ContextualGrammar.withoutChoice [[b]] [⟨[a], []⟩]).leftContexts = {[a]} := by
      ext x
      constructor
      · rintro ⟨r, hr, -, rfl⟩
        simp only [ContextualGrammar.withoutChoice, List.map_cons, List.map_nil,
          List.mem_singleton] at hr
        rw [hr]
        rfl
      · intro h
        rw [show x = [a] from h]
        exact ⟨_, List.mem_singleton_self _, rfl, rfl⟩
    have hV : (ContextualGrammar.withoutChoice [[b]] [⟨[a], []⟩]).rightContexts = 0 := by
      ext x
      constructor
      · rintro ⟨r, hr, hl, -⟩
        simp only [ContextualGrammar.withoutChoice, List.map_cons, List.map_nil,
          List.mem_singleton] at hr
        rw [hr] at hl
        exact List.cons_ne_nil _ _ hl
      · intro h
        exact h.elim
    have hB : (ContextualGrammar.withoutChoice [[b]] [⟨[a], []⟩]).axiomLanguage = {[b]} := by
      ext x
      change x ∈ [[b]] ↔ x = [b]
      exact List.mem_singleton
    rw [hU, hV, hB, kstar_zero, mul_one]
    rfl
  · rintro ⟨G, hG, hL⟩
    let N := (G.axioms.map List.length).sum + 1
    have hmem : List.replicate N a ++ [b] ∈ G.language .external := by
      rw [hL]
      refine _root_.Language.mem_mul.mpr ⟨List.replicate N a, ?_, [b], rfl, rfl⟩
      refine _root_.Language.mem_kstar.mpr ⟨List.replicate N [a], by simp, fun y hy => ?_⟩
      exact (List.eq_of_mem_replicate hy : y = [a])
    obtain ⟨x, hx, hpre⟩ := ContextualGrammar.exists_axiom_prefix_of_isRightSided hG hmem
    have hxlen : x.length < N := by
      have : x.length ≤ (G.axioms.map List.length).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hx)
      omega
    have hxa : x <+: List.replicate N a :=
      List.prefix_of_prefix_length_le hpre (List.prefix_append _ _) (by simp; omega)
    have hbx : b ∈ x := by
      have hxL : x ∈ starThen a b := hL ▸ G.mem_language_of_mem_axioms hx
      obtain ⟨p, -, q, hq, rfl⟩ := _root_.Language.mem_mul.mp hxL
      rw [show q = [b] from hq]
      simp
    exact hab (List.eq_of_mem_replicate (hxa.subset hbx)).symm

end Language

end Cslib
