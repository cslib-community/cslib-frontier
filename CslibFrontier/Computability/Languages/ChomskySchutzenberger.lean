/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Dyck
public import Cslib.Computability.Languages.LanguageHom
public import Cslib.Computability.Languages.RegularLanguage
import CslibFrontier.Computability.Languages.ContextFreeLanguage
import CslibFrontier.Computability.Languages.RegularLanguage
import CslibFrontier.Foundations.Computability.ContextFreeGrammar

/-!
# The Chomsky–Schützenberger representation theorem

Every context-free language is a morphic image of the intersection of a Dyck language over a
finite bracket alphabet with a regular language, and conversely every such image is context-free
[Autebert, Berstel and Boasson, Section 4.2, Theorem 4.2][AutebertBerstelBoasson1997].

## Source-to-Lean mapping

In [Autebert, Berstel and Boasson, Section 4.2, Theorem 4.2][AutebertBerstelBoasson1997] (author
chapter copy `1997CFLPDA.pdf`, §4.2, pp. 26–27), the alphabet `A` is assumed finite, `T` is a
finite alphabet with paired copy `T̄`, `D_T^*` is the Dyck language over `T ∪ T̄`, `K` is a rational
(regular) language over `(T ∪ T̄)^*`, and `φ : (T ∪ T̄)^* → A^*` is a word morphism.

In Lean:
* The target alphabet `Symbol : Type*` is arbitrary (possibly infinite or empty), generalizing the
  source's finite alphabet because any `ContextFreeGrammar Symbol` mentions only finitely many
  terminals in its finite rule set.
* The bracket alphabet `B : Type` with `[Finite B]` plays the role of `T`, with `DyckSymbol B`
  modeling `T ∪ T̄` and `dyckLanguage B` modeling `D_T^*`.
* Regularity is `Language.IsRegular`, word morphisms are `Language.Hom (DyckSymbol B) Symbol`,
  and morphic images are `Language.image φ`.

## Proof overview

* **Converse (`←`)**: For finite `B`, `dyckLanguage B` is context-free
  (`isContextFree_dyckLanguage`), its intersection with any regular language `K` is context-free
  (`IsContextFree.inf_isRegular`), and the image under any `Language.Hom` (including erasing
  homomorphisms) is context-free (`IsContextFree.image`).
* **Forward (`→`)**: Rather than passing through Greibach normal form as in the Handbook text,
  we encode leftmost top-down derivations of an arbitrary `ContextFreeGrammar` directly on the
  single-stack `dyckMPDA` semantics. The finite bracket alphabet indexes the finitely many grammar
  symbols appearing in the start symbol and rules. The regular language `K` starts with the opening
  bracket of the start nonterminal followed by a Kleene star of finite blocks: each terminal `a`
  contributes `[closing a]` (emitting `a` under `φ`), and each rule `A → s₁ … sₖ` (including
  `ε`-productions `A → ε`) contributes `closing A :: [opening sₖ, …, opening s₁]` (erased under
  `φ`). Because every block begins with a closing bracket, `dyckMPDA` cannot continue past an empty
  stack, and valid bracket words in `K` correspond exactly to terminal derivations of the grammar.

## Main results

* `Cslib.Language.isContextFree_iff_exists_dyckLanguage_inf_isRegular`: **Chomsky–Schützenberger
  representation theorem** [Autebert, Berstel and Boasson, Section 4.2, Theorem 4.2]
  [AutebertBerstelBoasson1997].

## References

* [J.-M. Autebert, J. Berstel and L. Boasson, *Context-Free Languages and Pushdown Automata*]
  [AutebertBerstelBoasson1997]
-/

public section

namespace Cslib.Language

open Automata Acceptor
open scoped Computability

/-! ### Single-stack run helpers on `dyckMPDA` -/

section DyckStackHelpers

variable {α : Type*}

private def stackOf (σ : List α) : MPDA.Stacks 1 α := fun _ => σ

private theorem stackOf_inj {σ τ : List α} (h : stackOf σ = stackOf τ) : σ = τ :=
  congrFun h 0

private theorem eq_stackOf (σ : MPDA.Stacks 1 α) : σ = stackOf (σ 0) :=
  funext fun i => by rw [Subsingleton.elim i 0]; rfl

private theorem update_stackOf (σ τ : List α) :
    Function.update (stackOf σ) 0 τ = stackOf τ :=
  funext fun i => by
    rw [Subsingleton.elim i 0]
    simp [stackOf]

private theorem dyckMPDA_mTr_opening {σ τ : List α} {a : α} {w : List (DyckSymbol α)} :
    (dyckMPDA α).configLTS.MTr ⟨(), stackOf σ⟩ (DyckSymbol.toOpTrace (.opening a :: w))
      ⟨(), stackOf τ⟩ ↔
    (dyckMPDA α).configLTS.MTr ⟨(), stackOf (a :: σ)⟩ (DyckSymbol.toOpTrace w) ⟨(), stackOf τ⟩ := by
  rw [DyckSymbol.toOpTrace_cons, LTS.MTr.cons_iff]
  constructor
  · rintro ⟨⟨⟨⟩, σ₁⟩, htr, hrest⟩
    have hσ₁ : σ₁ = stackOf (a :: σ) := by
      have h := MPDA.Op.apply_push.mp (MPDA.configLTS_tr.mp htr).2
      simpa [DyckSymbol.toStackOp, stackOf, update_stackOf] using h
    subst hσ₁
    exact hrest
  · intro hrest
    refine ⟨⟨(), stackOf (a :: σ)⟩, ?_, hrest⟩
    exact MPDA.configLTS_tr.mpr ⟨rfl, by simp [DyckSymbol.toStackOp, stackOf, update_stackOf]⟩

private theorem dyckMPDA_mTr_closing {σ τ : List α} {a : α} {w : List (DyckSymbol α)} :
    (dyckMPDA α).configLTS.MTr ⟨(), stackOf σ⟩ (DyckSymbol.toOpTrace (.closing a :: w))
      ⟨(), stackOf τ⟩ ↔
    ∃ σ', σ = a :: σ' ∧
      (dyckMPDA α).configLTS.MTr ⟨(), stackOf σ'⟩ (DyckSymbol.toOpTrace w) ⟨(), stackOf τ⟩ := by
  rw [DyckSymbol.toOpTrace_cons, LTS.MTr.cons_iff]
  constructor
  · rintro ⟨⟨⟨⟩, σ₁⟩, htr, hrest⟩
    have hpop := MPDA.Op.apply_pop.mp (MPDA.configLTS_tr.mp htr).2
    have hσ : σ = a :: σ₁ 0 := by
      have := congrFun hpop 0
      simpa [stackOf] using this
    exact ⟨σ₁ 0, hσ, eq_stackOf σ₁ ▸ hrest⟩
  · rintro ⟨σ', rfl, hrest⟩
    refine ⟨⟨(), stackOf σ'⟩, ?_, hrest⟩
    exact MPDA.configLTS_tr.mpr ⟨rfl, by simp [DyckSymbol.toStackOp, stackOf, update_stackOf]⟩

private theorem dyckMPDA_mTr_map_opening {σ τ : List α} {xs : List α}
    {w : List (DyckSymbol α)} :
    (dyckMPDA α).configLTS.MTr ⟨(), stackOf σ⟩
      (DyckSymbol.toOpTrace (xs.map .opening ++ w)) ⟨(), stackOf τ⟩ ↔
    (dyckMPDA α).configLTS.MTr ⟨(), stackOf (xs.reverse ++ σ)⟩
      (DyckSymbol.toOpTrace w) ⟨(), stackOf τ⟩ := by
  induction xs generalizing σ with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.cons_append, dyckMPDA_mTr_opening, ih, List.reverse_cons,
      List.append_assoc, List.singleton_append]

private theorem dyckMPDA_mTr_append_stack {σ τ : List α} {w : List (DyckSymbol α)}
    (h : (dyckMPDA α).configLTS.MTr ⟨(), stackOf σ⟩ (DyckSymbol.toOpTrace w) ⟨(), stackOf τ⟩)
    (ρ : List α) :
    (dyckMPDA α).configLTS.MTr ⟨(), stackOf (σ ++ ρ)⟩ (DyckSymbol.toOpTrace w)
      ⟨(), stackOf (τ ++ ρ)⟩ := by
  induction w generalizing σ with
  | nil =>
    have hσ : σ = τ := stackOf_inj (congrArg MPDA.Config.contents (LTS.MTr.nil_eq _ h))
    subst hσ
    exact .refl
  | cons s rest ih =>
    cases s with
    | opening a =>
      exact dyckMPDA_mTr_opening.mpr (ih (dyckMPDA_mTr_opening.mp h))
    | closing a =>
      obtain ⟨σ', rfl, hrest⟩ := dyckMPDA_mTr_closing.mp h
      exact dyckMPDA_mTr_closing.mpr ⟨σ' ++ ρ, rfl, ih hrest⟩

end DyckStackHelpers

/-! ### Forward direction: top-down stack encoding of a context-free grammar -/

section Forward

variable {Symbol : Type*}

open Classical in
private noncomputable def usedSymbols (g : ContextFreeGrammar Symbol) :
    Finset (_root_.Symbol Symbol g.NT) :=
  insert (.nonterminal g.initial)
    (g.rules.biUnion fun r => insert (.nonterminal r.input) r.output.toFinset)

private theorem mem_usedSymbols_initial (g : ContextFreeGrammar Symbol) :
    _root_.Symbol.nonterminal g.initial ∈ usedSymbols g := by
  classical
  simp [usedSymbols]

private theorem mem_usedSymbols_input {g : ContextFreeGrammar Symbol}
    {r : ContextFreeRule Symbol g.NT} (hr : r ∈ g.rules) :
    _root_.Symbol.nonterminal r.input ∈ usedSymbols g := by
  classical
  simp only [usedSymbols, Finset.mem_insert, Finset.mem_biUnion]
  exact Or.inr ⟨r, hr, Or.inl rfl⟩

private theorem mem_usedSymbols_output {g : ContextFreeGrammar Symbol}
    {r : ContextFreeRule Symbol g.NT} (hr : r ∈ g.rules)
    {s : _root_.Symbol Symbol g.NT} (hs : s ∈ r.output) :
    s ∈ usedSymbols g := by
  classical
  simp only [usedSymbols, Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset]
  exact Or.inr ⟨r, hr, Or.inr hs⟩

private noncomputable abbrev BracketIdx (g : ContextFreeGrammar Symbol) : Type :=
  Fin (usedSymbols g).card

private noncomputable def bracketEquiv (g : ContextFreeGrammar Symbol) :
    {s : _root_.Symbol Symbol g.NT // s ∈ usedSymbols g} ≃ BracketIdx g :=
  (usedSymbols g).equivFin

private noncomputable def decodeSym (g : ContextFreeGrammar Symbol) (b : BracketIdx g) :
    _root_.Symbol Symbol g.NT :=
  ((bracketEquiv g).symm b).val

private noncomputable def encodeSym (g : ContextFreeGrammar Symbol)
    (s : _root_.Symbol Symbol g.NT) (hs : s ∈ usedSymbols g) : BracketIdx g :=
  bracketEquiv g ⟨s, hs⟩

private theorem decodeSym_encodeSym (g : ContextFreeGrammar Symbol)
    (s : _root_.Symbol Symbol g.NT) (hs : s ∈ usedSymbols g) :
    decodeSym g (encodeSym g s hs) = s := by
  simp [decodeSym, encodeSym]

private theorem decodeSym_inj {g : ContextFreeGrammar Symbol} {b₁ b₂ : BracketIdx g}
    (h : decodeSym g b₁ = decodeSym g b₂) : b₁ = b₂ :=
  (bracketEquiv g).symm.injective (Subtype.ext h)

private noncomputable def csHom (g : ContextFreeGrammar Symbol) :
    _root_.Language.Hom (DyckSymbol (BracketIdx g)) Symbol :=
  _root_.Language.Hom.lift fun
    | .opening _ => []
    | .closing b =>
      match decodeSym g b with
      | .terminal a => [a]
      | .nonterminal _ => []

private theorem csHom_opening (g : ContextFreeGrammar Symbol) (b : BracketIdx g) :
    csHom g [.opening b] = [] := by
  simp [csHom, _root_.Language.Hom.lift_eq_flatMap]

private theorem csHom_closing_terminal (g : ContextFreeGrammar Symbol) (b : BracketIdx g)
    {a : Symbol} (h : decodeSym g b = .terminal a) :
    csHom g [.closing b] = [a] := by
  simp [csHom, _root_.Language.Hom.lift_eq_flatMap, h]

private theorem csHom_closing_nonterminal (g : ContextFreeGrammar Symbol) (b : BracketIdx g)
    {A : g.NT} (h : decodeSym g b = .nonterminal A) :
    csHom g [.closing b] = [] := by
  simp [csHom, _root_.Language.Hom.lift_eq_flatMap, h]

private theorem csHom_cons_opening (g : ContextFreeGrammar Symbol) (b : BracketIdx g)
    (w : List (DyckSymbol (BracketIdx g))) :
    csHom g (.opening b :: w) = csHom g w := by
  rw [_root_.Language.Hom.map_cons, csHom_opening, List.nil_append]

private theorem csHom_map_opening (g : ContextFreeGrammar Symbol) (xs : List (BracketIdx g)) :
    csHom g (xs.map .opening) = [] := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.map_cons, csHom_cons_opening, ih]

private noncomputable def encodeOutput (g : ContextFreeGrammar Symbol)
    (r : ContextFreeRule Symbol g.NT) (hr : r ∈ g.rules) : List (BracketIdx g) :=
  r.output.attach.map fun ⟨s, hs⟩ => encodeSym g s (mem_usedSymbols_output hr hs)

private theorem map_decodeSym_encodeOutput (g : ContextFreeGrammar Symbol)
    (r : ContextFreeRule Symbol g.NT) (hr : r ∈ g.rules) :
    (encodeOutput g r hr).map (decodeSym g) = r.output := by
  simp [encodeOutput, Function.comp_def, decodeSym_encodeSym]

private noncomputable def ruleBlock (g : ContextFreeGrammar Symbol)
    (r : ContextFreeRule Symbol g.NT) (hr : r ∈ g.rules) :
    List (DyckSymbol (BracketIdx g)) :=
  .closing (encodeSym g (.nonterminal r.input) (mem_usedSymbols_input hr)) ::
    (encodeOutput g r hr).reverse.map .opening

private theorem csHom_ruleBlock (g : ContextFreeGrammar Symbol)
    (r : ContextFreeRule Symbol g.NT) (hr : r ∈ g.rules) :
    csHom g (ruleBlock g r hr) = [] := by
  rw [ruleBlock, _root_.Language.Hom.map_cons,
    csHom_closing_nonterminal g _ (decodeSym_encodeSym g _ _),
    csHom_map_opening, List.nil_append]

open Classical in
private noncomputable def csBlocks (g : ContextFreeGrammar Symbol) :
    Finset (List (DyckSymbol (BracketIdx g))) :=
  ((Finset.univ.filter fun b : BracketIdx g => ∃ a, decodeSym g b = .terminal a).image
      fun b => [.closing b]) ∪
  (g.rules.attach.image fun ⟨r, hr⟩ => ruleBlock g r hr)

private theorem mem_csBlocks {g : ContextFreeGrammar Symbol}
    {b : List (DyckSymbol (BracketIdx g))} :
    b ∈ csBlocks g ↔
      (∃ x : BracketIdx g, (∃ a, decodeSym g x = .terminal a) ∧ b = [.closing x]) ∨
      (∃ (r : ContextFreeRule Symbol g.NT) (hr : r ∈ g.rules), b = ruleBlock g r hr) := by
  classical
  simp only [csBlocks, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_attach, Subtype.exists, eq_comm]

private noncomputable abbrev csBlocksLang (g : ContextFreeGrammar Symbol) :
    _root_.Language (DyckSymbol (BracketIdx g)) :=
  (csBlocks g : Set (List (DyckSymbol (BracketIdx g))))

private noncomputable def csRegLang (g : ContextFreeGrammar Symbol) :
    _root_.Language (DyckSymbol (BracketIdx g)) :=
  {[.opening (encodeSym g (.nonterminal g.initial) (mem_usedSymbols_initial g))]} *
    (csBlocksLang g)∗

private theorem isRegular_csRegLang (g : ContextFreeGrammar Symbol) :
    (csRegLang g).IsRegular :=
  IsRegular.mul (IsRegular.singleton _)
    (IsRegular.kstar (IsRegular.of_finite (csBlocks g).finite_toSet))

private theorem dyckMPDA_mTr_ruleBlock {g : ContextFreeGrammar Symbol}
    {r : ContextFreeRule Symbol g.NT} {hr : r ∈ g.rules}
    {σ τ : List (BracketIdx g)} {w : List (DyckSymbol (BracketIdx g))} :
    (dyckMPDA (BracketIdx g)).configLTS.MTr ⟨(), stackOf σ⟩
      (DyckSymbol.toOpTrace (ruleBlock g r hr ++ w)) ⟨(), stackOf τ⟩ ↔
    ∃ σ', σ = encodeSym g (.nonterminal r.input) (mem_usedSymbols_input hr) :: σ' ∧
      (dyckMPDA (BracketIdx g)).configLTS.MTr ⟨(), stackOf (encodeOutput g r hr ++ σ')⟩
        (DyckSymbol.toOpTrace w) ⟨(), stackOf τ⟩ := by
  rw [ruleBlock, List.cons_append, dyckMPDA_mTr_closing]
  simp only [dyckMPDA_mTr_map_opening, List.reverse_reverse]

private theorem derives_of_blocks_run {g : ContextFreeGrammar Symbol}
    {bs : List (List (DyckSymbol (BracketIdx g)))}
    (hbs : ∀ b ∈ bs, b ∈ csBlocks g) {σ : List (BracketIdx g)}
    (hrun : (dyckMPDA (BracketIdx g)).configLTS.MTr ⟨(), stackOf σ⟩
      (DyckSymbol.toOpTrace bs.flatten) ⟨(), stackOf []⟩) :
    g.Derives (σ.map (decodeSym g)) ((csHom g bs.flatten).map .terminal) := by
  induction bs generalizing σ with
  | nil =>
    obtain rfl : σ = [] := stackOf_inj (congrArg MPDA.Config.contents (LTS.MTr.nil_eq _ hrun))
    exact .refl []
  | cons b bs ih =>
    obtain ⟨hb, hbs'⟩ := List.forall_mem_cons.mp hbs
    rw [List.flatten_cons] at hrun ⊢
    rw [_root_.Language.Hom.map_append, List.map_append]
    rcases mem_csBlocks.mp hb with ⟨x, ⟨a, hxa⟩, rfl⟩ | ⟨r, hr, rfl⟩
    · obtain ⟨σ', rfl, hrest⟩ := dyckMPDA_mTr_closing.mp hrun
      simpa [csHom_closing_terminal g x hxa, hxa] using
        ContextFreeGrammar.Derives.append_left (ih hbs' hrest) [.terminal a]
    · obtain ⟨σ', rfl, hrest⟩ := dyckMPDA_mTr_ruleBlock.mp hrun
      simpa [csHom_ruleBlock, decodeSym_encodeSym] using
        ContextFreeGrammar.Produces.trans_derives
          ⟨r, hr, ContextFreeRule.Rewrites.head (σ'.map (decodeSym g))⟩
          (by simpa [map_decodeSym_encodeOutput] using ih hbs' hrest)

private theorem blocks_run_split {g : ContextFreeGrammar Symbol}
    {bs : List (List (DyckSymbol (BracketIdx g)))}
    (hbs : ∀ b ∈ bs, b ∈ csBlocks g) {σ₁ σ₂ : List (BracketIdx g)}
    (hrun : (dyckMPDA (BracketIdx g)).configLTS.MTr ⟨(), stackOf (σ₁ ++ σ₂)⟩
      (DyckSymbol.toOpTrace bs.flatten) ⟨(), stackOf []⟩) :
    ∃ bs₁ bs₂, bs = bs₁ ++ bs₂ ∧
      (dyckMPDA (BracketIdx g)).configLTS.MTr ⟨(), stackOf σ₁⟩
        (DyckSymbol.toOpTrace bs₁.flatten) ⟨(), stackOf []⟩ ∧
      (dyckMPDA (BracketIdx g)).configLTS.MTr ⟨(), stackOf σ₂⟩
        (DyckSymbol.toOpTrace bs₂.flatten) ⟨(), stackOf []⟩ := by
  induction bs generalizing σ₁ with
  | nil =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp <|
      stackOf_inj (congrArg MPDA.Config.contents (LTS.MTr.nil_eq _ hrun))
    exact ⟨[], [], rfl, .refl, .refl⟩
  | cons b bs ih =>
    rcases σ₁ with _ | ⟨y, σ₁'⟩
    · exact ⟨[], b :: bs, rfl, .refl, hrun⟩
    · obtain ⟨hb, hbs'⟩ := List.forall_mem_cons.mp hbs
      rw [List.flatten_cons] at hrun
      rcases mem_csBlocks.mp hb with ⟨x, _, rfl⟩ | ⟨r, hr, rfl⟩
      · obtain ⟨_, hEq, hrest⟩ := dyckMPDA_mTr_closing.mp hrun
        obtain ⟨rfl, rfl⟩ := List.cons.inj hEq
        obtain ⟨bs₁, bs₂, rfl, h1, h2⟩ := ih hbs' hrest
        exact ⟨[.closing y] :: bs₁, bs₂, rfl, dyckMPDA_mTr_closing.mpr ⟨σ₁', rfl, h1⟩, h2⟩
      · obtain ⟨_, hEq, hrest⟩ := dyckMPDA_mTr_ruleBlock.mp hrun
        obtain ⟨rfl, rfl⟩ := List.cons.inj hEq
        obtain ⟨bs₁, bs₂, rfl, h1, h2⟩ := ih hbs' (σ₁ := encodeOutput g r hr ++ σ₁')
          (by simpa [List.append_assoc] using hrest)
        exact ⟨ruleBlock g r hr :: bs₁, bs₂, rfl, dyckMPDA_mTr_ruleBlock.mpr ⟨σ₁', rfl, h1⟩, h2⟩

private theorem exists_blocks_run_of_derives {g : ContextFreeGrammar Symbol}
    {σ : List (BracketIdx g)} {w : List Symbol}
    (h : g.Derives (σ.map (decodeSym g)) (w.map .terminal)) :
    ∃ bs : List (List (DyckSymbol (BracketIdx g))), (∀ b ∈ bs, b ∈ csBlocks g) ∧
      (dyckMPDA (BracketIdx g)).configLTS.MTr ⟨(), stackOf σ⟩
        (DyckSymbol.toOpTrace bs.flatten) ⟨(), stackOf []⟩ ∧
      csHom g bs.flatten = w := by
  generalize hu : σ.map (decodeSym g) = u at h
  induction h using Relation.ReflTransGen.head_induction_on generalizing σ with
  | refl =>
    induction σ generalizing w with
    | nil => exact ⟨[], by simp, .refl, (List.map_eq_nil_iff.mp hu.symm).symm⟩
    | cons x σ' ih =>
      rcases w with _ | ⟨a, w'⟩
      · simp at hu
      · obtain ⟨hxa, hrest⟩ := List.cons.inj hu
        obtain ⟨bs, hbs, hrun, hhom⟩ := ih hrest
        exact ⟨[.closing x] :: bs,
          List.forall_mem_cons.mpr ⟨mem_csBlocks.mpr (Or.inl ⟨x, ⟨a, hxa⟩, rfl⟩), hbs⟩,
          dyckMPDA_mTr_closing.mpr ⟨σ', rfl, hrun⟩,
          by rw [List.flatten_cons, _root_.Language.Hom.map_append,
            csHom_closing_terminal g x hxa, hhom, List.singleton_append]⟩
  | head hp _ ih =>
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨p, q, hpq, rfl⟩ := hrw.exists_parts
    obtain ⟨σ_p, _ | ⟨b_A, σ_q⟩, rfl, hσ_p, hrest⟩ :=
      List.map_eq_append_iff.mp (hu.trans (by simpa [List.append_assoc] using hpq))
    · simp at hrest
    · obtain ⟨hb_A, hσ_q⟩ := List.cons.inj hrest
      obtain rfl : b_A = encodeSym g (.nonterminal r.input) (mem_usedSymbols_input hr) :=
        decodeSym_inj (hb_A.trans (decodeSym_encodeSym g _ _).symm)
      obtain ⟨bs, hbs, hrun, hhom⟩ := ih (σ := σ_p ++ (encodeOutput g r hr ++ σ_q))
        (by simp [hσ_p, hσ_q, map_decodeSym_encodeOutput])
      obtain ⟨bs₁, bs₂, rfl, hrun₁, hrun₂⟩ := blocks_run_split hbs hrun
      refine ⟨bs₁ ++ ruleBlock g r hr :: bs₂, ?_, ?_,
        by simpa [List.flatten_append, csHom_ruleBlock] using hhom⟩
      · simp only [List.forall_mem_append, List.forall_mem_cons] at hbs ⊢
        exact ⟨hbs.1, mem_csBlocks.mpr (Or.inr ⟨r, hr, rfl⟩), hbs.2⟩
      · rw [List.flatten_append, DyckSymbol.toOpTrace_append, List.flatten_cons]
        exact (dyckMPDA_mTr_append_stack hrun₁ _).comp _
          (dyckMPDA_mTr_ruleBlock.mpr ⟨σ_q, rfl, hrun₂⟩)

private theorem language_eq_dyck_inter_csRegLang (g : ContextFreeGrammar Symbol) :
    g.language = (dyckLanguage (BracketIdx g) ⊓ csRegLang g).image (csHom g) := by
  rw [dyckLanguage_eq_language_dyckMPDA]
  ext w
  rw [_root_.Language.mem_image]
  constructor
  · intro hw
    let init := encodeSym g (.nonterminal g.initial) (mem_usedSymbols_initial g)
    obtain ⟨bs, hbs, hrun, hhom⟩ := exists_blocks_run_of_derives (σ := [init])
      (by simpa [init, decodeSym_encodeSym] using (ContextFreeGrammar.mem_language_iff g w).mp hw)
    exact ⟨.opening init :: bs.flatten,
      ⟨accepts_dyckMPDA_iff.mpr (dyckMPDA_mTr_opening.mpr hrun),
        _root_.Language.mem_mul.mpr
          ⟨[.opening init], rfl, bs.flatten, _root_.Language.mem_kstar.mpr ⟨bs, rfl, hbs⟩, rfl⟩⟩,
      by rw [csHom_cons_opening, hhom]⟩
  · rintro ⟨_, ⟨hxD, hxK⟩, rfl⟩
    obtain ⟨_, rfl, _, hv, rfl⟩ := _root_.Language.mem_mul.mp hxK
    obtain ⟨bs, rfl, hbs⟩ := _root_.Language.mem_kstar.mp hv
    have hder := derives_of_blocks_run hbs (dyckMPDA_mTr_opening.mp (accepts_dyckMPDA_iff.mp hxD))
    simpa [ContextFreeGrammar.mem_language_iff, csHom_cons_opening, decodeSym_encodeSym] using hder

end Forward

/-! ### Chomsky–Schützenberger representation theorem -/

/-- **Chomsky–Schützenberger representation theorem**
[Autebert, Berstel and Boasson, Section 4.2, Theorem 4.2][AutebertBerstelBoasson1997]:
a language `L` over an alphabet `Symbol` is context-free if and only if there exist a finite
bracket alphabet `B`, a regular language `K` over `DyckSymbol B`, and a language homomorphism
`φ : Language.Hom (DyckSymbol B) Symbol` such that `L = (dyckLanguage B ⊓ K).image φ`. -/
theorem isContextFree_iff_exists_dyckLanguage_inf_isRegular {Symbol : Type*}
    {L : _root_.Language Symbol} :
    L.IsContextFree ↔
      ∃ (B : Type) (_ : Finite B) (K : _root_.Language (DyckSymbol B))
        (φ : _root_.Language.Hom (DyckSymbol B) Symbol),
        K.IsRegular ∧ L = (dyckLanguage B ⊓ K).image φ := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨BracketIdx g, inferInstance, csRegLang g, csHom g, isRegular_csRegLang g,
      language_eq_dyck_inter_csRegLang g⟩
  · rintro ⟨B, hfin, K, φ, hK, rfl⟩
    exact IsContextFree.image
      (IsContextFree.inf_isRegular (isContextFree_dyckLanguage B) hK) φ

/-! ### Checked boundary examples: empty word, erased letters, and non-members -/

-- Empty-word language `{[]}` over an empty alphabet is context-free and admits the representation.
private example :
    ∃ (B : Type) (_ : Finite B) (K : _root_.Language (DyckSymbol B))
      (φ : _root_.Language.Hom (DyckSymbol B) Empty),
      K.IsRegular ∧ (1 : _root_.Language Empty) = (dyckLanguage B ⊓ K).image φ := by
  refine isContextFree_iff_exists_dyckLanguage_inf_isRegular.mp ?_
  exact _root_.Language.IsContextFree.of_finite (Set.finite_singleton [])

-- An erasing homomorphism maps the nonempty Dyck word `[opening true, closing true]` to `[]`
-- while preserving `[opening false, closing false] ↦ [false]`, and non-Dyck words are excluded.
private example :
    let φ : _root_.Language.Hom (DyckSymbol Bool) Bool :=
      _root_.Language.Hom.lift fun
        | .opening _ => []
        | .closing b => if b then [] else [false]
    [] ∈ (dyckLanguage Bool ⊓ ⊤).image φ ∧
    [false] ∈ (dyckLanguage Bool ⊓ ⊤).image φ ∧
    [.opening true, .closing false] ∉ dyckLanguage Bool ∧
    [.closing true] ∉ dyckLanguage Bool := by
  intro φ
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨[.opening true, .closing true], ⟨IsDyck.wrap true .nil, trivial⟩,
      by simp [φ, _root_.Language.Hom.lift_eq_flatMap]⟩
  · exact ⟨[.opening false, .closing false], ⟨IsDyck.wrap false .nil, trivial⟩,
      by simp [φ, _root_.Language.Hom.lift_eq_flatMap]⟩
  · intro h
    rw [dyckLanguage_eq_language_dyckMPDA] at h
    have h' := dyckMPDA_mTr_opening.mp (accepts_dyckMPDA_iff.mp h)
    obtain ⟨_, heq, _⟩ := dyckMPDA_mTr_closing.mp h'
    simp at heq
  · intro h
    cases h

end Cslib.Language
