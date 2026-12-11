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

private theorem stackOf_nil : stackOf ([] : List α) = MPDA.Stacks.empty := rfl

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

private theorem dyckMPDA_mTr_push_reverse {σ : List α} (xs : List α) :
    (dyckMPDA α).configLTS.MTr ⟨(), stackOf σ⟩
      (DyckSymbol.toOpTrace (xs.reverse.map .opening)) ⟨(), stackOf (xs ++ σ)⟩ := by
  induction xs with
  | nil => exact .refl
  | cons x xs ih =>
    rw [List.reverse_cons, List.map_append, List.map_singleton, DyckSymbol.toOpTrace_append]
    refine ih.comp _ ?_
    exact (dyckMPDA_mTr_opening (w := [])).mpr .refl

private theorem dyckMPDA_mTr_unique {c c₁ c₂ : MPDA.Config 1 Unit α}
    {w : List (DyckSymbol α)}
    (h₁ : (dyckMPDA α).configLTS.MTr c (DyckSymbol.toOpTrace w) c₁)
    (h₂ : (dyckMPDA α).configLTS.MTr c (DyckSymbol.toOpTrace w) c₂) :
    c₁ = c₂ := by
  induction w generalizing c with
  | nil =>
    rw [← LTS.MTr.nil_eq _ h₁, ← LTS.MTr.nil_eq _ h₂]
  | cons s rest ih =>
    obtain ⟨d₁, ht₁, hr₁⟩ := LTS.MTr.cons_iff.mp h₁
    obtain ⟨d₂, ht₂, hr₂⟩ := LTS.MTr.cons_iff.mp h₂
    have hd : d₁ = d₂ := by
      cases d₁ with | mk u₁ σ₁ =>
      cases d₂ with | mk u₂ σ₂ =>
      have hu : u₁ = u₂ := Subsingleton.elim u₁ u₂
      subst hu
      congr 1
      have ha₁ := (MPDA.configLTS_tr.mp ht₁).2
      have ha₂ := (MPDA.configLTS_tr.mp ht₂).2
      cases s with
      | opening a =>
        simp only [DyckSymbol.toStackOp, MPDA.Op.apply_push] at ha₁ ha₂
        exact ha₁.trans ha₂.symm
      | closing a =>
        simp only [DyckSymbol.toStackOp, MPDA.Op.apply_pop] at ha₁ ha₂
        have h0 := congrFun (ha₁.symm.trans ha₂) 0
        simp only [Function.update_self, List.cons.injEq, true_and] at h0
        exact (eq_stackOf σ₁).trans (by rw [h0]; exact (eq_stackOf σ₂).symm)
    subst hd
    exact ih hr₁ hr₂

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

private theorem csHom_map_opening (g : ContextFreeGrammar Symbol) (xs : List (BracketIdx g)) :
    csHom g (xs.map .opening) = [] := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, _root_.Language.Hom.map_cons, csHom_opening, List.nil_append, ih]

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

private theorem derives_of_blocks_run {g : ContextFreeGrammar Symbol}
    {bs : List (List (DyckSymbol (BracketIdx g)))}
    (hbs : ∀ b ∈ bs, b ∈ csBlocks g) {σ : List (BracketIdx g)}
    (hrun : (dyckMPDA (BracketIdx g)).configLTS.MTr ⟨(), stackOf σ⟩
      (DyckSymbol.toOpTrace bs.flatten) ⟨(), stackOf []⟩) :
    g.Derives (σ.map (decodeSym g)) ((csHom g bs.flatten).map .terminal) := by
  induction bs generalizing σ with
  | nil =>
    have hσ : σ = [] := stackOf_inj (congrArg MPDA.Config.contents (LTS.MTr.nil_eq _ hrun))
    subst hσ
    exact .refl []
  | cons b bs ih =>
    rw [List.flatten_cons, DyckSymbol.toOpTrace_append] at hrun
    obtain ⟨⟨⟨⟩, σ₁⟩, hb_run, hrest⟩ := LTS.MTr.split hrun
    have hσ₁ : σ₁ = stackOf (σ₁ 0) := eq_stackOf σ₁
    rw [hσ₁] at hb_run hrest
    have hih := ih (fun x hx => hbs x (List.mem_cons_of_mem b hx)) hrest
    rw [List.flatten_cons, _root_.Language.Hom.map_append, List.map_append]
    rcases mem_csBlocks.mp (hbs b List.mem_cons_self) with ⟨x, ⟨a, hxa⟩, rfl⟩ | ⟨r, hr, rfl⟩
    · obtain ⟨σ', rfl, hnil⟩ := dyckMPDA_mTr_closing.mp hb_run
      have hEq : σ' = σ₁ 0 := stackOf_inj (congrArg MPDA.Config.contents (LTS.MTr.nil_eq _ hnil))
      subst hEq
      rw [csHom_closing_terminal g x hxa, List.map_cons, hxa, List.map_singleton,
        List.singleton_append]
      exact ContextFreeGrammar.Derives.append_left hih [.terminal a]
    · obtain ⟨σ', rfl, hpush⟩ := dyckMPDA_mTr_closing.mp hb_run
      have hpush_det :
          (⟨(), stackOf (σ₁ 0)⟩ : MPDA.Config 1 Unit (BracketIdx g)) =
          ⟨(), stackOf (encodeOutput g r hr ++ σ')⟩ :=
        dyckMPDA_mTr_unique hpush (dyckMPDA_mTr_push_reverse (encodeOutput g r hr))
      have hσ₁_eq : σ₁ 0 = encodeOutput g r hr ++ σ' :=
        stackOf_inj (congrArg MPDA.Config.contents hpush_det)
      rw [hσ₁_eq, List.map_append, map_decodeSym_encodeOutput] at hih
      rw [csHom_ruleBlock, List.map_nil, List.nil_append, List.map_cons, decodeSym_encodeSym]
      exact ContextFreeGrammar.Produces.trans_derives
        ⟨r, hr, ContextFreeRule.Rewrites.head (σ'.map (decodeSym g))⟩ hih

private theorem exists_blocks_run_of_single {g : ContextFreeGrammar Symbol} :
    ∀ (k : ℕ) (s : _root_.Symbol Symbol g.NT) (hs : s ∈ usedSymbols g) (w : List Symbol),
      Relation.RelatesInSteps g.Produces [s] (w.map .terminal) k →
      ∃ v ∈ (csBlocksLang g)∗,
        (dyckMPDA (BracketIdx g)).configLTS.MTr ⟨(), stackOf [encodeSym g s hs]⟩
          (DyckSymbol.toOpTrace v) ⟨(), stackOf []⟩ ∧
        csHom g v = w := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s hs w hsteps
    cases s with
    | terminal a =>
      have hw : w = [a] := by
        have h := (ContextFreeGrammar.derives_map_terminal_iff (w := [a])).mp hsteps.reflTransGen
        exact List.map_injective_iff.mpr (fun _ _ => _root_.Symbol.terminal.inj) h
      subst hw
      have hmem : [DyckSymbol.closing (encodeSym g (.terminal a) hs)] ∈ csBlocks g :=
        mem_csBlocks.mpr <|
          Or.inl ⟨encodeSym g (.terminal a) hs, ⟨a, decodeSym_encodeSym g _ _⟩, rfl⟩
      refine ⟨[DyckSymbol.closing (encodeSym g (.terminal a) hs)],
        _root_.Language.mem_kstar.mpr ⟨[[DyckSymbol.closing (encodeSym g (.terminal a) hs)]],
          by simp, fun _ hb => by
            simp only [List.mem_singleton] at hb
            subst hb
            exact hmem⟩,
        dyckMPDA_mTr_closing.mpr ⟨[], rfl, .refl⟩,
        csHom_closing_terminal g _ (decodeSym_encodeSym g _ _)⟩
    | nonterminal A =>
      rcases k with _ | m
      · have h0 := hsteps.zero
        cases w <;> simp at h0
      · obtain ⟨u, hp, hrest⟩ := hsteps.succ'
        obtain ⟨r, hr, rfl, rfl⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hp
        -- Lift the inductive hypothesis across every symbol of `r.output`.
        have hlist : ∀ (xs : List (_root_.Symbol Symbol g.NT))
            (hxs : ∀ x ∈ xs, x ∈ usedSymbols g) (u : List Symbol) (j : ℕ),
            j ≤ m → Relation.RelatesInSteps g.Produces xs (u.map .terminal) j →
            ∃ v ∈ (csBlocksLang g)∗,
              (dyckMPDA (BracketIdx g)).configLTS.MTr
                ⟨(), stackOf (xs.attach.map fun ⟨x, hx⟩ => encodeSym g x (hxs x hx))⟩
                (DyckSymbol.toOpTrace v) ⟨(), stackOf []⟩ ∧
              csHom g v = u := by
          intro xs
          induction xs with
          | nil =>
            intro _ u _ _ h0
            have hu : u = [] := by
              have h := (ContextFreeGrammar.derives_map_terminal_iff (w := [])).mp h0.reflTransGen
              exact List.map_eq_nil_iff.mp h
            subst hu
            exact ⟨[], _root_.Language.mem_kstar.mpr ⟨[], rfl, by simp⟩, .refl, by simp⟩
          | cons x rest ihxs =>
            intro hxs u j hjm hstep
            obtain ⟨z₁, z₂, j₁, j₂, hj, hz₁, hz₂, hmap⟩ :=
              relatesInSteps_produces_append_split (u := [x]) (v := rest) hstep
            obtain ⟨u₁, u₂, rfl, hu₁, hu₂⟩ := List.map_eq_append_iff.mp hmap
            obtain ⟨v₁, hv₁, hrun₁, hhom₁⟩ :=
              ih j₁ (by omega) x (hxs x List.mem_cons_self) u₁ (hu₁ ▸ hz₁)
            obtain ⟨v₂, hv₂, hrun₂, hhom₂⟩ :=
              ihxs (fun y hy => hxs y (List.mem_cons_of_mem x hy)) u₂ j₂ (by omega) (hu₂ ▸ hz₂)
            refine ⟨v₁ ++ v₂, ?_, ?_, by rw [_root_.Language.Hom.map_append, hhom₁, hhom₂]⟩
            · obtain ⟨bs₁, rfl, hbs₁⟩ := _root_.Language.mem_kstar.mp hv₁
              obtain ⟨bs₂, rfl, hbs₂⟩ := _root_.Language.mem_kstar.mp hv₂
              exact _root_.Language.mem_kstar.mpr ⟨bs₁ ++ bs₂, List.flatten_append.symm,
                fun b hb => (List.mem_append.mp hb).elim (hbs₁ b) (hbs₂ b)⟩
            · rw [DyckSymbol.toOpTrace_append]
              let restEnc := rest.attach.map fun ⟨y, hy⟩ =>
                encodeSym g y (hxs y (List.mem_cons_of_mem x hy))
              have hrun₁' := dyckMPDA_mTr_append_stack hrun₁ restEnc
              simpa [restEnc, Function.comp_def] using hrun₁'.comp _ hrun₂
        obtain ⟨v, hv, hrun, hhom⟩ :=
          hlist r.output (fun x hx => mem_usedSymbols_output hr hx) w m le_rfl hrest
        have hrb_mem : ruleBlock g r hr ∈ csBlocks g :=
          mem_csBlocks.mpr <| Or.inr ⟨r, hr, rfl⟩
        refine ⟨ruleBlock g r hr ++ v, ?_, ?_, ?_⟩
        · obtain ⟨bs, rfl, hbs⟩ := _root_.Language.mem_kstar.mp hv
          exact _root_.Language.mem_kstar.mpr ⟨ruleBlock g r hr :: bs, rfl,
            fun b hb => (List.mem_cons.mp hb).elim (· ▸ hrb_mem) (hbs b)⟩
        · rw [DyckSymbol.toOpTrace_append]
          have hrb_run :
              (dyckMPDA (BracketIdx g)).configLTS.MTr
                ⟨(), stackOf [encodeSym g (.nonterminal r.input) (mem_usedSymbols_input hr)]⟩
                (DyckSymbol.toOpTrace (ruleBlock g r hr))
                ⟨(), stackOf (encodeOutput g r hr)⟩ := by
            rw [ruleBlock]
            refine dyckMPDA_mTr_closing.mpr ⟨[], rfl, ?_⟩
            simpa using dyckMPDA_mTr_push_reverse (σ := []) (encodeOutput g r hr)
          have hinit_eq : encodeSym g (.nonterminal r.input) hs =
              encodeSym g (.nonterminal r.input) (mem_usedSymbols_input hr) := rfl
          rw [hinit_eq]
          exact hrb_run.comp _ (by simpa [encodeOutput] using hrun)
        · rw [_root_.Language.Hom.map_append, csHom_ruleBlock, List.nil_append, hhom]

private theorem language_eq_dyck_inter_csRegLang (g : ContextFreeGrammar Symbol) :
    g.language = (dyckLanguage (BracketIdx g) ⊓ csRegLang g).image (csHom g) := by
  ext w
  rw [_root_.Language.mem_image]
  constructor
  · intro hw
    obtain ⟨k, hk⟩ := (ContextFreeGrammar.mem_language_iff g w).mp hw |>.relatesInSteps
    obtain ⟨v, hv, hrun, hhom⟩ :=
      exists_blocks_run_of_single k (.nonterminal g.initial) (mem_usedSymbols_initial g) w hk
    let init := encodeSym g (.nonterminal g.initial) (mem_usedSymbols_initial g)
    refine ⟨.opening init :: v, ⟨?_, ?_⟩, ?_⟩
    · rw [dyckLanguage_eq_language_dyckMPDA]
      exact accepts_dyckMPDA_iff.mpr (dyckMPDA_mTr_opening.mpr hrun)
    · exact _root_.Language.mem_mul.mpr ⟨[.opening init], rfl, v, hv, rfl⟩
    · rw [_root_.Language.Hom.map_cons, csHom_opening, List.nil_append, hhom]
  · rintro ⟨x, ⟨hxD, hxK⟩, rfl⟩
    obtain ⟨p, hp, v, hv, rfl⟩ := _root_.Language.mem_mul.mp hxK
    have hp' : p = [.opening (encodeSym g (.nonterminal g.initial) (mem_usedSymbols_initial g))] :=
      hp
    subst hp'
    obtain ⟨bs, rfl, hbs⟩ := _root_.Language.mem_kstar.mp hv
    rw [dyckLanguage_eq_language_dyckMPDA] at hxD
    have hrun := dyckMPDA_mTr_opening.mp (accepts_dyckMPDA_iff.mp hxD)
    have hder := derives_of_blocks_run (fun b hb => hbs b hb) hrun
    rw [ContextFreeGrammar.mem_language_iff, List.singleton_append, _root_.Language.Hom.map_cons,
      csHom_opening, List.nil_append]
    simpa [decodeSym_encodeSym] using hder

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
