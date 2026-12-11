/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate (Cslib, `Cslib/Computability/Languages/ContextFreeLanguage.lean`)

public import CslibFrontier.Foundations.Computability.ContextFreeGrammar
public import Cslib.Computability.Languages.LanguageHom
public import Cslib.Computability.Languages.RegularLanguage
public import Cslib.Foundations.Relation.RelatesInSteps

/-!
# Closure properties of context-free languages

Context-free languages are closed under images by word homomorphisms (`Language.Hom`) and under
intersection with regular languages (the Bar-Hillel–Perles–Shamir triple construction), over an
arbitrary alphabet and without requiring normal forms or eliminating `ε`-productions.

These two closure properties establish the converse ("if") direction of the
Chomsky–Schützenberger representation theorem [Autebert, Berstel and Boasson, Section 4.2,
Theorem 4.2][AutebertBerstelBoasson1997].

## Main results

* `Cslib.Language.relatesInSteps_produces_append_split`: step-counted decomposition of a
  context-free derivation from a concatenated sentential form `u ++ v`.
* `Cslib.Language.IsContextFree.image`: the image of a context-free language under a
  `Language.Hom` (including erasing and lengthening homomorphisms) is context-free.
* `Cslib.Language.IsContextFree.inf_isRegular`: the intersection of a context-free language with a
  regular language is context-free.

## References

* [J.-M. Autebert, J. Berstel and L. Boasson, *Context-Free Languages and Pushdown Automata*]
  [AutebertBerstelBoasson1997]
-/

public section

namespace Cslib.Language

open Automata Acceptor

/-! ### Step-counted derivation splitting -/

/-- A `k`-step context-free derivation from a concatenation `u ++ v` splits into independent
derivations from `u` and `v` whose step counts sum to `k`. -/
theorem relatesInSteps_produces_append_split {T : Type*} {g : ContextFreeGrammar T}
    {u v w : List (Symbol T g.NT)} {k : ℕ}
    (h : Relation.RelatesInSteps g.Produces (u ++ v) w k) :
    ∃ x y k₁ k₂, k₁ + k₂ = k ∧
      Relation.RelatesInSteps g.Produces u x k₁ ∧
      Relation.RelatesInSteps g.Produces v y k₂ ∧
      w = x ++ y := by
  induction h with
  | refl => exact ⟨u, v, 0, 0, rfl, .refl _, .refl _, rfl⟩
  | tail _ _ _ _ hp ih =>
    obtain ⟨x, y, k₁, k₂, rfl, hx, hy, rfl⟩ := ih
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨p, q, hpq, rfl⟩ := hrw.exists_parts
    rw [List.append_assoc, List.singleton_append, List.append_eq_append_iff] at hpq
    rcases hpq with ⟨c, rfl, rfl⟩ | ⟨_ | ⟨d, c⟩, rfl, hc⟩
    · refine ⟨x, c ++ r.output ++ q, k₁, k₂ + 1, by omega, hx,
        .tail _ _ _ _ hy ⟨r, hr, ?_⟩, by simp⟩
      simpa using ContextFreeRule.rewrites_of_exists_parts r c q
    · rw [List.nil_append] at hc
      subst hc
      refine ⟨p, r.output ++ q, k₁, k₂ + 1, by omega, by simpa using hx,
        .tail _ _ _ _ hy ⟨r, hr, ?_⟩, by simp⟩
      simpa using ContextFreeRule.rewrites_of_exists_parts r [] q
    · rw [List.cons_append, List.cons.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      refine ⟨p ++ r.output ++ c, y, k₁ + 1, k₂, by omega,
        .tail _ _ _ _ hx ⟨r, hr, ?_⟩, hy, by simp⟩
      simpa using ContextFreeRule.rewrites_of_exists_parts r p c

/-! ### Closure under language homomorphisms -/

section HomImage

variable {α β N : Type*}

private def substSym (φ : _root_.Language.Hom α β) : Symbol α N → List (Symbol β N)
  | .terminal a => (φ [a]).map .terminal
  | .nonterminal A => [.nonterminal A]

private def substForm (φ : _root_.Language.Hom α β) (s : List (Symbol α N)) : List (Symbol β N) :=
  s.flatMap (substSym φ)

private theorem substForm_append (φ : _root_.Language.Hom α β) (u v : List (Symbol α N)) :
    substForm φ (u ++ v) = substForm φ u ++ substForm φ v :=
  List.flatMap_append

private theorem substForm_cons (φ : _root_.Language.Hom α β) (s : Symbol α N)
    (v : List (Symbol α N)) :
    substForm φ (s :: v) = substSym φ s ++ substForm φ v :=
  List.flatMap_cons

private theorem substForm_singleton_nonterminal (φ : _root_.Language.Hom α β) (A : N) :
    substForm φ [.nonterminal A] = [.nonterminal A] := rfl

private theorem substForm_map_terminal (φ : _root_.Language.Hom α β) (w : List α) :
    substForm (N := N) φ (w.map .terminal) = (φ w).map .terminal := by
  induction w with
  | nil => simp [substForm]
  | cons a w ih =>
    rw [List.map_cons, substForm_cons, substSym, ih, ← List.map_append,
      ← _root_.Language.Hom.map_cons]

private theorem substForm_eq_append_nonterminal {φ : _root_.Language.Hom α β}
    {v : List (Symbol α N)} {p' q' : List (Symbol β N)} {A : N}
    (h : substForm φ v = p' ++ [.nonterminal A] ++ q') :
    ∃ p q, v = p ++ [.nonterminal A] ++ q ∧ substForm φ p = p' ∧ substForm φ q = q' := by
  induction v generalizing p' with
  | nil => simp [substForm] at h
  | cons s rest ih =>
    cases s with
    | terminal a =>
      rw [substForm_cons, substSym, List.append_assoc, List.singleton_append] at h
      rcases List.append_eq_append_iff.mp h with ⟨c, rfl, hc⟩ | ⟨c, hpc, hc⟩
      · obtain ⟨p₁, q, rfl, hp₁, hq⟩ := ih (by simpa using hc)
        exact ⟨.terminal a :: p₁, q, rfl, by rw [substForm_cons, substSym, hp₁], hq⟩
      · cases c with
        | nil =>
          simp only [List.append_nil, List.nil_append] at hpc hc
          obtain ⟨p₁, q, rfl, hp₁, hq⟩ := ih (p' := []) (by simpa using hc.symm)
          exact ⟨.terminal a :: p₁, q, rfl,
            by rw [substForm_cons, substSym, hp₁, hpc, List.append_nil], hq⟩
        | cons x c' =>
          have hmem : x ∈ (φ [a]).map (Symbol.terminal (N := N)) := by
            rw [hpc]
            simp
          have hx : x = .nonterminal A := (List.cons.inj (by simpa using hc)).1.symm
          subst hx
          simp at hmem
    | nonterminal B =>
      rw [substForm_cons, substSym, List.singleton_append] at h
      cases p' with
      | nil =>
        simp only [List.nil_append, List.singleton_append, List.cons.injEq,
          Symbol.nonterminal.injEq] at h
        obtain ⟨rfl, hq⟩ := h
        exact ⟨[], rest, rfl, rfl, hq⟩
      | cons x p'' =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, hrest⟩ := h
        obtain ⟨p₁, q, rfl, hp₁, hq⟩ := ih hrest
        exact ⟨.nonterminal B :: p₁, q, rfl, by rw [substForm_cons, substSym, hp₁]; rfl, hq⟩

private theorem exists_map_terminal_of_substForm_eq_map_terminal {φ : _root_.Language.Hom α β}
    {v : List (Symbol α N)} {w : List β} (h : substForm φ v = w.map .terminal) :
    ∃ u : List α, v = u.map .terminal ∧ φ u = w := by
  induction v generalizing w with
  | nil =>
    have hw : w = [] := List.map_eq_nil_iff.mp h.symm
    exact ⟨[], rfl, by simp [hw]⟩
  | cons s rest ih =>
    cases s with
    | nonterminal B =>
      have hmem : Symbol.nonterminal B ∈ w.map (Symbol.terminal (N := N)) := by
        rw [← h, substForm_cons, substSym]
        simp
      simp at hmem
    | terminal a =>
      rw [substForm_cons, substSym] at h
      obtain ⟨w₁, w₂, rfl, hw₁, hw₂⟩ := List.map_eq_append_iff.mp h.symm
      have h1 : w₁ = φ [a] :=
        List.map_injective_iff.mpr (fun _ _ => Symbol.terminal.inj) hw₁
      obtain ⟨u₂, rfl, hu₂⟩ := ih hw₂.symm
      exact ⟨a :: u₂, rfl, by rw [_root_.Language.Hom.map_cons, ← h1, hu₂]⟩

open Classical in
private noncomputable abbrev mapHomGrammar (φ : _root_.Language.Hom α β)
    (g : ContextFreeGrammar α) : ContextFreeGrammar β where
  NT := g.NT
  initial := g.initial
  rules := g.rules.image fun r => ⟨r.input, substForm φ r.output⟩

private theorem derives_mapHomGrammar {φ : _root_.Language.Hom α β} {g : ContextFreeGrammar α}
    {u v : List (Symbol α g.NT)} (h : g.Derives u v) :
    (mapHomGrammar φ g).Derives (substForm φ u) (substForm φ v) := by
  classical
  induction h with
  | refl => exact .refl _
  | tail _ hp ih =>
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    refine ih.trans_produces ⟨⟨r.input, substForm φ r.output⟩, ?_, ?_⟩
    · exact Finset.mem_image_of_mem _ hr
    · rw [substForm_append, substForm_append, substForm_singleton_nonterminal,
        substForm_append, substForm_append]
      exact ContextFreeRule.rewrites_of_exists_parts _ (substForm φ p) (substForm φ q)

private theorem exists_derives_of_mapHomGrammar {φ : _root_.Language.Hom α β}
    {g : ContextFreeGrammar α} {u : List (Symbol α g.NT)} {w' : List (Symbol β g.NT)}
    (h : (mapHomGrammar φ g).Derives (substForm φ u) w') :
    ∃ v : List (Symbol α g.NT), g.Derives u v ∧ substForm φ v = w' := by
  classical
  generalize hsrc : substForm φ u = s at h
  induction h with
  | refl => exact ⟨u, .refl _, hsrc⟩
  | tail _ hp ih =>
    obtain ⟨v₁, hv₁, rfl⟩ := ih
    obtain ⟨r', hr', hrw⟩ := hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hr'
    obtain ⟨p', q', hpq, rfl⟩ := hrw.exists_parts
    obtain ⟨p, q, rfl, rfl, rfl⟩ := substForm_eq_append_nonterminal hpq
    refine ⟨p ++ r.output ++ q, hv₁.trans_produces ⟨r, hr, ?_⟩, ?_⟩
    · exact ContextFreeRule.rewrites_of_exists_parts r p q
    · rw [substForm_append, substForm_append]

/-- The image of a context-free language under a language homomorphism is context-free.
This holds for arbitrary homomorphisms, including erasing (`φ [a] = []`) and lengthening ones. -/
theorem IsContextFree.image {α β : Type*} {L : _root_.Language α}
    (hL : L.IsContextFree) (φ : _root_.Language.Hom α β) :
    (L.image φ).IsContextFree := by
  obtain ⟨g, rfl⟩ := hL
  refine ⟨mapHomGrammar φ g, _root_.Language.ext fun w => ?_⟩
  rw [ContextFreeGrammar.mem_language_iff, _root_.Language.mem_image]
  constructor
  · intro h
    have h' : (mapHomGrammar φ g).Derives (substForm φ [.nonterminal g.initial])
        (w.map .terminal) := h
    obtain ⟨v, hv, hvw⟩ := exists_derives_of_mapHomGrammar h'
    obtain ⟨u, rfl, rfl⟩ := exists_map_terminal_of_substForm_eq_map_terminal hvw
    exact ⟨u, hv, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    have h := derives_mapHomGrammar (φ := φ) hu
    rw [substForm_singleton_nonterminal, substForm_map_terminal] at h
    exact h

end HomImage

/-! ### Closure under intersection with a regular language -/

section InterRegular

variable {α Q : Type*}

private def forgetSym (g : ContextFreeGrammar α) :
    Symbol α (Option (Q × g.NT × Q)) → Symbol α g.NT
  | .terminal a => .terminal a
  | .nonterminal (some (_, A, _)) => .nonterminal A
  | .nonterminal none => .nonterminal g.initial

private def ValidChain (dfa : DA.FinAcc Q α) {g : ContextFreeGrammar α} :
    Q → Q → List (Symbol α (Option (Q × g.NT × Q))) → Prop
  | p, q, [] => p = q
  | p, q, .terminal a :: rest => ValidChain dfa (dfa.tr p a) q rest
  | p, q, .nonterminal (some (p', _, q')) :: rest => p = p' ∧ ValidChain dfa q' q rest
  | _, _, .nonterminal none :: _ => False

private theorem validChain_map_terminal (dfa : DA.FinAcc Q α) {g : ContextFreeGrammar α}
    (p q : Q) (w : List α) :
    ValidChain dfa (g := g) p q (w.map .terminal) ↔ dfa.mtr p w = q := by
  induction w generalizing p with
  | nil => simp [ValidChain, FLTS.mtr]
  | cons a w ih => simpa [ValidChain, FLTS.mtr] using ih (dfa.tr p a)

private theorem validChain_append (dfa : DA.FinAcc Q α) {g : ContextFreeGrammar α}
    {p q : Q} {x y : List (Symbol α (Option (Q × g.NT × Q)))} :
    ValidChain dfa p q (x ++ y) ↔ ∃ r, ValidChain dfa p r x ∧ ValidChain dfa r q y := by
  induction x generalizing p with
  | nil => simp [ValidChain]
  | cons s rest ih =>
    cases s with
    | terminal a => exact ih
    | nonterminal o =>
      cases o with
      | none => simp [ValidChain]
      | some t =>
        rcases t with ⟨p', A, q'⟩
        simp only [List.cons_append, ValidChain, ih]
        constructor
        · rintro ⟨rfl, r, hr₁, hr₂⟩
          exact ⟨r, ⟨rfl, hr₁⟩, hr₂⟩
        · rintro ⟨r, ⟨rfl, hr₁⟩, hr₂⟩
          exact ⟨rfl, r, hr₁, hr₂⟩

private def StatesMatch (dfa : DA.FinAcc Q α) {g : ContextFreeGrammar α}
    (rhs : List (Symbol α g.NT)) (qs : Fin (rhs.length + 1) → Q) : Prop :=
  ∀ (i : Fin rhs.length) (a : α), rhs[i] = .terminal a → dfa.tr (qs i.castSucc) a = qs i.succ

private def buildRHS {g : ContextFreeGrammar α} (rhs : List (Symbol α g.NT))
    (qs : Fin (rhs.length + 1) → Q) : List (Symbol α (Option (Q × g.NT × Q))) :=
  List.ofFn fun i : Fin rhs.length =>
    match rhs[i] with
    | .terminal a => .terminal a
    | .nonterminal B => .nonterminal (some (qs i.castSucc, B, qs i.succ))

private theorem buildRHS_cons_terminal {g : ContextFreeGrammar α} (a : α)
    (rest : List (Symbol α g.NT)) (qs : Fin ((Symbol.terminal a :: rest).length + 1) → Q) :
    buildRHS (.terminal a :: rest) qs = .terminal a :: buildRHS rest (fun j => qs j.succ) := by
  simp only [buildRHS, List.ofFn_succ, Fin.castSucc_succ, Fin.getElem_fin, Fin.val_zero,
    Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]

private theorem buildRHS_cons_nonterminal {g : ContextFreeGrammar α} (B : g.NT)
    (rest : List (Symbol α g.NT)) (qs : Fin ((Symbol.nonterminal B :: rest).length + 1) → Q) :
    buildRHS (.nonterminal B :: rest) qs =
      .nonterminal (some (qs 0, B, qs 1)) :: buildRHS rest (fun j => qs j.succ) := by
  simp only [buildRHS, List.ofFn_succ, Fin.castSucc_zero, Fin.succ_zero_eq_one,
    Fin.castSucc_succ, Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
    List.getElem_cons_succ]

private theorem buildRHS_map_forgetSym (g : ContextFreeGrammar α) (rhs : List (Symbol α g.NT))
    (qs : Fin (rhs.length + 1) → Q) :
    (buildRHS rhs qs).map (forgetSym g) = rhs := by
  refine List.ext_getElem (by simp [buildRHS]) fun i hi _ => ?_
  simp only [buildRHS, List.getElem_map, List.getElem_ofFn]
  cases h : rhs[i] <;> simp [forgetSym]

private theorem validChain_buildRHS (dfa : DA.FinAcc Q α) {g : ContextFreeGrammar α}
    (rhs : List (Symbol α g.NT)) (qs : Fin (rhs.length + 1) → Q)
    (hqs : StatesMatch dfa rhs qs) :
    ValidChain dfa (qs 0) (qs (Fin.last rhs.length)) (buildRHS rhs qs) := by
  induction rhs with
  | nil => simp [buildRHS, ValidChain]
  | cons s rest ih =>
    have htail : StatesMatch dfa rest (fun j => qs j.succ) := fun j a hj => by
      simpa using hqs j.succ a hj
    have hrec := ih (fun j => qs j.succ) htail
    cases s with
    | terminal a =>
      rw [buildRHS_cons_terminal]
      have h0 : dfa.tr (qs 0) a = qs 1 := by
        simpa using hqs 0 a rfl
      simpa [ValidChain, h0] using hrec
    | nonterminal B =>
      rw [buildRHS_cons_nonterminal]
      simpa [ValidChain] using hrec

private theorem exists_buildRHS_of_validChain (dfa : DA.FinAcc Q α) {g : ContextFreeGrammar α}
    {p q : Q} {u' : List (Symbol α (Option (Q × g.NT × Q)))} {rhs : List (Symbol α g.NT)}
    (h : ValidChain dfa p q u') (hmap : u'.map (forgetSym g) = rhs) :
    ∃ qs : Fin (rhs.length + 1) → Q,
      qs 0 = p ∧ qs (Fin.last rhs.length) = q ∧ StatesMatch dfa rhs qs ∧
      buildRHS rhs qs = u' := by
  induction u' generalizing p rhs with
  | nil =>
    subst hmap
    simp only [ValidChain] at h
    exact ⟨fun _ => p, rfl, h, fun i => Fin.elim0 i, rfl⟩
  | cons s rest ih =>
    have hmap' : forgetSym g s :: rest.map (forgetSym g) = rhs := by simpa using hmap
    subst hmap'
    cases s with
    | terminal a =>
      obtain ⟨qs', h0, hlast, hmatch, hbuild⟩ := ih h rfl
      let qs : Fin ((Symbol.terminal a :: rest.map (forgetSym g)).length + 1) → Q :=
        Fin.cons p qs'
      refine ⟨qs, rfl, ?_, ?_, ?_⟩
      · simpa [qs, ← Fin.succ_last] using hlast
      · intro i
        refine Fin.cases ?_ ?_ i
        · intro b hb
          simp only [forgetSym, Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero,
            Symbol.terminal.injEq] at hb
          subst hb
          simpa [qs] using h0.symm
        · intro j b hb
          exact hmatch j b (by simpa [forgetSym] using hb)
      · rw [forgetSym, buildRHS_cons_terminal]
        exact congrArg (Symbol.terminal a :: ·) (by simpa [qs] using hbuild)
    | nonterminal o =>
      cases o with
      | none => simp [ValidChain] at h
      | some t =>
        rcases t with ⟨p', B, q'⟩
        obtain ⟨rfl, hrest⟩ := h
        obtain ⟨qs', h0, hlast, hmatch, hbuild⟩ := ih hrest rfl
        let qs : Fin ((Symbol.nonterminal B :: rest.map (forgetSym g)).length + 1) → Q :=
          Fin.cons p qs'
        refine ⟨qs, rfl, ?_, ?_, ?_⟩
        · simpa [qs, ← Fin.succ_last] using hlast
        · intro i
          refine Fin.cases ?_ ?_ i
          · intro b hb
            simp [forgetSym] at hb
          · intro j b hb
            exact hmatch j b (by simpa [forgetSym] using hb)
        · rw [forgetSym, buildRHS_cons_nonterminal]
          have h1 : qs 1 = q' := by simpa [qs] using h0
          rw [h1]
          exact congrArg (Symbol.nonterminal (some (p, B, q')) :: ·) (by simpa [qs] using hbuild)

open Classical in
private noncomputable abbrev prodGrammar {Q : Type} [Fintype Q] (dfa : DA.FinAcc Q α)
    (g : ContextFreeGrammar α) : ContextFreeGrammar α where
  NT := Option (Q × g.NT × Q)
  initial := none
  rules :=
    ((Finset.univ.filter fun q : Q => q ∈ dfa.accept).image fun q =>
      ⟨none, [.nonterminal (some (dfa.start, g.initial, q))]⟩) ∪
    (g.rules.biUnion fun r =>
      (Finset.univ.filter fun qs : Fin (r.output.length + 1) → Q =>
        StatesMatch dfa r.output qs).image fun qs =>
          ⟨some (qs 0, r.input, qs (Fin.last r.output.length)), buildRHS r.output qs⟩)

private theorem mem_prodGrammar_rules {Q : Type} [Fintype Q] {dfa : DA.FinAcc Q α}
    {g : ContextFreeGrammar α} {r' : ContextFreeRule α (Option (Q × g.NT × Q))} :
    r' ∈ (prodGrammar dfa g).rules ↔
      (∃ q ∈ dfa.accept, r' = ⟨none, [.nonterminal (some (dfa.start, g.initial, q))]⟩) ∨
      (∃ r ∈ g.rules, ∃ qs : Fin (r.output.length + 1) → Q,
        StatesMatch dfa r.output qs ∧
        r' = ⟨some (qs 0, r.input, qs (Fin.last r.output.length)), buildRHS r.output qs⟩) := by
  classical
  simp only [prodGrammar, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_biUnion, eq_comm]

private theorem validChain_and_derives_of_prodGrammar {Q : Type} [Fintype Q]
    {dfa : DA.FinAcc Q α} {g : ContextFreeGrammar α} {p q : Q}
    {u v : List (Symbol α (Option (Q × g.NT × Q)))}
    (h : (prodGrammar dfa g).Derives u v) (hu : ValidChain dfa p q u) :
    ValidChain dfa p q v ∧ g.Derives (u.map (forgetSym g)) (v.map (forgetSym g)) := by
  induction h with
  | refl => exact ⟨hu, .refl _⟩
  | tail _ hp ih =>
    obtain ⟨hv, hder⟩ := ih
    obtain ⟨r', hr', hrw⟩ := hp
    obtain ⟨x, y, hxy, rfl⟩ := hrw.exists_parts
    rw [hxy] at hv hder
    have hv' : ValidChain dfa p q (x ++ ([.nonterminal r'.input] ++ y)) := by
      simpa [List.append_assoc] using hv
    obtain ⟨r₁, hx, hmid⟩ := (validChain_append dfa).mp hv'
    obtain ⟨r₂, hnt, hy⟩ := (validChain_append dfa).mp hmid
    rcases mem_prodGrammar_rules.mp hr' with ⟨qf, _, rfl⟩ | ⟨r, hr, qs, hmatch, rfl⟩
    · simp [ValidChain] at hnt
    · simp only [ValidChain] at hnt
      obtain ⟨rfl, rfl⟩ := hnt
      have hvc : ValidChain dfa (qs 0) (qs (Fin.last r.output.length)) (buildRHS r.output qs) :=
        validChain_buildRHS dfa r.output qs hmatch
      refine ⟨?_, ?_⟩
      · rw [List.append_assoc]
        exact (validChain_append dfa).mpr ⟨qs 0, hx,
          (validChain_append dfa).mpr ⟨qs (Fin.last r.output.length), hvc, hy⟩⟩
      · refine hder.trans_produces ⟨r, hr, ?_⟩
        simp only [List.map_append, List.map_cons, List.map_nil, forgetSym,
          buildRHS_map_forgetSym]
        exact ContextFreeRule.rewrites_of_exists_parts r (x.map (forgetSym g))
          (y.map (forgetSym g))

private theorem exists_lift_of_derives {Q : Type} [Fintype Q] {dfa : DA.FinAcc Q α}
    {g : ContextFreeGrammar α} {p q : Q} {u : List (Symbol α g.NT)} {w : List α}
    (h : g.Derives u (w.map .terminal)) (hmtr : dfa.mtr p w = q) :
    ∃ u' : List (Symbol α (Option (Q × g.NT × Q))),
      ValidChain dfa p q u' ∧ u'.map (forgetSym g) = u ∧
      (prodGrammar dfa g).Derives u' (w.map .terminal) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨w.map .terminal, (validChain_map_terminal dfa p q w).mpr hmtr, ?_, .refl _⟩
    simp [forgetSym]
  | head hp _ ih =>
    obtain ⟨u₁', hv₁, hmap₁, hder₁⟩ := ih
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨x, y, rfl, hmid⟩ := hrw.exists_parts
    obtain ⟨x', rest', rfl, hx', hrest'⟩ :=
      List.map_eq_append_iff.mp (hmap₁.trans (by simpa [List.append_assoc] using hmid))
    obtain ⟨mid', y', rfl, hmid', hy'⟩ := List.map_eq_append_iff.mp hrest'
    obtain ⟨p₁, hx, htail⟩ := (validChain_append dfa).mp hv₁
    obtain ⟨q₁, hmid_vc, hy⟩ := (validChain_append dfa).mp htail
    obtain ⟨qs, h0, hlast, hmatch, hbuild⟩ := exists_buildRHS_of_validChain dfa hmid_vc hmid'
    have hrule : ContextFreeRule.mk (some (p₁, r.input, q₁)) mid' ∈ (prodGrammar dfa g).rules :=
      mem_prodGrammar_rules.mpr <| Or.inr ⟨r, hr, qs, hmatch, by
        ext <;> simp [h0, hlast, hbuild]⟩
    refine ⟨x' ++ [.nonterminal (some (p₁, r.input, q₁))] ++ y', ?_, ?_, ?_⟩
    · rw [List.append_assoc]
      exact (validChain_append dfa).mpr ⟨p₁, hx,
        (validChain_append dfa).mpr ⟨q₁, ⟨rfl, rfl⟩, hy⟩⟩
    · simp [forgetSym, hx', hy']
    · refine ContextFreeGrammar.Produces.trans_derives ⟨_, hrule, ?_⟩
        (by simpa [List.append_assoc] using hder₁)
      simpa [List.append_assoc] using
        ContextFreeRule.rewrites_of_exists_parts
          (⟨some (p₁, r.input, q₁), mid'⟩ : ContextFreeRule α (Option (Q × g.NT × Q))) x' y'

/-- The intersection of a context-free language and a regular language is context-free
(Bar-Hillel–Perles–Shamir triple construction). Works over any alphabet without requiring
normal forms or eliminating `ε`-productions. -/
theorem IsContextFree.inf_isRegular {α : Type*} {L R : _root_.Language α}
    (hL : L.IsContextFree) (hR : R.IsRegular) :
    (L ⊓ R).IsContextFree := by
  obtain ⟨g, rfl⟩ := hL
  obtain ⟨Q, hfin, dfa, rfl⟩ := IsRegular.iff_dfa.mp hR
  have : Fintype Q := Fintype.ofFinite Q
  refine ⟨prodGrammar dfa g, _root_.Language.ext fun w => ?_⟩
  rw [ContextFreeGrammar.mem_language_iff, ContextFreeGrammar.derives_nonterminal_iff]
  change (_ ∨ _) ↔ w ∈ g.language ∧ dfa.mtr dfa.start w ∈ dfa.accept
  constructor
  · rintro (heq | ⟨r, hr, hinput, hder⟩)
    · cases w <;> simp at heq
    · rcases mem_prodGrammar_rules.mp hr with ⟨qf, hqf, rfl⟩ | ⟨_, _, _, _, rfl⟩
      · have ⟨hvc, hgd⟩ := validChain_and_derives_of_prodGrammar hder
          (show ValidChain dfa dfa.start qf [.nonterminal (some (dfa.start, g.initial, qf))] from
            ⟨rfl, rfl⟩)
        have hmtr : dfa.mtr dfa.start w = qf := (validChain_map_terminal dfa dfa.start qf w).mp hvc
        have hmap_w : (w.map (Symbol.terminal (N := Option (Q × g.NT × Q)))).map (forgetSym g) =
            w.map .terminal := by simp [forgetSym]
        rw [hmap_w] at hgd
        exact ⟨hgd, hmtr ▸ hqf⟩
      · simp at hinput
  · rintro ⟨hg, hacc⟩
    obtain ⟨u', hvc, hmap, hder⟩ := exists_lift_of_derives (dfa := dfa) hg rfl
    have hu' : u' = [.nonterminal (some (dfa.start, g.initial, dfa.mtr dfa.start w))] := by
      cases u' with
      | nil => simp at hmap
      | cons s rest =>
        have hrest : rest = [] := by
          have := congrArg List.length hmap
          simpa using this
        subst hrest
        cases s with
        | terminal a => simp [forgetSym] at hmap
        | nonterminal o =>
          cases o with
          | none => simp [ValidChain] at hvc
          | some t =>
            rcases t with ⟨p', A, q'⟩
            simp only [ValidChain] at hvc
            simp only [List.map_cons, List.map_nil, forgetSym, List.cons.injEq,
              Symbol.nonterminal.injEq, and_true] at hmap
            obtain ⟨rfl, rfl⟩ := hvc
            subst hmap
            rfl
    subst hu'
    right
    refine ⟨⟨none, [.nonterminal (some (dfa.start, g.initial, dfa.mtr dfa.start w))]⟩,
      mem_prodGrammar_rules.mpr (Or.inl ⟨dfa.mtr dfa.start w, hacc, rfl⟩), rfl, hder⟩

end InterRegular

end Cslib.Language
