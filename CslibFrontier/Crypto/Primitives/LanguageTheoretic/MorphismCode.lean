/-
Copyright (c) 2026 Chris Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Languages.LanguageHom
public import Mathlib.InformationTheory.Coding.PrefixFree

/-!
# Composition, iteration, and unique decipherability for word morphisms

This module provides algebraic combinators and coding-theoretic properties on top of upstream
`Language.Hom` (`Cslib.Computability.Languages.LanguageHom`) for language-theoretic cryptosystems
([Niemi1997], §3 and §4.2; [SalomaaYu1986]; [Kari1989]):

* identity (`Cslib.Crypto.LanguageTheoretic.Morphism.id`), composition
  (`Cslib.Crypto.LanguageTheoretic.Morphism.comp`), iteration
  (`Cslib.Crypto.LanguageTheoretic.Morphism.iter`), and DT0L control-word composition
  (`Cslib.Crypto.LanguageTheoretic.Morphism.composeControl`);
* projection-invariance for iterated table morphisms
  (`Cslib.Crypto.LanguageTheoretic.Morphism.comp_composeControl_eq`,
  `Cslib.Crypto.LanguageTheoretic.Morphism.apply_composeControl_of_leftInverse`), together with
  the canonical embedding and erasing projection on a sum alphabet (`embedLeft`, `eraseRight`);
* the exact equivalence between injectivity of a lifted word morphism `Language.Hom.lift c` and
  injectivity plus Mathlib's `InformationTheory.IsUniquelyDecodable (Set.range c)`
  (`Cslib.Crypto.LanguageTheoretic.Morphism.injective_lift_iff_injective_and_isUniquelyDecodable`);
* an executable greedy prefix-code decoder (`readPrefix?`, `decodePrefix?`) with soundness and
  exact round-trip inversion for finite prefix-free code tables (`decodePrefix?_eq_some_iff`).

## Main definitions

* `Cslib.Crypto.LanguageTheoretic.Morphism.id`,
  `Cslib.Crypto.LanguageTheoretic.Morphism.comp`,
  `Cslib.Crypto.LanguageTheoretic.Morphism.iter`,
  `Cslib.Crypto.LanguageTheoretic.Morphism.composeControl`: monoid and DT0L control-word
  operations on word homomorphisms.
* `Cslib.Crypto.LanguageTheoretic.Morphism.embedLeft`,
  `Cslib.Crypto.LanguageTheoretic.Morphism.eraseRight`: canonical inclusion `α → α ⊕ β` and
  erasing projection `α ⊕ β → α` dropping right-summand noise symbols.
* `Cslib.Crypto.LanguageTheoretic.Morphism.readPrefix?`,
  `Cslib.Crypto.LanguageTheoretic.Morphism.decodePrefix?`: executable greedy prefix-code reader
  and full-word decoder over a finite alphabet list.

## Main results

* `Cslib.Crypto.LanguageTheoretic.Morphism.comp_composeControl_eq`,
  `Cslib.Crypto.LanguageTheoretic.Morphism.apply_composeControl_of_leftInverse`: a projection
  morphism `g` invariant under every table morphism `h i` is invariant under every control-word
  composition `composeControl h ctrl`, recovering messages embedded by a right inverse of `g`.
* `Cslib.Crypto.LanguageTheoretic.Morphism.injective_lift_iff_injective_and_isUniquelyDecodable`:
  `Language.Hom.lift c` is injective on words if and only if `c` is injective on letters and
  `Set.range c` is uniquely decodable.
* `Cslib.Crypto.LanguageTheoretic.Morphism.injective_lift_of_isPrefixFree`: every injective
  nonempty prefix-free code lifts to an injective word morphism.
* `Cslib.Crypto.LanguageTheoretic.Morphism.decodePrefix?_lift`,
  `Cslib.Crypto.LanguageTheoretic.Morphism.decodePrefix?_eq_some_iff`: greedy prefix decoding is
  an exact left inverse to `Language.Hom.lift c` on finite prefix-free code tables.

## References

* [J. Kari, *Observations Concerning a Public-Key Cryptosystem Based on Iterated
  Morphisms*][Kari1989]
* [V. Niemi, *Cryptology: Language-Theoretic Aspects*][Niemi1997]
* [A. Salomaa and S. Yu, *On a Public-Key Cryptosystem Based on Iterated Morphisms and
  Substitutions*][SalomaaYu1986]
-/

public section

namespace Cslib.Crypto.LanguageTheoretic.Morphism

section Algebra

variable {α β γ δ ι : Type*}

/-- The identity language homomorphism. -/
@[expose] def id : Language.Hom α α where
  toFun := _root_.id
  map_nil' := rfl
  map_append' _ _ := rfl

@[simp] theorem id_apply (w : List α) : (id : Language.Hom α α) w = w := rfl

/-- Composition of language homomorphisms `comp g f w = g (f w)`. -/
@[expose] def comp (g : Language.Hom β γ) (f : Language.Hom α β) : Language.Hom α γ where
  toFun w := g (f w)
  map_nil' := by simp
  map_append' u v := by simp

@[simp] theorem comp_apply (g : Language.Hom β γ) (f : Language.Hom α β) (w : List α) :
    comp g f w = g (f w) := rfl

@[simp] theorem comp_id (f : Language.Hom α β) : comp f id = f := by
  ext w
  rfl

@[simp] theorem id_comp (f : Language.Hom α β) : comp id f = f := by
  ext w
  rfl

theorem comp_assoc (h : Language.Hom γ δ) (g : Language.Hom β γ) (f : Language.Hom α β) :
    comp (comp h g) f = comp h (comp g f) := by
  ext w
  rfl

/-- `n`-fold iteration of an endomorphism `f : Language.Hom α α`. -/
@[expose] def iter (f : Language.Hom α α) : ℕ → Language.Hom α α
  | 0 => id
  | n + 1 => comp f (iter f n)

@[simp] theorem iter_zero (f : Language.Hom α α) : iter f 0 = id := rfl

@[simp] theorem iter_succ (f : Language.Hom α α) (n : ℕ) :
    iter f (n + 1) = comp f (iter f n) := rfl

/-- Iterating a homomorphism agrees with `Function.iterate` on words. -/
theorem iter_apply (f : Language.Hom α α) (n : ℕ) (w : List α) : iter f n w = f^[n] w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [iter_succ, comp_apply, ih, Function.iterate_succ_apply']

/-- DT0L control-word composition of a family of endomorphisms `h : ι → Language.Hom α α`:
applies `h i` for each table index `i` in `ctrl` from left to right. -/
@[expose] def composeControl (h : ι → Language.Hom α α) : List ι → Language.Hom α α
  | [] => id
  | i :: ctrl => comp (composeControl h ctrl) (h i)

@[simp] theorem composeControl_nil (h : ι → Language.Hom α α) : composeControl h [] = id := rfl

@[simp] theorem composeControl_cons (h : ι → Language.Hom α α) (i : ι) (ctrl : List ι) :
    composeControl h (i :: ctrl) = comp (composeControl h ctrl) (h i) := rfl

@[simp] theorem composeControl_append (h : ι → Language.Hom α α) (c₁ c₂ : List ι) :
    composeControl h (c₁ ++ c₂) = comp (composeControl h c₂) (composeControl h c₁) := by
  induction c₁ with
  | nil => simp
  | cons i c₁ ih => simp [ih, comp_assoc]

/-- If a projection morphism `g` is invariant under every table morphism `h i`, then `g` is
invariant under every DT0L control-word composition `composeControl h ctrl`. -/
theorem comp_composeControl_eq {h : ι → Language.Hom α α} {g : Language.Hom α β}
    (hinv : ∀ i, comp g (h i) = g) (ctrl : List ι) :
    comp g (composeControl h ctrl) = g := by
  induction ctrl with
  | nil => simp
  | cons i ctrl ih =>
    rw [composeControl_cons, ← comp_assoc, ih, hinv i]

/-- Pointwise form of `comp_composeControl_eq`. -/
theorem apply_composeControl_eq {h : ι → Language.Hom α α} {g : Language.Hom α β}
    (hinv : ∀ i, comp g (h i) = g) (ctrl : List ι) (w : List α) :
    g (composeControl h ctrl w) = g w := by
  simpa only [comp_apply] using
    congrArg (fun f : Language.Hom α β => f w) (comp_composeControl_eq hinv ctrl)

/-- If `g` is a left inverse to `emb` and invariant under every table morphism `h i`, then `g`
recovers every message `m` after embedding by `emb` and applying any control sequence `ctrl`. -/
theorem apply_composeControl_of_leftInverse {h : ι → Language.Hom α α} {g : Language.Hom α β}
    {emb : Language.Hom β α} (hinv : ∀ i, comp g (h i) = g) (hl : comp g emb = id)
    (ctrl : List ι) (m : List β) :
    g (composeControl h ctrl (emb m)) = m := by
  rw [apply_composeControl_eq hinv ctrl (emb m)]
  simpa only [comp_apply, id_apply] using congrArg (fun f : Language.Hom β β => f m) hl

/-- Evaluation of a lifted homomorphism on a word. -/
@[simp] theorem lift_apply (f : α → List β) (w : List α) :
    Language.Hom.lift f w = w.flatMap f := rfl

/-- Canonical word embedding `List α → List (α ⊕ β)` tagging every letter with `Sum.inl`. -/
@[expose] def embedLeft : Language.Hom α (α ⊕ β) :=
  Language.Hom.lift (fun a => [Sum.inl a])

/-- Erasing projection `List (α ⊕ β) → List α` keeping `Sum.inl` letters and deleting `Sum.inr`
noise letters. -/
@[expose] def eraseRight : Language.Hom (α ⊕ β) α :=
  Language.Hom.lift (Sum.elim (fun a => [a]) (fun _ => []))

@[simp] theorem embedLeft_singleton (a : α) :
    (embedLeft : Language.Hom α (α ⊕ β)) [a] = [Sum.inl a] := by
  simp [embedLeft]

@[simp] theorem eraseRight_inl (a : α) :
    (eraseRight : Language.Hom (α ⊕ β) α) [Sum.inl a] = [a] := by
  simp [eraseRight]

@[simp] theorem eraseRight_inr (b : β) :
    (eraseRight : Language.Hom (α ⊕ β) α) [Sum.inr b] = [] := by
  simp [eraseRight]

/-- `eraseRight` is a left inverse to `embedLeft`. -/
@[simp] theorem eraseRight_comp_embedLeft :
    comp (eraseRight : Language.Hom (α ⊕ β) α) embedLeft = id := by
  rw [Language.Hom.ext_iff']
  intro w
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [comp_apply, Language.Hom.map_cons, Language.Hom.map_append,
      embedLeft_singleton, eraseRight_inl]
    simpa only [comp_apply, id_apply, List.singleton_append] using congrArg ([a] ++ ·) ih

end Algebra

section UniqueDecipherability

variable {α β : Type*}

private theorem exists_map_eq_of_forall_mem_range {c : α → List β} :
    ∀ {L : List (List β)}, (∀ x ∈ L, x ∈ Set.range c) → ∃ w : List α, w.map c = L
  | [], _ => ⟨[], rfl⟩
  | x :: L, h => by
    obtain ⟨a, rfl⟩ := h x List.mem_cons_self
    obtain ⟨w, hw⟩ := exists_map_eq_of_forall_mem_range fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact ⟨a :: w, by rw [List.map_cons, hw]⟩

private theorem flatMap_eq_flatten_map (c : α → List β) (w : List α) :
    w.flatMap c = (w.map c).flatten := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [List.flatMap_cons, List.map_cons, List.flatten_cons, ih]

/-- A lifted word morphism `Language.Hom.lift c` is injective on words if and only if `c` is
injective on letters and `Set.range c` is uniquely decodable
(`InformationTheory.IsUniquelyDecodable`). -/
theorem injective_lift_iff_injective_and_isUniquelyDecodable {c : α → List β} :
    Function.Injective (Language.Hom.lift c) ↔
      Function.Injective c ∧ InformationTheory.IsUniquelyDecodable (Set.range c) := by
  constructor
  · intro hinj
    refine ⟨fun a₁ a₂ h => ?_, fun L₁ L₂ hL₁ hL₂ hflat => ?_⟩
    · have hsingle : Language.Hom.lift c [a₁] = Language.Hom.lift c [a₂] := by
        simpa only [lift_apply, List.flatMap_cons, List.flatMap_nil, List.append_nil] using h
      exact List.singleton_injective (hinj hsingle)
    · obtain ⟨w₁, rfl⟩ := exists_map_eq_of_forall_mem_range hL₁
      obtain ⟨w₂, rfl⟩ := exists_map_eq_of_forall_mem_range hL₂
      have hw : Language.Hom.lift c w₁ = Language.Hom.lift c w₂ := by
        simpa only [lift_apply, flatMap_eq_flatten_map] using hflat
      rw [hinj hw]
  · rintro ⟨hc, hud⟩ w₁ w₂ h
    have hflat : (w₁.map c).flatten = (w₂.map c).flatten := by
      simpa only [lift_apply, flatMap_eq_flatten_map] using h
    have hmap := hud (w₁.map c) (w₂.map c)
      (fun x hx => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
        exact ⟨a, rfl⟩)
      (fun x hx => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
        exact ⟨a, rfl⟩)
      hflat
    exact (List.map_injective_iff.mpr hc) hmap

/-- Every injective nonempty prefix-free code lifts to an injective word morphism. -/
theorem injective_lift_of_isPrefixFree {c : α → List β}
    (hc : Function.Injective c) (hne : ∀ a, c a ≠ [])
    (hpf : InformationTheory.IsPrefixFree (Set.range c)) :
    Function.Injective (Language.Hom.lift c) :=
  injective_lift_iff_injective_and_isUniquelyDecodable.mpr
    ⟨hc, hpf.isUniquelyDecodable (by rintro ⟨a, ha⟩; exact hne a ha)⟩

end UniqueDecipherability

section PrefixDecoder

variable {α β : Type*} [DecidableEq β]

/-- Read one codeword of `c` from the front of `w`, searching letters in `syms` in order. -/
@[expose] def readPrefix? (c : α → List β) (syms : List α) (w : List β) : Option (α × List β) :=
  syms.findSome? fun a => if c a <+: w then some (a, w.drop (c a).length) else none

/-- Any successful `readPrefix?` consumes a codeword of some letter in `syms`. -/
theorem eq_append_of_readPrefix?_eq_some {c : α → List β} {syms : List α} {w rest : List β}
    {a : α} (h : readPrefix? c syms w = some (a, rest)) :
    a ∈ syms ∧ w = c a ++ rest := by
  obtain ⟨a', ha', hite⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at hite with hpre
  cases hite
  obtain ⟨t, ht⟩ := hpre
  have hdrop : w.drop (c a).length = t := by
    rw [← ht, List.drop_left]
  exact ⟨ha', by rw [hdrop, ht]⟩

/-- On a prefix-free code table `syms`, `readPrefix?` recovers the leading letter and remaining
suffix of any `c a ++ rest`. -/
theorem readPrefix?_append {c : α → List β} {syms : List α}
    (hpf : ∀ a ∈ syms, ∀ b ∈ syms, c a <+: c b → a = b)
    {a : α} (ha : a ∈ syms) (rest : List β) :
    readPrefix? c syms (c a ++ rest) = some (a, rest) := by
  cases h : readPrefix? c syms (c a ++ rest) with
  | none =>
    have hnone := List.findSome?_eq_none_iff.mp h a ha
    have hpre : c a <+: c a ++ rest := List.prefix_append _ _
    simp [hpre] at hnone
  | some p =>
    rcases p with ⟨b, rest'⟩
    obtain ⟨hb, heq⟩ := eq_append_of_readPrefix?_eq_some h
    have hab : a = b := by
      rcases List.append_eq_append_iff.mp heq with ⟨t, hca, _⟩ | ⟨t, hcb, _⟩
      · exact hpf a ha b hb ⟨t, hca.symm⟩
      · exact (hpf b hb a ha ⟨t, hcb.symm⟩).symm
    subst hab
    have hrest : rest = rest' := List.append_cancel_left heq
    rw [hrest]

/-- Executable greedy prefix-code decoder for a finite nonempty code table `syms`. -/
def decodePrefix? (c : α → List β) (syms : List α) (hc : ∀ a ∈ syms, c a ≠ [])
    (w : List β) : Option (List α) :=
  if w = [] then
    some []
  else
    match h : readPrefix? c syms w with
    | none => none
    | some (a, rest) =>
      have : rest.length < w.length := by
        obtain ⟨ha, hw⟩ := eq_append_of_readPrefix?_eq_some h
        have hpos : 0 < (c a).length := List.length_pos_iff.mpr (hc a ha)
        rw [hw, List.length_append]
        omega
      (decodePrefix? c syms hc rest).map (a :: ·)
termination_by w.length

/-- Unfolding equation for `decodePrefix?` on an arbitrary word. -/
theorem decodePrefix?_eq (c : α → List β) (syms : List α) (hc : ∀ a ∈ syms, c a ≠ [])
    (w : List β) :
    decodePrefix? c syms hc w =
      if w = [] then some []
      else match readPrefix? c syms w with
        | none => none
        | some (a, rest) => (decodePrefix? c syms hc rest).map (a :: ·) := by
  rw [decodePrefix?]
  split
  · simp_all
  · split <;> simp_all

/-- Unfolding equation for `decodePrefix?` on the empty word. -/
@[simp] theorem decodePrefix?_nil (c : α → List β) (syms : List α)
    (hc : ∀ a ∈ syms, c a ≠ []) :
    decodePrefix? c syms hc [] = some [] := by
  rw [decodePrefix?_eq]
  rfl

/-- Soundness of greedy prefix decoding: any returned message uses symbols from `syms` and encodes
back to `w`. -/
theorem lift_of_decodePrefix?_eq_some {c : α → List β} {syms : List α}
    (hc : ∀ a ∈ syms, c a ≠ []) {w : List β} {m : List α}
    (h : decodePrefix? c syms hc w = some m) :
    (∀ a ∈ m, a ∈ syms) ∧ Language.Hom.lift c m = w := by
  rw [decodePrefix?_eq] at h
  split_ifs at h with hw
  · cases h
    exact ⟨fun _ ha => absurd ha List.not_mem_nil, by simp [hw]⟩
  · cases hread : readPrefix? c syms w with
    | none => simp [hread] at h
    | some p =>
      rcases p with ⟨a, rest⟩
      simp only [hread] at h
      obtain ⟨m', hm', rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨ha, hweq⟩ := eq_append_of_readPrefix?_eq_some hread
      have _ : rest.length < w.length := by
        have hpos : 0 < (c a).length := List.length_pos_iff.mpr (hc a ha)
        rw [hweq, List.length_append]
        omega
      obtain ⟨hm'_mem, hm'_lift⟩ := lift_of_decodePrefix?_eq_some hc hm'
      refine ⟨List.forall_mem_cons.mpr ⟨ha, hm'_mem⟩, ?_⟩
      rw [lift_apply, List.flatMap_cons, ← lift_apply, hm'_lift, ← hweq]
termination_by w.length

/-- Completeness of greedy prefix decoding on a finite prefix-free code table: `decodePrefix?`
inverts `Language.Hom.lift c` on every word over `syms`. -/
theorem decodePrefix?_lift {c : α → List β} {syms : List α}
    (hc : ∀ a ∈ syms, c a ≠ [])
    (hpf : ∀ a ∈ syms, ∀ b ∈ syms, c a <+: c b → a = b)
    {m : List α} (hm : ∀ a ∈ m, a ∈ syms) :
    decodePrefix? c syms hc (Language.Hom.lift c m) = some m := by
  induction m with
  | nil => simp
  | cons a m ih =>
    have ha : a ∈ syms := hm a List.mem_cons_self
    have hm' : ∀ x ∈ m, x ∈ syms := fun x hx => hm x (List.mem_cons_of_mem a hx)
    have hlift : Language.Hom.lift c (a :: m) = c a ++ Language.Hom.lift c m := by
      simp [lift_apply, List.flatMap_cons]
    have hne : c a ++ Language.Hom.lift c m ≠ [] := fun h =>
      hc a ha (List.append_eq_nil_iff.mp h).1
    rw [hlift, decodePrefix?_eq]
    simp only [hne, ↓reduceIte, readPrefix?_append hpf ha (Language.Hom.lift c m), ih hm',
      Option.map_some]

/-- Exact specification of `decodePrefix?` on a finite prefix-free code table. -/
theorem decodePrefix?_eq_some_iff {c : α → List β} {syms : List α}
    (hc : ∀ a ∈ syms, c a ≠ [])
    (hpf : ∀ a ∈ syms, ∀ b ∈ syms, c a <+: c b → a = b)
    {w : List β} {m : List α} :
    decodePrefix? c syms hc w = some m ↔ (∀ a ∈ m, a ∈ syms) ∧ Language.Hom.lift c m = w :=
  ⟨lift_of_decodePrefix?_eq_some hc, fun ⟨hm, hw⟩ => hw ▸ decodePrefix?_lift hc hpf hm⟩

/-! ### Boundary witness: injective letter map whose lifted morphism is not injective -/

private example :
    let c : Fin 3 → List Bool := fun i =>
      match i.val with
      | 0 => [false]
      | 1 => [true]
      | _ => [false, true]
    Function.Injective c ∧ ¬ Function.Injective (Language.Hom.lift c) := by
  intro c
  refine ⟨?_, fun hinj => ?_⟩
  · intro ⟨i, hi⟩ ⟨j, hj⟩ h
    have : i = j := by
      rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;> simp [c] at h <;> omega
    exact Fin.ext this
  · have heq : Language.Hom.lift c [0, 1] = Language.Hom.lift c [2] := by rfl
    have hlist : ([0, 1] : List (Fin 3)) = [2] := hinj heq
    exact absurd hlist (by decide)

end PrefixDecoder

end Cslib.Crypto.LanguageTheoretic.Morphism
