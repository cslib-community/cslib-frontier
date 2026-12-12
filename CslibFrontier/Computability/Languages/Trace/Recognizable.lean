/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.StarFree
public import CslibFrontier.Computability.Languages.Trace.FoataNormalForm
public import CslibFrontier.Computability.Languages.Trace.LexNormalForm
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

import CslibFrontier.Computability.Languages.RegularLanguage

/-!
# Recognizable trace languages, closure properties, and normal-form regularity

A trace language `T : Set (Trace I)` is **recognizable** (`Trace.IsRecognizable I T`) if it is the
preimage of a subset of a finite monoid under a monoid homomorphism from `Trace I`
(Diekert and Métivier, *Handbook of Formal Languages*, Vol. 3, Ch. 8 [DiekertMetivier1997]).

This module establishes the core algebraic and language-theoretic results for recognizable trace
languages on top of `Trace I`, `Trace.FoataNormalForm`, and `Trace.IsLexNormalForm`:

* **Syntactic characterization:** `T` is recognizable if and only if its word linearization
  `Trace.wordLanguage I T = Trace.ofList I ⁻¹' T` is a regular word language
  (`Trace.isRecognizable_iff_isRegular_wordLanguage`), over an arbitrary universe `α : Type u`.
* **Boolean and product closure:** recognizable trace languages are closed under Boolean
  operations, finite subsets (over any alphabet), and trace concatenation `T₁ * T₂` over finite
  alphabets (`Trace.IsRecognizable.mul`), proved via Levi's lemma (`Trace.mul_eq_mul_iff`)
  [CoriPerrin1985; DiekertMetivier1997]. An explicit infinite-alphabet counterexample
  (`Trace.exists_not_isRecognizable_mul_infinite`) shows that `[Finite α]` is necessary.
* **Normal-form languages:** over a finite alphabet, both the lexicographic normal-form language
  (`Trace.isStarFree_lexNFLanguage`, `Trace.isRegular_lexNFLanguage`) and the Cartier–Foata step
  language (`Trace.isStarFree_foataNFLanguage`, `Trace.isRegular_foataNFLanguage`) are star-free
  (hence regular), and every recognizable trace language has regular lexicographic and
  Cartier–Foata normal-form languages (`Trace.IsRecognizable.isRegular_lexLanguage`,
  `Trace.IsRecognizable.isRegular_foataLanguage`).
* **Cyclic star dichotomy:** over an arbitrary (possibly infinite) alphabet, the cyclic trace
  language `Set.range (t ^ ·)` is recognizable if and only if `t = 1` or the dependence graph `Iᶜ`
  induced on `t.alphabet` is connected (`Trace.isRecognizable_powers_iff`) [Metivier1988;
  DiekertMetivier1997]. In particular, when `I.Adj a b`,
  `Set.range ((Trace.of I a * Trace.of I b) ^ ·)` is not recognizable
  (`Trace.not_isRecognizable_powers_of_adj`).

## Main definitions

* `Cslib.Language.Trace.wordLanguage`, `Trace.traceClosure`, `Trace.IsTraceClosed`: word
  linearization, trace closure, and trace-closed word languages.
* `Cslib.Language.Trace.IsRecognizable`: recognizability of a trace language by a finite monoid.
* `Cslib.Language.Trace.foataNFLanguage`, `Trace.foataLanguage`: Cartier–Foata normal-form step
  languages over `Trace.Step I`.
* `Cslib.Language.Trace.lexNFLanguage`, `Trace.lexLanguage`: lexicographic normal-form word
  languages.
* `Cslib.Language.Trace.IsConnectedTrace`: connectedness of the dependence graph on a trace's
  alphabet.

## Main results

* `Cslib.Language.Trace.isRecognizable_iff_isRegular_wordLanguage`: recognizable trace languages
  correspond to regular trace-closed word languages [DiekertMetivier1997].
* `Cslib.Language.Trace.IsRecognizable.mul`: closure of recognizable trace languages under
  concatenation over finite alphabets via Levi's lemma [CoriPerrin1985; DiekertMetivier1997].
* `Cslib.Language.Trace.exists_not_isRecognizable_mul_infinite`: concatenation of recognizable
  trace languages can fail to be recognizable over infinite alphabets.
* `Cslib.Language.Trace.isStarFree_lexNFLanguage`, `Trace.isStarFree_foataNFLanguage`,
  `Trace.isRegular_foataNFLanguage`, `Trace.IsRecognizable.isRegular_lexLanguage`,
  `Trace.IsRecognizable.isRegular_foataLanguage`: star-freeness and regularity of normal-form
  languages [DiekertMetivier1997].
* `Cslib.Language.Trace.IsConnectedTrace.isRecognizable_powers`,
  `Trace.isRecognizable_powers_iff`, `Trace.not_isRecognizable_powers_of_adj`: Métivier's
  connectedness characterization of recognizable cyclic trace languages [Metivier1988;
  DiekertMetivier1997].

## References

* [R. Cori and D. Perrin, *Automates et commutations partielles*][CoriPerrin1985]
* [V. Diekert and Y. Métivier, *Partial Commutation and Traces*][DiekertMetivier1997]
* [Y. Métivier, *On Recognizable Subsets of Free Partially Commutative Monoids*][Metivier1988]
-/

public section

namespace Cslib.Language.Trace

open scoped Pointwise Computability

universe u

variable {α : Type u}

/-! ### Word linearizations, trace closure, and recognizability -/

/-- The word language of all linearizations of traces in `T`. -/
@[expose] def wordLanguage (I : SimpleGraph α) (T : Set (Trace I)) : _root_.Language α :=
  Trace.ofList I ⁻¹' T

/-- The trace closure of a word language `L`: all words trace-equivalent to some word in `L`. -/
@[expose] def traceClosure (I : SimpleGraph α) (L : _root_.Language α) : _root_.Language α :=
  {w | ∃ u ∈ L, Trace.ofList I u = Trace.ofList I w}

/-- A word language is trace-closed if membership is invariant under trace equivalence. -/
@[expose] def IsTraceClosed (I : SimpleGraph α) (L : _root_.Language α) : Prop :=
  ∀ u v, Trace.ofList I u = Trace.ofList I v → u ∈ L → v ∈ L

theorem traceClosure_eq_wordLanguage_image (I : SimpleGraph α) (L : _root_.Language α) :
    traceClosure I L = wordLanguage I (Trace.ofList I '' L) := by
  ext w
  rfl

theorem isTraceClosed_wordLanguage (I : SimpleGraph α) (T : Set (Trace I)) :
    IsTraceClosed I (wordLanguage I T) := by
  intro u v huv hu
  change Trace.ofList I v ∈ T
  rw [← huv]
  exact hu

theorem isTraceClosed_iff_traceClosure_eq (I : SimpleGraph α) (L : _root_.Language α) :
    IsTraceClosed I L ↔ traceClosure I L = L := by
  constructor
  · intro h
    ext w
    exact ⟨fun ⟨u, hu, huv⟩ => h u w huv hu, fun hw => ⟨w, hw, rfl⟩⟩
  · intro h u v huv hu
    rw [← h]
    exact ⟨u, hu, huv⟩

/-- A trace language `T` is recognizable if it is the preimage of a subset of a finite monoid under
a monoid homomorphism out of `Trace I` [DiekertMetivier1997]. -/
@[expose] def IsRecognizable (I : SimpleGraph α) (T : Set (Trace I)) : Prop :=
  ∃ (M : Type) (_ : Monoid M) (_ : Finite M) (h : Trace I →* M) (P : Set M), h ⁻¹' P = T

/-- Transfer recognizability by a finite monoid in universe `u` down to `Type 0`. -/
private theorem isRecognizable_of_finite_monoid {I : SimpleGraph α} {T : Set (Trace I)}
    {M : Type u} [Monoid M] [Finite M] (f : Trace I →* M) (P : Set M) (hP : f ⁻¹' P = T) :
    IsRecognizable I T := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin M
  let mInst : Monoid (Fin n) := e.symm.monoid
  let g : @MonoidHom (Trace I) (Fin n) _ mInst.toMulOneClass.toMulOne :=
    { toFun := fun t => e (f t)
      map_one' := by
        change e (f 1) = e 1
        rw [map_one]
      map_mul' := fun x y => by
        change e (f (x * y)) = e (e.symm (e (f x)) * e.symm (e (f y)))
        rw [map_mul, e.symm_apply_apply, e.symm_apply_apply] }
  refine ⟨Fin n, mInst, inferInstance, g, e '' P, ?_⟩
  ext t
  simpa only [Set.mem_preimage, MonoidHom.coe_mk, OneHom.coe_mk, g,
    e.injective.mem_set_image] using Set.ext_iff.mp hP t

/-- A trace language is recognizable if and only if its word linearization is regular
[DiekertMetivier1997]. -/
theorem isRecognizable_iff_isRegular_wordLanguage (I : SimpleGraph α) (T : Set (Trace I)) :
    IsRecognizable I T ↔ (wordLanguage I T).IsRegular := by
  classical
  constructor
  · rintro ⟨M, _, _, f, P, rfl⟩
    let d : DFA α M := ⟨fun m a => m * f (Trace.of I a), 1, P⟩
    have heval : ∀ (m : M) (w : List α), d.evalFrom m w = m * f (Trace.ofList I w) := fun m w => by
      induction w generalizing m with
      | nil => simp only [DFA.evalFrom_nil, ofList_nil, map_one, mul_one]
      | cons a w ih => rw [DFA.evalFrom_cons, ih, ofList_cons, map_mul, mul_assoc]
    refine ⟨M, Fintype.ofFinite M, d, ?_⟩
    ext w
    simp only [DFA.mem_accepts, DFA.eval, heval, one_mul, d]
    rfl
  · rintro ⟨State, hfin, d, hd⟩
    let c : Con (Trace I) := {
      r := fun t₁ t₂ => ∀ x y : Trace I, x * t₁ * y ∈ T ↔ x * t₂ * y ∈ T
      iseqv := ⟨fun _ _ _ => Iff.rfl, fun h x y => (h x y).symm,
        fun h₁ h₂ x y => (h₁ x y).trans (h₂ x y)⟩
      mul' := fun {x₁ x₂ y₁ y₂} h₁ h₂ x y =>
        calc
          x * (x₁ * y₁) * y ∈ T ↔ x * x₁ * (y₁ * y) ∈ T := by simp only [mul_assoc]
          _ ↔ x * x₂ * (y₁ * y) ∈ T := h₁ x (y₁ * y)
          _ ↔ x * x₂ * y₁ * y ∈ T := by simp only [mul_assoc]
          _ ↔ x * x₂ * y₂ * y ∈ T := h₂ (x * x₂) y
          _ ↔ x * (x₂ * y₂) * y ∈ T := by simp only [mul_assoc]
    }
    let tr (w : List α) : State → State := fun s => d.evalFrom s w
    have htr_con : ∀ {u v : List α}, tr u = tr v → c (Trace.ofList I u) (Trace.ofList I v) := by
      intro u v huv x y
      obtain ⟨p, rfl⟩ := ofList_surjective I x
      obtain ⟨q, rfl⟩ := ofList_surjective I y
      have hmem : ∀ w : List α,
          Trace.ofList I p * Trace.ofList I w * Trace.ofList I q ∈ T ↔
            d.evalFrom (tr w (d.evalFrom d.start p)) q ∈ d.accept := fun w => by
        have h : p ++ w ++ q ∈ d.accepts ↔ Trace.ofList I (p ++ w ++ q) ∈ T := Set.ext_iff.mp hd _
        rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append, DFA.evalFrom_of_append,
          ofList_append, ofList_append] at h
        exact h.symm
      rw [hmem u, hmem v, huv]
    let f : Set.range tr → c.Quotient := fun p => c.mk' (Trace.ofList I (Classical.choose p.prop))
    have hsurj : Function.Surjective f := fun q => by
      obtain ⟨t, rfl⟩ := Quotient.exists_rep q
      obtain ⟨w, rfl⟩ := ofList_surjective I t
      have hw : tr w ∈ Set.range tr := ⟨w, rfl⟩
      exact ⟨⟨tr w, hw⟩, Quotient.sound (htr_con (Classical.choose_spec hw))⟩
    have : Finite c.Quotient := Finite.of_surjective f hsurj
    refine isRecognizable_of_finite_monoid c.mk' (c.mk' '' T) ?_
    ext t
    constructor
    · rintro ⟨t', ht', heq⟩
      have h := (Con.eq c).mp heq 1 1
      simp only [one_mul, mul_one] at h
      exact h.mp ht'
    · exact fun ht => ⟨t, ht, rfl⟩

/-! ### Boolean and finite closure properties -/

theorem IsRecognizable.empty (I : SimpleGraph α) : IsRecognizable I ∅ := by
  rw [isRecognizable_iff_isRegular_wordLanguage]
  exact Cslib.Language.IsRegular.zero

theorem IsRecognizable.univ (I : SimpleGraph α) : IsRecognizable I Set.univ := by
  rw [isRecognizable_iff_isRegular_wordLanguage]
  exact Cslib.Language.IsRegular.top

theorem IsRecognizable.compl {I : SimpleGraph α} {T : Set (Trace I)}
    (h : IsRecognizable I T) : IsRecognizable I Tᶜ := by
  rw [isRecognizable_iff_isRegular_wordLanguage] at h ⊢
  exact Cslib.Language.IsRegular.compl h

theorem IsRecognizable.union {I : SimpleGraph α} {T₁ T₂ : Set (Trace I)}
    (h₁ : IsRecognizable I T₁) (h₂ : IsRecognizable I T₂) : IsRecognizable I (T₁ ∪ T₂) := by
  rw [isRecognizable_iff_isRegular_wordLanguage] at h₁ h₂ ⊢
  exact Cslib.Language.IsRegular.add h₁ h₂

theorem IsRecognizable.inter {I : SimpleGraph α} {T₁ T₂ : Set (Trace I)}
    (h₁ : IsRecognizable I T₁) (h₂ : IsRecognizable I T₂) : IsRecognizable I (T₁ ∩ T₂) := by
  rw [isRecognizable_iff_isRegular_wordLanguage] at h₁ h₂ ⊢
  exact Cslib.Language.IsRegular.inf h₁ h₂

theorem IsRecognizable.singleton (I : SimpleGraph α) (t : Trace I) : IsRecognizable I {t} := by
  rw [isRecognizable_iff_isRegular_wordLanguage]
  exact Cslib.Language.IsRegular.of_finite (finite_fiber_ofList I t)

theorem IsRecognizable.of_finite {I : SimpleGraph α} {T : Set (Trace I)} (h : T.Finite) :
    IsRecognizable I T := by
  induction T, h using Set.Finite.induction_on with
  | empty => exact IsRecognizable.empty I
  | @insert t s _ _ ih =>
    rw [Set.insert_eq]
    exact (IsRecognizable.singleton I t).union ih

/-! ### Concatenation closure via Levi's lemma -/

private def splitProfile {I : SimpleGraph α} {M₁ M₂ : Type} [Monoid M₁] [Monoid M₂]
    (h₁ : Trace I →* M₁) (h₂ : Trace I →* M₂) (t : Trace I) :
    Set (M₁ × Set α × M₂ × Set α) :=
  {p | ∃ x y : Trace I, x * y = t ∧ p = (h₁ x, x.alphabet, h₂ y, y.alphabet)}

private def profMul (I : SimpleGraph α) {M₁ M₂ : Type} [Monoid M₁] [Monoid M₂]
    (S₁ S₂ : Set (M₁ × Set α × M₂ × Set α)) : Set (M₁ × Set α × M₂ × Set α) :=
  {p | ∃ u₁ U s₂ S r₁ R v₂ V,
    (u₁, U, s₂, S) ∈ S₁ ∧ (r₁, R, v₂, V) ∈ S₂ ∧
    (∀ a ∈ R, ∀ b ∈ S, I.Adj a b) ∧
    p = (u₁ * r₁, U ∪ R, s₂ * v₂, S ∪ V)}

private theorem splitProfile_mul {I : SimpleGraph α} {M₁ M₂ : Type} [Monoid M₁] [Monoid M₂]
    (h₁ : Trace I →* M₁) (h₂ : Trace I →* M₂) (t₁ t₂ : Trace I) :
    splitProfile h₁ h₂ (t₁ * t₂) = profMul I (splitProfile h₁ h₂ t₁) (splitProfile h₁ h₂ t₂) := by
  ext p
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    obtain ⟨u, r, s, v, rfl, rfl, ht₁, ht₂, hrs⟩ := mul_eq_mul_iff.mp hxy
    exact ⟨h₁ u, u.alphabet, h₂ s, s.alphabet, h₁ r, r.alphabet, h₂ v, v.alphabet,
      ⟨u, s, ht₁.symm, rfl⟩, ⟨r, v, ht₂.symm, rfl⟩, hrs, by simp only [map_mul, alphabet_mul]⟩
  · rintro ⟨u₁, U, s₂, S, r₁, R, v₂, V, ⟨u, s, ht₁, hp₁⟩, ⟨r, v, ht₂, hp₂⟩, hRS, rfl⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ : u₁ = h₁ u ∧ U = u.alphabet ∧ s₂ = h₂ s ∧ S = s.alphabet := by
      simpa only [Prod.mk.injEq] using hp₁
    obtain ⟨rfl, rfl, rfl, rfl⟩ : r₁ = h₁ r ∧ R = r.alphabet ∧ v₂ = h₂ v ∧ V = v.alphabet := by
      simpa only [Prod.mk.injEq] using hp₂
    refine ⟨u * r, s * v, ?_, by simp only [map_mul, alphabet_mul]⟩
    calc
      u * r * (s * v) = u * (r * s) * v := by simp only [mul_assoc]
      _ = u * (s * r) * v := by rw [(Indep.commute hRS).eq]
      _ = (u * s) * (r * v) := by simp only [mul_assoc]
      _ = t₁ * t₂ := by rw [ht₁, ht₂]

/-- **Fliess / Cori–Perrin product closure theorem** [CoriPerrin1985; DiekertMetivier1997]:
over a finite alphabet, the concatenation `T₁ * T₂` of two recognizable trace languages is
recognizable. -/
theorem IsRecognizable.mul [Finite α] {I : SimpleGraph α} {T₁ T₂ : Set (Trace I)}
    (h₁ : IsRecognizable I T₁) (h₂ : IsRecognizable I T₂) : IsRecognizable I (T₁ * T₂) := by
  obtain ⟨M₁, _, _, f₁, P₁, rfl⟩ := h₁
  obtain ⟨M₂, _, _, f₂, P₂, rfl⟩ := h₂
  let c : Con (Trace I) := {
    r := fun t₁ t₂ => splitProfile f₁ f₂ t₁ = splitProfile f₁ f₂ t₂
    iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
    mul' := fun h1 h2 => by rw [splitProfile_mul, splitProfile_mul, h1, h2]
  }
  let liftProf : c.Quotient → Set (M₁ × Set α × M₂ × Set α) :=
    Quotient.lift (splitProfile f₁ f₂) fun _ _ (h : c _ _) => h
  have hinj : Function.Injective liftProf := by
    intro a b hab
    obtain ⟨x, rfl⟩ := Quotient.exists_rep a
    obtain ⟨y, rfl⟩ := Quotient.exists_rep b
    exact Quotient.sound hab
  have : Finite c.Quotient := Finite.of_injective liftProf hinj
  let Q : Set c.Quotient := {q | ∃ m₁ A₁ m₂ A₂,
    (m₁, A₁, m₂, A₂) ∈ liftProf q ∧ m₁ ∈ P₁ ∧ m₂ ∈ P₂}
  refine isRecognizable_of_finite_monoid c.mk' Q ?_
  ext t
  change (∃ m₁ A₁ m₂ A₂, (m₁, A₁, m₂, A₂) ∈ splitProfile f₁ f₂ t ∧ m₁ ∈ P₁ ∧ m₂ ∈ P₂) ↔
    t ∈ (f₁ ⁻¹' P₁) * (f₂ ⁻¹' P₂)
  constructor
  · rintro ⟨m₁, A₁, m₂, A₂, ⟨x, y, hxy, hp⟩, hm₁, hm₂⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ :
        m₁ = f₁ x ∧ A₁ = x.alphabet ∧ m₂ = f₂ y ∧ A₂ = y.alphabet := by
      simpa only [Prod.mk.injEq] using hp
    exact hxy ▸ Set.mul_mem_mul hm₁ hm₂
  · intro ht
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp ht
    exact ⟨f₁ x, x.alphabet, f₂ y, y.alphabet, ⟨x, y, rfl, rfl⟩, hx, hy⟩

private theorem isRecognizable_single_letter_pred (I : SimpleGraph α) (p : α → Bool) :
    IsRecognizable I {t | ∃ a, p a = true ∧ t = Trace.of I a} := by
  rw [isRecognizable_iff_isRegular_wordLanguage]
  let h : _root_.Language.Hom α Bool := _root_.Language.Hom.lift fun a => [p a]
  have hsingle : ∀ {w : List α} {a : α}, Trace.ofList I w = Trace.of I a ↔ w = [a] := fun {w a} =>
    ⟨fun hw => List.perm_singleton.mp (perm_of_ofList_eq (hw.trans (ofList_singleton a).symm)),
      fun hw => hw ▸ ofList_singleton a⟩
  have heq : wordLanguage I {t | ∃ a, p a = true ∧ t = Trace.of I a} =
      ({[true]} : _root_.Language Bool).preimage h := by
    ext w
    change (∃ a, p a = true ∧ Trace.ofList I w = Trace.of I a) ↔
      w.flatMap (fun a => [p a]) = [true]
    simp only [hsingle]
    cases w with
    | nil => simp
    | cons a w =>
      cases w <;> simp
  rw [heq]
  exact Cslib.Language.IsRegular.preimage h (Cslib.Language.IsRegular.singleton [true])

/-- Finiteness of the alphabet is essential in `IsRecognizable.mul`: over `ℕ ⊕ ℕ` where `inl n`
and `inr m` commute whenever `n ≠ m`, the singleton-letter sets `T₁ = {inl n}` and
`T₂ = {inr m}` are both recognizable, yet `T₁ * T₂` is not recognizable. -/
theorem exists_not_isRecognizable_mul_infinite :
    ∃ (I : SimpleGraph (ℕ ⊕ ℕ)) (T₁ T₂ : Set (Trace I)),
      IsRecognizable I T₁ ∧ IsRecognizable I T₂ ∧ ¬ IsRecognizable I (T₁ * T₂) := by
  let I : SimpleGraph (ℕ ⊕ ℕ) :=
    SimpleGraph.fromRel fun a b =>
      (∃ n m, a = .inl n ∧ b = .inr m ∧ n ≠ m) ∨ (∃ n m, a = .inr m ∧ b = .inl n ∧ n ≠ m)
  let T₁ : Set (Trace I) := {t | ∃ n, t = Trace.of I (.inl n)}
  let T₂ : Set (Trace I) := {t | ∃ m, t = Trace.of I (.inr m)}
  have hT₁ : IsRecognizable I T₁ := by
    have heq : T₁ = {t | ∃ a, Sum.isLeft a = true ∧ t = Trace.of I a} := by
      ext t
      constructor
      · rintro ⟨n, rfl⟩; exact ⟨.inl n, rfl, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        cases a with
        | inl n => exact ⟨n, rfl⟩
        | inr _ => cases ha
    rw [heq]
    exact isRecognizable_single_letter_pred I Sum.isLeft
  have hT₂ : IsRecognizable I T₂ := by
    have heq : T₂ = {t | ∃ a, Sum.isRight a = true ∧ t = Trace.of I a} := by
      ext t
      constructor
      · rintro ⟨m, rfl⟩; exact ⟨.inr m, rfl, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        cases a with
        | inl _ => cases ha
        | inr m => exact ⟨m, rfl⟩
    rw [heq]
    exact isRecognizable_single_letter_pred I Sum.isRight
  refine ⟨I, T₁, T₂, hT₁, hT₂, ?_⟩
  rintro ⟨M, _, hfin, f, P, hfP⟩
  obtain ⟨m, n, hne, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => f (Trace.of I (.inr k)))
  have hmem_mn : Trace.of I (.inr m) * Trace.of I (.inl n) ∈ T₁ * T₂ := by
    have hadj : I.Adj (.inl n) (.inr m) := by simp [I, Ne.symm hne]
    rw [← (commute_of I hadj).eq]
    exact Set.mul_mem_mul ⟨n, rfl⟩ ⟨m, rfl⟩
  have hmem_nn : Trace.of I (.inr n) * Trace.of I (.inl n) ∈ T₁ * T₂ := by
    rw [← hfP] at hmem_mn ⊢
    change f (Trace.of I (.inr n) * Trace.of I (.inl n)) ∈ P
    rw [map_mul, ← heq, ← map_mul]
    exact hmem_mn
  obtain ⟨x, ⟨k, rfl⟩, y, ⟨l, rfl⟩, hkl⟩ := Set.mem_mul.mp hmem_nn
  have hlist : Trace.ofList I [.inr n, .inl n] = Trace.ofList I [.inl k, .inr l] := by
    simpa only [ofList_cons, ofList_nil, mul_one] using hkl.symm
  have hperm := perm_of_ofList_eq hlist
  have hkn : k = n := by
    have hm : (Sum.inl k : ℕ ⊕ ℕ) ∈ [.inr n, .inl n] := hperm.symm.mem_iff.mp List.mem_cons_self
    simpa using hm
  have hln : l = n := by
    have hm : (Sum.inr l : ℕ ⊕ ℕ) ∈ [.inr n, .inl n] :=
      hperm.symm.mem_iff.mp (List.mem_cons_of_mem _ List.mem_cons_self)
    simpa using hm
  rw [hkn, hln] at hlist
  have hnot_adj : ¬ I.Adj (.inr n) (.inl n) := by simp [I]
  have hp := ofList_eq_iff_filter_pair.mp hlist (.inr n) (.inl n) hnot_adj
  simp at hp

/-! ### Regularity of Cartier–Foata and lexicographic normal-form languages -/

/-- The language of all Cartier–Foata normal forms over the step alphabet `Trace.Step I`. -/
@[expose] def foataNFLanguage (I : SimpleGraph α) : _root_.Language (Step I) :=
  {steps | IsFoataNormalForm steps}

/-- The language of Cartier–Foata normal forms representing traces in `T`. -/
@[expose] def foataLanguage (I : SimpleGraph α) (T : Set (Trace I)) : _root_.Language (Step I) :=
  {steps | IsFoataNormalForm steps ∧ (steps.map Step.toTrace).prod ∈ T}

/-- Membership in `foataLanguage I T` characterizes the canonical Cartier–Foata normal forms
(`Trace.foataNormalForm`) of traces in `T`. -/
theorem mem_foataLanguage_iff_exists {I : SimpleGraph α} {T : Set (Trace I)}
    {steps : List (Step I)} :
    steps ∈ foataLanguage I T ↔ ∃ t ∈ T, t.foataNormalForm.steps = steps := by
  constructor
  · rintro ⟨hfoata, hmem⟩
    refine ⟨(steps.map Step.toTrace).prod, hmem, ?_⟩
    simpa only [FoataNormalForm.toTrace_mk] using
      congrArg FoataNormalForm.steps (foataNormalForm_toTrace ⟨steps, hfoata⟩)
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t.foataNormalForm.isFoata, by
      simpa only [← FoataNormalForm.toTrace_eq, toTrace_foataNormalForm] using ht⟩

/-- The language of all lexicographic normal-form words over `(α, I)`. -/
@[expose] def lexNFLanguage (I : SimpleGraph α) [LinearOrder α] : _root_.Language α :=
  {w | IsLexNormalForm I w}

/-- The language of lexicographic normal-form words representing traces in `T`. -/
@[expose] def lexLanguage (I : SimpleGraph α) [LinearOrder α] (T : Set (Trace I)) :
    _root_.Language α :=
  {w | IsLexNormalForm I w ∧ Trace.ofList I w ∈ T}

/-- Membership in `lexLanguage I T` characterizes the canonical lexicographic normal forms
(`Trace.lexNormalForm`) of traces in `T`. -/
theorem mem_lexLanguage_iff_exists {I : SimpleGraph α} [LinearOrder α] {T : Set (Trace I)}
    {w : List α} :
    w ∈ lexLanguage I T ↔ ∃ t ∈ T, lexNormalForm I t = w := by
  constructor
  · rintro ⟨hlex, hmem⟩
    exact ⟨Trace.ofList I w, hmem, lexNormalForm_ofList_of_isLexNormalForm hlex⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨isLexNormalForm_lexNormalForm I t, by simpa only [ofList_lexNormalForm] using ht⟩

private theorem mem_top_mul_mul_top {β : Type u} {L : _root_.Language β} {w : List β} :
    w ∈ (⊤ : _root_.Language β) * L * (⊤ : _root_.Language β) ↔
      ∃ p y q, y ∈ L ∧ w = p ++ y ++ q := by
  simp only [_root_.Language.mem_mul]
  constructor
  · rintro ⟨_, ⟨p, _, y, hy, rfl⟩, q, _, rfl⟩
    exact ⟨p, y, q, hy, rfl⟩
  · rintro ⟨p, y, q, hy, rfl⟩
    exact ⟨p ++ y, ⟨p, trivial, y, hy, rfl⟩, q, trivial, rfl⟩

/-- Over a finite linearly ordered alphabet, `lexNFLanguage I` is star-free
[DiekertMetivier1997]. -/
theorem isStarFree_lexNFLanguage [Finite α] [LinearOrder α] (I : SimpleGraph α) :
    Cslib.Language.IsStarFree (lexNFLanguage I) := by
  classical
  let indLang (a : α) : _root_.Language α := {y | ∀ c ∈ y, I.Adj a c}
  let badLang (p : {p : α × α // p.1 < p.2 ∧ I.Adj p.1 p.2}) : _root_.Language α :=
    (⊤ : _root_.Language α) *
      (({[p.val.2]} : _root_.Language α) * indLang p.val.1 * ({[p.val.1]} : _root_.Language α)) *
      (⊤ : _root_.Language α)
  have hchar : lexNFLanguage I = (⨆ p, badLang p)ᶜ := by
    ext w
    change IsLexNormalForm I w ↔ ¬ w ∈ ⨆ p, badLang p
    rw [_root_.Language.mem_iSup]
    unfold IsLexNormalForm
    constructor
    · rintro hlex ⟨⟨⟨a, b⟩, hab, hadj⟩, hmem⟩
      obtain ⟨p, mid, q, hmid, rfl⟩ := mem_top_mul_mul_top.mp hmem
      rcases _root_.Language.mem_mul.mp hmid with ⟨w₁, hw₁, la, hla, rfl⟩
      rcases _root_.Language.mem_mul.mp hw₁ with ⟨lb, hlb, y, hy, rfl⟩
      have hla' : la = [a] := hla
      have hlb' : lb = [b] := hlb
      subst hla'
      subst hlb'
      exact hlex p y q a b (by simp only [List.append_assoc, List.cons_append, List.nil_append])
        hab hadj hy
    · intro hnot p y q a b hw hab hadj hy
      apply hnot
      refine ⟨⟨(a, b), hab, hadj⟩, mem_top_mul_mul_top.mpr ⟨p, b :: y ++ [a], q, ?_, ?_⟩⟩
      · exact ⟨[b] ++ y, ⟨[b], rfl, y, hy, rfl⟩, [a], rfl, rfl⟩
      · simpa only [List.append_assoc, List.cons_append, List.nil_append] using hw
  rw [hchar]
  apply Cslib.Language.IsStarFree.compl
  apply Cslib.Language.IsStarFree.iSup
  intro ⟨⟨a, b⟩, _, _⟩
  have hind : Cslib.Language.IsStarFree (indLang a) := by
    let hitLang (c : {c : α // ¬ I.Adj a c}) : _root_.Language α :=
      (⊤ : _root_.Language α) * ({[c.val]} : _root_.Language α) * (⊤ : _root_.Language α)
    have hset : indLang a = (⨆ c, hitLang c)ᶜ := by
      ext y
      change (∀ c ∈ y, I.Adj a c) ↔ ¬ y ∈ ⨆ c, hitLang c
      rw [_root_.Language.mem_iSup]
      constructor
      · rintro hy ⟨⟨c, hc⟩, hmem⟩
        obtain ⟨p, lc, q, hlc, rfl⟩ := mem_top_mul_mul_top.mp hmem
        have hlc' : lc = [c] := hlc
        subst hlc'
        exact hc (hy c (by simp only [List.mem_append, List.mem_cons, or_true, true_or]))
      · intro hnot c hc
        by_contra hdep
        obtain ⟨p, q, rfl⟩ := List.append_of_mem hc
        exact hnot ⟨⟨c, hdep⟩, mem_top_mul_mul_top.mpr ⟨p, [c], q, rfl, by simp⟩⟩
    rw [hset]
    exact Cslib.Language.IsStarFree.compl <| Cslib.Language.IsStarFree.iSup fun c =>
      ((Cslib.Language.IsStarFree.top).mul (Cslib.Language.IsStarFree.char c.val)).mul
        Cslib.Language.IsStarFree.top
  exact ((Cslib.Language.IsStarFree.top).mul
    (((Cslib.Language.IsStarFree.char b).mul hind).mul (Cslib.Language.IsStarFree.char a))).mul
      Cslib.Language.IsStarFree.top

/-- Over a finite linearly ordered alphabet, `lexNFLanguage I` is regular. -/
theorem isRegular_lexNFLanguage [Finite α] [LinearOrder α] (I : SimpleGraph α) :
    (lexNFLanguage I).IsRegular :=
  (isStarFree_lexNFLanguage I).isRegular

/-- If a trace language `T` over a finite linearly ordered alphabet is recognizable, its language
of lexicographic normal forms is regular [DiekertMetivier1997]. -/
theorem IsRecognizable.isRegular_lexLanguage [Finite α] [LinearOrder α] {I : SimpleGraph α}
    {T : Set (Trace I)} (h : IsRecognizable I T) : (lexLanguage I T).IsRegular := by
  have heq : lexLanguage I T = lexNFLanguage I ⊓ wordLanguage I T := by
    ext w
    rfl
  rw [heq]
  exact (isRegular_lexNFLanguage I).inf
    ((isRecognizable_iff_isRegular_wordLanguage I T).mp h)

/-- Over a finite alphabet, the language of Cartier–Foata normal forms over the finite step
alphabet `Trace.Step I` is star-free [DiekertMetivier1997]. -/
theorem isStarFree_foataNFLanguage [Finite α] (I : SimpleGraph α) :
    Cslib.Language.IsStarFree (foataNFLanguage I) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have : Finite (Step I) := Finite.of_injective Step.letters fun _ _ h => Step.ext h
  let badPair (p : {p : Step I × Step I // ¬ Step.FoataLinked p.1 p.2}) :
      _root_.Language (Step I) :=
    (⊤ : _root_.Language (Step I)) *
      (({[p.val.1]} : _root_.Language (Step I)) * ({[p.val.2]} : _root_.Language (Step I))) *
      (⊤ : _root_.Language (Step I))
  have hchar : foataNFLanguage I = (⨆ p, badPair p)ᶜ := by
    ext steps
    change IsFoataNormalForm steps ↔ ¬ steps ∈ ⨆ p, badPair p
    rw [_root_.Language.mem_iSup, IsFoataNormalForm, List.isChain_iff_getElem]
    constructor
    · rintro hchain ⟨⟨⟨s₁, s₂⟩, hnot⟩, hmem⟩
      obtain ⟨p, mid, q, hmid, rfl⟩ := mem_top_mul_mul_top.mp hmem
      rcases _root_.Language.mem_mul.mp hmid with ⟨l₁, hl₁, l₂, hl₂, rfl⟩
      have hl₁' : l₁ = [s₁] := hl₁
      have hl₂' : l₂ = [s₂] := hl₂
      subst hl₁'
      subst hl₂'
      have hstep := hchain p.length (by simp)
      have hsub : p.length + 1 - p.length = 1 := by omega
      simp only [List.append_assoc, List.cons_append, List.nil_append,
        List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero,
        List.getElem_append_right (Nat.le_succ _), hsub, List.getElem_cons_succ] at hstep
      exact hnot hstep
    · intro hnot i hi
      by_contra hlink
      refine hnot ⟨⟨(steps[i], steps[i + 1]), hlink⟩,
        mem_top_mul_mul_top.mpr ⟨steps.take i, [steps[i], steps[i + 1]], steps.drop (i + 2),
          ⟨[steps[i]], rfl, [steps[i + 1]], rfl, rfl⟩, ?_⟩⟩
      have h1 : steps.drop i = steps[i] :: steps[i + 1] :: steps.drop (i + 2) := by
        rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hi]
      simpa only [List.append_assoc, List.cons_append, List.nil_append, ← h1] using
        (List.take_append_drop i steps).symm
  rw [hchar]
  exact Cslib.Language.IsStarFree.compl <| Cslib.Language.IsStarFree.iSup fun p =>
    ((Cslib.Language.IsStarFree.top).mul
      ((Cslib.Language.IsStarFree.char p.val.1).mul (Cslib.Language.IsStarFree.char p.val.2))).mul
        Cslib.Language.IsStarFree.top

/-- Over a finite alphabet, the language of Cartier–Foata normal forms over the finite step
alphabet `Trace.Step I` is regular [DiekertMetivier1997]. -/
theorem isRegular_foataNFLanguage [Finite α] (I : SimpleGraph α) :
    (foataNFLanguage I).IsRegular :=
  (isStarFree_foataNFLanguage I).isRegular

/-- If a trace language `T` over a finite alphabet is recognizable, its language of Cartier–Foata
normal forms is regular [DiekertMetivier1997]. -/
theorem IsRecognizable.isRegular_foataLanguage [Finite α] {I : SimpleGraph α}
    {T : Set (Trace I)} (h : IsRecognizable I T) : (foataLanguage I T).IsRegular := by
  classical
  let preLang : _root_.Language (Step I) := {steps | (steps.map Step.toTrace).prod ∈ T}
  have hreg_pre : preLang.IsRegular := by
    obtain ⟨M, _, _, f, P, rfl⟩ := h
    let d : DFA (Step I) M := ⟨fun m s => m * f s.toTrace, 1, P⟩
    have heval : ∀ (m : M) (steps : List (Step I)),
        d.evalFrom m steps = m * f (steps.map Step.toTrace).prod := fun m steps => by
      induction steps generalizing m with
      | nil => simp only [DFA.evalFrom_nil, List.map_nil, List.prod_nil, map_one, mul_one]
      | cons s steps ih =>
        rw [DFA.evalFrom_cons, ih, List.map_cons, List.prod_cons, map_mul, mul_assoc]
    refine ⟨M, Fintype.ofFinite M, d, ?_⟩
    ext steps
    simp only [DFA.mem_accepts, DFA.eval, heval, one_mul, d]
    rfl
  exact (isRegular_foataNFLanguage I).inf hreg_pre

/-! ### Métivier's connectedness characterization of cyclic trace languages -/

/-- A trace `t` is connected if the dependence graph `Iᶜ` induced on its occurring alphabet
`t.alphabet` is connected [Metivier1988; DiekertMetivier1997]. -/
@[expose] def IsConnectedTrace (I : SimpleGraph α) (t : Trace I) : Prop :=
  (Iᶜ.induce t.alphabet).Connected

/-- Every non-identity disconnected trace factors into two non-identity mutually independent
traces [DiekertMetivier1997]. -/
theorem exists_mul_comm_of_not_connected {I : SimpleGraph α} {t : Trace I}
    (hne : t ≠ 1) (hnc : ¬ IsConnectedTrace I t) :
    ∃ x y : Trace I, x ≠ 1 ∧ y ≠ 1 ∧ t = x * y ∧ Trace.Indep x y := by
  classical
  have halph_ne : t.alphabet.Nonempty :=
    Set.ne_empty_iff_nonempty.mp (mt alphabet_eq_empty_iff.mp hne)
  have : Nonempty t.alphabet := halph_ne.to_subtype
  have hnot_pre : ¬ (Iᶜ.induce t.alphabet).Preconnected := fun hp => hnc ⟨hp⟩
  unfold SimpleGraph.Preconnected at hnot_pre
  push Not at hnot_pre
  obtain ⟨u, v, huv⟩ := hnot_pre
  let P : α → Prop := fun a => ∃ ha : a ∈ t.alphabet, (Iᶜ.induce t.alphabet).Reachable u ⟨a, ha⟩
  have hsplit : ∀ a ∈ t.alphabet, ∀ b ∈ t.alphabet, P a → ¬ P b → I.Adj a b := by
    intro a ha b hb ⟨_, hreach⟩ hnb
    by_contra hdep
    have hab : a ≠ b := fun heq => hnb (heq ▸ ⟨ha, hreach⟩)
    exact hnb ⟨hb, hreach.trans (SimpleGraph.Adj.reachable
      (show (Iᶜ.induce _).Adj ⟨a, ha⟩ ⟨b, hb⟩ from ⟨hab, hdep⟩))⟩
  obtain ⟨w, rfl⟩ := ofList_surjective I t
  let x := Trace.ofList I (w.filter fun a => decide (P a))
  let y := Trace.ofList I (w.filter fun a => decide (¬ P a))
  have hx_ne : x ≠ 1 := fun hx1 => notMem_one u.val <| hx1 ▸ show u.val ∈ x by
    simp only [x, mem_ofList, List.mem_filter, decide_eq_true_eq]
    exact ⟨(mem_ofList (I := I)).mp u.prop, u.prop, SimpleGraph.Reachable.refl u⟩
  have hy_ne : y ≠ 1 := fun hy1 => notMem_one v.val <| hy1 ▸ show v.val ∈ y by
    simp only [y, mem_ofList, List.mem_filter, decide_eq_true_eq]
    exact ⟨(mem_ofList (I := I)).mp v.prop, fun ⟨_, hr⟩ => huv hr⟩
  refine ⟨x, y, hx_ne, hy_ne, ?_, fun a ha b hb => ?_⟩
  · rw [← ofList_append, ofList_eq_iff_filter_pair]
    intro a b hdep
    rw [List.filter_append, List.filter_filter, List.filter_filter]
    have hpart : (∀ z ∈ w, (z = a ∨ z = b) → P z) ∨ (∀ z ∈ w, (z = a ∨ z = b) → ¬ P z) := by
      by_cases ha : ∃ z ∈ w, (z = a ∨ z = b) ∧ P z
      · left
        obtain ⟨z₀, hz₀, hz₀_ab, hpz₀⟩ := ha
        intro z hz hz_ab
        by_contra hnpz
        have hadj := hsplit z₀ ((mem_ofList (I := I)).mpr hz₀) z ((mem_ofList (I := I)).mpr hz)
          hpz₀ hnpz
        rcases hz₀_ab with rfl | rfl <;> rcases hz_ab with rfl | rfl
        · exact I.loopless.irrefl _ hadj
        · exact hdep hadj
        · exact hdep hadj.symm
        · exact I.loopless.irrefl _ hadj
      · right
        push Not at ha
        exact ha
    have hsame : ∀ (Q : α → Prop) [DecidablePred Q],
        (∀ z ∈ w, (z = a ∨ z = b) → Q z) →
          w.filter (fun z => decide (z = a ∨ z = b) && decide (Q z)) =
            w.filter (fun z => decide (z = a ∨ z = b)) := fun Q _ hQ =>
      List.filter_congr fun z hz => by by_cases h : z = a ∨ z = b <;> simp [h, hQ z hz]
    have hnil : ∀ (Q : α → Prop) [DecidablePred Q],
        (∀ z ∈ w, (z = a ∨ z = b) → ¬ Q z) →
          w.filter (fun z => decide (z = a ∨ z = b) && decide (Q z)) = [] := fun Q _ hQ =>
      List.filter_eq_nil_iff.mpr fun z hz => by by_cases h : z = a ∨ z = b <;> simp [h, hQ z hz]
    rcases hpart with hall | hnone
    · rw [hsame P hall, hnil (fun z => ¬ P z) (fun z hz h => not_not.mpr (hall z hz h)),
        List.append_nil]
    · rw [hnil P hnone, hsame (fun z => ¬ P z) hnone, List.nil_append]
  · simp only [x, y, mem_ofList, List.mem_filter, decide_eq_true_eq] at ha hb
    exact hsplit a ((mem_ofList (I := I)).mpr ha.1) b ((mem_ofList (I := I)).mpr hb.1) ha.2 hb.2

private theorem mem_kstar_singleton_iff (u v : List α) :
    v ∈ ({u} : _root_.Language α)∗ ↔ ∃ n : ℕ, v = (List.replicate n u).flatten := by
  rw [_root_.Language.mem_kstar]
  constructor
  · rintro ⟨L, rfl, hL⟩
    exact ⟨L.length, congrArg List.flatten (List.eq_replicate_iff.mpr ⟨rfl, fun x hx => hL x hx⟩)⟩
  · rintro ⟨n, rfl⟩
    exact ⟨List.replicate n u, rfl, fun _ hx => List.eq_of_mem_replicate hx⟩

private theorem toList_filterPair_pow [DecidableEq α] {I : SimpleGraph α} {a b : α}
    (hdep : ¬ I.Adj a b) (t : Trace I) (n : ℕ) :
    (Trace.filterPair I hdep (t ^ n)).toList =
      (List.replicate n (Trace.filterPair I hdep t).toList).flatten := by
  induction n with
  | zero => simp only [pow_zero, map_one, FreeMonoid.toList_one, List.replicate_zero,
      List.flatten_nil]
  | succ n ih =>
    rw [pow_succ', map_mul, FreeMonoid.toList_mul, ih, List.replicate_succ, List.flatten_cons]

private theorem count_flatten_replicate [DecidableEq α] (a : α) (k : ℕ) (l : List α) :
    (List.replicate k l).flatten.count a = k * l.count a := by
  induction k with
  | zero => simp only [List.replicate_zero, List.flatten_nil, List.count_nil, Nat.zero_mul]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.count_append, ih, Nat.succ_mul, Nat.add_comm]

private theorem filter_pair_eq_replicate_of_notMem [DecidableEq α] {u : List α} {a b : α}
    (hb : b ∉ u) :
    u.filter (fun x => decide (x = a ∨ x = b)) = List.replicate (u.count a) a := by
  rw [List.eq_replicate_iff]
  refine ⟨?_, fun x hx => ?_⟩
  · rw [List.count_eq_length_filter]
    congr 1
    exact List.filter_congr fun z hz => by
      have hzb : z ≠ b := fun h => hb (h ▸ hz)
      rw [Bool.eq_iff_iff]
      simp only [hzb, or_false, decide_eq_true_eq, beq_iff_eq]
  · obtain ⟨hxu, hxab⟩ := List.mem_filter.mp hx
    exact (of_decide_eq_true hxab).resolve_right fun h => hb (h ▸ hxu)

/-- **Métivier's lemma** (positive direction) [Metivier1988; DiekertMetivier1997]: if a trace `t`
is connected in `Iᶜ`, then the cyclic trace language `{t ^ n | n : ℕ}` is recognizable, over an
arbitrary (possibly infinite) alphabet. -/
theorem IsConnectedTrace.isRecognizable_powers {I : SimpleGraph α} {t : Trace I}
    (hconn : IsConnectedTrace I t) : IsRecognizable I (Set.range (t ^ ·)) := by
  classical
  rw [isRecognizable_iff_isRegular_wordLanguage]
  let J := {p : α × α // p.1 ∈ t.alphabet ∧ p.2 ∈ t.alphabet ∧ ¬ I.Adj p.1 p.2}
  have hfinJ : Finite J :=
    ((t.finite_alphabet.prod t.finite_alphabet).subset (t := {p : α × α | p.1 ∈ t.alphabet ∧
      p.2 ∈ t.alphabet ∧ ¬ I.Adj p.1 p.2}) fun _ hp => ⟨hp.1, hp.2.1⟩).to_subtype
  let pairHom (a b : α) : _root_.Language.Hom α α :=
    _root_.Language.Hom.lift fun x => if x = a ∨ x = b then [x] else []
  have hpairHom_eq : ∀ (a b : α) (w : List α),
      pairHom a b w = w.filter (fun x => decide (x = a ∨ x = b)) := fun a b w => by
    induction w with
    | nil => rfl
    | cons x w ih =>
      rw [_root_.Language.Hom.map_cons, ih, List.filter_cons,
        show pairHom a b [x] = if x = a ∨ x = b then [x] else [] by
          simp [pairHom, _root_.Language.Hom.lift_eq_flatMap]]
      by_cases hx : x = a ∨ x = b <;> simp [hx]
  have hword_eq : wordLanguage I (Set.range (t ^ ·)) =
      ({w : List α | ∀ x ∈ w, x ∈ t.alphabet} : _root_.Language α) ⊓
        ({w : List α | ∀ p : J, w ∈ ({(Trace.filterPair I p.property.2.2 t).toList} :
          _root_.Language α)∗.preimage (pairHom p.val.1 p.val.2)} : _root_.Language α) := by
    ext w
    change (∃ n : ℕ, t ^ n = Trace.ofList I w) ↔
      (∀ x ∈ w, x ∈ t.alphabet) ∧
        ∀ p : J, pairHom p.val.1 p.val.2 w ∈
          ({(Trace.filterPair I p.property.2.2 t).toList} : _root_.Language α)∗
    simp only [hpairHom_eq]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨fun x hx => mem_iff_count_pos.mpr (Nat.pos_of_mul_pos_left (a := n)
        (count_pow x t n ▸ hn ▸ count_ofList x w ▸ List.count_pos_iff.mpr hx)),
        fun p => (mem_kstar_singleton_iff _ _).mpr
          ⟨n, by rw [← toList_filterPair_ofList, ← hn, toList_filterPair_pow]⟩⟩
    · rintro ⟨hall, hproj⟩
      obtain ⟨wt, hwt⟩ := ofList_surjective I t
      obtain ⟨a₀, ha₀⟩ := hconn.nonempty
      have hcount_mul : ∀ p : J, ∃ k : ℕ,
          w.count p.val.1 = k * t.count p.val.1 ∧ w.count p.val.2 = k * t.count p.val.2 ∧
            w.filter (fun x => decide (x = p.val.1 ∨ x = p.val.2)) =
              (List.replicate k (Trace.filterPair I p.property.2.2 t).toList).flatten := by
        intro p
        obtain ⟨k, hk⟩ := (mem_kstar_singleton_iff _ _).mp (hproj p)
        have hcnt : ∀ c, (c = p.val.1 ∨ c = p.val.2) → w.count c = k * t.count c := fun c hc => by
          have h1 := congrArg (List.count c) hk
          rw [List.count_filter (p := fun x => decide (x = p.val.1 ∨ x = p.val.2))
            (decide_eq_true hc), count_flatten_replicate] at h1
          simpa only [← hwt, toList_filterPair_ofList,
            List.count_filter (p := fun x => decide (x = p.val.1 ∨ x = p.val.2))
              (decide_eq_true hc), count_ofList] using h1
        exact ⟨k, hcnt p.val.1 (Or.inl rfl), hcnt p.val.2 (Or.inr rfl), hk⟩
      obtain ⟨n, hn_eq, _, _⟩ := hcount_mul ⟨(a₀, a₀), ha₀, ha₀, I.loopless.irrefl a₀⟩
      have hwalk_eq : ∀ {u v : t.alphabet}, (Iᶜ.induce t.alphabet).Walk u v →
          w.count u.val = n * t.count u.val → w.count v.val = n * t.count v.val := by
        intro u v walk
        induction walk with
        | nil => exact id
        | @cons x y _ hadj _ ih =>
          intro hux
          obtain ⟨k, hkx, hky, _⟩ := hcount_mul ⟨(x.val, y.val), x.prop, y.prop, hadj.2⟩
          exact ih ((Nat.eq_of_mul_eq_mul_right (mem_iff_count_pos.mp x.prop)
            (hkx.symm.trans hux)) ▸ hky)
      have hconst : ∀ a : α, w.count a = n * t.count a := fun a => by
        by_cases ha : a ∈ t.alphabet
        · obtain ⟨walk⟩ := hconn.preconnected ⟨a₀, ha₀⟩ ⟨a, ha⟩
          exact hwalk_eq walk hn_eq
        · rw [List.count_eq_zero.mpr fun h => ha (hall a h),
            Nat.eq_zero_of_not_pos (fun h => ha (mem_iff_count_pos.mpr h)), mul_zero]
      refine ⟨n, (eq_iff_filterPair.mpr fun a b hdep => ?_).symm⟩
      ext1
      rw [toList_filterPair_ofList, toList_filterPair_pow]
      have hmiss : ∀ {x y : α}, y ∉ t.alphabet →
          w.filter (fun z => decide (z = x ∨ z = y)) =
            (List.replicate n (wt.filter (fun z => decide (z = x ∨ z = y)))).flatten :=
        fun {x y} hy => by
          rw [filter_pair_eq_replicate_of_notMem (fun h => hy (hall y h)),
            filter_pair_eq_replicate_of_notMem (fun h => hy (hwt ▸ (mem_ofList (I := I)).mpr h)),
            List.flatten_replicate_replicate, hconst x, ← hwt, count_ofList]
      by_cases hab : a ∈ t.alphabet ∧ b ∈ t.alphabet
      · obtain ⟨k, hka, _, hfk⟩ := hcount_mul ⟨(a, b), hab.1, hab.2, hdep⟩
        exact (Nat.eq_of_mul_eq_mul_right (mem_iff_count_pos.mp hab.1)
          (hka.symm.trans (hconst a))) ▸ hfk
      · by_cases hb : b ∈ t.alphabet
        · have hswap : ∀ l : List α, l.filter (fun x => decide (x = a ∨ x = b)) =
              l.filter (fun x => decide (x = b ∨ x = a)) := fun _ =>
            List.filter_congr fun _ _ => by simp only [or_comm]
          rw [← hwt, toList_filterPair_ofList, hswap w, hswap wt]
          exact hmiss fun ha => hab ⟨ha, hb⟩
        · rw [← hwt, toList_filterPair_ofList]
          exact hmiss hb
  rw [hword_eq]
  exact Cslib.Language.IsRegular.inf (Cslib.Language.IsRegular.setOf_forall_mem _)
    (Cslib.Language.IsRegular.setOf_forall fun p =>
      Cslib.Language.IsRegular.preimage (pairHom p.val.1 p.val.2)
        (Cslib.Language.IsRegular.kstar (Cslib.Language.IsRegular.singleton _)))

/-- **Métivier's cyclic-star characterization** [Metivier1988; DiekertMetivier1997]:
over an arbitrary (possibly infinite) alphabet, the cyclic trace language `Set.range (t ^ ·)` is
recognizable if and only if `t = 1` or `t` is connected in the dependence graph `Iᶜ`. -/
theorem isRecognizable_powers_iff (I : SimpleGraph α) (t : Trace I) :
    IsRecognizable I (Set.range (t ^ ·)) ↔ t = 1 ∨ IsConnectedTrace I t := by
  classical
  constructor
  · intro hrec
    by_cases ht1 : t = 1
    · exact Or.inl ht1
    · right
      by_contra hnc
      obtain ⟨x, y, hx, hy, hxy, hind⟩ := exists_mul_comm_of_not_connected ht1 hnc
      obtain ⟨M, _, hfin, f, P, hfP⟩ := hrec
      obtain ⟨m, n, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => f (x ^ k))
      have hcomm : Commute x y := hind.commute
      have hmem_n : x ^ n * y ^ n ∈ Set.range (t ^ ·) :=
        ⟨n, by change t ^ n = x ^ n * y ^ n; rw [hxy, hcomm.mul_pow]⟩
      have hmem_mn : x ^ m * y ^ n ∈ Set.range (t ^ ·) := by
        rw [← hfP] at hmem_n ⊢
        change f (x ^ m * y ^ n) ∈ P
        rw [map_mul, heq, ← map_mul]
        exact hmem_n
      obtain ⟨k, hk⟩ := hmem_mn
      dsimp only at hk
      rw [hxy, hcomm.mul_pow] at hk
      obtain ⟨a, ha⟩ : x.alphabet.Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty, alphabet_eq_empty_iff] at h
        exact hx h
      obtain ⟨b, hb⟩ : y.alphabet.Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty, alphabet_eq_empty_iff] at h
        exact hy h
      have hca_y : y.count a = 0 := by
        by_contra h0
        exact I.loopless.irrefl a (hind a ha a (mem_iff_count_pos.mpr (Nat.pos_of_ne_zero h0)))
      have hcb_x : x.count b = 0 := by
        by_contra h0
        exact I.loopless.irrefl b (hind b (mem_iff_count_pos.mpr (Nat.pos_of_ne_zero h0)) b hb)
      have hka := congrArg (Trace.count a) hk
      have hkb := congrArg (Trace.count b) hk
      simp only [count_mul, count_pow, hca_y, hcb_x, mul_zero, add_zero, zero_add] at hka hkb
      exact hne ((Nat.eq_of_mul_eq_mul_right (mem_iff_count_pos.mp ha) hka).symm.trans
        (Nat.eq_of_mul_eq_mul_right (mem_iff_count_pos.mp hb) hkb))
  · rintro (rfl | hconn)
    · have hset : Set.range ((1 : Trace I) ^ ·) = {1} := by
        ext x
        simp only [one_pow, Set.mem_range, exists_const, Set.mem_singleton_iff, eq_comm]
      rw [hset]
      exact IsRecognizable.singleton I 1
    · exact hconn.isRecognizable_powers

/-- Failure of unconstrained Kleene star for recognizable trace languages [DiekertMetivier1997]:
whenever `a` and `b` are independent, `Set.range ((Trace.of I a * Trace.of I b) ^ ·)` is not
recognizable. -/
theorem not_isRecognizable_powers_of_adj {I : SimpleGraph α} {a b : α} (hab : I.Adj a b) :
    ¬ IsRecognizable I (Set.range ((Trace.of I a * Trace.of I b) ^ ·)) := by
  rw [isRecognizable_powers_iff]
  rintro (h1 | hconn)
  · have hlen := congrArg Trace.length h1
    simp only [length_mul, length_of, length_one, Nat.reduceAdd, OfNat.ofNat_ne_zero] at hlen
  · have ha : a ∈ (Trace.of I a * Trace.of I b).alphabet := by simp
    have hb : b ∈ (Trace.of I a * Trace.of I b).alphabet := by simp
    obtain ⟨walk⟩ := hconn.preconnected ⟨a, ha⟩ ⟨b, hb⟩
    cases walk with
    | nil => exact I.ne_of_adj hab rfl
    | @cons _ y _ hadj _ =>
      have hy : y.val = b ∨ y.val = a := by simpa using y.prop
      rcases hy with hyb | hya
      · exact hadj.2 (by simpa [hyb] using hab)
      · exact hadj.1 (by simp [hya])

end Cslib.Language.Trace
