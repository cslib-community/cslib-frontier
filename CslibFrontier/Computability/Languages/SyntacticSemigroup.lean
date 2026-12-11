/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Languages.SyntacticMonoid
public import Mathlib.Algebra.FreeMonoid.FreeSemigroup
public import Mathlib.Algebra.Order.Hom.Monoid
public import Mathlib.Order.UpperLower.Basic

/-!
# Ordered syntactic semigroups of nonempty-word languages

This module formalizes nonempty-word languages (`PlusLanguage α := Set (FreeSemigroup α)`),
recognition by semigroups and ordered semigroups, and the ordered syntactic semigroup of a
nonempty-word language following [Pin, Sections 2–3][Pin1997].

## Nonempty-word convention and comparison with CSLib's monoid API

In `Cslib.Computability.Languages.SyntacticMonoid`, a language is a subset of `List α` (the free
monoid `A*`, including the empty word `[]`) and its algebraic invariant is the syntactic monoid
`Language.SyntacticMonoid L`. In [Pin1997], a `+`-language over an alphabet `A` is a subset of the
free semigroup `A+` (`FreeSemigroup α`), excluding the empty word, and its algebraic invariant is
the (ordered) syntactic semigroup `PlusLanguage.SyntacticSemigroup L`.

The maps `PlusLanguage.toLanguage` and `PlusLanguage.ofLanguage` translate between `PlusLanguage α`
and `Language α`:
* `PlusLanguage.toLanguage L` embeds `L` into `Language α` as a language of nonempty words
  (`notMem_nil_toLanguage`).
* On nonempty words, the syntactic semigroup congruence of `L` coincides with CSLib's Myhill
  congruence of `L.toLanguage`, yielding an injective semigroup homomorphism
  `PlusLanguage.syntacticSemigroupToSyntacticMonoid : L.SyntacticSemigroup →ₙ*
  L.toLanguage.SyntacticMonoid` whose image together with `1` covers all of
  `L.toLanguage.SyntacticMonoid`.
* Consequently, a `+`-language `L` is recognizable by a finite semigroup if and only if
  `L.SyntacticSemigroup` is finite, if and only if `L.toLanguage` is regular in CSLib
  (`isRecognizable_iff_isRegular_toLanguage`).
* Despite this equivalence of recognizability, the syntactic semigroup and syntactic monoid can
  differ: for the full nonempty-word language `Set.univ : PlusLanguage Unit`, the syntactic
  semigroup is trivial (`Subsingleton`), whereas `(Set.univ : PlusLanguage Unit).toLanguage`'s
  syntactic monoid is nontrivial because `[]` is separated from nonempty words
  (`subsingleton_syntacticSemigroup_univ`, `nontrivial_syntacticMonoid_toLanguage_univ`).

## Main definitions

* `Cslib.Language.PlusLanguage`: languages of nonempty words `Set (FreeSemigroup α)`.
* `Cslib.Language.PlusLanguage.leftQuot`, `Cslib.Language.PlusLanguage.rightQuot`,
  `Cslib.Language.PlusLanguage.contextQuot`: left, right, and two-sided quotients in `A+`.
* `Cslib.Language.PlusLanguage.toLanguage`, `Cslib.Language.PlusLanguage.ofLanguage`: translation
  between `PlusLanguage α` and `Language α`.
* `Cslib.Language.PlusLanguage.RecognizedByHom`,
  `Cslib.Language.PlusLanguage.OrderedRecognizedByHom`,
  `Cslib.Language.PlusLanguage.IsRecognizable`: recognition of `+`-languages by semigroups and
  ordered semigroups.
* `Cslib.Language.PlusLanguage.SyntacticSemigroup`,
  `Cslib.Language.PlusLanguage.syntacticHom`,
  `Cslib.Language.PlusLanguage.syntacticImage`: the ordered syntactic semigroup, syntactic
  morphism, and syntactic order ideal of a `+`-language ([Pin, Section 3.2][Pin1997]).
* `Cslib.Language.PlusLanguage.syntacticSemigroupComplIso`: order-reversing isomorphism
  `S(Lᶜ) ≃*o (S(L))ᵒᵈ`.
* `Cslib.Language.PlusLanguage.syntacticSemigroupToSyntacticMonoid`: canonical embedding of the
  syntactic semigroup into CSLib's syntactic monoid.

## Main results

* `Cslib.Language.PlusLanguage.exists_orderedFactor_syntacticHom`,
  `Cslib.Language.PlusLanguage.exists_factor_syntacticHom`: universal quotient property of the
  ordered and unordered syntactic semigroup ([Pin, Corollary 3.6][Pin1997]).
* `Cslib.Language.PlusLanguage.isRecognizable_iff_finite_syntacticSemigroup`: a `+`-language is
  recognizable if and only if its syntactic semigroup is finite ([Pin, Section 3.3][Pin1997]).
* `Cslib.Language.PlusLanguage.isRecognizable_iff_isRegular_toLanguage`: equivalence with CSLib's
  `Language.IsRegular` on `toLanguage`.
* `Cslib.Language.PlusLanguage.syntacticSemigroupToSyntacticMonoid_injective`: exact comparison
  between `SyntacticSemigroup` and `Language.SyntacticMonoid`.

## References

* [J.-É. Pin, *Syntactic Semigroups*, Handbook of Formal Languages Vol. 1 Ch. 10][Pin1997]
-/

public section

universe u v

namespace Cslib.Language

/-! ### Left and right actions of `WithOne S` on `S` -/

/-- Left multiplication of an element of `S` by an element of `WithOne S` (`S¹`). -/
def mulLeftWithOne {S : Type*} [Mul S] (x : WithOne S) (s : S) : S :=
  WithOne.recOneCoe s (fun u => u * s) x

/-- Right multiplication of an element of `S` by an element of `WithOne S` (`S¹`). -/
def mulRightWithOne {S : Type*} [Mul S] (s : S) (y : WithOne S) : S :=
  WithOne.recOneCoe s (fun v => s * v) y

@[simp]
theorem mulLeftWithOne_one {S : Type*} [Mul S] (s : S) :
    mulLeftWithOne (1 : WithOne S) s = s := by
  simp [mulLeftWithOne]

@[simp]
theorem mulLeftWithOne_coe {S : Type*} [Mul S] (u s : S) :
    mulLeftWithOne (u : WithOne S) s = u * s := by
  simp [mulLeftWithOne]

@[simp]
theorem mulRightWithOne_one {S : Type*} [Mul S] (s : S) :
    mulRightWithOne s (1 : WithOne S) = s := by
  simp [mulRightWithOne]

@[simp]
theorem mulRightWithOne_coe {S : Type*} [Mul S] (s v : S) :
    mulRightWithOne s (v : WithOne S) = s * v := by
  simp [mulRightWithOne]

@[simp]
theorem coe_mulLeftWithOne {S : Type*} [Mul S] (x : WithOne S) (s : S) :
    ((mulLeftWithOne x s : S) : WithOne S) = x * (s : WithOne S) := by
  cases x with
  | one => simp
  | coe u => simp [WithOne.coe_mul]

@[simp]
theorem coe_mulRightWithOne {S : Type*} [Mul S] (s : S) (y : WithOne S) :
    ((mulRightWithOne s y : S) : WithOne S) = (s : WithOne S) * y := by
  cases y with
  | one => simp
  | coe v => simp [WithOne.coe_mul]

theorem mulLeftWithOne_mul {S : Type*} [Semigroup S] (x y : WithOne S) (s : S) :
    mulLeftWithOne (x * y) s = mulLeftWithOne x (mulLeftWithOne y s) :=
  WithOne.coe_injective (by simp [mul_assoc])

theorem mulRightWithOne_mul {S : Type*} [Semigroup S] (s : S) (x y : WithOne S) :
    mulRightWithOne s (x * y) = mulRightWithOne (mulRightWithOne s x) y :=
  WithOne.coe_injective (by simp [mul_assoc])

theorem mulLeftWithOne_mulRightWithOne {S : Type*} [Semigroup S]
    (x : WithOne S) (s : S) (y : WithOne S) :
    mulLeftWithOne x (mulRightWithOne s y) = mulRightWithOne (mulLeftWithOne x s) y :=
  WithOne.coe_injective (by simp [mul_assoc])

theorem map_mulLeftWithOne {S T : Type*} [Mul S] [Mul T] (f : S →ₙ* T)
    (x : WithOne S) (s : S) :
    f (mulLeftWithOne x s) = mulLeftWithOne (WithOne.mapMulHom f x) (f s) := by
  cases x with
  | one => simp
  | coe u => simp

theorem map_mulRightWithOne {S T : Type*} [Mul S] [Mul T] (f : S →ₙ* T)
    (s : S) (y : WithOne S) :
    f (mulRightWithOne s y) = mulRightWithOne (f s) (WithOne.mapMulHom f y) := by
  cases y with
  | one => simp
  | coe v => simp

theorem mulLeftWithOne_mono {S : Type*} [Mul S] [Preorder S] [MulLeftMono S]
    (x : WithOne S) {s t : S} (h : s ≤ t) :
    mulLeftWithOne x s ≤ mulLeftWithOne x t := by
  cases x with
  | one => simpa using h
  | coe u => simpa using mul_le_mul_right h u

theorem mulRightWithOne_mono {S : Type*} [Mul S] [Preorder S] [MulRightMono S]
    (y : WithOne S) {s t : S} (h : s ≤ t) :
    mulRightWithOne s y ≤ mulRightWithOne t y := by
  cases y with
  | one => simpa using h
  | coe v => simpa using mul_le_mul_left h v

/-! ### Nonempty-word languages (`PlusLanguage`) and quotients -/

/-- A `+`-language over an alphabet `α`: a set of nonempty words in the free semigroup `A+`
(`FreeSemigroup α`) [Pin, Section 2.5][Pin1997]. -/
abbrev PlusLanguage (α : Type u) := Set (FreeSemigroup α)

namespace PlusLanguage

section Quotients

variable {α : Type u}

/-- Left quotient `u⁻¹ L = {w ∈ A+ | uw ∈ L}` of a `+`-language by a nonempty word `u`
[Pin, Section 2.6][Pin1997]. -/
def leftQuot (u : FreeSemigroup α) (L : PlusLanguage α) : PlusLanguage α :=
  {w | u * w ∈ L}

/-- Right quotient `L u⁻¹ = {w ∈ A+ | wu ∈ L}` of a `+`-language by a nonempty word `u`
[Pin, Section 2.6][Pin1997]. -/
def rightQuot (L : PlusLanguage α) (u : FreeSemigroup α) : PlusLanguage α :=
  {w | w * u ∈ L}

/-- Two-sided quotient `x⁻¹ L y⁻¹ = {w ∈ A+ | xwy ∈ L}` for `x, y ∈ (A+)¹`
[Pin, Section 2.6][Pin1997]. -/
def contextQuot (x y : WithOne (FreeSemigroup α)) (L : PlusLanguage α) : PlusLanguage α :=
  {w | mulLeftWithOne x (mulRightWithOne w y) ∈ L}

@[simp]
theorem mem_leftQuot {u w : FreeSemigroup α} {L : PlusLanguage α} :
    w ∈ leftQuot u L ↔ u * w ∈ L := Iff.rfl

@[simp]
theorem mem_rightQuot {u w : FreeSemigroup α} {L : PlusLanguage α} :
    w ∈ rightQuot L u ↔ w * u ∈ L := Iff.rfl

@[simp]
theorem mem_contextQuot {x y : WithOne (FreeSemigroup α)} {w : FreeSemigroup α}
    {L : PlusLanguage α} :
    w ∈ contextQuot x y L ↔ mulLeftWithOne x (mulRightWithOne w y) ∈ L := Iff.rfl

@[simp]
theorem leftQuot_mul (u v : FreeSemigroup α) (L : PlusLanguage α) :
    leftQuot (u * v) L = leftQuot v (leftQuot u L) := by
  ext w
  simp [mul_assoc]

@[simp]
theorem rightQuot_mul (u v : FreeSemigroup α) (L : PlusLanguage α) :
    rightQuot L (u * v) = rightQuot (rightQuot L v) u := by
  ext w
  simp [mul_assoc]

@[simp]
theorem contextQuot_one_one (L : PlusLanguage α) : contextQuot 1 1 L = L := by
  ext w
  simp

@[simp]
theorem contextQuot_coe_one (u : FreeSemigroup α) (L : PlusLanguage α) :
    contextQuot (u : WithOne (FreeSemigroup α)) 1 L = leftQuot u L := by
  ext w
  simp

@[simp]
theorem contextQuot_one_coe (v : FreeSemigroup α) (L : PlusLanguage α) :
    contextQuot 1 (v : WithOne (FreeSemigroup α)) L = rightQuot L v := by
  ext w
  simp

@[simp]
theorem contextQuot_coe_coe (u v : FreeSemigroup α) (L : PlusLanguage α) :
    contextQuot (u : WithOne (FreeSemigroup α)) (v : WithOne (FreeSemigroup α)) L =
      leftQuot u (rightQuot L v) := by
  ext w
  simp [mul_assoc]

end Quotients

/-! ### Recognition by semigroups and ordered semigroups -/

section Recognition

variable {α : Type u}

/-- A `+`-language `L` is recognized by a semigroup morphism `φ : A+ →ₙ* S` when `L = φ⁻¹(P)` for
some subset `P ⊆ S` [Pin, Proposition 3.7][Pin1997]. -/
def RecognizedByHom {S : Type v} [Mul S] (φ : FreeSemigroup α →ₙ* S)
    (L : PlusLanguage α) : Prop :=
  ∃ P : Set S, φ ⁻¹' P = L

/-- A `+`-language `L` is recognized by a morphism `φ : A+ →ₙ* S` into an ordered semigroup `S`
when `L = φ⁻¹(P)` for some order ideal (`IsLowerSet`) `P ⊆ S` [Pin, Section 3.1][Pin1997]. -/
def OrderedRecognizedByHom {S : Type v} [Mul S] [LE S] (φ : FreeSemigroup α →ₙ* S)
    (L : PlusLanguage α) : Prop :=
  ∃ P : Set S, IsLowerSet P ∧ φ ⁻¹' P = L

theorem recognizedByHom_iff {S : Type v} [Mul S] {φ : FreeSemigroup α →ₙ* S}
    {L : PlusLanguage α} :
    L.RecognizedByHom φ ↔ ∃ P : Set S, φ ⁻¹' P = L := Iff.rfl

theorem orderedRecognizedByHom_iff {S : Type v} [Mul S] [LE S] {φ : FreeSemigroup α →ₙ* S}
    {L : PlusLanguage α} :
    L.OrderedRecognizedByHom φ ↔ ∃ P : Set S, IsLowerSet P ∧ φ ⁻¹' P = L := Iff.rfl

theorem OrderedRecognizedByHom.toRecognizedByHom {S : Type v} [Mul S] [LE S]
    {φ : FreeSemigroup α →ₙ* S} {L : PlusLanguage α} (h : L.OrderedRecognizedByHom φ) :
    L.RecognizedByHom φ :=
  let ⟨P, _, hP⟩ := h; ⟨P, hP⟩

/-- A `+`-language `L` is recognizable if it is recognized by a morphism into some finite semigroup
in the same universe [Pin, Section 3.3, Proposition 3.7][Pin1997]. -/
def IsRecognizable (L : PlusLanguage α) : Prop :=
  ∃ (S : Type u) (_ : Semigroup S) (_ : Finite S) (φ : FreeSemigroup α →ₙ* S),
    L.RecognizedByHom φ

theorem isRecognizable_iff {L : PlusLanguage α} :
    L.IsRecognizable ↔
      ∃ (S : Type u) (_ : Semigroup S) (_ : Finite S) (φ : FreeSemigroup α →ₙ* S),
        L.RecognizedByHom φ := Iff.rfl

/-- Any `+`-language recognized by a finite semigroup in an arbitrary universe is recognizable. -/
theorem isRecognizable_of_recognizedByHom {S : Type v} [Semigroup S] [Finite S]
    {φ : FreeSemigroup α →ₙ* S} {L : PlusLanguage α} (h : L.RecognizedByHom φ) :
    L.IsRecognizable := by
  obtain ⟨P, hP⟩ := h
  let c : Con (FreeSemigroup α) := Con.ker φ
  have hfin : Finite c.Quotient := by
    have hinj : Function.Injective (fun q : c.Quotient =>
        Quotient.liftOn q (fun w => φ w) (fun _ _ h => h)) := by
      intro q₁ q₂ hq
      induction q₁ using Quotient.inductionOn with | h w₁ =>
      induction q₂ using Quotient.inductionOn with | h w₂ =>
      exact Quotient.sound hq
    exact Finite.of_injective _ hinj
  let π : FreeSemigroup α →ₙ* c.Quotient :=
    { toFun := Quotient.mk c.toSetoid
      map_mul' := fun _ _ => rfl }
  refine ⟨c.Quotient, inferInstance, hfin, π, π '' L, ?_⟩
  ext w
  constructor
  · rintro ⟨u, hu, hwu⟩
    have hφ : φ u = φ w := Quotient.exact hwu
    rw [← hP, Set.mem_preimage] at hu ⊢
    rwa [← hφ]
  · exact fun hw => ⟨w, hw, rfl⟩

/-- Recognition by an ordered semigroup is preserved under taking the complement and passing to the
order dual [Pin, Proposition 3.2][Pin1997]. -/
theorem OrderedRecognizedByHom.compl {S : Type v} [Mul S] [LE S]
    {φ : FreeSemigroup α →ₙ* S} {L : PlusLanguage α}
    (h : L.OrderedRecognizedByHom φ) :
    OrderedRecognizedByHom (S := Sᵒᵈ)
      { toFun := fun w => OrderDual.toDual (φ w)
        map_mul' := fun x y => congrArg OrderDual.toDual (φ.map_mul x y) } Lᶜ := by
  obtain ⟨P, hP, rfl⟩ := h
  refine ⟨OrderDual.ofDual ⁻¹' Pᶜ, ?_, rfl⟩
  intro a b hab hb
  exact fun ha => hb (hP hab ha)

/-- Recognition by an ordered semigroup is preserved under inverse semigroup morphisms
[Pin, Proposition 3.3][Pin1997]. -/
theorem OrderedRecognizedByHom.preimage {β : Type*} {S : Type v} [Mul S] [LE S]
    {φ : FreeSemigroup β →ₙ* S} {L : PlusLanguage β}
    (ψ : FreeSemigroup α →ₙ* FreeSemigroup β) (h : L.OrderedRecognizedByHom φ) :
    OrderedRecognizedByHom (φ.comp ψ) (ψ ⁻¹' L) := by
  obtain ⟨P, hP, rfl⟩ := h
  exact ⟨P, hP, rfl⟩

/-- Recognition by an ordered semigroup is preserved under two-sided quotients
[Pin, Proposition 3.4][Pin1997]. -/
theorem OrderedRecognizedByHom.contextQuot {S : Type v} [Semigroup S] [Preorder S]
    [MulLeftMono S] [MulRightMono S] {φ : FreeSemigroup α →ₙ* S} {L : PlusLanguage α}
    (x y : WithOne (FreeSemigroup α)) (h : L.OrderedRecognizedByHom φ) :
    OrderedRecognizedByHom φ (L.contextQuot x y) := by
  obtain ⟨P, hP, rfl⟩ := h
  let sx := WithOne.mapMulHom φ x
  let sy := WithOne.mapMulHom φ y
  refine ⟨{s | mulLeftWithOne sx (mulRightWithOne s sy) ∈ P}, ?_, ?_⟩
  · intro a b hab hb
    exact hP (mulLeftWithOne_mono sx (mulRightWithOne_mono sy hab)) hb
  · ext w
    simp [sx, sy, map_mulLeftWithOne, map_mulRightWithOne]

end Recognition

/-! ### Ordered syntactic semigroup -/

section SyntacticSemigroup

variable {α : Type u}

/-- The syntactic preorder of a `+`-language `L`: `u ≼_L v` iff `xvy ∈ L → xuy ∈ L` for all
`x, y ∈ (A+)¹` [Pin, Section 3.2][Pin1997]. -/
def syntacticPreorder (L : PlusLanguage α) (u v : FreeSemigroup α) : Prop :=
  ∀ x y : WithOne (FreeSemigroup α),
    mulLeftWithOne x (mulRightWithOne v y) ∈ L →
    mulLeftWithOne x (mulRightWithOne u y) ∈ L

theorem syntacticPreorder_iff {L : PlusLanguage α} {u v : FreeSemigroup α} :
    syntacticPreorder L u v ↔
      ∀ x y : WithOne (FreeSemigroup α),
        mulLeftWithOne x (mulRightWithOne v y) ∈ L →
        mulLeftWithOne x (mulRightWithOne u y) ∈ L := Iff.rfl

private theorem syntacticPreorder_mul_left {L : PlusLanguage α} (z : FreeSemigroup α)
    {u v : FreeSemigroup α} (h : syntacticPreorder L u v) :
    syntacticPreorder L (z * u) (z * v) := by
  intro x y hv
  have hEq : ∀ w : FreeSemigroup α,
      mulLeftWithOne x (mulRightWithOne (z * w) y) =
      mulLeftWithOne (x * (z : WithOne (FreeSemigroup α))) (mulRightWithOne w y) :=
    fun w => WithOne.coe_injective (by simp [mul_assoc])
  rw [hEq u]
  exact h (x * (z : WithOne (FreeSemigroup α))) y (hEq v ▸ hv)

private theorem syntacticPreorder_mul_right {L : PlusLanguage α} (z : FreeSemigroup α)
    {u v : FreeSemigroup α} (h : syntacticPreorder L u v) :
    syntacticPreorder L (u * z) (v * z) := by
  intro x y hv
  have hEq : ∀ w : FreeSemigroup α,
      mulLeftWithOne x (mulRightWithOne (w * z) y) =
      mulLeftWithOne x (mulRightWithOne w ((z : WithOne (FreeSemigroup α)) * y)) :=
    fun w => WithOne.coe_injective (by simp [mul_assoc])
  rw [hEq u]
  exact h x ((z : WithOne (FreeSemigroup α)) * y) (hEq v ▸ hv)

/-- The syntactic congruence of a `+`-language `L` on `FreeSemigroup α`, i.e., the equivalence
relation associated with `syntacticPreorder L` [Pin, Section 3.2][Pin1997]. -/
def syntacticCon (L : PlusLanguage α) : Con (FreeSemigroup α) where
  r u v := syntacticPreorder L u v ∧ syntacticPreorder L v u
  iseqv :=
    { refl := fun _ => ⟨fun _ _ h => h, fun _ _ h => h⟩
      symm := fun h => ⟨h.2, h.1⟩
      trans := fun h₁ h₂ =>
        ⟨fun x y h => h₁.1 x y (h₂.1 x y h), fun x y h => h₂.2 x y (h₁.2 x y h)⟩ }
  mul' := fun h₁ h₂ =>
    ⟨fun x y h => syntacticPreorder_mul_right _ h₁.1 x y (syntacticPreorder_mul_left _ h₂.1 x y h),
     fun x y h => syntacticPreorder_mul_right _ h₁.2 x y (syntacticPreorder_mul_left _ h₂.2 x y h)⟩

/-- Syntactic equivalence is the antisymmetrization of the syntactic preorder
[Pin, Section 3.2][Pin1997]. -/
theorem syntacticCon_iff_and {L : PlusLanguage α} {u v : FreeSemigroup α} :
    syntacticCon L u v ↔ syntacticPreorder L u v ∧ syntacticPreorder L v u := by
  simp [syntacticCon]

theorem syntacticCon_iff {L : PlusLanguage α} {u v : FreeSemigroup α} :
    syntacticCon L u v ↔
      ∀ x y : WithOne (FreeSemigroup α),
        mulLeftWithOne x (mulRightWithOne u y) ∈ L ↔
        mulLeftWithOne x (mulRightWithOne v y) ∈ L := by
  rw [syntacticCon_iff_and]
  constructor
  · intro h x y
    exact ⟨h.2 x y, h.1 x y⟩
  · intro h
    exact ⟨fun x y => (h x y).2, fun x y => (h x y).1⟩

/-- The ordered syntactic semigroup `S(L) = A+ / ∼_L` of a `+`-language `L`
[Pin, Section 3.2][Pin1997]. -/
abbrev SyntacticSemigroup (L : PlusLanguage α) : Type u :=
  (syntacticCon L).Quotient

instance instPartialOrderSyntacticSemigroup (L : PlusLanguage α) :
    PartialOrder (SyntacticSemigroup L) where
  le := Quotient.lift₂ (syntacticPreorder L) fun _ _ _ _ h₁ h₂ =>
    propext
      ⟨fun h => syntacticPreorder_iff.mpr fun x y hxy =>
          syntacticPreorder_iff.mp (syntacticCon_iff_and.mp h₁).2 x y
            (syntacticPreorder_iff.mp h x y
              (syntacticPreorder_iff.mp (syntacticCon_iff_and.mp h₂).1 x y hxy)),
       fun h => syntacticPreorder_iff.mpr fun x y hxy =>
          syntacticPreorder_iff.mp (syntacticCon_iff_and.mp h₁).1 x y
            (syntacticPreorder_iff.mp h x y
              (syntacticPreorder_iff.mp (syntacticCon_iff_and.mp h₂).2 x y hxy))⟩
  le_refl a := Quotient.inductionOn a fun _ => syntacticPreorder_iff.mpr fun _ _ h => h
  le_trans a b c := Quotient.inductionOn₃ a b c fun _ _ _ h₁ h₂ =>
    syntacticPreorder_iff.mpr fun x y h =>
      syntacticPreorder_iff.mp h₁ x y (syntacticPreorder_iff.mp h₂ x y h)
  le_antisymm a b := Quotient.inductionOn₂ a b fun _ _ hab hba =>
    Quotient.sound (syntacticCon_iff_and.mpr ⟨hab, hba⟩)

/-- The canonical syntactic morphism `η_L : A+ →ₙ* S(L)` [Pin, Section 3.2][Pin1997]. -/
def syntacticHom (L : PlusLanguage α) : FreeSemigroup α →ₙ* SyntacticSemigroup L where
  toFun u := Quotient.mk (syntacticCon L).toSetoid u
  map_mul' _ _ := rfl

theorem syntacticHom_surjective (L : PlusLanguage α) : Function.Surjective (syntacticHom L) :=
  Quotient.mk_surjective

theorem syntacticHom_le_iff {L : PlusLanguage α} {u v : FreeSemigroup α} :
    syntacticHom L u ≤ syntacticHom L v ↔ syntacticPreorder L u v := by
  change Quotient.lift₂ (syntacticPreorder L) _ (Quotient.mk _ u) (Quotient.mk _ v) ↔ _
  rfl

theorem syntacticHom_eq_iff {L : PlusLanguage α} {u v : FreeSemigroup α} :
    syntacticHom L u = syntacticHom L v ↔ syntacticCon L u v := by
  simp only [syntacticHom]
  exact Quotient.eq

instance instMulLeftMonoSyntacticSemigroup (L : PlusLanguage α) :
    MulLeftMono (SyntacticSemigroup L) where
  elim a b c h := by
    obtain ⟨z, rfl⟩ := syntacticHom_surjective L a
    obtain ⟨u, rfl⟩ := syntacticHom_surjective L b
    obtain ⟨v, rfl⟩ := syntacticHom_surjective L c
    change syntacticHom L z * syntacticHom L u ≤ syntacticHom L z * syntacticHom L v
    rw [← map_mul, ← map_mul, syntacticHom_le_iff]
    exact syntacticPreorder_mul_left z (syntacticHom_le_iff.mp h)

instance instMulRightMonoSyntacticSemigroup (L : PlusLanguage α) :
    MulRightMono (SyntacticSemigroup L) where
  elim a b c h := by
    obtain ⟨z, rfl⟩ := syntacticHom_surjective L a
    obtain ⟨u, rfl⟩ := syntacticHom_surjective L b
    obtain ⟨v, rfl⟩ := syntacticHom_surjective L c
    change syntacticHom L u * syntacticHom L z ≤ syntacticHom L v * syntacticHom L z
    rw [← map_mul, ← map_mul, syntacticHom_le_iff]
    exact syntacticPreorder_mul_right z (syntacticHom_le_iff.mp h)

/-- The syntactic image `η_L(L) ⊆ S(L)`, an order ideal recognizing `L`. -/
def syntacticImage (L : PlusLanguage α) : Set (SyntacticSemigroup L) :=
  syntacticHom L '' L

theorem isLowerSet_syntacticImage (L : PlusLanguage α) : IsLowerSet (syntacticImage L) := by
  intro b a hba hb
  obtain ⟨v, hv, rfl⟩ := hb
  obtain ⟨u, rfl⟩ := syntacticHom_surjective L a
  refine ⟨u, ?_, rfl⟩
  have h := (syntacticHom_le_iff.mp hba) 1 1
  simpa using h hv

@[simp]
theorem preimage_syntacticImage (L : PlusLanguage α) :
    syntacticHom L ⁻¹' syntacticImage L = L := by
  ext u
  constructor
  · rintro ⟨v, hv, huv⟩
    have h := (syntacticCon_iff.mp (syntacticHom_eq_iff.mp huv)) 1 1
    simpa using h.mp hv
  · exact fun hu => ⟨u, hu, rfl⟩

theorem orderedRecognizedByHom_syntacticHom (L : PlusLanguage α) :
    L.OrderedRecognizedByHom (syntacticHom L) :=
  ⟨syntacticImage L, isLowerSet_syntacticImage L, preimage_syntacticImage L⟩

theorem recognizedByHom_syntacticHom (L : PlusLanguage α) :
    L.RecognizedByHom (syntacticHom L) :=
  (orderedRecognizedByHom_syntacticHom L).toRecognizedByHom

/-- Universal property of the ordered syntactic semigroup: if a surjective morphism `φ : A+ →ₙ* S`
into an ordered semigroup recognizes `L` via an order ideal, then `η_L` factors through `φ` via a
surjective monotone semigroup morphism [Pin, Proposition 3.5 & Corollary 3.6][Pin1997]. -/
theorem exists_orderedFactor_syntacticHom {S : Type v} [Semigroup S] [PartialOrder S]
    [MulLeftMono S] [MulRightMono S] {φ : FreeSemigroup α →ₙ* S} {L : PlusLanguage α}
    (hsurj : Function.Surjective φ) (hrec : L.OrderedRecognizedByHom φ) :
    ∃ ψ : S →ₙ* SyntacticSemigroup L,
      Function.Surjective ψ ∧ Monotone ψ ∧ ψ.comp φ = syntacticHom L := by
  obtain ⟨P, hP, hPL⟩ := hrec
  have hle : ∀ u v : FreeSemigroup α, φ u ≤ φ v → syntacticHom L u ≤ syntacticHom L v := by
    intro u v huv
    rw [syntacticHom_le_iff]
    intro x y hvy
    rw [← hPL, Set.mem_preimage, map_mulLeftWithOne, map_mulRightWithOne] at hvy ⊢
    exact hP (mulLeftWithOne_mono _ (mulRightWithOne_mono _ huv)) hvy
  let g : S → SyntacticSemigroup L := fun s => syntacticHom L (Classical.choose (hsurj s))
  have hg_comp : ∀ u : FreeSemigroup α, g (φ u) = syntacticHom L u := by
    intro u
    have hspec : φ (Classical.choose (hsurj (φ u))) = φ u := Classical.choose_spec (hsurj (φ u))
    exact le_antisymm (hle _ _ hspec.le) (hle _ _ hspec.ge)
  let ψ : S →ₙ* SyntacticSemigroup L :=
    { toFun := g
      map_mul' := fun s t => by
        obtain ⟨u, rfl⟩ := hsurj s
        obtain ⟨v, rfl⟩ := hsurj t
        rw [← φ.map_mul, hg_comp, hg_comp, hg_comp, map_mul] }
  refine ⟨ψ, ?_, ?_, ?_⟩
  · intro q
    obtain ⟨u, rfl⟩ := syntacticHom_surjective L q
    exact ⟨φ u, hg_comp u⟩
  · intro s t hst
    obtain ⟨u, rfl⟩ := hsurj s
    obtain ⟨v, rfl⟩ := hsurj t
    change g (φ u) ≤ g (φ v)
    rw [hg_comp, hg_comp]
    exact hle u v hst
  · ext a
    exact hg_comp (FreeSemigroup.of a)

/-- Universal property of the unordered syntactic semigroup: if a surjective morphism
`φ : A+ →ₙ* S` recognizes `L`, then `η_L` factors through `φ` via a surjective semigroup morphism
[Pin, Corollary 3.6 & Proposition 3.7][Pin1997]. -/
theorem exists_factor_syntacticHom {S : Type v} [Semigroup S]
    {φ : FreeSemigroup α →ₙ* S} {L : PlusLanguage α}
    (hsurj : Function.Surjective φ) (hrec : L.RecognizedByHom φ) :
    ∃ ψ : S →ₙ* SyntacticSemigroup L,
      Function.Surjective ψ ∧ ψ.comp φ = syntacticHom L := by
  let instPO : PartialOrder S :=
    { le := Eq, le_refl := fun _ => rfl, le_trans := fun _ _ _ => Eq.trans,
      le_antisymm := fun _ _ h _ => h }
  let instL : @MulLeftMono S _ instPO.toLE := ⟨fun _ _ _ h => congrArg _ h⟩
  let instR : @MulRightMono S _ instPO.toLE := ⟨fun _ _ _ h => congrArg (· * _) h⟩
  obtain ⟨P, hP⟩ := hrec
  obtain ⟨ψ, hψ_surj, _, hψ_comp⟩ :=
    @exists_orderedFactor_syntacticHom α S _ instPO instL instR φ L hsurj
      ⟨P, fun _ _ (h : _ = _) hb => h ▸ hb, hP⟩
  exact ⟨ψ, hψ_surj, hψ_comp⟩

/-- A `+`-language `L` is recognizable if and only if its syntactic semigroup is finite
[Pin, Section 3.3][Pin1997]. -/
theorem isRecognizable_iff_finite_syntacticSemigroup (L : PlusLanguage α) :
    L.IsRecognizable ↔ Finite (SyntacticSemigroup L) := by
  constructor
  · rintro ⟨S, _, _, φ, P, hP⟩
    have hrec : L.RecognizedByHom φ.srangeRestrict :=
      ⟨Subtype.val ⁻¹' P, hP⟩
    obtain ⟨ψ, hψ_surj, _⟩ :=
      exists_factor_syntacticHom (S := φ.srange) φ.srangeRestrict_surjective hrec
    exact Finite.of_surjective ψ hψ_surj
  · intro hfin
    exact ⟨SyntacticSemigroup L, inferInstance, hfin, syntacticHom L,
      recognizedByHom_syntacticHom L⟩

/-- The ordered syntactic semigroup of `Lᶜ` is order-isomorphic to the order dual of the ordered
syntactic semigroup of `L` [Pin, Proposition 3.2 & Section 3.2][Pin1997]. -/
def syntacticSemigroupComplIso (L : PlusLanguage α) :
    SyntacticSemigroup Lᶜ ≃*o (SyntacticSemigroup L)ᵒᵈ where
  toFun := Quotient.lift (fun u => OrderDual.toDual (syntacticHom L u)) fun u v huv => by
    change syntacticCon Lᶜ u v at huv
    apply OrderDual.toDual.injective
    apply syntacticHom_eq_iff.mpr
    rw [syntacticCon_iff] at huv ⊢
    intro x y
    exact not_iff_not.mp (huv x y)
  invFun := fun q => Quotient.lift (fun u => syntacticHom Lᶜ u) (fun u v huv => by
    change syntacticCon L u v at huv
    apply syntacticHom_eq_iff.mpr
    rw [syntacticCon_iff] at huv ⊢
    intro x y
    exact not_congr (huv x y)) (OrderDual.ofDual q)
  left_inv q := by
    obtain ⟨u, rfl⟩ := syntacticHom_surjective Lᶜ q
    rfl
  right_inv q := by
    induction q using OrderDual.rec with | toDual q =>
    obtain ⟨u, rfl⟩ := syntacticHom_surjective L q
    rfl
  map_mul' a b := by
    obtain ⟨u, rfl⟩ := syntacticHom_surjective Lᶜ a
    obtain ⟨v, rfl⟩ := syntacticHom_surjective Lᶜ b
    rfl
  map_le_map_iff' {a b} := by
    obtain ⟨u, rfl⟩ := syntacticHom_surjective Lᶜ a
    obtain ⟨v, rfl⟩ := syntacticHom_surjective Lᶜ b
    change syntacticHom L v ≤ syntacticHom L u ↔ syntacticHom Lᶜ u ≤ syntacticHom Lᶜ v
    simp only [syntacticHom_le_iff, syntacticPreorder_iff, Set.mem_compl_iff]
    exact ⟨fun h x y hv hu => hv (h x y hu), fun h x y hu => by
      by_contra hnot
      exact h x y hnot hu⟩

end SyntacticSemigroup

/-! ### Explicit comparison with CSLib's monoid/word API (`Language`, `SyntacticMonoid`) -/

section MonoidBridge

/-- Embedding a `+`-language `L ⊆ A+` into `Language α` (subsets of `List α`), excluding the empty
word `[]`. -/
def toLanguage {α : Type*} (L : PlusLanguage α) : _root_.Language α :=
  (FreeMonoid.toList ∘ FreeSemigroup.toFreeMonoid) '' L

/-- Restricting a `Language α` (subset of `List α`) to nonempty words `FreeSemigroup α`. -/
def ofLanguage {α : Type*} (L : _root_.Language α) : PlusLanguage α :=
  (FreeMonoid.toList ∘ FreeSemigroup.toFreeMonoid) ⁻¹' L

theorem mem_toLanguage {α : Type*} {L : PlusLanguage α} {w : List α} :
    w ∈ toLanguage L ↔ ∃ u ∈ L, FreeMonoid.toList u.toFreeMonoid = w := Iff.rfl

@[simp]
theorem mem_ofLanguage {α : Type*} {L : _root_.Language α} {u : FreeSemigroup α} :
    u ∈ ofLanguage L ↔ FreeMonoid.toList u.toFreeMonoid ∈ L := Iff.rfl

@[simp]
theorem toFreeMonoid_toList_mem_toLanguage {α : Type*} {L : PlusLanguage α}
    {u : FreeSemigroup α} :
    FreeMonoid.toList u.toFreeMonoid ∈ toLanguage L ↔ u ∈ L := by
  constructor
  · rintro ⟨v, hv, hvu⟩
    have hEq : v = u := FreeSemigroup.toFreeMonoid_injective (FreeMonoid.ext_iff.mpr hvu)
    rwa [← hEq]
  · exact fun hu => ⟨u, hu, rfl⟩

@[simp]
theorem notMem_nil_toLanguage {α : Type*} (L : PlusLanguage α) :
    ([] : List α) ∉ toLanguage L := by
  rintro ⟨u, -, hu⟩
  exact FreeSemigroup.toFreeMonoid_ne_one u (FreeMonoid.ext_iff.mpr hu)

@[simp]
theorem ofLanguage_toLanguage {α : Type*} (L : PlusLanguage α) :
    ofLanguage (toLanguage L) = L := by
  ext u
  simp

theorem toLanguage_ofLanguage {α : Type*} (L : _root_.Language α) :
    toLanguage (ofLanguage L) = L - 1 := by
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨hu, fun h => FreeSemigroup.toFreeMonoid_ne_one u (FreeMonoid.ext_iff.mpr h)⟩
  · rintro ⟨hwL, hwnil⟩
    rcases FreeSemigroup.eq_one_or_toFreeMonoid (FreeMonoid.ofList w) with h1 | ⟨u, hu⟩
    · exact absurd (congrArg FreeMonoid.toList h1) hwnil
    · refine ⟨u, ?_, by simp [hu]⟩
      change FreeMonoid.toList u.toFreeMonoid ∈ (L : Set (List α))
      rwa [hu, FreeMonoid.toList_ofList]

private theorem toFreeMonoid_mulLeftWithOne_mulRightWithOne {α : Type*}
    (x : WithOne (FreeSemigroup α)) (u : FreeSemigroup α) (y : WithOne (FreeSemigroup α)) :
    (mulLeftWithOne x (mulRightWithOne u y)).toFreeMonoid =
      FreeMonoid.equivWithOneFreeSemigroup.symm x * u.toFreeMonoid *
        FreeMonoid.equivWithOneFreeSemigroup.symm y := by
  cases x with
  | one =>
    cases y with
    | one => simp
    | coe v => simp
  | coe a =>
    cases y with
    | one => simp
    | coe v => simp [mul_assoc]

/-- On nonempty words, the syntactic congruence of `L.ofLanguage` coincides with CSLib's Myhill
congruence of `L`. -/
theorem syntacticCon_ofLanguage_iff_myhill {α : Type} (L : _root_.Language α)
    (u v : FreeSemigroup α) :
    syntacticCon (ofLanguage L) u v ↔
      L.MyhillCongruence.r (FreeMonoid.toList u.toFreeMonoid)
        (FreeMonoid.toList v.toFreeMonoid) := by
  rw [syntacticCon_iff]
  change (∀ x y : WithOne (FreeSemigroup α),
      FreeMonoid.toList (mulLeftWithOne x (mulRightWithOne u y)).toFreeMonoid ∈ L ↔
      FreeMonoid.toList (mulLeftWithOne x (mulRightWithOne v y)).toFreeMonoid ∈ L) ↔
    ∀ w z : List α,
      w ++ FreeMonoid.toList u.toFreeMonoid ++ z ∈ L ↔
      w ++ FreeMonoid.toList v.toFreeMonoid ++ z ∈ L
  constructor
  · intro h w z
    have hxy := h (FreeMonoid.equivWithOneFreeSemigroup (FreeMonoid.ofList w))
      (FreeMonoid.equivWithOneFreeSemigroup (FreeMonoid.ofList z))
    simpa only [toFreeMonoid_mulLeftWithOne_mulRightWithOne, MulEquiv.symm_apply_apply,
      FreeMonoid.toList_mul, FreeMonoid.toList_ofList] using hxy
  · intro h x y
    simpa only [toFreeMonoid_mulLeftWithOne_mulRightWithOne, FreeMonoid.toList_mul] using
      h (FreeMonoid.toList (FreeMonoid.equivWithOneFreeSemigroup.symm x))
        (FreeMonoid.toList (FreeMonoid.equivWithOneFreeSemigroup.symm y))

/-- Canonical semigroup homomorphism embedding the syntactic semigroup of `L.ofLanguage` into
CSLib's syntactic monoid `L.SyntacticMonoid`. -/
def ofLanguageSyntacticSemigroupToSyntacticMonoid {α : Type} (L : _root_.Language α) :
    SyntacticSemigroup (ofLanguage L) →ₙ* L.SyntacticMonoid where
  toFun := Quotient.lift (fun u => L.homSyntacticMonoid u.toFreeMonoid) fun u v huv => by
    change syntacticCon (ofLanguage L) u v at huv
    have h := (syntacticCon_ofLanguage_iff_myhill L u v).mp huv
    exact (_root_.Language.homSyntacticMonoid_iff_myhillCongruence (l := L)).mpr h
  map_mul' a b := by
    obtain ⟨u, rfl⟩ := syntacticHom_surjective (ofLanguage L) a
    obtain ⟨v, rfl⟩ := syntacticHom_surjective (ofLanguage L) b
    change L.homSyntacticMonoid (u * v).toFreeMonoid =
      L.homSyntacticMonoid u.toFreeMonoid * L.homSyntacticMonoid v.toFreeMonoid
    rw [map_mul, map_mul]

@[simp]
theorem ofLanguageSyntacticSemigroupToSyntacticMonoid_apply {α : Type} (L : _root_.Language α)
    (u : FreeSemigroup α) :
    ofLanguageSyntacticSemigroupToSyntacticMonoid L (syntacticHom (ofLanguage L) u) =
      L.homSyntacticMonoid u.toFreeMonoid := by
  rw [ofLanguageSyntacticSemigroupToSyntacticMonoid, syntacticHom]
  rfl

/-- The canonical homomorphism `S(ofLanguage L) →ₙ* L.SyntacticMonoid` is injective. -/
theorem ofLanguageSyntacticSemigroupToSyntacticMonoid_injective {α : Type}
    (L : _root_.Language α) :
    Function.Injective (ofLanguageSyntacticSemigroupToSyntacticMonoid L) := by
  intro a b hab
  obtain ⟨u, rfl⟩ := syntacticHom_surjective (ofLanguage L) a
  obtain ⟨v, rfl⟩ := syntacticHom_surjective (ofLanguage L) b
  rw [ofLanguageSyntacticSemigroupToSyntacticMonoid_apply,
    ofLanguageSyntacticSemigroupToSyntacticMonoid_apply] at hab
  apply syntacticHom_eq_iff.mpr
  rw [syntacticCon_ofLanguage_iff_myhill]
  exact (_root_.Language.homSyntacticMonoid_iff_myhillCongruence (l := L)).mp hab

/-- Every element of `L.SyntacticMonoid` is either `1` or lies in the image of the syntactic
semigroup of `L.ofLanguage`. -/
theorem eq_one_or_mem_range_ofLanguageSyntacticSemigroup {α : Type}
    (L : _root_.Language α) (m : L.SyntacticMonoid) :
    m = 1 ∨ m ∈ Set.range (ofLanguageSyntacticSemigroupToSyntacticMonoid L) := by
  obtain ⟨w, rfl⟩ := Quotient.mk''_surjective m
  rcases FreeSemigroup.eq_one_or_toFreeMonoid w with rfl | ⟨u, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨syntacticHom (ofLanguage L) u, rfl⟩

/-- Canonical injective semigroup homomorphism from `L.SyntacticSemigroup` into CSLib's
`L.toLanguage.SyntacticMonoid`. -/
def syntacticSemigroupToSyntacticMonoid {α : Type} (L : PlusLanguage α) :
    SyntacticSemigroup L →ₙ* L.toLanguage.SyntacticMonoid where
  toFun := Quotient.lift (fun u => L.toLanguage.homSyntacticMonoid u.toFreeMonoid) fun u v huv => by
    change syntacticCon L u v at huv
    rw [← ofLanguage_toLanguage L] at huv
    have h := (syntacticCon_ofLanguage_iff_myhill L.toLanguage u v).mp huv
    exact (_root_.Language.homSyntacticMonoid_iff_myhillCongruence (l := L.toLanguage)).mpr h
  map_mul' a b := by
    obtain ⟨u, rfl⟩ := syntacticHom_surjective L a
    obtain ⟨v, rfl⟩ := syntacticHom_surjective L b
    change L.toLanguage.homSyntacticMonoid (u * v).toFreeMonoid =
      L.toLanguage.homSyntacticMonoid u.toFreeMonoid *
        L.toLanguage.homSyntacticMonoid v.toFreeMonoid
    rw [map_mul, map_mul]

@[simp]
theorem syntacticSemigroupToSyntacticMonoid_apply {α : Type} (L : PlusLanguage α)
    (u : FreeSemigroup α) :
    syntacticSemigroupToSyntacticMonoid L (syntacticHom L u) =
      L.toLanguage.homSyntacticMonoid u.toFreeMonoid := by
  rw [syntacticSemigroupToSyntacticMonoid, syntacticHom]
  rfl

/-- `L.SyntacticSemigroup` embeds injectively into `L.toLanguage.SyntacticMonoid`. -/
theorem syntacticSemigroupToSyntacticMonoid_injective {α : Type} (L : PlusLanguage α) :
    Function.Injective (syntacticSemigroupToSyntacticMonoid L) := by
  intro a b hab
  obtain ⟨u, rfl⟩ := syntacticHom_surjective L a
  obtain ⟨v, rfl⟩ := syntacticHom_surjective L b
  rw [syntacticSemigroupToSyntacticMonoid_apply,
    syntacticSemigroupToSyntacticMonoid_apply] at hab
  apply syntacticHom_eq_iff.mpr
  rw [← ofLanguage_toLanguage L, syntacticCon_ofLanguage_iff_myhill]
  exact (_root_.Language.homSyntacticMonoid_iff_myhillCongruence (l := L.toLanguage)).mp hab

/-- `L.SyntacticSemigroup` is finite if and only if `L.toLanguage.SyntacticMonoid` is finite. -/
theorem finite_syntacticSemigroup_iff_finite_syntacticMonoid {α : Type} (L : PlusLanguage α) :
    Finite (SyntacticSemigroup L) ↔ Finite L.toLanguage.SyntacticMonoid := by
  constructor
  · intro hfin
    have hfin' : Finite (SyntacticSemigroup (ofLanguage L.toLanguage)) := by
      rwa [ofLanguage_toLanguage]
    let f : Option (SyntacticSemigroup (ofLanguage L.toLanguage)) → L.toLanguage.SyntacticMonoid :=
      Option.elim' 1 (ofLanguageSyntacticSemigroupToSyntacticMonoid L.toLanguage)
    have hsurj : Function.Surjective f := fun m => by
      rcases eq_one_or_mem_range_ofLanguageSyntacticSemigroup L.toLanguage m with rfl | ⟨s, rfl⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some s, rfl⟩
    exact Finite.of_surjective f hsurj
  · intro _
    exact Finite.of_injective _ (syntacticSemigroupToSyntacticMonoid_injective L)

/-- A `+`-language `L` is recognizable by a finite semigroup if and only if its embedding
`L.toLanguage` into `Language α` is regular in CSLib [Pin, Section 3.3][Pin1997]. -/
theorem isRecognizable_iff_isRegular_toLanguage {α : Type} (L : PlusLanguage α) :
    L.IsRecognizable ↔ L.toLanguage.IsRegular :=
  (isRecognizable_iff_finite_syntacticSemigroup L).trans <|
    (finite_syntacticSemigroup_iff_finite_syntacticMonoid L).trans
      (_root_.Language.IsRegular.iff_finite_syntacticMonoid L.toLanguage).symm

/-- For the full `+`-language `A+` over a nonempty alphabet, the syntactic semigroup is trivial
(`Subsingleton`), whereas CSLib's syntactic monoid of `(A+).toLanguage` is nontrivial because the
empty word is separated from nonempty words [Pin, Section 1][Pin1997]. -/
theorem subsingleton_syntacticSemigroup_univ (α : Type u) :
    Subsingleton (SyntacticSemigroup (Set.univ : PlusLanguage α)) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨u, rfl⟩ := syntacticHom_surjective _ a
  obtain ⟨v, rfl⟩ := syntacticHom_surjective _ b
  apply syntacticHom_eq_iff.mpr
  rw [syntacticCon_iff]
  intro _ _
  simp

/-- Over any nonempty alphabet `α`, CSLib's syntactic monoid of
`(Set.univ : PlusLanguage α).toLanguage` has at least two elements, separating `[]` from any
nonempty word. -/
theorem nontrivial_syntacticMonoid_toLanguage_univ {α : Type} [Nonempty α] :
    Nontrivial (toLanguage (Set.univ : PlusLanguage α)).SyntacticMonoid := by
  obtain ⟨a⟩ := ‹Nonempty α›
  refine ⟨⟨1, (toLanguage (Set.univ : PlusLanguage α)).homSyntacticMonoid
      (FreeMonoid.of a), fun h => ?_⟩⟩
  have hmyh := (_root_.Language.homSyntacticMonoid_iff_myhillCongruence
    (l := toLanguage (Set.univ : PlusLanguage α)) (x := []) (y := [a])).mp h
  have h0 := hmyh [] []
  simp only [List.nil_append, List.append_nil] at h0
  have ha : [a] ∈ toLanguage (Set.univ : PlusLanguage α) :=
    ⟨FreeSemigroup.of a, Set.mem_univ _, rfl⟩
  exact notMem_nil_toLanguage (Set.univ : PlusLanguage α) (h0.mpr ha)

end MonoidBridge

end PlusLanguage

end Cslib.Language
