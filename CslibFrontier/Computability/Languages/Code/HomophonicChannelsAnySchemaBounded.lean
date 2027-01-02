/-
Copyright (c) 2027 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.ChannelsAnySchemaBoundedCorrecting
public import CslibFrontier.Computability.Languages.Code.HomophonicChannelsAnySchema

/-!
# Homophonic channels for the bounded index sets

Definition 5.3 and Theorem 5.2 of Jürgensen and Konstantinidis [JurgensenKonstantinidis1997,
pp. 543–544] are stated for `η ∈ {*, ω, -ω, ζ, ≤ω, ≤-ω, ≤ζ}`. The modules HomophonicChannels and
HomophonicChannelsAnySchema cover `η ∈ {*, ω, -ω, ζ}`. This file adds the bounded index sets
`η ∈ {≤ω, ≤-ω, ≤ζ}`, for the channel `γ_{g,f}` on word schemata of all index sets
(`FullChannel.generated`) and the `(γ, ≤θ)`-correcting codes of module
ChannelsAnySchemaBoundedCorrecting.

## Main definitions

* `Homophonic.IsUniquelyDecodableOn f S T`: every word schema in `T` is an `f`-encoding of at most
  one word schema in `S`, up to equivalence.
* `Homophonic.IsLeOmegaUniquelyDecodable`, `Homophonic.IsLeNegOmegaUniquelyDecodable`,
  `Homophonic.IsLeZetaUniquelyDecodable`: Definition 5.3 for `η = ≤ω`, `≤-ω` and `≤ζ`, with `X^η`
  and `Y^η` the finite and right-infinite, the finite and left-infinite, and all word schemata.

## Main results

* `Homophonic.isLeOmegaUniquelyDecodable_iff` and its versions for `≤-ω` and `≤ζ`: a relation is
  uniquely `≤θ`-decodable if and only if it is uniquely `θ'`-decodable for every unbounded
  `θ' ≤ θ`. Unique `*`-decodability makes `f` non-erasing (`IsUniquelyDecodable.nil_notMem`), so
  encodings keep the type of the index set and no source schemata of different types compete.
* Theorem 5.2 for `η = ≤ω`:
  `Homophonic.isLeOmegaUniquelyDecodable_iff_exists_isLeOmegaCorrecting`, with the second
  statement `Homophonic.IsLeOmegaUniquelyDecodable.isLeOmegaCorrecting_generated`; the same for
  `≤-ω` and `≤ζ`. They follow from the unbounded cases, since `γ_{g,f}` satisfies `𝒫₀` and the
  bounded correcting codes then split into the unbounded ones
  (`FullChannel.isLeOmegaCorrecting_iff`). Unlike the unbounded cases `ω`, `-ω` and `ζ`, no
  non-erasing hypothesis on `f` is needed: the component `η = *` provides it in both directions.

## References

* [JurgensenKonstantinidis1997] H. Jürgensen and S. Konstantinidis, *Codes*, in Handbook of
  Formal Languages, Vol. 1, Ch. 8, §5.
-/

@[expose] public section

namespace Cslib.Language

open InformationTheory AnySchema FullChannel

variable {α β : Type*} [Inhabited β]

namespace Homophonic

/-! ### Definition 5.3 for the bounded index sets -/

/-- Every word schema in `T` is an `f`-encoding of at most one word schema in `S`, up to
equivalence: the uniqueness condition of [JurgensenKonstantinidis1997, Definition 5.3, p. 543]
for the source schemata `S` and the encodings `T`. -/
def IsUniquelyDecodableOn (f : α → Language β) (S : Set (AnySchema α)) (T : Set (AnySchema β)) :
    Prop :=
  ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ y ∈ T, IsEncoding f x₁ y → IsEncoding f x₂ y → x₁.Equiv x₂

/-- `f` is *uniquely `≤ω`-decodable* [JurgensenKonstantinidis1997, Definition 5.3, p. 543, case
`η = ≤ω`]: every finite or right-infinite word schema is an `f`-encoding of at most one finite or
right-infinite word schema. -/
def IsLeOmegaUniquelyDecodable (f : α → Language β) : Prop :=
  IsUniquelyDecodableOn f (Set.range ofSchema) (Set.range ofSchema)

/-- `f` is *uniquely `≤-ω`-decodable* [JurgensenKonstantinidis1997, Definition 5.3, p. 543, case
`η = ≤-ω`]: every finite or left-infinite word schema is an `f`-encoding of at most one finite or
left-infinite word schema. -/
def IsLeNegOmegaUniquelyDecodable (f : α → Language β) : Prop :=
  IsUniquelyDecodableOn f (Set.range (fun l => ofSchema (.fin l)) ∪ Set.range neg)
    (Set.range (fun l => ofSchema (.fin l)) ∪ Set.range neg)

/-- `f` is *uniquely `≤ζ`-decodable* [JurgensenKonstantinidis1997, Definition 5.3, p. 543, case
`η = ≤ζ`]: every word schema is an `f`-encoding of at most one word schema, up to equivalence. -/
def IsLeZetaUniquelyDecodable (f : α → Language β) : Prop :=
  IsUniquelyDecodableOn f Set.univ Set.univ

variable {f : α → Language β} {g : α → List β}

/-- The type of the index set of a word schema: `*`, `ω`, `-ω` or `ζ`. -/
private def kind {γ : Type*} : AnySchema γ → ℕ
  | ofSchema (.fin _) => 0
  | ofSchema (.inf _) => 1
  | neg _ => 2
  | bi _ => 3

/-- Over a non-erasing relation, an encoding has the type of index set of the encoded schema. -/
private theorem kind_eq_of_isEncoding (hf : ∀ a, [] ∉ f a) {x : AnySchema α} {y : AnySchema β}
    (h : IsEncoding f x y) : kind y = kind x := by
  rcases x with (l | s) | s | x
  · obtain ⟨z, rfl, hz⟩ := h
    have := hz.isFin_iff hf
    rcases z with _ | _ <;> simp_all [kind, WordSchema.IsFin]
  · obtain ⟨z, rfl, hz⟩ := h
    have := hz.isFin_iff hf
    rcases z with _ | _ <;> simp_all [kind, WordSchema.IsFin]
  · obtain ⟨z, rfl, hz⟩ := h
    have := WordSchema.IsEncoding.isFin_iff (f := fun a => (f a).reverse)
      (fun a h0 => hf a h0) hz
    rcases z with _ | _ <;> simp_all [kind, WordSchema.IsFin, reverse]
  · obtain ⟨y', rfl, -⟩ := (isEncoding_bi_iff hf).mp h
    rfl

private theorem equiv_of_isEncoding_fin (h : IsUniquelyDecodable f) {l₁ l₂ : List α}
    {y : AnySchema β} (h₁ : IsEncoding f (ofSchema (.fin l₁)) y)
    (h₂ : IsEncoding f (ofSchema (.fin l₂)) y) :
    (ofSchema (.fin l₁) : AnySchema α).Equiv (ofSchema (.fin l₂)) := by
  obtain ⟨z, rfl, hz⟩ := h₁
  obtain ⟨w, hw, rfl⟩ := WordSchema.isEncoding_fin_iff.mp hz
  obtain ⟨w', hw', e⟩ := WordSchema.isEncoding_fin_iff.mp (isEncoding_ofSchema_iff.mp h₂)
  cases e
  rw [h hw hw']
  exact AnySchema.Equiv.refl _

private theorem isUniquelyDecodable_of_isUniquelyDecodableOn {S : Set (AnySchema α)}
    {T : Set (AnySchema β)} (h : IsUniquelyDecodableOn f S T)
    (hS : ∀ l, ofSchema (.fin l) ∈ S) (hT : ∀ w, ofSchema (.fin w) ∈ T) :
    IsUniquelyDecodable f := fun x₁ x₂ y h₁ h₂ => by
  have := h _ (hS x₁) _ (hS x₂) _ (hT y)
    (isEncoding_ofSchema_iff.mpr (WordSchema.isEncoding_fin_iff.mpr ⟨y, h₁, rfl⟩))
    (isEncoding_ofSchema_iff.mpr (WordSchema.isEncoding_fin_iff.mpr ⟨y, h₂, rfl⟩))
  rw [equiv_iff_eq fun _ => by simp] at this
  injection this with this
  injection this

/-- Unique `≤ω`-decodability is unique `*`- and ω-decodability. -/
theorem isLeOmegaUniquelyDecodable_iff :
    IsLeOmegaUniquelyDecodable f ↔ IsUniquelyDecodable f ∧ IsOmegaUniquelyDecodable f := by
  refine ⟨fun h => ⟨isUniquelyDecodable_of_isUniquelyDecodableOn h (fun l => ⟨_, rfl⟩)
    (fun w => ⟨_, rfl⟩), fun s₁ s₂ t h₁ h₂ => ?_⟩, fun ⟨hu, hω⟩ => ?_⟩
  · have := h _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ (isEncoding_ofSchema_iff.mpr h₁)
      (isEncoding_ofSchema_iff.mpr h₂)
    rw [equiv_iff_eq fun _ => by simp] at this
    injection this with this
    injection this
  rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ _ ⟨y, rfl⟩ h₁ h₂
  have k₁ := kind_eq_of_isEncoding hu.nil_notMem h₁
  have k₂ := kind_eq_of_isEncoding hu.nil_notMem h₂
  rcases x₁ with l₁ | s₁ <;> rcases x₂ with l₂ | s₂ <;> rcases y with w | t <;>
    simp only [kind] at k₁ k₂ <;> try omega
  · exact equiv_of_isEncoding_fin hu h₁ h₂
  · rw [hω (isEncoding_ofSchema_iff.mp h₁) (isEncoding_ofSchema_iff.mp h₂)]
    exact AnySchema.Equiv.refl _

/-- Unique `≤-ω`-decodability is unique `*`- and (−ω)-decodability. -/
theorem isLeNegOmegaUniquelyDecodable_iff :
    IsLeNegOmegaUniquelyDecodable f ↔ IsUniquelyDecodable f ∧ IsNegOmegaUniquelyDecodable f := by
  refine ⟨fun h => ⟨isUniquelyDecodable_of_isUniquelyDecodableOn h (fun l => .inl ⟨_, rfl⟩)
    (fun w => .inl ⟨_, rfl⟩), fun s₁ s₂ t h₁ h₂ => ?_⟩, fun ⟨hu, hn⟩ => ?_⟩
  · have := h _ (.inr ⟨_, rfl⟩) _ (.inr ⟨_, rfl⟩) _ (.inr ⟨_, rfl⟩) h₁ h₂
    rw [equiv_iff_eq fun _ => by simp] at this
    injection this
  rintro x₁ hx₁ x₂ hx₂ y hy h₁ h₂
  have k₁ := kind_eq_of_isEncoding hu.nil_notMem h₁
  have k₂ := kind_eq_of_isEncoding hu.nil_notMem h₂
  rcases hx₁ with ⟨l₁, rfl⟩ | ⟨s₁, rfl⟩ <;> rcases hx₂ with ⟨l₂, rfl⟩ | ⟨s₂, rfl⟩ <;>
    rcases hy with ⟨w, rfl⟩ | ⟨t, rfl⟩ <;> simp only [kind] at k₁ k₂ <;> try omega
  · exact equiv_of_isEncoding_fin hu h₁ h₂
  · rw [hn h₁ h₂]
    exact AnySchema.Equiv.refl _

/-- Unique `≤ζ`-decodability is unique `*`-, ω-, (−ω)- and ζ-decodability. -/
theorem isLeZetaUniquelyDecodable_iff :
    IsLeZetaUniquelyDecodable f ↔ IsUniquelyDecodable f ∧ IsOmegaUniquelyDecodable f ∧
      IsNegOmegaUniquelyDecodable f ∧ IsZetaUniquelyDecodable f := by
  refine ⟨fun h => ⟨isUniquelyDecodable_of_isUniquelyDecodableOn h (fun _ => trivial)
    (fun _ => trivial), fun s₁ s₂ t h₁ h₂ => ?_, fun s₁ s₂ t h₁ h₂ => ?_,
    fun x₁ x₂ y h₁ h₂ => h _ trivial _ trivial _ trivial h₁ h₂⟩, fun ⟨hu, hω, hn, hz⟩ => ?_⟩
  · have := h _ trivial _ trivial _ trivial (isEncoding_ofSchema_iff.mpr h₁)
      (isEncoding_ofSchema_iff.mpr h₂)
    rw [equiv_iff_eq fun _ => by simp] at this
    injection this with this
    injection this
  · have := h _ trivial _ trivial _ trivial h₁ h₂
    rw [equiv_iff_eq fun _ => by simp] at this
    injection this
  rintro x₁ - x₂ - y - h₁ h₂
  have k₁ := kind_eq_of_isEncoding hu.nil_notMem h₁
  have k₂ := kind_eq_of_isEncoding hu.nil_notMem h₂
  rcases x₁ with (l₁ | s₁) | s₁ | x₁ <;> rcases x₂ with (l₂ | s₂) | s₂ | x₂ <;>
    rcases y with (w | t) | t | y <;> simp only [kind] at k₁ k₂ <;> try omega
  · exact equiv_of_isEncoding_fin hu h₁ h₂
  · rw [hω (isEncoding_ofSchema_iff.mp h₁) (isEncoding_ofSchema_iff.mp h₂)]
    exact AnySchema.Equiv.refl _
  · rw [hn h₁ h₂]
    exact AnySchema.Equiv.refl _
  · exact hz h₁ h₂

/-! ### Theorem 5.2 for the bounded index sets -/

private theorem isCorrecting_toChannel_generated_iff (hg : ∀ a, g a ≠ []) {K : Set (List β)} :
    (generated g f).toChannel.IsCorrecting K ↔ (Channel.generated g f).IsCorrecting K := by
  simp only [Channel.IsCorrecting, outputs_toChannel_generated hg]

private theorem isOmegaCorrecting_toChannel_generated_iff (hg : ∀ a, g a ≠ [])
    {K : Set (List β)} :
    (generated g f).toChannel.IsOmegaCorrecting K ↔
      (Channel.generated g f).IsOmegaCorrecting K := by
  simp only [Channel.IsOmegaCorrecting, outputs_toChannel_generated hg]

/-- The component `η = *` of the second statement of Theorem 5.2, for `γ_{g,f}` on all word
schemata. -/
private theorem isCorrecting_generated (hu : IsUniquelyDecodable f) (hg : ∀ a, g a ∈ f a) :
    (generated g f).PreservesFiniteness ∧ Function.Injective g ∧
      (generated g f).IsCorrecting (Set.range g) := by
  have hg0 : ∀ a, g a ≠ [] := fun a h0 => hu.nil_notMem a (h0 ▸ hg a)
  have h₀ := preservesFiniteness_generated hg0 hu.nil_notMem
  obtain ⟨hinj, hc⟩ := hu.isCorrecting_generated hg
  exact ⟨h₀, hinj, (isCorrecting_iff h₀).mpr ((isCorrecting_toChannel_generated_iff hg0).mpr hc)⟩

/-- A `(γ_{g,f}, *)`-correcting code `g(X)` for injective `g` makes `f` uniquely `*`-decodable
and hence non-erasing, so `γ_{g,f}` satisfies `𝒫₀`. -/
private theorem isUniquelyDecodable_of_isCorrecting' (hg : Function.Injective g)
    (hg0 : ∀ a, g a ≠ []) (h : (generated g f).IsCorrecting (Set.range g)) :
    IsUniquelyDecodable f ∧ (generated g f).PreservesFiniteness := by
  have hu := isUniquelyDecodable_of_isCorrecting hg
    ((isCorrecting_toChannel_generated_iff hg0).mp h.toChannel)
  exact ⟨hu, preservesFiniteness_generated hg0 hu.nil_notMem⟩

/-- **[JurgensenKonstantinidis1997, Theorem 5.2]**, second statement, for `η = ≤ω`: if `f` is
uniquely `≤ω`-decodable, then every choice `g ⊆ f` is injective and makes `g(X)` a
`(γ_{g,f}, ≤ω)`-correcting code. -/
theorem IsLeOmegaUniquelyDecodable.isLeOmegaCorrecting_generated
    (h : IsLeOmegaUniquelyDecodable f) (hg : ∀ a, g a ∈ f a) :
    Function.Injective g ∧ (generated g f).IsLeOmegaCorrecting (Set.range g) := by
  obtain ⟨hu, hω⟩ := isLeOmegaUniquelyDecodable_iff.mp h
  obtain ⟨h₀, hinj, hc⟩ := isCorrecting_generated hu hg
  refine ⟨hinj, (isLeOmegaCorrecting_iff h₀).mpr ⟨hc, (isOmegaCorrecting_iff h₀).mpr ?_⟩⟩
  exact (isOmegaCorrecting_toChannel_generated_iff fun a h0 => hu.nil_notMem a (h0 ▸ hg a)).mpr
    (hω.isOmegaCorrecting_generated hu.nil_notMem hg).2

/-- **[JurgensenKonstantinidis1997, Theorem 5.2]**, converse direction, for `η = ≤ω`. -/
theorem isLeOmegaUniquelyDecodable_of_isLeOmegaCorrecting (hg : Function.Injective g)
    (h : (generated g f).IsLeOmegaCorrecting (Set.range g)) : IsLeOmegaUniquelyDecodable f := by
  obtain ⟨hu, h₀⟩ := isUniquelyDecodable_of_isCorrecting' hg (fun a h0 => h.1.1 ⟨a, h0⟩)
    ⟨h.1.isUniquelyDecodable, fun u hu w hw => h.2 u (Set.image_mono Set.subset_union_left hu)
      w (Set.image_mono Set.subset_union_left hw)⟩
  refine isLeOmegaUniquelyDecodable_iff.mpr ⟨hu, isOmegaUniquelyDecodable_of_isOmegaCorrecting hg
    ((isOmegaCorrecting_toChannel_generated_iff fun a h0 => h.1.1 ⟨a, h0⟩).mp ?_)⟩
  exact (isOmegaCorrecting_iff h₀).mp ((isLeOmegaCorrecting_iff h₀).mp h).2

/-- **[JurgensenKonstantinidis1997, Theorem 5.2]** for `η = ≤ω`: a relation `f` with nonempty
images is uniquely `≤ω`-decodable if and only if there is an injective `g` with `g(X)`
`(γ_{g,f}, ≤ω)`-correcting (in particular, an ω-code, which is the same as a `≤ω`-code). -/
theorem isLeOmegaUniquelyDecodable_iff_exists_isLeOmegaCorrecting (hne : ∀ a, (f a).Nonempty) :
    IsLeOmegaUniquelyDecodable f ↔ ∃ g : α → List β, Function.Injective g ∧
      (generated g f).IsLeOmegaCorrecting (Set.range g) := by
  refine ⟨fun h => ?_, fun ⟨g, hg, h⟩ => isLeOmegaUniquelyDecodable_of_isLeOmegaCorrecting hg h⟩
  choose g hg using hne
  exact ⟨g, h.isLeOmegaCorrecting_generated hg⟩

/-- **[JurgensenKonstantinidis1997, Theorem 5.2]**, second statement, for `η = ≤-ω`: if `f` is
uniquely `≤-ω`-decodable, then every choice `g ⊆ f` is injective and makes `g(X)` a
`(γ_{g,f}, ≤-ω)`-correcting code. -/
theorem IsLeNegOmegaUniquelyDecodable.isLeNegOmegaCorrecting_generated
    (h : IsLeNegOmegaUniquelyDecodable f) (hg : ∀ a, g a ∈ f a) :
    Function.Injective g ∧ (generated g f).IsLeNegOmegaCorrecting (Set.range g) := by
  obtain ⟨hu, hn⟩ := isLeNegOmegaUniquelyDecodable_iff.mp h
  obtain ⟨h₀, hinj, hc⟩ := isCorrecting_generated hu hg
  exact ⟨hinj, (isLeNegOmegaCorrecting_iff h₀).mpr
    ⟨hc, (hn.isNegOmegaCorrecting_generated hu.nil_notMem hg).2⟩⟩

/-- **[JurgensenKonstantinidis1997, Theorem 5.2]**, converse direction, for `η = ≤-ω`. -/
theorem isLeNegOmegaUniquelyDecodable_of_isLeNegOmegaCorrecting (hg : Function.Injective g)
    (h : (generated g f).IsLeNegOmegaCorrecting (Set.range g)) :
    IsLeNegOmegaUniquelyDecodable f := by
  obtain ⟨hu, h₀⟩ := isUniquelyDecodable_of_isCorrecting' hg (fun a h0 => h.1.1 ⟨a, h0⟩)
    ⟨h.1.isUniquelyDecodable, fun u hu w hw => h.2 u (.inl hu) w (.inl hw)⟩
  refine isLeNegOmegaUniquelyDecodable_iff.mpr ⟨hu, isNegOmegaUniquelyDecodable_iff.mpr ?_⟩
  exact isOmegaUniquelyDecodable_of_isOmegaCorrecting (g := fun a => (g a).reverse)
    (fun a b hab => hg (List.reverse_injective hab))
    (isNegOmegaCorrecting_generated_iff.mp ((isLeNegOmegaCorrecting_iff h₀).mp h).2)

/-- **[JurgensenKonstantinidis1997, Theorem 5.2]** for `η = ≤-ω`: a relation `f` with nonempty
images is uniquely `≤-ω`-decodable if and only if there is an injective `g` with `g(X)`
`(γ_{g,f}, ≤-ω)`-correcting (in particular, a (−ω)-code, which is the same as a `≤-ω`-code). -/
theorem isLeNegOmegaUniquelyDecodable_iff_exists_isLeNegOmegaCorrecting
    (hne : ∀ a, (f a).Nonempty) :
    IsLeNegOmegaUniquelyDecodable f ↔ ∃ g : α → List β, Function.Injective g ∧
      (generated g f).IsLeNegOmegaCorrecting (Set.range g) := by
  refine ⟨fun h => ?_, fun ⟨g, hg, h⟩ =>
    isLeNegOmegaUniquelyDecodable_of_isLeNegOmegaCorrecting hg h⟩
  choose g hg using hne
  exact ⟨g, h.isLeNegOmegaCorrecting_generated hg⟩

/-- **[JurgensenKonstantinidis1997, Theorem 5.2]**, second statement, for `η = ≤ζ`: if `f` is
uniquely `≤ζ`-decodable, then every choice `g ⊆ f` is injective and makes `g(X)` a
`(γ_{g,f}, ≤ζ)`-correcting code. -/
theorem IsLeZetaUniquelyDecodable.isLeZetaCorrecting_generated
    (h : IsLeZetaUniquelyDecodable f) (hg : ∀ a, g a ∈ f a) :
    Function.Injective g ∧ (generated g f).IsLeZetaCorrecting (Set.range g) := by
  obtain ⟨hu, hω, hn, hz⟩ := isLeZetaUniquelyDecodable_iff.mp h
  obtain ⟨h₀, hinj, hc⟩ := isCorrecting_generated hu hg
  refine ⟨hinj, (isLeZetaCorrecting_iff h₀).mpr ⟨hc, (isOmegaCorrecting_iff h₀).mpr ?_,
    (hn.isNegOmegaCorrecting_generated hu.nil_notMem hg).2,
    (hz.isZetaCorrecting_generated hu.nil_notMem hg).2⟩⟩
  exact (isOmegaCorrecting_toChannel_generated_iff fun a h0 => hu.nil_notMem a (h0 ▸ hg a)).mpr
    (hω.isOmegaCorrecting_generated hu.nil_notMem hg).2

/-- **[JurgensenKonstantinidis1997, Theorem 5.2]**, converse direction, for `η = ≤ζ`. -/
theorem isLeZetaUniquelyDecodable_of_isLeZetaCorrecting (hg : Function.Injective g)
    (h : (generated g f).IsLeZetaCorrecting (Set.range g)) : IsLeZetaUniquelyDecodable f := by
  obtain ⟨hu, h₀⟩ := isUniquelyDecodable_of_isCorrecting' hg
    (fun a h0 => h.1.isOmegaCode.1 ⟨a, h0⟩) ⟨h.1.isOmegaCode.isUniquelyDecodable,
      fun u hu w hw => h.2 u (.inl (.inl (Set.image_mono Set.subset_union_left hu))) w
        (.inl (.inl (Set.image_mono Set.subset_union_left hw)))⟩
  obtain ⟨-, hω, hn, hz⟩ := (isLeZetaCorrecting_iff h₀).mp h
  refine isLeZetaUniquelyDecodable_iff.mpr ⟨hu, isOmegaUniquelyDecodable_of_isOmegaCorrecting hg
    ((isOmegaCorrecting_toChannel_generated_iff fun a h0 => h.1.isOmegaCode.1 ⟨a, h0⟩).mp
      ((isOmegaCorrecting_iff h₀).mp hω)),
    isNegOmegaUniquelyDecodable_iff.mpr ?_, isZetaUniquelyDecodable_of_isZetaCorrecting hg hz⟩
  exact isOmegaUniquelyDecodable_of_isOmegaCorrecting (g := fun a => (g a).reverse)
    (fun a b hab => hg (List.reverse_injective hab)) (isNegOmegaCorrecting_generated_iff.mp hn)

/-- **[JurgensenKonstantinidis1997, Theorem 5.2]** for `η = ≤ζ`: a relation `f` with nonempty
images is uniquely `≤ζ`-decodable if and only if there is an injective `g` with `g(X)`
`(γ_{g,f}, ≤ζ)`-correcting (in particular, a ζ-code, which is the same as a `≤ζ`-code). -/
theorem isLeZetaUniquelyDecodable_iff_exists_isLeZetaCorrecting (hne : ∀ a, (f a).Nonempty) :
    IsLeZetaUniquelyDecodable f ↔ ∃ g : α → List β, Function.Injective g ∧
      (generated g f).IsLeZetaCorrecting (Set.range g) := by
  refine ⟨fun h => ?_, fun ⟨g, hg, h⟩ => isLeZetaUniquelyDecodable_of_isLeZetaCorrecting hg h⟩
  choose g hg using hne
  exact ⟨g, h.isLeZetaCorrecting_generated hg⟩

end Homophonic

end Cslib.Language
