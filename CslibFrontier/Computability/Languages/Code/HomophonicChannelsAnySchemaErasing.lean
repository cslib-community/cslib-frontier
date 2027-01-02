/-
Copyright (c) 2027 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.AnySchemaPlacement
public import CslibFrontier.Computability.Languages.Code.HomophonicChannelsAnySchema

/-!
# Encodings of bi-infinite word schemata over erasing relations

Definition 5.1 of Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, p. 541] takes a
relation `f ⊆ X × Y*`, which may relate a symbol to the empty word: `y` is an `f`-encoding of `x`
if `y` has a factorization `φ` with `I_φ = I_x` and `(x(i), φ(i)) ∈ f`. For a bi-infinite `x` the
concatenation `[φ]` is then bi-infinite, right-infinite, left-infinite or finite, depending on
which factors are empty. `AnySchema.IsEncoding` (module HomophonicChannelsAnySchema) encodes a
bi-infinite schema by the bi-infinite concatenations `zetaFlatten φ` only, which is faithful for
non-erasing relations. This file gives the definition for all relations, through placements of
the factors (`AnySchema.IsPlacement`, which allows empty factors), and the channel `γ_{g,f}` of
Definition 5.2 built from it.

`AnySchema.IsEncoding` and `FullChannel.generated` are kept unchanged, as Proposition 5.1 and
Theorem 5.2 are stated and proved for them; the bridge theorems below show that they agree with
the definitions of this file for non-erasing relations, which is the setting of Definition 5.2
(`f ⊆ X × Y⁺`) whenever `g(X)` contains no empty word, in particular in Proposition 5.1 and
Theorem 5.2, where `g(X)` is a ζ-code or an `η`-code.

## Main definitions

* `AnySchema.IsPlacementEncoding f x y`: `y` is an `f`-encoding of `x` (Definition 5.1) for word
  schemata of all index sets and arbitrary relations `f ⊆ X × Y*`. It is `AnySchema.IsEncoding`
  on finite, right-infinite and left-infinite `x`; a bi-infinite `x` is encoded by every word
  schema `y` at some time of which the factors `φ(i)`, `i ∈ ℤ`, are placed one after the other.
* `FullChannel.placementGenerated g f`: the channel `γ_{g,f}` (Definition 5.2) for arbitrary
  maps `g : X → Y*` and relations `f`, built from `AnySchema.IsPlacementEncoding`.

## Main results

* `AnySchema.isPlacementEncoding_iff_isEncoding` and
  `FullChannel.placementGenerated_eq_generated`: for non-erasing `f` (and `g`) the definitions
  agree with `AnySchema.IsEncoding` and `FullChannel.generated`. The core is
  `AnySchema.exists_isPlacement_iff_zetaFlatten`: nonempty factors are placed exactly in the
  schemata equivalent to `zetaFlatten φ`.
* `AnySchema.isPlacementEncoding_bi_nil`: over a relation that relates every symbol to the empty
  word, the empty word is an encoding of every bi-infinite schema, unlike for
  `AnySchema.IsEncoding` (`AnySchema.not_isEncoding_bi_nil`).
* `FullChannel.bi_mem_outputs_placementGenerated_nil`: if `g(a)` is empty and `f` relates `a`
  to a nonempty word, `γ_{g,f}` takes the empty input to a bi-infinite output. Hence this channel
  violates `𝒫₀` (`FullChannel.not_preservesFiniteness_placementGenerated`) and differs from
  `FullChannel.generated g f` (`FullChannel.placementGenerated_ne_generated`). This is the
  situation `λ ∈ K` that Definition 5.2 allows and Proposition 5.1 excludes.

The proofs are ours; the chapter states Definitions 5.1 and 5.2 without discussing erasing
factors of bi-infinite schemata.

## References

* [JurgensenKonstantinidis1997] H. Jürgensen and S. Konstantinidis, *Codes*, in Handbook of
  Formal Languages, Vol. 1, Ch. 8, §5.
-/

@[expose] public section

namespace Cslib.Language

open InformationTheory

variable {α β : Type*} [Inhabited β]

namespace AnySchema

/-- `y` is an *`f`-encoding* of `x` [JurgensenKonstantinidis1997, Definition 5.1, p. 541], for
word schemata of all index sets and arbitrary relations `f ⊆ X × Y*` (given as a map into
languages). For finite, right-infinite and left-infinite `x` this is `IsEncoding`. A bi-infinite
`x` is encoded by `y` if there are words `φ(i) ∈ f(x(i))`, `i ∈ ℤ`, placed one after the other
in `y` at some time: the concatenation `[φ]` up to equivalence, which is finite or one-sided when
all factors, or all factors on one side, are empty. -/
def IsPlacementEncoding (f : α → Language β) : AnySchema α → AnySchema β → Prop
  | ofSchema x, y => IsEncoding f (ofSchema x) y
  | neg s, y => IsEncoding f (neg s) y
  | bi x, y => ∃ φ : ℤ → List β, (∀ i, φ i ∈ f (x i)) ∧
      ∃ c : ℤ → ℤ, ∃ t : ℤ, IsPlacement φ Set.univ c (y.toInst t)

variable {f : α → Language β}

/-- Nonempty factors `φ(i)`, `i ∈ ℤ`, are placed in a word schema exactly when it is equivalent
to their bi-infinite concatenation `zetaFlatten φ`. -/
theorem exists_isPlacement_iff_zetaFlatten {φ : ℤ → List β} (hφ : ∀ i, φ i ≠ [])
    {y : AnySchema β} : (∃ c : ℤ → ℤ, ∃ t : ℤ, IsPlacement φ Set.univ c (y.toInst t)) ↔
      ∃ y' : ℤ → β, y = bi y' ∧ ∃ j : ℤ, ∀ i, zetaFlatten φ i = y' (j + i) := by
  obtain ⟨c₀, h₀⟩ := exists_isPlacement_flatten_bi φ
  rw [flatten_bi hφ] at h₀
  have h₀' : IsPlacement φ Set.univ c₀ ((bi (zetaFlatten φ)).toInst 0) :=
    h₀.congr fun k _ => by simp [get, toInst]
  constructor
  · rintro ⟨c, t, h⟩
    have e : y.toInst t = (bi (zetaFlatten φ)).toInst (c 0 - c₀ 0) := funext fun p => by
      rw [h.eq_shift h₀' (Set.mem_univ 0) p]
      simp only [toInst, sub_zero]
    have hE := (equiv_of_toInst_eq e).symm
    rcases y with _ | _ | y'
    · cases hE
    · cases hE
    · exact ⟨y', rfl, hE⟩
  · rintro ⟨y', rfl, j, hj⟩
    have e : (bi y').toInst (-j) = (bi (zetaFlatten φ)).toInst 0 := funext fun p => by
      simp only [toInst, sub_zero, hj p, sub_neg_eq_add, add_comm p j]
    exact ⟨c₀, -j, e ▸ h₀'⟩

/-- For a non-erasing relation, `IsPlacementEncoding` is `IsEncoding`. -/
theorem isPlacementEncoding_iff_isEncoding (hf : ∀ a, [] ∉ f a) {x : AnySchema α}
    {y : AnySchema β} : IsPlacementEncoding f x y ↔ IsEncoding f x y := by
  rcases x with x | s | x
  · exact Iff.rfl
  · exact Iff.rfl
  constructor
  · rintro ⟨φ, hφ, hp⟩
    obtain ⟨y', rfl, j, hj⟩ :=
      (exists_isPlacement_iff_zetaFlatten fun i h0 => hf _ (h0 ▸ hφ i)).mp hp
    exact ⟨y', rfl, φ, hφ, j, hj⟩
  · rintro ⟨y', rfl, φ, hφ, j, hj⟩
    exact ⟨φ, hφ, (exists_isPlacement_iff_zetaFlatten fun i h0 => hf _ (h0 ▸ hφ i)).mpr
      ⟨y', rfl, j, hj⟩⟩

/-- If every symbol of a bi-infinite schema `x` is related to the empty word, the empty word is
an `f`-encoding of `x`. -/
theorem isPlacementEncoding_bi_nil {x : ℤ → α} (h : ∀ i, [] ∈ f (x i)) :
    IsPlacementEncoding f (bi x) nil := by
  refine ⟨fun _ => [], h, fun _ => 0, 0, ?_⟩
  have e : (nil : AnySchema β).toInst 0 = fun _ => none := funext fun p => by
    by_cases hp : 0 ≤ p <;> simp [toInst, hp]
  exact e ▸ IsPlacement.of_forall_nil Set.ordConnected_univ (fun _ _ => rfl) 0

/-- `IsEncoding` never encodes a bi-infinite schema by the empty word. -/
theorem not_isEncoding_bi_nil {x : ℤ → α} : ¬IsEncoding f (bi x) nil := by
  rintro ⟨y', h, -⟩
  cases h

end AnySchema

open AnySchema

namespace FullChannel

/-- The channel `γ_{g,f}` generated by `g` and `f` [JurgensenKonstantinidis1997, Definition 5.2,
p. 542], on word schemata of all index sets, for any map `g : X → Y*` (the empty word may be a
code word) and any relation `f`: `([y', n'] | [y, n])` belongs to it if `y` is the `g`-encoding
and `y'` is an `f`-encoding of the same source message `x`, in the sense of
`IsPlacementEncoding`. -/
def placementGenerated (g : α → List β) (f : α → Language β) : FullChannel β := fun y' y =>
  ∃ x : AnySchema α, ∃ w w' : AnySchema β, ∃ n n' : ℤ, y = w.atTime n ∧ y' = w'.atTime n' ∧
    IsPlacementEncoding (fun a => {g a}) x w ∧ IsPlacementEncoding f x w'

variable {g : α → List β} {f : α → Language β}

/-- For non-erasing `g` and `f`, `placementGenerated g f` is the channel `generated g f` of
module HomophonicChannelsAnySchema. -/
theorem placementGenerated_eq_generated (hg : ∀ a, g a ≠ []) (hf : ∀ a, [] ∉ f a) :
    placementGenerated g f = generated g f := by
  have hg' : ∀ a, [] ∉ ({g a} : Language β) := fun a h0 =>
    hg a (Set.mem_singleton_iff.mp h0).symm
  funext y' y
  simp only [placementGenerated, generated, isPlacementEncoding_iff_isEncoding hg',
    isPlacementEncoding_iff_isEncoding hf]

/-- If `g(a)` is empty and `f` relates `a` to a nonempty word `w`, then `γ_{g,f}` takes the empty
input (the `g`-encoding of the bi-infinite word `⋯aaa⋯`) to the bi-infinite output `⋯www⋯`. -/
theorem bi_mem_outputs_placementGenerated_nil {a : α} (hg : g a = []) {w : List β} (hw : w ∈ f a)
    (hw0 : w ≠ []) : bi (zetaFlatten fun _ => w) ∈ (placementGenerated g f).outputs nil :=
  ⟨0, 0, bi fun _ => a, nil, _, 0, 0, rfl, rfl,
    isPlacementEncoding_bi_nil fun _ => (Set.mem_singleton_iff.mpr hg.symm),
    fun _ => w, fun _ => hw, (exists_isPlacement_iff_zetaFlatten fun _ => hw0).mpr
      ⟨_, rfl, 0, fun i => by rw [zero_add]⟩⟩

/-- If `g(a)` is empty and `f` relates `a` to a nonempty word, `γ_{g,f}` violates `𝒫₀`. -/
theorem not_preservesFiniteness_placementGenerated {a : α} (hg : g a = []) {w : List β}
    (hw : w ∈ f a) (hw0 : w ≠ []) : ¬(placementGenerated g f).PreservesFiniteness := fun h =>
  h _ _ (bi_mem_outputs_placementGenerated_nil hg hw hw0)

/-- `generated g f` takes the empty input to no bi-infinite output. -/
theorem bi_not_mem_outputs_generated_nil (y : ℤ → β) : bi y ∉ (generated g f).outputs nil := by
  intro h
  obtain ⟨x, hx, hx'⟩ := mem_outputs_generated.mp h
  obtain ⟨x', rfl⟩ := hx'.exists_bi
  exact not_isEncoding_bi_nil hx

/-- If `g(a)` is empty and `f` relates `a` to a nonempty word, `placementGenerated g f` is not
`generated g f`: Definition 5.2 with `λ ∈ K` on bi-infinite messages is not modelled by
`generated`. -/
theorem placementGenerated_ne_generated {a : α} (hg : g a = []) {w : List β} (hw : w ∈ f a)
    (hw0 : w ≠ []) : placementGenerated g f ≠ generated g f := fun h =>
  bi_not_mem_outputs_generated_nil _ (h ▸ bi_mem_outputs_placementGenerated_nil hg hw hw0)

end FullChannel

end Cslib.Language
