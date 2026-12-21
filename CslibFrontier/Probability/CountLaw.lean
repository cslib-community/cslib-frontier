/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.FinDist
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Laws of functions of a uniform finite random variable, by counting

A function `f : Ω → α` of a uniformly distributed `ω` in a finite type `Ω` has a law, given here by
the counts `lawCount f a`, the number of `ω` with `f ω = a`. Two such functions, on possibly
different spaces, have the same law (`Cslib.Probability.SameLaw`) when their counts agree after
normalising by the sizes of the spaces, and `f` is uniform (`Cslib.Probability.IsUniform`) when
every value has the same count. Everything is a statement about natural numbers, so a law of a
small view can be checked by `decide`; `Cslib.Probability.sameLaw_iff_map_uniform_eq` identifies
`SameLaw` with the equality of the pushforwards `Cslib.Probability.FinDist.map` of the uniform
distributions, so `Cslib.Probability.FinDist.tvDist` and its lemmas apply.

**Resampling one coordinate.** A lens (`Cslib.Probability.Lens`) picks a coordinate `x` of `ω`
with the usual laws; `(ω, x) ↦ (set ω x, get ω)` is a bijection of `Ω × X`
(`Cslib.Probability.Lens.swap`), so resampling the coordinate does not change a law
(`Cslib.Probability.sameLaw_lens`). This is how conditioning is done below: a function that does
not read the coordinate is fixed while the coordinate varies.

## Main definitions

* `Cslib.Probability.lawCount`, `Cslib.Probability.SameLaw`, `Cslib.Probability.IsUniform`.
* `Cslib.Probability.LawIndep`: a family of functions `V s` whose law does not depend on `s`.
* `Cslib.Probability.Lens`.

## Main results

* `Cslib.Probability.SameLaw.map`: functions of variables with equal laws have equal laws (data
  processing), for any value type with decidable equality.
* `Cslib.Probability.sameLaw_prodMap`: pairs of independent parts with equal laws part by part
  have equal laws.
* `Cslib.Probability.IsUniform.sameLaw_comp`: a function of a uniform input has its fresh law.
* `Cslib.Probability.sameLaw_prod_of_forall`: fibrewise equal laws give equal joint laws.
* `Cslib.Probability.isUniform_pair_lens`: if `f` is uniform and does not read a coordinate, and
  `g` is uniform in that coordinate for every value of the others, then `(f, g)` is uniform.
* `Cslib.Probability.isUniform_add_diag`: a bijective image plus a conditionally uniform element
  of an injective image of a group is uniform.
* `Cslib.Probability.LawIndep.map`, `Cslib.Probability.LawIndep.prod`: functions and independent
  pairs of families with secret-independent laws.
* `Cslib.Probability.sameLaw_iff_map_uniform_eq`: the bridge to `Cslib.Probability.FinDist`.
-/

@[expose] public section

namespace Cslib.Probability

open Finset

variable {Ω Ω' Ω'' X Y α β γ : Type*}

section Count

variable [Fintype Ω] [Fintype Ω'] [Fintype Ω''] [DecidableEq α]

/-- The number of outcomes `ω` with `f ω = a`: the law of `f` under the uniform distribution on
`Ω`, not normalised. -/
def lawCount (f : Ω → α) (a : α) : ℕ := (univ.filter fun ω => f ω = a).card

theorem lawCount_eq_sum (f : Ω → α) (a : α) :
    lawCount f a = ∑ ω, if f ω = a then 1 else 0 := by
  unfold lawCount
  rw [Finset.card_filter]

theorem lawCount_le_card (f : Ω → α) (a : α) : lawCount f a ≤ Fintype.card Ω :=
  Finset.card_filter_le _ _

/-- Precomposing with a bijection does not change the counts. -/
theorem lawCount_comp_equiv (e : Ω' ≃ Ω) (f : Ω → α) (a : α) :
    lawCount (fun ω' => f (e ω')) a = lawCount f a := by
  rw [lawCount_eq_sum, lawCount_eq_sum]
  exact e.sum_comp (fun ω => if f ω = a then 1 else 0)

theorem sum_lawCount [Fintype α] (f : Ω → α) : ∑ a, lawCount f a = Fintype.card Ω := by
  simp only [lawCount_eq_sum]
  rw [Finset.sum_comm]
  simp

/-- The counts of a function of `f`, as a sum over any finite set containing the values of `f`. -/
theorem lawCount_comp_finset [DecidableEq γ] (V : α → γ) (f : Ω → α) (c : γ) (S : Finset α)
    (hS : ∀ ω, f ω ∈ S) :
    lawCount (fun ω => V (f ω)) c = ∑ a ∈ S, if V a = c then lawCount f a else 0 := by
  unfold lawCount
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := S) (fun ω _ => hS ω)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.filter_filter]
  split_ifs with h
  · congr 1
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h' => h'.2, fun h' => ⟨h' ▸ h, h'⟩⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ω - ⟨h1, rfl⟩
    exact h h1

/-- The counts of a product of two functions on a product space. -/
theorem lawCount_prodMap [DecidableEq β] (f : Ω → α) (g : Ω' → β) (a : α) (b : β) :
    lawCount (fun p : Ω × Ω' => (f p.1, g p.2)) (a, b) = lawCount f a * lawCount g b := by
  simp only [lawCount_eq_sum, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun ω' _ => ?_
  by_cases h1 : f ω = a <;> by_cases h2 : g ω' = b <;> simp [h1, h2]

/-- The counts of a function on a product space, summed over the first factor. -/
theorem lawCount_prod (F : Ω × Ω' → α) (a : α) :
    lawCount F a = ∑ ω, lawCount (fun ω' => F (ω, ω')) a := by
  simp only [lawCount_eq_sum, Fintype.sum_prod_type]

/-! ### Same law -/

/-- `f` and `g` (each of a uniform input) have the same law. Normalising by cross-multiplication
makes a function on an empty space have the same law as every function
(`Cslib.Probability.sameLaw_of_isEmpty`); the statements below assume nonempty spaces only where
that matters. -/
def SameLaw (f : Ω → α) (g : Ω' → α) : Prop :=
  ∀ a, lawCount f a * Fintype.card Ω' = lawCount g a * Fintype.card Ω

theorem SameLaw.refl (f : Ω → α) : SameLaw f f := fun _ => rfl

/-- A function on an empty space has the same law as every function. -/
theorem sameLaw_of_isEmpty [IsEmpty Ω] (f : Ω → α) (g : Ω' → α) : SameLaw f g := fun a => by
  simp [lawCount]

theorem SameLaw.symm {f : Ω → α} {g : Ω' → α} (h : SameLaw f g) : SameLaw g f :=
  fun a => (h a).symm

theorem SameLaw.trans [Nonempty Ω'] {f : Ω → α} {g : Ω' → α} {k : Ω'' → α}
    (h₁ : SameLaw f g) (h₂ : SameLaw g k) : SameLaw f k := by
  intro a
  have hpos : 0 < Fintype.card Ω' := Fintype.card_pos
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc lawCount f a * Fintype.card Ω'' * Fintype.card Ω'
      = (lawCount f a * Fintype.card Ω') * Fintype.card Ω'' := by ring
    _ = (lawCount g a * Fintype.card Ω) * Fintype.card Ω'' := by rw [h₁ a]
    _ = (lawCount g a * Fintype.card Ω'') * Fintype.card Ω := by ring
    _ = (lawCount k a * Fintype.card Ω') * Fintype.card Ω := by rw [h₂ a]
    _ = lawCount k a * Fintype.card Ω * Fintype.card Ω' := by ring

/-- On one space, equal laws are equal counts. -/
theorem sameLaw_iff_lawCount_eq {f g : Ω → α} : SameLaw f g ↔ ∀ a, lawCount f a = lawCount g a := by
  refine ⟨fun h a => ?_, fun h a => by rw [h a]⟩
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h0 | hpos
  · have hf := lawCount_le_card f a
    have hg := lawCount_le_card g a
    omega
  · exact Nat.eq_of_mul_eq_mul_right hpos (h a)

/-- **Data processing**: functions of variables with equal laws have equal laws. -/
theorem SameLaw.map [DecidableEq γ] {f : Ω → α} {g : Ω' → α} (h : SameLaw f g) (V : α → γ) :
    SameLaw (fun ω => V (f ω)) (fun ω' => V (g ω')) := by
  intro c
  let S := Finset.univ.image f ∪ Finset.univ.image g
  rw [lawCount_comp_finset V f c S (fun ω => by simp [S]),
    lawCount_comp_finset V g c S (fun ω => by simp [S]), Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · exact h a
  · simp

/-- Precomposing with a bijection does not change the law. -/
theorem sameLaw_comp_equiv (e : Ω' ≃ Ω) (f : Ω → α) : SameLaw (fun ω' => f (e ω')) f := by
  intro a
  rw [lawCount_comp_equiv, Fintype.card_congr e]

/-- **Fibrewise equal laws give equal joint laws**: if for every `u` the laws of `F u` and
`F' u` agree, so do the laws of `(u, y) ↦ F u y` and `(u, y') ↦ F' u y'`. -/
theorem sameLaw_prod_of_forall [Fintype Y] {F : Ω → Ω' → α} {F' : Ω → Y → α}
    (h : ∀ u, SameLaw (F u) (F' u)) :
    SameLaw (fun p : Ω × Ω' => F p.1 p.2) (fun p : Ω × Y => F' p.1 p.2) := by
  intro a
  rw [lawCount_prod, lawCount_prod, Fintype.card_prod, Fintype.card_prod, Finset.sum_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  have := h u a
  calc lawCount (fun y => F u y) a * (Fintype.card Ω * Fintype.card Y)
      = (lawCount (F u) a * Fintype.card Y) * Fintype.card Ω := by ring
    _ = (lawCount (F' u) a * Fintype.card Ω') * Fintype.card Ω := by rw [this]
    _ = lawCount (fun y => F' u y) a * (Fintype.card Ω * Fintype.card Ω') := by ring

/-- A variable that is not read does not change the law. -/
theorem sameLaw_snd (F : Ω → α) : SameLaw (fun p : Ω' × Ω => F p.2) F := by
  intro a
  have : lawCount (fun p : Ω' × Ω => F p.2) a = Fintype.card Ω' * lawCount F a := by
    rw [lawCount_prod]
    simp
  rw [this, Fintype.card_prod]
  ring

section Pair

variable {Ω₁ Ω₂ Ω₁' Ω₂' : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype Ω₁'] [Fintype Ω₂']
  [DecidableEq β]

/-- **Independent parts**: if `f` and `f'`, and `g` and `g'`, have equal laws, so have the pairs
`(f, g)` and `(f', g')` of independent parts (on product spaces). -/
theorem sameLaw_prodMap {f : Ω₁ → α} {f' : Ω₁' → α} {g : Ω₂ → β} {g' : Ω₂' → β}
    (hf : SameLaw f f') (hg : SameLaw g g') :
    SameLaw (fun p : Ω₁ × Ω₂ => (f p.1, g p.2)) (fun p : Ω₁' × Ω₂' => (f' p.1, g' p.2)) := by
  rintro ⟨a, b⟩
  rw [lawCount_prodMap, lawCount_prodMap, Fintype.card_prod, Fintype.card_prod]
  calc lawCount f a * lawCount g b * (Fintype.card Ω₁' * Fintype.card Ω₂')
      = (lawCount f a * Fintype.card Ω₁') * (lawCount g b * Fintype.card Ω₂') := by ring
    _ = (lawCount f' a * Fintype.card Ω₁) * (lawCount g' b * Fintype.card Ω₂) := by
        rw [hf a, hg b]
    _ = lawCount f' a * lawCount g' b * (Fintype.card Ω₁ * Fintype.card Ω₂) := by ring

end Pair

/-! ### Uniform functions -/

/-- `f` is uniform: every value has the same count. Every function on an empty space is uniform
(`Cslib.Probability.isUniform_of_isEmpty`). -/
def IsUniform [Fintype α] (f : Ω → α) : Prop :=
  ∀ a, lawCount f a * Fintype.card α = Fintype.card Ω

theorem isUniform_of_isEmpty [Fintype α] [IsEmpty Ω] (f : Ω → α) : IsUniform f := fun a => by
  simp [lawCount]

theorem lawCount_id [Fintype α] (a : α) : lawCount (fun x : α => x) a = 1 := by
  simp [lawCount, Finset.filter_eq']

theorem isUniform_id [Fintype α] : IsUniform fun x : α => x := fun a => by
  rw [lawCount_id, one_mul]

theorem isUniform_iff_sameLaw [Fintype α] (f : Ω → α) :
    IsUniform f ↔ SameLaw f (fun a : α => a) := by
  simp [IsUniform, SameLaw, lawCount_id]

/-- **A function of a uniform input has its fresh law.** -/
theorem IsUniform.sameLaw_comp [Fintype α] [DecidableEq γ] {f : Ω → α} (hf : IsUniform f)
    (V : α → γ) : SameLaw (fun ω => V (f ω)) V :=
  ((isUniform_iff_sameLaw f).1 hf).map V

theorem isUniform_equiv [Fintype α] (e : Ω ≃ α) : IsUniform e := by
  intro a
  have := lawCount_comp_equiv e (fun x : α => x) a
  simp [this, lawCount_id, Fintype.card_congr e]

theorem IsUniform.comp [Fintype α] [Fintype β] [DecidableEq β] {f : Ω → α}
    {π : α → β} (hf : IsUniform f) (hπ : IsUniform π) : IsUniform fun ω => π (f ω) := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · exact isUniform_of_isEmpty _
  obtain ⟨ω⟩ := hΩ
  have : Nonempty α := ⟨f ω⟩
  exact (isUniform_iff_sameLaw _).2 ((hf.sameLaw_comp π).trans ((isUniform_iff_sameLaw π).1 hπ))

theorem IsUniform.comp_equiv [Fintype α] {f : Ω → α} (hf : IsUniform f) (e : Ω' ≃ Ω) :
    IsUniform fun ω' => f (e ω') := by
  intro a
  rw [lawCount_comp_equiv, hf a, Fintype.card_congr e]

theorem IsUniform.map_equiv [Fintype α] [Fintype β] [DecidableEq β] {f : Ω → α}
    (hf : IsUniform f) (e : α ≃ β) : IsUniform fun ω => e (f ω) :=
  hf.comp (isUniform_equiv e)

theorem IsUniform.prodMap [Fintype α] [Fintype β] [DecidableEq β] {f : Ω → α} {g : Ω' → β}
    (hf : IsUniform f) (hg : IsUniform g) : IsUniform fun p : Ω × Ω' => (f p.1, g p.2) := by
  rintro ⟨a, b⟩
  rw [lawCount_prodMap, Fintype.card_prod, Fintype.card_prod, ← hf a, ← hg b]
  ring

theorem isUniform_fst [Fintype α] [Fintype β] : IsUniform fun p : α × β => p.1 := by
  intro a
  have : lawCount (fun p : α × β => p.1) a = Fintype.card β := by
    rw [lawCount_prod]
    simp [lawCount_eq_sum, Finset.sum_ite_eq']
  rw [this, Fintype.card_prod, mul_comm]

omit [DecidableEq α] in
theorem isUniform_snd [Fintype α] [Fintype β] [DecidableEq β] :
    IsUniform fun p : α × β => p.2 := by
  intro b
  have : lawCount (fun p : α × β => p.2) b = Fintype.card α := by
    rw [lawCount_prod]
    simp [lawCount_id]
  rw [this, Fintype.card_prod]

end Count

/-! ### Secret-independent laws -/

/-- **A secret-independent law**: under uniform randomness `r`, the view `V s r` has the same law
for every secret `s`, i.e. every value is taken equally often. -/
def LawIndep {σ R α : Type*} [Fintype R] [DecidableEq α] (V : σ → R → α) : Prop :=
  ∀ s s' a, lawCount (V s) a = lawCount (V s') a

/-- A secret-independent law is the same law (`Cslib.Probability.SameLaw`) for every two secrets. -/
theorem lawIndep_iff_sameLaw {σ R α : Type*} [Fintype R] [DecidableEq α] {V : σ → R → α} :
    LawIndep V ↔ ∀ s s', SameLaw (V s) (V s') := by
  simp only [LawIndep, sameLaw_iff_lawCount_eq]

/-- **A function of a view with a secret-independent law has one.** -/
theorem LawIndep.map {σ R α β : Type*} [Fintype R] [DecidableEq α] [DecidableEq β]
    {V : σ → R → α} (h : LawIndep V) (f : α → β) : LawIndep fun s r => f (V s r) :=
  lawIndep_iff_sameLaw.2 fun s s' => (lawIndep_iff_sameLaw.1 h s s').map f

/-- **Independent parts with secret-independent laws** give a pair with a secret-independent law,
the secret being the pair of the parts' secrets and the randomness the pair of their (independent,
uniform) randomness. -/
theorem LawIndep.prod {σ₁ σ₂ R₁ R₂ α β : Type*} [Fintype R₁] [Fintype R₂] [DecidableEq α]
    [DecidableEq β] {V₁ : σ₁ → R₁ → α} {V₂ : σ₂ → R₂ → β} (h₁ : LawIndep V₁)
    (h₂ : LawIndep V₂) :
    LawIndep fun (s : σ₁ × σ₂) (r : R₁ × R₂) => (V₁ s.1 r.1, V₂ s.2 r.2) := by
  rintro s s' ⟨a, b⟩
  rw [lawCount_prodMap, lawCount_prodMap, h₁ s.1 s'.1 a, h₂ s.2 s'.2 b]

/-- **A function of two independent parts** with secret-independent laws has a secret-independent
law. -/
theorem LawIndep.of_prod {σ₁ σ₂ R₁ R₂ α β γ : Type*} [Fintype R₁] [Fintype R₂] [DecidableEq α]
    [DecidableEq β] [DecidableEq γ] {V₁ : σ₁ → R₁ → α} {V₂ : σ₂ → R₂ → β}
    {V : σ₁ × σ₂ → R₁ × R₂ → γ} (h₁ : LawIndep V₁) (h₂ : LawIndep V₂) (g : α × β → γ)
    (e : ∀ s r, V s r = g (V₁ s.1 r.1, V₂ s.2 r.2)) : LawIndep V := by
  have hV : V = fun s r => g (V₁ s.1 r.1, V₂ s.2 r.2) := funext fun s => funext fun r => e s r
  rw [hV]
  exact (h₁.prod h₂).map g

/-! ### Lenses: resampling one coordinate -/

/-- A coordinate `x : X` of `ω : Ω`, with the lens laws. -/
structure Lens (Ω X : Type*) where
  /-- The coordinate. -/
  get : Ω → X
  /-- `ω` with the coordinate replaced. -/
  set : Ω → X → Ω
  get_set : ∀ ω x, get (set ω x) = x
  set_get : ∀ ω, set ω (get ω) = ω
  set_set : ∀ ω x y, set (set ω x) y = set ω y

namespace Lens

attribute [simp] get_set set_get set_set

/-- **Resampling is a bijection**: `(ω, x) ↦ (set ω x, get ω)` is its own inverse. -/
def swap (L : Lens Ω X) : Ω × X ≃ Ω × X where
  toFun p := (L.set p.1 p.2, L.get p.1)
  invFun p := (L.set p.1 p.2, L.get p.1)
  left_inv p := by simp
  right_inv p := by simp

/-- The lens of coordinate `i` of a function. -/
def pi {ι : Type*} [DecidableEq ι] {X : Type*} (i : ι) : Lens (ι → X) X where
  get g := g i
  set g x := Function.update g i x
  get_set g x := by simp
  set_get g := by simp
  set_set g x y := by simp

/-- A lens into a coordinate of a coordinate. -/
def comp (L₁ : Lens Ω Y) (L₂ : Lens Y X) : Lens Ω X where
  get ω := L₂.get (L₁.get ω)
  set ω x := L₁.set ω (L₂.set (L₁.get ω) x)
  get_set ω x := by simp
  set_get ω := by simp
  set_set ω x y := by simp

/-- Two coordinates that do not interfere, as one coordinate. -/
def prod (L₁ : Lens Ω X) (L₂ : Lens Ω Y)
    (hc : ∀ ω x y, L₂.set (L₁.set ω x) y = L₁.set (L₂.set ω y) x) : Lens Ω (X × Y) where
  get ω := (L₁.get ω, L₂.get ω)
  set ω p := L₂.set (L₁.set ω p.1) p.2
  get_set ω p := by
    have h := congrArg L₁.get (hc ω p.1 p.2)
    rw [L₁.get_set] at h
    exact Prod.ext h (L₂.get_set _ _)
  set_get ω := by simp
  set_set ω p q := by
    rw [← hc (L₁.set ω p.1) q.1 p.2]
    simp only [set_set]

end Lens

section LensLaw

variable [Fintype Ω] [Fintype X] [DecidableEq α]

/-- Resampling a coordinate multiplies the counts by the number of its values. -/
theorem lawCount_lens (L : Lens Ω X) (F : Ω → α) (a : α) :
    lawCount (fun p : Ω × X => F (L.set p.1 p.2)) a = Fintype.card X * lawCount F a := by
  have h := lawCount_comp_equiv L.swap (fun p : Ω × X => F p.1) a
  simp only [Lens.swap, Equiv.coe_fn_mk] at h
  rw [h, lawCount_prod, lawCount_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : F ω = a <;> simp [lawCount, hω]

/-- **Resampling a coordinate does not change a law.** -/
theorem sameLaw_lens (L : Lens Ω X) (F : Ω → α) :
    SameLaw (fun p : Ω × X => F (L.set p.1 p.2)) F := by
  intro a
  rw [lawCount_lens, Fintype.card_prod]
  ring

/-- A coordinate is uniform. -/
theorem Lens.isUniform_get [DecidableEq X] (L : Lens Ω X) : IsUniform L.get := by
  intro x
  have h := lawCount_lens L L.get x
  simp only [Lens.get_set] at h
  have h2 : lawCount (fun p : Ω × X => p.2) x = Fintype.card Ω := by
    rw [lawCount_prod]
    simp [lawCount_id]
  rw [h2] at h
  rw [h, mul_comm]

/-- The replacement of a coordinate is uniform in the pair `(ω, x)`. -/
theorem Lens.isUniform_set [DecidableEq Ω] (L : Lens Ω X) :
    IsUniform fun p : Ω × X => L.set p.1 p.2 := by
  intro ω
  have h := lawCount_lens L (fun ω => ω) ω
  rw [h, lawCount_id, Fintype.card_prod]
  ring

/-- **Conditional uniformity**: if `g` is uniform in a coordinate for every value of the others,
`g` is uniform. -/
theorem isUniform_of_lens [Fintype α] (L : Lens Ω X) {g : Ω → α}
    (hg : ∀ ω, IsUniform fun x => g (L.set ω x)) : IsUniform g := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · exact isUniform_of_isEmpty _
  obtain ⟨ω⟩ := hΩ
  have : Nonempty X := ⟨L.get ω⟩
  intro a
  have hpos : 0 < Fintype.card X := Fintype.card_pos
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h := lawCount_lens L g a
  rw [lawCount_prod] at h
  calc lawCount g a * Fintype.card α * Fintype.card X
      = (Fintype.card X * lawCount g a) * Fintype.card α := by ring
    _ = (∑ ω, lawCount (fun x => g (L.set ω x)) a) * Fintype.card α := by rw [h]
    _ = ∑ _ω : Ω, Fintype.card X := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun ω _ => hg ω a
    _ = Fintype.card Ω * Fintype.card X := by simp

/-- **Pairs**: if `f` is uniform and does not read the coordinate, and `g` is uniform in the
coordinate for every value of the others, then `(f, g)` is uniform. -/
theorem isUniform_pair_lens [Fintype α] [Fintype β] [DecidableEq β] (L : Lens Ω X)
    {f : Ω → α} {g : Ω → β} (hf : ∀ ω x, f (L.set ω x) = f ω) (hfu : IsUniform f)
    (hg : ∀ ω, IsUniform fun x => g (L.set ω x)) : IsUniform fun ω => (f ω, g ω) := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · exact isUniform_of_isEmpty _
  obtain ⟨ω⟩ := hΩ
  have : Nonempty X := ⟨L.get ω⟩
  rintro ⟨a, b⟩
  have hpos : 0 < Fintype.card X := Fintype.card_pos
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h := lawCount_lens L (fun ω => (f ω, g ω)) (a, b)
  rw [lawCount_prod] at h
  simp only [hf] at h
  have hfib : ∀ ω, lawCount (fun x => (f ω, g (L.set ω x))) (a, b) * Fintype.card β =
      if f ω = a then Fintype.card X else 0 := by
    intro ω
    by_cases ha : f ω = a
    · simp only [ha, ite_true]
      have : lawCount (fun x => (a, g (L.set ω x))) (a, b) =
          lawCount (fun x => g (L.set ω x)) b := by
        simp [lawCount]
      rw [this, hg ω b]
    · simp [lawCount, ha]
  calc lawCount (fun ω => (f ω, g ω)) (a, b) * Fintype.card (α × β) * Fintype.card X
      = (Fintype.card X * lawCount (fun ω => (f ω, g ω)) (a, b)) * Fintype.card β *
          Fintype.card α := by rw [Fintype.card_prod]; ring
    _ = (∑ ω, lawCount (fun x => (f ω, g (L.set ω x))) (a, b)) * Fintype.card β *
          Fintype.card α := by rw [h]
    _ = (∑ ω, if f ω = a then Fintype.card X else 0) * Fintype.card α := by
        congr 1
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun ω _ => hfib ω
    _ = lawCount f a * Fintype.card α * Fintype.card X := by
        rw [lawCount_eq_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ω _ => ?_
        split_ifs <;> ring
    _ = Fintype.card Ω * Fintype.card X := by rw [hfu a]

end LensLaw

/-! ### A shifted injective image -/

section Shift

variable {G H : Type*} [AddCommGroup G] [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
  [Fintype X]

/-- **A bijective image plus a conditionally uniform element of an injective image of `H` is
uniform**: if `φ` is a bijection of `G`, `δ : H → G` is injective and, for every `a`,
`q ↦ u a q` is uniform on `H`, then `(a, q) ↦ φ a + δ (u a q)` is uniform on `G`. -/
theorem isUniform_add_diag (φ : G ≃ G) (δ : H → G) (hδ : Function.Injective δ) (u : G → X → H)
    (hu : ∀ a, IsUniform (u a)) : IsUniform fun p : G × X => φ p.1 + δ (u p.1 p.2) := by
  rcases isEmpty_or_nonempty H with hH | hH
  · have : IsEmpty X := ⟨fun q => isEmptyElim (u 0 q)⟩
    exact isUniform_of_isEmpty _
  intro v
  rw [lawCount_prod]
  -- for each `a`, the count is that of `u a` at the preimage of `v - φ a`, if any
  have hfib : ∀ a, lawCount (fun q => φ a + δ (u a q)) v * Fintype.card H =
      if ∃ h, δ h = v - φ a then Fintype.card X else 0 := by
    intro a
    split_ifs with hex
    · obtain ⟨h, hh⟩ := hex
      have : lawCount (fun q => φ a + δ (u a q)) v = lawCount (u a) h := by
        simp only [lawCount]
        congr 1
        ext q
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · intro hq
          apply hδ
          rw [hh, ← hq]
          abel
        · intro hq
          rw [hq, hh]
          abel
      rw [this, hu a h]
    · have : lawCount (fun q => φ a + δ (u a q)) v = 0 := by
        simp only [lawCount, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies]
        intro q hq
        exact hex ⟨u a q, by rw [← hq]; abel⟩
      rw [this, zero_mul]
  -- the number of `a` with `v - φ a` in the image of `δ` is the size of `H`
  have hcount : (univ.filter fun a : G => ∃ h, δ h = v - φ a).card = Fintype.card H := by
    have : (univ.filter fun a : G => ∃ h, δ h = v - φ a) =
        univ.image fun h : H => φ.symm (v - δ h) := by
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · rintro ⟨h, hh⟩
        exact ⟨h, by rw [hh]; simp⟩
      · rintro ⟨h, rfl⟩
        exact ⟨h, by simp⟩
    rw [this, card_image_of_injective _ (fun h₁ h₂ hh => hδ (by
      have := φ.symm.injective hh
      have : v - δ h₁ = v - δ h₂ := this
      simpa using this)), card_univ]
  have hsum : (∑ a, lawCount (fun q => φ a + δ (u a q)) v) * Fintype.card H =
      Fintype.card H * Fintype.card X := by
    rw [Finset.sum_mul]
    simp_rw [hfib]
    rw [← Finset.sum_filter, sum_const, hcount]
    simp
  have hpos : 0 < Fintype.card H := Fintype.card_pos
  have hX : ∑ a, lawCount (fun q => φ a + δ (u a q)) v = Fintype.card X :=
    Nat.eq_of_mul_eq_mul_right hpos (by rw [hsum, mul_comm])
  rw [hX, Fintype.card_prod, mul_comm]

end Shift

/-! ### Laws as finite distributions -/

section FinDist

variable (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Fintype Ω] [Fintype Ω']
  [Nonempty Ω] [Nonempty Ω'] [Fintype α] [DecidableEq α]

/-- The pushforward of the uniform distribution along `f` has the normalised counts as masses. -/
theorem pmf_map_uniform (f : Ω → α) (a : α) :
    ((FinDist.uniform R Ω).map f).pmf a = (lawCount f a : R) / Fintype.card Ω := by
  simp [FinDist.map_pmf, FinDist.uniform_pmf, lawCount, div_eq_mul_inv]

/-- **Equal laws are equal pushforwards of the uniform distributions**, so
`Cslib.Probability.FinDist.tvDist` vanishes on them and data processing
(`Cslib.Probability.FinDist.tvDist_map_le`) applies. -/
theorem sameLaw_iff_map_uniform_eq (f : Ω → α) (g : Ω' → α) :
    SameLaw f g ↔ (FinDist.uniform R Ω).map f = (FinDist.uniform R Ω').map g := by
  have h1 : (Fintype.card Ω : R) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h2 : (Fintype.card Ω' : R) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [FinDist.ext_iff, funext_iff]
  refine forall_congr' fun a => ?_
  rw [pmf_map_uniform, pmf_map_uniform, div_eq_div_iff h1 h2]
  exact_mod_cast Iff.rfl

end FinDist

/-! Clients. -/

/-- A one-time pad: under a uniform bit `r`, `s ⊕ r` has the same law for both secrets. -/
private example : SameLaw (fun r : Bool => xor false r) (fun r : Bool => xor true r) := by
  intro a
  cases a <;> decide

/-- The pad is uniform, for every secret, by a bijection of the randomness. -/
private example (s : Bool) : IsUniform fun r : Bool => xor s r :=
  isUniform_equiv ⟨fun r => xor s r, fun r => xor s r, fun r => by simp, fun r => by simp⟩

/-- A function of two independent pads has the same law as the function of fresh bits. -/
private example (s t : Bool) (V : Bool × Bool → ℕ) :
    SameLaw (fun p : Bool × Bool => V (xor s p.1, xor t p.2)) (fun p : Bool × Bool => V p) := by
  have hs : IsUniform fun r : Bool => xor s r :=
    isUniform_equiv ⟨fun r => xor s r, fun r => xor s r, fun r => by simp, fun r => by simp⟩
  have ht : IsUniform fun r : Bool => xor t r :=
    isUniform_equiv ⟨fun r => xor t r, fun r => xor t r, fun r => by simp, fun r => by simp⟩
  exact (hs.prodMap ht).sameLaw_comp V

end Cslib.Probability
