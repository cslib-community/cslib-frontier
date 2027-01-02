/-
Copyright (c) 2027 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Polymorphism.Bridge
public import CslibFrontier.Logics.Polymorphism.StrongSubalg.Basic

/-!
# Typed Global Strong Subalgebras: Core Definitions

This module defines the linear and polynomially complete (PC) classification of irreducible
congruences (`IsLinearCong`, `IsPCCong`), the five-way refined step kind tag (`StrongStepKind`),
and typed global strong steps (`IsTypedStrongStep`) for idempotent algebras `IdemAlg sig α` over
an arbitrary positive-arity signature `sig`.

It also proves `IsCongBridge.comp_of_isIrredCong`, showing that relational composition of two
congruence bridges across an arbitrary irreducible congruence `σ₂` (with no finiteness assumption)
is again a congruence bridge whose diagonal trace equals the relational composition of the factor
diagonal traces.

## Boundary behavior

* On a `Subsingleton` carrier (or `Empty`), no congruence is irreducible (`σ ≠ Set.univ` fails),
  so neither `IsLinearCong A σ` nor `IsPCCong A σ` holds, and no `IsTypedStrongStep` exists.
* For `StrongStepKind.binAbs`, `.central`, and `.both`, the witness congruence argument `σ` of
  `IsTypedStrongStep` is unconstrained; for `.linear` and `.pc`, it records the dividing
  irreducible congruence and its type.

## Provenance

Independent universal-algebraic formulation over arbitrary signatures `AlgSig.{w}` refining the
coarse global strong subalgebra definitions in `CslibFrontier.Logics.Polymorphism.StrongSubalg`.
Background definitions of idempotent algebras, absorption, congruences, and Taylor terms follow
[Barto and Kozik][BartoKozik2012], [Barto, Krokhin, and Willard][BartoKrokhinWillard2017], and
[Burris and Sankappanavar][BurrisSankappanavar1981].

## Main definitions

* `Cslib.Logic.Polymorphism.IdemAlg.IsLinearCong`
* `Cslib.Logic.Polymorphism.IdemAlg.IsPCCong`
* `Cslib.Logic.Polymorphism.IdemAlg.StrongStepKind`
* `Cslib.Logic.Polymorphism.IdemAlg.IsTypedStrongStep`

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.IsCongBridge.comp_of_isIrredCong`
* `Cslib.Logic.Polymorphism.IdemAlg.isCongBridge_id`
* `Cslib.Logic.Polymorphism.IdemAlg.isCongBridge_univ_of_refl_family`
* `Cslib.Logic.Polymorphism.IdemAlg.push_congBridge_of_surjHom`
* `Cslib.Logic.Polymorphism.IdemAlg.isIrredCong_conAt_of_isCriticalRel_isRectangularAt`
* `Cslib.Logic.Polymorphism.IdemAlg.cover_enlargement_strict_subalg`

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
* [S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*][BurrisSankappanavar1981]
-/

namespace Cslib.Logic.Polymorphism.IdemAlg

open Cslib.Logic Cslib.Logic.Polymorphism

universe u v w

/-- The left coordinate projection of a congruence bridge strictly contains its left congruence
and is a stable binary subalgebra. -/
theorem isCongBridge_projLeft_spec {sig : AlgSig.{w}} {α β : Type*}
    {A : IdemAlg sig α} {B : IdemAlg sig β} {σ : SetRel α α} {τ : SetRel β β}
    (hσ : ∀ a, (a, a) ∈ σ) (hτ : ∀ b, (b, b) ∈ τ)
    {δ : SetRel (α × α) (β × β)} (hδ : IsCongBridge A B σ τ δ) :
    (A.prod A).IsSubalg {p | ∃ q : β × β, (p, q) ∈ δ} ∧
    IsStableRel σ {p | ∃ q : β × β, (p, q) ∈ δ} ∧
    σ ⊂ {p | ∃ q : β × β, (p, q) ∈ δ} := by
  refine ⟨fun _ f x hx => ?_, fun _ _ _ _ ⟨⟨b₁, b₂⟩, h⟩ h₁ h₂ => ?_,
    Set.ssubset_iff_subset_ne.mpr ⟨fun ⟨a₁, a₂⟩ ha => ?_, fun heq => ?_⟩⟩
  · choose q hq using hx
    exact ⟨(B.prod B).op f q, hδ.isSubalg.op_mem f (fun i => (x i, q i)) hq⟩
  · exact ⟨(b₁, b₂), hδ.saturated _ _ _ _ b₁ b₂ b₁ b₂ h h₁ h₂ (hτ b₁) (hτ b₂)⟩
  · obtain ⟨b, hb⟩ := hδ.diag_left a₁
    exact ⟨(b, b), hδ.saturated a₁ a₁ a₁ a₂ b b b b hb (hσ a₁) ha (hτ b) (hτ b)⟩
  · obtain ⟨a₁, a₂, b₁, b₂, hmem, hnot⟩ := hδ.nontrivial
    exact hnot (heq ▸ ⟨(b₁, b₂), hmem⟩)

public section

/-- An irreducible congruence `σ` on `A` is linear if it admits a self-bridge `δ` whose diagonal
trace strictly contains `σ`. -/
@[expose] def IsLinearCong {sig : AlgSig.{w}} {α : Type u}
    (A : IdemAlg sig α) (σ : SetRel α α) : Prop :=
  IsIrredCong A σ ∧ ∃ δ : SetRel (α × α) (α × α),
    IsCongBridge A A σ σ δ ∧ σ ⊂ bridgeDiag δ

/-- An irreducible congruence `σ` on `A` is of polynomially complete (PC) type if it is not
linear. -/
@[expose] def IsPCCong {sig : AlgSig.{w}} {α : Type u}
    (A : IdemAlg sig α) (σ : SetRel α α) : Prop :=
  IsIrredCong A σ ∧ ¬ IsLinearCong A σ

/-- Step kind tag distinguishing the five refined global strong step types. -/
inductive StrongStepKind : Type
  | binAbs | central | both | linear | pc

/-- Refined global strong step `C <_{k(σ)}^A B` carrying its step kind `k` and (for `linear` or
`pc` steps) its witness congruence `σ`. -/
@[expose] def IsTypedStrongStep {sig : AlgSig.{w}} {α : Type u}
    (A : IdemAlg sig α) (k : StrongStepKind) (σ : SetRel α α) (B C : Set α) : Prop :=
  ∃ hB : A.IsSubalg B, C.Nonempty ∧ C ⊂ B ∧ A.IsSubalg C ∧
    match k with
    | .binAbs => hB.subtypeAlg.IsBinAbsorbing (Subtype.val ⁻¹' C)
    | .central => hB.subtypeAlg.IsCentralSubalg (Subtype.val ⁻¹' C)
    | .both => ∃ D : Set B, D.Nonempty ∧ D ⊆ Subtype.val ⁻¹' C ∧
        hB.subtypeAlg.IsBinAbsorbing D ∧ hB.subtypeAlg.IsCentralSubalg D
    | .linear => IsLinearCong A σ ∧ IsDividingStep A σ B C
    | .pc => IsPCCong A σ ∧ IsDividingStep A σ B C

/-- Composing two congruence bridges across an irreducible congruence `σ₂` yields a congruence
bridge whose diagonal trace is the relational composition of the factor diagonal traces. -/
theorem IsCongBridge.comp_of_isIrredCong {sig : AlgSig.{w}} {α β γ : Type*}
    {A : IdemAlg sig α} {B : IdemAlg sig β} {C : IdemAlg sig γ}
    {σ₁ : SetRel α α} {σ₂ : SetRel β β} {σ₃ : SetRel γ γ}
    (hσ₂ : B.IsIrredCong σ₂)
    {δ₁ : SetRel (α × α) (β × β)} {δ₂ : SetRel (β × β) (γ × γ)}
    (hδ₁ : IsCongBridge A B σ₁ σ₂ δ₁) (hδ₂ : IsCongBridge B C σ₂ σ₃ δ₂) :
    IsCongBridge A C σ₁ σ₃ (δ₁.comp δ₂) ∧
    bridgeDiag (δ₁.comp δ₂) = (bridgeDiag δ₁).comp (bridgeDiag δ₂) := by
  have hσ₂r := hσ₂.1.1.refl
  have hσ₁ : ∀ a, (a, a) ∈ σ₁ := fun a =>
    let ⟨b, hb⟩ := hδ₁.diag_left a
    (hδ₁.mem_iff a a b b hb).mpr (hσ₂r b)
  have hσ₃ : ∀ c, (c, c) ∈ σ₃ := fun c =>
    let ⟨b, hb⟩ := hδ₂.diag_right c
    (hδ₂.mem_iff b b c c hb).mp (hσ₂r b)
  obtain ⟨hP₁_sub, hP₁_stab, hP₁_ss⟩ := isCongBridge_projLeft_spec hσ₂r hσ₁ hδ₁.symm
  obtain ⟨hP₂_sub, hP₂_stab, hP₂_ss⟩ := isCongBridge_projLeft_spec hσ₂r hσ₃ hδ₂
  have hne : σ₂ ≠ {p | ∃ q : α × α, (p, q) ∈ δ₁.inv} ∩ {p | ∃ q : γ × γ, (p, q) ∈ δ₂} :=
    fun heq => (hσ₂.2.2 _ _ hP₁_sub hP₂_sub hP₁_stab hP₂_stab heq).elim hP₁_ss.ne hP₂_ss.ne
  obtain ⟨⟨b₁, b₂⟩, ⟨⟨⟨a₁, a₂⟩, h₁⟩, ⟨⟨c₁, c₂⟩, h₂⟩⟩, hbnot⟩ :=
    Set.exists_of_ssubset (Set.ssubset_iff_subset_ne.mpr
      ⟨Set.subset_inter hP₁_ss.subset hP₂_ss.subset, hne⟩)
  refine ⟨hδ₁.comp hσ₂r hδ₂ ⟨a₁, a₂, c₁, c₂, ⟨(b₁, b₂), h₁, h₂⟩,
    fun ha => hbnot ((hδ₁.mem_iff _ _ _ _ h₁).mp ha)⟩, ?_⟩
  ext ⟨a, c⟩
  constructor
  · rintro ⟨⟨x₁, x₂⟩, hx₁, hx₂⟩
    have hx : (x₁, x₂) ∈ σ₂ := (hδ₁.mem_iff a a x₁ x₂ hx₁).mp (hσ₁ a)
    exact ⟨x₁, hδ₁.saturated a a a a x₁ x₂ x₁ x₁ hx₁ (hσ₁ a) (hσ₁ a) (hσ₂r x₁) (hσ₂.1.1.symm hx),
      hδ₂.saturated x₁ x₂ x₁ x₁ c c c c hx₂ (hσ₂r x₁) (hσ₂.1.1.symm hx) (hσ₃ c) (hσ₃ c)⟩
  · rintro ⟨b, h₁, h₂⟩
    exact ⟨(b, b), h₁, h₂⟩

/-- The canonical reflexive identity congruence bridge for any proper congruence `σ`. -/
theorem isCongBridge_id {sig : AlgSig.{w}} {α : Type u} {A : IdemAlg sig α}
    {σ : SetRel α α} (hσ : A.IsCong σ) (hne : σ ≠ Set.univ) :
    ∃ δ : SetRel (α × α) (α × α),
      IsCongBridge A A σ σ δ ∧ (∀ x : α, (x, x) ∈ bridgeDiag δ) ∧
      ∀ p : α × α, p ∈ σ → p ∈ bridgeDiag δ :=
  ⟨_, isCongBridge_of_surjHom id (fun _ _ => rfl) Function.surjective_id hσ hne,
    fun x => ⟨hσ.1.refl x, hσ.1.refl x⟩, fun _ hp => ⟨hp, hp⟩⟩

/-- Composing a family of reflexive self-bridges covering all pairs of `α` yields a self-bridge
with universal diagonal trace. -/
theorem isCongBridge_univ_of_refl_family {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} {σ : SetRel α α} (hσ : A.IsIrredCong σ)
    (hfam : ∀ a b : α, ∃ δ : SetRel (α × α) (α × α),
      IsCongBridge A A σ σ δ ∧ (∀ x : α, (x, x) ∈ bridgeDiag δ) ∧ (a, b) ∈ bridgeDiag δ) :
    ∃ δ : SetRel (α × α) (α × α), IsCongBridge A A σ σ δ ∧ bridgeDiag δ = Set.univ := by
  classical
  let _ : Fintype (α × α) := Fintype.ofFinite (α × α)
  obtain ⟨δ₀, hδ₀, hr₀, _⟩ := isCongBridge_id hσ.1 hσ.2.1
  have hfin : ∀ s : Finset (α × α), ∃ δ : SetRel (α × α) (α × α),
      IsCongBridge A A σ σ δ ∧ (∀ x : α, (x, x) ∈ bridgeDiag δ) ∧
      ∀ p ∈ s, p ∈ bridgeDiag δ := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨δ₀, hδ₀, hr₀, by simp⟩
    | insert p s _ ih =>
      obtain ⟨δ₁, hδ₁, hr₁, hs₁⟩ := ih
      obtain ⟨δ₂, hδ₂, hr₂, hp₂⟩ := hfam p.1 p.2
      obtain ⟨hc, hdiag⟩ := hδ₁.comp_of_isIrredCong hσ hδ₂
      refine ⟨δ₁.comp δ₂, hc, fun x => hdiag.symm ▸ ⟨x, hr₁ x, hr₂ x⟩, fun q hq => ?_⟩
      rw [hdiag]
      rcases Finset.mem_insert.mp hq with rfl | hqs
      · exact ⟨q.1, hr₁ q.1, hp₂⟩
      · exact ⟨q.2, hs₁ q hqs, hr₂ q.2⟩
  obtain ⟨δ, hδ, _, hall⟩ := hfin Finset.univ
  exact ⟨δ, hδ, Set.eq_univ_of_forall fun p => hall p (Finset.mem_univ p)⟩

/-- Push a congruence bridge on `C` between preimage congruences `f₁⁻¹ σ₁` and `f₂⁻¹ σ₂` with
reflexive diagonal trace down along surjective homomorphisms `f₁, f₂`, covering `(f₁ c, f₂ c)` for
every `c`. -/
theorem push_congBridge_of_surjHom {sig : AlgSig.{w}} {γ α₁ α₂ : Type*}
    {C : IdemAlg sig γ} {A₁ : IdemAlg sig α₁} {A₂ : IdemAlg sig α₂}
    {σ₁ : SetRel α₁ α₁} {σ₂ : SetRel α₂ α₂} (h₁ : A₁.IsIrredCong σ₁) (h₂ : A₂.IsIrredCong σ₂)
    (f₁ : γ → α₁) (hf₁ : ∀ {n} (g : sig.toLanguage.Functions n) (x : Fin n → γ),
      f₁ (C.op g x) = A₁.op g (f₁ ∘ x)) (hs₁ : Function.Surjective f₁)
    (f₂ : γ → α₂) (hf₂ : ∀ {n} (g : sig.toLanguage.Functions n) (x : Fin n → γ),
      f₂ (C.op g x) = A₂.op g (f₂ ∘ x)) (hs₂ : Function.Surjective f₂)
    {δC : SetRel (γ × γ) (γ × γ)}
    (hδC : IsCongBridge C C {q | (f₁ q.1, f₁ q.2) ∈ σ₁} {q | (f₂ q.1, f₂ q.2) ∈ σ₂} δC)
    (hrefl : ∀ c : γ, (c, c) ∈ bridgeDiag δC) :
    ∃ δ : SetRel (α₁ × α₁) (α₂ × α₂), IsCongBridge A₁ A₂ σ₁ σ₂ δ ∧
      ∀ c : γ, (f₁ c, f₂ c) ∈ bridgeDiag δ := by
  have hbr₁ := isCongBridge_of_surjHom f₁ hf₁ hs₁ h₁.1 h₁.2.1
  have hbr₂ := isCongBridge_of_surjHom f₂ hf₂ hs₂ h₂.1 h₂.2.1
  obtain ⟨h₁', e₁⟩ := IsCongBridge.comp_of_isIrredCong (h₁.preimage_of_surjHom f₁ hf₁ hs₁)
    hbr₁.symm hδC
  obtain ⟨h₂', e₂⟩ := IsCongBridge.comp_of_isIrredCong (h₂.preimage_of_surjHom f₂ hf₂ hs₂)
    h₁' hbr₂
  refine ⟨_, h₂', fun c => ?_⟩
  rw [e₂, e₁]
  exact ⟨c, ⟨c, ⟨h₁.1.1.refl _, h₁.1.1.refl _⟩, hrefl c⟩, h₂.1.1.refl _, h₂.1.1.refl _⟩

/-- For a critical relation `R` rectangular at coordinate `i`, `conAt R i` is irreducible. -/
theorem isIrredCong_conAt_of_isCriticalRel_isRectangularAt {sig : AlgSig.{w}}
    {ι : Type u} [DecidableEq ι] {α : ι → Type v}
    (A : ∀ k, IdemAlg sig (α k)) {R : Set (∀ k, α k)}
    (hcrit : IsCriticalRel A R) {i : ι} (hrect : IsRectangularAt R i) :
    (A i).IsIrredCong (conAt R i) := by
  have hmi := isMeetIrredCong_conAt_of_isCriticalRel_isRectangularAt A hcrit hrect
  have hrep := (isCong_conAt_of_isRectangularAt A hcrit.2.1.1 (hcrit.1 i) hrect).2
  refine ⟨hmi.1, hmi.2.1, fun S T hS hT hsS _ heq => ?_⟩
  let lift (U : SetRel (α i) (α i)) : Set (∀ k, α k) :=
    {t | ∃ y : α i, Function.update t i y ∈ R ∧ (y, t i) ∈ U}
  have hlift_sub (U : SetRel (α i) (α i)) (hU : ((A i).prod (A i)).IsSubalg U) :
      (IdemAlg.pi A).IsSubalg (lift U) := fun _ f xs hxs => by
    choose y hyR hyU using hxs
    refine ⟨(A i).op f y, ?_, hU.op_mem f (fun j => (y j, xs j i)) hyU⟩
    rw [update_pi_op A f xs i y]
    exact hcrit.2.1.1.op_mem f _ hyR
  have hR_le (U : SetRel (α i) (α i)) (hU : conAt R i ⊆ U) : R ⊆ lift U := fun t ht =>
    ⟨t i, by simp only [Function.update_eq_self, ht], hU (hmi.1.1.refl _)⟩
  have hR_eq : R = lift S ∩ lift T := Set.Subset.antisymm
    (Set.subset_inter (hR_le S (heq.subset.trans Set.inter_subset_left))
      (hR_le T (heq.subset.trans Set.inter_subset_right)))
    fun t ⟨⟨ys, hysR, hysS⟩, ⟨yt, hytR, hytT⟩⟩ => by
      have hyst : (ys, yt) ∈ conAt R i := (hrep ys yt).mpr ⟨t, hysR, hytR⟩
      have hytS : (yt, t i) ∈ S := hsS ys (t i) yt (t i) hysS hyst (hmi.1.1.refl _)
      have hmem : (yt, t i) ∈ conAt R i := heq ▸ ⟨hytS, hytT⟩
      have hres := (hmem t).mp hytR
      simpa only [Function.update_eq_self] using hres
  have hof (U : SetRel (α i) (α i)) (hU : conAt R i ⊆ U) (hl : R = lift U) : conAt R i = U :=
    Set.Subset.antisymm hU fun ⟨a, b⟩ hab => by
      obtain ⟨t, htR, hti⟩ := hcrit.1 i a
      have hta : Function.update t i a ∈ R := by rwa [← hti, Function.update_eq_self]
      have htb : Function.update t i b ∈ lift U :=
        ⟨a, by simpa only [Function.update_idem] using hta,
          by simpa only [Function.update_self] using hab⟩
      exact (hrep a b).mpr ⟨t, hta, hl ▸ htb⟩
  exact (hcrit.2.1.2.2 (lift S) (lift T) (hlift_sub S hS) (hlift_sub T hT) hR_eq).imp
    (hof S (heq.subset.trans Set.inter_subset_left))
    (hof T (heq.subset.trans Set.inter_subset_right))

/-- Weakening a critical relation `R` (rectangular at `i₀` with irreducible `ω = conAt R i₀`) to
its `irredCongCover ω`-enlargement strictly enlarges `R` and stays a subalgebra of `pi A`. -/
theorem cover_enlargement_strict_subalg {sig : AlgSig.{w}} {ι : Type u} [DecidableEq ι]
    {α : ι → Type v} (A : ∀ i, IdemAlg sig (α i)) {R : Set (∀ i, α i)}
    (i₀ : ι) [Finite (α i₀)] (hcrit : IsCriticalRel A R) (hrect : IsRectangularAt R i₀) :
    let R' : Set (∀ i, α i) :=
      {t | ∃ a' : α i₀, Function.update t i₀ a' ∈ R ∧
        (t i₀, a') ∈ (A i₀).irredCongCover (conAt R i₀)}
    (IdemAlg.pi A).IsSubalg R' ∧ R ⊂ R' := by
  intro R'
  have hirr := isIrredCong_conAt_of_isCriticalRel_isRectangularAt A hcrit hrect
  obtain ⟨hsub, _, hss, _, _⟩ := irredCongCover_spec hirr
  refine ⟨fun n f xs hxs => ?_, Set.ssubset_iff_subset_ne.mpr ⟨fun t ht =>
    ⟨t i₀, by simpa only [Function.update_eq_self] using ht, hss.subset (hirr.1.1.refl _)⟩,
    fun heq => ?_⟩⟩
  · choose a' haR haω using hxs
    refine ⟨(A i₀).op f a', ?_, hsub.op_mem f (fun k => (xs k i₀, a' k)) haω⟩
    rw [update_pi_op A f xs i₀ a']
    exact hcrit.2.1.1.op_mem f _ haR
  · obtain ⟨⟨a, b⟩, hab_s, hab_n⟩ := Set.exists_of_ssubset hss
    obtain ⟨t, htR, htb⟩ := hcrit.1 i₀ b
    have hupd_mem : Function.update t i₀ a ∈ R' :=
      ⟨b, by simpa only [Function.update_idem, ← htb, Function.update_eq_self] using htR,
        by simpa only [Function.update_self] using hab_s⟩
    have hupd_in : Function.update t i₀ a ∈ R := heq ▸ hupd_mem
    have hrep := (isCong_conAt_of_isRectangularAt A hcrit.2.1.1 (hcrit.1 i₀) hrect).2
    exact hab_n ((hrep a b).mpr ⟨t, hupd_in, by rwa [← htb, Function.update_eq_self]⟩)

end

end Cslib.Logic.Polymorphism.IdemAlg
