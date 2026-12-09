/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Coinduced

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.TypeStar

/-!
# Schur Orthogonality, Frobenius Reciprocity, Mackey Theory, Frobenius–Schur, and Brauer

Strictly zero-`Real` and zero-`Complex` representation theory of finite groups built directly on
Mathlib's `Representation`, `Representation.character`, `Representation.IntertwiningMap`,
`Representation.Equiv`, `Representation.IsIrreducible`, `Representation.invariants`,
`Representation.coindV`/`Representation.coind`, `ConjClasses`, `LinearMap.IsSymm`/`LinearMap.IsAlt`,
and `DihedralGroup 4`/`QuaternionGroup 2`:

1. **Schur's (1905) matrix-coefficient & second character orthogonality relations:**
   defines `charInner`, `piGroupRep`, and iterated tensor powers `tensorPowRep`, proves
   `character_prod`, `character_pi`, `tensorPowRep_zero_succ_and_character`,
   `schur_matrix_coeff_and_first_orthogonality` (including `(finrank K V₁ : K) ≠ 0` and
   matrix-coefficient orthogonality across all coprime algebraically closed characteristics),
   `exists_completeIrrepSystem`, `schur_second_orthogonality_and_class_functions`
   (`∑ d_i^2 = |G|`, `r = Nat.card (ConjClasses G)`, column orthogonality, linear independence,
   and class-function Fourier expansion), and
   `nonempty_equiv_iff_character_eq_and_isIrreducible_iff`.
2. **Characteristic-free Frobenius reciprocity (1898) and Mackey's (1951) theory:**
   builds the finite-group left/right Frobenius reciprocity adjunctions on Mathlib's
   `Representation.coind` (`coindUnitMap`, `coind_finrank_and_character`,
   `frobeniusReciprocityLeft`, `frobeniusReciprocityRight`,
   `frobenius_reciprocity_spec_and_charInner`), Mackey's double-coset decomposition
   (`conjTwistRep`, `IsDoubleCosetTransversal`, `mackey_double_coset_decomposition`) in arbitrary
   characteristic (including modular `char K ∣ |G|`), and Mackey's irreducibility criterion
   (`mackey_irreducibility_iff`).
3. **Frobenius degree divisibility (1896), Frobenius–Schur indicator (1906), and
   Burnside–Brauer (1911/1964):**
   proves `frobenius_irred_finrank_dvd_card` (central-character integrality and `finrank K V ∣
     |G|`),
   `frobenius_schur_indicator_and_involution_count` (`{-1, 0, 1}` bilinear-form classification and
   `∑ ν_i d_i = #{g | g ^ 2 = 1}`), explicit separation of `DihedralGroup 4` (`ν = +1`, `6` roots of
   `g ^ 2 = 1`) and `QuaternionGroup 2` (`ν = -1`, `2` roots) despite identical character tables
   (`dihedral8_vs_quat8_frobenius_schur_separation`), and `burnside_brauer_faithful_tensor_power`
   via zero-`Complex` cyclotomic Galois conjugates and Ramanujan sums.

## References

* G. Frobenius, *Über Gruppencharaktere*, Sitzungsber. Preuss. Akad. Wiss. Berlin (1896)
* G. Frobenius, *Über Relationen zwischen den Charakteren einer Gruppe und denen ihrer
  Untergruppen*, Sitzungsber. Preuss. Akad. Wiss. Berlin (1898)
* I. Schur, *Neue Begründung der Theorie der Gruppencharaktere*, Sitzungsber. Preuss. Akad.
  Wiss. Berlin (1905)
* G. Frobenius, I. Schur, *Über die reellen Darstellungen der endlichen Gruppen*, Sitzungsber.
  Preuss. Akad. Wiss. Berlin (1906)
* W. Burnside, *Theory of Groups of Finite Order*, 2nd ed., Cambridge Univ. Press (1911)
* G. W. Mackey, *On induced representations of groups*, Amer. J. Math. 73 (1951)
* R. Brauer, *A note on theorems of Burnside and Blichfeldt*, Proc. Amer. Math. Soc. 15 (1964)
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.RepresentationTheory.CharactersAndMackey

open scoped BigOperators

universe u v w

/-! ### 1. Character inner product, tensor powers, and Schur's orthogonality relations -/

/-- The finite-group character inner product `⟨α, β⟩_G = |G|⁻¹ ∑_{g : G} α(g) β(g⁻¹)`. -/
@[expose] noncomputable def charInner {K : Type u} {G : Type v} [Field K] [Group G] [Fintype G]
    (α β : G → K) : K :=
  (Fintype.card G : K)⁻¹ * ∑ g : G, α g * β g⁻¹

/-- The indexed product of a family of representations on `∀ i : ι, V i`. -/
@[expose] def piGroupRep {K : Type u} {G : Type v} {ι : Type*} {V : ι → Type*} [Field K]
    [Group G] [∀ i, AddCommMonoid (V i)] [∀ i, Module K (V i)]
    (ρ : ∀ i : ι, Representation K G (V i)) : Representation K G (∀ i : ι, V i) where
  toFun g :=
    { toFun := fun f i => ρ i g (f i)
      map_add' := fun f₁ f₂ => funext fun i => map_add (ρ i g) (f₁ i) (f₂ i)
      map_smul' := fun c f => funext fun i => map_smul (ρ i g) c (f i) }
  map_one' := by ext f i; change ρ i 1 (f i) = f i; rw [map_one]; rfl
  map_mul' g h := by
    ext f i
    change ρ i (g * h) (f i) = ρ i g (ρ i h (f i))
    rw [map_mul]; rfl

/-- Bundled `K`-vector space used to define iterated tensor powers uniformly in universe `u`. -/
structure RepModBundle (K : Type u) [Field K] where
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- Additive commutative group structure on `carrier`. -/
  addCommGroup : AddCommGroup carrier
  /-- `K`-module structure on `carrier`. -/
  module : Module K carrier

/-- Iterated tensor-power module bundle `V^{\otimes k}` with `V^{\otimes 0} = K`. -/
@[expose] noncomputable def repTensorPowBundle (K : Type u) (V : Type u) [Field K]
    [AddCommGroup V] [Module K V] : ℕ → RepModBundle K
  | 0 => ⟨K, inferInstance, inferInstance⟩
  | k + 1 =>
    let b := repTensorPowBundle K V k
    letI : AddCommGroup b.carrier := b.addCommGroup
    letI : Module K b.carrier := b.module
    ⟨TensorProduct K V b.carrier, inferInstance, inferInstance⟩

/-- Carrier of the `k`-th tensor power `V^{\otimes k}`. -/
@[expose] noncomputable def repTensorPowSpace (K : Type u) (V : Type u) [Field K]
    [AddCommGroup V] [Module K V] (k : ℕ) : Type u :=
  (repTensorPowBundle K V k).carrier

/-- Additive group structure on the `k`-th tensor power `repTensorPowSpace K V k`. -/
noncomputable instance instAddCommGroupRepTensorPowSpace {K : Type u} {V : Type u}
    [Field K] [AddCommGroup V] [Module K V] (k : ℕ) :
    AddCommGroup (repTensorPowSpace K V k) :=
  (repTensorPowBundle K V k).addCommGroup

/-- `K`-module structure on the `k`-th tensor power `repTensorPowSpace K V k`. -/
noncomputable instance instModuleRepTensorPowSpace {K : Type u} {V : Type u}
    [Field K] [AddCommGroup V] [Module K V] (k : ℕ) :
    Module K (repTensorPowSpace K V k) :=
  (repTensorPowBundle K V k).module

instance instFiniteDimensionalRepTensorPowSpace {K : Type u} {V : Type u} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    ∀ k : ℕ, FiniteDimensional K (repTensorPowSpace K V k)
  | 0 => inferInstanceAs (FiniteDimensional K K)
  | k + 1 => by
    have : FiniteDimensional K (repTensorPowSpace K V k) :=
      instFiniteDimensionalRepTensorPowSpace k
    exact inferInstanceAs (FiniteDimensional K (TensorProduct K V (repTensorPowSpace K V k)))

/-- The `k`-th tensor-power representation `ρ^{\otimes k}` on `repTensorPowSpace K V k`. -/
noncomputable def tensorPowRep {K : Type u} {G : Type v} {V : Type u} [Field K] [Group G]
    [AddCommGroup V] [Module K V] (ρ : Representation K G V) :
    ∀ k : ℕ, Representation K G (repTensorPowSpace K V k)
  | 0 => Representation.trivial K G K
  | k + 1 =>
    letI : AddCommGroup (repTensorPowBundle K V k).carrier :=
      (repTensorPowBundle K V k).addCommGroup
    letI : Module K (repTensorPowBundle K V k).carrier :=
      (repTensorPowBundle K V k).module
    Representation.tprod ρ (tensorPowRep ρ k)

section Part1Private

private abbrev IsIsoRep {K : Type u} {G : Type v} {V₁ V₂ : Type*} [Field K] [Group G]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    (ρ₁ : Representation K G V₁) (ρ₂ : Representation K G V₂) : Prop :=
  Nonempty (ρ₁.Equiv ρ₂)

private abbrev resRep {K : Type u} {G : Type v} {V : Type w} [Field K] [Group G]
    [AddCommGroup V] [Module K V] (H : Subgroup G) (ρ : Representation K G V) :
    Representation K H V :=
  ρ.comp H.subtype

private abbrev coindSpace {K : Type u} {G : Type v} {W : Type w} [Field K] [Group G]
    [AddCommGroup W] [Module K W] (H : Subgroup G) (ρW : Representation K H W) :
    Submodule K (G → W) :=
  Representation.coindV H.subtype ρW

private abbrev coindRep {K : Type u} {G : Type v} {W : Type w} [Field K] [Group G]
    [AddCommGroup W] [Module K W] (H : Subgroup G) (ρW : Representation K H W) :
    Representation K G (Representation.coindV H.subtype ρW) :=
  Representation.coind H.subtype ρW

private abbrev conjSub {G : Type v} [Group G] (H : Subgroup G) (s : G) : Subgroup G :=
  H.map (MulAut.conj s)

private theorem mem_conjSub_iff {G : Type v} [Group G] (H : Subgroup G) (s g : G) :
    g ∈ H.map (MulAut.conj s) ↔ s⁻¹ * g * s ∈ H := by
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨h, hh, rfl⟩
    change s⁻¹ * (s * h * s⁻¹) * s ∈ H
    simpa [mul_assoc] using hh
  · intro h
    refine ⟨s⁻¹ * g * s, h, ?_⟩
    change s * (s⁻¹ * g * s) * s⁻¹ = g
    group

private theorem intertwiner_map_act {K : Type u} {G : Type v} {V₁ V₂ : Type*} [Field K] [Group G]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {ρ₁ : Representation K G V₁} {ρ₂ : Representation K G V₂}
    (T : ρ₁.IntertwiningMap ρ₂) (g : G) (v : V₁) :
    T.toLinearMap (ρ₁ g v) = ρ₂ g (T.toLinearMap v) :=
  LinearMap.congr_fun (T.isIntertwining' g) v

private def mkIntertwiner {K : Type u} {G : Type v} {V₁ V₂ : Type*} [Field K] [Group G]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {ρ₁ : Representation K G V₁} {ρ₂ : Representation K G V₂}
    (f : V₁ →ₗ[K] V₂) (hf : ∀ (g : G) (v : V₁), f (ρ₁ g v) = ρ₂ g (f v)) :
    ρ₁.IntertwiningMap ρ₂ :=
  f.intertwiningMap_of_isIntertwiningMap ρ₁ ρ₂ hf

private def mkEquivRep {K : Type u} {G : Type v} {V₁ V₂ : Type*} [Field K] [Group G]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {ρ₁ : Representation K G V₁} {ρ₂ : Representation K G V₂}
    (e : V₁ ≃ₗ[K] V₂) (he : ∀ (g : G) (v : V₁), e (ρ₁ g v) = ρ₂ g (e v)) :
    ρ₁.Equiv ρ₂ :=
  Representation.Equiv.mk e fun g => LinearMap.ext (he g)

private theorem nonempty_equiv_iff {K : Type u} {G : Type v} {V₁ V₂ : Type*} [Field K] [Group G]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {ρ₁ : Representation K G V₁} {ρ₂ : Representation K G V₂} :
    IsIsoRep ρ₁ ρ₂ ↔ ∃ e : V₁ ≃ₗ[K] V₂, ∀ (g : G) (v : V₁), e (ρ₁ g v) = ρ₂ g (e v) :=
  ⟨fun ⟨φ⟩ => ⟨φ.toLinearEquiv, fun g v => LinearMap.congr_fun (φ.isIntertwining' g) v⟩,
   fun ⟨e, he⟩ => ⟨mkEquivRep e he⟩⟩

private theorem isIrreducible_iff {K : Type u} {G : Type v} {V : Type*} [Field K] [Group G]
    [AddCommGroup V] [Module K V] (ρ : Representation K G V) :
    ρ.IsIrreducible ↔
      Nontrivial V ∧ ∀ W : Submodule K V, (∀ g : G, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤ := by
  constructor
  · intro h
    have hbot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤ := h.bot_ne_top
    have hnt : Nontrivial V := by
      by_contra hnot
      rw [not_nontrivial_iff_subsingleton] at hnot
      apply hbot_ne_top
      ext v
      exact ⟨fun _ => trivial, fun _ => Subsingleton.elim v 0 ▸ Submodule.zero_mem _⟩
    refine ⟨hnt, fun W hW => ?_⟩
    let S : Subrepresentation ρ := ⟨W, fun g _ hw => hW g _ hw⟩
    rcases h.eq_bot_or_eq_top S with hbot | htop
    · left; exact congrArg Subrepresentation.toSubmodule hbot
    · right; exact congrArg Subrepresentation.toSubmodule htop
  · rintro ⟨hnt, hsub⟩
    have : Nontrivial (Subrepresentation ρ) :=
      ⟨⟨⊥, ⊤, fun hbot_top => by
        obtain ⟨v, hv⟩ := exists_ne (0 : V)
        have hmem : v ∈ (⊥ : Subrepresentation ρ) :=
          hbot_top.symm ▸ (trivial : v ∈ (⊤ : Subrepresentation ρ))
        exact hv ((Submodule.mem_bot K).mp hmem)⟩⟩
    exact ⟨fun S => by
      rcases hsub S.toSubmodule (fun g w hw => S.apply_mem_toSubmodule g hw) with hbot | htop
      · left; exact Subrepresentation.toSubmodule_injective hbot
      · right; exact Subrepresentation.toSubmodule_injective htop⟩

private theorem isIsoGroupRep_refl {K : Type u} {G : Type v} {V : Type*} [Field K] [Group G]
    [AddCommGroup V] [Module K V] (ρ : Representation K G V) : IsIsoRep ρ ρ :=
  ⟨Representation.Equiv.refl ρ⟩

private theorem isIsoGroupRep_symm {K : Type u} {G : Type v} {V₁ V₂ : Type*} [Field K] [Group G]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {ρ₁ : Representation K G V₁} {ρ₂ : Representation K G V₂} (h : IsIsoRep ρ₁ ρ₂) :
    IsIsoRep ρ₂ ρ₁ :=
  h.elim fun e => ⟨e.symm⟩

private theorem isIsoGroupRep_trans {K : Type u} {G : Type v} {V₁ V₂ V₃ : Type*} [Field K]
    [Group G] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    [AddCommGroup V₃] [Module K V₃]
    {ρ₁ : Representation K G V₁} {ρ₂ : Representation K G V₂} {ρ₃ : Representation K G V₃}
    (h₁₂ : IsIsoRep ρ₁ ρ₂) (h₂₃ : IsIsoRep ρ₂ ρ₃) :
    IsIsoRep ρ₁ ρ₃ :=
  h₁₂.elim fun e₁ => h₂₃.elim fun e₂ => ⟨e₁.trans e₂⟩

private theorem isIrredGroupRep_of_iso {K : Type u} {G : Type v} {V₁ V₂ : Type*} [Field K]
    [Group G] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {ρ₁ : Representation K G V₁} {ρ₂ : Representation K G V₂}
    (h : IsIsoRep ρ₁ ρ₂) (h₁ : ρ₁.IsIrreducible) : ρ₂.IsIrreducible := by
  obtain ⟨e, he⟩ := nonempty_equiv_iff.mp h
  obtain ⟨hnt, hsub⟩ := (isIrreducible_iff ρ₁).mp h₁
  rw [isIrreducible_iff]
  refine ⟨e.injective.nontrivial, fun W hW => ?_⟩
  have hinv : ∀ g : G, ∀ w ∈ W.comap e.toLinearMap, ρ₁ g w ∈ W.comap e.toLinearMap := by
    intro g w hw
    change e (ρ₁ g w) ∈ W
    rw [he]
    exact hW g (e w) hw
  rcases hsub (W.comap e.toLinearMap) hinv with hbot | htop
  · left
    rw [Submodule.eq_bot_iff]
    intro w hw
    have hpre : e.symm w ∈ W.comap e.toLinearMap := by
      change e (e.symm w) ∈ W; rwa [e.apply_symm_apply]
    rw [hbot, Submodule.mem_bot] at hpre
    exact (e.symm.map_eq_zero_iff).mp hpre
  · right
    rw [Submodule.eq_top_iff']
    intro w
    have hpre : e.symm w ∈ W.comap e.toLinearMap := htop ▸ Submodule.mem_top
    change e (e.symm w) ∈ W at hpre
    rwa [e.apply_symm_apply] at hpre

private theorem repChar_eq_of_isIso {K : Type u} {G : Type v} {V₁ V₂ : Type*} [Field K] [Group G]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {ρ₁ : Representation K G V₁} {ρ₂ : Representation K G V₂}
    (h : IsIsoRep ρ₁ ρ₂) (g : G) : ρ₁.character g = ρ₂.character g :=
  h.elim fun e => congrFun (Representation.char_iso e) g

private def regRepFun (K : Type u) (G : Type v) [Field K] [Group G] :
    Representation K G (G → K) where
  toFun g :=
    { toFun := fun f x => f (g⁻¹ * x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext f x; change f (1⁻¹ * x) = f x; rw [inv_one, one_mul]
  map_mul' g h := by
    ext f x
    change f ((g * h)⁻¹ * x) = f (h⁻¹ * (g⁻¹ * x))
    rw [mul_inv_rev, mul_assoc]

private def subRep {K : Type u} {G : Type v} {V : Type*} [Field K] [Group G]
    [AddCommGroup V] [Module K V] (ρ : Representation K G V)
    (W : Submodule K V) (hW : ∀ g : G, ∀ w ∈ W, ρ g w ∈ W) :
    Representation K G W :=
  ρ.subrepresentation W fun g w hw => hW g w hw

@[implicit_reducible]
private noncomputable def invertible_natCard_of_fintype_ne {K : Type u} {G : Type v} [Field K]
    [Fintype G] (hcard : (Fintype.card G : K) ≠ 0) :
    Invertible (Nat.card G : K) :=
  invertibleOfNonzero (by rwa [Nat.card_eq_fintype_card])

private theorem finrank_fixedSubspace_eq_avg {K : Type u} {G : Type v} {W : Type*} [Field K]
    [Group G] [Fintype G] (hcard : (Fintype.card G : K) ≠ 0)
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (σ : Representation K G W) :
    (Module.finrank K σ.invariants : K) =
      (Fintype.card G : K)⁻¹ * ∑ g : G, σ.character g := by
  let : Invertible (Nat.card G : K) := invertible_natCard_of_fintype_ne hcard
  have h := Representation.card_inv_mul_sum_char_eq_finrank σ
  rw [Nat.card_eq_fintype_card] at h
  exact h.symm

private theorem finrank_intertwiner_eq_charInner {K : Type u} {G : Type v} {V₁ V₂ : Type*}
    [Field K] [Group G] [Fintype G] (hcard : (Fintype.card G : K) ≠ 0)
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    (ρ₁ : Representation K G V₁) (ρ₂ : Representation K G V₂) :
    (Module.finrank K (ρ₁.IntertwiningMap ρ₂) : K) =
      charInner ρ₁.character ρ₂.character := by
  let : Invertible (Nat.card G : K) := invertible_natCard_of_fintype_ne hcard
  have h := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ₁ ρ₂
  rw [Nat.card_eq_fintype_card] at h
  rw [← h]
  dsimp only [charInner]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
  simp only [Equiv.inv_apply, inv_inv, mul_comm]

private instance instFiniteDimensionalGroupIntertwiner {K : Type u} {G : Type v} {V₁ V₂ : Type*}
    [Field K] [Group G] [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    (ρ₁ : Representation K G V₁) (ρ₂ : Representation K G V₂) :
    FiniteDimensional K (ρ₁.IntertwiningMap ρ₂) :=
  (Representation.invariantsEquivIntertwiningMap ρ₁ ρ₂).finiteDimensional

private theorem schur_intertwiner_zero_or_bijective {K : Type u} {G : Type v} {V₁ V₂ : Type*}
    [Field K] [Group G] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {ρ₁ : Representation K G V₁} {ρ₂ : Representation K G V₂}
    (h₁ : ρ₁.IsIrreducible) (h₂ : ρ₂.IsIrreducible) (T : ρ₁.IntertwiningMap ρ₂) :
    T = 0 ∨ Function.Bijective T.toLinearMap := by
  have := h₁
  have := h₂
  exact (Representation.IsIrreducible.bijective_or_eq_zero T).symm

private theorem schur_end_eq_smul_id {K : Type u} {G : Type v} {V : Type*} [Field K]
    [IsAlgClosed K] [Group G] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {ρ : Representation K G V} (hρ : ρ.IsIrreducible) (T : ρ.IntertwiningMap ρ) :
    ∃ c : K, T.toLinearMap = c • LinearMap.id := by
  have := hρ
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)).2 T
  exact ⟨c, by rw [← hc]; rfl⟩

private theorem finrank_intertwiner_irred_self {K : Type u} {G : Type v} {V : Type*} [Field K]
    [IsAlgClosed K] [Group G] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {ρ : Representation K G V} (hρ : ρ.IsIrreducible) :
    Module.finrank K (ρ.IntertwiningMap ρ) = 1 := by
  have := hρ
  exact Representation.IsIrreducible.finrank_intertwiningMap_self ρ

private noncomputable def intertwinerCongrEquiv {K : Type u} {G : Type v} {V₁ V₂ W₁ W₂ : Type*}
    [Field K] [Group G]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]
    {ρ₁ : Representation K G V₁} {ρ₂ : Representation K G V₂}
    {σ₁ : Representation K G W₁} {σ₂ : Representation K G W₂}
    (h₁ : IsIsoRep ρ₁ σ₁) (h₂ : IsIsoRep ρ₂ σ₂) :
    (ρ₁.IntertwiningMap ρ₂) ≃ₗ[K] (σ₁.IntertwiningMap σ₂) := by
  let φ₁ : ρ₁.Equiv σ₁ := Classical.choice h₁
  let φ₂ : ρ₂.Equiv σ₂ := Classical.choice h₂
  exact
    { toFun := fun T => (φ₂.toIntertwiningMap.comp T).comp φ₁.symm.toIntertwiningMap
      invFun := fun S => (φ₂.symm.toIntertwiningMap.comp S).comp φ₁.toIntertwiningMap
      map_add' := fun T₁ T₂ => Representation.IntertwiningMap.ext (by
        ext v
        change φ₂ (T₁ (φ₁.symm v) + T₂ (φ₁.symm v)) = φ₂ (T₁ (φ₁.symm v)) + φ₂ (T₂ (φ₁.symm v))
        exact map_add φ₂ _ _)
      map_smul' := fun c T => Representation.IntertwiningMap.ext (by
        ext v
        change φ₂ (c • T (φ₁.symm v)) = c • φ₂ (T (φ₁.symm v))
        exact map_smul φ₂ c _)
      left_inv := fun T => Representation.IntertwiningMap.ext (by
        ext v
        change φ₂.symm (φ₂ (T (φ₁.symm (φ₁ v)))) = T v
        rw [φ₁.symm_apply_apply, φ₂.symm_apply_apply])
      right_inv := fun S => Representation.IntertwiningMap.ext (by
        ext v
        change φ₂ (φ₂.symm (S (φ₁ (φ₁.symm v)))) = S v
        rw [φ₁.apply_symm_apply, φ₂.apply_symm_apply]) }

private theorem repChar_prod_aux {K : Type u} {G : Type v} {V₁ V₂ : Type*} [Field K] [Group G]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    (ρ₁ : Representation K G V₁) (ρ₂ : Representation K G V₂) (g : G) :
    (ρ₁.prod ρ₂).character g = ρ₁.character g + ρ₂.character g := by
  dsimp only [Representation.character]
  have h : (ρ₁.prod ρ₂) g = LinearMap.prodMap (ρ₁ g) (ρ₂ g) := rfl
  rw [h, LinearMap.trace_prodMap']


private theorem repChar_pi {K : Type u} {G : Type v} {ι : Type*} [Fintype ι] {V : ι → Type*}
    [Field K] [Group G] [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, FiniteDimensional K (V i)]
    (ρ : ∀ i : ι, Representation K G (V i)) (g : G) :
    Representation.character (piGroupRep ρ) g = ∑ i : ι, Representation.character (ρ i) g := by
  let instDec := Classical.decEq ι
  have hgen : ∀ (s : Finset ι),
      Representation.character (piGroupRep (fun i : s => ρ i.val)) g = ∑ i ∈ s,
        Representation.character (ρ i) g := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hsub : Subsingleton (∀ i : (∅ : Finset ι), V i.val) :=
        ⟨fun f₁ f₂ => funext fun ⟨_, hi⟩ => absurd hi (Finset.notMem_empty _)⟩
      have htr0 : Representation.character (piGroupRep (fun i : (∅ : Finset ι) => ρ i.val)) g =
        0 := by
        dsimp only [Representation.character]
        have hzero : (piGroupRep (fun i : (∅ : Finset ι) => ρ i.val)) g = 0 :=
          LinearMap.ext fun _ => Subsingleton.elim _ _
        rw [hzero, map_zero]
      rw [htr0, Finset.sum_empty]
    | insert a s ha ih =>
      let e : (∀ i : (insert a s : Finset ι), V i.val) ≃ₗ[K]
          V a × (∀ i : s, V i.val) :=
        { toFun := fun f =>
            (f ⟨a, Finset.mem_insert_self a s⟩,
              fun i => f ⟨i.val, Finset.mem_insert_of_mem i.property⟩)
          invFun := fun p i =>
            if h : i.val = a then Eq.rec (motive := fun x _ => V x) p.fst h.symm
            else p.snd ⟨i.val, (Finset.mem_insert.mp i.property).resolve_left h⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun f => by
            funext ⟨x, hx⟩
            dsimp only
            by_cases hxa : x = a
            · subst hxa; simp
            · simp [hxa]
          right_inv := fun ⟨va, fs⟩ => by
            apply Prod.ext
            · simp
            · funext i
              have hne : i.val ≠ a := fun h => ha (h ▸ i.property)
              simp [hne] }
      have hiso : IsIsoRep
          (piGroupRep (fun i : (insert a s : Finset ι) => ρ i.val))
          (Representation.prod (ρ a) (piGroupRep (fun i : s => ρ i.val))) :=
        ⟨mkEquivRep e fun _ _ => rfl⟩
      rw [repChar_eq_of_isIso hiso g, repChar_prod_aux, ih, Finset.sum_insert ha]
  let eUniv : (∀ i : ι, V i) ≃ₗ[K] (∀ i : (Finset.univ : Finset ι), V i.val) :=
    { toFun := fun f i => f i.val
      invFun := fun f i => f ⟨i, Finset.mem_univ i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hiso : IsIsoRep (piGroupRep ρ)
      (piGroupRep (fun i : (Finset.univ : Finset ι) => ρ i.val)) :=
    ⟨mkEquivRep eUniv fun _ _ => rfl⟩
  rw [repChar_eq_of_isIso hiso g, hgen Finset.univ]


private theorem maschke_exists_invariant_compl {K : Type u} {G : Type v} {V : Type*} [Field K]
    [Group G] [Fintype G] (hcard : (Fintype.card G : K) ≠ 0)
    [AddCommGroup V] [Module K V] (ρ : Representation K G V)
    (W : Submodule K V) (hW : ∀ g : G, ∀ w ∈ W, ρ g w ∈ W) :
    ∃ W' : Submodule K V,
      (∀ g : G, ∀ w ∈ W', ρ g w ∈ W') ∧ IsCompl W W' := by
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl W
  let π : V →ₗ[K] V := W.subtype.comp (Submodule.projectionOnto W U hU)
  have hπ_mem : ∀ v : V, π v ∈ W := fun v => (Submodule.projectionOnto W U hU v).property
  have hπ_fix : ∀ w ∈ W, π w = w := fun w hw => by
    change (Submodule.projectionOnto W U hU w).val = w
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hU ⟨w, hw⟩)
  let P : V →ₗ[K] V :=
    (Fintype.card G : K)⁻¹ • ∑ g : G, (ρ g).comp (π.comp (ρ g⁻¹))
  have hP_act : ∀ (h : G) (v : V), P (ρ h v) = ρ h (P v) := by
    intro h v
    dsimp only [P]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g => ?_
    change ρ g (π (ρ g⁻¹ (ρ h v))) = ρ h (ρ (h⁻¹ * g) (π (ρ (h⁻¹ * g)⁻¹ v)))
    rw [← mul_apply_eq_comp (ρ h), ← map_mul, mul_inv_cancel_left,
      mul_inv_rev, inv_inv, map_mul, mul_apply_eq_comp]
  have hP_mem : ∀ v : V, P v ∈ W := by
    intro v
    dsimp only [P]
    rw [LinearMap.smul_apply, LinearMap.sum_apply]
    exact W.smul_mem _ (W.sum_mem fun g _ => hW g _ (hπ_mem _))
  have hP_fix : ∀ w ∈ W, P w = w := by
    intro w hw
    dsimp only [P]
    rw [LinearMap.smul_apply, LinearMap.sum_apply]
    have hterm : ∀ g : G, ((ρ g).comp (π.comp (ρ g⁻¹))) w = w := by
      intro g
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hπ_fix _ (hW g⁻¹ w hw),
        ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
      rfl
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul K, smul_smul,
      inv_mul_cancel₀ hcard, one_smul]
  refine ⟨LinearMap.ker P, fun g v hv => ?_, ?_⟩
  · rw [LinearMap.mem_ker] at hv ⊢
    rw [hP_act, hv, map_zero]
  · rw [isCompl_iff]
    constructor
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      intro v hv
      have hvW : v ∈ W := hv.left
      have hvK : v ∈ LinearMap.ker P := hv.right
      rw [LinearMap.mem_ker, hP_fix v hvW] at hvK
      exact hvK
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro v
      have hdecomp : v = P v + (v - P v) := by abel
      rw [hdecomp]
      refine Submodule.add_mem_sup (hP_mem v) ?_
      rw [LinearMap.mem_ker, map_sub, hP_fix _ (hP_mem v), sub_self]


private theorem isIso_prod_of_isCompl {K : Type u} {G : Type v} {V : Type*} [Field K] [Group G]
    [AddCommGroup V] [Module K V] (ρ : Representation K G V)
    {W₁ W₂ : Submodule K V}
    (hW₁ : ∀ g : G, ∀ w ∈ W₁, ρ g w ∈ W₁)
    (hW₂ : ∀ g : G, ∀ w ∈ W₂, ρ g w ∈ W₂) (hc : IsCompl W₁ W₂) :
    IsIsoRep ρ (Representation.prod (subRep ρ W₁ hW₁) (subRep ρ W₂ hW₂)) := by
  refine ⟨mkEquivRep (Submodule.prodEquivOfIsCompl W₁ W₂ hc).symm fun g v => ?_⟩
  apply (Submodule.prodEquivOfIsCompl W₁ W₂ hc).injective
  rw [LinearEquiv.apply_symm_apply]
  let p := (Submodule.prodEquivOfIsCompl W₁ W₂ hc).symm v
  have hp : p.fst.val + p.snd.val = v := by
    have := (Submodule.prodEquivOfIsCompl W₁ W₂ hc).apply_symm_apply v
    exact this
  change ρ g v = ρ g p.fst.val + ρ g p.snd.val
  rw [← map_add, hp]

private def finCastLinearEquiv (K : Type u) [Field K] {n m : ℕ} (h : n = m) :
    (Fin n → K) ≃ₗ[K] (Fin m → K) where
  toFun f k := f (k.cast h.symm)
  invFun f k := f (k.cast h)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := funext fun _ => rfl
  right_inv _ := funext fun _ => rfl

private def finCastGroupRep {K : Type u} {G : Type v} [Field K] [Group G] {n m : ℕ} (h : n = m)
    (ρ : Representation K G (Fin n → K)) : Representation K G (Fin m → K) where
  toFun g :=
    ((finCastLinearEquiv K h).toLinearMap).comp
      ((ρ g).comp (finCastLinearEquiv K h).symm.toLinearMap)
  map_one' := by
    apply LinearMap.ext; intro f; funext k
    change ρ 1 (fun i => f (i.cast h)) (k.cast h.symm) = f k
    rw [map_one]; rfl
  map_mul' g₁ g₂ := by
    apply LinearMap.ext; intro f; funext k
    change ρ (g₁ * g₂) (fun i => f (i.cast h)) (k.cast h.symm) =
      ρ g₁ (fun i => ρ g₂ (fun j => f (j.cast h)) (i.cast h |>.cast h.symm))
        (k.cast h.symm)
    rw [map_mul]; rfl

private theorem isIso_finCastGroupRep {K : Type u} {G : Type v} [Field K] [Group G] {n m : ℕ}
    (h : n = m) (ρ : Representation K G (Fin n → K)) :
    IsIsoRep ρ (finCastGroupRep h ρ) :=
  ⟨mkEquivRep (finCastLinearEquiv K h) fun _ _ => rfl⟩

private theorem exists_fin_irred_decomposition {K : Type u} {G : Type v} [Field K] [Group G]
    [Fintype G] (hcard : (Fintype.card G : K) ≠ 0) :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (ρ : Representation K G V), Module.finrank K V = n →
      ∃ (m : ℕ) (d : Fin m → ℕ) (σ : ∀ j : Fin m, Representation K G (Fin (d j) → K)),
        (∀ j : Fin m, Representation.IsIrreducible (σ j)) ∧ IsIsoRep ρ (piGroupRep σ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ ρ hdim
    by_cases h0 : n = 0
    · subst h0
      have hsub : Subsingleton V := Module.finrank_zero_iff.mp hdim
      refine ⟨0, Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, ?_⟩
      let e0 : V ≃ₗ[K] (∀ j : Fin 0, Fin (Fin.elim0 j) → K) :=
        { toFun := fun _ j => Fin.elim0 j
          invFun := fun _ => 0
          map_add' := fun _ _ => funext fun j => Fin.elim0 j
          map_smul' := fun _ _ => funext fun j => Fin.elim0 j
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => funext fun j => Fin.elim0 j }
      exact ⟨mkEquivRep e0 fun _ _ => funext fun j => Fin.elim0 j⟩
    · have hpos : 0 < Module.finrank K V := by omega
      have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
      by_cases hirr : Representation.IsIrreducible ρ
      · let b : Module.Basis (Fin n) K V := Module.finBasisOfFinrankEq K V hdim
        let σ0 : Representation K G (Fin n → K) :=
          { toFun := fun g =>
              (b.equivFun.toLinearMap).comp ((ρ g).comp b.equivFun.symm.toLinearMap)
            map_one' := by
              apply LinearMap.ext; intro f; funext i; simp [Finsupp.single_apply]
            map_mul' := fun g h => by
              apply LinearMap.ext; intro f; funext i; simp }
        have hiso0 : IsIsoRep ρ σ0 :=
          ⟨mkEquivRep b.equivFun fun g v => by change b.equivFun (ρ g v) = _; simp [σ0]⟩
        have hirr0 : Representation.IsIrreducible σ0 := isIrredGroupRep_of_iso hiso0 hirr
        refine ⟨1, fun _ => n, fun _ => σ0, fun _ => hirr0, ?_⟩
        let e1 : (Fin n → K) ≃ₗ[K] (Fin 1 → (Fin n → K)) :=
          { toFun := fun v _ => v
            invFun := fun f => f 0
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl
            right_inv := fun f => funext fun i => by fin_cases i; rfl }
        exact isIsoGroupRep_trans hiso0 ⟨mkEquivRep e1 fun _ _ => rfl⟩
      · have hexW : ∃ W : Submodule K V,
            (∀ g : G, ∀ w ∈ W, ρ g w ∈ W) ∧ W ≠ ⊥ ∧ W ≠ ⊤ := by
          rw [isIrreducible_iff] at hirr
          push Not at hirr
          obtain ⟨W, hW, hne⟩ := hirr hnt
          exact ⟨W, hW, hne.left, hne.right⟩
        obtain ⟨W₁, hW₁, hbot, htop⟩ := hexW
        obtain ⟨W₂, hW₂, hcompl⟩ := maschke_exists_invariant_compl hcard ρ W₁ hW₁
        have hsum_dim : Module.finrank K W₁ + Module.finrank K W₂ = n := by
          rw [← hdim]
          exact Submodule.finrank_add_eq_of_isCompl hcompl
        have hd₁_pos : 0 < Module.finrank K W₁ := by
          by_contra hle
          have h0' : Module.finrank K W₁ = 0 := by omega
          have hsub : Subsingleton W₁ := Module.finrank_zero_iff.mp h0'
          apply hbot
          rw [Submodule.eq_bot_iff]
          intro w hw
          exact congrArg Subtype.val (Subsingleton.elim (⟨w, hw⟩ : W₁) 0)
        have hd₂_pos : 0 < Module.finrank K W₂ := by
          by_contra hle
          have h0' : Module.finrank K W₂ = 0 := by omega
          have hsub : Subsingleton W₂ := Module.finrank_zero_iff.mp h0'
          apply htop
          have hW₂_bot : W₂ = ⊥ := by
            rw [Submodule.eq_bot_iff]
            intro w hw
            exact congrArg Subtype.val (Subsingleton.elim (⟨w, hw⟩ : W₂) 0)
          rw [← sup_bot_eq W₁, ← hW₂_bot, hcompl.sup_eq_top]
        obtain ⟨m₁, d₁, σ₁, hσ₁, hiso₁⟩ :=
          ih (Module.finrank K W₁) (by omega) (subRep ρ W₁ hW₁) rfl
        obtain ⟨m₂, d₂, σ₂, hσ₂, hiso₂⟩ :=
          ih (Module.finrank K W₂) (by omega) (subRep ρ W₂ hW₂) rfl
        let d : Fin (m₁ + m₂) → ℕ := Fin.append d₁ d₂
        let σ : ∀ j : Fin (m₁ + m₂), Representation K G (Fin (d j) → K) :=
          Fin.addCases (motive := fun j => Representation K G (Fin (d j) → K))
            (fun j => finCastGroupRep (Fin.append_left d₁ d₂ j).symm (σ₁ j))
            (fun j => finCastGroupRep (Fin.append_right d₁ d₂ j).symm (σ₂ j))
        have hσ_irred : ∀ j : Fin (m₁ + m₂), Representation.IsIrreducible (σ j) := by
          refine Fin.addCases ?_ ?_
          · intro j
            dsimp only [σ]
            rw [Fin.addCases_left]
            exact isIrredGroupRep_of_iso (isIso_finCastGroupRep _ _) (hσ₁ j)
          · intro j
            dsimp only [σ]
            rw [Fin.addCases_right]
            exact isIrredGroupRep_of_iso (isIso_finCastGroupRep _ _) (hσ₂ j)
        let eProd : ((∀ j : Fin m₁, Fin (d₁ j) → K) × (∀ j : Fin m₂, Fin (d₂ j) → K)) ≃ₗ[K]
            (∀ j : Fin (m₁ + m₂), Fin (d j) → K) :=
          { toFun := fun p => Fin.addCases (motive := fun j => Fin (d j) → K)
              (fun j => finCastLinearEquiv K (Fin.append_left d₁ d₂ j).symm (p.fst j))
              (fun j => finCastLinearEquiv K (Fin.append_right d₁ d₂ j).symm (p.snd j))
            invFun := fun f =>
              (fun j => finCastLinearEquiv K (Fin.append_left d₁ d₂ j) (f (Fin.castAdd m₂ j)),
               fun j => finCastLinearEquiv K (Fin.append_right d₁ d₂ j) (f (Fin.natAdd m₁ j)))
            map_add' := fun p₁ p₂ => by
              funext j
              refine Fin.addCases (fun i => ?_) (fun i => ?_) j
              · simp [Fin.addCases_left]
              · simp [Fin.addCases_right]
            map_smul' := fun c p => by
              funext j
              refine Fin.addCases (fun i => ?_) (fun i => ?_) j
              · simp [Fin.addCases_left]
              · simp [Fin.addCases_right]
            left_inv := fun ⟨f₁, f₂⟩ => by
              apply Prod.ext <;> (funext j k; simp [Fin.addCases_left, Fin.addCases_right,
                finCastLinearEquiv])
            right_inv := fun f => by
              funext j
              refine Fin.addCases (fun i => ?_) (fun i => ?_) j
              · funext k; simp [Fin.addCases_left, finCastLinearEquiv]
              · funext k; simp [Fin.addCases_right, finCastLinearEquiv] }
        have hiso_prod : IsIsoRep (Representation.prod (piGroupRep σ₁) (piGroupRep σ₂))
            (piGroupRep σ) := by
          refine ⟨mkEquivRep eProd fun g p => ?_⟩
          funext j
          refine Fin.addCases (fun i => ?_) (fun i => ?_) j
          · funext k
            simp [eProd, piGroupRep, Representation.prod, σ, Fin.addCases_left, finCastGroupRep,
              finCastLinearEquiv]
          · funext k
            simp [eProd, piGroupRep, Representation.prod, σ, Fin.addCases_right, finCastGroupRep,
              finCastLinearEquiv]
        obtain ⟨e₁, he₁⟩ := nonempty_equiv_iff.mp hiso₁
        obtain ⟨e₂, he₂⟩ := nonempty_equiv_iff.mp hiso₂
        have hiso_mid : IsIsoRep
            (Representation.prod (subRep ρ W₁ hW₁) (subRep ρ W₂ hW₂))
            (Representation.prod (piGroupRep σ₁) (piGroupRep σ₂)) :=
          ⟨mkEquivRep (e₁.prodCongr e₂) fun g v => Prod.ext (he₁ g v.fst) (he₂ g v.snd)⟩
        exact ⟨m₁ + m₂, d, σ, hσ_irred,
          isIsoGroupRep_trans (isIso_prod_of_isCompl ρ hW₁ hW₂ hcompl)
            (isIsoGroupRep_trans hiso_mid hiso_prod)⟩

private def intertwinerPiEquiv {K : Type u} {G : Type v} {ι : Type*} {V : ι → Type*}
    {W : Type*} [Field K] [Group G] [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [AddCommGroup W] [Module K W]
    (ρ : ∀ i : ι, Representation K G (V i)) (σ : Representation K G W) :
    Representation.IntertwiningMap σ (piGroupRep ρ) ≃ₗ[K] (∀ i : ι,
      Representation.IntertwiningMap σ (ρ i)) where
  toFun T i :=
    mkIntertwiner ((LinearMap.proj i).comp T.toLinearMap)
      (fun g w => congrFun (intertwiner_map_act T g w) i)
  invFun f :=
    mkIntertwiner (LinearMap.pi fun i => (f i).toLinearMap)
      (fun g w => funext fun i => intertwiner_map_act (f i) g w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := Representation.IntertwiningMap.ext (LinearMap.ext fun _ => rfl)
  right_inv _ := funext fun _ => Representation.IntertwiningMap.ext (LinearMap.ext fun _ => rfl)

private noncomputable def intertwinerPiLeftEquiv {K : Type u} {G : Type v} {ι : Type*} [Fintype ι]
    {V : ι → Type*} {W : Type*} [Field K] [Group G]
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [AddCommGroup W] [Module K W]
    (ρ : ∀ i : ι, Representation K G (V i)) (σ : Representation K G W) :
    Representation.IntertwiningMap (piGroupRep ρ) σ ≃ₗ[K] (∀ i : ι,
      Representation.IntertwiningMap (ρ i) σ) := by
  let instDec := Classical.decEq ι
  exact
    { toFun := fun T i =>
        { toLinearMap := T.toLinearMap.comp (LinearMap.single K V i)
          isIntertwining' := fun g => LinearMap.ext fun v => by
            have hsingle : (piGroupRep ρ) g (LinearMap.single K V i v) =
                LinearMap.single K V i ((ρ i) g v) := by
              funext j
              by_cases hij : j = i
              · subst hij; simp [piGroupRep]
              · simp [piGroupRep, hij]
            change T.toLinearMap (LinearMap.single K V i ((ρ i) g v)) =
              σ g (T.toLinearMap (LinearMap.single K V i v))
            rw [← hsingle, intertwiner_map_act T] }
      invFun := fun f =>
        { toLinearMap := ∑ i : ι, (f i).toLinearMap.comp (LinearMap.proj i)
          isIntertwining' := fun g => LinearMap.ext fun v => by
            simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
              map_sum, piGroupRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk,
              AddHom.coe_mk]
            exact Finset.sum_congr rfl fun i _ => intertwiner_map_act (f i) g (v i) }
      map_add' := fun _ _ => funext fun _ => Representation.IntertwiningMap.ext (by ext; rfl)
      map_smul' := fun _ _ => funext fun _ => Representation.IntertwiningMap.ext (by ext; rfl)
      left_inv := fun T => by
        apply Representation.IntertwiningMap.ext
        apply LinearMap.ext
        intro v
        have hv : v = ∑ i : ι, LinearMap.single K V i (v i) := by
          funext j
          simp [Finset.sum_apply]
        conv_rhs => rw [hv]
        simp [map_sum]
      right_inv := fun f => by
        funext i
        apply Representation.IntertwiningMap.ext
        ext v
        simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.proj_apply,
          LinearMap.single_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          simp [Pi.single_eq_of_ne hji]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot }

private noncomputable def intertwinerRegEquiv {K : Type u} {G : Type v} {V : Type*} [Field K]
    [Group G] [Fintype G] [AddCommGroup V] [Module K V] (ρ : Representation K G V) :
    Representation.IntertwiningMap (regRepFun K G) ρ ≃ₗ[K] V := by
  let instDec := Classical.decEq G
  exact
    { toFun := fun T => T.toLinearMap (Pi.single 1 1)
      invFun := fun v =>
        { toLinearMap :=
            { toFun := fun f => ∑ g : G, f g • ρ g v
              map_add' := fun f₁ f₂ => by
                simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
              map_smul' := fun c f => by
                simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
                  RingHom.id_apply] }
          isIntertwining' := fun h => LinearMap.ext fun f => by
            change (∑ g : G, f (h⁻¹ * g) • ρ g v) = ρ h (∑ g : G, f g • ρ g v)
            rw [map_sum]
            refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g => ?_
            change f (h⁻¹ * g) • ρ g v = ρ h (f (h⁻¹ * g) • ρ (h⁻¹ * g) v)
            rw [map_smul, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left] }
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun T => by
        apply Representation.IntertwiningMap.ext
        apply LinearMap.ext
        intro f
        have hf : f = ∑ g : G, f g • (regRepFun K G) g (Pi.single 1 1) := by
          funext x
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, regRepFun,
            MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
          rw [Finset.sum_eq_single x]
          · simp
          · intro g _ hgx
            have hne : g⁻¹ * x ≠ 1 := fun h => hgx (inv_mul_eq_one.mp h)
            simp [hne]
          · intro hnot; exact absurd (Finset.mem_univ x) hnot
        conv_rhs => rw [hf]
        simp only [map_sum, map_smul]
        exact Finset.sum_congr rfl fun g _ => by rw [intertwiner_map_act T]
      right_inv := fun v => by
        change (∑ g : G, (Pi.single 1 (1 : K) : G → K) g • ρ g v) = v
        rw [Finset.sum_eq_single 1]
        · simp [map_one]
        · intro g _ hg1; simp [Pi.single_eq_of_ne hg1]
        · intro hnot; exact absurd (Finset.mem_univ 1) hnot }


private def avgGroupIntertwiner {K : Type u} {G : Type v} {W₁ W₂ : Type*} [Field K] [Group G]
    [Fintype G] [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]
    (σ₁ : Representation K G W₁) (σ₂ : Representation K G W₂) (f : W₂ →ₗ[K] W₁) :
    Representation.IntertwiningMap σ₂ σ₁ :=
  mkIntertwiner (∑ g : G, (σ₁ g).comp (f.comp (σ₂ g⁻¹))) fun h v => by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g => ?_
    change σ₁ g (f (σ₂ g⁻¹ (σ₂ h v))) =
      σ₁ h (σ₁ (h⁻¹ * g) (f (σ₂ (h⁻¹ * g)⁻¹ v)))
    rw [← mul_apply_eq_comp (σ₁ h), ← map_mul, mul_inv_cancel_left,
      mul_inv_rev, inv_inv, map_mul, mul_apply_eq_comp]

private theorem avgGroupIntertwiner_entry {K : Type u} {G : Type v} {W₁ W₂ η₁ η₂ : Type*}
    [Field K] [Group G] [Fintype G]
    [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]
    [Fintype η₁] [DecidableEq η₁] [Fintype η₂] [DecidableEq η₂]
    (σ₁ : Representation K G W₁) (σ₂ : Representation K G W₂)
    (e₁ : Module.Basis η₁ K W₁) (e₂ : Module.Basis η₂ K W₂)
    (i₁ j₁ : η₁) (i₂ j₂ : η₂) :
    e₁.repr ((avgGroupIntertwiner σ₁ σ₂ ((e₂.coord i₂).smulRight (e₁ j₁))).toLinearMap (e₂ j₂)) i₁ =
      ∑ g : G, LinearMap.toMatrix e₁ e₁ (σ₁ g) i₁ j₁ *
        LinearMap.toMatrix e₂ e₂ (σ₂ g⁻¹) i₂ j₂ := by
  dsimp only [avgGroupIntertwiner, mkIntertwiner, LinearMap.intertwiningMap_of_isIntertwiningMap]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smulRight_apply,
    Module.Basis.coord_apply, map_sum, map_smul]
  rw [show ∀ (S : Finset G) (F : G → η₁ →₀ K), (∑ g ∈ S, F g) i₁ = ∑ g ∈ S, F g i₁ from
    fun S F => map_sum (Finsupp.applyAddHom i₁) F S]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    mul_comm]

end Part1Private



/-- The character of a product representation is the sum of the characters. -/
theorem character_prod {K : Type u} {G : Type v} {V₁ V₂ : Type*} [Field K] [Group G]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    (ρ₁ : Representation K G V₁) (ρ₂ : Representation K G V₂) (g : G) :
    (ρ₁.prod ρ₂).character g = ρ₁.character g + ρ₂.character g :=
  repChar_prod_aux ρ₁ ρ₂ g

/-- The character of a finite indexed product representation is the sum of the characters. -/
theorem character_pi {K : Type u} {G : Type v} {ι : Type*} [Fintype ι] {V : ι → Type*}
    [Field K] [Group G] [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, FiniteDimensional K (V i)]
    (ρ : ∀ i : ι, Representation K G (V i)) (g : G) :
    (piGroupRep ρ).character g = ∑ i : ι, (ρ i).character g :=
  repChar_pi ρ g

/-- Defining equations and power character law for iterated tensor powers `tensorPowRep`. -/
theorem tensorPowRep_zero_succ_and_character {K : Type u} {G : Type v} {V : Type u} [Field K]
    [Group G] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Representation K G V) (g : G) (k : ℕ) :
    tensorPowRep ρ 0 = Representation.trivial K G K ∧
    tensorPowRep ρ (k + 1) = Representation.tprod ρ (tensorPowRep ρ k) ∧
    (tensorPowRep ρ k).character g = (ρ.character g) ^ k := by
  refine ⟨rfl, rfl, ?_⟩
  induction k with
  | zero =>
    change LinearMap.trace K K LinearMap.id = (ρ.character g) ^ 0
    rw [LinearMap.trace_id, Module.finrank_self, Nat.cast_one, pow_zero]
  | succ k ih =>
    change (Representation.tprod ρ (tensorPowRep ρ k)).character g = (ρ.character g) ^ (k + 1)
    rw [Representation.char_tensor, Pi.mul_apply, ih, pow_succ']


/-- **Schur's (1905) Matrix-Coefficient and First Character Orthogonality Relations** across every
algebraically closed field `K` with `(|G| : K) ≠ 0`, including `(finrank K V₁ : K) ≠ 0`. -/
theorem schur_matrix_coeff_and_first_orthogonality {K : Type u} {G : Type v}
    {V₁ V₂ ι₁ ι₂ : Type*} [Field K] [IsAlgClosed K] [Group G] [Fintype G]
    (hcard : (Fintype.card G : K) ≠ 0)
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (ρ₁ : Representation K G V₁) (ρ₂ : Representation K G V₂)
    (h₁ : Representation.IsIrreducible ρ₁) (h₂ : Representation.IsIrreducible ρ₂)
    (b₁ : Module.Basis ι₁ K V₁) (b₂ : Module.Basis ι₂ K V₂) :
    (Module.finrank K V₁ : K) ≠ 0 ∧
    (∀ i₁ j₁ i₂ j₂ : ι₁,
      (Fintype.card ι₁ : K) *
        (∑ g : G, LinearMap.toMatrix b₁ b₁ (ρ₁ g) i₁ j₁ *
          LinearMap.toMatrix b₁ b₁ (ρ₁ g⁻¹) i₂ j₂) =
        if j₁ = i₂ ∧ i₁ = j₂ then (Fintype.card G : K) else 0) ∧
    (¬ Nonempty (ρ₁.Equiv ρ₂) → ∀ (i₁ j₁ : ι₁) (i₂ j₂ : ι₂),
      ∑ g : G, LinearMap.toMatrix b₁ b₁ (ρ₁ g) i₁ j₁ *
        LinearMap.toMatrix b₂ b₂ (ρ₂ g⁻¹) i₂ j₂ = 0) ∧
    (Nonempty (ρ₁.Equiv ρ₂) → charInner ρ₁.character ρ₂.character = 1) ∧
    (¬ Nonempty (ρ₁.Equiv ρ₂) → charInner ρ₁.character ρ₂.character = 0) := by
  have hself : ∀ i₁ j₁ i₂ j₂ : ι₁,
      (Fintype.card ι₁ : K) *
        (∑ g : G, LinearMap.toMatrix b₁ b₁ (ρ₁ g) i₁ j₁ *
          LinearMap.toMatrix b₁ b₁ (ρ₁ g⁻¹) i₂ j₂) =
        if j₁ = i₂ ∧ i₁ = j₂ then (Fintype.card G : K) else 0 := by
    intro i₁ j₁ i₂ j₂
    let f : V₁ →ₗ[K] V₁ := (b₁.coord i₂).smulRight (b₁ j₁)
    let T := avgGroupIntertwiner ρ₁ ρ₁ f
    obtain ⟨c, hc⟩ := schur_end_eq_smul_id h₁ T
    have htr : (Fintype.card ι₁ : K) * c = if j₁ = i₂ then (Fintype.card G : K) else 0 := by
      have h1 := congrArg (LinearMap.trace K V₁) hc
      change LinearMap.trace K V₁ (∑ g : G, (ρ₁ g).comp (f.comp (ρ₁ g⁻¹))) = _ at h1
      rw [map_sum, map_smul, LinearMap.trace_id, Module.finrank_eq_card_basis b₁,
        smul_eq_mul, mul_comm] at h1
      have hterm : ∀ g : G, LinearMap.trace K V₁ ((ρ₁ g).comp (f.comp (ρ₁ g⁻¹))) =
          LinearMap.trace K V₁ f := by
        intro g
        rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc,
          ← Module.End.mul_eq_comp (ρ₁ g⁻¹) (ρ₁ g), ← map_mul, inv_mul_cancel, map_one,
          Module.End.one_eq_id, LinearMap.comp_id]
      simp_rw [hterm] at h1
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
      have hf_tr : LinearMap.trace K V₁ f = if j₁ = i₂ then 1 else 0 := by
        dsimp only [f]
        rw [LinearMap.trace_smulRight, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_apply]
      rw [hf_tr] at h1
      rw [← h1]
      split_ifs <;> ring
    have hmat : (∑ g : G, LinearMap.toMatrix b₁ b₁ (ρ₁ g) i₁ j₁ *
          LinearMap.toMatrix b₁ b₁ (ρ₁ g⁻¹) i₂ j₂) =
        if i₁ = j₂ then c else 0 := by
      rw [← avgGroupIntertwiner_entry ρ₁ ρ₁ b₁ b₁ i₁ j₁ i₂ j₂]
      change b₁.repr (T.toLinearMap (b₁ j₂)) i₁ = _
      rw [hc, LinearMap.smul_apply, LinearMap.id_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply,
        Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
      by_cases h : i₁ = j₂
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hmat]
    by_cases h12 : i₁ = j₂
    · simp only [h12, ↓reduceIte, and_true, htr]
    · simp only [h12, ↓reduceIte, and_false, mul_zero]
  have hdim_ne : (Module.finrank K V₁ : K) ≠ 0 := by
    have hnt : Nontrivial V₁ := ((isIrreducible_iff _).mp h₁).left
    have hne : Nonempty ι₁ := by
      by_contra h
      have : IsEmpty ι₁ := not_nonempty_iff.mp h
      have h0 : Module.finrank K V₁ = 0 := by
        rw [Module.finrank_eq_card_basis b₁, Fintype.card_eq_zero]
      have hsub : Subsingleton V₁ := Module.finrank_zero_iff.mp h0
      exact not_subsingleton V₁ hsub
    obtain ⟨i₀⟩ := hne
    have h0 := hself i₀ i₀ i₀ i₀
    simp only [and_self, ↓reduceIte] at h0
    rw [Module.finrank_eq_card_basis b₁]
    intro hzero
    rw [hzero, zero_mul] at h0
    exact hcard h0.symm
  refine ⟨hdim_ne, hself, ?_, ?_, ?_⟩
  · intro hnoniso i₁ j₁ i₂ j₂
    let f : V₂ →ₗ[K] V₁ := (b₂.coord i₂).smulRight (b₁ j₁)
    let T := avgGroupIntertwiner ρ₁ ρ₂ f
    have hT0 : T = 0 := by
      rcases schur_intertwiner_zero_or_bijective h₂ h₁ T with h0 | hbij
      · exact h0
      · exfalso
        exact hnoniso (isIsoGroupRep_symm ⟨mkEquivRep (LinearEquiv.ofBijective T.toLinearMap hbij)
          (intertwiner_map_act T)⟩)
    rw [← avgGroupIntertwiner_entry ρ₁ ρ₂ b₁ b₂ i₁ j₁ i₂ j₂]
    change b₁.repr (T.toLinearMap (b₂ j₂)) i₁ = 0
    rw [hT0]
    change b₁.repr ((0 : V₂ →ₗ[K] V₁) (b₂ j₂)) i₁ = 0
    simp
  · intro hiso
    let : Invertible (Nat.card G : K) := invertible_natCard_of_fintype_ne hcard
    have := h₁
    have := h₂
    have horth := Representation.char_orthonormal ρ₁ ρ₂
    rw [Nat.card_eq_fintype_card, ite_eq_left (isIsoGroupRep_symm hiso)] at horth
    exact horth
  · intro hnoniso
    let : Invertible (Nat.card G : K) := invertible_natCard_of_fintype_ne hcard
    have := h₁
    have := h₂
    have horth := Representation.char_orthonormal ρ₁ ρ₂
    rw [Nat.card_eq_fintype_card, ite_eq_right (fun h => hnoniso (isIsoGroupRep_symm h))] at horth
    exact horth


/-- A complete system of pairwise non-isomorphic irreducible representations of `G` over `K`. -/
structure CompleteIrrepSystem (K : Type u) (G : Type v) [Field K] [Group G]
    (r : ℕ) (d : Fin r → ℕ) where
  /-- The `i`-th irreducible representation on `Fin (d i) → K`. -/
  rep : ∀ i : Fin r, Representation K G (Fin (d i) → K)
  /-- Every member of the system is irreducible. -/
  irred : ∀ i : Fin r, Representation.IsIrreducible (rep i)
  /-- Distinct members of the system are non-isomorphic. -/
  pairwise_noniso : ∀ i j : Fin r, i ≠ j → ¬ Nonempty ((rep i).Equiv (rep j))
  /-- Every finite-dimensional irreducible representation in universe `u` is isomorphic to some
  member of the system. -/
  complete : ∀ {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Representation K G V), ρ.IsIrreducible → ∃ i : Fin r, Nonempty (ρ.Equiv (rep i))

/-- Every finite group admits a finite complete system of irreducible representations over any
field `K` with `(|G| : K) ≠ 0`. -/
theorem exists_completeIrrepSystem (K : Type u) (G : Type v) [Field K]
    [Group G] [Fintype G] (hcard : (Fintype.card G : K) ≠ 0) :
    ∃ (r : ℕ) (d : Fin r → ℕ), Nonempty (CompleteIrrepSystem K G r d) := by
  let instDecEqG := Classical.decEq G
  obtain ⟨m, d', σ, hσ_irred, hiso_reg⟩ :=
    exists_fin_irred_decomposition hcard (Fintype.card G) (regRepFun K G)
      (by rw [Module.finrank_pi, Fintype.card_eq_sum_ones])
  -- Deduplicate `Fin m` by keeping the first index in each isomorphism class.
  let instDecIso : DecidableRel (fun j₁ j₂ : Fin m => IsIsoRep (σ j₁) (σ j₂)) :=
    fun _ _ => Classical.propDecidable _
  let keepFinset : Finset (Fin m) :=
    Finset.univ.filter fun j => ∀ j' : Fin m, j'.val < j.val → ¬ IsIsoRep (σ j') (σ j)
  let r : ℕ := keepFinset.card
  let eKeep : Fin r ≃ keepFinset := (Fintype.equivFinOfCardEq (Fintype.card_coe keepFinset)).symm
  let d : Fin r → ℕ := fun i => d' (eKeep i).val
  let rep : ∀ i : Fin r, Representation K G (Fin (d i) → K) := fun i => σ (eKeep i).val
  have hrep_irred : ∀ i : Fin r, Representation.IsIrreducible (rep i) :=
    fun i => hσ_irred (eKeep i).val
  have hrep_noniso : ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ → ¬ IsIsoRep (rep i₁) (rep i₂) := by
    intro i₁ i₂ hne hiso
    have hval_ne : (eKeep i₁).val ≠ (eKeep i₂).val := fun hv =>
      hne (eKeep.injective (Subtype.ext hv))
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hval_ne) with hlt | hgt
    · exact (Finset.mem_filter.mp (eKeep i₂).property).right (eKeep i₁).val hlt hiso
    · exact (Finset.mem_filter.mp (eKeep i₁).property).right (eKeep i₂).val hgt
        (isIsoGroupRep_symm hiso)
  have hcover_m : ∀ j : Fin m, ∃ i : Fin r, IsIsoRep (σ j) (rep i) := by
    intro j
    have hex : ∃ n : ℕ, ∃ j' : Fin m, j'.val = n ∧ IsIsoRep (σ j') (σ j) :=
      ⟨j.val, j, rfl, isIsoGroupRep_refl _⟩
    let instDecEx := Classical.decPred fun n : ℕ =>
      ∃ j' : Fin m, j'.val = n ∧ IsIsoRep (σ j') (σ j)
    let n₀ := Nat.find hex
    obtain ⟨j₀, hj₀_val, hj₀_iso⟩ := Nat.find_spec hex
    have hj₀_mem : j₀ ∈ keepFinset := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, fun j' hlt hiso' => ?_⟩
      exact Nat.find_min hex (hj₀_val ▸ hlt) ⟨j', rfl, isIsoGroupRep_trans hiso' hj₀_iso⟩
    let i₀ : Fin r := eKeep.symm ⟨j₀, hj₀_mem⟩
    have heq_j : (eKeep i₀).val = j₀ := congrArg Subtype.val (eKeep.apply_symm_apply ⟨j₀, hj₀_mem⟩)
    have hiso_eq : ∀ (j₁ j₂ : Fin m), j₁ = j₂ → IsIsoRep (σ j₁) (σ j₂) := by
      intro j₁ j₂ h; subst h; exact isIsoGroupRep_refl _
    exact ⟨i₀, isIsoGroupRep_trans (isIsoGroupRep_symm hj₀_iso)
      (hiso_eq j₀ (eKeep i₀).val heq_j.symm)⟩
  refine ⟨r, d, ⟨⟨rep, hrep_irred, hrep_noniso, fun {V} _ _ _ ρ hρ => ?_⟩⟩⟩
  -- Embed any irreducible `ρ` into `regRepFun K G` via a nonzero dual functional.
  have hnt : Nontrivial V := ((isIrreducible_iff _).mp hρ).left
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let bV := Module.finBasis K V
  have hcoord_ne : ∃ a : Fin (Module.finrank K V), bV.repr v₀ a ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv₀
    rw [← bV.sum_repr v₀]
    exact Finset.sum_eq_zero fun a _ => by rw [hall a, zero_smul]
  obtain ⟨a₀, ha₀⟩ := hcoord_ne
  let φ : Module.Dual K V := bV.coord a₀
  let T_reg : Representation.IntertwiningMap ρ (regRepFun K G) :=
    { toLinearMap :=
        { toFun := fun v g => φ (ρ g⁻¹ v)
          map_add' := fun v₁ v₂ => funext fun g => by rw [map_add, map_add]; rfl
          map_smul' := fun c v => funext fun g => by rw [map_smul, map_smul]; rfl }
      isIntertwining' := fun h => LinearMap.ext fun v => funext fun g => by
        change φ (ρ g⁻¹ (ρ h v)) = φ (ρ (h⁻¹ * g)⁻¹ v)
        rw [mul_inv_rev, inv_inv, map_mul, mul_apply_eq_comp] }
  obtain ⟨eReg, heReg⟩ := nonempty_equiv_iff.mp hiso_reg
  let T_pi : Representation.IntertwiningMap ρ (piGroupRep σ) :=
    { toLinearMap := eReg.toLinearMap.comp T_reg.toLinearMap
      isIntertwining' := fun g => LinearMap.ext fun v => by
        change eReg (T_reg.toLinearMap (ρ g v)) =
          (piGroupRep σ) g (eReg (T_reg.toLinearMap v))
        rw [intertwiner_map_act T_reg, heReg] }
  have hT_pi_ne : T_pi ≠ 0 := by
    intro h0
    have hval : T_pi.toLinearMap v₀ = 0 := by rw [h0]; rfl
    have hreg0 : T_reg.toLinearMap v₀ = 0 := eReg.injective (hval.trans (map_zero eReg).symm)
    have h1 : T_reg.toLinearMap v₀ 1 = 0 := congrFun hreg0 1
    change φ (ρ 1⁻¹ v₀) = 0 at h1
    rw [inv_one, map_one] at h1
    exact ha₀ h1
  have hex_j : ∃ j : Fin m, intertwinerPiEquiv σ ρ T_pi j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hT_pi_ne
    exact (intertwinerPiEquiv σ ρ).injective (funext fun j => (hall j).trans rfl)
  obtain ⟨j, hj⟩ := hex_j
  rcases schur_intertwiner_zero_or_bijective hρ (hσ_irred j) (intertwinerPiEquiv σ ρ T_pi j) with
    h0 | hbij
  · exact absurd h0 hj
  · obtain ⟨i, hi⟩ := hcover_m j
    exact ⟨i, isIsoGroupRep_trans
      ⟨mkEquivRep (LinearEquiv.ofBijective (intertwinerPiEquiv σ ρ T_pi j).toLinearMap hbij)
        (intertwiner_map_act (intertwinerPiEquiv σ ρ T_pi j))⟩ hi⟩


section Part1SecondOrthHelpers

private def conjClassFinset {G : Type v} [Group G] [Fintype G] [DecidableEq G]
    (g : G) : Finset G :=
  Finset.univ.image fun x : G => x * g * x⁻¹

private def conjClassesFinset (G : Type v) [Group G] [Fintype G] [DecidableEq G] :
    Finset (Finset G) :=
  Finset.univ.image conjClassFinset


private theorem card_centralizer_mul_card_conjClass {G : Type v} [Group G] [Fintype G]
    [DecidableEq G] (h : G) :
    (Finset.univ.filter fun x : G => x * h = h * x).card * (conjClassFinset h).card =
      Fintype.card G := by
  let C : Finset G := Finset.univ.filter fun x : G => x * h = h * x
  let f : G → G := fun x => x * h * x⁻¹
  have hfib : ∀ y ∈ conjClassFinset h, (Finset.univ.filter fun x : G => f x = y).card = C.card := by
    intro y hy
    obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.card_bij (fun x _ => x₀⁻¹ * x) ?_ ?_ ?_
    · intro x hx
      have hfx : x * h * x⁻¹ = x₀ * h * x₀⁻¹ := (Finset.mem_filter.mp hx).right
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      calc (x₀⁻¹ * x) * h = x₀⁻¹ * (x * h * x⁻¹) * x := by group
        _ = x₀⁻¹ * (x₀ * h * x₀⁻¹) * x := by rw [hfx]
        _ = h * (x₀⁻¹ * x) := by group
    · intro x₁ _ x₂ _ heq; exact mul_left_cancel heq
    · intro c hc
      have hch : c * h = h * c := (Finset.mem_filter.mp hc).right
      refine ⟨x₀ * c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by group⟩
      dsimp only [f]
      calc (x₀ * c) * h * (x₀ * c)⁻¹ = x₀ * (c * h) * (c⁻¹ * x₀⁻¹) := by group
        _ = x₀ * (h * c) * (c⁻¹ * x₀⁻¹) := by rw [hch]
        _ = x₀ * h * x₀⁻¹ := by group
  have hpart := Finset.card_eq_sum_card_image f (Finset.univ : Finset G)
  rw [Finset.card_univ] at hpart
  have hsum : (∑ y ∈ conjClassFinset h, (Finset.univ.filter fun x : G => f x = y).card) =
      C.card * (conjClassFinset h).card := by
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  exact hsum.symm.trans hpart.symm

private theorem mem_repConjClassOf_iff_isConj {G : Type v} [Group G] [Fintype G] [DecidableEq G]
    (g h : G) :
    g ∈ conjClassFinset h ↔ IsConj g h := by
  simp only [conjClassFinset, Finset.mem_image, Finset.mem_univ, true_and, isConj_iff]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x⁻¹, by group⟩
  · rintro ⟨x, hx⟩
    exact ⟨x⁻¹, by rw [← hx]; group⟩

private theorem repConjClassOf_eq_iff_isConj {G : Type v} [Group G] [Fintype G] [DecidableEq G]
    (g h : G) :
    conjClassFinset g = conjClassFinset h ↔ IsConj g h := by
  constructor
  · intro heq
    have hg : g ∈ conjClassFinset g :=
      Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, by simp⟩
    rw [heq] at hg
    exact (mem_repConjClassOf_iff_isConj g h).mp hg
  · intro hconj
    ext y
    rw [mem_repConjClassOf_iff_isConj, mem_repConjClassOf_iff_isConj]
    exact ⟨fun hy => hy.trans hconj, fun hy => hy.trans hconj.symm⟩

private theorem card_centralizer_eq_of_isConj {G : Type v} [Group G] [Fintype G] [DecidableEq G]
    {g h : G} (hconj : IsConj g h) :
    (Finset.univ.filter fun x : G => x * g = g * x).card =
      (Finset.univ.filter fun x : G => x * h = h * x).card := by
  obtain ⟨u, hu⟩ := isConj_iff.mp hconj
  refine Finset.card_bij (fun x _ => u * x * u⁻¹) ?_ ?_ ?_
  · intro x hx
    have hxg : x * g = g * x := (Finset.mem_filter.mp hx).right
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← hu]
    calc (u * x * u⁻¹) * (u * g * u⁻¹) = u * (x * g) * u⁻¹ := by group
      _ = u * (g * x) * u⁻¹ := by rw [hxg]
      _ = (u * g * u⁻¹) * (u * x * u⁻¹) := by group
  · intro x₁ _ x₂ _ heq
    exact mul_left_cancel (mul_right_cancel heq)
  · intro y hy
    have hyh : y * h = h * y := (Finset.mem_filter.mp hy).right
    refine ⟨u⁻¹ * y * u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by group⟩
    have hg : g = u⁻¹ * h * u := by rw [← hu]; group
    calc (u⁻¹ * y * u) * g = u⁻¹ * (y * h) * u := by rw [hg]; group
      _ = u⁻¹ * (h * y) * u := by rw [hyh]
      _ = g * (u⁻¹ * y * u) := by rw [hg]; group

private theorem finrank_intertwiner_irred_noniso {K : Type u} {G : Type v} {V₁ V₂ : Type*}
    [Field K] [Group G] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {ρ₁ : Representation K G V₁} {ρ₂ : Representation K G V₂}
    (h₁ : Representation.IsIrreducible ρ₁) (h₂ : Representation.IsIrreducible ρ₂) (hnon : ¬
      IsIsoRep ρ₁ ρ₂) :
    Module.finrank K (Representation.IntertwiningMap ρ₁ ρ₂) = 0 := by
  have hsub : Subsingleton (Representation.IntertwiningMap ρ₁ ρ₂) := by
    refine ⟨fun T₁ T₂ => ?_⟩
    have h0 : T₁ - T₂ = 0 := by
      rcases schur_intertwiner_zero_or_bijective h₁ h₂ (T₁ - T₂) with h0 | hbij
      · exact h0
      · exact absurd ⟨mkEquivRep (LinearEquiv.ofBijective (T₁ -
        T₂).toLinearMap hbij) (intertwiner_map_act (T₁ - T₂))⟩ hnon
    exact sub_eq_zero.mp h0
  exact Module.finrank_zero_of_subsingleton

private theorem finrank_intertwiner_irred_iso {K : Type u} {G : Type v} {V₁ V₂ : Type*}
    [Field K] [IsAlgClosed K] [Group G]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂]
    {ρ₁ : Representation K G V₁} {ρ₂ : Representation K G V₂}
    (h₁ : Representation.IsIrreducible ρ₁) (hiso : IsIsoRep ρ₁ ρ₂) :
    Module.finrank K (Representation.IntertwiningMap ρ₁ ρ₂) = 1 := by
  rw [(intertwinerCongrEquiv (isIsoGroupRep_refl ρ₁) hiso).symm.finrank_eq]
  exact finrank_intertwiner_irred_self h₁

private theorem charInner_irred_self {K : Type u} {G : Type v} {V : Type*}
    [Field K] [IsAlgClosed K] [Group G] [Fintype G] (hcard : (Fintype.card G : K) ≠ 0)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {ρ : Representation K G V} (hρ : Representation.IsIrreducible ρ) :
    charInner (Representation.character ρ) (Representation.character ρ) = 1 := by
  rw [← finrank_intertwiner_eq_charInner hcard ρ ρ,
    finrank_intertwiner_irred_self hρ, Nat.cast_one]

private theorem charInner_irred_noniso {K : Type u} {G : Type v} {V₁ V₂ : Type*}
    [Field K] [Group G] [Fintype G] (hcard : (Fintype.card G : K) ≠ 0)
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    {ρ₁ : Representation K G V₁} {ρ₂ : Representation K G V₂}
    (h₁ : Representation.IsIrreducible ρ₁) (h₂ : Representation.IsIrreducible ρ₂) (hnon : ¬
      IsIsoRep ρ₁ ρ₂) :
    charInner (Representation.character ρ₁) (Representation.character ρ₂) = 0 := by
  rw [← finrank_intertwiner_eq_charInner hcard ρ₁ ρ₂,
    finrank_intertwiner_irred_noniso h₁ h₂ hnon, Nat.cast_zero]

private theorem irred_finrank_ne_zero {K : Type u} {G : Type v} {V : Type*}
    [Field K] [IsAlgClosed K] [Group G] [Fintype G] (hcard : (Fintype.card G : K) ≠ 0)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {ρ : Representation K G V} (hρ : Representation.IsIrreducible ρ) :
    (Module.finrank K V : K) ≠ 0 := by
  let b := Module.finBasis K V
  exact (schur_matrix_coeff_and_first_orthogonality hcard ρ ρ hρ hρ b b).left

private theorem exists_mult_decomp_in_system {K : Type u} {G : Type v} {V : Type*}
    [Field K] [IsAlgClosed K] [Group G] [Fintype G] (hcard : (Fintype.card G : K) ≠ 0)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {r : ℕ} {d : Fin r → ℕ} (S : CompleteIrrepSystem K G r d)
    (ρ : Representation K G V) :
    ∃ (mult : Fin r → ℕ),
      (∀ i : Fin r, mult i = Module.finrank K (Representation.IntertwiningMap ρ (S.rep i))) ∧
      IsIsoRep ρ (piGroupRep fun i : Fin r =>
        piGroupRep fun _ : Fin (mult i) => S.rep i) ∧
      Module.finrank K V = ∑ i : Fin r, mult i * d i ∧
      ∀ g : G, Representation.character ρ g = ∑ i : Fin r,
        (mult i : K) * Representation.character (S.rep i) g := by
  obtain ⟨m, d', σ, hσ_irred, hiso_m⟩ :=
    exists_fin_irred_decomposition hcard (Module.finrank K V) ρ rfl
  have hex_i : ∀ j : Fin m, ∃ i : Fin r, IsIsoRep (σ j) (S.rep i) :=
    fun j => S.complete (σ j) (hσ_irred j)
  let idx : Fin m → Fin r := fun j => (hex_i j).choose
  have hidx_iso : ∀ j : Fin m, IsIsoRep (σ j) (S.rep (idx j)) :=
    fun j => (hex_i j).choose_spec
  let fib (i : Fin r) : Finset (Fin m) := Finset.univ.filter fun j => idx j = i
  let mult (i : Fin r) : ℕ := (fib i).card
  have hmult_eq : ∀ i : Fin r,
    mult i = Module.finrank K (Representation.IntertwiningMap ρ (S.rep i)) := by
    intro i
    rw [(intertwinerCongrEquiv hiso_m (isIsoGroupRep_refl (S.rep i))).finrank_eq,
      (intertwinerPiLeftEquiv σ (S.rep i)).finrank_eq, Module.finrank_pi_fintype]
    have hterm : ∀ j : Fin m,
        Module.finrank K (Representation.IntertwiningMap (σ j) (S.rep i)) = if idx j =
          i then 1 else 0 := by
      intro j
      by_cases hji : idx j = i
      · rw [ite_eq_left hji]
        exact finrank_intertwiner_irred_iso (hσ_irred j) (hji ▸ hidx_iso j)
      · rw [ite_eq_right hji]
        refine finrank_intertwiner_irred_noniso (hσ_irred j) (S.irred i) fun hiso => ?_
        exact S.pairwise_noniso (idx j) i hji
          (isIsoGroupRep_trans (isIsoGroupRep_symm (hidx_iso j)) hiso)
    simp_rw [hterm]
    rw [Finset.sum_boole, Nat.cast_id]
  let eFib (i : Fin r) : Fin (mult i) ≃ fib i :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (fib i))).symm
  let eIso_j (j : Fin m) : (Fin (d' j) → K) ≃ₗ[K] (Fin (d (idx j)) → K) :=
    (Classical.choice (hidx_iso j)).toLinearEquiv
  have heIso_j (j : Fin m) :
      ∀ g v, eIso_j j ((σ j) g v) = (S.rep (idx j)) g (eIso_j j v) :=
    fun g v => LinearMap.congr_fun ((Classical.choice (hidx_iso j)).isIntertwining' g) v
  have hidx_eFib : ∀ (i : Fin r) (k : Fin (mult i)), idx (eFib i k).val = i :=
    fun i k => (Finset.mem_filter.mp (eFib i k).property).right
  let eSigma : (∀ j : Fin m, Fin (d' j) → K) ≃ₗ[K]
      (∀ i : Fin r, Fin (mult i) → (Fin (d i) → K)) :=
    { toFun := fun f i k =>
        finCastLinearEquiv K (congrArg d (hidx_eFib i k)) (eIso_j (eFib i k).val (f (eFib i k).val))
      invFun := fun g j =>
        let hj_mem : j ∈ fib (idx j) := Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩
        (eIso_j j).symm (g (idx j) ((eFib (idx j)).symm ⟨j, hj_mem⟩))
      map_add' := fun f₁ f₂ => by
        funext i k a
        simp [finCastLinearEquiv, map_add]
      map_smul' := fun c f => by
        funext i k a
        simp [finCastLinearEquiv, map_smul]
      left_inv := fun f => by
        funext j
        dsimp only
        have hj_mem : j ∈ fib (idx j) := Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩
        have hback : eFib (idx j) ((eFib (idx j)).symm ⟨j, hj_mem⟩) = ⟨j, hj_mem⟩ :=
          (eFib (idx j)).apply_symm_apply ⟨j, hj_mem⟩
        have hval : (eFib (idx j) ((eFib (idx j)).symm ⟨j, hj_mem⟩)).val = j :=
          congrArg Subtype.val hback
        have hcast_eq : finCastLinearEquiv K (congrArg d (hidx_eFib (idx j)
            ((eFib (idx j)).symm ⟨j, hj_mem⟩)))
            (eIso_j (eFib (idx j) ((eFib (idx j)).symm ⟨j, hj_mem⟩)).val
              (f (eFib (idx j) ((eFib (idx j)).symm ⟨j, hj_mem⟩)).val)) = eIso_j j (f j) := by
          generalize hidx_eFib (idx j) ((eFib (idx j)).symm ⟨j, hj_mem⟩) = hp
          revert hp
          rw [hval]
          intro _
          funext a
          rfl
        rw [hcast_eq, LinearEquiv.symm_apply_apply]
      right_inv := fun g => by
        funext i k
        dsimp only
        have hidx_eq : idx (eFib i k).val = i := hidx_eFib i k
        rw [LinearEquiv.apply_symm_apply]
        have hstep : ∀ (i' : Fin r) (h : i' = i) (hm : (eFib i k).val ∈ fib i'),
            finCastLinearEquiv K (congrArg d h)
              (g i' ((eFib i').symm ⟨(eFib i k).val, hm⟩)) = g i k := by
          intro i' h hm
          cases h
          have he : (⟨(eFib i k).val, hm⟩ : fib i) = eFib i k := Subtype.ext rfl
          rw [he, Equiv.symm_apply_apply]
          funext a
          rfl
        exact hstep (idx (eFib i k).val) hidx_eq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) }
  have hiso_sigma : IsIsoRep (piGroupRep σ)
      (piGroupRep fun i : Fin r => piGroupRep fun _ : Fin (mult i) => S.rep i) := by
    refine ⟨mkEquivRep eSigma fun g f => ?_⟩
    funext i k
    dsimp only [eSigma, piGroupRep]
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [heIso_j]
    have hact_cast : ∀ (i' : Fin r) (h : i' = i) (v : Fin (d i') → K),
        finCastLinearEquiv K (congrArg d h) ((S.rep i') g v) =
          (S.rep i) g (finCastLinearEquiv K (congrArg d h) v) := by
      intro i' h v
      cases h
      rfl
    exact hact_cast (idx (eFib i k).val) (hidx_eFib i k) _
  have hiso_full : IsIsoRep ρ
      (piGroupRep fun i : Fin r => piGroupRep fun _ : Fin (mult i) => S.rep i) :=
    isIsoGroupRep_trans hiso_m hiso_sigma
  have hdim : Module.finrank K V = ∑ i : Fin r, mult i * d i := by
    obtain ⟨eFull⟩ := hiso_full
    rw [eFull.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Module.finrank_pi_fintype]
    simp [Fintype.card_fin]
  have hchar : ∀ g : G, Representation.character ρ g = ∑ i : Fin r,
    (mult i : K) * Representation.character (S.rep i) g := by
    intro g
    rw [repChar_eq_of_isIso hiso_full g, repChar_pi]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [repChar_pi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ⟨mult, hmult_eq, hiso_full, hdim, hchar⟩


private theorem conjClassFinset_coe_eq_carrier {G : Type v} [Group G] [Fintype G] [DecidableEq G]
    (g : G) : (conjClassFinset g : Set G) = (ConjClasses.mk g).carrier := by
  ext x
  rw [Finset.mem_coe, mem_repConjClassOf_iff_isConj, ConjClasses.mem_carrier_iff_mk_eq,
    ConjClasses.mk_eq_mk_iff_isConj]

private theorem natCard_conjClass_carrier {G : Type v} [Group G] [Fintype G] [DecidableEq G]
    (g : G) : Nat.card (ConjClasses.mk g).carrier = (conjClassFinset g).card := by
  rw [← conjClassFinset_coe_eq_carrier g, Nat.card_coe_set_eq, Set.ncard_coe_finset]

private noncomputable def conjClassesEquivFinset (G : Type v) [Group G] [Fintype G]
    [DecidableEq G] : ConjClasses G ≃ conjClassesFinset G :=
  Equiv.ofBijective
    (Quotient.lift
      (fun g : G => (⟨conjClassFinset g, Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩⟩ :
        conjClassesFinset G))
      fun _ _ hab => Subtype.ext ((repConjClassOf_eq_iff_isConj _ _).mpr hab))
    ⟨by
        intro c₁ c₂ heq
        obtain ⟨g₁, rfl⟩ := ConjClasses.exists_rep c₁
        obtain ⟨g₂, rfl⟩ := ConjClasses.exists_rep c₂
        exact ConjClasses.mk_eq_mk_iff_isConj.mpr
          ((repConjClassOf_eq_iff_isConj _ _).mp (congrArg Subtype.val heq)),
     by
        rintro ⟨C, hC⟩
        obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hC
        exact ⟨ConjClasses.mk g, rfl⟩⟩

private theorem natCard_conjClasses (G : Type v) [Group G] [Fintype G] [DecidableEq G] :
    Nat.card (ConjClasses G) = (conjClassesFinset G).card := by
  rw [Nat.card_congr (conjClassesEquivFinset G), Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem sum_univ_eq_sum_conjClassesFinset {G : Type v} {M : Type*} [Group G] [Fintype G]
    [DecidableEq G] [AddCommMonoid M] (f : G → M) :
    ∑ g : G, f g = ∑ C : conjClassesFinset G, ∑ g ∈ C.val, f g := by
  let repOf (C : conjClassesFinset G) : G := (Finset.mem_image.mp C.property).choose
  have hrep_eq : ∀ C : conjClassesFinset G, conjClassFinset (repOf C) = C.val :=
    fun C => (Finset.mem_image.mp C.property).choose_spec.right
  have hbi : (Finset.univ : Finset G) =
      (Finset.univ : Finset (conjClassesFinset G)).biUnion fun C => C.val := by
    ext z
    simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff]
    exact ⟨⟨conjClassFinset z, Finset.mem_image.mpr ⟨z, Finset.mem_univ z, rfl⟩⟩,
      Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, by simp⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (conjClassesFinset G)))
      (fun C : conjClassesFinset G => C.val) := by
    intro A _ B _ hAB
    change Disjoint A.val B.val
    rw [Finset.disjoint_left]
    intro z hzA hzB
    apply hAB
    apply Subtype.ext
    rw [← hrep_eq A, ← hrep_eq B, repConjClassOf_eq_iff_isConj]
    rw [← hrep_eq A, mem_repConjClassOf_iff_isConj] at hzA
    rw [← hrep_eq B, mem_repConjClassOf_iff_isConj] at hzB
    exact hzA.symm.trans hzB
  conv_lhs => rw [hbi]
  exact Finset.sum_biUnion hdisj

private theorem charInner_sum_mul_irred {K : Type u} {G : Type v} [Field K] [IsAlgClosed K]
    [Group G] [Fintype G] (hcard : (Fintype.card G : K) ≠ 0)
    {r : ℕ} {d : Fin r → ℕ} (S : CompleteIrrepSystem K G r d) (c : Fin r → K) (i : Fin r) :
    (Fintype.card G : K)⁻¹ * ∑ g : G,
        (∑ j : Fin r, c j * (S.rep j).character g) * (S.rep i).character g⁻¹ = c i := by
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_eq_single i]
  · have hp : (Fintype.card G : K)⁻¹ * ∑ g : G, c i *
        ((S.rep i).character g * (S.rep i).character g⁻¹) =
        c i * charInner (S.rep i).character (S.rep i).character := by
      dsimp only [charInner]; rw [← Finset.mul_sum]; ring
    rw [hp, charInner_irred_self hcard (S.irred i), mul_one]
  · intro j _ hji
    have hp : (Fintype.card G : K)⁻¹ * ∑ g : G, c j *
        ((S.rep j).character g * (S.rep i).character g⁻¹) =
        c j * charInner (S.rep j).character (S.rep i).character := by
      dsimp only [charInner]; rw [← Finset.mul_sum]; ring
    rw [hp, charInner_irred_noniso hcard (S.irred j) (S.irred i) (S.pairwise_noniso j i hji),
      mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

end Part1SecondOrthHelpers

theorem schur_second_orthogonality_and_class_functions {K : Type u} {G : Type v} [Field K]
    [IsAlgClosed K] [Group G] [Fintype G] [DecidableEq G] (hcard : (Fintype.card G : K) ≠ 0)
    {r : ℕ} {d : Fin r → ℕ} (S : CompleteIrrepSystem K G r d) :
    (∀ i : Fin r, 1 ≤ d i ∧ (d i : K) ≠ 0) ∧
    (∑ i : Fin r, d i ^ 2 = Fintype.card G) ∧
    r = Nat.card (ConjClasses G) ∧
    (∀ g h : G,
      (IsConj g h →
        ∑ i : Fin r, Representation.character (S.rep i) g * Representation.character (S.rep i) h⁻¹ =
        ((Finset.univ.filter fun x : G => x * g = g * x).card : K)) ∧
      (¬ IsConj g h →
        ∑ i : Fin r,
        Representation.character (S.rep i) g * Representation.character (S.rep i) h⁻¹ = 0)) ∧
    LinearIndependent K (fun i : Fin r => Representation.character (S.rep i)) ∧
    ∀ f : G → K, (∀ x g : G, f (x * g * x⁻¹) = f g) →
      ∀ g : G, f g = ∑ i : Fin r,
        charInner f (Representation.character (S.rep i)) * Representation.character (S.rep i) g :=
        by
  have hd_props : ∀ i : Fin r, 1 ≤ d i ∧ (d i : K) ≠ 0 := by
    intro i
    have hfin : Module.finrank K (Fin (d i) → K) = d i := by
      rw [Module.finrank_pi, Fintype.card_fin]
    have hne : (d i : K) ≠ 0 := hfin ▸ irred_finrank_ne_zero hcard (S.irred i)
    have hpos : 1 ≤ d i := by
      by_contra h0
      have hd0 : d i = 0 := by omega
      exact hne (by rw [hd0, Nat.cast_zero])
    exact ⟨hpos, hne⟩
  -- Decompose `regRepFun K G` in `S` to obtain `∑ d i ^ 2 = |G|`.
  obtain ⟨mult_reg, hmult_reg, hiso_reg, hdim_reg, _⟩ :=
    exists_mult_decomp_in_system hcard S (regRepFun K G)
  have hmult_eq_d : ∀ i : Fin r, mult_reg i = d i := by
    intro i
    rw [hmult_reg i, (intertwinerRegEquiv (S.rep i)).finrank_eq, Module.finrank_pi,
      Fintype.card_fin]
  have hsum_sq : ∑ i : Fin r, d i ^ 2 = Fintype.card G := by
    have hcard_reg : Module.finrank K (G → K) = Fintype.card G := by
      rw [Module.finrank_pi, Fintype.card_eq_sum_ones]
    rw [← hcard_reg, hdim_reg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hmult_eq_d i, sq]
  -- Linear independence of `{Representation.character (S.rep i)}` via `charInner` orthogonality.
  have hlin_ind : LinearIndependent K (fun i : Fin r => Representation.character (S.rep i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : charInner (∑ j : Fin r,
      c j • Representation.character (S.rep j)) (Representation.character (S.rep i)) = 0 := by
      rw [hc]
      dsimp only [charInner]
      simp
    have hexpand : charInner (∑ j : Fin r, c j • (S.rep j).character) (S.rep i).character = c i :=
      by
      dsimp only [charInner]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact charInner_sum_mul_irred hcard S c i
    exact hexpand.symm.trans h0
  -- Class-function Fourier expansion via central operators `z_f = ∑ g, f g⁻¹ • act g`.
  have hfourier : ∀ f : G → K, (∀ x g : G, f (x * g * x⁻¹) = f g) →
      ∀ g : G, f g = ∑ i : Fin r,
        charInner f (Representation.character (S.rep i)) * Representation.character (S.rep i) g :=
        by
    intro f hf
    let f' : G → K := fun g =>
      f g - ∑ i : Fin r,
        charInner f (Representation.character (S.rep i)) * Representation.character (S.rep i) g
    have hf'_class : ∀ x g : G, f' (x * g * x⁻¹) = f' g := by
      intro x g
      dsimp only [f']
      rw [hf x g]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Representation.char_conj]
    have hf'_orth : ∀ i : Fin r, charInner f' (Representation.character (S.rep i)) = 0 := by
      intro i
      dsimp only [charInner, f']
      simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub]
      rw [sub_eq_zero]
      have hrhs : (Fintype.card G : K)⁻¹ * ∑ g : G,
          (∑ j : Fin r, charInner f (S.rep j).character * (S.rep j).character g) *
            (S.rep i).character g⁻¹ =
          charInner f (S.rep i).character :=
        charInner_sum_mul_irred hcard S (fun j => charInner f (S.rep j).character) i
      exact hrhs.symm
    -- Central operator `zOp ρ := ∑ g : G, f' g⁻¹ • ρ g` vanishes on every `S.rep i`.
    have hz_zero_irred : ∀ i : Fin r, (∑ g : G, f' g⁻¹ • (S.rep i) g) = 0 := by
      intro i
      let Z : Representation.IntertwiningMap (S.rep i) (S.rep i) :=
        mkIntertwiner (∑ g : G, f' g⁻¹ • (S.rep i) g) fun h v => by
            simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
            let eConj : G ≃ G := (Equiv.mulLeft h).trans (Equiv.mulRight h⁻¹)
            refine (Fintype.sum_equiv eConj _ _ fun g => ?_).symm
            change f' g⁻¹ • (S.rep i) h ((S.rep i) g v) =
              f' (h * g * h⁻¹)⁻¹ • (S.rep i) (h * g * h⁻¹) ((S.rep i) h v)
            have hinv : (h * g * h⁻¹)⁻¹ = h * g⁻¹ * h⁻¹ := by group
            have hact : (S.rep i) (h * g * h⁻¹) ((S.rep i) h v) =
                (S.rep i) h ((S.rep i) g v) := by
              rw [← mul_apply_eq_comp, ← map_mul, show h * g * h⁻¹ * h = h * g by group,
                map_mul, mul_apply_eq_comp]
            rw [hinv, hf'_class h g⁻¹, hact]
      obtain ⟨c, hc⟩ := schur_end_eq_smul_id (S.irred i) Z
      have htr := congrArg (LinearMap.trace K (Fin (d i) → K)) hc
      change (LinearMap.trace K (Fin (d i) → K) (∑ g : G, f' g⁻¹ • (S.rep i) g)) = _ at htr
      rw [map_sum, map_smul, LinearMap.trace_id, Module.finrank_pi, Fintype.card_fin,
        smul_eq_mul] at htr
      have hlhs : (∑ g : G, LinearMap.trace K (Fin (d i) → K) (f' g⁻¹ • (S.rep i) g)) = 0 := by
        simp_rw [map_smul, smul_eq_mul]
        have heq : (∑ g : G, f' g⁻¹ * Representation.character (S.rep i) g) =
            (Fintype.card G : K) * charInner f' (Representation.character (S.rep i)) := by
          dsimp only [charInner]
          rw [mul_inv_cancel_left₀ hcard]
          refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
          simp only [Equiv.inv_apply, inv_inv]
        change (∑ g : G, f' g⁻¹ * Representation.character (S.rep i) g) = 0
        rw [heq, hf'_orth i, mul_zero]
      rw [hlhs] at htr
      have hc0 : c = 0 := (mul_eq_zero.mp htr.symm).resolve_right (hd_props i).right
      rw [hc0, zero_smul] at hc
      exact hc
    -- Hence `zOp (regRepFun K G) = 0`, which forces `f' = 0`.
    have hz_zero_reg : (∑ g : G, f' g⁻¹ • (regRepFun K G) g) = 0 := by
      obtain ⟨eReg, heReg⟩ := nonempty_equiv_iff.mp hiso_reg
      apply LinearMap.ext; intro v; funext x
      have h0_pi : (∑ g : G, f' g⁻¹ • (piGroupRep fun i : Fin r =>
          piGroupRep fun _ : Fin (mult_reg i) => S.rep i) g) (eReg v) = 0 := by
        funext i k
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
          piGroupRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.zero_apply]
        have hstep := LinearMap.congr_fun (hz_zero_irred i) (eReg v i k)
        simpa [LinearMap.sum_apply, LinearMap.smul_apply] using hstep
      have hcomm : eReg ((∑ g : G, f' g⁻¹ • (regRepFun K G) g) v) = 0 := by
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
        rw [← h0_pi]
        simp only [LinearMap.sum_apply, LinearMap.smul_apply]
        exact Finset.sum_congr rfl fun g _ => by rw [heReg]
      have hv0 : (∑ g : G, f' g⁻¹ • (regRepFun K G) g) v = 0 :=
        eReg.injective (hcomm.trans (map_zero eReg).symm)
      exact congrFun hv0 x
    intro g
    have h1 := congrFun (LinearMap.congr_fun hz_zero_reg (Pi.single 1 1)) g⁻¹
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, regRepFun, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.single_apply] at h1
    rw [Finset.sum_eq_single g⁻¹] at h1
    · simp only [inv_inv, mul_inv_cancel, ↓reduceIte, mul_one] at h1
      exact sub_eq_zero.mp h1
    · intro x _ hxg
      have hne : x⁻¹ * g⁻¹ ≠ 1 := fun h => hxg (inv_mul_eq_one.mp h)
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ g⁻¹) hnot
  -- Compare `finrank` of the subspace of class functions to get `r = (conjClassesFinset G).card`.
  let ClassFun : Submodule K (G → K) :=
    { carrier := {f : G → K | ∀ x g : G, f (x * g * x⁻¹) = f g}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {a b} ha hb x g => by simp [ha x g, hb x g]
      smul_mem' := fun c {a} ha x g => by simp [ha x g] }
  have hfin_class_r : Module.finrank K ClassFun = r := by
    let bChar : Fin r → ClassFun := fun i =>
      ⟨Representation.character (S.rep i), fun x g =>
        Representation.char_conj (S.rep i) g x⟩
    have hb_ind : LinearIndependent K bChar := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc' : ∑ i : Fin r, c i • Representation.character (S.rep i) = 0 := by
        simpa [bChar] using congrArg Subtype.val hc
      exact Fintype.linearIndependent_iff.mp hlin_ind c hc'
    have hb_span : Submodule.span K (Set.range bChar) = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro f
      have hf_eq : f = ∑ i : Fin r,
        charInner f.val (Representation.character (S.rep i)) • bChar i := by
        apply Subtype.ext
        funext g
        simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, bChar]
        exact hfourier f.val f.property g
      rw [hf_eq]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [Module.finrank_eq_card_basis (Module.Basis.mk hb_ind hb_span.ge), Fintype.card_fin]
  have hfin_class_cl : Module.finrank K ClassFun = (conjClassesFinset G).card := by
    let bCl : conjClassesFinset G → ClassFun := fun C =>
      ⟨fun g => if g ∈ C.val then 1 else 0, fun x g => by
        obtain ⟨h, _, hC⟩ := Finset.mem_image.mp C.property
        have hiff : x * g * x⁻¹ ∈ C.val ↔ g ∈ C.val := by
          rw [← hC, mem_repConjClassOf_iff_isConj, mem_repConjClassOf_iff_isConj]
          exact ⟨fun hc => (isConj_iff.mpr ⟨x, rfl⟩).trans hc,
            fun hc => (isConj_iff.mpr ⟨x⁻¹, by group⟩).trans hc⟩
        dsimp only
        by_cases hg : g ∈ C.val
        · rw [ite_eq_left (hiff.mpr hg), ite_eq_left hg]
        · rw [ite_eq_right (mt hiff.mp hg), ite_eq_right hg]⟩
    have hb_ind : LinearIndependent K bCl := by
      rw [Fintype.linearIndependent_iff]
      intro c hc C
      obtain ⟨h, _, hC⟩ := Finset.mem_image.mp C.property
      have hhC : h ∈ C.val := by
        rw [← hC]; exact Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, by simp⟩
      have heval := congrFun (congrArg Subtype.val hc) h
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply, bCl] at heval
      rw [Finset.sum_eq_single C] at heval
      · simpa [hhC] using heval
      · intro C' _ hne
        obtain ⟨h', _, hC'⟩ := Finset.mem_image.mp C'.property
        have hnot : h ∉ C'.val := by
          intro hmem
          apply hne
          apply Subtype.ext
          rw [← hC, ← hC', repConjClassOf_eq_iff_isConj]
          exact ((mem_repConjClassOf_iff_isConj h h').mp (hC' ▸ hmem)).symm
        simp [hnot]
      · intro hnot; exact absurd (Finset.mem_univ C) hnot
    have hb_span : Submodule.span K (Set.range bCl) = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro f
      let coeff (C : conjClassesFinset G) : K :=
        f.val (Finset.mem_image.mp C.property).choose
      have hf_eq : f = ∑ C : conjClassesFinset G, coeff C • bCl C := by
        apply Subtype.ext
        funext g
        simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, bCl]
        let Cg : conjClassesFinset G :=
          ⟨conjClassFinset g, Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩⟩
        rw [Finset.sum_eq_single Cg]
        · have hgCg : g ∈ Cg.val := Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, by simp⟩
          simp only [hgCg, ↓reduceIte, mul_one]
          have hchoose : conjClassFinset (Finset.mem_image.mp Cg.property).choose =
              conjClassFinset g :=
            (Finset.mem_image.mp Cg.property).choose_spec.right
          obtain ⟨u, hu⟩ := isConj_iff.mp ((repConjClassOf_eq_iff_isConj _ _).mp hchoose)
          rw [← hu, f.property]
        · intro C' _ hne
          obtain ⟨h', _, hC'⟩ := Finset.mem_image.mp C'.property
          have hnot : g ∉ C'.val := by
            intro hmem
            apply hne
            apply Subtype.ext
            rw [← hC']
            exact (repConjClassOf_eq_iff_isConj _ _).mpr
              ((mem_repConjClassOf_iff_isConj g h').mp (hC' ▸ hmem)).symm
          simp [hnot]
        · intro hnot; exact absurd (Finset.mem_univ Cg) hnot
      rw [hf_eq]
      exact Submodule.sum_mem _ fun C _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨C, rfl⟩)
    rw [Module.finrank_eq_card_basis (Module.Basis.mk hb_ind hb_span.ge), Fintype.card_coe]
  have hr_eq : r = (conjClassesFinset G).card := hfin_class_r.symm.trans hfin_class_cl
  -- Column orthogonality via Fourier expansion of the indicator of `conjClassFinset h`.
  have hcol : ∀ g h : G,
      (IsConj g h →
        ∑ i : Fin r, Representation.character (S.rep i) g * Representation.character (S.rep i) h⁻¹ =
        ((Finset.univ.filter fun x : G => x * g = g * x).card : K)) ∧
      (¬ IsConj g h →
        ∑ i : Fin r,
        Representation.character (S.rep i) g * Representation.character (S.rep i) h⁻¹ = 0) := by
    intro g h
    let ind_h : G → K := fun y => if y ∈ conjClassFinset h then 1 else 0
    have hind_class : ∀ x y : G, ind_h (x * y * x⁻¹) = ind_h y := by
      intro x y
      dsimp only [ind_h]
      have hiff : x * y * x⁻¹ ∈ conjClassFinset h ↔ y ∈ conjClassFinset h := by
        rw [mem_repConjClassOf_iff_isConj, mem_repConjClassOf_iff_isConj]
        exact ⟨fun hc => (isConj_iff.mpr ⟨x, rfl⟩).trans hc,
          fun hc => (isConj_iff.mpr ⟨x⁻¹, by group⟩).trans hc⟩
      by_cases hy : y ∈ conjClassFinset h
      · rw [ite_eq_left (hiff.mpr hy), ite_eq_left hy]
      · rw [ite_eq_right (mt hiff.mp hy), ite_eq_right hy]
    have hinner_h : ∀ i : Fin r,
        charInner ind_h (Representation.character (S.rep i)) =
          (Fintype.card G : K)⁻¹ * ((conjClassFinset h).card : K) *
            Representation.character (S.rep i) h⁻¹ := by
      intro i
      dsimp only [charInner, ind_h]
      have hsum : (∑ y : G,
        (if y ∈ conjClassFinset h then (1 : K) else 0) * Representation.character (S.rep i) y⁻¹) =
          ∑ y ∈ conjClassFinset h, Representation.character (S.rep i) h⁻¹ := by
        simp only [ite_mul, one_mul, zero_mul]
        rw [Finset.sum_ite_mem, Finset.univ_inter]
        refine Finset.sum_congr rfl fun y hy => ?_
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy
        have hinv : (u * h * u⁻¹)⁻¹ = u * h⁻¹ * u⁻¹ := by group
        rw [hinv]
        exact Representation.char_conj (S.rep i) h⁻¹ u
      rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hf_g := hfourier ind_h hind_class g
    simp_rw [hinner_h] at hf_g
    have hfactor : ind_h g =
        (Fintype.card G : K)⁻¹ * ((conjClassFinset h).card : K) *
          ∑ i : Fin r,
            Representation.character (S.rep i) g * Representation.character (S.rep i) h⁻¹ := by
      rw [hf_g, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have horb := card_centralizer_mul_card_conjClass h
    have horbK : ((Finset.univ.filter fun x : G => x * h = h * x).card : K) *
        ((conjClassFinset h).card : K) = (Fintype.card G : K) := by
      have hc := congrArg (Nat.cast (R := K)) horb
      simpa only [Nat.cast_mul] using hc
    have hmul_eq : ((Finset.univ.filter fun x : G => x * h = h * x).card : K) * ind_h g =
        ∑ i : Fin r,
          Representation.character (S.rep i) g * Representation.character (S.rep i) h⁻¹ := by
      rw [hfactor]
      have hcancel : ((Finset.univ.filter fun x : G => x * h = h * x).card : K) *
          ((Fintype.card G : K)⁻¹ * ((conjClassFinset h).card : K)) = 1 := by
        rw [← mul_assoc, mul_comm _ (Fintype.card G : K)⁻¹, mul_assoc, horbK, inv_mul_cancel₀ hcard]
      rw [← mul_assoc, hcancel, one_mul]
    constructor
    · intro hconj
      have hmem : g ∈ conjClassFinset h := (mem_repConjClassOf_iff_isConj g h).mpr hconj
      rw [← hmul_eq, card_centralizer_eq_of_isConj hconj]
      dsimp only [ind_h]
      rw [ite_eq_left hmem, mul_one]
    · intro hnconj
      have hnot : g ∉ conjClassFinset h := mt (mem_repConjClassOf_iff_isConj g h).mp hnconj
      rw [← hmul_eq]
      dsimp only [ind_h]
      rw [ite_eq_right hnot, mul_zero]
  exact ⟨hd_props, hsum_sq, hr_eq.trans (natCard_conjClasses G).symm, hcol, hlin_ind, hfourier⟩

/-- Over an algebraically closed field of characteristic `0`, finite-dimensional representations are
determined up to isomorphism by their characters, and irreducibility is equivalent to

`⟨χ_ρ, χ_ρ⟩ = 1`. -/
theorem nonempty_equiv_iff_character_eq_and_isIrreducible_iff {K : Type u} {G : Type v} {V₁ V₂ :
  Type u}
    [Field K] [CharZero K] [IsAlgClosed K] [Group G] [Fintype G]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    (ρ₁ : Representation K G V₁) (ρ₂ : Representation K G V₂) :
    (Nonempty (ρ₁.Equiv ρ₂) ↔ ∀ g : G, ρ₁.character g = ρ₂.character g) ∧
    (ρ₁.IsIrreducible ↔ charInner ρ₁.character ρ₁.character = 1) := by
  have hcard : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨r, d, ⟨S⟩⟩ := exists_completeIrrepSystem K G hcard
  obtain ⟨m₁, _, hiso₁, _, hchar₁⟩ := exists_mult_decomp_in_system hcard S ρ₁
  obtain ⟨m₂, _, hiso₂, _, hchar₂⟩ := exists_mult_decomp_in_system hcard S ρ₂
  have hinner_irred : ∀ {W : Type u} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      (ρ : Representation K G W) (m : Fin r → ℕ),
      (∀ g : G, Representation.character ρ g = ∑ i : Fin r,
        (m i : K) * Representation.character (S.rep i) g) →
      (∀ i : Fin r,
        charInner (Representation.character ρ) (Representation.character (S.rep i)) = (m i : K)) ∧
      charInner (Representation.character ρ) (Representation.character ρ) = ((∑ i : Fin r,
        m i ^ 2 : ℕ) : K) := by
    intro W _ _ _ ρ m hch
    have hi : ∀ i : Fin r, charInner ρ.character (S.rep i).character = (m i : K) := by
      intro i
      dsimp only [charInner]
      simp_rw [hch]
      exact charInner_sum_mul_irred hcard S (fun j => (m j : K)) i
    refine ⟨hi, ?_⟩
    dsimp only [charInner]
    simp_rw [hch]
    have hsplit : (Fintype.card G : K)⁻¹ * ∑ g : G,
        (∑ i : Fin r, (m i : K) * Representation.character (S.rep i) g) *
          (∑ j : Fin r, (m j : K) * Representation.character (S.rep j) g⁻¹) =
        ∑ i : Fin r, ∑ j : Fin r, (m i : K) * (m j : K) *
          charInner (Representation.character (S.rep i)) (Representation.character (S.rep j)) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [charInner]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => by ring
    rw [hsplit, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [charInner_irred_self hcard (S.irred i), mul_one, Nat.cast_pow, sq]
    · intro j _ hji
      rw [charInner_irred_noniso hcard (S.irred i) (S.irred j)
        (S.pairwise_noniso i j hji.symm), mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  have h1 := hinner_irred ρ₁ m₁ hchar₁
  have h2 := hinner_irred ρ₂ m₂ hchar₂
  constructor
  · constructor
    · intro hiso g; exact repChar_eq_of_isIso hiso g
    · intro heq
      have hm_eq : m₁ = m₂ := by
        funext i
        have hc : (m₁ i : K) = (m₂ i : K) := by
          rw [← h1.left i, ← h2.left i]
          dsimp only [charInner]
          congr 1
          exact Finset.sum_congr rfl fun g _ => by rw [heq g]
        exact Nat.cast_injective hc
      subst hm_eq
      exact isIsoGroupRep_trans hiso₁ (isIsoGroupRep_symm hiso₂)
  · constructor
    · intro hirr
      exact charInner_irred_self hcard hirr
    · intro hnorm1
      rw [h1.right] at hnorm1
      have hsq1 : ∑ i : Fin r, m₁ i ^ 2 = 1 :=
        Nat.cast_injective (hnorm1.trans Nat.cast_one.symm)
      have hex1 : ∃ i₀ : Fin r, m₁ i₀ = 1 ∧ ∀ j : Fin r, j ≠ i₀ → m₁ j = 0 := by
        have hpos : ∃ i₀ : Fin r, 0 < m₁ i₀ := by
          by_contra hall
          push Not at hall
          have h0 : ∑ i : Fin r, m₁ i ^ 2 = 0 :=
            Finset.sum_eq_zero fun i _ => by
              have hmi : m₁ i = 0 := Nat.eq_zero_of_le_zero (hall i)
              rw [hmi, zero_pow (by decide)]
          omega
        obtain ⟨i₀, hi₀⟩ := hpos
        have hle1 : m₁ i₀ ^ 2 ≤ 1 :=
          (Finset.single_le_sum (fun j _ => Nat.zero_le (m₁ j ^ 2)) (Finset.mem_univ i₀)).trans_eq
            hsq1
        have hm1 : m₁ i₀ = 1 := by nlinarith
        refine ⟨i₀, hm1, fun j hne => ?_⟩
        have hsum_rest : ∑ k ∈ Finset.univ.erase i₀, m₁ k ^ 2 = 0 := by
          have hadd := Finset.add_sum_erase Finset.univ (fun k => m₁ k ^ 2) (Finset.mem_univ i₀)
          rw [hm1, one_pow, hsq1] at hadd
          omega
        have hj0 : m₁ j ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff.mp hsum_rest) j (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
        exact eq_zero_of_pow_eq_zero hj0
      obtain ⟨i₀, hm1, hrest⟩ := hex1
      let eSingle : (∀ i : Fin r, Fin (m₁ i) → (Fin (d i) → K)) ≃ₗ[K] (Fin (d i₀) → K) :=
        { toFun := fun f => f i₀ ⟨0, by omega⟩
          invFun := fun v i k =>
            if h : i = i₀ then finCastLinearEquiv K (congrArg d h.symm) v else 0
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun f => by
            funext i k
            by_cases h : i = i₀
            · subst h
              have hk : k = ⟨0, by omega⟩ := Fin.ext (by have := k.isLt; omega)
              subst hk
              funext a
              simp [finCastLinearEquiv]
            · exfalso
              exact Nat.not_lt_zero k.val (Nat.lt_of_lt_of_eq k.isLt (hrest i h))
          right_inv := fun v => by
            funext a
            simp [finCastLinearEquiv] }
      have hiso_i0 : IsIsoRep
          (piGroupRep fun i : Fin r => piGroupRep fun _ : Fin (m₁ i) => S.rep i) (S.rep i₀) :=
        ⟨mkEquivRep eSingle fun _ _ => rfl⟩
      exact isIrredGroupRep_of_iso (isIsoGroupRep_symm (isIsoGroupRep_trans hiso₁ hiso_i0))
        (S.irred i₀)



/-! ### 2. Frobenius reciprocity and Mackey's double-coset & irreducibility theorems -/

/-- Canonical `H`-equivariant unit map `W →ₗ[K] Representation.coindV H.subtype ρW` supported on
`H`. -/
@[expose] def coindUnitMap {K : Type u} {G : Type v} {W : Type w} [Field K] [Group G]
    [AddCommGroup W] [Module K W] (H : Subgroup G) [DecidablePred (· ∈ H)]
    (ρW : Representation K H W) : W →ₗ[K] Representation.coindV H.subtype ρW where
  toFun w :=
    ⟨fun g => if hg : g ∈ H then ρW ⟨g, hg⟩ w else 0, fun h g => by
      change (if hhg : h.val * g ∈ H then ρW ⟨h.val * g, hhg⟩ w else 0) =
        ρW h (if hg : g ∈ H then ρW ⟨g, hg⟩ w else 0)
      by_cases hg : g ∈ H
      · have hhg : h.val * g ∈ H := H.mul_mem h.property hg
        simp only [hg, hhg, ↓reduceDIte]
        change ρW (h * ⟨g, hg⟩) w = ρW h (ρW ⟨g, hg⟩ w)
        rw [map_mul]; rfl
      · have hhg : h.val * g ∉ H := fun hm => hg ((H.mul_mem_cancel_left h.property).mp hm)
        simp only [hg, hhg, ↓reduceDIte, map_zero]⟩
  map_add' w₁ w₂ := Subtype.ext (funext fun g => by
    change (if hg : g ∈ H then ρW ⟨g, hg⟩ (w₁ + w₂) else 0) =
      (if hg : g ∈ H then ρW ⟨g, hg⟩ w₁ else 0) + (if hg : g ∈ H then ρW ⟨g, hg⟩ w₂ else 0)
    by_cases hg : g ∈ H
    · simp only [hg, ↓reduceDIte, map_add]
    · simp only [hg, ↓reduceDIte]; exact (add_zero 0).symm)
  map_smul' c w := Subtype.ext (funext fun g => by
    change (if hg : g ∈ H then ρW ⟨g, hg⟩ (c • w) else 0) =
      c • (if hg : g ∈ H then ρW ⟨g, hg⟩ w else 0)
    by_cases hg : g ∈ H
    · simp only [hg, ↓reduceDIte, map_smul]
    · simp only [hg, ↓reduceDIte]; exact (smul_zero c).symm)


section Part2Private

private noncomputable def rightCosetRep {G : Type v} [Group G] (H : Subgroup G) (q : G ⧸ H) : G :=
  (Quotient.out q)⁻¹

private theorem rightCoset_mk_inv {G : Type v} [Group G] (H : Subgroup G) (q : G ⧸ H) :
    (QuotientGroup.mk (rightCosetRep H q)⁻¹ : G ⧸ H) = q := by
  dsimp only [rightCosetRep]
  rw [inv_inv]
  exact Quotient.out_eq q

private theorem mul_rightCosetRep_inv_mem {G : Type v} [Group G] (H : Subgroup G) (g : G) :
    g * (rightCosetRep H (QuotientGroup.mk g⁻¹))⁻¹ ∈ H := by
  have hmk : (QuotientGroup.mk g⁻¹ : G ⧸ H) =
      QuotientGroup.mk (rightCosetRep H (QuotientGroup.mk g⁻¹))⁻¹ :=
    (rightCoset_mk_inv H (QuotientGroup.mk g⁻¹)).symm
  rw [QuotientGroup.eq] at hmk
  simpa [mul_assoc] using hmk

private theorem rightCoset_mk_mul_left {G : Type v} [Group G] (H : Subgroup G) (h : H) (g : G) :
    (QuotientGroup.mk (h.val * g)⁻¹ : G ⧸ H) = QuotientGroup.mk g⁻¹ := by
  rw [QuotientGroup.eq]
  have heq : ((h.val * g)⁻¹)⁻¹ * g⁻¹ = h.val := by group
  rw [heq]
  exact h.property

private theorem rightCosetRep_sum_indep {G : Type v} {M : Type*} [Group G]
    [AddCommMonoid M] (H : Subgroup G) [Fintype (G ⧸ H)]
    (F : G → M) (hF : ∀ (h : H) (g : G), F (h.val * g) = F g)
    (t : (G ⧸ H) → G) (ht : ∀ q : G ⧸ H, (QuotientGroup.mk (t q)⁻¹ : G ⧸ H) = q) :
    (∑ q : G ⧸ H, F (t q)) = ∑ q : G ⧸ H, F (rightCosetRep H q) := by
  refine Finset.sum_congr rfl fun q _ => ?_
  have hmk : (QuotientGroup.mk (t q)⁻¹ : G ⧸ H) = QuotientGroup.mk (rightCosetRep H q)⁻¹ :=
    (ht q).trans (rightCoset_mk_inv H q).symm
  rw [QuotientGroup.eq] at hmk
  have hmem : t q * (rightCosetRep H q)⁻¹ ∈ H := by simpa using hmk
  have heq : t q = (⟨t q * (rightCosetRep H q)⁻¹, hmem⟩ : H).val * rightCosetRep H q := by group
  conv_lhs => rw [heq]
  exact hF ⟨t q * (rightCosetRep H q)⁻¹, hmem⟩ (rightCosetRep H q)

private noncomputable def indRepSpaceEquivFun {K : Type u} {G : Type v} {W : Type w} [Field K]
    [Group G] [AddCommGroup W] [Module K W] (H : Subgroup G) (ρW : Representation K H W) :
    coindSpace H ρW ≃ₗ[K] ((G ⧸ H) → W) where
  toFun f q := f.val (rightCosetRep H q)
  invFun u :=
    ⟨fun g => ρW ⟨g * (rightCosetRep H (QuotientGroup.mk g⁻¹))⁻¹,
        mul_rightCosetRep_inv_mem H g⟩ (u (QuotientGroup.mk g⁻¹)),
      fun h g => by
        have hq := rightCoset_mk_mul_left H h g
        have h1 : ∀ (q₁ q₂ : G ⧸ H) (hq' : q₁ = q₂)
            (hm₁ : h.val * g * (rightCosetRep H q₁)⁻¹ ∈ H)
            (hm₂ : g * (rightCosetRep H q₂)⁻¹ ∈ H),
            ρW ⟨h.val * g * (rightCosetRep H q₁)⁻¹, hm₁⟩ (u q₁) =
              ρW h (ρW ⟨g * (rightCosetRep H q₂)⁻¹, hm₂⟩ (u q₂)) := by
          intro q₁ q₂ hq' hm₁ hm₂
          subst hq'
          rw [← mul_apply_eq_comp, ← map_mul]
          refine congrFun (congrArg DFunLike.coe (congrArg ρW (Subtype.ext ?_))) (u q₁)
          change h.val * g * (rightCosetRep H q₁)⁻¹ = h.val * (g * (rightCosetRep H q₁)⁻¹)
          rw [mul_assoc]
        exact h1 _ _ hq _ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := Subtype.ext (funext fun g => by
    dsimp only
    let h0 : H := ⟨g * (rightCosetRep H (QuotientGroup.mk g⁻¹))⁻¹, mul_rightCosetRep_inv_mem H g⟩
    have hg : g = h0.val * rightCosetRep H (QuotientGroup.mk g⁻¹) := by dsimp only [h0]; group
    conv_rhs => rw [hg]
    exact (f.property h0 (rightCosetRep H (QuotientGroup.mk g⁻¹))).symm)
  right_inv u := funext fun q => by
    dsimp only
    have h1 : ∀ (q' : G ⧸ H) (hq : q' = q)
        (hm : rightCosetRep H q * (rightCosetRep H q')⁻¹ ∈ H),
        ρW ⟨rightCosetRep H q * (rightCosetRep H q')⁻¹, hm⟩ (u q') = u q := by
      intro q' hq hm
      subst hq
      have hsub : (⟨rightCosetRep H q' * (rightCosetRep H q')⁻¹, hm⟩ : H) = 1 :=
        Subtype.ext (mul_inv_cancel _)
      rw [hsub, map_one]; rfl
    exact h1 _ (rightCoset_mk_inv H q) _

private theorem trace_block_pi_fun {K : Type u} {ι : Type*} {W : Type w} [Field K]
    [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (T : (ι → W) →ₗ[K] (ι → W)) :
    LinearMap.trace K (ι → W) T =
      ∑ q : ι, LinearMap.trace K W
        ((LinearMap.proj q).comp (T.comp (LinearMap.single K (fun _ => W) q))) := by
  let bW := Module.finBasis K W
  let bPi := Pi.basis (fun _ : ι => bW)
  rw [LinearMap.trace_eq_matrix_trace K bPi, Matrix.trace]
  simp only [Matrix.diag_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [LinearMap.trace_eq_matrix_trace K bW, Matrix.trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basis_apply, Pi.basis_repr,
    LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply, bPi]

private theorem subgroup_card_ne_zero {K : Type u} {G : Type v} [Field K] [Group G] [Fintype G]
    (hcard : (Fintype.card G : K) ≠ 0) (H : Subgroup G) [Fintype H] :
    (Fintype.card H : K) ≠ 0 := by
  intro h0
  obtain ⟨m, hm⟩ := Subgroup.card_subgroup_dvd_card H
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hm
  have hc : (Fintype.card G : K) = (Fintype.card H : K) * (m : K) := by
    have := congrArg (Nat.cast (R := K)) hm
    simpa only [Nat.cast_mul] using this
  rw [h0, zero_mul] at hc
  exact hcard hc

end Part2Private

/-- Dimension (`H.index * finrank K W`) and character formula of the induced representation
`coindRep H ρW`. -/
theorem coind_finrank_and_character {K : Type u} {G : Type v} {W : Type w} [Field K]
    [Group G] [Fintype G] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (ρW : Representation K H W) :
    Module.finrank K (Representation.coindV H.subtype ρW) = H.index * Module.finrank K W ∧
    ((Fintype.card H : K) ≠ 0 → ∀ x : G,
      (Representation.coind H.subtype ρW).character x =
        (Fintype.card H : K)⁻¹ * ∑ g : G,
          if hmem : g * x * g⁻¹ ∈ H then Representation.character ρW ⟨g * x * g⁻¹,
            hmem⟩ else 0) := by
  let instDecQ := Classical.decEq (G ⧸ H)
  let instFinQ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  refine ⟨?_, ?_⟩
  · rw [(indRepSpaceEquivFun H ρW).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
  · intro hH x
    dsimp only [Representation.character]
    rw [← LinearMap.trace_conj' ((coindRep H ρW) x) (indRepSpaceEquivFun H ρW),
      trace_block_pi_fun]
    have hdiag : ∀ q : G ⧸ H,
        LinearMap.trace K W
          ((LinearMap.proj q).comp
            (((indRepSpaceEquivFun H ρW).conj ((coindRep H ρW) x)).comp
              (LinearMap.single K (fun _ => W) q))) =
        if hmem : rightCosetRep H q * x * (rightCosetRep H q)⁻¹ ∈ H
        then Representation.character ρW ⟨rightCosetRep H q * x * (rightCosetRep H q)⁻¹,
          hmem⟩ else 0 := by
      intro q
      let tq := rightCosetRep H q
      let q' : G ⧸ H := QuotientGroup.mk (tq * x)⁻¹
      have hiff : q' = q ↔ tq * x * tq⁻¹ ∈ H := by
        dsimp only [q']
        rw [← rightCoset_mk_inv H q, QuotientGroup.eq]
        have heq : ((tq * x)⁻¹)⁻¹ * tq⁻¹ = tq * x * tq⁻¹ := by group
        rw [heq]
      by_cases hmem : tq * x * tq⁻¹ ∈ H
      · rw [dite_eq_left hmem]
        have hqq' : q' = q := hiff.mpr hmem
        have hlin : (LinearMap.proj q).comp
            (((indRepSpaceEquivFun H ρW).conj ((coindRep H ρW) x)).comp
              (LinearMap.single K (fun _ => W) q)) =
            ρW ⟨tq * x * tq⁻¹, hmem⟩ := by
          apply LinearMap.ext; intro w
          change ρW ⟨tq * x * (rightCosetRep H q')⁻¹, _⟩
            (Pi.single (M := fun _ => W) q w q') = _
          have hstep : ∀ (r : G ⧸ H) (hr : r = q)
              (hm : tq * x * (rightCosetRep H r)⁻¹ ∈ H),
              ρW ⟨tq * x * (rightCosetRep H r)⁻¹, hm⟩
                (Pi.single (M := fun _ => W) q w r) =
                ρW ⟨tq * x * tq⁻¹, hmem⟩ w := by
            intro r hr hm
            subst hr
            simp [tq]
          exact hstep q' hqq' _
        rw [hlin]; rfl
      · rw [dite_eq_right hmem]
        have hne : q' ≠ q := mt hiff.mp hmem
        have hlin : (LinearMap.proj q).comp
            (((indRepSpaceEquivFun H ρW).conj ((coindRep H ρW) x)).comp
              (LinearMap.single K (fun _ => W) q)) = 0 := by
          apply LinearMap.ext; intro w
          change ρW ⟨tq * x * (rightCosetRep H q')⁻¹, _⟩
            (Pi.single (M := fun _ => W) q w q') = 0
          rw [Pi.single_eq_of_ne hne, map_zero]
        rw [hlin, map_zero]
    simp_rw [hdiag]
    -- Expand `∑ g : G` over `(h : H, q : G ⧸ H)` via `g = h.val * rightCosetRep H q`.
    let eGH : (H × (G ⧸ H)) ≃ G :=
      { toFun := fun p => p.fst.val * rightCosetRep H p.snd
        invFun := fun g =>
          (⟨g * (rightCosetRep H (QuotientGroup.mk g⁻¹))⁻¹, mul_rightCosetRep_inv_mem H g⟩,
            QuotientGroup.mk g⁻¹)
        left_inv := fun ⟨h, q⟩ => by
          have hmk : (QuotientGroup.mk (h.val * rightCosetRep H q)⁻¹ : G ⧸ H) = q := by
            rw [rightCoset_mk_mul_left, rightCoset_mk_inv]
          apply Prod.ext
          · apply Subtype.ext
            dsimp only
            rw [hmk]
            group
          · exact hmk
        right_inv := fun g => by dsimp only; group }
    rw [← Fintype.sum_equiv eGH (fun p =>
        if hmem : eGH p * x * (eGH p)⁻¹ ∈ H then Representation.character ρW ⟨eGH p * x *
          (eGH p)⁻¹, hmem⟩ else 0)
      _ (fun _ => rfl), Fintype.sum_prod_type_right]
    have hper_q : ∀ q : G ⧸ H,
        (∑ h : H, if hmem : eGH (h, q) * x * (eGH (h, q))⁻¹ ∈ H
            then Representation.character ρW ⟨eGH (h, q) * x * (eGH (h, q))⁻¹, hmem⟩ else 0) =
          (Fintype.card H : K) *
            (if hmem : rightCosetRep H q * x * (rightCosetRep H q)⁻¹ ∈ H
             then Representation.character ρW ⟨rightCosetRep H q * x * (rightCosetRep H q)⁻¹,
               hmem⟩ else 0) := by
      intro q
      let tq := rightCosetRep H q
      have hterm : ∀ h : H,
          (if hmem : eGH (h, q) * x * (eGH (h, q))⁻¹ ∈ H
           then Representation.character ρW ⟨eGH (h, q) * x * (eGH (h, q))⁻¹, hmem⟩ else 0) =
          (if hmem : tq * x * tq⁻¹ ∈ H then Representation.character ρW ⟨tq * x * tq⁻¹,
            hmem⟩ else 0) := by
        intro h
        have hconj : eGH (h, q) * x * (eGH (h, q))⁻¹ = h.val * (tq * x * tq⁻¹) * h.val⁻¹ := by
          change (h.val * tq) * x * (h.val * tq)⁻¹ = h.val * (tq * x * tq⁻¹) * h.val⁻¹
          group
        have hiff : eGH (h, q) * x * (eGH (h, q))⁻¹ ∈ H ↔ tq * x * tq⁻¹ ∈ H := by
          rw [hconj]
          constructor
          · intro hm
            have h1 := H.mul_mem (H.mul_mem (H.inv_mem h.property) hm) h.property
            have heq : h.val⁻¹ * (h.val * (tq * x * tq⁻¹) * h.val⁻¹) * h.val = tq * x * tq⁻¹ := by
              group
            exact heq ▸ h1
          · intro hm
            exact H.mul_mem (H.mul_mem h.property hm) (H.inv_mem h.property)
        by_cases hm : tq * x * tq⁻¹ ∈ H
        · rw [dite_eq_left (hiff.mpr hm), dite_eq_left hm]
          have hsub : (⟨eGH (h, q) * x * (eGH (h, q))⁻¹, hiff.mpr hm⟩ : H) =
              h * ⟨tq * x * tq⁻¹, hm⟩ * h⁻¹ := Subtype.ext hconj
          rw [hsub]
          dsimp only [Representation.character]
          rw [ρW.map_mul, ρW.map_mul, LinearMap.trace_mul_comm, ← mul_assoc,
            ← ρW.map_mul, inv_mul_cancel, ρW.map_one, one_mul]
        · rw [dite_eq_right (mt hiff.mp hm), dite_eq_right hm]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [hper_q]
    rw [← Finset.mul_sum, inv_mul_cancel_left₀ hH]

/-- Characteristic-free left Frobenius reciprocity `Hom_G(Ind_H^G W, V) ≃ₗ[K] Hom_H(W, Res_H^G V)`.
-/
noncomputable def frobeniusReciprocityLeft {K : Type u} {G : Type v} {V W : Type*} [Field K]
    [Group G] [Fintype G] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (ρW : Representation K H W) (ρV : Representation K G
      V) :
    (Representation.coind H.subtype ρW).IntertwiningMap ρV ≃ₗ[K]
      ρW.IntertwiningMap (ρV.comp H.subtype) := by
  let instFinQ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let instDecEqG := Classical.decEq G
  exact
    { toFun := fun T =>
        { toLinearMap := T.toLinearMap.comp (coindUnitMap H ρW)
          isIntertwining' := fun h => LinearMap.ext fun w => by
            have hunit : coindUnitMap H ρW (ρW h w) =
                (coindRep H ρW) h.val (coindUnitMap H ρW w) := by
              apply Subtype.ext; funext g
              change (if hg : g ∈ H then ρW ⟨g, hg⟩ (ρW h w) else 0) =
                (if hgh : g * h.val ∈ H then ρW ⟨g * h.val, hgh⟩ w else 0)
              by_cases hg : g ∈ H
              · have hgh : g * h.val ∈ H := H.mul_mem hg h.property
                simp only [hg, hgh, ↓reduceDIte]
                change ρW ⟨g, hg⟩ (ρW h w) = ρW (⟨g, hg⟩ * h) w
                rw [map_mul, mul_apply_eq_comp]
              · have hgh : g * h.val ∉ H := fun hm =>
                  hg ((H.mul_mem_cancel_right h.property).mp hm)
                simp only [hg, hgh, ↓reduceDIte]
            change T.toLinearMap (coindUnitMap H ρW (ρW h w)) =
              ρV h.val (T.toLinearMap (coindUnitMap H ρW w))
            rw [hunit, intertwiner_map_act T] }
      invFun := fun φ =>
        { toLinearMap :=
            { toFun := fun f =>
                ∑ q : G ⧸ H,
                  ρV (rightCosetRep H q)⁻¹ (φ.toLinearMap (f.val (rightCosetRep H q)))
              map_add' := fun f₁ f₂ => by
                simp only [Submodule.coe_add, Pi.add_apply, map_add, Finset.sum_add_distrib]
              map_smul' := fun c f => by
                simp only [SetLike.val_smul, Pi.smul_apply, map_smul, ← Finset.smul_sum,
                  RingHom.id_apply] }
          isIntertwining' := fun x => LinearMap.ext fun f => by
            change (∑ q : G ⧸ H,
                ρV (rightCosetRep H q)⁻¹ (φ.toLinearMap (f.val (rightCosetRep H q * x)))) =
              ρV x (∑ q : G ⧸ H,
                ρV (rightCosetRep H q)⁻¹ (φ.toLinearMap (f.val (rightCosetRep H q))))
            have hF_inv : ∀ (h : H) (g : G),
                ρV (h.val * g)⁻¹ (φ.toLinearMap (f.val (h.val * g))) =
                  ρV g⁻¹ (φ.toLinearMap (f.val g)) := by
              intro h g
              have hfg : f.val (h.val * g) = ρW h (f.val g) := f.property h g
              rw [hfg, intertwiner_map_act φ, mul_inv_rev]
              change ρV (g⁻¹ * h.val⁻¹) (ρV h.val (φ.toLinearMap (f.val g))) = _
              rw [← mul_apply_eq_comp, ← map_mul, show g⁻¹ * h.val⁻¹ * h.val = g⁻¹ by group]
            let eR : (G ⧸ H) ≃ (G ⧸ H) :=
              { toFun := Quotient.map' (fun g => x⁻¹ * g) (fun g₁ g₂ hrel => by
                  rw [QuotientGroup.leftRel_apply] at hrel ⊢
                  have heq : (x⁻¹ * g₁)⁻¹ * (x⁻¹ * g₂) = g₁⁻¹ * g₂ := by group
                  rwa [heq])
                invFun := Quotient.map' (fun g => x * g) (fun g₁ g₂ hrel => by
                  rw [QuotientGroup.leftRel_apply] at hrel ⊢
                  have heq : (x * g₁)⁻¹ * (x * g₂) = g₁⁻¹ * g₂ := by group
                  rwa [heq])
                left_inv := fun q => Quotient.inductionOn q fun g => by
                  change QuotientGroup.mk (x * (x⁻¹ * g)) = QuotientGroup.mk g
                  rw [mul_inv_cancel_left]
                right_inv := fun q => Quotient.inductionOn q fun g => by
                  change QuotientGroup.mk (x⁻¹ * (x * g)) = QuotientGroup.mk g
                  rw [inv_mul_cancel_left] }
            have hstep1 : (∑ q : G ⧸ H,
                ρV (rightCosetRep H q)⁻¹ (φ.toLinearMap (f.val (rightCosetRep H q * x)))) =
              ∑ q : G ⧸ H, ρV x
                (ρV (rightCosetRep H q * x)⁻¹
                  (φ.toLinearMap (f.val (rightCosetRep H q * x)))) := by
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [← mul_apply_eq_comp, ← map_mul, show x * (rightCosetRep H q * x)⁻¹ =
                (rightCosetRep H q)⁻¹ by group]
            rw [hstep1, ← map_sum]
            congr 1
            have hreidx : (∑ q : G ⧸ H,
                ρV (rightCosetRep H q * x)⁻¹ (φ.toLinearMap (f.val (rightCosetRep H q * x)))) =
              ∑ q : G ⧸ H,
                ρV (rightCosetRep H (eR.symm q) * x)⁻¹
                  (φ.toLinearMap (f.val (rightCosetRep H (eR.symm q) * x))) :=
              (Fintype.sum_equiv eR.symm _ _ fun _ => rfl).symm
            rw [hreidx]
            refine rightCosetRep_sum_indep H
              (fun g => ρV g⁻¹ (φ.toLinearMap (f.val g))) hF_inv
              (fun q => rightCosetRep H (eR.symm q) * x) fun q => ?_
            have hmk_inv : (QuotientGroup.mk (rightCosetRep H (eR.symm q) * x)⁻¹ : G ⧸ H) =
                eR (QuotientGroup.mk (rightCosetRep H (eR.symm q))⁻¹) := by
              rw [mul_inv_rev]; rfl
            rw [hmk_inv, rightCoset_mk_inv, Equiv.apply_symm_apply] }
      map_add' _ _ := Representation.IntertwiningMap.ext (by apply LinearMap.ext; intro w; rfl)
      map_smul' _ _ := Representation.IntertwiningMap.ext (by apply LinearMap.ext; intro w; rfl)
      left_inv := fun T => by
        apply Representation.IntertwiningMap.ext
        apply LinearMap.ext; intro f
        have hf_decomp : f = ∑ q : G ⧸ H,
            (coindRep H ρW) (rightCosetRep H q)⁻¹
              (coindUnitMap H ρW (f.val (rightCosetRep H q))) := by
          apply Subtype.ext; funext g
          rw [Submodule.coe_sum, Finset.sum_apply]
          change f.val g = ∑ q : G ⧸ H,
            if hmem : g * (rightCosetRep H q)⁻¹ ∈ H then
              ρW ⟨g * (rightCosetRep H q)⁻¹, hmem⟩ (f.val (rightCosetRep H q))
            else 0
          let qg : G ⧸ H := QuotientGroup.mk g⁻¹
          rw [Finset.sum_eq_single qg]
          · have hmem : g * (rightCosetRep H qg)⁻¹ ∈ H := mul_rightCosetRep_inv_mem H g
            simp only [hmem, ↓reduceDIte]
            have hg : g = (⟨g * (rightCosetRep H qg)⁻¹, hmem⟩ : H).val * rightCosetRep H qg := by
              group
            conv_lhs => rw [hg]
            exact f.property ⟨g * (rightCosetRep H qg)⁻¹, hmem⟩ (rightCosetRep H qg)
          · intro q _ hq_ne
            have hnot : g * (rightCosetRep H q)⁻¹ ∉ H := by
              intro hm
              apply hq_ne
              have heq : (QuotientGroup.mk g⁻¹ : G ⧸ H) =
                  QuotientGroup.mk (rightCosetRep H q)⁻¹ := by
                rw [QuotientGroup.eq]
                simpa using hm
              exact (rightCoset_mk_inv H q).symm.trans heq.symm
            simp [hnot]
          · intro hnot; exact absurd (Finset.mem_univ qg) hnot
        conv_rhs => rw [hf_decomp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun q _ => (intertwiner_map_act T _ _).symm
      right_inv := fun φ => by
        apply Representation.IntertwiningMap.ext
        apply LinearMap.ext; intro w
        change (∑ q : G ⧸ H,
            ρV (rightCosetRep H q)⁻¹ (φ.toLinearMap
              (if h : rightCosetRep H q ∈ H then ρW ⟨rightCosetRep H q, h⟩ w else 0))) =
          φ.toLinearMap w
        let q1 : G ⧸ H := QuotientGroup.mk 1
        rw [Finset.sum_eq_single q1]
        · have hmem : rightCosetRep H q1 ∈ H := by
            have hmk : (QuotientGroup.mk (rightCosetRep H q1)⁻¹ : G ⧸ H) = QuotientGroup.mk 1 :=
              rightCoset_mk_inv H q1
            rw [QuotientGroup.eq] at hmk
            simpa using hmk
          simp only [hmem, ↓reduceDIte]
          rw [intertwiner_map_act φ]
          change ρV (rightCosetRep H q1)⁻¹ (ρV (rightCosetRep H q1) (φ.toLinearMap w)) = _
          rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
        · intro q _ hq_ne
          have hnot : rightCosetRep H q ∉ H := by
            intro hm
            apply hq_ne
            have hmk : (QuotientGroup.mk (rightCosetRep H q)⁻¹ : G ⧸ H) = QuotientGroup.mk 1 := by
              rw [QuotientGroup.eq]
              simpa using hm
            exact (rightCoset_mk_inv H q).symm.trans hmk
          simp [hnot]
        · intro hnot; exact absurd (Finset.mem_univ q1) hnot }

/-- Characteristic-free right Frobenius reciprocity `Hom_G(V, Ind_H^G W) ≃ₗ[K] Hom_H(Res_H^G V, W)`.
-/
def frobeniusReciprocityRight {K : Type u} {G : Type v} {V W : Type*} [Field K]
    [Group G] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (H : Subgroup G) (ρV : Representation K G V) (ρW : Representation K H W) :
    ρV.IntertwiningMap (Representation.coind H.subtype ρW) ≃ₗ[K]
      Representation.IntertwiningMap (ρV.comp H.subtype) ρW where
  toFun T :=
    { toLinearMap :=
        { toFun := fun v => (T.toLinearMap v).val 1
          map_add' := fun v₁ v₂ => by rw [map_add]; rfl
          map_smul' := fun c v => by rw [map_smul]; rfl }
      isIntertwining' := fun h => LinearMap.ext fun v => by
        change (T.toLinearMap (ρV h.val v)).val 1 = ρW h ((T.toLinearMap v).val 1)
        rw [intertwiner_map_act T]
        change (T.toLinearMap v).val (1 * h.val) = ρW h ((T.toLinearMap v).val 1)
        rw [one_mul, ← mul_one h.val]
        exact (T.toLinearMap v).property h 1 }
  invFun φ :=
    { toLinearMap :=
        { toFun := fun v =>
            ⟨fun g => φ.toLinearMap (ρV g v), fun h g => by
              change φ.toLinearMap (ρV (h.val * g) v) = ρW h (φ.toLinearMap (ρV g v))
              rw [map_mul, mul_apply_eq_comp]
              exact intertwiner_map_act φ h (ρV g v)⟩
          map_add' := fun v₁ v₂ => Subtype.ext (funext fun g => by
            change φ.toLinearMap (ρV g (v₁ + v₂)) = _
            rw [map_add, map_add]; rfl)
          map_smul' := fun c v => Subtype.ext (funext fun g => by
            change φ.toLinearMap (ρV g (c • v)) = _
            rw [map_smul, map_smul]; rfl) }
      isIntertwining' := fun x => LinearMap.ext fun v => Subtype.ext (funext fun g => by
        change φ.toLinearMap (ρV g (ρV x v)) = φ.toLinearMap (ρV (g * x) v)
        rw [map_mul, mul_apply_eq_comp]) }
  map_add' _ _ := Representation.IntertwiningMap.ext (by apply LinearMap.ext; intro v; rfl)
  map_smul' _ _ := Representation.IntertwiningMap.ext (by apply LinearMap.ext; intro v; rfl)
  left_inv T := Representation.IntertwiningMap.ext (by
    apply LinearMap.ext; intro v; apply Subtype.ext; funext g
    change (T.toLinearMap (ρV g v)).val 1 = (T.toLinearMap v).val g
    rw [intertwiner_map_act T]
    change (T.toLinearMap v).val (1 * g) = (T.toLinearMap v).val g
    rw [one_mul])
  right_inv φ := Representation.IntertwiningMap.ext (by
    apply LinearMap.ext; intro v
    change φ.toLinearMap (ρV 1 v) = φ.toLinearMap v
    rw [map_one]; rfl)

/-- Explicit formulas for left and right Frobenius reciprocity and character inner-product
adjunction `⟨Ind_H^G χ_W, χ_V⟩_G = ⟨χ_W, Res_H^G χ_V⟩_H`. -/
theorem frobenius_reciprocity_spec_and_charInner {K : Type u} {G : Type v} {V W : Type*}
    [Field K] [Group G] [Fintype G] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (ρW : Representation K H W) (ρV : Representation K G
      V) :
    (∀ (T : (Representation.coind H.subtype ρW).IntertwiningMap ρV) (w : W),
      (frobeniusReciprocityLeft H ρW ρV T).toLinearMap w =
        T.toLinearMap (coindUnitMap H ρW w)) ∧
    (∀ (T : ρV.IntertwiningMap (Representation.coind H.subtype ρW)) (v : V),
      (frobeniusReciprocityRight H ρV ρW T).toLinearMap v = (T.toLinearMap v).val 1) ∧
    ((Fintype.card G : K) ≠ 0 →
      charInner (Representation.coind H.subtype ρW).character ρV.character =
        charInner ρW.character (Representation.character (ρV.comp H.subtype))) := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun hcard => ?_⟩
  have hH_card : (Fintype.card H : K) ≠ 0 := subgroup_card_ne_zero hcard H
  have : FiniteDimensional K (coindSpace H ρW) :=
    (indRepSpaceEquivFun H ρW).symm.finiteDimensional
  rw [← finrank_intertwiner_eq_charInner hcard (coindRep H ρW) ρV,
    ← finrank_intertwiner_eq_charInner hH_card ρW (resRep H ρV),
    (frobeniusReciprocityLeft H ρW ρV).finrank_eq]



/-- Conjugate twisted representation `W^s` of `(H.map (MulAut.conj s)).subgroupOf L`, acting by
`k ↦ ρW(s⁻¹ * k * s)`. -/
@[expose] def conjTwistRep {K : Type u} {G : Type v} {W : Type w} [Field K] [Group G]
    [AddCommGroup W] [Module K W] (H L : Subgroup G) (s : G) (ρW : Representation K H W) :
    Representation K ((H.map (MulAut.conj s)).subgroupOf L) W where
  toFun k := ρW ⟨s⁻¹ * k.val.val * s, by
    obtain ⟨h, hh, heq⟩ := Subgroup.mem_map.mp k.property
    have heq' : s * h * s⁻¹ = k.val.val := heq
    have h1 : s⁻¹ * k.val.val * s = h := by
      rw [← heq', mul_assoc, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
    exact h1.symm ▸ hh⟩
  map_one' := by
    refine (congrArg ρW (Subtype.ext ?_)).trans (map_one ρW)
    change s⁻¹ * (1 : G) * s = 1
    rw [mul_one, inv_mul_cancel]
  map_mul' k₁ k₂ := by
    rw [← map_mul]
    refine congrArg ρW (Subtype.ext ?_)
    change s⁻¹ * (k₁.val.val * k₂.val.val) * s =
      (s⁻¹ * k₁.val.val * s) * (s⁻¹ * k₂.val.val * s)
    simp only [mul_assoc, mul_inv_cancel_left]


/-- A family `s : ι → G` is a double-coset transversal for `L \ G / H` if the double cosets
`L (s i) H` partition `G`. -/
@[expose] def IsDoubleCosetTransversal {G : Type v} [Group G] (L H : Subgroup G)
    {ι : Type*} (s : ι → G) : Prop :=
  (∀ g : G, ∃ (i : ι) (l : L) (h : H), g = l.val * s i * h.val) ∧
  ∀ (i j : ι) (l₁ l₂ : L) (h₁ h₂ : H),
    l₁.val * s i * h₁.val = l₂.val * s j * h₂.val → i = j

/-- **Mackey's (1951) Double-Coset Decomposition Theorem** in arbitrary characteristic (including
modular characteristic `char K ∣ |G|`): `Res_L Ind_H^G W ≃ ∏_i Ind_{L ∩ s_i H s_i⁻¹}^L W^{s_i}`. -/
theorem mackey_double_coset_decomposition {K : Type u} {G : Type v} {W : Type w}
    [Field K] [Group G] [Finite G] [AddCommGroup W] [Module K W]
    (L H : Subgroup G) (ρW : Representation K H W) :
    (∃ (k : ℕ) (s : Fin k → G), IsDoubleCosetTransversal L H s) ∧
    ∀ {ι : Type*} [Fintype ι] (s : ι → G), IsDoubleCosetTransversal L H s →
      let J : ι → Subgroup L := fun i => (H.map (MulAut.conj (s i))).subgroupOf L
      Nonempty (Representation.Equiv
        ((Representation.coind H.subtype ρW).comp L.subtype)
        (piGroupRep
          (V := fun i : ι => Representation.coindV (J i).subtype (conjTwistRep H L (s i) ρW))
          fun i : ι => Representation.coind (J i).subtype (conjTwistRep H L (s i) ρW))) := by
  let instFinG : Fintype G := Fintype.ofFinite G
  let instDecEqG := Classical.decEq G
  let instDecL : DecidablePred (· ∈ L) := Classical.decPred _
  let instDecH : DecidablePred (· ∈ H) := Classical.decPred _
  constructor
  · -- Construct finite transversal from distinct double-coset `Finset`s `L * g * H`.
    let dcoset (g : G) : Finset G :=
      (Finset.univ : Finset (L × H)).image fun lh => lh.fst.val * g * lh.snd.val
    let allDC : Finset (Finset G) := Finset.univ.image dcoset
    let k := allDC.card
    let eDC : Fin k ≃ allDC := (Fintype.equivFinOfCardEq (Fintype.card_coe allDC)).symm
    let s : Fin k → G := fun i => (Finset.mem_image.mp (eDC i).property).choose
    have hs_dc : ∀ i : Fin k, dcoset (s i) = (eDC i).val :=
      fun i => (Finset.mem_image.mp (eDC i).property).choose_spec.right
    have hdcoset_eq : ∀ g₁ g₂ : G, dcoset g₁ = dcoset g₂ ↔
        ∃ (l : L) (h : H), g₁ = l.val * g₂ * h.val := by
      intro g₁ g₂
      constructor
      · intro heq
        have hg₁ : g₁ ∈ dcoset g₁ :=
          Finset.mem_image.mpr ⟨(1, 1), Finset.mem_univ _, by simp⟩
        rw [heq] at hg₁
        obtain ⟨⟨l, h⟩, _, hEq⟩ := Finset.mem_image.mp hg₁
        exact ⟨l, h, hEq.symm⟩
      · rintro ⟨l, h, rfl⟩
        ext x
        simp only [dcoset, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
        constructor
        · rintro ⟨l', h', rfl⟩
          exact ⟨l' * l, h * h', by change (l'.val * l.val) * g₂ * (h.val * h'.val) = _; group⟩
        · rintro ⟨l', h', rfl⟩
          exact ⟨l' * l⁻¹, h⁻¹ * h', by
            change (l'.val * l.val⁻¹) * (l.val * g₂ * h.val) * (h.val⁻¹ * h'.val) = _; group⟩
    refine ⟨k, s, fun g => ?_, fun i j l₁ l₂ h₁ h₂ heq => ?_⟩
    · let Cg : allDC := ⟨dcoset g, Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩⟩
      let i := eDC.symm Cg
      have hsame : dcoset g = dcoset (s i) := by
        rw [hs_dc i, Equiv.apply_symm_apply]
      obtain ⟨l, h, hEq⟩ := (hdcoset_eq g (s i)).mp hsame
      exact ⟨i, l, h, hEq⟩
    · apply eDC.injective
      apply Subtype.ext
      rw [← hs_dc i, ← hs_dc j, hdcoset_eq]
      refine ⟨l₁⁻¹ * l₂, h₂ * h₁⁻¹, ?_⟩
      change s i = (l₁.val⁻¹ * l₂.val) * s j * (h₂.val * h₁.val⁻¹)
      have h1 : l₁.val⁻¹ * (l₁.val * s i * h₁.val) * h₁.val⁻¹ =
          l₁.val⁻¹ * (l₂.val * s j * h₂.val) * h₁.val⁻¹ := by rw [heq]
      calc s i = l₁.val⁻¹ * (l₁.val * s i * h₁.val) * h₁.val⁻¹ := by group
        _ = l₁.val⁻¹ * (l₂.val * s j * h₂.val) * h₁.val⁻¹ := h1
        _ = (l₁.val⁻¹ * l₂.val) * s j * (h₂.val * h₁.val⁻¹) := by group
  · intro ι _ s hs
    have hcov_inv : ∀ g : G, ∃ (i : ι) (l : L) (h : H), g = h.val * (s i)⁻¹ * l.val := by
      intro g
      obtain ⟨i, l, h, hg⟩ := hs.left g⁻¹
      exact ⟨i, l⁻¹, h⁻¹, by
        have := congrArg Inv.inv hg
        rw [inv_inv] at this
        simpa [mul_inv_rev, mul_assoc] using this⟩
    -- Well-definedness helper on double cosets `H * (s i)⁻¹ * L`.
    have hwd : ∀ (u : ∀ i : ι,
        coindSpace ((conjSub H (s i)).subgroupOf L) (conjTwistRep H L (s i) ρW))
        (i₁ i₂ : ι) (l₁ l₂ : L) (h₁ h₂ : H),
        h₁.val * (s i₁)⁻¹ * l₁.val = h₂.val * (s i₂)⁻¹ * l₂.val →
        ρW h₁ ((u i₁).val l₁) = ρW h₂ ((u i₂).val l₂) := by
      intro u i₁ i₂ l₁ l₂ h₁ h₂ heq
      have hinv := congrArg Inv.inv heq
      simp only [mul_inv_rev, inv_inv, mul_assoc] at hinv
      have hi : i₁ = i₂ := hs.right i₁ i₂ l₁⁻¹ l₂⁻¹ h₁⁻¹ h₂⁻¹ (by
        change l₁.val⁻¹ * s i₁ * h₁.val⁻¹ = l₂.val⁻¹ * s i₂ * h₂.val⁻¹
        simpa [mul_assoc] using hinv)
      subst hi
      have hk_mem : (l₁ * l₂⁻¹).val ∈ conjSub H (s i₁) := by
        rw [mem_conjSub_iff]
        have hcalc : (s i₁)⁻¹ * (l₁.val * l₂.val⁻¹) * s i₁ = h₁.val⁻¹ * h₂.val := by
          have h1 : h₁.val⁻¹ * (h₁.val * (s i₁)⁻¹ * l₁.val) * l₂.val⁻¹ * s i₁ =
              h₁.val⁻¹ * (h₂.val * (s i₁)⁻¹ * l₂.val) * l₂.val⁻¹ * s i₁ := by rw [heq]
          calc (s i₁)⁻¹ * (l₁.val * l₂.val⁻¹) * s i₁
              = h₁.val⁻¹ * (h₁.val * (s i₁)⁻¹ * l₁.val) * l₂.val⁻¹ * s i₁ := by group
            _ = h₁.val⁻¹ * (h₂.val * (s i₁)⁻¹ * l₂.val) * l₂.val⁻¹ * s i₁ := h1
            _ = h₁.val⁻¹ * h₂.val := by group
        change (s i₁)⁻¹ * (l₁.val * l₂.val⁻¹) * s i₁ ∈ H
        rw [hcalc]
        exact H.mul_mem (H.inv_mem h₁.property) h₂.property
      let k : (conjSub H (s i₁)).subgroupOf L := ⟨l₁ * l₂⁻¹, hk_mem⟩
      have hl1 : l₁ = k.val * l₂ := by
        apply Subtype.ext; change l₁.val = l₁.val * l₂.val⁻¹ * l₂.val; group
      have hu : (u i₁).val (k.val * l₂) = (conjTwistRep H L (s i₁) ρW) k ((u i₁).val l₂) :=
        (u i₁).property k l₂
      rw [← hl1] at hu
      rw [hu]
      change ρW h₁ (ρW ⟨(s i₁)⁻¹ * (l₁.val * l₂.val⁻¹) * s i₁,
        (mem_conjSub_iff H (s i₁) _).mp hk_mem⟩ ((u i₁).val l₂)) = _
      rw [← mul_apply_eq_comp, ← map_mul]
      refine congrFun (congrArg DFunLike.coe (congrArg ρW (Subtype.ext ?_))) ((u i₁).val l₂)
      change h₁.val * ((s i₁)⁻¹ * (l₁.val * l₂.val⁻¹) * s i₁) = h₂.val
      have h1 : (h₁.val * (s i₁)⁻¹ * l₁.val) * l₂.val⁻¹ * s i₁ =
          (h₂.val * (s i₁)⁻¹ * l₂.val) * l₂.val⁻¹ * s i₁ := by rw [heq]
      calc h₁.val * ((s i₁)⁻¹ * (l₁.val * l₂.val⁻¹) * s i₁)
          = (h₁.val * (s i₁)⁻¹ * l₁.val) * l₂.val⁻¹ * s i₁ := by group
        _ = (h₂.val * (s i₁)⁻¹ * l₂.val) * l₂.val⁻¹ * s i₁ := h1
        _ = h₂.val := by group
    let eMackey : coindSpace H ρW ≃ₗ[K]
        (∀ i : ι, coindSpace ((conjSub H (s i)).subgroupOf L) (conjTwistRep H L (s i) ρW)) :=
      { toFun := fun f i =>
          ⟨fun l => f.val ((s i)⁻¹ * l.val), fun k l => by
            have hk : (s i)⁻¹ * k.val.val * s i ∈ H :=
              (mem_conjSub_iff H (s i) k.val.val).mp k.property
            change f.val ((s i)⁻¹ * (k.val.val * l.val)) =
              ρW ⟨(s i)⁻¹ * k.val.val * s i, hk⟩ (f.val ((s i)⁻¹ * l.val))
            have heq : (s i)⁻¹ * (k.val.val * l.val) =
                ((s i)⁻¹ * k.val.val * s i) * ((s i)⁻¹ * l.val) := by group
            rw [heq]
            exact f.property ⟨(s i)⁻¹ * k.val.val * s i, hk⟩ ((s i)⁻¹ * l.val)⟩
        invFun := fun u =>
          ⟨fun g =>
            let i := (hcov_inv g).choose
            let l := (hcov_inv g).choose_spec.choose
            let h := (hcov_inv g).choose_spec.choose_spec.choose
            ρW h ((u i).val l),
          fun h' g => by
            dsimp only
            let i₁ := (hcov_inv (h'.val * g)).choose
            let l₁ := (hcov_inv (h'.val * g)).choose_spec.choose
            let h₁ := (hcov_inv (h'.val * g)).choose_spec.choose_spec.choose
            have hg₁ : h'.val * g = h₁.val * (s i₁)⁻¹ * l₁.val :=
              (hcov_inv (h'.val * g)).choose_spec.choose_spec.choose_spec
            let i₂ := (hcov_inv g).choose
            let l₂ := (hcov_inv g).choose_spec.choose
            let h₂ := (hcov_inv g).choose_spec.choose_spec.choose
            have hg₂ : g = h₂.val * (s i₂)⁻¹ * l₂.val :=
              (hcov_inv g).choose_spec.choose_spec.choose_spec
            have hsame : h₁.val * (s i₁)⁻¹ * l₁.val = (h' * h₂).val * (s i₂)⁻¹ * l₂.val := by
              rw [← hg₁, hg₂]; change h'.val * (h₂.val * (s i₂)⁻¹ * l₂.val) =
                (h'.val * h₂.val) * (s i₂)⁻¹ * l₂.val; group
            have heq := hwd u i₁ i₂ l₁ l₂ h₁ (h' * h₂) hsame
            change ρW h₁ ((u i₁).val l₁) = ρW h' (ρW h₂ ((u i₂).val l₂))
            rw [heq, map_mul, mul_apply_eq_comp]⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun f => Subtype.ext (funext fun g => by
          dsimp only
          let i := (hcov_inv g).choose
          let l := (hcov_inv g).choose_spec.choose
          let h := (hcov_inv g).choose_spec.choose_spec.choose
          have hg : g = h.val * (s i)⁻¹ * l.val := (hcov_inv g).choose_spec.choose_spec.choose_spec
          have hg' : g = h.val * ((s i)⁻¹ * l.val) := by rw [hg, mul_assoc]
          conv_rhs => rw [hg']
          exact (f.property h ((s i)⁻¹ * l.val)).symm)
        right_inv := fun u => funext fun i => Subtype.ext (funext fun l => by
          dsimp only
          let g := (s i)⁻¹ * l.val
          let i₁ := (hcov_inv g).choose
          let l₁ := (hcov_inv g).choose_spec.choose
          let h₁ := (hcov_inv g).choose_spec.choose_spec.choose
          have hg₁ : g = h₁.val * (s i₁)⁻¹ * l₁.val :=
            (hcov_inv g).choose_spec.choose_spec.choose_spec
          have hsame : h₁.val * (s i₁)⁻¹ * l₁.val = (1 : H).val * (s i)⁻¹ * l.val := by
            rw [← hg₁]; simp [g]
          have heq := hwd u i₁ i l₁ l h₁ 1 hsame
          rw [heq, map_one]; rfl) }
    refine ⟨mkEquivRep eMackey fun x f => funext fun i => Subtype.ext (funext fun l => ?_)⟩
    change f.val ((s i)⁻¹ * l.val * x.val) = f.val ((s i)⁻¹ * (l.val * x.val))
    rw [mul_assoc]

section Part2IrredPrivate

private theorem isIrredGroupRep_iff_finrank_end_eq_one {K : Type u} {G : Type v} {V : Type*}
    [Field K] [IsAlgClosed K] [Group G] [Fintype G] (hcard : (Fintype.card G : K) ≠ 0)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (ρ : Representation K G V) :
    Representation.IsIrreducible ρ ↔ Module.finrank K (Representation.IntertwiningMap ρ ρ) = 1 := by
  constructor
  · exact finrank_intertwiner_irred_self
  · intro h1
    obtain ⟨m, d, σ, hσ_irred, hiso⟩ :=
      exists_fin_irred_decomposition hcard (Module.finrank K V) ρ rfl
    have hfin_eq : Module.finrank K (Representation.IntertwiningMap (piGroupRep σ) (piGroupRep σ))
      = 1 := by
      rw [← (intertwinerCongrEquiv hiso hiso).finrank_eq, h1]
    have hsum_eq : ∑ i : Fin m, ∑ j : Fin m,
        Module.finrank K (Representation.IntertwiningMap (σ i) (σ j)) = 1 := by
      rw [(intertwinerPiLeftEquiv σ (piGroupRep σ)).finrank_eq,
        Module.finrank_pi_fintype] at hfin_eq
      rw [← hfin_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(intertwinerPiEquiv σ (σ i)).finrank_eq, Module.finrank_pi_fintype]
    have hdiag_ge : m ≤ ∑ i : Fin m, ∑ j : Fin m,
        Module.finrank K (Representation.IntertwiningMap (σ i) (σ j)) := by
      calc m = ∑ _i : Fin m, 1 := by simp
        _ ≤ ∑ i : Fin m, ∑ j : Fin m,
          Module.finrank K (Representation.IntertwiningMap (σ i) (σ j)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hself : Module.finrank K (Representation.IntertwiningMap (σ i) (σ i)) = 1 :=
            finrank_intertwiner_irred_self (hσ_irred i)
          rw [← hself]
          exact Finset.single_le_sum
            (f := fun j => Module.finrank K (Representation.IntertwiningMap (σ i) (σ j)))
            (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have hm_ne0 : m ≠ 0 := by
      intro hm0
      subst hm0
      simp at hsum_eq
    have hm1 : m = 1 := by omega
    subst hm1
    let e1 : (∀ j : Fin 1, Fin (d j) → K) ≃ₗ[K] (Fin (d 0) → K) :=
      { toFun := fun f => f 0
        invFun := fun v j => finCastLinearEquiv K (congrArg d (Subsingleton.elim 0 j)) v
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun f => funext fun j => by fin_cases j; funext k; rfl
        right_inv := fun v => funext fun k => rfl }
    have hiso0 : IsIsoRep (piGroupRep σ) (σ 0) := ⟨mkEquivRep e1 fun _ _ => rfl⟩
    exact isIrredGroupRep_of_iso (isIsoGroupRep_symm (isIsoGroupRep_trans hiso hiso0))
      (hσ_irred 0)

private def intertwiner_conjTwist_doubleCoset_equiv {K : Type u} {G : Type v} {W : Type w}
    [Field K] [Group G] [AddCommGroup W] [Module K W]
    (H : Subgroup G) (ρW : Representation K H W) {s s' : G} {h₁ h₂ : H}
    (hs : s' = h₁.val * s * h₂.val) :
    Representation.IntertwiningMap (resRep ((conjSub H s).subgroupOf H) ρW)
        (conjTwistRep H H s ρW) ≃ₗ[K]
      Representation.IntertwiningMap (resRep ((conjSub H s').subgroupOf H) ρW)
        (conjTwistRep H H s' ρW) := by
  let I := (conjSub H s).subgroupOf H
  let I' := (conjSub H s').subgroupOf H
  have hmem : ∀ k : I', h₁.val⁻¹ * k.val.val * h₁.val ∈ conjSub H s := by
    intro k
    rw [mem_conjSub_iff]
    have heq : s⁻¹ * (h₁.val⁻¹ * k.val.val * h₁.val) * s =
        h₂.val * (s'⁻¹ * k.val.val * s') * h₂.val⁻¹ := by rw [hs]; group
    rw [heq]
    exact H.mul_mem (H.mul_mem h₂.property ((mem_conjSub_iff H s' k.val.val).mp k.property))
      (H.inv_mem h₂.property)
  have hmem' : ∀ k : I, h₁.val * k.val.val * h₁.val⁻¹ ∈ conjSub H s' := by
    intro k
    rw [mem_conjSub_iff]
    have heq : s'⁻¹ * (h₁.val * k.val.val * h₁.val⁻¹) * s' =
        h₂.val⁻¹ * (s⁻¹ * k.val.val * s) * h₂.val := by rw [hs]; group
    rw [heq]
    exact H.mul_mem (H.mul_mem (H.inv_mem h₂.property) ((mem_conjSub_iff H s k.val.val).mp
      k.property)) h₂.property
  exact
    { toFun := fun T =>
        { toLinearMap := (ρW h₂⁻¹).comp (T.toLinearMap.comp (ρW h₁⁻¹))
          isIntertwining' := fun k => LinearMap.ext fun w => by
            let k0 : I := ⟨h₁⁻¹ * k.val * h₁, hmem k⟩
            have hact1 : (ρW h₁⁻¹) ((resRep I' ρW) k w) =
                (resRep I ρW) k0 (ρW h₁⁻¹ w) := by
              change ρW h₁⁻¹ (ρW k.val w) = ρW (h₁⁻¹ * k.val * h₁) (ρW h₁⁻¹ w)
              rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
              refine congrFun (congrArg DFunLike.coe (congrArg ρW (Subtype.ext ?_))) w
              change h₁.val⁻¹ * k.val.val = h₁.val⁻¹ * k.val.val * h₁.val * h₁.val⁻¹; group
            change ρW h₂⁻¹ (T.toLinearMap (ρW h₁⁻¹ ((resRep I' ρW) k w))) =
              (conjTwistRep H H s' ρW) k (ρW h₂⁻¹ (T.toLinearMap (ρW h₁⁻¹ w)))
            rw [hact1, intertwiner_map_act T]
            change ρW h₂⁻¹ (ρW ⟨s⁻¹ * (h₁.val⁻¹ * k.val.val * h₁.val) * s,
              (mem_conjSub_iff H s _).mp (hmem k)⟩ _) =
              ρW ⟨s'⁻¹ * k.val.val * s', (mem_conjSub_iff H s' _).mp k.property⟩ (ρW h₂⁻¹ _)
            rw [← mul_apply_eq_comp (ρW h₂⁻¹),
              ← mul_apply_eq_comp (ρW ⟨s'⁻¹ * k.val.val * s',
                (mem_conjSub_iff H s' _).mp k.property⟩),
              ← map_mul, ← map_mul]
            refine congrFun (congrArg DFunLike.coe (congrArg ρW (Subtype.ext ?_))) _
            set kv : G := k.val.val
            change h₂.val⁻¹ * (s⁻¹ * (h₁.val⁻¹ * kv * h₁.val) * s) =
              (s'⁻¹ * kv * s') * h₂.val⁻¹
            rw [hs]; group }
      invFun := fun T =>
        { toLinearMap := (ρW h₂).comp (T.toLinearMap.comp (ρW h₁))
          isIntertwining' := fun k => LinearMap.ext fun w => by
            let k0 : I' := ⟨h₁ * k.val * h₁⁻¹, hmem' k⟩
            have hact1 : (ρW h₁) ((resRep I ρW) k w) =
                (resRep I' ρW) k0 (ρW h₁ w) := by
              change ρW h₁ (ρW k.val w) = ρW (h₁ * k.val * h₁⁻¹) (ρW h₁ w)
              rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
              refine congrFun (congrArg DFunLike.coe (congrArg ρW (Subtype.ext ?_))) w
              change h₁.val * k.val.val = h₁.val * k.val.val * h₁.val⁻¹ * h₁.val; group
            change ρW h₂ (T.toLinearMap (ρW h₁ ((resRep I ρW) k w))) =
              (conjTwistRep H H s ρW) k (ρW h₂ (T.toLinearMap (ρW h₁ w)))
            rw [hact1, intertwiner_map_act T]
            change ρW h₂ (ρW ⟨s'⁻¹ * (h₁.val * k.val.val * h₁.val⁻¹) * s',
              (mem_conjSub_iff H s' _).mp (hmem' k)⟩ _) =
              ρW ⟨s⁻¹ * k.val.val * s, (mem_conjSub_iff H s _).mp k.property⟩ (ρW h₂ _)
            rw [← mul_apply_eq_comp (ρW h₂),
              ← mul_apply_eq_comp (ρW ⟨s⁻¹ * k.val.val * s, (mem_conjSub_iff H s _).mp k.property⟩),
              ← map_mul, ← map_mul]
            refine congrFun (congrArg DFunLike.coe (congrArg ρW (Subtype.ext ?_))) _
            change h₂.val * (s'⁻¹ * (h₁.val * k.val.val * h₁.val⁻¹) * s') =
              (s⁻¹ * k.val.val * s) * h₂.val
            rw [hs]; group }
      map_add' := fun T₁ T₂ => Representation.IntertwiningMap.ext (by
        apply LinearMap.ext; intro w
        change ρW h₂⁻¹ (T₁.toLinearMap (ρW h₁⁻¹ w) + T₂.toLinearMap (ρW h₁⁻¹ w)) = _
        rw [map_add]; rfl)
      map_smul' := fun c T => Representation.IntertwiningMap.ext (by
        apply LinearMap.ext; intro w
        change ρW h₂⁻¹ (c • T.toLinearMap (ρW h₁⁻¹ w)) = _
        rw [map_smul]; rfl)
      left_inv := fun T => Representation.IntertwiningMap.ext (by
        apply LinearMap.ext; intro w
        change ρW h₂ (ρW h₂⁻¹ (T.toLinearMap (ρW h₁⁻¹ (ρW h₁ w)))) = T.toLinearMap w
        rw [← mul_apply_eq_comp (ρW h₂), ← map_mul, mul_inv_cancel, map_one,
          ← mul_apply_eq_comp (ρW h₁⁻¹), ← map_mul, inv_mul_cancel, map_one]; rfl)
      right_inv := fun T => Representation.IntertwiningMap.ext (by
        apply LinearMap.ext; intro w
        change ρW h₂⁻¹ (ρW h₂ (T.toLinearMap (ρW h₁ (ρW h₁⁻¹ w)))) = T.toLinearMap w
        rw [← mul_apply_eq_comp (ρW h₂⁻¹), ← map_mul, inv_mul_cancel, map_one,
          ← mul_apply_eq_comp (ρW h₁), ← map_mul, mul_inv_cancel, map_one]; rfl) }

private theorem subsingleton_intertwiner_iff_no_subiso {K : Type u} {G : Type v} {V : Type w}
    [Field K] [Group G] [Fintype G] (hcard : (Fintype.card G : K) ≠ 0)
    [AddCommGroup V] [Module K V]
    (ρ₁ ρ₂ : Representation K G V) :
    Subsingleton (Representation.IntertwiningMap ρ₁ ρ₂) ↔
      ∀ (U₁ U₂ : Submodule K V)
        (hU₁ : ∀ g : G, ∀ u ∈ U₁, ρ₁ g u ∈ U₁),
        (∀ g : G, ∀ u ∈ U₂, ρ₂ g u ∈ U₂) →
        U₁ ≠ ⊥ →
        ¬ ∃ e : U₁ ≃ₗ[K] U₂, ∀ (g : G) (u : U₁),
          (e ⟨ρ₁ g u.val, hU₁ g u.val u.property⟩).val = ρ₂ g (e u).val := by
  constructor
  · intro hsub U₁ U₂ hU₁ _ hne ⟨e, he⟩
    obtain ⟨U₁', hU₁', hcompl⟩ := maschke_exists_invariant_compl hcard ρ₁ U₁ hU₁
    let eC := Submodule.prodEquivOfIsCompl U₁ U₁' hcompl
    let π : V →ₗ[K] U₁ := (LinearMap.fst K U₁ U₁').comp eC.symm.toLinearMap
    let π' : V →ₗ[K] U₁' := (LinearMap.snd K U₁ U₁').comp eC.symm.toLinearMap
    have hsplit : ∀ v : V, (π v).val + (π' v).val = v := fun v => eC.apply_symm_apply v
    have hπ_left : ∀ u : U₁, π u.val = u := fun u => by
      have heq : eC (u, 0) = u.val := by change u.val + 0 = u.val; rw [add_zero]
      have hsym : eC.symm u.val = (u, 0) := by rw [← heq, eC.symm_apply_apply]
      change (eC.symm u.val).fst = u
      rw [hsym]
    have hπ_right : ∀ u' : U₁', π u'.val = 0 := fun u' => by
      have heq : eC (0, u') = u'.val := by change 0 + u'.val = u'.val; rw [zero_add]
      have hsym : eC.symm u'.val = (0, u') := by rw [← heq, eC.symm_apply_apply]
      change (eC.symm u'.val).fst = 0
      rw [hsym]
    let T : Representation.IntertwiningMap ρ₁ ρ₂ :=
      { toLinearMap := U₂.subtype.comp (e.toLinearMap.comp π)
        isIntertwining' := fun g => LinearMap.ext fun v => by
          have hπ_act : π (ρ₁ g v) = ⟨ρ₁ g (π v).val, hU₁ g _ (π v).property⟩ := by
            conv_lhs => rw [← hsplit v, map_add, map_add]
            rw [hπ_left ⟨ρ₁ g (π v).val, hU₁ g _ (π v).property⟩,
              hπ_right ⟨ρ₁ g (π' v).val, hU₁' g _ (π' v).property⟩, add_zero]
          change (e (π (ρ₁ g v))).val = ρ₂ g (e (π v)).val
          rw [hπ_act, he g (π v)] }
    have hT0 : T = 0 := Subsingleton.elim T 0
    apply hne
    rw [Submodule.eq_bot_iff]
    intro u hu
    have hval := LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap hT0) u
    change (e (π u)).val = 0 at hval
    rw [hπ_left ⟨u, hu⟩] at hval
    have heu : e ⟨u, hu⟩ = 0 := Subtype.ext hval
    exact congrArg Subtype.val ((map_eq_zero_iff e e.injective).mp heu)
  · intro hno
    refine ⟨fun T₁ T₂ => ?_⟩
    by_contra hne
    let T := T₁ - T₂
    have hTne : T ≠ 0 := sub_ne_zero.mpr hne
    have hker_inv : ∀ g : G, ∀ v ∈ LinearMap.ker T.toLinearMap,
        ρ₁ g v ∈ LinearMap.ker T.toLinearMap := by
      intro g v hv
      rw [LinearMap.mem_ker] at hv ⊢
      rw [intertwiner_map_act T, hv, map_zero]
    obtain ⟨U₁, hU₁, hcompl⟩ :=
      maschke_exists_invariant_compl hcard ρ₁ (LinearMap.ker T.toLinearMap) hker_inv
    let U₂ := LinearMap.range T.toLinearMap
    have hU₂ : ∀ g : G, ∀ w ∈ U₂, ρ₂ g w ∈ U₂ := by
      rintro g _ ⟨v, rfl⟩; exact ⟨ρ₁ g v, intertwiner_map_act T g v⟩
    have hU₁_ne : U₁ ≠ ⊥ := by
      intro hbot
      apply hTne
      apply Representation.IntertwiningMap.ext
      apply LinearMap.ext; intro v
      have hv_top : v ∈ LinearMap.ker T.toLinearMap := by
        have htop : LinearMap.ker T.toLinearMap = ⊤ := by
          rw [← sup_bot_eq (LinearMap.ker T.toLinearMap), ← hbot, hcompl.sup_eq_top]
        exact htop ▸ Submodule.mem_top
      exact LinearMap.mem_ker.mp hv_top
    let f : U₁ →ₗ[K] U₂ :=
      { toFun := fun u => ⟨T.toLinearMap u.val, ⟨u.val, rfl⟩⟩
        map_add' := fun _ _ => Subtype.ext (map_add T.toLinearMap _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul T.toLinearMap _ _) }
    have hfbij : Function.Bijective f := by
      constructor
      · intro u₁ u₂ heq
        have hsub : u₁.val - u₂.val ∈ LinearMap.ker T.toLinearMap := by
          rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
          exact congrArg Subtype.val heq
        have hmem1 : u₁.val - u₂.val ∈ U₁ := U₁.sub_mem u₁.property u₂.property
        have h0 : u₁.val - u₂.val = 0 := by
          have : u₁.val - u₂.val ∈ LinearMap.ker T.toLinearMap ⊓ U₁ := ⟨hsub, hmem1⟩
          rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at this
        exact Subtype.ext (sub_eq_zero.mp h0)
      · rintro ⟨_, v, rfl⟩
        let eC := Submodule.prodEquivOfIsCompl (LinearMap.ker T.toLinearMap) U₁ hcompl
        let p := eC.symm v
        have hv : p.fst.val + p.snd.val = v := eC.apply_symm_apply v
        refine ⟨p.snd, Subtype.ext ?_⟩
        change T.toLinearMap p.snd.val = T.toLinearMap v
        conv_rhs => rw [← hv, map_add]
        have hk0 : T.toLinearMap p.fst.val = 0 := LinearMap.mem_ker.mp p.fst.property
        rw [hk0, zero_add]
    exact hno U₁ U₂ hU₁ hU₂ hU₁_ne ⟨LinearEquiv.ofBijective f hfbij,
      fun g u => intertwiner_map_act T g u.val⟩

end Part2IrredPrivate

/-- **Mackey's (1951) Irreducibility Criterion (`iff`)** across every algebraically closed field
`K` with `(|G| : K) ≠ 0`, in both intertwiner-vanishing and disjoint-subrepresentation forms. -/
theorem mackey_irreducibility_iff {K : Type u} {G : Type v} {W : Type w}
    [Field K] [IsAlgClosed K] [Group G] [Fintype G] (hcard : (Fintype.card G : K) ≠ 0)
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (H : Subgroup G) (ρW : Representation K H W) :
    ((Representation.coind H.subtype ρW).IsIrreducible ↔
      ρW.IsIrreducible ∧
        ∀ s : G, s ∉ H →
          Subsingleton (Representation.IntertwiningMap
            (ρW.comp ((H.map (MulAut.conj s)).subgroupOf H).subtype)
            (conjTwistRep H H s ρW))) ∧
    ((Representation.coind H.subtype ρW).IsIrreducible ↔
      ρW.IsIrreducible ∧
        ∀ s : G, s ∉ H →
          let I : Subgroup H := (H.map (MulAut.conj s)).subgroupOf H
          ∀ (U₁ U₂ : Submodule K W)
            (hU₁ : ∀ k : I, ∀ u ∈ U₁, (ρW.comp I.subtype) k u ∈ U₁),
            (∀ k : I, ∀ u ∈ U₂, (conjTwistRep H H s ρW) k u ∈ U₂) →
            U₁ ≠ ⊥ →
            ¬ ∃ e : U₁ ≃ₗ[K] U₂, ∀ (k : I) (u : U₁),
              (e ⟨(ρW.comp I.subtype) k u.val, hU₁ k u.val u.property⟩).val =
                (conjTwistRep H H s ρW) k (e u).val) := by
  let instDecH : DecidablePred (· ∈ H) := Classical.decPred _
  have : FiniteDimensional K (coindSpace H ρW) :=
    (indRepSpaceEquivFun H ρW).symm.finiteDimensional
  have hH_card : (Fintype.card H : K) ≠ 0 := subgroup_card_ne_zero hcard H
  have hsub_iff : ∀ s : G,
      Subsingleton (Representation.IntertwiningMap
        (resRep ((conjSub H s).subgroupOf H) ρW) (conjTwistRep H H s ρW)) ↔
      let I : Subgroup H := (conjSub H s).subgroupOf H
      ∀ (U₁ U₂ : Submodule K W)
        (hU₁ : ∀ k : I, ∀ u ∈ U₁, (resRep I ρW) k u ∈ U₁),
        (∀ k : I, ∀ u ∈ U₂, (conjTwistRep H H s ρW) k u ∈ U₂) →
        U₁ ≠ ⊥ →
        ¬ ∃ e : U₁ ≃ₗ[K] U₂, ∀ (k : I) (u : U₁),
          (e ⟨(resRep I ρW) k u.val, hU₁ k u.val u.property⟩).val =
            (conjTwistRep H H s ρW) k (e u).val := by
    intro s
    let I : Subgroup H := (conjSub H s).subgroupOf H
    let instDecI : DecidablePred (· ∈ I) := Classical.decPred _
    have hI_card : (Fintype.card I : K) ≠ 0 := subgroup_card_ne_zero hH_card I
    exact subsingleton_intertwiner_iff_no_subiso hI_card (resRep I ρW) (conjTwistRep H H s ρW)
  have hmain : Representation.IsIrreducible (coindRep H ρW) ↔
      Representation.IsIrreducible ρW ∧
        ∀ s : G, s ∉ H →
          Subsingleton (Representation.IntertwiningMap
            (resRep ((conjSub H s).subgroupOf H) ρW) (conjTwistRep H H s ρW)) := by
    obtain ⟨⟨k, s, hs⟩, hmackey⟩ := mackey_double_coset_decomposition H H ρW
    have hM := hmackey s hs
    have hend_equiv : Representation.IntertwiningMap (coindRep H ρW) (coindRep H ρW) ≃ₗ[K]
        (∀ i : Fin k, Representation.IntertwiningMap
          (resRep ((conjSub H (s i)).subgroupOf H) ρW) (conjTwistRep H H (s i) ρW)) :=
      (frobeniusReciprocityLeft H ρW (coindRep H ρW)).trans <|
        (intertwinerCongrEquiv (isIsoGroupRep_refl ρW) hM).trans <|
          (intertwinerPiEquiv _ ρW).trans <|
            LinearEquiv.piCongrRight fun i =>
              frobeniusReciprocityRight ((conjSub H (s i)).subgroupOf H) ρW
                (conjTwistRep H H (s i) ρW)
    obtain ⟨i₀, l₀, h₀, h1_eq⟩ := hs.left 1
    have hs_i0_mem : s i₀ ∈ H := by
      have heq : s i₀ = l₀.val⁻¹ * h₀.val⁻¹ := by
        have := congrArg (fun z => l₀.val⁻¹ * z * h₀.val⁻¹) h1_eq
        simpa [mul_assoc] using this.symm
      rw [heq]
      exact H.mul_mem (H.inv_mem l₀.property) (H.inv_mem h₀.property)
    have hsi_not_mem : ∀ i : Fin k, i ≠ i₀ → s i ∉ H := by
      intro i hne hmem
      apply hne
      exact hs.right i i₀ 1 1 (⟨s i, hmem⟩⁻¹) (⟨s i₀, hs_i0_mem⟩⁻¹) (by simp)
    have hi0_equiv : Representation.IntertwiningMap
        (resRep ((conjSub H (s i₀)).subgroupOf H) ρW) (conjTwistRep H H (s i₀) ρW) ≃ₗ[K]
        Representation.IntertwiningMap ρW ρW := by
      have h1 : (1 : G) = (1 : H).val * s i₀ * (⟨s i₀, hs_i0_mem⟩⁻¹ : H).val := by simp
      let eStep1 := intertwiner_conjTwist_doubleCoset_equiv H ρW h1
      let eStep2 : Representation.IntertwiningMap
          (resRep ((conjSub H 1).subgroupOf H) ρW) (conjTwistRep H H 1 ρW) ≃ₗ[K]
          Representation.IntertwiningMap ρW ρW :=
        { toFun := fun T =>
            { toLinearMap := T.toLinearMap
              isIntertwining' := fun h => LinearMap.ext fun w => by
                have hmem1 : h.val ∈ conjSub H 1 := by
                  rw [mem_conjSub_iff]; simp [h.property]
                have hact := intertwiner_map_act T ⟨h, hmem1⟩ w
                simpa [resRep, conjTwistRep] using hact }
          invFun := fun T =>
            { toLinearMap := T.toLinearMap
              isIntertwining' := fun k => LinearMap.ext fun w => by
                have hact := intertwiner_map_act T k.val w
                simpa [resRep, conjTwistRep] using hact }
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => Representation.IntertwiningMap.ext rfl
          right_inv := fun _ => Representation.IntertwiningMap.ext rfl }
      exact eStep1.trans eStep2
    have hfin_sum : Module.finrank K (Representation.IntertwiningMap (coindRep H ρW) (coindRep H
      ρW)) =
        Module.finrank K (Representation.IntertwiningMap ρW ρW) +
          ∑ i ∈ Finset.univ.erase i₀, Module.finrank K (Representation.IntertwiningMap
            (resRep ((conjSub H (s i)).subgroupOf H) ρW)
            (conjTwistRep H H (s i) ρW)) := by
      rw [hend_equiv.finrank_eq, Module.finrank_pi_fintype,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hi0_equiv.finrank_eq]
    rw [isIrredGroupRep_iff_finrank_end_eq_one hcard (coindRep H ρW),
      isIrredGroupRep_iff_finrank_end_eq_one hH_card ρW, hfin_sum]
    constructor
    · intro hsum1
      have hW_ne0 : Module.finrank K (Representation.IntertwiningMap ρW ρW) ≠ 0 := by
        intro h0
        have hsub : Subsingleton (Representation.IntertwiningMap ρW ρW) :=
          Module.finrank_zero_iff.mp h0
        have hid0 : Representation.IntertwiningMap.id ρW = 0 :=
          Subsingleton.elim _ _
        have hWsub : Subsingleton W := ⟨fun w₁ w₂ => by
          have h1 : w₁ = 0 :=
            LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap hid0) w₁
          have h2 : w₂ = 0 :=
            LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap hid0) w₂
          exact h1.trans h2.symm⟩
        have hInd_sub : Subsingleton (coindSpace H ρW) := ⟨fun f₁ f₂ =>
          Subtype.ext (funext fun g => Subsingleton.elim _ _)⟩
        have hEnd_sub : Subsingleton (Representation.IntertwiningMap (coindRep H ρW) (coindRep H
          ρW)) :=
          ⟨fun T₁ T₂ => Representation.IntertwiningMap.ext (LinearMap.ext fun _ =>
            Subsingleton.elim _ _)⟩
        have hend0 : Module.finrank K
            (Representation.IntertwiningMap (coindRep H ρW) (coindRep H ρW)) = 0 :=
          Module.finrank_zero_of_subsingleton
        rw [hfin_sum] at hend0
        omega
      have hW1 : Module.finrank K (Representation.IntertwiningMap ρW ρW) = 1 := by omega
      have hrest0 : ∑ i ∈ Finset.univ.erase i₀, Module.finrank K (Representation.IntertwiningMap
          (resRep ((conjSub H (s i)).subgroupOf H) ρW)
          (conjTwistRep H H (s i) ρW)) = 0 := by omega
      refine ⟨hW1, fun g hg => ?_⟩
      obtain ⟨i, l, h, heq⟩ := hs.left g
      have hne : i ≠ i₀ := by
        intro hi
        subst hi
        apply hg
        rw [heq]
        exact H.mul_mem (H.mul_mem l.property hs_i0_mem) h.property
      have hfi0 : Module.finrank K (Representation.IntertwiningMap
          (resRep ((conjSub H (s i)).subgroupOf H) ρW)
          (conjTwistRep H H (s i) ρW)) = 0 :=
        (Finset.sum_eq_zero_iff.mp hrest0) i (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)
      have hfg0 : Module.finrank K (Representation.IntertwiningMap
          (resRep ((conjSub H g).subgroupOf H) ρW) (conjTwistRep H H g ρW)) = 0 := by
        rw [← (intertwiner_conjTwist_doubleCoset_equiv H ρW heq).finrank_eq, hfi0]
      exact Module.finrank_zero_iff.mp hfg0
    · rintro ⟨hW1, hall⟩
      rw [hW1]
      have hrest0 : ∑ i ∈ Finset.univ.erase i₀, Module.finrank K (Representation.IntertwiningMap
          (resRep ((conjSub H (s i)).subgroupOf H) ρW)
          (conjTwistRep H H (s i) ρW)) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hsub := hall (s i) (hsi_not_mem i (Finset.mem_erase.mp hi).left)
        exact Module.finrank_zero_of_subsingleton
      rw [hrest0, add_zero]
  refine ⟨hmain, hmain.trans ?_⟩
  exact and_congr Iff.rfl (forall_congr' fun s => imp_congr_right fun _ => hsub_iff s)


/-! ### 3. Frobenius `dim V ∣ |G|`, Frobenius–Schur indicator (`D_8` vs `Q_8`), & Burnside–Brauer -/

section Part3SpectralPrivate

open scoped Polynomial

private theorem roots_X_pow_sub_one_props {K : Type u} [Field K] [DecidableEq K]
    [CharZero K] [IsAlgClosed K] {m : ℕ} (hm : 1 ≤ m) :
    let P : K[X] := (Polynomial.X : K[X]) ^ m - 1
    P.Monic ∧ P.natDegree = m ∧ P.roots.Nodup ∧ P.roots.toFinset.card = m ∧
    ∀ μ : K, μ ∈ P.roots.toFinset ↔ μ ^ m = 1 := by
  intro P
  have hP_eq : P = Polynomial.X ^ m - Polynomial.C (1 : K) := by simp [P]
  have hP_mon : P.Monic := hP_eq ▸ Polynomial.monic_X_pow_sub_C 1 (by omega)
  have hP_deg : P.natDegree = m := by rw [hP_eq]; exact Polynomial.natDegree_X_pow_sub_C (1 : K)
  have hP_ne : P ≠ 0 := hP_mon.ne_zero
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hP_nodup : P.roots.Nodup :=
    Polynomial.nodup_roots (hP_eq ▸ Polynomial.separable_X_pow_sub_C (1 : K) hmK one_ne_zero)
  have hcard : P.roots.toFinset.card = m := by
    rw [Multiset.toFinset_card_of_nodup hP_nodup, IsAlgClosed.card_roots_eq_natDegree, hP_deg]
  have hmem : ∀ μ : K, μ ∈ P.roots.toFinset ↔ μ ^ m = 1 := fun μ => by
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def, P,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero]
  exact ⟨hP_mon, hP_deg, hP_nodup, hcard, hmem⟩


private theorem finite_order_spectral_decomp {K : Type u} {V : Type*} [Field K] [DecidableEq K]
    [CharZero K] [IsAlgClosed K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {m : ℕ} (hm : 1 ≤ m) (T : V →ₗ[K] V) (hTm : T ^ m = 1) :
    let R_m : Finset K := ((Polynomial.X : K[X]) ^ m - 1).roots.toFinset
    (∀ μ ∈ R_m, μ ^ m = 1) ∧
    (∑ μ ∈ R_m, Module.finrank K (LinearMap.ker (T - μ • LinearMap.id)) = Module.finrank K V) ∧
    (LinearMap.trace K V T =
      ∑ μ ∈ R_m, (Module.finrank K (LinearMap.ker (T - μ • LinearMap.id)) : K) * μ) ∧
    ((∀ μ ∈ R_m, μ ≠ 1 → Module.finrank K (LinearMap.ker (T - μ • LinearMap.id)) = 0) →
      T = LinearMap.id) := by
  let P : K[X] := (Polynomial.X : K[X]) ^ m - 1
  obtain ⟨hP_mon, hP_deg, hP_nodup, hRm_card, hmem_Rm⟩ := roots_X_pow_sub_one_props (K := K) hm
  have hP_ne : P ≠ 0 := hP_mon.ne_zero
  let R_m : Finset K := P.roots.toFinset
  have hP_prod : (∏ μ ∈ R_m, (Polynomial.X - Polynomial.C μ)) = P := by
    have h1 := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP_mon
      IsAlgClosed.card_roots_eq_natDegree
    have hval : R_m.val = P.roots := by
      dsimp only [R_m]
      rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hP_nodup]
    change (R_m.val.map fun μ => Polynomial.X - Polynomial.C μ).prod = P
    rw [hval]
    exact h1
  -- Lagrange interpolation polynomials `L_μ` on `R_m`.
  let L (μ : K) : K[X] :=
    ∏ ν ∈ R_m.erase μ, Polynomial.C (μ - ν)⁻¹ * (Polynomial.X - Polynomial.C ν)
  have hL_self : ∀ μ ∈ R_m, (L μ).eval μ = 1 := by
    intro μ _
    dsimp only [L]
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_one fun ν hν => ?_
    have hne : μ - ν ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hν).left.symm
    simp [hne]
  have hL_other : ∀ μ ∈ R_m, ∀ ν ∈ R_m, ν ≠ μ → (L μ).eval ν = 0 := by
    intro μ _ ν hν hne
    dsimp only [L]
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hν⟩) ?_
    simp
  have hL_deg : ∀ μ ∈ R_m, (L μ).natDegree < m := by
    intro μ hμ
    dsimp only [L]
    have hle : (∏ ν ∈ R_m.erase μ,
        (Polynomial.C (μ - ν)⁻¹ * (Polynomial.X - Polynomial.C ν))).natDegree ≤
        ∑ ν ∈ R_m.erase μ, (Polynomial.C (μ - ν)⁻¹ * (Polynomial.X - Polynomial.C ν)).natDegree :=
      Polynomial.natDegree_prod_le _ _
    have hterm : ∀ ν ∈ R_m.erase μ,
        (Polynomial.C (μ - ν)⁻¹ * (Polynomial.X - Polynomial.C ν)).natDegree ≤ 1 := fun ν _ =>
      (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_sub_C])
    have hsum_le : (∑ ν ∈ R_m.erase μ,
        (Polynomial.C (μ - ν)⁻¹ * (Polynomial.X - Polynomial.C ν)).natDegree) ≤
        (R_m.erase μ).card := by
      calc _ ≤ ∑ _ν ∈ R_m.erase μ, 1 := Finset.sum_le_sum hterm
        _ = (R_m.erase μ).card := by simp
    have hcard_erase : (R_m.erase μ).card = m - 1 := by
      rw [Finset.card_erase_of_mem hμ, hRm_card]
    omega
  have hL_sum : (∑ μ ∈ R_m, L μ) = 1 := by
    let Q : K[X] := (∑ μ ∈ R_m, L μ) - 1
    by_contra hne
    have hQ_ne : Q ≠ 0 := sub_ne_zero.mpr hne
    have hQ_roots : R_m ⊆ Q.roots.toFinset := by
      intro ν hν
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
      dsimp only [Q]
      rw [Polynomial.eval_sub, show (∑ μ ∈ R_m, L μ).eval ν = ∑ μ ∈ R_m, (L μ).eval ν from
          map_sum (Polynomial.evalRingHom ν) L R_m, Polynomial.eval_one, Finset.sum_eq_single ν]
      · rw [hL_self ν hν, sub_self]
      · intro μ hμ hμν; exact hL_other μ hμ ν hν hμν.symm
      · intro hnot; exact absurd hν hnot
    have hcard_le : m ≤ Q.natDegree := by
      calc m = R_m.card := hRm_card.symm
        _ ≤ Q.roots.toFinset.card := Finset.card_le_card hQ_roots
        _ ≤ Q.roots.card := Multiset.toFinset_card_le _
        _ ≤ Q.natDegree := Polynomial.card_roots' Q
    have hQ_lt : Q.natDegree < m := by
      have hsum_lt : (∑ μ ∈ R_m, L μ).natDegree < m := by
        have hlt_all : ∀ μ ∈ R_m, (L μ).natDegree < m := hL_deg
        by_cases hs : (∑ μ ∈ R_m, L μ) = 0
        · rw [hs, Polynomial.natDegree_zero]; omega
        · exact (Polynomial.natDegree_sum_le R_m L).trans_lt
            ((Finset.sup_lt_iff (by omega : 0 < m)).mpr hlt_all)
      dsimp only [Q]
      rw [sub_eq_add_neg]
      exact (Polynomial.natDegree_add_le _ _).trans_lt
        (max_lt hsum_lt (by rw [Polynomial.natDegree_neg, Polynomial.natDegree_one]; omega))
    omega
  -- Evaluate at `T` via `Polynomial.aeval T : K[X] →ₐ[K] Module.End K V`.
  have hPT : Polynomial.aeval T P = 0 := by
    dsimp only [P]
    rw [map_sub, map_pow, Polynomial.aeval_X, map_one, hTm, sub_self]
  let E (μ : K) : V →ₗ[K] V := Polynomial.aeval T (L μ)
  have hE_sum : (∑ μ ∈ R_m, E μ) = LinearMap.id := by
    have h := congrArg (Polynomial.aeval T) hL_sum
    rw [map_sum, map_one, Module.End.one_eq_id] at h
    exact h
  have hE_eig : ∀ μ ∈ R_m, (T - μ • LinearMap.id).comp (E μ) = 0 := by
    intro μ hμ
    have hmul : (Polynomial.X - Polynomial.C μ) * L μ =
        Polynomial.C (∏ ν ∈ R_m.erase μ, (μ - ν)⁻¹) * P := by
      dsimp only [L]
      rw [Finset.prod_mul_distrib, ← map_prod, ← mul_assoc,
        mul_comm (Polynomial.X - Polynomial.C μ), mul_assoc,
        Finset.mul_prod_erase R_m (fun ν => Polynomial.X - Polynomial.C ν) hμ, hP_prod]
    have h := congrArg (Polynomial.aeval T) hmul
    rw [map_mul, map_mul, hPT, mul_zero, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, Module.End.one_eq_id, Module.End.mul_eq_comp] at h
    exact h
  have hE_mul : ∀ μ ∈ R_m, ∀ ν ∈ R_m, (E μ).comp (E ν) = if μ = ν then E μ else 0 := by
    intro μ hμ ν hν
    have hTE : ∀ (q : K[X]), (Polynomial.aeval T q).comp (E ν) = (q.eval ν) • E ν := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ ih₁ ih₂ =>
        rw [map_add, LinearMap.add_comp, ih₁, ih₂, Polynomial.eval_add, add_smul]
      | monomial k a =>
        have hTk : (T ^ k).comp (E ν) = (ν ^ k) • E ν := by
          induction k with
          | zero => simp [Module.End.one_eq_id]
          | succ k ihk =>
            rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_assoc, ihk, LinearMap.comp_smul,
              pow_succ']
            have hT1 : T.comp (E ν) = ν • E ν := by
              have h0 := hE_eig ν hν
              rw [LinearMap.sub_comp, LinearMap.smul_comp, LinearMap.id_comp, sub_eq_zero] at h0
              exact h0
            rw [hT1, smul_smul, mul_comm]
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
          Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, Module.End.one_eq_id,
          Module.End.mul_eq_comp, LinearMap.smul_comp, LinearMap.id_comp, LinearMap.smul_comp,
          hTk, smul_smul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X]
    rw [hTE (L μ)]
    by_cases hμν : μ = ν
    · subst hμν
      rw [ite_eq_left rfl, hL_self μ hμ, one_smul]
    · rw [ite_eq_right hμν, hL_other μ hμ ν hν (Ne.symm hμν), zero_smul]
  -- `range (E μ) = ker (T - μ • id)` and `V ≃ₗ ∏ μ : R_m, ker (T - μ • id)`.
  have hrange_eq_ker : ∀ μ ∈ R_m, LinearMap.range (E μ) = LinearMap.ker (T - μ • LinearMap.id) := by
    intro μ hμ
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker]
      exact LinearMap.congr_fun (hE_eig μ hμ) v
    · intro v hv
      have hTv : T v = μ • v := by
        have h0 := LinearMap.mem_ker.mp hv
        change T v - μ • v = 0 at h0
        exact sub_eq_zero.mp h0
      have hEv : ∀ ν ∈ R_m, E ν v = if ν = μ then v else 0 := by
        intro ν hν
        have hq : ∀ q : K[X], (Polynomial.aeval T q) v = q.eval μ • v := by
          intro q
          induction q using Polynomial.induction_on' with
          | add q₁ q₂ ih₁ ih₂ =>
            rw [map_add, LinearMap.add_apply, ih₁, ih₂, Polynomial.eval_add, add_smul]
          | monomial k a =>
            have hpow : (T ^ k) v = μ ^ k • v := by
              induction k with
              | zero => simp [Module.End.one_eq_id]
              | succ k ihk =>
                rw [pow_succ', mul_apply_eq_comp, ihk, map_smul, hTv, smul_smul, mul_comm,
                  pow_succ']
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
              Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, Module.End.one_eq_id,
              mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.id_apply, hpow, smul_smul,
              Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        dsimp only [E]
        rw [hq (L ν)]
        by_cases hνμ : ν = μ
        · subst hνμ; rw [ite_eq_left rfl, hL_self ν hν, one_smul]
        · rw [ite_eq_right hνμ, hL_other ν hν μ hμ (Ne.symm hνμ), zero_smul]
      exact ⟨v, by rw [hEv μ hμ, ite_eq_left rfl]⟩
  let eDec : V ≃ₗ[K] (∀ μ : R_m, LinearMap.ker (T - μ.val • LinearMap.id)) :=
    { toFun := fun v μ => ⟨E μ.val v, (hrange_eq_ker μ.val μ.property) ▸ ⟨v, rfl⟩⟩
      invFun := fun f => ∑ μ : R_m, (f μ).val
      map_add' := fun v₁ v₂ => funext fun μ => Subtype.ext (map_add (E μ.val) v₁ v₂)
      map_smul' := fun c v => funext fun μ => Subtype.ext (map_smul (E μ.val) c v)
      left_inv := fun v => by
        dsimp only
        rw [Finset.univ_eq_attach, Finset.sum_attach R_m (fun μ => E μ v), ← LinearMap.sum_apply,
          hE_sum]
        rfl
      right_inv := fun f => funext fun μ => Subtype.ext (by
        dsimp only
        rw [map_sum, Finset.sum_eq_single μ]
        · have hmem : (f μ).val ∈ LinearMap.range (E μ.val) :=
            (hrange_eq_ker μ.val μ.property).symm ▸ (f μ).property
          obtain ⟨w, hw⟩ := hmem
          rw [← hw, ← LinearMap.comp_apply,
            hE_mul μ.val μ.property μ.val μ.property, ite_eq_left rfl]
        · intro ν _ hνμ
          have hmem : (f ν).val ∈ LinearMap.range (E ν.val) :=
            (hrange_eq_ker ν.val ν.property).symm ▸ (f ν).property
          obtain ⟨w, hw⟩ := hmem
          rw [← hw, ← LinearMap.comp_apply, hE_mul μ.val μ.property ν.val ν.property,
            ite_eq_right (fun h => hνμ (Subtype.ext h.symm))]
          rfl
        · intro hnot; exact absurd (Finset.mem_univ μ) hnot) }
  have hfin_sum : ∑ μ ∈ R_m, Module.finrank K (LinearMap.ker (T - μ • LinearMap.id)) =
      Module.finrank K V := by
    rw [eDec.finrank_eq, Module.finrank_pi_fintype, Finset.univ_eq_attach,
      Finset.sum_attach R_m (fun μ => Module.finrank K (LinearMap.ker (T - μ • LinearMap.id)))]
  have htrace_eq : LinearMap.trace K V T =
      ∑ μ ∈ R_m, (Module.finrank K (LinearMap.ker (T - μ • LinearMap.id)) : K) * μ := by
    have hT_decomp : T = ∑ μ ∈ R_m, μ • E μ := by
      calc T = T.comp LinearMap.id := (LinearMap.comp_id T).symm
        _ = T.comp (∑ μ ∈ R_m, E μ) := by rw [hE_sum]
        _ = ∑ μ ∈ R_m, T.comp (E μ) := by
            apply LinearMap.ext; intro v
            simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
        _ = ∑ μ ∈ R_m, μ • E μ := Finset.sum_congr rfl fun μ hμ => by
            have h0 := hE_eig μ hμ
            rw [LinearMap.sub_comp, LinearMap.smul_comp, LinearMap.id_comp, sub_eq_zero] at h0
            exact h0
    conv_lhs => rw [hT_decomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    have hproj : LinearMap.IsProj (LinearMap.range (E μ)) (E μ) :=
      ⟨fun v => ⟨v, rfl⟩, fun v ⟨w, hw⟩ => by
        rw [← hw, ← LinearMap.comp_apply, hE_mul μ hμ μ hμ, ite_eq_left rfl]⟩
    rw [map_smul, smul_eq_mul, mul_comm, hproj.trace, hrange_eq_ker μ hμ]
  refine ⟨fun μ hμ => (hmem_Rm μ).mp hμ, hfin_sum, htrace_eq, fun hall => ?_⟩
  have h1_mem : (1 : K) ∈ R_m := (hmem_Rm 1).mpr (one_pow m)
  have hE1 : E 1 = LinearMap.id := by
    rw [← hE_sum, Finset.sum_eq_single 1]
    · intro μ hμ hμ1
      have hsub : Subsingleton (LinearMap.ker (T - μ • LinearMap.id)) :=
        Module.finrank_zero_iff.mp (hall μ hμ hμ1)
      apply LinearMap.ext; intro v
      have hmem : E μ v ∈ LinearMap.ker (T - μ • LinearMap.id) :=
        (hrange_eq_ker μ hμ) ▸ ⟨v, rfl⟩
      exact congrArg Subtype.val (Subsingleton.elim (⟨E μ v, hmem⟩ : _) 0)
    · intro hnot; exact absurd h1_mem hnot
  have h0 := hE_eig 1 h1_mem
  rw [hE1, LinearMap.comp_id, one_smul, sub_eq_zero] at h0
  exact h0


end Part3SpectralPrivate


/-- **Frobenius's (1896) Degree Divisibility Theorem:** over an algebraically closed field of
characteristic `0`, for every irreducible representation `ρ`, every normalized central character
`|Cl(g)| χ(g) / dim V` is an algebraic integer and `Module.finrank K V ∣ Fintype.card G`.
(Character integrality `∀ g, IsIntegral ℤ (ρ.character g)` is already provided by Mathlib's
`Representation.isIntegral_character`.) -/
theorem frobenius_irred_finrank_dvd_card {K : Type u} {G : Type v} {V : Type w}
    [Field K] [CharZero K] [IsAlgClosed K] [Group G] [Fintype G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Representation K G V) (hirr : ρ.IsIrreducible) :
    (∀ g : G,
      IsIntegral ℤ
        ((Nat.card (ConjClasses.mk g).carrier : K) * ρ.character g / (Module.finrank K V : K))) ∧
    Module.finrank K V ∣ Fintype.card G := by
  let instDecEqG := Classical.decEq G
  let instDecK := Classical.decEq K
  have hcard : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm_pos : 1 ≤ Fintype.card G := Fintype.card_pos
  have hchar_int : ∀ g : G, IsIntegral ℤ (ρ.character g) := Representation.isIntegral_character ρ
  -- Central class-sum operators `Z_C = ∑ x ∈ C, ρ x` are scalar multiples `ω_C • id`.
  have hd_ne : (Module.finrank K V : K) ≠ 0 := irred_finrank_ne_zero hcard hirr
  have hZ_scalar : ∀ C : conjClassesFinset G,
      ∃ ω : K, (∑ x ∈ C.val, ρ x) = ω • LinearMap.id := by
    intro C
    obtain ⟨g, _, hC⟩ := Finset.mem_image.mp C.property
    let Z : Representation.IntertwiningMap ρ ρ :=
      mkIntertwiner (∑ x ∈ C.val, ρ x) fun h v => by
          simp only [LinearMap.sum_apply, map_sum]
          refine Finset.sum_bij (fun x _ => h⁻¹ * x * h) ?_ ?_ ?_ ?_
          · intro x hx
            rw [← hC, mem_repConjClassOf_iff_isConj] at hx ⊢
            exact (isConj_iff.mpr ⟨h, by group⟩).trans hx
          · intro x₁ _ x₂ _ heq
            exact mul_left_cancel (mul_right_cancel heq)
          · intro y hy
            refine ⟨h * y * h⁻¹, ?_, by group⟩
            rw [← hC, mem_repConjClassOf_iff_isConj] at hy ⊢
            exact (isConj_iff.mpr ⟨h⁻¹, by group⟩).trans hy
          · intro x _
            rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]
            congr 2; group
    exact schur_end_eq_smul_id hirr Z
  let ω (C : conjClassesFinset G) : K := (hZ_scalar C).choose
  have hω_spec : ∀ C : conjClassesFinset G, (∑ x ∈ C.val, ρ x) = ω C • LinearMap.id :=
    fun C => (hZ_scalar C).choose_spec
  have hω_formula : ∀ g : G,
      ω ⟨conjClassFinset g, Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩⟩ =
        ((conjClassFinset g).card : K) *
          Representation.character ρ g / (Module.finrank K V : K) := by
    intro g
    let Cg : conjClassesFinset G :=
      ⟨conjClassFinset g, Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩⟩
    have htr := congrArg (LinearMap.trace K V) (hω_spec Cg)
    rw [map_sum, map_smul, LinearMap.trace_id, smul_eq_mul] at htr
    have hsum_tr : (∑ x ∈ conjClassFinset g, LinearMap.trace K V (ρ x)) =
        ((conjClassFinset g).card : K) * Representation.character ρ g := by
      have hterm : ∀ x ∈ conjClassFinset g,
        LinearMap.trace K V (ρ x) = Representation.character ρ g := by
        intro x hx
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
        dsimp only [Representation.character]
        rw [ρ.map_mul, ρ.map_mul, LinearMap.trace_mul_comm, ← mul_assoc,
          ← ρ.map_mul, inv_mul_cancel, ρ.map_one, one_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    change (∑ x ∈ conjClassFinset g, LinearMap.trace K V (ρ x)) = _ at htr
    rw [hsum_tr] at htr
    exact (eq_div_iff hd_ne).mpr htr.symm
  -- Structure constants of conjugacy-class sums give `IsIntegral ℤ (ω C)`.
  have hω_int : ∀ C₁ : conjClassesFinset G, IsIntegral ℤ (ω C₁) := by
    intro C₁
    let repOf (C : conjClassesFinset G) : G := (Finset.mem_image.mp C.property).choose
    have hrep_eq : ∀ C : conjClassesFinset G, conjClassFinset (repOf C) = C.val :=
      fun C => (Finset.mem_image.mp C.property).choose_spec.right
    let M : Matrix (conjClassesFinset G) (conjClassesFinset G) ℤ := fun C₂ C₃ =>
      ((Finset.univ.filter fun p : G × G =>
        p.fst ∈ C₁.val ∧ p.snd ∈ C₂.val ∧ p.fst * p.snd = repOf C₃).card : ℤ)
    have hclass_mul : ∀ C₂ : conjClassesFinset G,
        ω C₁ * ω C₂ = ∑ C₃ : conjClassesFinset G, (M C₂ C₃ : K) * ω C₃ := by
      intro C₂
      have hfib_eq : ∀ (C₃ : conjClassesFinset G) (z : G), z ∈ C₃.val →
          (Finset.univ.filter fun p : G × G =>
              p.fst ∈ C₁.val ∧ p.snd ∈ C₂.val ∧ p.fst * p.snd = z).card =
            (Finset.univ.filter fun p : G × G =>
              p.fst ∈ C₁.val ∧ p.snd ∈ C₂.val ∧ p.fst * p.snd = repOf C₃).card := by
        intro C₃ z hz
        rw [← hrep_eq C₃, mem_repConjClassOf_iff_isConj] at hz
        obtain ⟨u, hu⟩ := isConj_iff.mp hz
        obtain ⟨g₁, _, hC₁⟩ := Finset.mem_image.mp C₁.property
        obtain ⟨g₂, _, hC₂⟩ := Finset.mem_image.mp C₂.property
        refine Finset.card_bij (fun p _ => (u * p.fst * u⁻¹, u * p.snd * u⁻¹)) ?_ ?_ ?_
        · intro p hp
          obtain ⟨_, h1, h2, hmul⟩ := Finset.mem_filter.mp hp
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
          · rw [← hC₁, mem_repConjClassOf_iff_isConj] at h1 ⊢
            exact (isConj_iff.mpr ⟨u⁻¹, by group⟩).trans h1
          · rw [← hC₂, mem_repConjClassOf_iff_isConj] at h2 ⊢
            exact (isConj_iff.mpr ⟨u⁻¹, by group⟩).trans h2
          · calc (u * p.fst * u⁻¹) * (u * p.snd * u⁻¹) = u * (p.fst * p.snd) * u⁻¹ := by group
              _ = u * z * u⁻¹ := by rw [hmul]
              _ = repOf C₃ := hu
        · intro p₁ _ p₂ _ heq
          have hf := mul_left_cancel (mul_right_cancel (congrArg Prod.fst heq))
          have hs := mul_left_cancel (mul_right_cancel (congrArg Prod.snd heq))
          exact Prod.ext hf hs
        · intro q hq
          obtain ⟨_, h1, h2, hmul⟩ := Finset.mem_filter.mp hq
          refine ⟨(u⁻¹ * q.fst * u, u⁻¹ * q.snd * u),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, Prod.ext (by group) (by group)⟩
          · rw [← hC₁, mem_repConjClassOf_iff_isConj] at h1 ⊢
            exact (isConj_iff.mpr ⟨u, by group⟩).trans h1
          · rw [← hC₂, mem_repConjClassOf_iff_isConj] at h2 ⊢
            exact (isConj_iff.mpr ⟨u, by group⟩).trans h2
          · calc (u⁻¹ * q.fst * u) * (u⁻¹ * q.snd * u) = u⁻¹ * (q.fst * q.snd) * u := by group
              _ = u⁻¹ * repOf C₃ * u := by rw [hmul]
              _ = z := by rw [← hu]; group
      -- Expand `(∑ x ∈ C₁, ρ x) * (∑ y ∈ C₂, ρ y)` and equate scalar multiples of `id`.
      have hop : (ω C₁ * ω C₂) • (LinearMap.id : V →ₗ[K] V) =
          (∑ C₃ : conjClassesFinset G, (M C₂ C₃ : K) * ω C₃) • LinearMap.id := by
        calc (ω C₁ * ω C₂) • (LinearMap.id : V →ₗ[K] V)
            = (ω C₁ • LinearMap.id) * (ω C₂ • LinearMap.id) := by
              rw [smul_mul_smul_comm, Module.End.one_eq_id.symm, mul_one]
          _ = (∑ x ∈ C₁.val, ρ x) * (∑ y ∈ C₂.val, ρ y) := by
              rw [hω_spec C₁, hω_spec C₂]
          _ = ∑ p ∈ C₁.val ×ˢ C₂.val, ρ (p.fst * p.snd) := by
              rw [Finset.sum_mul_sum, Finset.sum_product]
              exact Finset.sum_congr rfl fun x _ =>
                Finset.sum_congr rfl fun y _ => (ρ.map_mul x y).symm
          _ = ∑ z : G, ((Finset.univ.filter fun p : G × G =>
                p.fst ∈ C₁.val ∧ p.snd ∈ C₂.val ∧ p.fst * p.snd = z).card : K) • ρ z := by
              have hpart : ∀ p ∈ C₁.val ×ˢ C₂.val, ρ (p.fst * p.snd) =
                  ∑ z : G, if p.fst * p.snd = z then ρ z else 0 := fun p _ => by
                rw [Finset.sum_eq_single (p.fst * p.snd)]
                · simp
                · intro z _ hz; simp [Ne.symm hz]
                · intro hnot; exact absurd (Finset.mem_univ _) hnot
              rw [Finset.sum_congr rfl hpart, Finset.sum_comm]
              refine Finset.sum_congr rfl fun z _ => ?_
              have hfilt : (C₁.val ×ˢ C₂.val).filter (fun p : G × G => p.fst * p.snd = z) =
                  Finset.univ.filter (fun p : G × G =>
                    p.fst ∈ C₁.val ∧ p.snd ∈ C₂.val ∧ p.fst * p.snd = z) := by
                ext p; simp [Finset.mem_product, and_assoc]
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilt, Finset.sum_const,
                Nat.cast_smul_eq_nsmul]
          _ = ∑ C₃ : conjClassesFinset G, ∑ z ∈ C₃.val, ((Finset.univ.filter fun p : G × G =>
                p.fst ∈ C₁.val ∧ p.snd ∈ C₂.val ∧ p.fst * p.snd = z).card : K) • ρ z := by
              exact sum_univ_eq_sum_conjClassesFinset _
          _ = ∑ C₃ : conjClassesFinset G, (M C₂ C₃ : K) • (ω C₃ • LinearMap.id) := by
              refine Finset.sum_congr rfl fun C₃ _ => ?_
              rw [← hω_spec C₃, Finset.smul_sum]
              refine Finset.sum_congr rfl fun z hz => ?_
              rw [hfib_eq C₃ z hz]
              dsimp only [M]
              rw [Int.cast_natCast]
          _ = (∑ C₃ : conjClassesFinset G, (M C₂ C₃ : K) * ω C₃) • LinearMap.id := by
              rw [Finset.sum_smul]
              exact Finset.sum_congr rfl fun C₃ _ => smul_smul _ _ _
      have : Nontrivial V := ((isIrreducible_iff ρ).mp hirr).left
      obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
      have hv := LinearMap.congr_fun hop v₀
      exact smul_left_injective K hv₀ hv
    -- Apply Cayley–Hamilton (`Matrix.aeval_self_charpoly`) on `M : Matrix _ _ ℤ` to `ω`.
    refine ⟨M.charpoly, Matrix.charpoly_monic M, ?_⟩
    let MK : Matrix (conjClassesFinset G) (conjClassesFinset G) K := M.map (Int.castRingHom K)
    have hmulVec : MK.mulVec ω = ω C₁ • ω := by
      funext C₂
      change (∑ C₃ : conjClassesFinset G, (M C₂ C₃ : K) * ω C₃) = ω C₁ * ω C₂
      exact (hclass_mul C₂).symm
    have haeval_vec : ∀ (p : Polynomial ℤ), (Polynomial.aeval MK p).mulVec ω =
        (Polynomial.aeval (ω C₁) p) • ω := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        rw [map_add, map_add, Matrix.add_mulVec, ih₁, ih₂, add_smul]
      | monomial k a =>
        have hpow : ∀ n : ℕ, (MK ^ n).mulVec ω = (ω C₁ ^ n) • ω := by
          intro n
          induction n with
          | zero => simp
          | succ n ihn =>
            rw [pow_succ', ← Matrix.mulVec_mulVec, ihn, Matrix.mulVec_smul,
              hmulVec, smul_smul, mul_comm, pow_succ']
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
          Polynomial.aeval_X, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
          Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul, Matrix.smul_mulVec, hpow k]
        funext C₂
        simp only [Pi.smul_apply, zsmul_eq_mul, smul_eq_mul, eq_intCast]
        ring
    have hchar0 : Polynomial.aeval MK M.charpoly = 0 := by
      have h0 := Matrix.aeval_self_charpoly M
      have hmap : (Polynomial.aeval M M.charpoly).map (Int.castRingHom K) =
          Polynomial.aeval MK M.charpoly := by
        let φ : Matrix (conjClassesFinset G) (conjClassesFinset G) ℤ →+*
            Matrix (conjClassesFinset G) (conjClassesFinset G) K :=
          RingHom.mapMatrix (Int.castRingHom K)
        change φ (Polynomial.aeval M M.charpoly) = Polynomial.aeval (φ M) M.charpoly
        rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
        congr 1
        ext n i j
        simp [φ]
      rw [← hmap, h0]
      ext i j
      simp
    have h0vec := haeval_vec M.charpoly
    rw [hchar0, Matrix.zero_mulVec] at h0vec
    let C0 : conjClassesFinset G :=
      ⟨conjClassFinset 1, Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, rfl⟩⟩
    have hωC0 : ω C0 = 1 := by
      rw [hω_formula 1]
      have hcl1 : conjClassFinset (1 : G) = {1} := by
        ext x; simp [conjClassFinset, eq_comm]
      rw [hcl1, Finset.card_singleton, Nat.cast_one, one_mul]
      dsimp only [Representation.character]
      rw [map_one, LinearMap.trace_one, div_self hd_ne]
    have h0at := congrFun h0vec.symm C0
    simp only [Pi.smul_apply, smul_eq_mul, hωC0, mul_one, Pi.zero_apply] at h0at
    exact h0at
  have hnorm_int : ∀ g : G,
      IsIntegral ℤ (((conjClassFinset g).card : K) *
        Representation.character ρ g / (Module.finrank K V : K)) := by
    intro g
    rw [← hω_formula g]
    exact hω_int ⟨conjClassFinset g, Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩⟩
  refine ⟨fun g => by rw [natCard_conjClass_carrier g]; exact hnorm_int g, ?_⟩
  -- Schur row orthogonality gives `|G| / d = ∑_{C = Cl(g)} ω_C * χ(g⁻¹)`, integral over `ℤ`.
  let repOf (C : conjClassesFinset G) : G := (Finset.mem_image.mp C.property).choose
  have hrep_eq : ∀ C : conjClassesFinset G, conjClassFinset (repOf C) = C.val :=
    fun C => (Finset.mem_image.mp C.property).choose_spec.right
  have hquot_eq : (Fintype.card G : K) / (Module.finrank K V : K) =
      ∑ C : conjClassesFinset G, ω C * Representation.character ρ (repOf C)⁻¹ := by
    have horth := charInner_irred_self hcard hirr
    dsimp only [charInner] at horth
    have hsum_G : (∑ g : G,
      Representation.character ρ g * Representation.character ρ g⁻¹) = (Fintype.card G : K) := by
      have := congrArg ((Fintype.card G : K) * ·) horth
      rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul, mul_one] at this
      exact this
    have hsum_cl : (Fintype.card G : K) =
        ∑ C : conjClassesFinset G,
          (C.val.card : K) * Representation.character ρ (repOf C) *
          Representation.character ρ (repOf C)⁻¹ := by
      rw [← hsum_G, sum_univ_eq_sum_conjClassesFinset]
      refine Finset.sum_congr rfl fun C _ => ?_
      have hterm : ∀ z ∈ C.val,
          Representation.character ρ z * Representation.character ρ z⁻¹ =
            Representation.character ρ (repOf C) * Representation.character ρ (repOf C)⁻¹ := by
        intro z hz
        rw [← hrep_eq C] at hz
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
        have h1 : Representation.character ρ (u * repOf C * u⁻¹) =
          Representation.character ρ (repOf C) := Representation.char_conj ρ (repOf C) u
        have hinv : (u * repOf C * u⁻¹)⁻¹ = u * (repOf C)⁻¹ * u⁻¹ := by group
        have h2 : Representation.character ρ (u * repOf C * u⁻¹)⁻¹ =
          Representation.character ρ (repOf C)⁻¹ := by
          rw [hinv]; exact Representation.char_conj ρ (repOf C)⁻¹ u
        rw [h1, h2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    rw [hsum_cl, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun C _ => ?_
    have hC_eq : C = ⟨conjClassFinset (repOf C),
        Finset.mem_image.mpr ⟨repOf C, Finset.mem_univ _, rfl⟩⟩ :=
      Subtype.ext (hrep_eq C).symm
    have hωC : ω C =
      (C.val.card : K) * Representation.character ρ (repOf C) / (Module.finrank K V : K) := by
      conv_lhs => rw [hC_eq]
      rw [hω_formula (repOf C), hrep_eq C]
    rw [hωC, div_eq_mul_inv]
    ring
  have hquot_int : IsIntegral ℤ ((Fintype.card G : K) / (Module.finrank K V : K)) := by
    rw [hquot_eq]
    exact IsIntegral.sum _ fun C _ => IsIntegral.mul (hω_int C) (hchar_int (repOf C)⁻¹)
  have hrat_int : IsIntegral ℤ ((Fintype.card G : ℚ) / (Module.finrank K V : ℚ)) :=
    (isIntegral_algebraMap_iff (A := ℚ) (B := K)).mp (by simpa [map_div₀] using hquot_int)
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hrat_int
  have hd_pos : 0 < Module.finrank K V := by
    have : Nontrivial V := ((isIrreducible_iff _).mp hirr).left
    exact Module.finrank_pos
  have hd_rat_ne : (Module.finrank K V : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hmul_rat : (z : ℚ) * (Module.finrank K V : ℚ) = (Fintype.card G : ℚ) := by
    have h := congrArg (· * (Module.finrank K V : ℚ)) hz
    rwa [div_mul_cancel₀ _ hd_rat_ne] at h
  have hmul_int : z * (Module.finrank K V : ℤ) = (Fintype.card G : ℤ) := by
    exact_mod_cast hmul_rat
  have hz_nn : 0 ≤ z := by
    nlinarith [show (0 : ℤ) < (Module.finrank K V : ℤ) by exact_mod_cast hd_pos,
      show (0 : ℤ) ≤ (Fintype.card G : ℤ) by positivity]
  refine ⟨z.toNat, ?_⟩
  have hz_eq : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz_nn
  have hmul_nat : Module.finrank K V * z.toNat = Fintype.card G := by
    have : ((Module.finrank K V * z.toNat : ℕ) : ℤ) = (Fintype.card G : ℤ) := by
      push_cast
      rw [hz_eq, mul_comm, hmul_int]
    exact_mod_cast this
  exact hmul_nat.symm


/-- The Frobenius–Schur indicator `ν(ρ) = |G|⁻¹ ∑_{g : G} χ_ρ(g ^ 2)`. -/
@[expose] noncomputable def frobeniusSchurInd {K : Type u} {G : Type v} {V : Type w}
    [Field K] [Group G] [Fintype G] [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) : K :=
  (Fintype.card G : K)⁻¹ * ∑ g : G, Representation.character ρ (g ^ 2)

/-- `G`-invariance of a bilinear form `B : V →ₗ[K] V →ₗ[K] K`. -/
@[expose] def IsGInvBilin {K : Type u} {G : Type v} {V : Type w} [Field K] [Group G]
    [AddCommGroup V] [Module K V] (ρ : Representation K G V) (B : V →ₗ[K] V →ₗ[K] K) : Prop :=
  ∀ (g : G) (u v : V), B (ρ g u) (ρ g v) = B u v


section Part3FSPrivate

private theorem isIrred_dualGroupRep {K : Type u} {G : Type v} {V : Type w} [Field K] [Group G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {ρ : Representation K G V} (hρ : Representation.IsIrreducible ρ) :
    Representation.IsIrreducible (Representation.dual ρ) := by
  have hntV : Nontrivial V := ((isIrreducible_iff _).mp hρ).left
  have hdim_dual : Module.finrank K (Module.Dual K V) = Module.finrank K V :=
    Subspace.dual_finrank_eq
  have hntD : Nontrivial (Module.Dual K V) :=
    Module.nontrivial_of_finrank_pos (by rw [hdim_dual]; exact Module.finrank_pos)
  rw [isIrreducible_iff]
  refine ⟨hntD, fun W hW => ?_⟩
  let W_ann : Submodule K V :=
    { carrier := {v : V | ∀ φ ∈ W, φ v = 0}
      zero_mem' := fun φ _ => map_zero φ
      add_mem' := fun ha hb φ hφ => by rw [map_add, ha φ hφ, hb φ hφ, add_zero]
      smul_mem' := fun c _ hv φ hφ => by rw [map_smul, hv φ hφ, smul_zero] }
  have hW_ann_inv : ∀ g : G, ∀ v ∈ W_ann, ρ g v ∈ W_ann := by
    intro g v hv φ hφ
    have hact : (Representation.dual ρ) g⁻¹ φ ∈ W := hW g⁻¹ φ hφ
    have h0 := hv ((Representation.dual ρ) g⁻¹ φ) hact
    change φ (ρ (g⁻¹)⁻¹ v) = 0 at h0
    rwa [inv_inv] at h0
  rcases ((isIrreducible_iff ρ).mp hρ).right W_ann hW_ann_inv with hbot | htop
  · right
    -- `W_ann = ⊥` implies `W = ⊤` via `finrank` of evaluation `V →ₗ Dual K W` (injective!).
    let ev : V →ₗ[K] Module.Dual K W :=
      { toFun := fun v =>
          { toFun := fun φ => φ.val v
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        map_add' := fun v₁ v₂ => LinearMap.ext fun φ => map_add φ.val v₁ v₂
        map_smul' := fun c v => LinearMap.ext fun φ => map_smul φ.val c v }
    have hev_inj : Function.Injective ev := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      have hv_ann : v ∈ W_ann := fun φ hφ =>
        LinearMap.congr_fun (LinearMap.mem_ker.mp hv) ⟨φ, hφ⟩
      rwa [hbot, Submodule.mem_bot] at hv_ann
    have hle : Module.finrank K V ≤ Module.finrank K W := by
      have h1 : Module.finrank K (LinearMap.range ev) = Module.finrank K V :=
        LinearMap.finrank_range_of_inj hev_inj
      have h2 : Module.finrank K (LinearMap.range ev) ≤ Module.finrank K (W →ₗ[K] K) :=
        Submodule.finrank_le _
      have h3 : Module.finrank K (W →ₗ[K] K) = Module.finrank K W :=
        Subspace.dual_finrank_eq (K := K) (V := W)
      omega
    have hfin_eq : Module.finrank K W = Module.finrank K (Module.Dual K V) :=
      le_antisymm (Submodule.finrank_le W) (hdim_dual.symm ▸ hle)
    exact Submodule.eq_top_of_finrank_eq hfin_eq
  · left
    rw [Submodule.eq_bot_iff]
    intro φ hφ
    ext v
    exact (htop ▸ Submodule.mem_top : v ∈ W_ann) φ hφ

private theorem even_finrank_of_nondeg_alt {K : Type u} [Field K] :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      Module.finrank K V = n →
      ∀ (B : V →ₗ[K] V →ₗ[K] K), LinearMap.IsAlt B →
        (∀ u : V, (∀ v : V, B u v = 0) → u = 0) → Even n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ hdim B halt hnd
    by_cases h0 : n = 0
    · subst h0; exact ⟨0, rfl⟩
    · have hpos : 0 < Module.finrank K V := by omega
      have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
      obtain ⟨e₁, he₁⟩ := exists_ne (0 : V)
      have hex₂ : ∃ e₂ : V, B e₁ e₂ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact he₁ (hnd e₁ hall)
      obtain ⟨e₂, he₂⟩ := hex₂
      let c := B e₁ e₂
      let f₂ := c⁻¹ • e₂
      have hf12 : B e₁ f₂ = 1 := by
        dsimp only [f₂, c]; rw [map_smul, smul_eq_mul, inv_mul_cancel₀ he₂]
      have hskew : ∀ u v : V, B u v = -B v u := fun u v => by
        have h := halt (u + v)
        rw [map_add (B (u + v)), map_add B u v, LinearMap.add_apply, LinearMap.add_apply,
          halt u, halt v, zero_add, add_zero] at h
        exact eq_neg_of_add_eq_zero_right h
      have hf21 : B f₂ e₁ = -1 := by rw [hskew, hf12]
      let W : Submodule K V :=
        { carrier := {w : V | B e₁ w = 0 ∧ B f₂ w = 0}
          zero_mem' := ⟨map_zero _, map_zero _⟩
          add_mem' := fun ha hb => ⟨by rw [map_add, ha.left, hb.left, add_zero],
            by rw [map_add, ha.right, hb.right, add_zero]⟩
          smul_mem' := fun a _ hw => ⟨by rw [map_smul, hw.left, smul_zero],
            by rw [map_smul, hw.right, smul_zero]⟩ }
      let eSplit : V ≃ₗ[K] (K × K) × W :=
        { toFun := fun v =>
            ((-B f₂ v, B e₁ v),
              ⟨v - (-B f₂ v) • e₁ - (B e₁ v) • f₂,
                ⟨by simp only [map_sub, map_smul, smul_eq_mul, halt e₁, hf12]; ring,
                 by simp only [map_sub, map_smul, smul_eq_mul, halt f₂, hf21]; ring⟩⟩)
          invFun := fun p => p.fst.fst • e₁ + p.fst.snd • f₂ + p.snd.val
          map_add' := fun v₁ v₂ => by
            apply Prod.ext
            · apply Prod.ext
              · simp [map_add]; ring
              · simp [map_add]
            · apply Subtype.ext; simp [map_add, add_smul, sub_eq_add_neg]; abel
          map_smul' := fun a v => by
            apply Prod.ext
            · apply Prod.ext <;> simp [map_smul]
            · apply Subtype.ext; simp [map_smul, smul_sub, smul_smul]
          left_inv := fun v => by simp [sub_eq_add_neg]; abel
          right_inv := fun ⟨⟨a, b⟩, ⟨w, hw1, hw2⟩⟩ => by
            apply Prod.ext
            · apply Prod.ext
              · simp only [map_add, map_smul, smul_eq_mul, halt f₂, hf21, hw2]; ring
              · simp only [map_add, map_smul, smul_eq_mul, halt e₁, hf12, hw1]; ring
            · apply Subtype.ext
              change (a • e₁ + b • f₂ + w) -
                (-B f₂ (a • e₁ + b • f₂ + w)) • e₁ - (B e₁ (a • e₁ + b • f₂ + w)) • f₂ = w
              have h1 : B f₂ (a • e₁ + b • f₂ + w) = -a := by
                simp only [map_add, map_smul, smul_eq_mul, halt f₂, hf21, hw2]; ring
              have h2 : B e₁ (a • e₁ + b • f₂ + w) = b := by
                simp only [map_add, map_smul, smul_eq_mul, halt e₁, hf12, hw1]; ring
              rw [h1, h2, neg_neg]
              abel }
      have hdim_W : Module.finrank K W + 2 = n := by
        have h := eSplit.finrank_eq
        rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, hdim] at h
        omega
      let BW : W →ₗ[K] W →ₗ[K] K :=
        { toFun := fun w₁ => (B w₁.val).comp W.subtype
          map_add' := fun _ _ => LinearMap.ext fun _ => by simp [map_add]
          map_smul' := fun _ _ => LinearMap.ext fun _ => by simp [map_smul] }
      have hBW_alt : LinearMap.IsAlt BW := fun w => halt w.val
      have hBW_nd : ∀ u : W, (∀ w : W, BW u w = 0) → u = 0 := by
        intro u hu
        apply Subtype.ext
        apply hnd u.val
        intro v
        have hv : v = (-B f₂ v) • e₁ + (B e₁ v) • f₂ + (eSplit v).snd.val :=
          (eSplit.left_inv v).symm
        have h1 : B u.val ((-B f₂ v) • e₁) = 0 := by
          rw [map_smul, hskew u.val e₁, u.property.left, neg_zero, smul_zero]
        have h2 : B u.val ((B e₁ v) • f₂) = 0 := by
          rw [map_smul, hskew u.val f₂, u.property.right, neg_zero, smul_zero]
        rw [hv, map_add, map_add, h1, h2, zero_add, zero_add]
        exact hu (eSplit v).snd
      obtain ⟨k, hk⟩ := ih (Module.finrank K W) (by omega) rfl BW hBW_alt hBW_nd
      exact ⟨k + 1, by omega⟩

end Part3FSPrivate

/-- **Frobenius–Schur (1906) Indicator Theorem and Involution Count:** in coprime characteristic
`≠ 2`, `ν(ρ) ∈ {-1, 0, 1}` classifies invariant symmetric vs. alternating bilinear forms (with
`ν = -1 → Even (finrank K V)` and `ν = 0 ↔ ¬ ρ ≃ ρ^*`); and in ALL coprime characteristics
(including `char K = 2` for odd `|G|`), `∑ ν(S.rep i) * d i = #{g : G | g ^ 2 = 1}`. -/
theorem frobenius_schur_indicator_and_involution_count {K : Type u} {G : Type v}
    [Field K] [IsAlgClosed K] [Group G] [Fintype G] [DecidableEq G]
    (hcard : (Fintype.card G : K) ≠ 0) :
    ((2 : K) ≠ 0 → ∀ {V : Type w} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (ρ : Representation K G V), Representation.IsIrreducible ρ →
      (frobeniusSchurInd ρ = 1 ∨ frobeniusSchurInd ρ = 0 ∨ frobeniusSchurInd ρ = -1) ∧
      (frobeniusSchurInd ρ = 1 ↔
        ∃ B : V →ₗ[K] V →ₗ[K] K, B ≠ 0 ∧ IsGInvBilin ρ B ∧ LinearMap.IsSymm B) ∧
      (frobeniusSchurInd ρ = -1 ↔
        ∃ B : V →ₗ[K] V →ₗ[K] K, B ≠ 0 ∧ IsGInvBilin ρ B ∧ LinearMap.IsAlt B) ∧
      (frobeniusSchurInd ρ = -1 → Even (Module.finrank K V)) ∧
      (frobeniusSchurInd ρ = 0 ↔ ¬ Nonempty (ρ.Equiv ρ.dual))) ∧
    ∀ {r : ℕ} {d : Fin r → ℕ} (S : CompleteIrrepSystem K G r d),
      ∑ i : Fin r, frobeniusSchurInd (S.rep i) * (d i : K) =
        ((Finset.univ.filter fun g : G => g ^ 2 = 1).card : K) := by
  constructor
  · intro h2 V _ _ _ ρ hirr
    -- Transport bilinear forms to `Matrix (Fin d) (Fin d) K` via `b := Module.finBasis K V`
    -- so `Submodule.addCommGroup` synthesizes cleanly on symmetric and alternating subspaces.
    let d := Module.finrank K V
    let b := Module.finBasis K V
    let M_act (g : G) : Matrix (Fin d) (Fin d) K := LinearMap.toMatrix b b (ρ g)
    let eMat : (V →ₗ[K] V →ₗ[K] K) ≃ₗ[K] Matrix (Fin d) (Fin d) K :=
      { toFun := fun B i j => B (b i) (b j)
        invFun := fun A =>
          { toFun := fun u =>
              { toFun := fun v => ∑ i : Fin d, ∑ j : Fin d, b.repr u i * A i j * b.repr v j
                map_add' := fun v₁ v₂ => by
                  simp only [map_add, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]
                map_smul' := fun c v => by
                  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum,
                    RingHom.id_apply]
                  exact Finset.sum_congr rfl fun i _ =>
                    Finset.sum_congr rfl fun j _ => by ring }
            map_add' := fun u₁ u₂ => LinearMap.ext fun v => by
              simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
                Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
            map_smul' := fun c u => LinearMap.ext fun v => by
              simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
                Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
              exact Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun j _ => by ring }
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun B => by
          apply b.ext; intro i; apply b.ext; intro j
          simp only [LinearMap.coe_mk, AddHom.coe_mk, Module.Basis.repr_self, Finsupp.single_apply]
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single j]
            · simp
            · intro j' _ hj'; simp [Ne.symm hj']
            · intro hnot; exact absurd (Finset.mem_univ j) hnot
          · intro i' _ hi'
            refine Finset.sum_eq_zero fun j' _ => by simp [Ne.symm hi']
          · intro hnot; exact absurd (Finset.mem_univ i) hnot
        right_inv := fun A => by
          ext i j
          simp only [LinearMap.coe_mk, AddHom.coe_mk, Module.Basis.repr_self, Finsupp.single_apply]
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single j]
            · simp
            · intro j' _ hj'; simp [Ne.symm hj']
            · intro hnot; exact absurd (Finset.mem_univ j) hnot
          · intro i' _ hi'
            refine Finset.sum_eq_zero fun j' _ => by simp [Ne.symm hi']
          · intro hnot; exact absurd (Finset.mem_univ i) hnot }
    let ρM : Representation K G (Matrix (Fin d) (Fin d) K) :=
      { toFun := fun g =>
          { toFun := fun A => (M_act g⁻¹).transpose * A * M_act g⁻¹
            map_add' := fun A₁ A₂ => by rw [mul_add, add_mul]
            map_smul' := fun c A => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
        map_one' := by
              apply LinearMap.ext; intro A
              have h1 : M_act 1 = 1 := by
                dsimp only [M_act]; rw [map_one, Module.End.one_eq_id, LinearMap.toMatrix_id]
              change (M_act 1⁻¹).transpose * A * M_act 1⁻¹ = A
              rw [inv_one, h1, Matrix.transpose_one, one_mul, mul_one]
        map_mul' := fun g₁ g₂ => by
          apply LinearMap.ext; intro A
          have hmul : M_act (g₁ * g₂)⁻¹ = M_act g₂⁻¹ * M_act g₁⁻¹ := by
            dsimp only [M_act]
            rw [mul_inv_rev, ρ.map_mul, LinearMap.toMatrix_mul]
          change (M_act (g₁ * g₂)⁻¹).transpose * A * M_act (g₁ * g₂)⁻¹ =
            (M_act g₁⁻¹).transpose * ((M_act g₂⁻¹).transpose * A * M_act g₂⁻¹) * M_act g₁⁻¹
          rw [hmul, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc] }
    have heMat_act : ∀ (g : G) (B : V →ₗ[K] V →ₗ[K] K),
        eMat ((Representation.linHom ρ (Representation.dual ρ)) g B) = ρM g (eMat B) := by
      intro g B
      ext i j
      change B (ρ g⁻¹ (b i)) (ρ g⁻¹ (b j)) =
        ((M_act g⁻¹).transpose * eMat B * M_act g⁻¹) i j
      conv_lhs => rw [← b.sum_repr (ρ g⁻¹ (b i)), ← b.sum_repr (ρ g⁻¹ (b j))]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.transpose_apply]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
      have heMat : eMat B k l = B (b k) (b l) := rfl
      rw [heMat,
        show M_act g⁻¹ k i = b.repr (ρ g⁻¹ (b i)) k from LinearMap.toMatrix_apply b b _ k i,
        show M_act g⁻¹ l j = b.repr (ρ g⁻¹ (b j)) l from LinearMap.toMatrix_apply b b _ l j]
      ring
    let SymM : Submodule K (Matrix (Fin d) (Fin d) K) :=
      { carrier := {A | A.transpose = A}
        zero_mem' := Matrix.transpose_zero
        add_mem' := fun {A₁ A₂} h₁ h₂ => by
          change (A₁ + A₂).transpose = _; rw [Matrix.transpose_add, h₁, h₂]
        smul_mem' := fun c {A} hA => by
          change (c • A).transpose = _; rw [Matrix.transpose_smul, hA] }
    let AltM : Submodule K (Matrix (Fin d) (Fin d) K) :=
      { carrier := {A | A.transpose = -A}
        zero_mem' := by
          change (0 : Matrix (Fin d) (Fin d) K).transpose = -0
          rw [Matrix.transpose_zero, neg_zero]
        add_mem' := fun {A₁ A₂} h₁ h₂ => by
          change (A₁ + A₂).transpose = -(A₁ + A₂)
          rw [Matrix.transpose_add, h₁, h₂, neg_add]
        smul_mem' := fun c {A} hA => by
          change (c • A).transpose = -(c • A)
          rw [Matrix.transpose_smul, hA, smul_neg] }
    have hSym_inv : ∀ g : G, ∀ A ∈ SymM, ρM g A ∈ SymM := fun g A hA => by
      change ((M_act g⁻¹).transpose * A * M_act g⁻¹).transpose =
        (M_act g⁻¹).transpose * A * M_act g⁻¹
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA,
        Matrix.mul_assoc]
    have hAlt_inv : ∀ g : G, ∀ A ∈ AltM, ρM g A ∈ AltM := fun g A hA => by
      change ((M_act g⁻¹).transpose * A * M_act g⁻¹).transpose =
        -((M_act g⁻¹).transpose * A * M_act g⁻¹)
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA,
        Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    let eSplitM : Matrix (Fin d) (Fin d) K ≃ₗ[K] SymM × AltM :=
      { toFun := fun A =>
          (⟨(2 : K)⁻¹ • (A + A.transpose), by
              change ((2 : K)⁻¹ • (A + A.transpose)).transpose = _
              rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
                add_comm]⟩,
           ⟨(2 : K)⁻¹ • (A - A.transpose), by
              change ((2 : K)⁻¹ • (A - A.transpose)).transpose = -((2 : K)⁻¹ • (A - A.transpose))
              rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose,
                ← smul_neg, neg_sub]⟩)
        invFun := fun p => p.fst.val + p.snd.val
        map_add' := fun A₁ A₂ => by
          apply Prod.ext <;> (apply Subtype.ext; ext i j; simp; ring)
        map_smul' := fun c A => by
          apply Prod.ext <;> (apply Subtype.ext; ext i j; simp; ring)
        left_inv := fun A => by
          ext i j
          change (2 : K)⁻¹ * (A i j + A j i) + (2 : K)⁻¹ * (A i j - A j i) = A i j
          field_simp [h2]; ring
        right_inv := fun ⟨⟨A₁, hA₁⟩, ⟨A₂, hA₂⟩⟩ => by
          apply Prod.ext <;> (apply Subtype.ext; ext i j)
          · have h1 : A₁ j i = A₁ i j := congrFun (congrFun hA₁ i) j
            have h2' : A₂ j i = -A₂ i j := congrFun (congrFun hA₂ i) j
            change (2 : K)⁻¹ * ((A₁ i j + A₂ i j) + (A₁ j i + A₂ j i)) = A₁ i j
            rw [h1, h2']; field_simp [h2]; ring
          · have h1 : A₁ j i = A₁ i j := congrFun (congrFun hA₁ i) j
            have h2' : A₂ j i = -A₂ i j := congrFun (congrFun hA₂ i) j
            change (2 : K)⁻¹ * ((A₁ i j + A₂ i j) - (A₁ j i + A₂ j i)) = A₂ i j
            rw [h1, h2']; field_simp [h2]; ring }
    let transLin : Matrix (Fin d) (Fin d) K →ₗ[K] Matrix (Fin d) (Fin d) K :=
      { toFun := Matrix.transpose
        map_add' := Matrix.transpose_add
        map_smul' := Matrix.transpose_smul }
    have htr_diff : ∀ g : G,
        Representation.character (subRep ρM SymM hSym_inv) g -
          Representation.character (subRep ρM AltM hAlt_inv) g =
          Representation.character ρ ((g⁻¹) ^ 2) := by
      intro g
      have hconj : eSplitM.conj (transLin.comp (ρM g)) =
          LinearMap.prodMap ((subRep ρM SymM hSym_inv) g)
            (-((subRep ρM AltM hAlt_inv) g)) := by
        apply LinearMap.ext
        rintro ⟨⟨A₁, hA₁⟩, ⟨A₂, hA₂⟩⟩
        have h1 : ((M_act g⁻¹).transpose * A₁ * M_act g⁻¹).transpose =
            (M_act g⁻¹).transpose * A₁ * M_act g⁻¹ := hSym_inv g A₁ hA₁
        have h2' : ((M_act g⁻¹).transpose * A₂ * M_act g⁻¹).transpose =
            -((M_act g⁻¹).transpose * A₂ * M_act g⁻¹) := hAlt_inv g A₂ hA₂
        apply Prod.ext <;> (apply Subtype.ext; ext i j)
        · change ((2 : K)⁻¹ • (((M_act g⁻¹).transpose * (A₁ + A₂) * M_act g⁻¹).transpose +
            ((M_act g⁻¹).transpose * (A₁ + A₂) * M_act g⁻¹))) i j =
            ((M_act g⁻¹).transpose * A₁ * M_act g⁻¹) i j
          rw [mul_add, add_mul, Matrix.transpose_add, h1, h2']
          simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
          field_simp [h2]; ring
        · change ((2 : K)⁻¹ • (((M_act g⁻¹).transpose * (A₁ + A₂) * M_act g⁻¹).transpose -
            ((M_act g⁻¹).transpose * (A₁ + A₂) * M_act g⁻¹))) i j =
            -(((M_act g⁻¹).transpose * A₂ * M_act g⁻¹) i j)
          rw [mul_add, add_mul, Matrix.transpose_add, h1, h2']
          simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
            smul_eq_mul]
          field_simp [h2]; ring
      have h1 : Representation.character (subRep ρM SymM hSym_inv) g -
            Representation.character (subRep ρM AltM hAlt_inv) g =
          LinearMap.trace K (Matrix (Fin d) (Fin d) K) (transLin.comp (ρM g)) := by
        rw [← LinearMap.trace_conj' (transLin.comp (ρM g)) eSplitM, hconj,
          LinearMap.trace_prodMap']
        have hneg : LinearMap.trace K ↥AltM (-((subRep ρM AltM hAlt_inv) g)) =
            -LinearMap.trace K ↥AltM ((subRep ρM AltM hAlt_inv) g) := by
          rw [← neg_one_smul K ((subRep ρM AltM hAlt_inv) g), map_smul, neg_one_smul]
        rw [hneg, ← sub_eq_add_neg]; rfl
      rw [h1]
      let eFlat : Matrix (Fin d) (Fin d) K ≃ₗ[K] (Fin d × Fin d → K) :=
        { toFun := fun A p => A p.fst p.snd
          invFun := fun f i j => f (i, j)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let bM := (Pi.basisFun K (Fin d × Fin d)).map eFlat.symm
      rw [LinearMap.trace_eq_matrix_trace K bM, Matrix.trace]
      simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Fintype.sum_prod_type]
      dsimp only [Representation.character]
      rw [LinearMap.trace_eq_matrix_trace K b, Matrix.trace, sq, ρ.map_mul,
        LinearMap.toMatrix_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hrepr : ∀ (A : Matrix (Fin d) (Fin d) K), bM.repr A (i, j) = A i j := fun A => by
        dsimp only [bM]
        rw [Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
          Pi.basisFun_repr]
        rfl
      rw [hrepr]
      change (((M_act g⁻¹).transpose * bM (i, j) * M_act g⁻¹).transpose) i j =
        M_act g⁻¹ i j * M_act g⁻¹ j i
      rw [Matrix.transpose_apply, Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
      have hstd : ∀ p q : Fin d, bM (i, j) p q = if p = i ∧ q = j then 1 else 0 := fun p q => by
        dsimp only [bM]
        rw [Module.Basis.map_apply, Pi.basisFun_apply]
        change (Pi.single (i, j) (1 : K) : Fin d × Fin d → K) (p, q) = _
        by_cases hp : p = i <;> by_cases hq : q = j
        · subst hp; subst hq; simp
        · simp [hq]
        · simp [hp]
        · simp [hp]
      simp_rw [hstd]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp [mul_comm]
        · intro p _ hp; simp [hp]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      · intro q _ hq
        rw [Finset.sum_eq_zero (fun p _ => by simp [hq]), zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    -- Average over `G` to connect `frobeniusSchurInd ρ` to `finrank Sym^G` and `finrank Alt^G`.
    let nS := Module.finrank K (Representation.invariants (subRep ρM SymM hSym_inv))
    let nA := Module.finrank K (Representation.invariants (subRep ρM AltM hAlt_inv))
    have hnu_eq : frobeniusSchurInd ρ = (nS : K) - (nA : K) := by
      have hS := finrank_fixedSubspace_eq_avg hcard (subRep ρM SymM hSym_inv)
      have hA := finrank_fixedSubspace_eq_avg hcard (subRep ρM AltM hAlt_inv)
      rw [hS, hA, ← mul_sub, ← Finset.sum_sub_distrib]
      simp_rw [htr_diff]
      dsimp only [frobeniusSchurInd]
      congr 1
      refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
      simp only [Equiv.inv_apply, inv_inv]
    let hfixed_split : Representation.invariants ρM ≃ₗ[K]
        Representation.invariants (subRep ρM SymM hSym_inv) ×
          Representation.invariants (subRep ρM AltM hAlt_inv) :=
      { toFun := fun A =>
          (⟨(eSplitM A.val).fst, fun g => by
              apply Subtype.ext
              change (M_act g⁻¹).transpose * ((2 : K)⁻¹ • (A.val + A.val.transpose)) * M_act g⁻¹ =
                (2 : K)⁻¹ • (A.val + A.val.transpose)
              have hg : (M_act g⁻¹).transpose * A.val * M_act g⁻¹ = A.val := A.property g
              have hgt : (M_act g⁻¹).transpose * A.val.transpose * M_act g⁻¹ = A.val.transpose := by
                have h := congrArg Matrix.transpose hg
                rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
                  ← Matrix.mul_assoc] at h
                exact h
              rw [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, hg, hgt]⟩,
           ⟨(eSplitM A.val).snd, fun g => by
              apply Subtype.ext
              change (M_act g⁻¹).transpose * ((2 : K)⁻¹ • (A.val - A.val.transpose)) * M_act g⁻¹ =
                (2 : K)⁻¹ • (A.val - A.val.transpose)
              have hg : (M_act g⁻¹).transpose * A.val * M_act g⁻¹ = A.val := A.property g
              have hgt : (M_act g⁻¹).transpose * A.val.transpose * M_act g⁻¹ = A.val.transpose := by
                have h := congrArg Matrix.transpose hg
                rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
                  ← Matrix.mul_assoc] at h
                exact h
              rw [Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, hg, hgt]⟩)
        invFun := fun p =>
          ⟨p.fst.val.val + p.snd.val.val, fun g => by
            have h1 : (M_act g⁻¹).transpose * p.fst.val.val * M_act g⁻¹ = p.fst.val.val :=
              congrArg Subtype.val (p.fst.property g)
            have h2' : (M_act g⁻¹).transpose * p.snd.val.val * M_act g⁻¹ = p.snd.val.val :=
              congrArg Subtype.val (p.snd.property g)
            change (M_act g⁻¹).transpose * (p.fst.val.val + p.snd.val.val) * M_act g⁻¹ =
              p.fst.val.val + p.snd.val.val
            rw [mul_add, add_mul, h1, h2']⟩
        map_add' := fun _ _ => by
          apply Prod.ext <;> (apply Subtype.ext; apply Subtype.ext; ext i j; simp [eSplitM]; ring)
        map_smul' := fun _ _ => by
          apply Prod.ext <;> (apply Subtype.ext; apply Subtype.ext; ext i j; simp [eSplitM])
        left_inv := fun A => Subtype.ext (eSplitM.left_inv A.val)
        right_inv := fun p => by
          have hr := eSplitM.right_inv (p.fst.val, p.snd.val)
          apply Prod.ext
          · exact Subtype.ext (congrArg Prod.fst hr)
          · exact Subtype.ext (congrArg Prod.snd hr) }
    let hfixed_iso : Representation.invariants (Representation.linHom ρ (Representation.dual ρ))
      ≃ₗ[K]
        Representation.invariants ρM :=
      { toFun := fun B => ⟨eMat B.val, fun g => by rw [← heMat_act, B.property g]⟩
        invFun := fun A => ⟨eMat.symm A.val, fun g => by
          apply eMat.injective
          rw [heMat_act, eMat.apply_symm_apply, A.property g]⟩
        map_add' := fun _ _ => Subtype.ext (map_add eMat _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul eMat _ _)
        left_inv := fun _ => Subtype.ext (eMat.symm_apply_apply _)
        right_inv := fun _ => Subtype.ext (eMat.apply_symm_apply _) }
    have hsum_nSnA : nS + nA =
      Module.finrank K (Representation.IntertwiningMap ρ (Representation.dual ρ)) := by
      let FS : Submodule K (Matrix (Fin d) (Fin d) K) := Representation.invariants ρM ⊓ SymM
      let FA : Submodule K (Matrix (Fin d) (Fin d) K) := Representation.invariants ρM ⊓ AltM
      let eFS : FS ≃ₗ[K] Representation.invariants (subRep ρM SymM hSym_inv) :=
        { toFun := fun A => ⟨⟨A.val, A.property.right⟩, fun g => Subtype.ext (A.property.left g)⟩
          invFun := fun A => ⟨A.val.val, ⟨fun g => congrArg Subtype.val (A.property g),
            A.val.property⟩⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let eFA : FA ≃ₗ[K] Representation.invariants (subRep ρM AltM hAlt_inv) :=
        { toFun := fun A => ⟨⟨A.val, A.property.right⟩, fun g => Subtype.ext (A.property.left g)⟩
          invFun := fun A => ⟨A.val.val, ⟨fun g => congrArg Subtype.val (A.property g),
            A.val.property⟩⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hsup : FS ⊔ FA = Representation.invariants ρM := by
        apply le_antisymm
        · exact sup_le inf_le_left inf_le_left
        · intro A hA
          let p := hfixed_split ⟨A, hA⟩
          have h1 : p.fst.val.val ∈ FS :=
            ⟨fun g => congrArg Subtype.val (p.fst.property g), p.fst.val.property⟩
          have h2' : p.snd.val.val ∈ FA :=
            ⟨fun g => congrArg Subtype.val (p.snd.property g), p.snd.val.property⟩
          have heq : p.fst.val.val + p.snd.val.val = A :=
            congrArg Subtype.val (hfixed_split.left_inv ⟨A, hA⟩)
          rw [← heq]
          exact Submodule.add_mem_sup h1 h2'
      have hinf : FS ⊓ FA = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro A hA
        have h1 : A.transpose = A := hA.left.right
        have h2' : A.transpose = -A := hA.right.right
        ext i j
        have hij : A i j = -A i j := by
          have := congrFun (congrFun (h1.symm.trans h2') i) j
          simpa using this
        have h2A : (2 : K) * A i j = 0 := by linear_combination hij
        exact (mul_eq_zero.mp h2A).resolve_left h2
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq FS FA
      rw [hsup, hinf, finrank_bot, add_zero] at hadd
      rw [(Representation.invariantsEquivIntertwiningMap ρ (Representation.dual ρ)).symm.finrank_eq,
        hfixed_iso.finrank_eq, hadd, eFS.finrank_eq, eFA.finrank_eq]
    have hdual_irred : Representation.IsIrreducible (Representation.dual ρ) :=
      isIrred_dualGroupRep hirr
    have htot_le1 : nS + nA ≤ 1 := by
      rw [hsum_nSnA]
      by_cases hiso : IsIsoRep ρ (Representation.dual ρ)
      · rw [finrank_intertwiner_irred_iso hirr hiso]
      · rw [finrank_intertwiner_irred_noniso hirr hdual_irred hiso]; omega
    have hGinv_iff : ∀ B : V →ₗ[K] V →ₗ[K] K,
        eMat B ∈ Representation.invariants ρM ↔ IsGInvBilin ρ B := by
      intro B
      have h1 : B ∈ Representation.invariants (Representation.linHom ρ (Representation.dual ρ)) ↔
        IsGInvBilin ρ B := by
        constructor
        · intro hB g u v
          have h := LinearMap.congr_fun (LinearMap.congr_fun (hB g⁻¹) u) v
          change B (ρ (g⁻¹)⁻¹ u) (ρ (g⁻¹)⁻¹ v) = B u v at h
          rwa [inv_inv] at h
        · intro hB g
          ext u v
          change B (ρ g⁻¹ u) (ρ g⁻¹ v) = B u v
          exact hB g⁻¹ u v
      rw [← h1]
      constructor
      · intro hA g
        apply eMat.injective
        rw [heMat_act g B, hA g]
      · intro hB g
        rw [← heMat_act g B, hB g]
    have hSymM_iff : ∀ B : V →ₗ[K] V →ₗ[K] K, eMat B ∈ SymM ↔ LinearMap.IsSymm B := by
      intro B
      rw [LinearMap.isSymm_def]
      simp only [RingHom.id_apply]
      constructor
      · intro hA u v
        rw [← b.sum_repr u, ← b.sum_repr v]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        have hij : B (b j) (b i) = B (b i) (b j) := congrFun (congrFun hA i) j
        rw [hij]; ring
      · intro hB
        ext i j
        exact hB (b j) (b i)
    have hAltM_iff : ∀ B : V →ₗ[K] V →ₗ[K] K, eMat B ∈ AltM ↔ LinearMap.IsAlt B := by
      intro B
      constructor
      · intro hA v
        have hskew_ij : ∀ i j : Fin d, B (b j) (b i) = -B (b i) (b j) := fun i j =>
          congrFun (congrFun hA i) j
        rw [← b.sum_repr v]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        simp_rw [Finset.mul_sum]
        have hsum_neg : (∑ i : Fin d, ∑ j : Fin d, b.repr v i * (b.repr v j * B (b j) (b i))) =
            -(∑ i : Fin d, ∑ j : Fin d, b.repr v i * (b.repr v j * B (b j) (b i))) := by
          rw [← Finset.sum_neg_distrib, Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hskew_ij j i]; ring
        have h2s : (2 : K) * (∑ i : Fin d, ∑ j : Fin d,
            b.repr v i * (b.repr v j * B (b j) (b i))) = 0 := by
          linear_combination hsum_neg
        exact (mul_eq_zero.mp h2s).resolve_left h2
      · intro hB
        ext i j
        have h := hB (b i + b j)
        rw [map_add (B (b i + b j)), map_add B (b i) (b j), LinearMap.add_apply,
          LinearMap.add_apply, hB (b i), hB (b j), zero_add, add_zero] at h
        exact eq_neg_of_add_eq_zero_left h
    have hsub_ne_iff : ∀ (M_sub : Submodule K (Matrix (Fin d) (Fin d) K))
        (hM_inv : ∀ g : G, ∀ A ∈ M_sub, ρM g A ∈ M_sub)
        (P : (V →ₗ[K] V →ₗ[K] K) → Prop)
        (hPM : ∀ B : V →ₗ[K] V →ₗ[K] K, eMat B ∈ M_sub ↔ P B),
        (1 ≤ Module.finrank K (subRep ρM M_sub hM_inv).invariants) ↔
          ∃ B : V →ₗ[K] V →ₗ[K] K, B ≠ 0 ∧ IsGInvBilin ρ B ∧ P B := by
      intro M_sub hM_inv P hPM
      constructor
      · intro hpos
        have : Nontrivial (subRep ρM M_sub hM_inv).invariants :=
          Module.nontrivial_of_finrank_pos hpos
        obtain ⟨x, hne⟩ := exists_ne (0 : (subRep ρM M_sub hM_inv).invariants)
        refine ⟨eMat.symm x.val.val, fun h0 => hne (Subtype.ext (Subtype.ext (by
          rw [← eMat.apply_symm_apply x.val.val, h0, map_zero]; rfl))), ?_, ?_⟩
        · rw [← hGinv_iff, eMat.apply_symm_apply]
          intro g
          exact congrArg Subtype.val (x.property g)
        · rw [← hPM, eMat.apply_symm_apply]; exact x.val.property
      · rintro ⟨B, hBne, hBinv, hBP⟩
        have hAM : eMat B ∈ M_sub := (hPM B).mpr hBP
        have hmem : (⟨eMat B, hAM⟩ : M_sub) ∈ (subRep ρM M_sub hM_inv).invariants :=
          fun g => Subtype.ext ((hGinv_iff B).mpr hBinv g)
        have : Nontrivial (subRep ρM M_sub hM_inv).invariants :=
          ⟨⟨⟨⟨eMat B, hAM⟩, hmem⟩, 0, fun h0 =>
            hBne ((map_eq_zero_iff eMat eMat.injective).mp (congrArg (fun z => z.val.val) h0))⟩⟩
        exact Nat.succ_le_of_lt
          (Module.finrank_pos (R := K) (M := (subRep ρM M_sub hM_inv).invariants))
    have hSym_ne_iff : (1 ≤ nS) ↔
        ∃ B : V →ₗ[K] V →ₗ[K] K, B ≠ 0 ∧ IsGInvBilin ρ B ∧ LinearMap.IsSymm B :=
      hsub_ne_iff SymM hSym_inv LinearMap.IsSymm hSymM_iff
    have hAlt_ne_iff : (1 ≤ nA) ↔
        ∃ B : V →ₗ[K] V →ₗ[K] K, B ≠ 0 ∧ IsGInvBilin ρ B ∧ LinearMap.IsAlt B :=
      hsub_ne_iff AltM hAlt_inv LinearMap.IsAlt hAltM_iff
    have hneg1_ne_1 : (-1 : K) ≠ 1 := fun h => h2 (by linear_combination -h)
    have h1_ne_0 : (1 : K) ≠ 0 := one_ne_zero
    have hneg1_ne_0 : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have hcases : (nS = 1 ∧ nA = 0) ∨ (nS = 0 ∧ nA = 1) ∨ (nS = 0 ∧ nA = 0) := by omega
    have htri : frobeniusSchurInd ρ = 1 ∨ frobeniusSchurInd ρ = 0 ∨ frobeniusSchurInd ρ = -1 := by
      rcases hcases with ⟨hS, hA⟩ | ⟨hS, hA⟩ | ⟨hS, hA⟩
      · left; rw [hnu_eq, hS, hA]; simp
      · right; right; rw [hnu_eq, hS, hA]; simp
      · right; left; rw [hnu_eq, hS, hA]; simp
    have hnu1_iff : frobeniusSchurInd ρ = 1 ↔ 1 ≤ nS := by
      rcases hcases with ⟨hS, hA⟩ | ⟨hS, hA⟩ | ⟨hS, hA⟩
      · rw [hnu_eq, hS, hA]; simp
      · rw [hnu_eq, hS, hA]; simp [hneg1_ne_1]
      · rw [hnu_eq, hS, hA]; simp [h1_ne_0.symm]
    have hnum1_iff : frobeniusSchurInd ρ = -1 ↔ 1 ≤ nA := by
      rcases hcases with ⟨hS, hA⟩ | ⟨hS, hA⟩ | ⟨hS, hA⟩
      · rw [hnu_eq, hS, hA]; simp [hneg1_ne_1.symm]
      · rw [hnu_eq, hS, hA]; simp
      · rw [hnu_eq, hS, hA]; simp [hneg1_ne_0.symm]
    have hnu0_iff : frobeniusSchurInd ρ = 0 ↔ nS + nA = 0 := by
      rcases hcases with ⟨hS, hA⟩ | ⟨hS, hA⟩ | ⟨hS, hA⟩
      · rw [hnu_eq, hS, hA]; simp [h1_ne_0]
      · rw [hnu_eq, hS, hA]; simp [hneg1_ne_0]
      · rw [hnu_eq, hS, hA]; simp
    have hiso_iff : nS + nA = 0 ↔ ¬ IsIsoRep ρ (Representation.dual ρ) := by
      rw [hsum_nSnA]
      by_cases hiso : IsIsoRep ρ (Representation.dual ρ)
      · rw [finrank_intertwiner_irred_iso hirr hiso]; simp [hiso]
      · rw [finrank_intertwiner_irred_noniso hirr hdual_irred hiso]; simp [hiso]
    refine ⟨htri, hnu1_iff.trans hSym_ne_iff, hnum1_iff.trans hAlt_ne_iff, fun hm1 => ?_,
      hnu0_iff.trans hiso_iff⟩
    obtain ⟨B, hBne, hBinv, hBa⟩ := (hnum1_iff.trans hAlt_ne_iff).mp hm1
    have hnd : ∀ u : V, (∀ v : V, B u v = 0) → u = 0 := by
      let rad : Submodule K V :=
        { carrier := {u : V | ∀ v : V, B u v = 0}
          zero_mem' := fun v => by simp
          add_mem' := fun ha hb v => by rw [map_add, LinearMap.add_apply, ha v, hb v, add_zero]
          smul_mem' := fun c _ hu v => by rw [map_smul, LinearMap.smul_apply, hu v, smul_zero] }
      have hrad_inv : ∀ g : G, ∀ u ∈ rad, ρ g u ∈ rad := by
        intro g u hu v
        have h := hBinv g u (ρ g⁻¹ v)
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one] at h
        change B (ρ g u) v = B u (ρ g⁻¹ v) at h
        rw [h, hu (ρ g⁻¹ v)]
      rcases ((isIrreducible_iff _).mp hirr).right rad hrad_inv with hbot | htop
      · intro u hu
        have hm : u ∈ rad := hu
        rwa [hbot, Submodule.mem_bot] at hm
      · exfalso
        apply hBne
        ext u v
        exact (htop ▸ Submodule.mem_top : u ∈ rad) v
    exact even_finrank_of_nondeg_alt (Module.finrank K V) rfl B hBa hnd
  · -- Involution count across ALL coprime characteristics (including char 2 for odd |G|).
    intro r d S
    obtain ⟨mult_reg, hmult_reg, _, _, hchar_reg⟩ :=
      exists_mult_decomp_in_system hcard S (regRepFun K G)
    have hmult_eq_d : ∀ i : Fin r, mult_reg i = d i := fun i => by
      rw [hmult_reg i, (intertwinerRegEquiv (S.rep i)).finrank_eq, Module.finrank_pi,
        Fintype.card_fin]
    have hreg_char : ∀ x : G, Representation.character (regRepFun K G) x =
        if x = 1 then (Fintype.card G : K) else 0 := by
      intro x
      dsimp only [Representation.character]
      let bG := Pi.basisFun K G
      rw [LinearMap.trace_eq_matrix_trace K bG, Matrix.trace]
      have hdiag : ∀ y : G,
          (LinearMap.toMatrix bG bG ((regRepFun K G) x)) y y = if x = 1 then 1 else 0 := by
        intro y
        rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
        change (Pi.single y (1 : K) : G → K) (x⁻¹ * y) = if x = 1 then 1 else 0
        by_cases hx : x = 1
        · subst hx; simp
        · have hne : x⁻¹ * y ≠ y :=
            fun h => hx (inv_eq_one.mp (mul_right_cancel (h.trans (one_mul y).symm)))
          simp [hx]
      simp_rw [Matrix.diag_apply, hdiag]
      by_cases hx : x = 1
      · simp only [hx, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      · simp only [hx, ↓reduceIte, Finset.sum_const_zero]
    calc ∑ i : Fin r, frobeniusSchurInd (S.rep i) * (d i : K)
        = (Fintype.card G : K)⁻¹ * ∑ g : G,
            ∑ i : Fin r, (d i : K) * Representation.character (S.rep i) (g ^ 2) := by
          dsimp only [frobeniusSchurInd]
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => ?_
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = (Fintype.card G : K)⁻¹ * ∑ g : G, Representation.character (regRepFun K G) (g ^ 2) := by
          congr 1
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [hchar_reg (g ^ 2)]
          exact Finset.sum_congr rfl fun i _ => by rw [hmult_eq_d i]
      _ = ((Finset.univ.filter fun g : G => g ^ 2 = 1).card : K) := by
          simp_rw [hreg_char]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            mul_comm _ (Fintype.card G : K), ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]



section Part3D8Q8Private

private noncomputable def completeIrrepSystem_of_sum_sq_eq_card {K : Type u} {G : Type v}
    [Field K] [IsAlgClosed K] [Group G] [Fintype G]
    (hcard : (Fintype.card G : K) ≠ 0) {r : ℕ} {d : Fin r → ℕ}
    (rep : ∀ i : Fin r, Representation K G (Fin (d i) → K))
    (hirred : ∀ i : Fin r, (rep i).IsIrreducible)
    (hpw : ∀ i j : Fin r, i ≠ j → ¬ Nonempty ((rep i).Equiv (rep j)))
    (hsum : ∑ i : Fin r, d i ^ 2 = Fintype.card G) :
    CompleteIrrepSystem K G r d where
  rep := rep
  irred := hirred
  pairwise_noniso := hpw
  complete := fun ρ hρ => by
    let := Classical.decEq G
    obtain ⟨r', d', ⟨S'⟩⟩ := exists_completeIrrepSystem K G hcard
    have hsum' : ∑ j : Fin r', d' j ^ 2 = Fintype.card G :=
      (schur_second_orthogonality_and_class_functions hcard S').right.left
    have hd'_pos : ∀ j : Fin r', 1 ≤ d' j := fun j =>
      ((schur_second_orthogonality_and_class_functions hcard S').left j).left
    let φ : Fin r → Fin r' := fun i => (S'.complete (rep i) (hirred i)).choose
    have hφ_iso : ∀ i : Fin r, IsIsoRep (rep i) (S'.rep (φ i)) :=
      fun i => (S'.complete (rep i) (hirred i)).choose_spec
    have hφ_inj : Function.Injective φ := by
      intro i₁ i₂ heq
      by_contra hne
      have hiso : IsIsoRep (rep i₁) (rep i₂) :=
        isIsoGroupRep_trans (hφ_iso i₁)
          (isIsoGroupRep_symm (heq ▸ hφ_iso i₂))
      exact hpw i₁ i₂ hne hiso
    have hφ_deg : ∀ i : Fin r, d' (φ i) = d i := by
      intro i
      obtain ⟨e, _⟩ := nonempty_equiv_iff.mp (hφ_iso i)
      have h := e.finrank_eq
      rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at h
      exact h.symm
    have hφ_surj : Function.Surjective φ := by
      by_contra hnot
      rw [Function.Surjective] at hnot
      push Not at hnot
      obtain ⟨j₀, hj₀⟩ := hnot
      have hsub : Finset.univ.image φ ⊆ Finset.univ.erase j₀ := by
        intro y hy
        rw [Finset.mem_image] at hy
        obtain ⟨i, _, rfl⟩ := hy
        exact Finset.mem_erase.mpr ⟨hj₀ i, Finset.mem_univ _⟩
      have hsum_img : ∑ j ∈ Finset.univ.image φ, d' j ^ 2 = Fintype.card G := by
        rw [Finset.sum_image (fun a _ b _ h => hφ_inj h)]
        rw [← hsum]
        exact Finset.sum_congr rfl fun i _ => by rw [hφ_deg i]
      have hle : ∑ j ∈ Finset.univ.image φ, d' j ^ 2 ≤ ∑ j ∈ Finset.univ.erase j₀, d' j ^ 2 :=
        Finset.sum_le_sum_of_subset hsub
      have hadd : d' j₀ ^ 2 + ∑ j ∈ Finset.univ.erase j₀, d' j ^ 2 =
          ∑ j : Fin r', d' j ^ 2 := Finset.add_sum_erase Finset.univ (fun j => d' j ^ 2)
            (Finset.mem_univ j₀)
      have hj₀_pos : 1 ≤ d' j₀ ^ 2 := by have := hd'_pos j₀; nlinarith
      omega
    obtain ⟨j, hiso⟩ := S'.complete ρ hρ
    obtain ⟨i, rfl⟩ := hφ_surj j
    exact ⟨i, isIsoGroupRep_trans hiso (isIsoGroupRep_symm (hφ_iso i))⟩
private theorem submodule_eq_bot_of_finrank_zero {K : Type u} {V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {W : Submodule K V} (h0 : Module.finrank K W = 0) : W = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  by_contra hne
  have hnt : Nontrivial W := ⟨⟨⟨v, hv⟩, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
  have hpos : 0 < Module.finrank K W := Module.finrank_pos
  omega

private def rep1D {K : Type u} {G : Type v} [Field K] [Group G]
    (χ : G →* K) : Representation K G (Fin 1 → K) where
  toFun g := χ g • LinearMap.id
  map_one' := by rw [map_one, one_smul]; rfl
  map_mul' g₁ g₂ := by
    apply LinearMap.ext; intro v; funext i
    change χ (g₁ * g₂) * v i = χ g₁ * (χ g₂ * v i)
    rw [map_mul, mul_assoc]

private theorem repChar_rep1D {K : Type u} {G : Type v} [Field K] [Group G]
    (χ : G →* K) (g : G) : (rep1D χ).character g = χ g := by
  change LinearMap.trace K (Fin 1 → K) (χ g • LinearMap.id) = χ g
  rw [map_smul, LinearMap.trace_id, Module.finrank_pi, Fintype.card_fin, Nat.cast_one,
    smul_eq_mul, mul_one]

private theorem isIrred_rep1D {K : Type u} {G : Type v} [Field K] [Group G]
    (χ : G →* K) : (rep1D χ).IsIrreducible := by
  rw [isIrreducible_iff]
  refine ⟨⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h 0)⟩⟩, fun W _ => ?_⟩
  have hle : Module.finrank K W ≤ 1 := by
    have h := Submodule.finrank_le W
    rw [Module.finrank_pi, Fintype.card_fin] at h
    exact h
  by_cases h0 : Module.finrank K W = 0
  · exact Or.inl (submodule_eq_bot_of_finrank_zero h0)
  · right
    have htop : Module.finrank K W = Module.finrank K (Fin 1 → K) := by
      rw [Module.finrank_pi, Fintype.card_fin]; omega
    exact Submodule.eq_top_of_finrank_eq htop

private def rep2D {K : Type u} {G : Type v} [Field K] [Group G]
    (M : G →* Matrix (Fin 2) (Fin 2) K) : Representation K G (Fin 2 → K) where
  toFun g := Matrix.mulVecLin (M g)
  map_one' := by
    apply LinearMap.ext; intro v
    change (M 1).mulVec v = v
    rw [map_one, Matrix.one_mulVec]
  map_mul' g₁ g₂ := by
    apply LinearMap.ext; intro v
    change (M (g₁ * g₂)).mulVec v = (M g₁).mulVec ((M g₂).mulVec v)
    rw [map_mul, Matrix.mulVec_mulVec]

private theorem repChar_rep2D {K : Type u} {G : Type v} [Field K] [Group G]
    (M : G →* Matrix (Fin 2) (Fin 2) K) (g : G) :
    (rep2D M).character g = M g 0 0 + M g 1 1 := by
  change LinearMap.trace K (Fin 2 → K) (Matrix.mulVecLin (M g)) = M g 0 0 + M g 1 1
  let b := Pi.basisFun K (Fin 2)
  rw [LinearMap.trace_eq_matrix_trace K b, Matrix.trace]
  have hto : LinearMap.toMatrix b b (Matrix.mulVecLin (M g)) = M g := by
    ext i j
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    change (M g).mulVec (Pi.single j 1) i = M g i j
    simp [Matrix.mulVec_single]
  rw [hto, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply]

private theorem isIrred_rep2D_of_no_common_eigenvector {K : Type u} {G : Type v} [Field K]
    [Group G] (M : G →* Matrix (Fin 2) (Fin 2) K)
    (hno : ∀ (v : Fin 2 → K), v ≠ 0 →
      ¬ (∀ g : G, ∃ c : K, (M g).mulVec v = c • v)) :
    (rep2D M).IsIrreducible := by
  rw [isIrreducible_iff]
  refine ⟨⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h 0)⟩⟩, fun W hW => ?_⟩
  have hle : Module.finrank K W ≤ 2 := by
    have h := Submodule.finrank_le W
    rw [Module.finrank_pi, Fintype.card_fin] at h
    exact h
  by_cases h0 : Module.finrank K W = 0
  · exact Or.inl (submodule_eq_bot_of_finrank_zero h0)
  · by_cases h2 : Module.finrank K W = 2
    · right
      have htop : Module.finrank K W = Module.finrank K (Fin 2 → K) := by
        rw [Module.finrank_pi, Fintype.card_fin]; exact h2
      exact Submodule.eq_top_of_finrank_eq htop
    · exfalso
      have h1 : Module.finrank K W = 1 := by omega
      have hnt : Nontrivial W := Module.nontrivial_of_finrank_pos (by rw [h1]; omega)
      obtain ⟨w, hw_ne⟩ := exists_ne (0 : W)
      have hv_ne : w.val ≠ 0 := fun h => hw_ne (Subtype.ext h)
      have hspan : Submodule.span K ({w.val} : Set (Fin 2 → K)) = W := by
        have hle_W : Submodule.span K ({w.val} : Set (Fin 2 → K)) ≤ W :=
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr w.property)
        have hfr : Module.finrank K (Submodule.span K ({w.val} : Set (Fin 2 → K))) =
            Module.finrank K W := by
          rw [finrank_span_singleton hv_ne, h1]
        exact Submodule.eq_of_le_of_finrank_eq hle_W hfr
      refine hno w.val hv_ne fun g => ?_
      have hmem : (M g).mulVec w.val ∈ Submodule.span K ({w.val} : Set (Fin 2 → K)) := by
        rw [hspan]; exact hW g w.val w.property
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      exact ⟨c, hc.symm⟩

private theorem no_common_eigenvector_diag_antidiag {K : Type u} [Field K]
    (a b c d : K) (hab : a ≠ b) (hc : c ≠ 0) (hd : d ≠ 0) (v : Fin 2 → K) (hv : v ≠ 0)
    (h1 : ∃ lam1 : K, !![a, 0; 0, b].mulVec v = lam1 • v)
    (h2 : ∃ lam2 : K, !![0, c; d, 0].mulVec v = lam2 • v) : False := by
  obtain ⟨lam1, hlam1⟩ := h1
  obtain ⟨lam2, hlam2⟩ := h2
  have ha : a * v 0 = lam1 * v 0 := by
    have h := congrFun hlam1 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  have hb : b * v 1 = lam1 * v 1 := by
    have h := congrFun hlam1 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  have hcv : c * v 1 = lam2 * v 0 := by
    have h := congrFun hlam2 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  have hdv : d * v 0 = lam2 * v 1 := by
    have h := congrFun hlam2 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := fun hv1 => hv (by ext k; fin_cases k <;> assumption)
    rw [hv0, mul_zero] at hcv
    exact mul_ne_zero hc hv1 hcv
  · have hlam1_eq : lam1 = a := by
      have h : (lam1 - a) * v 0 = 0 := by linear_combination -ha
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hv0)
    rw [hlam1_eq] at hb
    have hba : (a - b) * v 1 = 0 := by linear_combination -hb
    have hv1 : v 1 = 0 := (mul_eq_zero.mp hba).resolve_left (sub_ne_zero.mpr hab)
    rw [hv1, mul_zero] at hdv
    exact mul_ne_zero hd hv0 hdv

private theorem not_isIso_of_repChar_ne {K : Type u} {G : Type v} {V₁ : Type*} {V₂ : Type*}
    [Field K] [Group G] [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] {ρ₁ : Representation K G V₁} {ρ₂ : Representation K G V₂}
    (g : G) (hne : ρ₁.character g ≠ ρ₂.character g) : ¬ Nonempty (ρ₁.Equiv ρ₂) :=
  fun h => hne (repChar_eq_of_isIso h g)

private theorem not_isIso_of_finrank_ne {K : Type u} {G : Type v} {V₁ : Type*} {V₂ : Type*}
    [Field K] [Group G] [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] {ρ₁ : Representation K G V₁} {ρ₂ : Representation K G V₂}
    (hne : Module.finrank K V₁ ≠ Module.finrank K V₂) : ¬ Nonempty (ρ₁.Equiv ρ₂) := by
  rintro ⟨e⟩
  exact hne e.toLinearEquiv.finrank_eq

private def isEvenZ4 (a : ZMod 4) : Bool := a == 0 || a == 2

private theorem isEvenZ4_add (a b : ZMod 4) :
    isEvenZ4 (a + b) = (isEvenZ4 a == isEvenZ4 b) := by revert a b; decide

private theorem isEvenZ4_sub (a b : ZMod 4) :
    isEvenZ4 (a - b) = (isEvenZ4 a == isEvenZ4 b) := by revert a b; decide

private def sgn4 {K : Type u} [Field K] (a : ZMod 4) : K :=
  if isEvenZ4 a then 1 else -1

private theorem sgn4_add {K : Type u} [Field K] (a b : ZMod 4) :
    sgn4 (K := K) (a + b) = sgn4 a * sgn4 b := by
  dsimp only [sgn4]
  rw [isEvenZ4_add]
  cases isEvenZ4 a <;> cases isEvenZ4 b <;> norm_num

private theorem sgn4_sub {K : Type u} [Field K] (a b : ZMod 4) :
    sgn4 (K := K) (a - b) = sgn4 a * sgn4 b := by
  dsimp only [sgn4]
  rw [isEvenZ4_sub]
  cases isEvenZ4 a <;> cases isEvenZ4 b <;> norm_num

private def rotGen {K : Type u} [Field K] : Matrix (Fin 2) (Fin 2) K :=
  !![0, -1; 1, 0]

private def refMat0 {K : Type u} [Field K] : Matrix (Fin 2) (Fin 2) K :=
  !![1, 0; 0, -1]

private theorem rotGen_sq {K : Type u} [Field K] :
    rotGen (K := K) * rotGen = -(1 : Matrix (Fin 2) (Fin 2) K) := by
  ext p q; fin_cases p <;> fin_cases q <;>
    simp [rotGen, Matrix.mul_apply, Fin.sum_univ_two]

private theorem rotGen_pow_four {K : Type u} [Field K] :
    (rotGen (K := K)) ^ 4 = 1 := by
  calc (rotGen (K := K)) ^ 4 = (rotGen * rotGen) * (rotGen * rotGen) := by
        simp [pow_succ, Matrix.mul_assoc]
    _ = (-1) * (-1) := by rw [rotGen_sq]
    _ = 1 := by simp

private theorem rotGen_pow_mod {K : Type u} [Field K] (n : ℕ) :
    (rotGen (K := K)) ^ (n % 4) = rotGen ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 4]
  rw [pow_add, pow_mul, rotGen_pow_four, one_pow, one_mul]

private def rotMat4 {K : Type u} [Field K] (a : ZMod 4) : Matrix (Fin 2) (Fin 2) K :=
  (rotGen (K := K)) ^ a.val

private theorem rotMat4_mul {K : Type u} [Field K] (a b : ZMod 4) :
    rotMat4 (K := K) (a + b) = rotMat4 a * rotMat4 b := by
  dsimp only [rotMat4]
  rw [ZMod.val_add, rotGen_pow_mod, pow_add]

private theorem rotGen_conj {K : Type u} [Field K] :
    rotGen (K := K) * refMat0 = refMat0 * rotGen ^ 3 := by
  have h3 : (rotGen (K := K)) ^ 3 = -rotGen := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq, rotGen_sq, neg_mul, one_mul]
  rw [h3]
  ext p q; fin_cases p <;> fin_cases q <;>
    simp [rotGen, refMat0, Matrix.mul_apply, Fin.sum_univ_two]

private theorem rotGen_pow_conj {K : Type u} [Field K] (n : ℕ) :
    (rotGen (K := K)) ^ n * refMat0 = refMat0 * rotGen ^ (3 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, rotGen_conj, Matrix.mul_assoc,
      ← pow_add]
    congr 2; omega

private theorem rotMat4_conj {K : Type u} [Field K] (a : ZMod 4) :
    rotMat4 (K := K) a * refMat0 = refMat0 * rotMat4 (-a) := by
  dsimp only [rotMat4]
  rw [rotGen_pow_conj, ← rotGen_pow_mod (3 * a.val)]
  have hmod : ∀ x : ZMod 4, (3 * x.val) % 4 = (-x).val := by decide
  rw [hmod a]

private theorem refMat0_sq {K : Type u} [Field K] :
    refMat0 (K := K) * refMat0 = 1 := by
  ext p q; fin_cases p <;> fin_cases q <;>
    simp [refMat0, Matrix.mul_apply, Fin.sum_univ_two]

private def matD8 {K : Type u} [Field K] : DihedralGroup 4 →* Matrix (Fin 2) (Fin 2) K where
  toFun := fun g => match g with
    | DihedralGroup.r a => rotMat4 a
    | DihedralGroup.sr a => refMat0 * rotMat4 a
  map_one' := by
    change rotMat4 (0 : ZMod 4) = 1
    simp [rotMat4]
  map_mul' := fun a b => by
    rcases a with a | a <;> rcases b with b | b
    · exact rotMat4_mul a b
    · simp only [DihedralGroup.r_mul_sr]
      rw [← Matrix.mul_assoc, rotMat4_conj a, Matrix.mul_assoc, ← rotMat4_mul, neg_add_eq_sub]
    · simp only [DihedralGroup.sr_mul_r]
      rw [Matrix.mul_assoc, ← rotMat4_mul]
    · simp only [DihedralGroup.sr_mul_sr]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (rotMat4 a) refMat0, rotMat4_conj a,
        ← Matrix.mul_assoc refMat0 (refMat0 * rotMat4 (-a)), ← Matrix.mul_assoc refMat0 refMat0,
        refMat0_sq, one_mul, ← rotMat4_mul, neg_add_eq_sub]

private theorem trace_matD8 {K : Type u} [Field K] (g : DihedralGroup 4) :
    (rep2D (matD8 (K := K))).character g =
      match g with
      | DihedralGroup.r a => if a = 0 then 2 else if a = 2 then -2 else 0
      | DihedralGroup.sr _ => 0 := by
  rw [repChar_rep2D]
  have hR0 : rotMat4 (K := K) 0 = 1 := by simp [rotMat4]
  have hR1 : rotMat4 (K := K) 1 = rotGen := by
    have hv : (1 : ZMod 4).val = 1 := rfl
    dsimp only [rotMat4]; rw [hv, pow_one]
  have hR2 : rotMat4 (K := K) 2 = -1 := by
    have hv : (2 : ZMod 4).val = 2 := rfl
    dsimp only [rotMat4]; rw [hv, sq, rotGen_sq]
  have hR3 : rotMat4 (K := K) 3 = -rotGen := by
    have hv : (3 : ZMod 4).val = 3 := rfl
    dsimp only [rotMat4]; rw [hv, show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq, rotGen_sq,
      neg_mul, one_mul]
  rcases g with a | a
  · fin_cases a
    · change rotMat4 (K := K) 0 0 0 + rotMat4 (K := K) 0 1 1 = 2
      rw [hR0]; simp; ring
    · change rotMat4 (K := K) 1 0 0 + rotMat4 (K := K) 1 1 1 = 0
      rw [hR1]; simp [rotGen]
    · change rotMat4 (K := K) 2 0 0 + rotMat4 (K := K) 2 1 1 = -2
      rw [hR2]; simp; ring
    · change rotMat4 (K := K) 3 0 0 + rotMat4 (K := K) 3 1 1 = 0
      rw [hR3]; simp [rotGen]
  · have hsr : ∀ x : ZMod 4, matD8 (K := K) (DihedralGroup.sr x) = refMat0 * rotMat4 x :=
      fun _ => rfl
    rw [hsr]
    have hcases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by revert a; decide
    rcases hcases with rfl | rfl | rfl | rfl
    · rw [hR0, mul_one]; simp [refMat0]
    · rw [hR1]; simp [refMat0, rotGen, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [hR2, mul_neg, mul_one]; simp [refMat0]
    · rw [hR3, mul_neg]; simp [refMat0, rotGen]

private def qIMat {K : Type u} [Field K] (ι : K) : Matrix (Fin 2) (Fin 2) K :=
  !![ι, 0; 0, -ι]

private def qJMat {K : Type u} [Field K] : Matrix (Fin 2) (Fin 2) K :=
  !![0, 1; -1, 0]

private theorem qIMat_sq {K : Type u} [Field K] (ι : K) (hι : ι ^ 2 = -1) :
    qIMat ι * qIMat ι = -(1 : Matrix (Fin 2) (Fin 2) K) := by
  have hι2 : ι * ι = -1 := by rw [← sq, hι]
  ext p q; fin_cases p <;> fin_cases q <;>
    simp [qIMat, Matrix.mul_apply, Fin.sum_univ_two, hι2]

private theorem qIMat_pow_four {K : Type u} [Field K] (ι : K) (hι : ι ^ 2 = -1) :
    (qIMat ι) ^ 4 = 1 := by
  calc (qIMat ι) ^ 4 = (qIMat ι * qIMat ι) * (qIMat ι * qIMat ι) := by
        simp [pow_succ, Matrix.mul_assoc]
    _ = (-1) * (-1) := by rw [qIMat_sq ι hι]
    _ = 1 := by simp

private theorem qIMat_pow_mod {K : Type u} [Field K] (ι : K) (hι : ι ^ 2 = -1) (n : ℕ) :
    (qIMat ι) ^ (n % 4) = (qIMat ι) ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 4]
  rw [pow_add, pow_mul, qIMat_pow_four ι hι, one_pow, one_mul]

private def qIMat4 {K : Type u} [Field K] (ι : K) (a : ZMod 4) : Matrix (Fin 2) (Fin 2) K :=
  (qIMat ι) ^ a.val

private theorem qIMat4_mul {K : Type u} [Field K] (ι : K) (hι : ι ^ 2 = -1) (a b : ZMod 4) :
    qIMat4 ι (a + b) = qIMat4 ι a * qIMat4 ι b := by
  dsimp only [qIMat4]
  rw [ZMod.val_add, qIMat_pow_mod ι hι, pow_add]

private theorem qIMat_conj {K : Type u} [Field K] (ι : K) (hι : ι ^ 2 = -1) :
    qIMat ι * qJMat = qJMat * (qIMat ι) ^ 3 := by
  have h3 : (qIMat ι) ^ 3 = -qIMat ι := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq, qIMat_sq ι hι, neg_mul, one_mul]
  rw [h3]
  ext p q; fin_cases p <;> fin_cases q <;>
    simp [qIMat, qJMat, Matrix.mul_apply, Fin.sum_univ_two]

private theorem qIMat_pow_conj {K : Type u} [Field K] (ι : K) (hι : ι ^ 2 = -1) (n : ℕ) :
    (qIMat ι) ^ n * qJMat = qJMat * (qIMat ι) ^ (3 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, qIMat_conj ι hι, Matrix.mul_assoc,
      ← pow_add]
    congr 2; omega

private theorem qIMat4_conj {K : Type u} [Field K] (ι : K) (hι : ι ^ 2 = -1) (a : ZMod 4) :
    qIMat4 ι a * qJMat = qJMat * qIMat4 ι (-a) := by
  dsimp only [qIMat4]
  rw [qIMat_pow_conj ι hι, ← qIMat_pow_mod ι hι (3 * a.val)]
  have hmod : ∀ x : ZMod 4, (3 * x.val) % 4 = (-x).val := by decide
  rw [hmod a]

private theorem qJMat_sq {K : Type u} [Field K] :
    qJMat (K := K) * qJMat = -(1 : Matrix (Fin 2) (Fin 2) K) := by
  ext p q; fin_cases p <;> fin_cases q <;>
    simp [qJMat, Matrix.mul_apply, Fin.sum_univ_two]

private def matQ8 {K : Type u} [Field K] (ι : K) (hι : ι ^ 2 = -1) :
    QuaternionGroup 2 →* Matrix (Fin 2) (Fin 2) K where
  toFun := fun g => match g with
    | QuaternionGroup.a a => qIMat4 ι a
    | QuaternionGroup.xa a => qJMat * qIMat4 ι a
  map_one' := by
    change qIMat4 ι (0 : ZMod 4) = 1
    simp [qIMat4]
  map_mul' := fun g₁ g₂ => by
    rcases g₁ with a | a <;> rcases g₂ with b | b
    · exact qIMat4_mul ι hι a b
    · simp only [QuaternionGroup.a_mul_xa]
      rw [← Matrix.mul_assoc, qIMat4_conj ι hι a, Matrix.mul_assoc, ← qIMat4_mul ι hι,
        neg_add_eq_sub]
    · simp only [QuaternionGroup.xa_mul_a]
      rw [Matrix.mul_assoc, ← qIMat4_mul ι hι]
    · simp only [QuaternionGroup.xa_mul_xa]
      have h2 : qIMat4 ι (2 : ZMod 4) = -1 := by
        have hv : (2 : ZMod 4).val = 2 := rfl
        dsimp only [qIMat4]; rw [hv, sq, qIMat_sq ι hι]
      change qIMat4 ι ((2 : ZMod 4) + b - a) = (qJMat * qIMat4 ι a) * (qJMat * qIMat4 ι b)
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (qIMat4 ι a) qJMat, qIMat4_conj ι hι a,
        ← Matrix.mul_assoc qJMat (qJMat * qIMat4 ι (-a)), ← Matrix.mul_assoc qJMat qJMat,
        qJMat_sq, ← h2, ← qIMat4_mul ι hι, ← qIMat4_mul ι hι]
      congr 1; ring

private theorem trace_matQ8 {K : Type u} [Field K] (ι : K) (hι : ι ^ 2 = -1)
    (g : QuaternionGroup 2) :
    (rep2D (matQ8 ι hι)).character g =
      match g with
      | QuaternionGroup.a a => if a = 0 then 2 else if a = 2 then -2 else 0
      | QuaternionGroup.xa _ => 0 := by
  rw [repChar_rep2D]
  have hI0 : qIMat4 ι 0 = 1 := by simp [qIMat4]
  have hI1 : qIMat4 ι 1 = qIMat ι := by
    have hv : (1 : ZMod 4).val = 1 := rfl
    dsimp only [qIMat4]; rw [hv, pow_one]
  have hI2 : qIMat4 ι 2 = -1 := by
    have hv : (2 : ZMod 4).val = 2 := rfl
    dsimp only [qIMat4]; rw [hv, sq, qIMat_sq ι hι]
  have hI3 : qIMat4 ι 3 = -qIMat ι := by
    have hv : (3 : ZMod 4).val = 3 := rfl
    dsimp only [qIMat4]; rw [hv, show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq, qIMat_sq ι hι,
      neg_mul, one_mul]
  rcases g with a | a
  · fin_cases a
    · change qIMat4 ι 0 0 0 + qIMat4 ι 0 1 1 = 2
      rw [hI0]; simp; ring
    · change qIMat4 ι 1 0 0 + qIMat4 ι 1 1 1 = 0
      rw [hI1]; simp [qIMat]
    · change qIMat4 ι 2 0 0 + qIMat4 ι 2 1 1 = -2
      rw [hI2]; simp; ring
    · change qIMat4 ι 3 0 0 + qIMat4 ι 3 1 1 = 0
      rw [hI3]; simp [qIMat]
  · have hxa : ∀ x : ZMod 4, matQ8 ι hι (QuaternionGroup.xa x) = qJMat * qIMat4 ι x := fun _ => rfl
    rw [hxa]
    have hcases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by revert a; decide
    rcases hcases with rfl | rfl | rfl | rfl
    · rw [hI0, mul_one]; simp [qJMat]
    · rw [hI1]; simp [qJMat, qIMat, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [hI2, mul_neg, mul_one]; simp [qJMat]
    · rw [hI3, mul_neg]; simp [qJMat, qIMat]

private def d8ClassAt : Fin 5 → Finset (DihedralGroup 4)
  | ⟨0, _⟩ => {DihedralGroup.r 0}
  | ⟨1, _⟩ => {DihedralGroup.r 2}
  | ⟨2, _⟩ => {DihedralGroup.r 1, DihedralGroup.r 3}
  | ⟨3, _⟩ => {DihedralGroup.sr 0, DihedralGroup.sr 2}
  | ⟨4, _⟩ => {DihedralGroup.sr 1, DihedralGroup.sr 3}

private def q8ClassAt : Fin 5 → Finset (QuaternionGroup 2)
  | ⟨0, _⟩ => {QuaternionGroup.a 0}
  | ⟨1, _⟩ => {QuaternionGroup.a 2}
  | ⟨2, _⟩ => {QuaternionGroup.a 1, QuaternionGroup.a 3}
  | ⟨3, _⟩ => {QuaternionGroup.xa 0, QuaternionGroup.xa 2}
  | ⟨4, _⟩ => {QuaternionGroup.xa 1, QuaternionGroup.xa 3}

private theorem d8ClassAt_mem (idx : Fin 5) :
    d8ClassAt idx ∈ conjClassesFinset (DihedralGroup 4) := by
  fin_cases idx <;> decide

private theorem q8ClassAt_mem (idx : Fin 5) :
    q8ClassAt idx ∈ conjClassesFinset (QuaternionGroup 2) := by
  fin_cases idx <;> decide

private noncomputable def fin5EquivConjClasses {G : Type v} [Group G] [Fintype G] [DecidableEq G]
    (cls : Fin 5 → Finset G) (hmem : ∀ idx : Fin 5, cls idx ∈ conjClassesFinset G)
    (hinj : Function.Injective cls)
    (hlist : conjClassesFinset G = {cls 0, cls 1, cls 2, cls 3, cls 4}) :
    Fin 5 ≃ conjClassesFinset G :=
  Equiv.ofBijective (fun idx => ⟨cls idx, hmem idx⟩)
    ⟨fun _ _ hab => hinj (congrArg Subtype.val hab),
     by
       rintro ⟨C, hC⟩
       rw [hlist] at hC
       simp only [Finset.mem_insert, Finset.mem_singleton] at hC
       rcases hC with rfl | rfl | rfl | rfl | rfl
       · exact ⟨0, rfl⟩
       · exact ⟨1, rfl⟩
       · exact ⟨2, rfl⟩
       · exact ⟨3, rfl⟩
       · exact ⟨4, rfl⟩⟩

private noncomputable def d8ClassEquiv : Fin 5 ≃ conjClassesFinset (DihedralGroup 4) :=
  fin5EquivConjClasses d8ClassAt d8ClassAt_mem
    (fun a b hab => by revert a b hab; decide) (by decide)

private noncomputable def q8ClassEquiv : Fin 5 ≃ conjClassesFinset (QuaternionGroup 2) :=
  fin5EquivConjClasses q8ClassAt q8ClassAt_mem
    (fun a b hab => by revert a b hab; decide) (by decide)

end Part3D8Q8Private

/-- `DihedralGroup 4` (`D_8`) and `QuaternionGroup 2` (`Q_8`) have order `8`, are non-isomorphic
(`6` vs `2` solutions to `g ^ 2 = 1`), share identical character tables under a size-preserving
bijection of `ConjClasses`, and are separated by the Frobenius–Schur indicator of their unique
`2`-dimensional irreducible representation (`+1` for `D_8` vs `-1` for `Q_8`). -/
theorem dihedral8_vs_quat8_frobenius_schur_separation {K : Type u} [Field K] [IsAlgClosed K]
    (h2 : (2 : K) ≠ 0) :
    Fintype.card (DihedralGroup 4) = 8 ∧
    Fintype.card (QuaternionGroup 2) = 8 ∧
    (QuaternionGroup.a 1 : QuaternionGroup 2) ^ 2 = QuaternionGroup.a 2 ∧
    (QuaternionGroup.xa 0 : QuaternionGroup 2) ^ 2 = QuaternionGroup.a 2 ∧
    (QuaternionGroup.xa 3 : QuaternionGroup 2) ^ 2 = QuaternionGroup.a 2 ∧
    (QuaternionGroup.a 1 : QuaternionGroup 2) * QuaternionGroup.xa 0 * QuaternionGroup.xa 3 =
      QuaternionGroup.a 2 ∧
    (QuaternionGroup.a 2 : QuaternionGroup 2) ^ 2 = 1 ∧
    (QuaternionGroup.a 2 : QuaternionGroup 2) ≠ 1 ∧
    (Finset.univ.filter fun g : DihedralGroup 4 => g ^ 2 = 1).card = 6 ∧
    (Finset.univ.filter fun g : QuaternionGroup 2 => g ^ 2 = 1).card = 2 ∧
    ¬ Nonempty (DihedralGroup 4 ≃* QuaternionGroup 2) ∧
    ∃ (SD : CompleteIrrepSystem K (DihedralGroup 4) 5 ![1, 1, 1, 1, 2])
      (SQ : CompleteIrrepSystem K (QuaternionGroup 2) 5 ![1, 1, 1, 1, 2])
      (e : ConjClasses (DihedralGroup 4) ≃ ConjClasses (QuaternionGroup 2)),
      (∀ C : ConjClasses (DihedralGroup 4), Nat.card (e C).carrier = Nat.card C.carrier) ∧
      (∀ (idx : Fin 5) (C : ConjClasses (DihedralGroup 4))
        (g : DihedralGroup 4) (h : QuaternionGroup 2),
        g ∈ C.carrier → h ∈ (e C).carrier →
          (SD.rep idx).character g = (SQ.rep idx).character h) ∧
      frobeniusSchurInd (SD.rep 4) = 1 ∧
      frobeniusSchurInd (SQ.rep 4) = -1 := by
  have hcardD : Fintype.card (DihedralGroup 4) = 8 := by rw [DihedralGroup.card]
  have hcardQ : Fintype.card (QuaternionGroup 2) = 8 := by decide
  have hinvD : (Finset.univ.filter fun g : DihedralGroup 4 => g ^ 2 = 1).card = 6 := by decide
  have hinvQ : (Finset.univ.filter fun g : QuaternionGroup 2 => g ^ 2 = 1).card = 2 := by decide
  have hnoIso : ¬ Nonempty (DihedralGroup 4 ≃* QuaternionGroup 2) := by
    rintro ⟨φ⟩
    have hcard_eq : (Finset.univ.filter fun g : DihedralGroup 4 => g ^ 2 = 1).card =
        (Finset.univ.filter fun h : QuaternionGroup 2 => h ^ 2 = 1).card := by
      refine Finset.card_bij (fun g _ => φ g) ?_ ?_ ?_
      · intro g hg
        rw [Finset.mem_filter] at hg ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← map_pow, hg.right, map_one]
      · intro _ _ _ _ h; exact φ.injective h
      · intro h hh
        rw [Finset.mem_filter] at hh
        refine ⟨φ.symm h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, φ.apply_symm_apply h⟩
        rw [← map_pow, hh.right, map_one]
    omega
  have h8ne : (8 : K) ≠ 0 := by
    have h8 : (8 : K) = (2 : K) * (2 : K) * (2 : K) := by norm_num
    rw [h8]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
  have hcardD_K : (Fintype.card (DihedralGroup 4) : K) ≠ 0 := by
    rw [hcardD, Nat.cast_ofNat]; exact h8ne
  have hcardQ_K : (Fintype.card (QuaternionGroup 2) : K) ≠ 0 := by
    rw [hcardQ, Nat.cast_ofNat]; exact h8ne
  have h1_ne_neg1 : (1 : K) ≠ -1 := fun h => h2 (by linear_combination h)
  have hdeg_i : (Polynomial.X ^ 2 + 1 : Polynomial K).degree ≠ 0 := by
    have h : (Polynomial.X ^ 2 + 1 : Polynomial K) = Polynomial.X ^ 2 + Polynomial.C 1 := by simp
    rw [h, Polynomial.degree_X_pow_add_C (by omega : 0 < 2)]
    decide
  obtain ⟨ι, hι_root⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 + 1 : Polynomial K) hdeg_i
  have hι_sq : ι ^ 2 = -1 := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at hι_root
    exact eq_neg_of_add_eq_zero_left hι_root
  have hι_ne : ι ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by omega : 2 ≠ 0)] at hι_sq
    exact neg_ne_zero.mpr one_ne_zero hι_sq.symm
  -- Four 1D characters and 2D irreducible representation of `D_8`.
  let χD0 : DihedralGroup 4 →* K :=
    { toFun := fun _ => 1, map_one' := rfl, map_mul' := fun _ _ => (mul_one 1).symm }
  let χD1 : DihedralGroup 4 →* K :=
    { toFun := fun | DihedralGroup.r _ => 1 | DihedralGroup.sr _ => -1
      map_one' := rfl
      map_mul' := fun a b => by cases a <;> cases b <;> simp }
  let χD2 : DihedralGroup 4 →* K :=
    { toFun := fun | DihedralGroup.r a => sgn4 a | DihedralGroup.sr a => sgn4 a
      map_one' := by change sgn4 (0 : ZMod 4) = 1; rfl
      map_mul' := fun a b => by
        cases a <;> cases b <;> first | exact sgn4_add _ _ | exact (sgn4_sub _ _).trans (mul_comm
          _ _) }
  let χD3 : DihedralGroup 4 →* K :=
    { toFun := fun g => χD1 g * χD2 g
      map_one' := by simp
      map_mul' := fun a b => by rw [map_mul, map_mul]; ring }
  have hMD_irred : (rep2D (matD8 (K := K))).IsIrreducible := by
    refine isIrred_rep2D_of_no_common_eigenvector (matD8 (K := K)) fun v hv hcomm =>
      no_common_eigenvector_diag_antidiag (1 : K) (-1) (-1) 1 h1_ne_neg1
        (neg_ne_zero.mpr one_ne_zero) one_ne_zero v hv ?_ ?_
    · obtain ⟨c, hc⟩ := hcomm (DihedralGroup.sr 0)
      have hm : matD8 (K := K) (DihedralGroup.sr 0) = !![1, 0; 0, -1] := by
        change refMat0 * rotMat4 (K := K) (0 : ZMod 4) = refMat0
        simp [rotMat4]
      rw [hm] at hc
      exact ⟨c, hc⟩
    · obtain ⟨c, hc⟩ := hcomm (DihedralGroup.r 1)
      have hm : matD8 (K := K) (DihedralGroup.r 1) = !![0, -1; 1, 0] := by
        change rotMat4 (1 : ZMod 4) = rotGen
        have hv : (1 : ZMod 4).val = 1 := rfl
        dsimp only [rotMat4]; rw [hv, pow_one]
      rw [hm] at hc
      exact ⟨c, hc⟩
  let repD : (idx : Fin 5) → Representation K (DihedralGroup 4) (Fin (![1, 1, 1, 1, 2] idx) → K) :=
    fun | ⟨0, _⟩ => rep1D χD0 | ⟨1, _⟩ => rep1D χD1 | ⟨2, _⟩ => rep1D χD2
        | ⟨3, _⟩ => rep1D χD3 | ⟨4, _⟩ => rep2D (matD8 (K := K))
  have hSD_irred : ∀ idx : Fin 5, (repD idx).IsIrreducible := fun idx => by
    fin_cases idx
    · exact isIrred_rep1D χD0
    · exact isIrred_rep1D χD1
    · exact isIrred_rep1D χD2
    · exact isIrred_rep1D χD3
    · exact hMD_irred
  have hfin12 : Module.finrank K (Fin 1 → K) ≠ Module.finrank K (Fin 2 → K) := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin]; decide
  have hsgn0 : sgn4 (K := K) 0 = 1 := rfl
  have hsgn1 : sgn4 (K := K) 1 = -1 := rfl
  have hSD_pw : ∀ a b : Fin 5, a ≠ b → ¬ Nonempty ((repD a).Equiv (repD b)) := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact not_isIso_of_repChar_ne (DihedralGroup.sr 0) (by
        change (rep1D χD0).character _ ≠ (rep1D χD1).character _
        rw [repChar_rep1D, repChar_rep1D]; exact h1_ne_neg1)
    · exact not_isIso_of_repChar_ne (DihedralGroup.r 1) (by
        change (rep1D χD0).character _ ≠ (rep1D χD2).character _
        rw [repChar_rep1D, repChar_rep1D]; exact h1_ne_neg1)
    · exact not_isIso_of_repChar_ne (DihedralGroup.sr 0) (by
        change (rep1D χD0).character _ ≠ (rep1D χD3).character _
        rw [repChar_rep1D, repChar_rep1D]
        change (1 : K) ≠ (-1 : K) * sgn4 0; rw [hsgn0, mul_one]; exact h1_ne_neg1)
    · exact not_isIso_of_finrank_ne hfin12
    · exact not_isIso_of_repChar_ne (DihedralGroup.sr 0) (by
        change (rep1D χD1).character _ ≠ (rep1D χD0).character _
        rw [repChar_rep1D, repChar_rep1D]; exact h1_ne_neg1.symm)
    · exact absurd rfl hab
    · exact not_isIso_of_repChar_ne (DihedralGroup.sr 0) (by
        change (rep1D χD1).character _ ≠ (rep1D χD2).character _
        rw [repChar_rep1D, repChar_rep1D]; change (-1 : K) ≠ sgn4 0; rw [hsgn0]
        exact h1_ne_neg1.symm)
    · exact not_isIso_of_repChar_ne (DihedralGroup.r 1) (by
        change (rep1D χD1).character _ ≠ (rep1D χD3).character _
        rw [repChar_rep1D, repChar_rep1D]
        change (1 : K) ≠ 1 * sgn4 1; rw [hsgn1, one_mul]; exact h1_ne_neg1)
    · exact not_isIso_of_finrank_ne hfin12
    · exact not_isIso_of_repChar_ne (DihedralGroup.r 1) (by
        change (rep1D χD2).character _ ≠ (rep1D χD0).character _
        rw [repChar_rep1D, repChar_rep1D]; change sgn4 1 ≠ (1 : K); rw [hsgn1]
        exact h1_ne_neg1.symm)
    · exact not_isIso_of_repChar_ne (DihedralGroup.sr 0) (by
        change (rep1D χD2).character _ ≠ (rep1D χD1).character _
        rw [repChar_rep1D, repChar_rep1D]; change sgn4 0 ≠ (-1 : K); rw [hsgn0]; exact h1_ne_neg1)
    · exact absurd rfl hab
    · exact not_isIso_of_repChar_ne (DihedralGroup.sr 0) (by
        change (rep1D χD2).character _ ≠ (rep1D χD3).character _
        rw [repChar_rep1D, repChar_rep1D]
        change sgn4 (K := K) 0 ≠ (-1 : K) * sgn4 0; rw [hsgn0, mul_one]; exact h1_ne_neg1)
    · exact not_isIso_of_finrank_ne hfin12
    · exact not_isIso_of_repChar_ne (DihedralGroup.sr 0) (by
        change (rep1D χD3).character _ ≠ (rep1D χD0).character _
        rw [repChar_rep1D, repChar_rep1D]
        change (-1 : K) * sgn4 0 ≠ (1 : K); rw [hsgn0, mul_one]; exact h1_ne_neg1.symm)
    · exact not_isIso_of_repChar_ne (DihedralGroup.r 1) (by
        change (rep1D χD3).character _ ≠ (rep1D χD1).character _
        rw [repChar_rep1D, repChar_rep1D]
        change (1 : K) * sgn4 1 ≠ (1 : K); rw [hsgn1, one_mul]; exact h1_ne_neg1.symm)
    · exact not_isIso_of_repChar_ne (DihedralGroup.sr 0) (by
        change (rep1D χD3).character _ ≠ (rep1D χD2).character _
        rw [repChar_rep1D, repChar_rep1D]
        change (-1 : K) * sgn4 0 ≠ sgn4 0; rw [hsgn0, mul_one]; exact h1_ne_neg1.symm)
    · exact absurd rfl hab
    · exact not_isIso_of_finrank_ne hfin12
    · exact not_isIso_of_finrank_ne hfin12.symm
    · exact not_isIso_of_finrank_ne hfin12.symm
    · exact not_isIso_of_finrank_ne hfin12.symm
    · exact not_isIso_of_finrank_ne hfin12.symm
    · exact absurd rfl hab
  let SD : CompleteIrrepSystem K (DihedralGroup 4) 5 ![1, 1, 1, 1, 2] :=
    completeIrrepSystem_of_sum_sq_eq_card hcardD_K repD hSD_irred hSD_pw (by rw [hcardD]; decide)
  -- Four 1D characters and 2D irreducible representation of `QuaternionGroup 2`.
  let χQ0 : QuaternionGroup 2 →* K :=
    { toFun := fun _ => 1, map_one' := rfl, map_mul' := fun _ _ => (mul_one 1).symm }
  let χQ1 : QuaternionGroup 2 →* K :=
    { toFun := fun | QuaternionGroup.a _ => 1 | QuaternionGroup.xa _ => -1
      map_one' := rfl
      map_mul' := fun g₁ g₂ => by
        rcases g₁ with a | a <;> rcases g₂ with b | b <;>
          simp [QuaternionGroup.a_mul_a, QuaternionGroup.a_mul_xa,
            QuaternionGroup.xa_mul_a, QuaternionGroup.xa_mul_xa] }
  let χQ2 : QuaternionGroup 2 →* K :=
    { toFun := fun | QuaternionGroup.a a => sgn4 a | QuaternionGroup.xa a => sgn4 a
      map_one' := by change sgn4 (0 : ZMod 4) = 1; rfl
      map_mul' := fun g₁ g₂ => by
        rcases g₁ with a | a <;> rcases g₂ with b | b
        · exact sgn4_add a b
        · exact (sgn4_sub b a).trans (mul_comm _ _)
        · exact sgn4_add a b
        · change sgn4 (K := K) ((2 : ZMod 4) + b - a) = sgn4 a * sgn4 b
          rw [add_sub_assoc, sgn4_add, show sgn4 (K := K) 2 = 1 from rfl, one_mul, sgn4_sub,
            mul_comm] }
  let χQ3 : QuaternionGroup 2 →* K :=
    { toFun := fun g => χQ1 g * χQ2 g
      map_one' := by simp
      map_mul' := fun a b => by rw [map_mul, map_mul]; ring }
  have hMQ_irred : (rep2D (matQ8 ι hι_sq)).IsIrreducible := by
    have hι_ne_neg : ι ≠ -ι := fun h =>
      mul_ne_zero h2 hι_ne (by linear_combination h)
    refine isIrred_rep2D_of_no_common_eigenvector (matQ8 ι hι_sq) fun v hv hcomm =>
      no_common_eigenvector_diag_antidiag ι (-ι) 1 (-1) hι_ne_neg
        one_ne_zero (neg_ne_zero.mpr one_ne_zero) v hv ?_ ?_
    · obtain ⟨c, hc⟩ := hcomm (QuaternionGroup.a 1)
      have hm : matQ8 ι hι_sq (QuaternionGroup.a 1) = !![ι, 0; 0, -ι] := by
        change qIMat4 ι (1 : ZMod 4) = qIMat ι
        have hv : (1 : ZMod 4).val = 1 := rfl
        dsimp only [qIMat4]; rw [hv, pow_one]
      rw [hm] at hc
      exact ⟨c, hc⟩
    · obtain ⟨c, hc⟩ := hcomm (QuaternionGroup.xa 0)
      have hm : matQ8 ι hι_sq (QuaternionGroup.xa 0) = !![0, 1; -1, 0] := by
        change qJMat * qIMat4 ι (0 : ZMod 4) = qJMat
        simp [qIMat4]
      rw [hm] at hc
      exact ⟨c, hc⟩
  let repQ : (idx : Fin 5) → Representation K (QuaternionGroup 2) (Fin (![1, 1, 1, 1, 2] idx) →
    K) :=
    fun | ⟨0, _⟩ => rep1D χQ0 | ⟨1, _⟩ => rep1D χQ1 | ⟨2, _⟩ => rep1D χQ2
        | ⟨3, _⟩ => rep1D χQ3 | ⟨4, _⟩ => rep2D (matQ8 ι hι_sq)
  have hSQ_irred : ∀ idx : Fin 5, (repQ idx).IsIrreducible := fun idx => by
    fin_cases idx
    · exact isIrred_rep1D χQ0
    · exact isIrred_rep1D χQ1
    · exact isIrred_rep1D χQ2
    · exact isIrred_rep1D χQ3
    · exact hMQ_irred
  have hSQ_pw : ∀ a b : Fin 5, a ≠ b → ¬ Nonempty ((repQ a).Equiv (repQ b)) := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact not_isIso_of_repChar_ne (QuaternionGroup.xa 0) (by
        change (rep1D χQ0).character _ ≠ (rep1D χQ1).character _
        rw [repChar_rep1D, repChar_rep1D]; exact h1_ne_neg1)
    · exact not_isIso_of_repChar_ne (QuaternionGroup.a 1) (by
        change (rep1D χQ0).character _ ≠ (rep1D χQ2).character _
        rw [repChar_rep1D, repChar_rep1D]; exact h1_ne_neg1)
    · exact not_isIso_of_repChar_ne (QuaternionGroup.xa 0) (by
        change (rep1D χQ0).character _ ≠ (rep1D χQ3).character _
        rw [repChar_rep1D, repChar_rep1D]
        change (1 : K) ≠ (-1 : K) * sgn4 0; rw [hsgn0, mul_one]; exact h1_ne_neg1)
    · exact not_isIso_of_finrank_ne hfin12
    · exact not_isIso_of_repChar_ne (QuaternionGroup.xa 0) (by
        change (rep1D χQ1).character _ ≠ (rep1D χQ0).character _
        rw [repChar_rep1D, repChar_rep1D]; exact h1_ne_neg1.symm)
    · exact absurd rfl hab
    · exact not_isIso_of_repChar_ne (QuaternionGroup.xa 0) (by
        change (rep1D χQ1).character _ ≠ (rep1D χQ2).character _
        rw [repChar_rep1D, repChar_rep1D]; change (-1 : K) ≠ sgn4 0; rw [hsgn0]
        exact h1_ne_neg1.symm)
    · exact not_isIso_of_repChar_ne (QuaternionGroup.a 1) (by
        change (rep1D χQ1).character _ ≠ (rep1D χQ3).character _
        rw [repChar_rep1D, repChar_rep1D]
        change (1 : K) ≠ 1 * sgn4 1; rw [hsgn1, one_mul]; exact h1_ne_neg1)
    · exact not_isIso_of_finrank_ne hfin12
    · exact not_isIso_of_repChar_ne (QuaternionGroup.a 1) (by
        change (rep1D χQ2).character _ ≠ (rep1D χQ0).character _
        rw [repChar_rep1D, repChar_rep1D]; change sgn4 1 ≠ (1 : K); rw [hsgn1]
        exact h1_ne_neg1.symm)
    · exact not_isIso_of_repChar_ne (QuaternionGroup.xa 0) (by
        change (rep1D χQ2).character _ ≠ (rep1D χQ1).character _
        rw [repChar_rep1D, repChar_rep1D]; change sgn4 0 ≠ (-1 : K); rw [hsgn0]; exact h1_ne_neg1)
    · exact absurd rfl hab
    · exact not_isIso_of_repChar_ne (QuaternionGroup.xa 0) (by
        change (rep1D χQ2).character _ ≠ (rep1D χQ3).character _
        rw [repChar_rep1D, repChar_rep1D]
        change sgn4 (K := K) 0 ≠ (-1 : K) * sgn4 0; rw [hsgn0, mul_one]; exact h1_ne_neg1)
    · exact not_isIso_of_finrank_ne hfin12
    · exact not_isIso_of_repChar_ne (QuaternionGroup.xa 0) (by
        change (rep1D χQ3).character _ ≠ (rep1D χQ0).character _
        rw [repChar_rep1D, repChar_rep1D]
        change (-1 : K) * sgn4 0 ≠ (1 : K); rw [hsgn0, mul_one]; exact h1_ne_neg1.symm)
    · exact not_isIso_of_repChar_ne (QuaternionGroup.a 1) (by
        change (rep1D χQ3).character _ ≠ (rep1D χQ1).character _
        rw [repChar_rep1D, repChar_rep1D]
        change (1 : K) * sgn4 1 ≠ (1 : K); rw [hsgn1, one_mul]; exact h1_ne_neg1.symm)
    · exact not_isIso_of_repChar_ne (QuaternionGroup.xa 0) (by
        change (rep1D χQ3).character _ ≠ (rep1D χQ2).character _
        rw [repChar_rep1D, repChar_rep1D]
        change (-1 : K) * sgn4 0 ≠ sgn4 0; rw [hsgn0, mul_one]; exact h1_ne_neg1.symm)
    · exact absurd rfl hab
    · exact not_isIso_of_finrank_ne hfin12
    · exact not_isIso_of_finrank_ne hfin12.symm
    · exact not_isIso_of_finrank_ne hfin12.symm
    · exact not_isIso_of_finrank_ne hfin12.symm
    · exact not_isIso_of_finrank_ne hfin12.symm
    · exact absurd rfl hab
  let SQ : CompleteIrrepSystem K (QuaternionGroup 2) 5 ![1, 1, 1, 1, 2] :=
    completeIrrepSystem_of_sum_sq_eq_card hcardQ_K repQ hSQ_irred hSQ_pw (by rw [hcardQ]; decide)
  let eD : Fin 5 ≃ ConjClasses (DihedralGroup 4) :=
    d8ClassEquiv.trans (conjClassesEquivFinset (DihedralGroup 4)).symm
  let eQ : Fin 5 ≃ ConjClasses (QuaternionGroup 2) :=
    q8ClassEquiv.trans (conjClassesEquivFinset (QuaternionGroup 2)).symm
  let e : ConjClasses (DihedralGroup 4) ≃ ConjClasses (QuaternionGroup 2) := eD.symm.trans eQ
  have hmem_eD : ∀ (idx : Fin 5) (g : DihedralGroup 4),
      g ∈ (eD idx).carrier ↔ g ∈ d8ClassAt idx := by
    intro idx g
    obtain ⟨g0, hg0⟩ := ConjClasses.exists_rep (eD idx)
    have hfin_eq : conjClassFinset g0 = d8ClassAt idx := by
      have h1 := congrArg Subtype.val
        ((conjClassesEquivFinset (DihedralGroup 4)).apply_symm_apply (d8ClassEquiv idx))
      change (conjClassesEquivFinset (DihedralGroup 4) (eD idx)).val = d8ClassAt idx at h1
      rw [← hg0] at h1
      exact h1
    rw [← hg0, ← conjClassFinset_coe_eq_carrier g0, Finset.mem_coe, hfin_eq]
  have hmem_eQ : ∀ (idx : Fin 5) (h : QuaternionGroup 2),
      h ∈ (eQ idx).carrier ↔ h ∈ q8ClassAt idx := by
    intro idx h
    obtain ⟨h0, hh0⟩ := ConjClasses.exists_rep (eQ idx)
    have hfin_eq : conjClassFinset h0 = q8ClassAt idx := by
      have h1 := congrArg Subtype.val
        ((conjClassesEquivFinset (QuaternionGroup 2)).apply_symm_apply (q8ClassEquiv idx))
      change (conjClassesEquivFinset (QuaternionGroup 2) (eQ idx)).val = q8ClassAt idx at h1
      rw [← hh0] at h1
      exact h1
    rw [← hh0, ← conjClassFinset_coe_eq_carrier h0, Finset.mem_coe, hfin_eq]
  have he_card : ∀ C : ConjClasses (DihedralGroup 4),
    Nat.card (e C).carrier = Nat.card C.carrier := by
    intro C
    obtain ⟨idx, rfl⟩ := eD.surjective C
    have he_idx : e (eD idx) = eQ idx := by
      change eQ (eD.symm (eD idx)) = eQ idx; rw [Equiv.symm_apply_apply]
    rw [he_idx]
    have hD_set : (eD idx).carrier = (d8ClassAt idx : Set (DihedralGroup 4)) :=
      Set.ext fun g => hmem_eD idx g
    have hQ_set : (eQ idx).carrier = (q8ClassAt idx : Set (QuaternionGroup 2)) :=
      Set.ext fun h => hmem_eQ idx h
    rw [hD_set, hQ_set, Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset,
      Set.ncard_coe_finset]
    fin_cases idx <;> decide
  have hSD_rep : ∀ idx : Fin 5, SD.rep idx = repD idx := fun _ => rfl
  have hSQ_rep : ∀ idx : Fin 5, SQ.rep idx = repQ idx := fun _ => rfl
  have hchar_match : ∀ (idx : Fin 5) (C : ConjClasses (DihedralGroup 4))
      (g : DihedralGroup 4) (h : QuaternionGroup 2),
      g ∈ C.carrier → h ∈ (e C).carrier →
        (SD.rep idx).character g = (SQ.rep idx).character h := by
    intro idx C g h hg hh
    rw [hSD_rep, hSQ_rep]
    obtain ⟨cidx, rfl⟩ := eD.surjective C
    have hg' : g ∈ d8ClassAt cidx := (hmem_eD cidx g).mp hg
    have hh' : h ∈ q8ClassAt cidx := by
      have he_idx : e (eD cidx) = eQ cidx := by
        change eQ (eD.symm (eD cidx)) = eQ cidx; rw [Equiv.symm_apply_apply]
      rw [he_idx] at hh
      exact (hmem_eQ cidx h).mp hh
    fin_cases idx
    · change (rep1D χD0).character g = (rep1D χQ0).character h
      rw [repChar_rep1D, repChar_rep1D]; rfl
    · change (rep1D χD1).character g = (rep1D χQ1).character h
      rw [repChar_rep1D, repChar_rep1D]
      fin_cases cidx <;>
        simp only [d8ClassAt, q8ClassAt, Finset.mem_insert, Finset.mem_singleton] at hg' hh'
      · subst hg'; subst hh'; rfl
      · subst hg'; subst hh'; rfl
      · rcases hg' with rfl | rfl <;> rcases hh' with rfl | rfl <;> rfl
      · rcases hg' with rfl | rfl <;> rcases hh' with rfl | rfl <;> rfl
      · rcases hg' with rfl | rfl <;> rcases hh' with rfl | rfl <;> rfl
    · change (rep1D χD2).character g = (rep1D χQ2).character h
      rw [repChar_rep1D, repChar_rep1D]
      fin_cases cidx <;>
        simp only [d8ClassAt, q8ClassAt, Finset.mem_insert, Finset.mem_singleton] at hg' hh'
      · subst hg'; subst hh'; rfl
      · subst hg'; subst hh'; rfl
      · rcases hg' with rfl | rfl <;> rcases hh' with rfl | rfl <;> rfl
      · rcases hg' with rfl | rfl <;> rcases hh' with rfl | rfl <;> rfl
      · rcases hg' with rfl | rfl <;> rcases hh' with rfl | rfl <;> rfl
    · change (rep1D χD3).character g = (rep1D χQ3).character h
      rw [repChar_rep1D, repChar_rep1D]
      fin_cases cidx <;>
        simp only [d8ClassAt, q8ClassAt, Finset.mem_insert, Finset.mem_singleton] at hg' hh'
      · subst hg'; subst hh'; rfl
      · subst hg'; subst hh'; rfl
      · rcases hg' with rfl | rfl <;> rcases hh' with rfl | rfl <;> rfl
      · rcases hg' with rfl | rfl <;> rcases hh' with rfl | rfl <;> rfl
      · rcases hg' with rfl | rfl <;> rcases hh' with rfl | rfl <;> rfl
    · change (rep2D (matD8 (K := K))).character g = (rep2D (matQ8 ι hι_sq)).character h
      rw [trace_matD8, trace_matQ8]
      fin_cases cidx <;>
        simp only [d8ClassAt, q8ClassAt, Finset.mem_insert, Finset.mem_singleton] at hg' hh'
      · subst hg'; subst hh'; rfl
      · subst hg'; subst hh'; rfl
      · rcases hg' with rfl | rfl <;> rcases hh' with rfl | rfl <;>
          simp only [show (1 : ZMod 4) ≠ 0 from by decide, show (1 : ZMod 4) ≠ 2 from by decide,
            show (3 : ZMod 4) ≠ 0 from by decide, show (3 : ZMod 4) ≠ 2 from by decide, ↓reduceIte]
      · rcases hg' with rfl | rfl <;> rcases hh' with rfl | rfl <;> rfl
      · rcases hg' with rfl | rfl <;> rcases hh' with rfl | rfl <;> rfl
  -- Frobenius–Schur indicators of the 2D irreps: `+1` for `D_8`, `-1` for `Q_8`.
  have hfsD : frobeniusSchurInd (SD.rep 4) = 1 := by
    dsimp only [frobeniusSchurInd]
    rw [hSD_rep 4]
    have hsq_val : ∀ g : DihedralGroup 4, (repD 4).character (g ^ 2) =
        if g = DihedralGroup.r 1 ∨ g = DihedralGroup.r 3 then (-2 : K) else 2 := by
      intro g
      change (rep2D (matD8 (K := K))).character (g ^ 2) = _
      rw [trace_matD8]
      rcases g with a | a <;>
        (have hcases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by revert a; decide) <;>
        rcases hcases with rfl | rfl | rfl | rfl
      · rw [show (DihedralGroup.r (0 : ZMod 4)) ^ 2 = DihedralGroup.r 0 from by decide,
          ite_eq_right (by decide : ¬ (DihedralGroup.r (0 : ZMod 4) = DihedralGroup.r 1 ∨
            DihedralGroup.r 0 = DihedralGroup.r 3))]; rfl
      · rw [show (DihedralGroup.r (1 : ZMod 4)) ^ 2 = DihedralGroup.r 2 from by decide,
          ite_eq_left (Or.inl rfl)]
        simp only [show (2 : ZMod 4) ≠ 0 from by decide, ↓reduceIte]
      · rw [show (DihedralGroup.r (2 : ZMod 4)) ^ 2 = DihedralGroup.r 0 from by decide,
          ite_eq_right (by decide : ¬ (DihedralGroup.r (2 : ZMod 4) = DihedralGroup.r 1 ∨
            DihedralGroup.r 2 = DihedralGroup.r 3))]; rfl
      · rw [show (DihedralGroup.r (3 : ZMod 4)) ^ 2 = DihedralGroup.r 2 from by decide,
          ite_eq_left (Or.inr rfl)]
        simp only [show (2 : ZMod 4) ≠ 0 from by decide, ↓reduceIte]
      · rw [show (DihedralGroup.sr (0 : ZMod 4)) ^ 2 = DihedralGroup.r 0 from by decide,
          ite_eq_right (by decide)]; rfl
      · rw [show (DihedralGroup.sr (1 : ZMod 4)) ^ 2 = DihedralGroup.r 0 from by decide,
          ite_eq_right (by decide)]; rfl
      · rw [show (DihedralGroup.sr (2 : ZMod 4)) ^ 2 = DihedralGroup.r 0 from by decide,
          ite_eq_right (by decide)]; rfl
      · rw [show (DihedralGroup.sr (3 : ZMod 4)) ^ 2 = DihedralGroup.r 0 from by decide,
          ite_eq_right (by decide)]; rfl
    have hsum8 : (∑ g : DihedralGroup 4, (repD 4).character (g ^ 2)) = 8 := by
      simp_rw [hsq_val]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const,
        show (Finset.univ.filter fun g : DihedralGroup 4 =>
          g = DihedralGroup.r 1 ∨ g = DihedralGroup.r 3).card = 2 from by decide,
        show (Finset.univ.filter fun g : DihedralGroup 4 =>
          ¬ (g = DihedralGroup.r 1 ∨ g = DihedralGroup.r 3)).card = 6 from by decide]
      simp only [nsmul_eq_mul]; norm_num
    rw [hsum8, hcardD, Nat.cast_ofNat]
    exact inv_mul_cancel₀ h8ne
  have hfsQ : frobeniusSchurInd (SQ.rep 4) = -1 := by
    dsimp only [frobeniusSchurInd]
    rw [hSQ_rep 4]
    have hsq_val : ∀ g : QuaternionGroup 2, (repQ 4).character (g ^ 2) =
        if g = QuaternionGroup.a 0 ∨ g = QuaternionGroup.a 2 then (2 : K) else -2 := by
      intro g
      change (rep2D (matQ8 ι hι_sq)).character (g ^ 2) = _
      rw [trace_matQ8]
      rcases g with a | a <;>
        (have hcases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by revert a; decide) <;>
        rcases hcases with rfl | rfl | rfl | rfl
      · rw [show (QuaternionGroup.a (0 : ZMod 4) : QuaternionGroup 2) ^ 2 =
          QuaternionGroup.a 0 from by decide, ite_eq_left (Or.inl rfl)]; rfl
      · rw [show (QuaternionGroup.a (1 : ZMod 4) : QuaternionGroup 2) ^ 2 =
          QuaternionGroup.a 2 from by decide,
          ite_eq_right (by decide : ¬ ((QuaternionGroup.a 1 : QuaternionGroup 2) =
            QuaternionGroup.a 0 ∨ (QuaternionGroup.a 1 : QuaternionGroup 2) = QuaternionGroup.a 2))]
        dsimp only
        rw [ite_eq_right (by decide : (2 : ZMod (2 * 2)) ≠ 0), ite_eq_left rfl]
      · rw [show (QuaternionGroup.a (2 : ZMod 4) : QuaternionGroup 2) ^ 2 =
          QuaternionGroup.a 0 from by decide, ite_eq_left (Or.inr rfl)]; rfl
      · rw [show (QuaternionGroup.a (3 : ZMod 4) : QuaternionGroup 2) ^ 2 =
          QuaternionGroup.a 2 from by decide,
          ite_eq_right (by decide : ¬ ((QuaternionGroup.a 3 : QuaternionGroup 2) =
            QuaternionGroup.a 0 ∨ (QuaternionGroup.a 3 : QuaternionGroup 2) = QuaternionGroup.a 2))]
        dsimp only
        rw [ite_eq_right (by decide : (2 : ZMod (2 * 2)) ≠ 0), ite_eq_left rfl]
      · rw [show (QuaternionGroup.xa (0 : ZMod 4) : QuaternionGroup 2) ^ 2 =
          QuaternionGroup.a 2 from by decide, ite_eq_right (by decide)]
        dsimp only
        rw [ite_eq_right (by decide : (2 : ZMod (2 * 2)) ≠ 0), ite_eq_left rfl]
      · rw [show (QuaternionGroup.xa (1 : ZMod 4) : QuaternionGroup 2) ^ 2 =
          QuaternionGroup.a 2 from by decide, ite_eq_right (by decide)]
        dsimp only
        rw [ite_eq_right (by decide : (2 : ZMod (2 * 2)) ≠ 0), ite_eq_left rfl]
      · rw [show (QuaternionGroup.xa (2 : ZMod 4) : QuaternionGroup 2) ^ 2 =
          QuaternionGroup.a 2 from by decide, ite_eq_right (by decide)]
        dsimp only
        rw [ite_eq_right (by decide : (2 : ZMod (2 * 2)) ≠ 0), ite_eq_left rfl]
      · rw [show (QuaternionGroup.xa (3 : ZMod 4) : QuaternionGroup 2) ^ 2 =
          QuaternionGroup.a 2 from by decide, ite_eq_right (by decide)]
        dsimp only
        rw [ite_eq_right (by decide : (2 : ZMod (2 * 2)) ≠ 0), ite_eq_left rfl]
    have hsum8 : (∑ g : QuaternionGroup 2, (repQ 4).character (g ^ 2)) = -8 := by
      simp_rw [hsq_val]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const,
        show (Finset.univ.filter fun g : QuaternionGroup 2 =>
          g = QuaternionGroup.a 0 ∨ g = QuaternionGroup.a 2).card = 2 from by decide,
        show (Finset.univ.filter fun g : QuaternionGroup 2 =>
          ¬ (g = QuaternionGroup.a 0 ∨ g = QuaternionGroup.a 2)).card = 6 from by decide]
      simp only [nsmul_eq_mul]; norm_num
    rw [hsum8, hcardQ, Nat.cast_ofNat, mul_neg]
    rw [inv_mul_cancel₀ h8ne]
  exact ⟨hcardD, hcardQ, by decide, by decide, by decide, by decide, by decide, by decide,
    hinvD, hinvQ, hnoIso, SD, SQ, e, he_card, hchar_match, hfsD, hfsQ⟩


section Part3BurnsideBrauerPrivate

open scoped Polynomial

private theorem exists_primitive_root_of_unity {K : Type u}
    [Field K] [CharZero K] [IsAlgClosed K] (m : ℕ) (hm : 1 ≤ m) :
    ∃ ζ : K, orderOf ζ = m ∧ ∀ x : K, x ^ m = 1 → ∃ e : ℕ, x = ζ ^ e := by
  let instDecK : DecidableEq K := Classical.decEq K
  let P : K[X] := (Polynomial.X : K[X]) ^ m - 1
  obtain ⟨_, _, _, hRm_card, hmem_Rm⟩ := roots_X_pow_sub_one_props (K := K) hm
  let R_m : Finset K := P.roots.toFinset
  let U : Subgroup Kˣ :=
    { carrier := {u : Kˣ | u ^ m = 1}
      one_mem' := one_pow m
      mul_mem' := fun {a b} ha hb => by change (a * b) ^ m = 1; rw [mul_pow, ha, hb, one_mul]
      inv_mem' := fun {a} ha => by change (a⁻¹) ^ m = 1; rw [inv_pow, ha, inv_one] }
  let eU : U ≃ R_m :=
    { toFun := fun u => ⟨(u.val : K), (hmem_Rm _).mpr (by
        have h := congrArg (fun z : Kˣ => (z : K)) u.property
        simpa using h)⟩
      invFun := fun r =>
        let hr_ne : r.val ≠ 0 := fun h0 => by
          have hr1 : r.val ^ m = 1 := (hmem_Rm r.val).mp r.property
          rw [h0, zero_pow (by omega : m ≠ 0)] at hr1
          exact zero_ne_one hr1
        ⟨Units.mk0 r.val hr_ne, Units.ext (by
          change r.val ^ m = 1
          exact (hmem_Rm r.val).mp r.property)⟩
      left_inv := fun u => Subtype.ext (Units.ext rfl)
      right_inv := fun r => Subtype.ext rfl }
  let instFinU : Fintype U := Fintype.ofEquiv R_m eU.symm
  have hU_card : Fintype.card U = m := by
    rw [Fintype.card_congr eU, Fintype.card_coe, hRm_card]
  have hU_finite : Finite U := Fintype.finite instFinU
  have hU_cyc : IsCyclic U := isCyclic_subgroup_units U
  obtain ⟨u₀, hu₀⟩ := hU_cyc.exists_generator
  let ζ : K := (u₀.val : K)
  have hord_u0 : orderOf u₀ = m := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu₀, Nat.card_eq_fintype_card, hU_card]
  have hord_ζ : orderOf ζ = m := by
    have hpow_iff : ∀ n : ℕ, ζ ^ n = 1 ↔ u₀ ^ n = 1 := by
      intro n
      constructor
      · intro hn
        apply Subtype.ext; apply Units.ext
        simpa [ζ] using hn
      · intro hn
        have h := congrArg (fun z : U => (z.val : K)) hn
        simpa [ζ] using h
    rw [← hord_u0]
    exact orderOf_eq_orderOf_iff.mpr hpow_iff
  refine ⟨ζ, hord_ζ, fun x hx => ?_⟩
  have hx_ne : x ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by omega : m ≠ 0)] at hx
    exact zero_ne_one hx
  let ux : U := ⟨Units.mk0 x hx_ne, Units.ext (by simpa using hx)⟩
  obtain ⟨k, hk⟩ := hu₀ ux
  let e : ℕ := (k % (m : ℤ)).toNat
  have he_eq : (e : ℤ) = k % (m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))
  have hpow_eq : u₀ ^ e = ux := by
    rw [← zpow_natCast, he_eq, ← hk]
    change u₀ ^ (k % (m : ℤ)) = u₀ ^ k
    have hdiv : (m : ℤ) * (k / (m : ℤ)) + k % (m : ℤ) = k := Int.mul_ediv_add_emod k m
    conv_rhs => rw [← hdiv]
    rw [zpow_add, zpow_mul, zpow_natCast, ← hord_u0, pow_orderOf_eq_one, one_zpow,
      one_mul]
  refine ⟨e, ?_⟩
  have h := congrArg (fun z : U => (z.val : K)) hpow_eq
  simpa [ζ, ux] using h.symm

private theorem dedekind_mod_p_contradiction {m p : ℕ} [hp : Fact p.Prime]
    (hm : 1 ≤ m) (hndvd : ¬ p ∣ m) (f g : Polynomial ℤ)
    (hf_mon : f.Monic) (hf_deg : 0 < f.natDegree)
    (hfg : Polynomial.X ^ m - 1 = f * g) (hdvd : f ∣ g.comp (Polynomial.X ^ p)) : False := by
  let φ : Polynomial ℤ →+* Polynomial (ZMod p) := Polynomial.mapRingHom (Int.castRingHom (ZMod p))
  let fb : Polynomial (ZMod p) := φ f
  let gb : Polynomial (ZMod p) := φ g
  have hfb_mon : fb.Monic := hf_mon.map (Int.castRingHom (ZMod p))
  have hfb_deg : fb.natDegree = f.natDegree := hf_mon.natDegree_map (Int.castRingHom (ZMod p))
  have hfb_ne0 : fb ≠ 0 := hfb_mon.ne_zero
  have hfb_not_unit : ¬ IsUnit fb := by
    intro hu
    have hdeg0 : fb.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  have hinstCharPoly : CharP (Polynomial (ZMod p)) p :=
    ⟨fun n => by rw [← map_natCast Polynomial.C, Polynomial.C_eq_zero, ZMod.natCast_eq_zero_iff]⟩
  have hfermat : ∀ a : ZMod p, a ^ p = a := by
    intro a
    rw [← ZMod.natCast_zmod_val a]
    induction a.val with
    | zero => simp [hp.out.ne_zero]
    | succ n ih => rw [Nat.cast_succ, add_pow_char, ih, one_pow]
  have hfresh : ∀ q : Polynomial (ZMod p), q.comp (Polynomial.X ^ p) = q ^ p := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      have hadd : (q₁ + q₂) ^ p = q₁ ^ p + q₂ ^ p :=
        @add_pow_char (Polynomial (ZMod p)) _ q₁ q₂ p hp hinstCharPoly
      rw [Polynomial.add_comp, ih₁, ih₂, hadd]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← map_pow, hfermat a, ← pow_mul,
        ← pow_mul, mul_comm n p]
  have hfg_bar : (Polynomial.X : Polynomial (ZMod p)) ^ m - 1 = fb * gb := by
    have h := congrArg φ hfg
    simpa [φ, fb, gb] using h
  have hcomp_map : φ (g.comp (Polynomial.X ^ p)) = gb.comp (Polynomial.X ^ p) := by
    dsimp only [φ, gb]
    rw [Polynomial.coe_mapRingHom, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X]
  have hfb_dvd_gbp : fb ∣ gb ^ p := by
    rw [← hfresh gb, ← hcomp_map]
    exact map_dvd φ hdvd
  -- Extract an irreducible factor `q` of `fb`.
  obtain ⟨q, hq_irr, hq_dvd_fb⟩ := WfDvdMonoid.exists_irreducible_factor hfb_not_unit hfb_ne0
  have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
  have hq_dvd_gb : q ∣ gb := hq_prime.dvd_of_dvd_pow (dvd_trans hq_dvd_fb hfb_dvd_gbp)
  have hq2_dvd : q * q ∣ (Polynomial.X : Polynomial (ZMod p)) ^ m - 1 := by
    rw [hfg_bar]; exact mul_dvd_mul hq_dvd_fb hq_dvd_gb
  obtain ⟨r, hr⟩ := hq2_dvd
  have hq_dvd_deriv : q ∣ Polynomial.C (m : ZMod p) *
      (Polynomial.X : Polynomial (ZMod p)) ^ (m - 1) := by
    have hd := congrArg Polynomial.derivative hr
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one,
      sub_zero, Polynomial.derivative_mul, Polynomial.derivative_mul] at hd
    refine ⟨Polynomial.derivative q * r + Polynomial.derivative q * r +
      q * Polynomial.derivative r, ?_⟩
    rw [hd]; ring
  have hm_ne0 : (m : ZMod p) ≠ 0 := fun h => hndvd ((ZMod.natCast_eq_zero_iff m p).mp h)
  have hq_dvd_Xpow : q ∣ (Polynomial.X : Polynomial (ZMod p)) ^ (m - 1) := by
    obtain ⟨s, hs⟩ := hq_dvd_deriv
    refine ⟨Polynomial.C (m : ZMod p)⁻¹ * s, ?_⟩
    calc (Polynomial.X : Polynomial (ZMod p)) ^ (m - 1)
        = Polynomial.C ((m : ZMod p)⁻¹ * (m : ZMod p)) * Polynomial.X ^ (m - 1) := by
          rw [inv_mul_cancel₀ hm_ne0, map_one, one_mul]
      _ = Polynomial.C (m : ZMod p)⁻¹ * (Polynomial.C (m : ZMod p) * Polynomial.X ^ (m - 1)) := by
          rw [map_mul, mul_assoc]
      _ = q * (Polynomial.C (m : ZMod p)⁻¹ * s) := by rw [hs]; ring
  have hq_dvd_X : q ∣ (Polynomial.X : Polynomial (ZMod p)) := hq_prime.dvd_of_dvd_pow hq_dvd_Xpow
  have hq_dvd_Xm : q ∣ (Polynomial.X : Polynomial (ZMod p)) ^ m := by
    rw [← Nat.sub_add_cancel hm, pow_succ]
    exact dvd_mul_of_dvd_right hq_dvd_X _
  have hq_dvd_Xsub : q ∣ (Polynomial.X : Polynomial (ZMod p)) ^ m - 1 :=
    dvd_trans (dvd_mul_right q q) ⟨r, hr⟩
  have hq_dvd_1 : q ∣ 1 := by
    have h := dvd_sub hq_dvd_Xm hq_dvd_Xsub
    rwa [sub_sub_cancel] at h
  exact hq_irr.not_isUnit (isUnit_of_dvd_one hq_dvd_1)

private theorem dedekind_minpoly_pow_prime {K : Type u} [Field K] [CharZero K]
    {m : ℕ} (hm : 1 ≤ m) {x : K} (hx : x ^ m = 1) {p : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ m) :
    Polynomial.aeval (x ^ p) (minpoly ℤ x) = 0 := by
  have hx_int : IsIntegral ℤ x :=
    ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 (by omega), by
      simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, hx]⟩
  let f : Polynomial ℤ := minpoly ℤ x
  have hf_mon : f.Monic := minpoly.monic hx_int
  have hf_deg : 0 < f.natDegree := minpoly.natDegree_pos hx_int
  have hXm_eval : Polynomial.aeval x (Polynomial.X ^ m - 1 : Polynomial ℤ) = 0 := by
    simp [hx]
  have hf_dvd : f ∣ (Polynomial.X ^ m - 1 : Polynomial ℤ) :=
    minpoly.isIntegrallyClosed_dvd hx_int hXm_eval
  obtain ⟨g, hfg⟩ := hf_dvd
  by_contra hne
  have hxp_root : Polynomial.aeval (x ^ p) (f * g) = 0 := by
    rw [← hfg]
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_one]
    rw [← pow_mul, mul_comm p m, pow_mul, hx, one_pow, sub_self]
  rw [map_mul] at hxp_root
  have hgp0 : Polynomial.aeval (x ^ p) g = 0 := (mul_eq_zero.mp hxp_root).resolve_left hne
  have hcomp0 : Polynomial.aeval x (g.comp (Polynomial.X ^ p)) = 0 := by
    rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, hgp0]
  have hdvd : f ∣ g.comp (Polynomial.X ^ p) := minpoly.isIntegrallyClosed_dvd hx_int hcomp0
  exact @dedekind_mod_p_contradiction m p ⟨hp⟩ hm hndvd f g hf_mon hf_deg hfg hdvd

private theorem dedekind_minpoly_pow_coprime {K : Type u} [Field K] [CharZero K]
    {m : ℕ} (hm : 1 ≤ m) :
    ∀ (u : ℕ), 1 ≤ u → Nat.Coprime u m → ∀ {x : K}, x ^ m = 1 →
      minpoly ℤ (x ^ u) ∣ minpoly ℤ x := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro hu hcop x hx
    by_cases hu1 : u = 1
    · subst hu1; rw [pow_one]
    · let p := u.minFac
      have hp : p.Prime := Nat.minFac_prime hu1
      have hp_dvd_u : p ∣ u := Nat.minFac_dvd u
      obtain ⟨u', hu_eq⟩ := hp_dvd_u
      have hu'_pos : 1 ≤ u' := by
        by_contra h0
        have : u' = 0 := by omega
        subst this; omega
      have hu'_lt : u' < u := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      have hcop_p : ¬ p ∣ m := fun hpm => by
        have hd : p ∣ Nat.gcd u m := Nat.dvd_gcd ⟨u', hu_eq⟩ hpm
        rw [hcop.gcd_eq_one] at hd
        exact hp.not_dvd_one hd
      have hcop_u' : Nat.Coprime u' m := by
        rw [hu_eq] at hcop
        exact (Nat.coprime_mul_iff_left.mp hcop).right
      have hxu'_m : (x ^ u') ^ m = 1 := by
        rw [← pow_mul, mul_comm u' m, pow_mul, hx, one_pow]
      have hxu_int : IsIntegral ℤ (x ^ u) :=
        ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 (by omega), by
          simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one]
          rw [← pow_mul, mul_comm u m, pow_mul, hx, one_pow, sub_self]⟩
      have hstep : Polynomial.aeval ((x ^ u') ^ p) (minpoly ℤ (x ^ u')) = 0 :=
        dedekind_minpoly_pow_prime hm hxu'_m hp hcop_p
      rw [← pow_mul, mul_comm u' p, ← hu_eq] at hstep
      have hdvd1 : minpoly ℤ (x ^ u) ∣ minpoly ℤ (x ^ u') :=
        minpoly.isIntegrallyClosed_dvd hxu_int hstep
      exact dvd_trans hdvd1 (ih u' hu'_lt hu'_pos hcop_u' hx)

private theorem ramanujan_sum_mem_pm_one {K : Type u} [Field K] :
    ∀ (t : ℕ), 1 ≤ t → ∀ [NeZero t], ∀ {lam : K}, orderOf lam = t →
      ∃ z : ℤ, (∑ u : (ZMod t)ˣ, lam ^ ZMod.val u.val) = (z : K) ∧
        (z = 1 ∨ z = 0 ∨ z = -1) ∧ (2 ≤ t → z < (Nat.totient t : ℤ)) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht instNe lam hord
    have hlam_t : lam ^ t = 1 := hord ▸ pow_orderOf_eq_one lam
    by_cases ht1 : t = 1
    · subst ht1
      have hlam_1 : lam = 1 := orderOf_eq_one_iff.mp hord
      refine ⟨1, ?_, Or.inl rfl, fun h => by omega⟩
      have hcard1 : Fintype.card (ZMod 1)ˣ = 1 := by
        rw [ZMod.card_units_eq_totient, Nat.totient_one]
      have hsub : Subsingleton (ZMod 1)ˣ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      rw [Finset.sum_eq_single (1 : (ZMod 1)ˣ)]
      · simp [hlam_1]
      · intro u _ hu; exact absurd (Subsingleton.elim u 1) hu
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · -- `t ≥ 2`: split into prime power `t = p ^ k` vs coprime factorization `t = a * b`.
      let p := t.minFac
      have hp : p.Prime := Nat.minFac_prime ht1
      have hp_dvd : p ∣ t := Nat.minFac_dvd t
      let k := t.factorization p
      have hk_pos : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp (by omega) hp_dvd
      have hpk_dvd : p ^ k ∣ t := Nat.ordProj_dvd t p
      let b := t / p ^ k
      have htb : p ^ k * b = t := Nat.mul_div_cancel' hpk_dvd
      have hb_pos : 1 ≤ b := by
        by_contra h0
        have hb0 : b = 0 := Nat.eq_zero_of_not_pos h0
        rw [hb0, mul_zero] at htb
        omega
      have hcop : Nat.Coprime (p ^ k) b := by
        have hndvd : ¬ p ∣ b := by
          intro hpb
          have hpow : p ^ (k + 1) ∣ t := by
            rw [← htb, pow_succ]
            exact mul_dvd_mul_left (p ^ k) hpb
          have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpow
          dsimp only [k] at hle
          omega
        exact (hp.coprime_iff_not_dvd.mpr hndvd).pow_left k
      by_cases hb1 : b = 1
      · -- Prime power case `t = p ^ k`.
        have htpk : t = p ^ k := by rw [← htb, hb1, mul_one]
        have hlam_ne1 : lam ≠ 1 := fun h1 => by
          rw [h1, orderOf_one] at hord; omega
        have hgeom_t : (∑ a ∈ Finset.range t, lam ^ a) = 0 := by
          have h := geom_sum_mul lam t
          rw [hlam_t, sub_self] at h
          exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hlam_ne1)
        -- Split `range t` into multiples of `p` and units coprime to `p`.
        have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.range t)
          (fun a => p ∣ a) (fun a => lam ^ a)).symm
        rw [hgeom_t] at hsplit
        have hunits_sum : (∑ u : (ZMod t)ˣ, lam ^ ZMod.val u.val) =
            ∑ a ∈ (Finset.range t).filter (fun a => ¬ p ∣ a), lam ^ a := by
          refine Finset.sum_bij (fun u _ => ZMod.val u.val) ?_ ?_ ?_ ?_
          · intro u _
            rw [Finset.mem_filter, Finset.mem_range]
            refine ⟨ZMod.val_lt u.val, fun hpa => ?_⟩
            have hcu : Nat.Coprime (ZMod.val u.val) t := ZMod.val_coe_unit_coprime u
            have hd : p ∣ Nat.gcd (ZMod.val u.val) t := Nat.dvd_gcd hpa hp_dvd
            rw [hcu.gcd_eq_one] at hd
            exact hp.not_dvd_one hd
          · intro u₁ _ u₂ _ heq
            apply Units.ext
            exact (ZMod.val_injective t) heq
          · intro a ha
            rw [Finset.mem_filter, Finset.mem_range] at ha
            have hacop : Nat.Coprime a t := by
              rw [htpk]
              exact (hp.coprime_iff_not_dvd.mpr ha.right).symm.pow_right k
            let ua : (ZMod t)ˣ := ZMod.unitOfCoprime a hacop
            refine ⟨ua, Finset.mem_univ ua, ?_⟩
            change ZMod.val (a : ZMod t) = a
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha.left]
          · intro _ _; rfl
        have hmult_sum : (∑ a ∈ (Finset.range t).filter (fun a => p ∣ a), lam ^ a) =
            ∑ c ∈ Finset.range (p ^ (k - 1)), (lam ^ p) ^ c := by
          refine (Finset.sum_bij (fun c _ => p * c) ?_ ?_ ?_ ?_).symm
          · intro c hc
            rw [Finset.mem_range] at hc
            rw [Finset.mem_filter, Finset.mem_range]
            refine ⟨?_, dvd_mul_right p c⟩
            rw [htpk, ← Nat.sub_add_cancel hk_pos, pow_succ']
            exact Nat.mul_lt_mul_of_pos_left hc hp.pos
          · intro c₁ _ c₂ _ heq
            exact Nat.eq_of_mul_eq_mul_left hp.pos heq
          · intro a ha
            rw [Finset.mem_filter, Finset.mem_range] at ha
            obtain ⟨c, rfl⟩ := ha.right
            refine ⟨c, Finset.mem_range.mpr ?_, rfl⟩
            have hlt : p * c < p * p ^ (k - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel hk_pos, ← htpk]
              exact ha.left
            exact Nat.lt_of_mul_lt_mul_left hlt
          · intro c _; rw [pow_mul]
        by_cases hk1 : k = 1
        · have hm1 : (∑ c ∈ Finset.range (p ^ (k - 1)), (lam ^ p) ^ c) = 1 := by
            rw [hk1]; simp
          rw [hmult_sum, hm1, ← hunits_sum] at hsplit
          refine ⟨-1, ?_, Or.inr (Or.inr rfl), fun _ => ?_⟩
          · rw [Int.cast_neg, Int.cast_one]
            exact eq_neg_of_add_eq_zero_right hsplit.symm
          · have hφ : 1 ≤ Nat.totient t := Nat.totient_pos.mpr (by omega)
            omega
        · have hlamp_ne1 : lam ^ p ≠ 1 := by
            intro h1
            have hd := orderOf_dvd_of_pow_eq_one h1
            rw [hord, htpk] at hd
            have hle := Nat.le_of_dvd hp.pos hd
            have hlt : p < p ^ k := by
              have h2 : 2 ≤ k := by omega
              have hpow : p * p ≤ p ^ k := by
                rw [← sq]
                exact Nat.pow_le_pow_right hp.pos h2
              nlinarith [hp.two_le]
            omega
          have hlamp_pow : (lam ^ p) ^ (p ^ (k - 1)) = 1 := by
            rw [← pow_mul, ← pow_succ', Nat.sub_add_cancel hk_pos, ← htpk, hlam_t]
          have hm0 : (∑ c ∈ Finset.range (p ^ (k - 1)), (lam ^ p) ^ c) = 0 := by
            have h := geom_sum_mul (lam ^ p) (p ^ (k - 1))
            rw [hlamp_pow, sub_self] at h
            exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hlamp_ne1)
          rw [hmult_sum, hm0, zero_add, ← hunits_sum] at hsplit
          refine ⟨0, ?_, Or.inr (Or.inl rfl), fun _ => ?_⟩
          · rw [Int.cast_zero]; exact hsplit.symm
          · have hφ : 1 ≤ Nat.totient t := Nat.totient_pos.mpr (by omega)
            omega
      · -- Coprime split `t = a * b` with `a = p ^ k ≥ 2` and `b ≥ 2`.
        let a := p ^ k
        have hab_eq : a * b = t := htb
        have ha_ge2 : 2 ≤ a := by
          have hp2 : 2 ≤ p := hp.two_le
          exact le_trans hp2 (Nat.le_self_pow (by omega : k ≠ 0) p)
        have hb_ge2 : 2 ≤ b := by omega
        have ha_lt : a < t := by
          have : a * 1 < a * b := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
          omega
        have hb_lt : b < t := by
          have : 1 * b < a * b := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          omega
        have hne_a : NeZero a := ⟨by omega⟩
        have hne_b : NeZero b := ⟨by omega⟩
        have hord_a : orderOf (lam ^ b) = a := by
          apply Nat.dvd_antisymm
          · exact orderOf_dvd_of_pow_eq_one (by rw [← pow_mul, mul_comm, hab_eq, hlam_t])
          · have h1 : lam ^ (b * orderOf (lam ^ b)) = 1 := by
              rw [pow_mul, pow_orderOf_eq_one]
            have hd : t ∣ b * orderOf (lam ^ b) := hord ▸ orderOf_dvd_of_pow_eq_one h1
            rw [← hab_eq, mul_comm a b] at hd
            exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < b) hd
        have hord_b : orderOf (lam ^ a) = b := by
          apply Nat.dvd_antisymm
          · exact orderOf_dvd_of_pow_eq_one (by rw [← pow_mul, hab_eq, hlam_t])
          · have h1 : lam ^ (a * orderOf (lam ^ a)) = 1 := by
              rw [pow_mul, pow_orderOf_eq_one]
            have hd : t ∣ a * orderOf (lam ^ a) := hord ▸ orderOf_dvd_of_pow_eq_one h1
            rw [← hab_eq] at hd
            exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < a) hd
        obtain ⟨z₁, hz₁_eq, hz₁_pm, _⟩ :=
          @ih a ha_lt (by omega) hne_a (lam ^ b) hord_a
        obtain ⟨z₂, hz₂_eq, hz₂_pm, _⟩ :=
          @ih b hb_lt (by omega) hne_b (lam ^ a) hord_b
        -- CRT bijection `(ZMod a)ˣ × (ZMod b)ˣ ≃ (ZMod t)ˣ` via `(u₁, u₂) ↦ u₁ * b + u₂ * a`.
        let ub : (ZMod a)ˣ := ZMod.unitOfCoprime b hcop.symm
        let ua : (ZMod b)ˣ := ZMod.unitOfCoprime a hcop
        have hcop_n : ∀ p : (ZMod a)ˣ × (ZMod b)ˣ,
            Nat.Coprime (ZMod.val p.fst.val * b + ZMod.val p.snd.val * a) t := by
          intro p
          rw [← htb]
          refine Nat.Coprime.mul_right ?_ ?_
          · rw [Nat.coprime_add_mul_right_left]
            exact (ZMod.val_coe_unit_coprime p.fst).mul_left hcop.symm
          · rw [add_comm, Nat.coprime_add_mul_right_left]
            exact (ZMod.val_coe_unit_coprime p.snd).mul_left hcop
        let φ : (ZMod a)ˣ × (ZMod b)ˣ → (ZMod t)ˣ := fun p =>
          ZMod.unitOfCoprime (ZMod.val p.fst.val * b + ZMod.val p.snd.val * a) (hcop_n p)
        have hφ_inj : Function.Injective φ := by
          intro p₁ p₂ heq
          have hval : ((ZMod.val p₁.fst.val * b + ZMod.val p₁.snd.val * a : ℕ) : ZMod t) =
              ((ZMod.val p₂.fst.val * b + ZMod.val p₂.snd.val * a : ℕ) : ZMod t) :=
            congrArg Units.val heq
          have ha_dvd : a ∣ t := ⟨b, htb.symm⟩
          have hb_dvd : b ∣ t := ⟨a, by rw [← htb, mul_comm]⟩
          have h1 := congrArg (ZMod.castHom ha_dvd (ZMod a)) hval
          rw [map_natCast, map_natCast] at h1
          simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
            ZMod.natCast_self, mul_zero, add_zero] at h1
          have h1u : p₁.fst * ub = p₂.fst * ub := Units.ext (by
            simpa [ub] using h1)
          have h2 := congrArg (ZMod.castHom hb_dvd (ZMod b)) hval
          rw [map_natCast, map_natCast] at h2
          simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
            ZMod.natCast_self, mul_zero, zero_add] at h2
          have h2u : p₁.snd * ua = p₂.snd * ua := Units.ext (by
            simpa [ua] using h2)
          exact Prod.ext (mul_right_cancel h1u) (mul_right_cancel h2u)
        have hcard_eq : Fintype.card ((ZMod a)ˣ × (ZMod b)ˣ) = Fintype.card (ZMod t)ˣ := by
          rw [Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
            ZMod.card_units_eq_totient, ← Nat.totient_mul hcop, htb]
        have hφ_bij : Function.Bijective φ :=
          (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard_eq⟩
        have hpow_mod : ∀ n : ℕ, lam ^ (n % t) = lam ^ n := by
          intro n
          conv_rhs => rw [← Nat.div_add_mod n t]
          rw [pow_add, pow_mul, hlam_t, one_pow, one_mul]
        have hsum_prod : (∑ u : (ZMod t)ˣ, lam ^ ZMod.val u.val) =
            (∑ u₁ : (ZMod a)ˣ, (lam ^ b) ^ ZMod.val u₁.val) *
              (∑ u₂ : (ZMod b)ˣ, (lam ^ a) ^ ZMod.val u₂.val) := by
          rw [← Fintype.sum_equiv (Equiv.ofBijective φ hφ_bij)
            (fun p => lam ^ ZMod.val (φ p).val) (fun u => lam ^ ZMod.val u.val) (fun _ => rfl)]
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u₂ _ => ?_
          change lam ^ ZMod.val ((ZMod.val u₁.val * b + ZMod.val u₂.val * a : ℕ) : ZMod t) = _
          rw [ZMod.val_natCast, hpow_mod, pow_add, pow_mul', pow_mul']
        have hz_pm : z₁ * z₂ = 1 ∨ z₁ * z₂ = 0 ∨ z₁ * z₂ = -1 := by
          rcases hz₁_pm with rfl | rfl | rfl <;> rcases hz₂_pm with rfl | rfl | rfl <;> decide
        have htot_ge2 : 2 ≤ Nat.totient t := by
          have ht3 : 3 ≤ t := by nlinarith
          have hcop_sub : t.Coprime (t - 1) := by
            have h1 : Nat.Coprime (t - 1) ((t - 1) + 1) := Nat.coprime_self_add_right.mpr
              (Nat.coprime_one_right (t - 1))
            rw [Nat.sub_add_cancel (by omega)] at h1
            exact h1.symm
          have hsub : ({1, t - 1} : Finset ℕ) ⊆ (Finset.range t).filter (t.Coprime ·) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rw [Finset.mem_filter, Finset.mem_range]
            rcases hx with rfl | rfl
            · exact ⟨by omega, Nat.coprime_one_right t⟩
            · exact ⟨by omega, hcop_sub⟩
          have hcard2 : ({1, t - 1} : Finset ℕ).card = 2 :=
            Finset.card_pair (by omega)
          have hle := Finset.card_le_card hsub
          rw [hcard2] at hle
          simpa [Nat.totient] using hle
        refine ⟨z₁ * z₂, ?_, hz_pm, fun _ => ?_⟩
        · rw [hsum_prod, hz₁_eq, hz₂_eq, Int.cast_mul]
        · rcases hz_pm with h | h | h <;> omega

private theorem sum_roots_of_unity_eq_card_imp_all_one {K : Type u}
    [Field K] [CharZero K] [IsAlgClosed K]
    {m d : ℕ} (hm : 1 ≤ m) (lam : Fin d → K)
    (hpow : ∀ a : Fin d, lam a ^ m = 1) (hsum : (∑ a : Fin d, lam a) = (d : K)) :
    ∀ a : Fin d, lam a = 1 := by
  have hm_ne : NeZero m := ⟨by omega⟩
  obtain ⟨ζ, hζ_ord, hζ_gen⟩ := exists_primitive_root_of_unity (K := K) m hm
  have hζ_m : ζ ^ m = 1 := hζ_ord ▸ pow_orderOf_eq_one ζ
  have hexp : ∀ a : Fin d, ∃ e : ℕ, lam a = ζ ^ e := fun a => hζ_gen (lam a) (hpow a)
  let e : Fin d → ℕ := fun a => (hexp a).choose
  have he_spec : ∀ a : Fin d, lam a = ζ ^ (e a) := fun a => (hexp a).choose_spec
  let P : Polynomial ℤ := (∑ a : Fin d, Polynomial.X ^ (e a)) - Polynomial.C (d : ℤ)
  have hP_eval : Polynomial.aeval ζ P = 0 := by
    dsimp only [P]
    rw [map_sub, map_sum, Polynomial.aeval_C]
    simp_rw [map_pow, Polynomial.aeval_X, ← he_spec]
    rw [hsum]
    simp
  have hζ_int : IsIntegral ℤ ζ :=
    ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 (by omega), by
      simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, hζ_m]⟩
  have hmin_dvd_P : minpoly ℤ ζ ∣ P := minpoly.isIntegrallyClosed_dvd hζ_int hP_eval
  -- By Dedekind's lemma, `∑ a, (lam a) ^ u = d` for every `u : (ZMod m)ˣ`.
  have hgal : ∀ u : (ZMod m)ˣ, (∑ a : Fin d, (lam a) ^ ZMod.val u.val) = (d : K) := by
    intro u
    by_cases hm1 : m = 1
    · subst hm1
      have hlam1 : ∀ a : Fin d, lam a = 1 := fun a => by simpa using hpow a
      simp [hlam1]
    · have hu_pos : 1 ≤ ZMod.val u.val := by
        by_contra h0
        have hv0 : ZMod.val u.val = 0 := by omega
        have hcop := ZMod.val_coe_unit_coprime u
        rw [hv0, Nat.coprime_zero_left] at hcop
        exact hm1 hcop
      have hdvd : minpoly ℤ (ζ ^ ZMod.val u.val) ∣ P :=
        dvd_trans (dedekind_minpoly_pow_coprime hm (ZMod.val u.val) hu_pos
          (ZMod.val_coe_unit_coprime u) hζ_m) hmin_dvd_P
      obtain ⟨Q, hQ⟩ := hdvd
      have hP_u : Polynomial.aeval (ζ ^ ZMod.val u.val) P = 0 := by
        rw [hQ, map_mul, minpoly.aeval, zero_mul]
      dsimp only [P] at hP_u
      rw [map_sub, map_sum, Polynomial.aeval_C] at hP_u
      simp_rw [map_pow, Polynomial.aeval_X, ← pow_mul, mul_comm (ZMod.val u.val), pow_mul,
        ← he_spec] at hP_u
      have hcast : (algebraMap ℤ K) (d : ℤ) = (d : K) := by simp
      rw [hcast] at hP_u
      exact sub_eq_zero.mp hP_u
  -- Sum over `u : (ZMod m)ˣ` and compare with Ramanujan sums via `ZMod.unitsMap_surjective`.
  have hterm_int : ∀ a : Fin d, ∃ s : ℤ,
      (∑ u : (ZMod m)ˣ, (lam a) ^ ZMod.val u.val) = (s : K) ∧
      s ≤ (Nat.totient m : ℤ) ∧ (lam a ≠ 1 → s < (Nat.totient m : ℤ)) := by
    intro a
    let t := orderOf (lam a)
    have ht_dvd : t ∣ m := orderOf_dvd_of_pow_eq_one (hpow a)
    have ht_pos : 1 ≤ t := Nat.pos_of_dvd_of_pos ht_dvd (by omega)
    have ht_ne : NeZero t := ⟨by omega⟩
    have hlam_t : (lam a) ^ t = 1 := pow_orderOf_eq_one (lam a)
    have hpow_mod_t : ∀ n : ℕ, (lam a) ^ (n % t) = (lam a) ^ n := by
      intro n
      conv_rhs => rw [← Nat.div_add_mod n t]
      rw [pow_add, pow_mul, hlam_t, one_pow, one_mul]
    let π : (ZMod m)ˣ →* (ZMod t)ˣ := ZMod.unitsMap ht_dvd
    have hπ_surj : Function.Surjective π := ZMod.unitsMap_surjective ht_dvd
    -- Every fiber of `π` has the same cardinality `k_fib = |ker π| ≥ 1`.
    let k_fib : ℕ := (Finset.univ.filter fun u : (ZMod m)ˣ => π u = 1).card
    have hfib_card : ∀ v : (ZMod t)ˣ,
        (Finset.univ.filter fun u : (ZMod m)ˣ => π u = v).card = k_fib := by
      intro v
      obtain ⟨u₀, hu₀⟩ := hπ_surj v
      refine Finset.card_bij (fun u _ => u₀⁻¹ * u) ?_ ?_ ?_
      · intro u hu
        rw [Finset.mem_filter] at hu ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [map_mul, map_inv, hu₀, hu.right, inv_mul_cancel]
      · intro u₁ _ u₂ _ h; exact mul_left_cancel h
      · intro w hw
        rw [Finset.mem_filter] at hw
        refine ⟨u₀ * w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, inv_mul_cancel_left u₀ w⟩
        rw [map_mul, hu₀, hw.right, mul_one]
    have hkf_pos : 1 ≤ k_fib := by
      have h1 : (1 : (ZMod m)ˣ) ∈ Finset.univ.filter (fun u : (ZMod m)ˣ => π u = 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ 1, map_one π⟩
      exact Finset.card_pos.mpr ⟨1, h1⟩
    have hcard_mul : k_fib * Nat.totient t = Nat.totient m := by
      have hpart : Fintype.card (ZMod m)ˣ =
          ∑ v : (ZMod t)ˣ, (Finset.univ.filter fun u : (ZMod m)ˣ => π u = v).card := by
        rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := π)
          (fun _ _ => Finset.mem_univ _)]
      simp_rw [hfib_card, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        ZMod.card_units_eq_totient] at hpart
      rw [mul_comm]
      exact hpart.symm
    have hpow_π : ∀ u : (ZMod m)ˣ, (lam a) ^ ZMod.val u.val = (lam a) ^ ZMod.val (π u).val := by
      intro u
      have hval_π : ZMod.val (π u).val = ZMod.val u.val % t := by
        have h1 : (π u).val = ((ZMod.val u.val : ℕ) : ZMod t) := by
          rw [ZMod.unitsMap_val, ZMod.cast_eq_val]
        rw [h1, ZMod.val_natCast]
      rw [hval_π, hpow_mod_t]
    have hsum_fib : (∑ u : (ZMod m)ˣ, (lam a) ^ ZMod.val u.val) =
        (k_fib : K) * ∑ v : (ZMod t)ˣ, (lam a) ^ ZMod.val v.val := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := π) (fun _ _ => Finset.mem_univ _)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hconst : ∀ u ∈ Finset.univ.filter (fun u : (ZMod m)ˣ => π u = v),
          (lam a) ^ ZMod.val u.val = (lam a) ^ ZMod.val v.val := by
        intro u hu
        rw [hpow_π u, (Finset.mem_filter.mp hu).right]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfib_card v, nsmul_eq_mul]
    obtain ⟨z, hz_eq, hz_pm, hz_lt⟩ := @ramanujan_sum_mem_pm_one K _ t ht_pos ht_ne (lam a) rfl
    refine ⟨(k_fib : ℤ) * z, ?_, ?_, ?_⟩
    · rw [hsum_fib, hz_eq, Int.cast_mul, Int.cast_natCast]
    · by_cases ht2 : 2 ≤ t
      · have hlt := hz_lt ht2
        have hmul : (k_fib : ℤ) * z < (k_fib : ℤ) * (Nat.totient t : ℤ) :=
          mul_lt_mul_of_pos_left hlt (by omega)
        have hcm : (k_fib : ℤ) * (Nat.totient t : ℤ) = (Nat.totient m : ℤ) := by
          exact_mod_cast hcard_mul
        omega
      · have ht1 : t = 1 := by omega
        have hcm : (k_fib : ℤ) * (Nat.totient t : ℤ) = (Nat.totient m : ℤ) := by
          exact_mod_cast hcard_mul
        rw [ht1, Nat.totient_one, Nat.cast_one, mul_one] at hcm
        rcases hz_pm with rfl | rfl | rfl <;> omega
    · intro hne
      have ht2 : 2 ≤ t := by
        by_contra hlt
        have ht1 : t = 1 := by omega
        exact hne (orderOf_eq_one_iff.mp ht1)
      have hlt := hz_lt ht2
      have hmul : (k_fib : ℤ) * z < (k_fib : ℤ) * (Nat.totient t : ℤ) :=
        mul_lt_mul_of_pos_left hlt (by omega)
      have hcm : (k_fib : ℤ) * (Nat.totient t : ℤ) = (Nat.totient m : ℤ) := by
        exact_mod_cast hcard_mul
      omega
  let s : Fin d → ℤ := fun a => (hterm_int a).choose
  have hs_eq : ∀ a : Fin d, (∑ u : (ZMod m)ˣ, (lam a) ^ ZMod.val u.val) = (s a : K) :=
    fun a => (hterm_int a).choose_spec.left
  have hs_le : ∀ a : Fin d, s a ≤ (Nat.totient m : ℤ) :=
    fun a => (hterm_int a).choose_spec.right.left
  have hs_lt : ∀ a : Fin d, lam a ≠ 1 → s a < (Nat.totient m : ℤ) :=
    fun a => (hterm_int a).choose_spec.right.right
  have hsum_K : ((∑ a : Fin d, s a : ℤ) : K) = ((∑ _a : Fin d, (Nat.totient m : ℤ) : ℤ) : K) := by
    rw [Int.cast_sum, Int.cast_sum]
    calc ∑ a : Fin d, (s a : K)
        = ∑ a : Fin d, ∑ u : (ZMod m)ˣ, (lam a) ^ ZMod.val u.val :=
          Finset.sum_congr rfl fun a _ => (hs_eq a).symm
      _ = ∑ u : (ZMod m)ˣ, ∑ a : Fin d, (lam a) ^ ZMod.val u.val := Finset.sum_comm
      _ = ∑ _u : (ZMod m)ˣ, (d : K) := Finset.sum_congr rfl fun u _ => hgal u
      _ = (Nat.totient m : K) * (d : K) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
      _ = ∑ _a : Fin d, ((Nat.totient m : ℤ) : K) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Int.cast_natCast, mul_comm]
  have hsum_Z : (∑ a : Fin d, s a) = ∑ _a : Fin d, (Nat.totient m : ℤ) :=
    Int.cast_injective hsum_K
  intro a
  by_contra hne
  have hlt_sum : (∑ x : Fin d, s x) < ∑ _x : Fin d, (Nat.totient m : ℤ) :=
    Finset.sum_lt_sum (fun x _ => hs_le x) ⟨a, Finset.mem_univ a, hs_lt a hne⟩
  omega

end Part3BurnsideBrauerPrivate

/-- Burnside–Brauer theorem over any algebraically closed field of characteristic zero:
for a faithful representation `ρ` whose character takes values in `{vals j | j : Fin r}`,
`Representation.character ρ g = Representation.character ρ 1 ↔
  g = 1`, and every irreducible representation `σ` embeds into
`tensorPowRep ρ k` for some `k < r`. -/
theorem burnside_brauer_faithful_tensor_power {K : Type u} {G : Type v} {V W : Type u}
    [Field K] [CharZero K] [IsAlgClosed K] [Group G] [Fintype G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (ρ : Representation K G V) (hfaith : Function.Injective ρ)
    {r : ℕ} (vals : Fin r → K) (hvals : ∀ g : G, ∃ j : Fin r, Representation.character ρ g = vals j)
    (σ : Representation K G W) (hσ : Representation.IsIrreducible σ) :
    (∀ g : G, Representation.character ρ g = Representation.character ρ 1 ↔ g = 1) ∧
    ∃ k : ℕ, k < r ∧
      charInner (Representation.character (tensorPowRep ρ k)) (Representation.character σ) ≠ 0 ∧
      ∃ T : Representation.IntertwiningMap σ (tensorPowRep ρ k),
        Function.Injective T.toLinearMap := by
  let instDecK : DecidableEq K := Classical.decEq K
  let instDecG : DecidableEq G := Classical.decEq G
  have hcard_pos : 1 ≤ Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
  have hcard : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- Part 1: `Representation.character ρ g = Representation.character ρ 1 ↔ g = 1`.
  have hchar1 : Representation.character ρ 1 = (Module.finrank K V : K) := by
    dsimp only [Representation.character]
    rw [map_one, Module.End.one_eq_id, LinearMap.trace_id]
  have hker_char : ∀ g : G, Representation.character ρ g = Representation.character ρ 1 ↔ g = 1 :=
    by
    intro g
    constructor
    · intro hEq
      have hpow_g : (ρ g) ^ Fintype.card G = 1 := by
        rw [← map_pow, pow_card_eq_one, map_one]
      let R_m : Finset K :=
        ((Polynomial.X : Polynomial K) ^ Fintype.card G - 1).roots.toFinset
      obtain ⟨hmem_Rm, hsum_dim, htr_eq, hall_one⟩ :=
        @finite_order_spectral_decomp K V _ instDecK _ _ _ _ _
          (Fintype.card G) hcard_pos (ρ g) hpow_g
      -- Build an explicit tuple of `d = finrank K V` eigenvalues (`m`-th roots of unity).
      let d := Module.finrank K V
      let mult : R_m → ℕ := fun μ =>
        Module.finrank K (LinearMap.ker (ρ g - μ.val • LinearMap.id))
      have hsum_mult : ∑ μ : R_m, mult μ = d := by
        rw [Finset.univ_eq_attach]
        exact (Finset.sum_attach R_m fun μ =>
          Module.finrank K (LinearMap.ker (ρ g - μ • LinearMap.id))).trans hsum_dim
      let eIdx : (Σ μ : R_m, Fin (mult μ)) ≃ Fin d :=
        (Fintype.equivFin (Σ μ : R_m, Fin (mult μ))).trans
          (finCongr (by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact hsum_mult))
      let lam : Fin d → K := fun idx => (eIdx.symm idx).fst.val
      have hlam_pow : ∀ idx : Fin d, lam idx ^ Fintype.card G = 1 := fun idx =>
        hmem_Rm _ (eIdx.symm idx).fst.property
      have hlam_sum : (∑ idx : Fin d, lam idx) = (d : K) := by
        rw [← hchar1, ← hEq]
        dsimp only [Representation.character]
        rw [htr_eq]
        rw [← Fintype.sum_equiv eIdx (fun p => p.fst.val) lam (fun p => by
          dsimp only [lam]; rw [Equiv.symm_apply_apply])]
        rw [Fintype.sum_sigma]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← Finset.sum_coe_sort R_m (fun μ => (Module.finrank K
          (LinearMap.ker (ρ g - μ • LinearMap.id)) : K) * μ)]
      have hall_lam1 : ∀ idx : Fin d, lam idx = 1 :=
        sum_roots_of_unity_eq_card_imp_all_one hcard_pos lam hlam_pow hlam_sum
      have hact_id : ρ g = LinearMap.id := by
        refine hall_one fun μ hμ hne => ?_
        by_contra hpos
        have hlt : 0 < mult ⟨μ, hμ⟩ := by
          dsimp only [mult]; omega
        let idx := eIdx ⟨⟨μ, hμ⟩, ⟨0, hlt⟩⟩
        have h1 : lam idx = 1 := hall_lam1 idx
        have hμ1 : lam idx = μ := by
          dsimp only [lam, idx]
          rw [Equiv.symm_apply_apply]
        exact hne (hμ1.symm.trans h1)
      exact hfaith (by rw [hact_id, map_one, Module.End.one_eq_id])
    · intro h1; subst h1; rfl
  -- Part 2: Annihilating polynomial `Q(X) = ∏_{c ∈ S} (X - C c)` of degree `< r`.
  let imgVals : Finset K := Finset.univ.image vals
  let S : Finset K := imgVals.erase (Representation.character ρ 1)
  have h1_mem : Representation.character ρ 1 ∈ imgVals := by
    obtain ⟨j, hj⟩ := hvals 1
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj.symm⟩
  have hS_card_lt : S.card < r := by
    have hle : imgVals.card ≤ r := by
      calc imgVals.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
        _ = r := Finset.card_fin r
    have hpos : 0 < imgVals.card := Finset.card_pos.mpr ⟨Representation.character ρ 1, h1_mem⟩
    have her : S.card = imgVals.card - 1 := Finset.card_erase_of_mem h1_mem
    omega
  let Q : Polynomial K := ∏ c ∈ S, (Polynomial.X - Polynomial.C c)
  have hQ_mon : Q.Monic :=
    Polynomial.monic_prod_of_monic S _ fun c _ => Polynomial.monic_X_sub_C c
  have hQ_deg : Q.natDegree = S.card := by
    dsimp only [Q]
    rw [Polynomial.natDegree_prod_of_monic S _ (fun c _ => Polynomial.monic_X_sub_C c)]
    simp
  have hQ_eval_1 : Q.eval (Representation.character ρ 1) ≠ 0 := by
    dsimp only [Q]
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun c hc => ?_
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.mpr (Finset.mem_erase.mp hc).left.symm
  have hQ_eval_ne1 : ∀ g : G, g ≠ 1 → Q.eval (Representation.character ρ g) = 0 := by
    intro g hg
    have hmem_S : Representation.character ρ g ∈ S := by
      refine Finset.mem_erase.mpr ⟨fun h => hg ((hker_char g).mp h), ?_⟩
      obtain ⟨j, hj⟩ := hvals g
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj.symm⟩
    dsimp only [Q]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero hmem_S (by simp)
  have hsum_Q_ne : (∑ g : G,
    Q.eval (Representation.character ρ g) * Representation.character σ g⁻¹) ≠ 0 := by
    rw [Finset.sum_eq_single (1 : G)]
    · have hσ1 : Representation.character σ (1 : G)⁻¹ = (Module.finrank K W : K) := by
        rw [inv_one]
        dsimp only [Representation.character]
        rw [map_one, Module.End.one_eq_id, LinearMap.trace_id]
      rw [hσ1]
      have hW_pos : 0 < Module.finrank K W := by
        have hnt : Nontrivial W := ((isIrreducible_iff _).mp hσ).left
        exact Module.finrank_pos
      exact mul_ne_zero hQ_eval_1 (Nat.cast_ne_zero.mpr (by omega))
    · intro g _ hg
      rw [hQ_eval_ne1 g hg, zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ 1) hnot
  have hpow_char : ∀ (k : ℕ) (g : G),
    Representation.character (tensorPowRep ρ k) g = (Representation.character ρ g) ^ k := by
    intro k g
    have hpow_eq := (tensorPowRep_zero_succ_and_character ρ g k).right.right
    exact hpow_eq
  have hsum_expand : (∑ g : G,
    Q.eval (Representation.character ρ g) * Representation.character σ g⁻¹) =
      ∑ k ∈ Finset.range (Q.natDegree + 1),
        Q.coeff k * ((Fintype.card G : K) *
          charInner (Representation.character (tensorPowRep ρ k)) (Representation.character σ)) :=
            by
    have hterm : ∀ g : G, Q.eval (Representation.character ρ g) * Representation.character σ g⁻¹ =
        ∑ k ∈ Finset.range (Q.natDegree + 1),
          Q.coeff k * (Representation.character (tensorPowRep ρ k) g *
            Representation.character σ g⁻¹) := by
      intro g
      rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hpow_char k g, mul_assoc]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    dsimp only [charInner]
    rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul]
  rw [hsum_expand] at hsum_Q_ne
  have hex_k : ∃ k ∈ Finset.range (Q.natDegree + 1),
      charInner (Representation.character (tensorPowRep ρ k)) (Representation.character σ) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hsum_Q_ne
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [hall k hk, mul_zero, mul_zero]
  obtain ⟨k, hk_mem, hk_ne⟩ := hex_k
  have hk_lt : k < r := by
    have hle := Finset.mem_range.mp hk_mem
    omega
  -- Nonzero `charInner` implies `0 < finrank Hom_G(σ, ρ^{⊗ k})`, giving an injective intertwiner.
  have hfin_eq : (Module.finrank K (Representation.IntertwiningMap σ (tensorPowRep ρ k)) : K) =
      charInner (Representation.character (tensorPowRep ρ k)) (Representation.character σ) := by
    have h := finrank_intertwiner_eq_charInner hcard σ (tensorPowRep ρ k)
    rw [h]
    dsimp only [charInner]
    congr 1
    refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
    simp only [Equiv.inv_apply, inv_inv, mul_comm]
  have hfin_pos : 0 < Module.finrank K (Representation.IntertwiningMap σ (tensorPowRep ρ k)) := by
    by_contra h0
    have h0' : Module.finrank K (Representation.IntertwiningMap σ (tensorPowRep ρ k)) = 0 :=
      by omega
    rw [h0', Nat.cast_zero] at hfin_eq
    exact hk_ne hfin_eq.symm
  have hnt : Nontrivial (Representation.IntertwiningMap σ (tensorPowRep ρ k)) :=
    Module.nontrivial_of_finrank_pos hfin_pos
  obtain ⟨T, hT_ne⟩ := exists_ne (0 : Representation.IntertwiningMap σ (tensorPowRep ρ k))
  have hT_inj : Function.Injective T.toLinearMap := by
    rw [← LinearMap.ker_eq_bot]
    have hker_inv : ∀ g : G, ∀ w ∈ LinearMap.ker T.toLinearMap,
        σ g w ∈ LinearMap.ker T.toLinearMap := by
      intro g w hw
      rw [LinearMap.mem_ker] at hw ⊢
      rw [intertwiner_map_act T g w, hw, map_zero]
    rcases ((isIrreducible_iff σ).mp hσ).right (LinearMap.ker T.toLinearMap) hker_inv with hbot |
      htop
    · exact hbot
    · exfalso
      apply hT_ne
      apply Representation.IntertwiningMap.ext
      apply LinearMap.ext
      intro w
      exact LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
  exact ⟨hker_char, k, hk_lt, hk_ne, T, hT_inj⟩

end Cslib.RepresentationTheory.CharactersAndMackey

