/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Finiteness.Defs
import CslibFrontier.Foundations.GroupTheory.IcosahedralRep
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.NhdsWithin

/-!
# Gowers Quasirandom Groups, Rational Mixing, and Frobenius Bounds for `SL₂(F)` and `Aₙ`

This module develops a uniform theory of quasirandom finite groups over algebraically closed fields
of characteristic zero, rational/integer Gowers mixing and Nikolov–Pyber triple-product coverage,
and universal Frobenius lower bounds for `SL₂(F)` and alternating groups `Aₙ`.

The public API keeps `Real` and `Complex` out of its public signatures and public imports, while
using Mathlib's real/complex spectral theory (`Analysis.Matrix.Spectrum`, `Analysis.Matrix.PosDef`)
for the rational Rayleigh–trace multiplicity bound, finite abelian Pontryagin duality
(`Analysis.Fourier.FiniteAbelian.PontryaginDuality`) for abelian collapse, and the faithful 3D
icosahedral representation from `CslibFrontier.Foundations.GroupTheory.IcosahedralRep` for
exactness at `A₅`.

## Main definitions

* `Cslib.GroupTheory.groupAugSpace`: the mean-zero (augmentation) subspace
  `{f : G → K | ∑ g : G, f g = 0}`.
* `Cslib.GroupTheory.IsQuasirandomGroup`: algebraic `d`-quasirandomness (after W. T. Gowers,
  *Quasirandom groups*, *Combin. Probab. Comput.* 2008),
  requiring every nonzero left-`G`-invariant subspace of `groupAugSpace K G` over an algebraically
  closed characteristic-zero field `K` to have dimension at least `d`.
* `Cslib.GroupTheory.frobeniusSL2Bound`: Frobenius's sharp minimal nontrivial representation
  dimension `q - 1` (characteristic `2`) or `(q - 1) / 2` (odd characteristic) for `SL₂(𝔽_q)`.

## Main results

1. **Algebraic quasirandomness foundations:**
   * `Cslib.GroupTheory.isQuasirandomGroup_iff_forall_nontrivial_rep`: equivalence with every
     nontrivial finite-dimensional `K`-representation having dimension at least `d`.
   * `Cslib.GroupTheory.IsQuasirandomGroup.of_surjective`: preservation under surjective
     homomorphisms.
   * `Cslib.GroupTheory.not_isQuasirandomGroup_two_of_commGroup` and
     `Cslib.GroupTheory.commutator_eq_top_of_isQuasirandomGroup_two`: abelian collapse (via
     Pontryagin duality) and perfection (`[G, G] = G`) of `2`-quasirandom groups.
2. **Rational/integer Gowers mixing, Nikolov–Pyber `A * B * C = univ`, and Cayley bicliques:**
   * `Cslib.GroupTheory.rayleigh_mul_le_trace_mul_of_eigenspace_finrank_ge`: generic Rayleigh–trace
     multiplicity bound for symmetric positive semidefinite rational matrices via the spectral
     theorem for real/complex Hermitian positive semidefinite matrices.
   * `Cslib.GroupTheory.gowers_conv_l2_sq_le`: convolution `ℓ₂` bound derived from
     `rayleigh_mul_le_trace_mul_of_eigenspace_finrank_ge`.
   * `Cslib.GroupTheory.gowers_bilinear_mixing_sq_le`,
     `Cslib.GroupTheory.gowers_triple_mixing_sq_le`,
     `Cslib.GroupTheory.gowers_card_mul_le_of_disjoint`,
     `Cslib.GroupTheory.gowers_productFree_card_le`,
     `Cslib.GroupTheory.gowers_card_mul_ge`,
     `Cslib.GroupTheory.nikolov_pyber_mul_triple_eq_univ_centered`,
     `Cslib.GroupTheory.nikolov_pyber_mul_triple_eq_univ`, and
     `Cslib.GroupTheory.gowers_cayley_biclique_free` (after W. T. Gowers 2008, L. Babai,
     N. Nikolov, and L. Pyber 2008, and N. Nikolov and L. Pyber 2011).
3. **Universal Frobenius bounds for `SL₂(F)` and alternating groups `Aₙ`:**
   * `Cslib.GroupTheory.card_sl2_fin_two`, `Cslib.GroupTheory.isQuasirandomGroup_sl2_odd`,
     `Cslib.GroupTheory.isQuasirandomGroup_sl2_charTwo`, `Cslib.GroupTheory.isQuasirandomGroup_sl2`,
     `Cslib.GroupTheory.not_isQuasirandomGroup_card_succ_sl2`, and
     `Cslib.GroupTheory.nikolov_pyber_sl2_eq_univ` (after F. G. Frobenius 1896).
   * `Cslib.GroupTheory.isQuasirandomGroup_alternatingGroup` (`n - 2` for all `n ≥ 5`; note that
     Frobenius's 1901 exact bound is `d(A₅) = 3` and `d(Aₙ) = n - 1` for `n ≥ 6`),
     `Cslib.GroupTheory.not_isQuasirandomGroup_four_alternatingGroup_five` (via the faithful 3D
     icosahedral representation `Cslib.icosahedralRep`, showing `d(A₅) = 3` is sharp), and
     `Cslib.GroupTheory.not_isQuasirandomGroup_alternatingGroup` (`¬ IsQuasirandomGroup n Aₙ`
     for all `n ≥ 3`).
-/

public section

namespace Cslib.GroupTheory

open Finset
open scoped BigOperators Matrix Pointwise

universe u v

/-! ### Part 1. Algebraic `d`-Quasirandom Groups -/

/-- The mean-zero (augmentation) subspace `{f : G → K | ∑ g : G, f g = 0}`. -/
@[expose] def groupAugSpace (K : Type*) [CommRing K] (G : Type u) [Fintype G] :
    Submodule K (G → K) where
  carrier := {f : G → K | ∑ g : G, f g = 0}
  zero_mem' := Finset.sum_const_zero
  add_mem' {f₁ f₂} h₁ h₂ := by
    rw [Set.mem_ofPred_eq] at h₁ h₂ ⊢
    simp only [Pi.add_apply, Finset.sum_add_distrib, h₁, h₂, add_zero]
  smul_mem' c f hf := by
    rw [Set.mem_ofPred_eq] at hf ⊢
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hf, mul_zero]

private theorem finrank_groupAugSpace (K : Type*) [Field K] (α : Type*) [Fintype α] [Nonempty α] :
    Module.finrank K (groupAugSpace K α) = Fintype.card α - 1 := by
  classical
  let sumMap : (α → K) →ₗ[K] K :=
    { toFun := fun f => ∑ p : α, f p
      map_add' := fun _ _ => Finset.sum_add_distrib
      map_smul' := fun c f => by
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply] }
  have hker : LinearMap.ker sumMap = groupAugSpace K α := by ext f; rfl
  have hsurj : LinearMap.range sumMap = ⊤ := eq_top_iff.mpr fun r _ =>
    ⟨Pi.single (Classical.arbitrary α) r, by
      simp only [sumMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_pi_single',
        Finset.mem_univ, ↓reduceIte]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker sumMap
  rw [hsurj, finrank_top, Module.finrank_self, hker, Module.finrank_pi] at hrn
  omega

/-- **Gowers's (2008) `d`-Quasirandom Finite Group** (algebraic formulation): every nonzero
left-`G`-invariant `K`-subspace of `groupAugSpace K G` over an algebraically closed field `K` of
characteristic zero has dimension at least `d`. -/
@[expose] def IsQuasirandomGroup (d : ℕ) (G : Type u) [Group G] [Fintype G] : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (W : Submodule K (G → K)),
    W ≠ ⊥ → W ≤ groupAugSpace K G →
    (∀ (g : G) (f : G → K), f ∈ W → (fun x => f (g⁻¹ * x)) ∈ W) →
    d ≤ Module.finrank K W

/-- Every finite group is `1`-quasirandom. -/
theorem isQuasirandomGroup_one (G : Type u) [Group G] [Fintype G] :
    IsQuasirandomGroup 1 G := by
  intro K _ _ _ W hW _ _
  obtain ⟨f, hf_mem, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  exact Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨f, hf_mem⟩, fun h => hf_ne (congrArg Subtype.val h)⟩

/-- Monotonicity of `d`-quasirandomness in the lower-bound parameter `d`. -/
theorem IsQuasirandomGroup.mono {d₁ d₂ : ℕ} {G : Type u} [Group G] [Fintype G]
    (hle : d₁ ≤ d₂) (hG : IsQuasirandomGroup d₂ G) :
    IsQuasirandomGroup d₁ G :=
  fun K _ _ _ W hW hAug hInv => le_trans hle (hG K W hW hAug hInv)

private def leftTranslateHom {K : Type*} [CommRing K] {G : Type u} [Group G] :
    G →* ((G → K) →ₗ[K] (G → K)) where
  toFun g :=
    { toFun := fun f x => f (g⁻¹ * x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, inv_one, one_mul, one_apply_eq_self]
  map_mul' g₁ g₂ := by
    ext f x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_inv_rev, mul_assoc, mul_apply_eq_comp]

/-- Equivalence with Gowers's representation-theoretic definition: `G` is `d`-quasirandom iff every
nontrivial finite-dimensional `K`-representation of `G` has dimension at least `d`. -/
theorem isQuasirandomGroup_iff_forall_nontrivial_rep {d : ℕ} {G : Type u} [Group G] [Fintype G] :
    IsQuasirandomGroup d G ↔
      ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
        (V : Type u) [AddCommGroup V] [Module K V] [Module.Finite K V]
        (ρ : G →* (V →ₗ[K] V)), (∃ g : G, ρ g ≠ LinearMap.id) → d ≤ Module.finrank K V := by
  constructor
  · intro hG K _ _ _ V _ _ _ ρ ⟨g₀, hg₀⟩
    let P : V →ₗ[K] V :=
      ((Fintype.card G : K)⁻¹) • ∑ g : G, ρ g
    have hcardK : (Fintype.card G : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos.ne')
    have hP_mul : ∀ g : G, P.comp (ρ g) = P := by
      intro g
      ext v
      simp only [P, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply]
      congr 1
      calc
        ∑ h : G, ρ h (ρ g v) = ∑ h : G, ρ (h * g) v := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [map_mul, mul_apply_eq_comp]
        _ = ∑ h : G, ρ h v :=
          Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun _ => rfl)
    have hmul_P : ∀ g : G, (ρ g).comp P = P := by
      intro g
      ext v
      simp only [P, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
        map_smul, map_sum]
      congr 1
      calc
        ∑ h : G, ρ g (ρ h v) = ∑ h : G, ρ (g * h) v := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [map_mul, mul_apply_eq_comp]
        _ = ∑ h : G, ρ h v :=
          Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
    have hker_ne : LinearMap.ker P ≠ ⊥ := by
      intro hbot
      apply hg₀
      ext v
      have hv : ρ g₀ v - v ∈ LinearMap.ker P := by
        rw [LinearMap.mem_ker, map_sub]
        have h1 : P (ρ g₀ v) = P v := by
          simpa only [LinearMap.comp_apply] using LinearMap.congr_fun (hP_mul g₀) v
        rw [h1, sub_self]
      rw [hbot, Submodule.mem_bot, sub_eq_zero] at hv
      exact hv
    have hker_inv : ∀ (g : G) (v : V), v ∈ LinearMap.ker P → ρ g v ∈ LinearMap.ker P := by
      intro g v hv
      rw [LinearMap.mem_ker] at hv ⊢
      have h1 : P (ρ g v) = P v := by
        simpa only [LinearMap.comp_apply] using LinearMap.congr_fun (hP_mul g) v
      rw [h1, hv]
    -- Choose a minimal-finrank nonzero G-invariant subspace U ≤ ker P
    let invPred : ℕ → Prop := fun n =>
      ∃ U : Submodule K V, U ≠ ⊥ ∧ U ≤ LinearMap.ker P ∧
        (∀ (g : G) (v : V), v ∈ U → ρ g v ∈ U) ∧ Module.finrank K U = n
    have hex : ∃ n : ℕ, invPred n :=
      ⟨Module.finrank K (LinearMap.ker P), LinearMap.ker P, hker_ne, le_rfl, hker_inv, rfl⟩
    classical
    let nmin := Nat.find hex
    obtain ⟨U, hU_ne, hU_ker, hU_inv, hU_dim⟩ := Nat.find_spec hex
    have hU_simple : ∀ U' : Submodule K V, U' ≤ U →
        (∀ (g : G) (v : V), v ∈ U' → ρ g v ∈ U') → U' = ⊥ ∨ U' = U := by
      intro U' hU'_le hU'_inv
      by_cases hU'_bot : U' = ⊥
      · exact Or.inl hU'_bot
      · right
        have hle_dim : Module.finrank K U ≤ Module.finrank K U' := by
          rw [hU_dim]
          exact Nat.find_min' hex ⟨U', hU'_bot, le_trans hU'_le hU_ker, hU'_inv, rfl⟩
        exact Submodule.eq_of_le_of_finrank_le hU'_le hle_dim
    obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_ne
    let bU := Module.Basis.ofVectorSpace K U
    have hu₀_sub_ne : (⟨u₀, hu₀_mem⟩ : U) ≠ 0 := fun h => hu₀_ne (congrArg Subtype.val h)
    have hcoord_ex : ∃ i, bU.coord i ⟨u₀, hu₀_mem⟩ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hu₀_sub_ne
      apply bU.repr.injective
      ext i
      rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
      exact hall i
    obtain ⟨i₀, hφ_ne⟩ := hcoord_ex
    let φ : U →ₗ[K] K := bU.coord i₀
    let Φ : U →ₗ[K] (G → K) :=
      { toFun := fun v g => φ ⟨ρ g⁻¹ v.val, hU_inv g⁻¹ v.val v.property⟩
        map_add' := fun v₁ v₂ => by
          ext g
          have hadd : (⟨ρ g⁻¹ (v₁ + v₂).val, hU_inv g⁻¹ (v₁ + v₂).val (v₁ + v₂).property⟩ : U) =
              ⟨ρ g⁻¹ v₁.val, hU_inv g⁻¹ v₁.val v₁.property⟩ +
              ⟨ρ g⁻¹ v₂.val, hU_inv g⁻¹ v₂.val v₂.property⟩ :=
            Subtype.ext (map_add (ρ g⁻¹) v₁.val v₂.val)
          change φ ⟨ρ g⁻¹ (v₁ + v₂).val, _⟩ = φ _ + φ _
          rw [hadd, map_add]
        map_smul' := fun c v => by
          ext g
          have hsm : (⟨ρ g⁻¹ (c • v).val, hU_inv g⁻¹ (c • v).val (c • v).property⟩ : U) =
              c • ⟨ρ g⁻¹ v.val, hU_inv g⁻¹ v.val v.property⟩ :=
            Subtype.ext (map_smul (ρ g⁻¹) c v.val)
          change φ ⟨ρ g⁻¹ (c • v).val, _⟩ = c • φ _
          rw [hsm, map_smul] }
    have hΦ_ne_bot : LinearMap.range Φ ≠ ⊥ := by
      intro hbot
      have hmem : Φ ⟨u₀, hu₀_mem⟩ ∈ LinearMap.range Φ := ⟨⟨u₀, hu₀_mem⟩, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have h1 : Φ ⟨u₀, hu₀_mem⟩ 1 = 0 := congrFun hmem 1
      have h2 : Φ ⟨u₀, hu₀_mem⟩ 1 = φ ⟨u₀, hu₀_mem⟩ := by
        change φ ⟨ρ (1 : G)⁻¹ u₀, _⟩ = φ ⟨u₀, hu₀_mem⟩
        congr 1
        apply Subtype.ext
        simp only [inv_one, map_one, one_apply_eq_self]
      rw [h2] at h1
      exact hφ_ne h1
    have hΦ_ker : LinearMap.ker Φ = ⊥ := by
      let Ksub : Submodule K V := (LinearMap.ker Φ).map U.subtype
      have hKsub_le : Ksub ≤ U := Submodule.map_subtype_le U (LinearMap.ker Φ)
      have hKsub_inv : ∀ (g : G) (v : V), v ∈ Ksub → ρ g v ∈ Ksub := by
        intro g v hv
        rw [Submodule.mem_map] at hv ⊢
        obtain ⟨u, hu_ker, rfl⟩ := hv
        refine ⟨⟨ρ g u.val, hU_inv g u.val u.property⟩, ?_, rfl⟩
        rw [LinearMap.mem_ker] at hu_ker ⊢
        ext x
        change φ ⟨ρ x⁻¹ (ρ g u.val), _⟩ = 0
        have hmul : ρ x⁻¹ (ρ g u.val) = ρ (g⁻¹ * x)⁻¹ u.val := by
          rw [mul_inv_rev, inv_inv, map_mul, mul_apply_eq_comp]
        have heq : (⟨ρ x⁻¹ (ρ g u.val), hU_inv x⁻¹ (ρ g u.val) (hU_inv g u.val u.property)⟩ : U) =
            ⟨ρ (g⁻¹ * x)⁻¹ u.val, hU_inv (g⁻¹ * x)⁻¹ u.val u.property⟩ :=
          Subtype.ext hmul
        rw [heq]
        exact congrFun hu_ker (g⁻¹ * x)
      rcases hU_simple Ksub hKsub_le hKsub_inv with hbot | htop
      · rw [Submodule.eq_bot_iff]
        intro u hu
        have hu_mem : u.val ∈ Ksub := Submodule.mem_map_of_mem hu
        rw [hbot, Submodule.mem_bot] at hu_mem
        exact Subtype.ext hu_mem
      · exfalso
        have hu₀_in : u₀ ∈ Ksub := htop.symm ▸ hu₀_mem
        rw [Submodule.mem_map] at hu₀_in
        obtain ⟨u, hu_ker, hu_eq⟩ := hu₀_in
        have hu_sub : u = ⟨u₀, hu₀_mem⟩ := Subtype.ext hu_eq
        rw [hu_sub, LinearMap.mem_ker] at hu_ker
        have h1 : Φ ⟨u₀, hu₀_mem⟩ 1 = 0 := congrFun hu_ker 1
        have h2 : Φ ⟨u₀, hu₀_mem⟩ 1 = φ ⟨u₀, hu₀_mem⟩ := by
          change φ ⟨ρ (1 : G)⁻¹ u₀, _⟩ = φ ⟨u₀, hu₀_mem⟩
          congr 1
          apply Subtype.ext
          simp only [inv_one, map_one, one_apply_eq_self]
        rw [h2] at h1
        exact hφ_ne h1
    have hΦ_aug : LinearMap.range Φ ≤ groupAugSpace K G := by
      rintro f ⟨u, rfl⟩
      rw [groupAugSpace, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
        Set.mem_ofPred_eq]
      have hsum : (∑ g : G, Φ u g) =
          φ (∑ g : G, (⟨ρ g⁻¹ u.val, hU_inv g⁻¹ u.val u.property⟩ : U)) :=
        (map_sum φ _ _).symm
      rw [hsum]
      have hzero : (∑ g : G, (⟨ρ g⁻¹ u.val, hU_inv g⁻¹ u.val u.property⟩ : U)) = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
        have hinv_sum : ∑ g : G, ρ g⁻¹ u.val = ∑ g : G, ρ g u.val :=
          Fintype.sum_equiv (Equiv.inv G) _ _ (fun _ => rfl)
        rw [hinv_sum]
        have hPu : P u.val = 0 := LinearMap.mem_ker.mp (hU_ker u.property)
        simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_zero] at hPu
        rcases hPu with hinv0 | hsum0
        · exact absurd (inv_eq_zero.mp hinv0) hcardK
        · exact hsum0
      rw [hzero, map_zero]
    have hΦ_inv : ∀ (g : G) (f : G → K), f ∈ LinearMap.range Φ →
        (fun x => f (g⁻¹ * x)) ∈ LinearMap.range Φ := by
      rintro g _ ⟨u, rfl⟩
      refine ⟨⟨ρ g u.val, hU_inv g u.val u.property⟩, ?_⟩
      ext x
      change φ ⟨ρ x⁻¹ (ρ g u.val), _⟩ = φ ⟨ρ (g⁻¹ * x)⁻¹ u.val, _⟩
      congr 1
      apply Subtype.ext
      change ρ x⁻¹ (ρ g u.val) = ρ (g⁻¹ * x)⁻¹ u.val
      rw [mul_inv_rev, inv_inv, map_mul, mul_apply_eq_comp]
    have hd_le : d ≤ Module.finrank K (LinearMap.range Φ) :=
      hG K (LinearMap.range Φ) hΦ_ne_bot hΦ_aug hΦ_inv
    have hrange_eq : Module.finrank K (LinearMap.range Φ) = Module.finrank K U :=
      LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hΦ_ker)
    calc
      d ≤ Module.finrank K (LinearMap.range Φ) := hd_le
      _ = Module.finrank K U := hrange_eq
      _ ≤ Module.finrank K V := Submodule.finrank_le U
  · intro hrep K _ _ _ W hW hAug hInv
    let ρ : G →* (W →ₗ[K] W) :=
      { toFun := fun g =>
          (leftTranslateHom (K := K) g).restrict (fun f hf => hInv g f hf)
        map_one' := by
          ext ⟨f, hf⟩ x
          simp only [LinearMap.restrict_apply, leftTranslateHom, MonoidHom.coe_mk, OneHom.coe_mk,
            LinearMap.coe_mk, AddHom.coe_mk, inv_one, one_mul, one_apply_eq_self]
        map_mul' := fun g₁ g₂ => by
          ext ⟨f, hf⟩ x
          simp only [LinearMap.restrict_apply, leftTranslateHom, MonoidHom.coe_mk, OneHom.coe_mk,
            LinearMap.coe_mk, AddHom.coe_mk, mul_inv_rev, mul_assoc, mul_apply_eq_comp] }
    have hnt : ∃ g : G, ρ g ≠ LinearMap.id := by
      by_contra hall
      push Not at hall
      obtain ⟨f, hf_mem, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
      have hconst : ∀ g : G, f g = f 1 := by
        intro g
        have hg := hall g⁻¹
        have hfg := congrArg (fun T : W →ₗ[K] W => (T ⟨f, hf_mem⟩).val 1) hg
        simpa only [ρ, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.restrict_apply,
          leftTranslateHom, LinearMap.coe_mk, AddHom.coe_mk, inv_inv, mul_one,
          LinearMap.id_coe, id_eq] using hfg
      have hsum0 : ∑ g : G, f g = 0 := hAug hf_mem
      have hsum_eq : ∑ g : G, f g = (Fintype.card G : K) * f 1 := by
        calc
          ∑ g : G, f g = ∑ _g : G, f 1 := Finset.sum_congr rfl fun g _ => hconst g
          _ = (Fintype.card G : K) * f 1 := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hsum_eq, mul_eq_zero] at hsum0
      have hf1 : f 1 = 0 := hsum0.resolve_left (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
      apply hf_ne
      ext g
      rw [hconst g, hf1, Pi.zero_apply]
    exact hrep K W ρ hnt

/-- Surjective homomorphisms preserve `d`-quasirandomness (`PSL₂(F)` and all simple quotients). -/
theorem IsQuasirandomGroup.of_surjective {d : ℕ} {G : Type u} {H : Type v}
    [Group G] [Fintype G] [Group H] [Fintype H]
    {φ : G →* H} (hφ : Function.Surjective φ) (hG : IsQuasirandomGroup d G) :
    IsQuasirandomGroup d H := by
  intro K _ _ _ W hW hAug hInv
  let pull : (H → K) →ₗ[K] (G → K) :=
    { toFun := fun f g => f (φ g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hpull_inj : Function.Injective pull := by
    intro f₁ f₂ hEq
    ext y
    obtain ⟨x, rfl⟩ := hφ y
    exact congrFun hEq x
  let W' : Submodule K (G → K) := W.map pull
  have hW'_ne : W' ≠ ⊥ := by
    intro hbot
    obtain ⟨f, hf_mem, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    have hmem : pull f ∈ W' := Submodule.mem_map_of_mem hf_mem
    rw [hbot, Submodule.mem_bot] at hmem
    exact hf_ne (hpull_inj (hmem.trans (map_zero pull).symm))
  have hW'_aug : W' ≤ groupAugSpace K G := by
    rintro _ ⟨f, hf_mem, rfl⟩
    rw [groupAugSpace, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq]
    classical
    have hfib : ∀ y : H, #{x : G | φ x = y} = #{x : G | φ x = 1} := by
      intro y
      obtain ⟨g₀, rfl⟩ := hφ y
      refine Finset.card_bij (fun x _ => g₀⁻¹ * x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [map_mul, map_inv, hx, inv_mul_cancel]
      · intro x₁ _ x₂ _ hEq
        exact mul_left_cancel hEq
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        refine ⟨g₀ * z, ?_, by rw [inv_mul_cancel_left]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, hz, mul_one]
    have hsum : ∑ x : G, f (φ x) = (#{x : G | φ x = 1} : K) * ∑ y : H, f y := by
      calc
        ∑ x : G, f (φ x) = ∑ y : H, ∑ x ∈ Finset.univ.filter (fun x : G => φ x = y), f (φ x) :=
          (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
        _ = ∑ y : H, ∑ _x ∈ Finset.univ.filter (fun x : G => φ x = y), f y := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x hx => ?_
          rw [(Finset.mem_filter.mp hx).right]
        _ = ∑ y : H, (#{x : G | φ x = 1} : K) * f y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_const, hfib y, nsmul_eq_mul]
        _ = (#{x : G | φ x = 1} : K) * ∑ y : H, f y := (Finset.mul_sum _ _ _).symm
    have hfy : ∑ y : H, f y = 0 := hAug hf_mem
    change ∑ x : G, f (φ x) = 0
    rw [hsum, hfy, mul_zero]
  have hW'_inv : ∀ (g : G) (f' : G → K), f' ∈ W' → (fun x => f' (g⁻¹ * x)) ∈ W' := by
    rintro g _ ⟨f, hf_mem, rfl⟩
    refine ⟨fun y => f ((φ g)⁻¹ * y), hInv (φ g) f hf_mem, ?_⟩
    ext x
    simp only [pull, LinearMap.coe_mk, AddHom.coe_mk, map_mul, map_inv]
  have hd_le : d ≤ Module.finrank K W' := hG K W' hW'_ne hW'_aug hW'_inv
  have hdim_eq : Module.finrank K W' = Module.finrank K W := by
    have heq : LinearMap.range (pull.comp W.subtype) = W' := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    rw [← heq]
    exact LinearMap.finrank_range_of_inj (hpull_inj.comp Subtype.val_injective)
  rw [← hdim_eq]
  exact hd_le

/-- Over an algebraically closed characteristic-zero field `K`, every `m ≥ 2` admits a nontrivial
`m`-th root of unity `ζ ∈ Kˣ` with `ζ ^ m = 1`, `ζ ≠ 1`, and `∑ i ∈ range m, (ζ : K) ^ i = 0`. -/
private theorem exists_nontrivial_root_of_unity {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {m : ℕ} (hm : 2 ≤ m) :
    ∃ ζ : Kˣ, ζ ^ m = 1 ∧ ζ ≠ 1 ∧ ∑ i ∈ Finset.range m, (ζ : K) ^ i = 0 := by
  have : NeZero (m : K) := ⟨Nat.cast_ne_zero.mpr (by omega)⟩
  have : IsSepClosed K := IsSepClosed.of_isAlgClosed K
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K m
  refine ⟨Units.mk0 ζ (hζ.ne_zero (by omega)),
    Units.ext (by simpa only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] using
      hζ.pow_eq_one),
    fun h => hζ.ne_one (by omega) (congrArg Units.val h), hζ.geom_sum_eq_zero (by omega)⟩

/-- Unit-exact abelian collapse: no nontrivial finite abelian group is `2`-quasirandom. -/
theorem not_isQuasirandomGroup_two_of_commGroup (G : Type u)
    [CommGroup G] [Fintype G] [Nontrivial G] :
    ¬ IsQuasirandomGroup 2 G := by
  intro hG
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
  have hofMul_ne : Additive.ofMul g₀ ≠ 0 := fun h => hg₀ (Additive.ofMul.injective h)
  obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.mpr hofMul_ne
  let f : G → ℂ := fun g => ψ (Additive.ofMul g)
  let W : Submodule ℂ (G → ℂ) := Submodule.span ℂ {f}
  have hf_ne : f ≠ 0 := fun h0 => one_ne_zero <| by
    simpa only [f, ofMul_one, AddChar.map_zero_eq_one, Pi.zero_apply] using congrFun h0 1
  have hW_ne : W ≠ ⊥ := fun hbot =>
    hf_ne ((Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.subset_span (Set.mem_singleton f)))
  have hW_aug : W ≤ groupAugSpace ℂ G := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    change ∑ g : G, ψ (Additive.ofMul g) = 0
    have hψ_ne : ψ ≠ 0 := fun h0 => hψ (by rw [h0]; rfl)
    simpa only [Fintype.sum_equiv Additive.ofMul _ (fun a => ψ a) (fun _ => rfl)] using
      AddChar.sum_eq_zero_iff_ne_zero.mpr hψ_ne
  have hW_inv : ∀ (g : G) (v : G → ℂ), v ∈ W → (fun x => v (g⁻¹ * x)) ∈ W := by
    intro g v hv
    rw [Submodule.mem_span_singleton] at hv ⊢
    obtain ⟨c, rfl⟩ := hv
    refine ⟨c * ψ (Additive.ofMul g⁻¹), funext fun x => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, f, ofMul_mul, AddChar.map_add_eq_mul]
    ring
  have hdim_le : Module.finrank ℂ W ≤ 1 := (finrank_span_singleton hf_ne).le
  have htwo_le : 2 ≤ Module.finrank ℂ W := hG ℂ W hW_ne hW_aug hW_inv
  omega

/-- Every `2`-quasirandom finite group is perfect (`[G, G] = G`). -/
theorem commutator_eq_top_of_isQuasirandomGroup_two {G : Type u} [Group G] [Fintype G]
    (hG : IsQuasirandomGroup 2 G) :
    commutator G = ⊤ := by
  classical
  by_contra hne
  have hnt : Nontrivial (G ⧸ commutator G) := by
    have hex : ∃ g : G, g ∉ commutator G := by
      by_contra hall
      push Not at hall
      exact hne (eq_top_iff.mpr fun x _ => hall x)
    obtain ⟨g, hg⟩ := hex
    refine ⟨⟨QuotientGroup.mk g, 1, ?_⟩⟩
    intro heq
    exact hg ((QuotientGroup.eq_one_iff g).mp heq)
  let commInst : CommGroup (G ⧸ commutator G) :=
    { (inferInstance : Group (G ⧸ commutator G)) with
      mul_comm := fun x y => by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
        obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
        change QuotientGroup.mk (a * b) = QuotientGroup.mk (b * a)
        rw [QuotientGroup.eq]
        have hcomm : (a * b)⁻¹ * (b * a) = (@commutatorElement G _).bracket b⁻¹ a⁻¹ := by
          simp only [commutatorElement_def, mul_inv_rev, inv_inv, mul_assoc]
        rw [hcomm]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top b⁻¹) (Subgroup.mem_top a⁻¹) }
  have hQ : IsQuasirandomGroup 2 (G ⧸ commutator G) :=
    hG.of_surjective (QuotientGroup.mk'_surjective (commutator G))
  exact @not_isQuasirandomGroup_two_of_commGroup (G ⧸ commutator G) commInst _ hnt hQ

/-! ### Part 2. Rational/Integer Gowers Mixing, Nikolov–Pyber `A * B * C = univ`, & Bicliques -/

/-- Lifting a symmetric positive semidefinite rational matrix to `ℝ` preserves positive
semidefiniteness by density of `ℚ` in `ℝ`. -/
private theorem posSemidef_map_real_of_rat {ι : Type u} [Fintype ι] {T : Matrix ι ι ℚ}
    (hTsym : Tᵀ = T) (hTpsd : ∀ u : ι → ℚ, 0 ≤ dotProduct u (T.mulVec u)) :
    (T.map (algebraMap ℚ ℝ)).PosSemidef :=
  Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.ext fun i j => congrArg (algebraMap ℚ ℝ) (congrFun (congrFun hTsym i) j), fun x =>
      (DenseRange.piMap fun _ : ι => Rat.denseRange_cast (𝕜 := ℝ)).induction_on x
        (isClosed_le continuous_const (by unfold dotProduct Matrix.mulVec; fun_prop)) fun u => by
          simpa only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.map, star_trivial,
            eq_ratCast, ← Rat.cast_mul, ← Rat.cast_sum] using Rat.cast_nonneg.mpr (hTpsd u)⟩

/-- Shifted `ℂ`-diagonalization of a real Hermitian rational matrix via its real eigenvector
unitary. -/
private theorem map_complex_sub_smul_eq {ι : Type u} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℚ} (hTR : (T.map (algebraMap ℚ ℝ)).IsHermitian) (r : ℝ) :
    T.map (algebraMap ℚ ℂ) - (r : ℂ) • 1 =
      Complex.ofRealHom.mapMatrix (hTR.eigenvectorUnitary : Matrix ι ι ℝ) *
        Matrix.diagonal (fun i => (hTR.eigenvalues i : ℂ) - (r : ℂ)) *
        Complex.ofRealHom.mapMatrix (star (hTR.eigenvectorUnitary : Matrix ι ι ℝ)) := by
  let φ := Complex.ofRealHom.mapMatrix (m := ι)
  let U : Matrix ι ι ℝ := hTR.eigenvectorUnitary
  have hU : U * star U = 1 := hTR.eigenvectorUnitary.property.right
  have hspec : T.map (algebraMap ℚ ℝ) = U * Matrix.diagonal hTR.eigenvalues * star U := by
    simpa only [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp]
      using hTR.spectral_theorem
  conv_lhs =>
    rw [show T.map (algebraMap ℚ ℂ) = φ (T.map (algebraMap ℚ ℝ)) from
        Matrix.ext fun i k => by simp [φ], hspec]
  rw [map_mul, map_mul, show φ (Matrix.diagonal hTR.eigenvalues) =
      Matrix.diagonal (fun i => (hTR.eigenvalues i : ℂ)) from Matrix.diagonal_map (map_zero _),
    ← Matrix.diagonal_sub (fun i => (hTR.eigenvalues i : ℂ)) (fun _ => (r : ℂ)), Matrix.mul_sub,
    Matrix.sub_mul, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, ← map_mul, hU, map_one]

/-- **Rational Rayleigh–Trace Multiplicity Bound:** if `T : Matrix ι ι ℚ` is symmetric and positive
semidefinite, and every nonzero eigenspace `ker (T_K - μ I)` over an algebraically closed field `K`
of characteristic zero has dimension at least `d`, then
`d * ⟨v, T v⟩ ≤ tr(T) * ⟨v, v⟩` for all `v : ι → ℚ`. -/
theorem rayleigh_mul_le_trace_mul_of_eigenspace_finrank_ge {d : ℕ} {ι : Type u} [Fintype ι]
    {T : Matrix ι ι ℚ} (hTsym : Tᵀ = T)
    (hTpsd : ∀ u : ι → ℚ, 0 ≤ dotProduct u (T.mulVec u))
    (hmult : ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (μ : K), μ ≠ 0 →
      LinearMap.ker ((T.map (algebraMap ℚ K)).mulVecLin - μ • LinearMap.id) ≠ ⊥ →
      d ≤ Module.finrank K
        (LinearMap.ker ((T.map (algebraMap ℚ K)).mulVecLin - μ • LinearMap.id)))
    (v : ι → ℚ) :
    (d : ℚ) * dotProduct v (T.mulVec v) ≤ T.trace * dotProduct v v := by
  classical
  let TR : Matrix ι ι ℝ := T.map (algebraMap ℚ ℝ)
  let TC : Matrix ι ι ℂ := T.map (algebraMap ℚ ℂ)
  have hTR_psd : TR.PosSemidef := posSemidef_map_real_of_rat hTsym hTpsd
  let hTR := hTR_psd.isHermitian
  let μ := hTR.eigenvalues
  let U : Matrix ι ι ℝ := hTR.eigenvectorUnitary
  have hU_mul : U * star U = 1 := hTR.eigenvectorUnitary.property.right
  have hTR_spec : TR = U * Matrix.diagonal μ * star U := by
    simpa only [U, μ, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp]
      using hTR.spectral_theorem
  have hμ_le (j : ι) : (d : ℝ) * μ j ≤ TR.trace := by
    by_cases hμj : μ j = 0
    · rw [hμj, mul_zero, hTR.trace_eq_sum_eigenvalues]
      exact Finset.sum_nonneg fun i _ => hTR_psd.eigenvalues_nonneg i
    let φ := Complex.ofRealHom.mapMatrix (m := ι)
    have hrank : (TC - (μ j : ℂ) • 1).rank = Fintype.card {i : ι // μ i ≠ μ j} := by
      have hdet : (φ U).det * (φ (star U)).det = 1 := by
        rw [← Matrix.det_mul, ← map_mul, hU_mul, map_one, Matrix.det_one]
      rw [map_complex_sub_smul_eq hTR (μ j), Matrix.rank_mul_eq_left_of_isUnit_det _ _
          (IsUnit.of_mul_eq_one (φ U).det (mul_comm (φ U).det _ ▸ hdet)),
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ (IsUnit.of_mul_eq_one (φ (star U)).det hdet),
        Matrix.rank_diagonal]
      exact Fintype.card_congr <| Equiv.subtypeEquivRight fun i => by
        rw [ne_eq, sub_eq_zero, Complex.ofReal_inj]
    have hdim : Module.finrank ℂ (LinearMap.ker (TC.mulVecLin - (μ j : ℂ) • LinearMap.id)) =
        Fintype.card {i : ι // μ i = μ j} := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (TC - (μ j : ℂ) • 1).mulVecLin
      rw [Matrix.finrank_range_mulVecLin, hrank, Fintype.card_subtype_compl, Module.finrank_pi,
        show (TC - (μ j : ℂ) • 1).mulVecLin = TC.mulVecLin - (μ j : ℂ) • LinearMap.id from
          LinearMap.ext fun u => by simp] at hrn
      exact Nat.add_left_cancel (hrn.trans (Nat.sub_add_cancel (Fintype.card_subtype_le _)).symm)
    have hcard_ge : d ≤ #(Finset.univ.filter (fun i : ι => μ i = μ j)) :=
      Fintype.card_subtype (fun i : ι => μ i = μ j) ▸ hdim ▸
        hmult ℂ (μ j : ℂ) (Complex.ofReal_ne_zero.mpr hμj) fun hbot =>
          ((Fintype.card_pos_iff (α := {i : ι // μ i = μ j})).mpr ⟨⟨j, rfl⟩⟩).ne
            (by rwa [hbot, finrank_bot] at hdim)
    calc (d : ℝ) * μ j ≤ (#(Finset.univ.filter (fun i : ι => μ i = μ j)) : ℝ) * μ j :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_ge) (hTR_psd.eigenvalues_nonneg j)
      _ = ∑ i ∈ Finset.univ.filter (fun i : ι => μ i = μ j), μ i := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).right.symm
      _ ≤ TR.trace := hTR.trace_eq_sum_eigenvalues ▸
          Finset.sum_le_univ_sum_of_nonneg hTR_psd.eigenvalues_nonneg
  let vR : ι → ℝ := fun k => (v k : ℝ)
  let w : ι → ℝ := (star U) *ᵥ vR
  have hquad (f : ι → ℝ) : vR ⬝ᵥ ((U * Matrix.diagonal f * star U) *ᵥ vR) = ∑ i, w i ^ 2 * f i := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial U,
      ← Matrix.star_eq_conjTranspose]
    exact Finset.sum_congr rfl fun i _ => by simp only [w, Matrix.mulVec_diagonal]; ring
  exact (Rat.cast_le (K := ℝ)).mp <| by
    simpa only [TR, vR, dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag, Matrix.map_apply,
      eq_ratCast, Rat.cast_mul, Rat.cast_natCast, Rat.cast_sum] using
      show (d : ℝ) * (vR ⬝ᵥ (TR *ᵥ vR)) ≤ TR.trace * (vR ⬝ᵥ vR) by
        rw [show vR ⬝ᵥ (TR *ᵥ vR) = ∑ i, w i ^ 2 * μ i from hTR_spec.symm ▸ hquad μ,
          show vR ⬝ᵥ vR = ∑ i, w i ^ 2 by
            simpa only [Matrix.diagonal_one, Matrix.mul_one, hU_mul, Matrix.one_mulVec,
              mul_one] using hquad (fun _ => 1), Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => by nlinarith [hμ_le i, sq_nonneg (w i)]

private theorem convGram_eigenspace_sum_zero {G : Type u} [Group G] [Fintype G]
    {K : Type} [Field K] [CharZero K] {f : G → ℚ} (hf : ∑ g : G, f g = 0)
    {μ : K} (hμ : μ ≠ 0) {u : G → K}
    (hu : (((Matrix.of (fun x y : G => f (x * y⁻¹)))ᵀ *
      Matrix.of (fun x y : G => f (x * y⁻¹))).map (algebraMap ℚ K)).mulVec u = μ • u) :
    ∑ x : G, u x = 0 := by
  let ιK := algebraMap ℚ K
  have hμ_sum : μ * ∑ x : G, u x = 0 := by
    calc μ * ∑ x : G, u x = ∑ x : G, (μ • u) x := by rw [Finset.mul_sum]; rfl
      _ = ∑ x : G, ∑ z : G, (∑ y : G, ιK (f (y * x⁻¹)) * ιK (f (y * z⁻¹))) * u z := by
          rw [← hu]; refine Finset.sum_congr rfl fun x _ => ?_
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.mul_apply,
            Matrix.transpose_apply, Matrix.of_apply, map_sum, map_mul, ιK]
      _ = ∑ y : G, (∑ x : G, ιK (f (y * x⁻¹))) * (∑ z : G, ιK (f (y * z⁻¹)) * u z) := by
          have h1 : ∀ x : G, ∑ z : G, (∑ y : G, ιK (f (y * x⁻¹)) * ιK (f (y * z⁻¹))) * u z =
              ∑ y : G, ∑ z : G, ιK (f (y * x⁻¹)) * (ιK (f (y * z⁻¹)) * u z) := fun x => by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          simp_rw [h1]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ = 0 := Finset.sum_eq_zero fun y _ => by
          have hfy : ∑ x : G, ιK (f (y * x⁻¹)) = 0 := by
            rw [← map_sum, Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft y))
              (fun x => f (y * x⁻¹)) f fun _ => rfl, hf, map_zero]
          rw [hfy, zero_mul]
  exact (mul_eq_zero.mp hμ_sum).resolve_left hμ

/-- **Gowers's Convolution `ℓ₂` Operator Inequality (2008)** in pure `ℚ`: for every mean-zero
`f : G → ℚ` and every `v : G → ℚ`,
`d * ∑ x, (∑ y, f (x * y⁻¹) * v y)² ≤ |G| * (∑ g, f g²) * (∑ y, v y²)`. -/
theorem gowers_conv_l2_sq_le {d : ℕ} {G : Type u} [Group G] [Fintype G]
    (hG : IsQuasirandomGroup d G) {f : G → ℚ} (hf : ∑ g : G, f g = 0) (v : G → ℚ) :
    (d : ℚ) * ∑ x : G, (∑ y : G, f (x * y⁻¹) * v y) ^ 2 ≤
      (Fintype.card G : ℚ) * (∑ g : G, f g ^ 2) * (∑ y : G, v y ^ 2) := by
  classical
  let M : Matrix G G ℚ := Matrix.of fun x y => f (x * y⁻¹)
  let T : Matrix G G ℚ := Mᵀ * M
  have hTsym : Tᵀ = T := by simp only [T, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hTform : ∀ u : G → ℚ,
      dotProduct u (T.mulVec u) = ∑ x : G, (∑ y : G, f (x * y⁻¹) * u y) ^ 2 := fun u => by
    rw [show T.mulVec u = Mᵀ.mulVec (M.mulVec u) from (Matrix.mulVec_mulVec u Mᵀ M).symm,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, sq, Matrix.mulVec, M, Matrix.of_apply]
  have hTtrace : T.trace = (Fintype.card G : ℚ) * ∑ g : G, f g ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, T, Matrix.mul_apply, Matrix.transpose_apply, M,
      Matrix.of_apply, ← sq]
    rw [Finset.sum_congr rfl fun y _ => Fintype.sum_equiv (Equiv.mulRight y⁻¹)
      (fun x => f (x * y⁻¹) ^ 2) (fun g => f g ^ 2) fun _ => rfl]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← hTform v, ← hTtrace, show ∑ y : G, v y ^ 2 = dotProduct v v by simp only [dotProduct, sq]]
  refine rayleigh_mul_le_trace_mul_of_eigenspace_finrank_ge hTsym
    (fun u => hTform u ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _) (fun K _ _ _ μ hμ hEμ => ?_) v
  let ιK := algebraMap ℚ K
  let invMap : (G → K) →ₗ[K] (G → K) :=
    { toFun := fun u x => u x⁻¹, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hinv_inj : Function.Injective invMap := fun u₁ u₂ h =>
    funext fun x => by simpa only [invMap, LinearMap.coe_mk, AddHom.coe_mk, inv_inv] using
      (congrFun h x⁻¹)
  let Eμ := LinearMap.ker ((T.map ιK).mulVecLin - μ • LinearMap.id)
  have hW_ne : Eμ.map invMap ≠ ⊥ := by
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hEμ
    intro hbot
    exact hu0 (hinv_inj ((Submodule.mem_bot K).mp (hbot ▸ Submodule.mem_map_of_mem hu)))
  have hW_aug : Eμ.map invMap ≤ groupAugSpace K G := by
    rintro _ ⟨u, hu, rfl⟩
    change ∑ x : G, u x⁻¹ = 0
    have hsum_eq : ∑ x : G, u x⁻¹ = ∑ x : G, u x :=
      Fintype.sum_equiv (Equiv.inv G) _ _ fun _ => rfl
    rw [hsum_eq]
    exact convGram_eigenspace_sum_zero hf hμ (sub_eq_zero.mp (LinearMap.mem_ker.mp hu))
  have hTK_shift : ∀ g x z : G, (T.map ιK) (x * g) (z * g) = (T.map ιK) x z := fun g x z => by
    simp only [Matrix.map_apply, T, Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply,
      map_sum, map_mul]
    refine Fintype.sum_equiv (Equiv.mulRight g⁻¹) _ _ fun y => ?_
    simp only [Equiv.coe_mulRight, mul_inv_rev, ← mul_assoc]
  have hW_inv : ∀ g f', f' ∈ Eμ.map invMap → (fun x => f' (g⁻¹ * x)) ∈ Eμ.map invMap := by
    rintro g _ ⟨u, hu, rfl⟩
    have heig : (T.map ιK).mulVec u = μ • u := sub_eq_zero.mp (LinearMap.mem_ker.mp hu)
    refine ⟨fun x => u (x * g), LinearMap.mem_ker.mpr (sub_eq_zero.mpr (funext fun x => ?_)),
      funext fun x => by change u (x⁻¹ * g) = u (g⁻¹ * x)⁻¹; rw [mul_inv_rev, inv_inv]⟩
    calc ∑ z : G, (T.map ιK) x z * u (z * g)
        = ∑ z : G, (T.map ιK) (x * g) (z * g) * u (z * g) :=
          Finset.sum_congr rfl fun z _ => by rw [hTK_shift]
      _ = (T.map ιK).mulVec u (x * g) := Fintype.sum_equiv (Equiv.mulRight g) _ _ fun _ => rfl
      _ = μ * u (x * g) := congrFun heig (x * g)
  have hdim : Module.finrank K (Eμ.map invMap) = Module.finrank K Eμ := by
    have heq : LinearMap.range (invMap.comp Eμ.subtype) = Eμ.map invMap := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    rw [← heq]
    exact LinearMap.finrank_range_of_inj (hinv_inj.comp Subtype.val_injective)
  exact hdim ▸ hG K (Eμ.map invMap) hW_ne hW_aug hW_inv

/-- **Gowers's Centered Bilinear Mixing Inequality (2008)** in pure `ℚ`. -/
theorem gowers_bilinear_mixing_sq_le {d : ℕ} {G : Type u} [Group G] [Fintype G]
    (hG : IsQuasirandomGroup d G) (f g h : G → ℚ) :
    let μf : ℚ := (∑ x : G, f x) / (Fintype.card G : ℚ)
    let μg : ℚ := (∑ y : G, g y) / (Fintype.card G : ℚ)
    let μh : ℚ := (∑ z : G, h z) / (Fintype.card G : ℚ)
    (d : ℚ) * ((∑ x : G, ∑ y : G, f x * g y * h (x * y)) -
        (Fintype.card G : ℚ) ^ 2 * μf * μg * μh) ^ 2 ≤
      (Fintype.card G : ℚ) * (∑ x : G, (f x - μf) ^ 2) *
        (∑ y : G, (g y - μg) ^ 2) * (∑ z : G, (h z - μh) ^ 2) := by
  intro μf μg μh
  let N : ℚ := (Fintype.card G : ℚ)
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let f₀ : G → ℚ := fun x => f x - μf
  let g₀ : G → ℚ := fun y => g y - μg
  let h₀ : G → ℚ := fun z => h z - μh
  have hf₀ : ∑ x : G, f₀ x = 0 := by
    simp only [f₀, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, μf]
    rw [mul_div_cancel₀ _ hN, sub_self]
  have hg₀ : ∑ y : G, g₀ y = 0 := by
    simp only [g₀, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, μg]
    rw [mul_div_cancel₀ _ hN, sub_self]
  have hh₀ : ∑ z : G, h₀ z = 0 := by
    simp only [h₀, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, μh]
    rw [mul_div_cancel₀ _ hN, sub_self]
  have hh₀_left : ∀ x : G, ∑ y : G, h₀ (x * y) = 0 := fun x =>
    (Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun _ => rfl).trans hh₀
  have hh₀_right : ∀ y : G, ∑ x : G, h₀ (x * y) = 0 := fun y =>
    (Fintype.sum_equiv (Equiv.mulRight y) _ _ fun _ => rfl).trans hh₀
  have hcenter : (∑ x : G, ∑ y : G, f x * g y * h (x * y)) - N ^ 2 * μf * μg * μh =
      ∑ x : G, ∑ y : G, f₀ x * g₀ y * h₀ (x * y) := by
    have hsplit : ∀ x y : G, f x * g y * h (x * y) =
        f₀ x * g₀ y * h₀ (x * y) + f₀ x * g₀ y * μh + f₀ x * μg * h₀ (x * y) +
        μf * g₀ y * h₀ (x * y) + f₀ x * μg * μh + μf * g₀ y * μh +
        μf * μg * h₀ (x * y) + μf * μg * μh := fun x y => by
      simp only [f₀, g₀, h₀]; ring
    simp only [hsplit, Finset.sum_add_distrib]
    have t1 : ∑ x : G, ∑ y : G, f₀ x * g₀ y * μh = 0 := by
      have : ∀ x : G, ∑ y : G, f₀ x * g₀ y * μh = f₀ x * μh * ∑ y : G, g₀ y := fun x => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
      simp only [this, hg₀, mul_zero, Finset.sum_const_zero]
    have t2 : ∑ x : G, ∑ y : G, f₀ x * μg * h₀ (x * y) = 0 := by
      have : ∀ x : G, ∑ y : G, f₀ x * μg * h₀ (x * y) = f₀ x * μg * ∑ y : G, h₀ (x * y) :=
        fun x => (Finset.mul_sum _ _ _).symm
      simp only [this, hh₀_left, mul_zero, Finset.sum_const_zero]
    have t3 : ∑ x : G, ∑ y : G, μf * g₀ y * h₀ (x * y) = 0 := by
      rw [Finset.sum_comm]
      have : ∀ y : G, ∑ x : G, μf * g₀ y * h₀ (x * y) = μf * g₀ y * ∑ x : G, h₀ (x * y) :=
        fun y => (Finset.mul_sum _ _ _).symm
      simp only [this, hh₀_right, mul_zero, Finset.sum_const_zero]
    have t4 : ∑ x : G, ∑ _y : G, f₀ x * μg * μh = 0 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      calc
        ∑ x : G, N * (f₀ x * μg * μh) = (N * μg * μh) * ∑ x : G, f₀ x := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        _ = 0 := by rw [hf₀, mul_zero]
    have t5 : ∑ _x : G, ∑ y : G, μf * g₀ y * μh = 0 := by
      have : ∑ y : G, μf * g₀ y * μh = (μf * μh) * ∑ y : G, g₀ y := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
      simp only [this, hg₀, mul_zero, Finset.sum_const_zero]
    have t6 : ∑ x : G, ∑ y : G, μf * μg * h₀ (x * y) = 0 := by
      have : ∀ x : G, ∑ y : G, μf * μg * h₀ (x * y) = μf * μg * ∑ y : G, h₀ (x * y) :=
        fun x => (Finset.mul_sum _ _ _).symm
      simp only [this, hh₀_left, mul_zero, Finset.sum_const_zero]
    have t7 : ∑ _x : G, ∑ _y : G, μf * μg * μh = N ^ 2 * μf * μg * μh := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    linarith
  have hconv_eq : ∑ x : G, ∑ y : G, f₀ x * g₀ y * h₀ (x * y) =
      ∑ z : G, h₀ z * (∑ y : G, f₀ (z * y⁻¹) * g₀ y) := by
    rw [Finset.sum_comm]
    calc
      ∑ y : G, ∑ x : G, f₀ x * g₀ y * h₀ (x * y)
        = ∑ y : G, ∑ z : G, f₀ (z * y⁻¹) * g₀ y * h₀ z := by
          refine Finset.sum_congr rfl fun y _ =>
            Fintype.sum_equiv (Equiv.mulRight y) _ _ fun x => by
              change f₀ x * g₀ y * h₀ (x * y) = f₀ (x * y * y⁻¹) * g₀ y * h₀ (x * y)
              rw [mul_inv_cancel_right]
      _ = ∑ z : G, ∑ y : G, h₀ z * (f₀ (z * y⁻¹) * g₀ y) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by ring
      _ = ∑ z : G, h₀ z * (∑ y : G, f₀ (z * y⁻¹) * g₀ y) :=
          Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
  rw [hcenter, hconv_eq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ h₀
    (fun z => ∑ y : G, f₀ (z * y⁻¹) * g₀ y)
  have hconv := gowers_conv_l2_sq_le hG hf₀ g₀
  have hh_nonneg : 0 ≤ ∑ z : G, h₀ z ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    (d : ℚ) * (∑ z : G, h₀ z * ∑ y : G, f₀ (z * y⁻¹) * g₀ y) ^ 2
      ≤ (d : ℚ) * ((∑ z : G, h₀ z ^ 2) *
          (∑ z : G, (∑ y : G, f₀ (z * y⁻¹) * g₀ y) ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg d)
    _ = (∑ z : G, h₀ z ^ 2) *
          ((d : ℚ) * ∑ z : G, (∑ y : G, f₀ (z * y⁻¹) * g₀ y) ^ 2) := by ring
    _ ≤ (∑ z : G, h₀ z ^ 2) *
          ((Fintype.card G : ℚ) * (∑ x : G, f₀ x ^ 2) * (∑ y : G, g₀ y ^ 2)) :=
        mul_le_mul_of_nonneg_left hconv hh_nonneg
    _ = (Fintype.card G : ℚ) * (∑ x : G, (f x - μf) ^ 2) *
          (∑ y : G, (g y - μg) ^ 2) * (∑ z : G, (h z - μh) ^ 2) := by ring

/-- **Gowers's Set-Triple Mixing Inequality (2008)** in exact division-free `ℤ`. -/
theorem gowers_triple_mixing_sq_le {d : ℕ} {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (hG : IsQuasirandomGroup d G) (A B C : Finset G) :
    (d : ℤ) * (((Fintype.card G * #{ab ∈ A ×ˢ B | ab.fst * ab.snd ∈ C} : ℕ) : ℤ) -
        (#A * #B * #C : ℤ)) ^ 2 ≤
      ((#A * (Fintype.card G - #A) * #B * (Fintype.card G - #B) *
        #C * (Fintype.card G - #C) : ℕ) : ℤ) := by
  let N : ℚ := (Fintype.card G : ℚ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hN_ne : N ≠ 0 := hN_pos.ne'
  let ind : Finset G → G → ℚ := fun S x => if x ∈ S then 1 else 0
  have hind_sum : ∀ S : Finset G, ∑ x : G, ind S x = (#S : ℚ) := fun S => by
    simp only [ind, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hind_var : ∀ S : Finset G,
      ∑ x : G, (ind S x - (#S : ℚ) / (Fintype.card G : ℚ)) ^ 2 =
        (#S : ℚ) * ((Fintype.card G - #S : ℕ) : ℚ) / N := by
    intro S
    have hle : #S ≤ Fintype.card G := Finset.card_le_univ S
    have hsub : ((Fintype.card G - #S : ℕ) : ℚ) = N - (#S : ℚ) := Nat.cast_sub hle
    have hsq : ∀ x : G, (ind S x - (#S : ℚ) / N) ^ 2 =
        ind S x - 2 * ((#S : ℚ) / N) * ind S x + ((#S : ℚ) / N) ^ 2 := fun x => by
      by_cases hx : x ∈ S <;> simp only [ind, hx, ite_true, ite_false] <;> ring
    change ∑ x : G, (ind S x - (#S : ℚ) / N) ^ 2 = _
    simp only [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hind_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hsub]
    field_simp [hN_ne]
    ring
  have htriple : ∑ x : G, ∑ y : G, ind A x * ind B y * ind C (x * y) =
      (#{ab ∈ A ×ˢ B | ab.fst * ab.snd ∈ C} : ℚ) := by
    have hprod : ∑ ab : G × G, ind A ab.fst * ind B ab.snd * ind C (ab.fst * ab.snd) =
        ∑ x : G, ∑ y : G, ind A x * ind B y * ind C (x * y) := Fintype.sum_prod_type _
    rw [← hprod]
    have hfilt : #{ab ∈ A ×ˢ B | ab.fst * ab.snd ∈ C} =
        #{ab : G × G | ab.fst ∈ A ∧ ab.snd ∈ B ∧ ab.fst * ab.snd ∈ C} := by
      congr 1
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, and_assoc]
    rw [hfilt, ← Finset.sum_boole]
    refine Finset.sum_congr rfl fun ⟨x, y⟩ _ => ?_
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> by_cases hxy : x * y ∈ C <;>
      simp only [ind, hx, hy, hxy, and_self, and_false, false_and, ite_true, ite_false,
        mul_one, mul_zero]
  have hbm := gowers_bilinear_mixing_sq_le hG (ind A) (ind B) (ind C)
  simp only [hind_sum, hind_var, htriple] at hbm
  have hmul := mul_le_mul_of_nonneg_left hbm (sq_nonneg N)
  have hq : (d : ℚ) * ((N * (#{ab ∈ A ×ˢ B | ab.fst * ab.snd ∈ C} : ℚ)) -
      (#A : ℚ) * (#B : ℚ) * (#C : ℚ)) ^ 2 ≤
      (#A : ℚ) * ((Fintype.card G - #A : ℕ) : ℚ) * (#B : ℚ) * ((Fintype.card G - #B : ℕ) : ℚ) *
      (#C : ℚ) * ((Fintype.card G - #C : ℕ) : ℚ) := by
    have hL : N ^ 2 * ((d : ℚ) * ((#{ab ∈ A ×ˢ B | ab.fst * ab.snd ∈ C} : ℚ) -
        N ^ 2 * ((#A : ℚ) / N) * ((#B : ℚ) / N) * ((#C : ℚ) / N)) ^ 2) =
        (d : ℚ) * (N * (#{ab ∈ A ×ˢ B | ab.fst * ab.snd ∈ C} : ℚ) -
          (#A : ℚ) * (#B : ℚ) * (#C : ℚ)) ^ 2 := by
      field_simp [hN_ne]
    have hR : N ^ 2 * (N * ((#A : ℚ) * ((Fintype.card G - #A : ℕ) : ℚ) / N) *
        ((#B : ℚ) * ((Fintype.card G - #B : ℕ) : ℚ) / N) *
        ((#C : ℚ) * ((Fintype.card G - #C : ℕ) : ℚ) / N)) =
        (#A : ℚ) * ((Fintype.card G - #A : ℕ) : ℚ) * (#B : ℚ) * ((Fintype.card G - #B : ℕ) : ℚ) *
        (#C : ℚ) * ((Fintype.card G - #C : ℕ) : ℚ) := by
      field_simp [hN_ne]
    rw [hL, hR] at hmul
    exact hmul
  have hqZ : ((((d : ℤ) * (((Fintype.card G * #{ab ∈ A ×ˢ B | ab.fst * ab.snd ∈ C} : ℕ) : ℤ) -
        (#A * #B * #C : ℤ)) ^ 2) : ℤ) : ℚ) ≤
      ((((#A * (Fintype.card G - #A) * #B * (Fintype.card G - #B) *
        #C * (Fintype.card G - #C) : ℕ) : ℤ)) : ℚ) := by
    push_cast
    exact hq
  exact Int.cast_le.mp hqZ

/-- **Gowers's Disjoint Product-Avoidance Bound (2008):** if `a * b ∉ C` for all `a ∈ A` and
`b ∈ B`, then `d * #A * #B * #C ≤ (|G| - #A) * (|G| - #B) * (|G| - #C)`. -/
theorem gowers_card_mul_le_of_disjoint {d : ℕ} {G : Type u} [Group G] [Fintype G]
    (hG : IsQuasirandomGroup d G) {A B C : Finset G}
    (hdisj : ∀ a ∈ A, ∀ b ∈ B, a * b ∉ C) :
    d * #A * #B * #C ≤ (Fintype.card G - #A) * (Fintype.card G - #B) * (Fintype.card G - #C) := by
  classical
  have hmix := gowers_triple_mixing_sq_le hG A B C
  have hzero : #{ab ∈ A ×ˢ B | ab.fst * ab.snd ∈ C} = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_product] at hab
    exact hdisj a hab.left b hab.right
  rw [hzero, mul_zero, Nat.cast_zero, zero_sub, neg_sq] at hmix
  have hnat : d * (#A * #B * #C) ^ 2 ≤
      #A * (Fintype.card G - #A) * #B * (Fintype.card G - #B) * #C * (Fintype.card G - #C) := by
    exact_mod_cast hmix
  by_cases hp : #A * #B * #C = 0
  · have : d * #A * #B * #C = 0 := by
      calc
        d * #A * #B * #C = d * (#A * #B * #C) := by ring
        _ = 0 := by rw [hp, mul_zero]
    rw [this]
    exact Nat.zero_le _
  · have hpos : 0 < #A * #B * #C := Nat.pos_of_ne_zero hp
    have hrew : (d * #A * #B * #C) * (#A * #B * #C) ≤
        ((Fintype.card G - #A) * (Fintype.card G - #B) * (Fintype.card G - #C)) *
          (#A * #B * #C) := by
      calc
        (d * #A * #B * #C) * (#A * #B * #C) = d * (#A * #B * #C) ^ 2 := by ring
        _ ≤ #A * (Fintype.card G - #A) * #B * (Fintype.card G - #B) * #C *
              (Fintype.card G - #C) := hnat
        _ = ((Fintype.card G - #A) * (Fintype.card G - #B) * (Fintype.card G - #C)) *
              (#A * #B * #C) := by ring
    exact Nat.le_of_mul_le_mul_right hrew hpos

/-- **Gowers's Product-Free Subset Bound (2008):** `d * #A ^ 3 ≤ (|G| - #A) ^ 3`. -/
theorem gowers_productFree_card_le {d : ℕ} {G : Type u} [Group G] [Fintype G]
    (hG : IsQuasirandomGroup d G) {A : Finset G} (hpf : ∀ a ∈ A, ∀ b ∈ A, a * b ∉ A) :
    d * #A ^ 3 ≤ (Fintype.card G - #A) ^ 3 := by
  have h := gowers_card_mul_le_of_disjoint hG hpf
  calc
    d * #A ^ 3 = d * #A * #A * #A := by ring
    _ ≤ (Fintype.card G - #A) * (Fintype.card G - #A) * (Fintype.card G - #A) := h
    _ = (Fintype.card G - #A) ^ 3 := by ring

/-- **Two-set product expansion:**
`d * #A * #B * |G| ≤ (d * #A * #B + (|G| - #A) * (|G| - #B)) * #(A * B)`. -/
theorem gowers_card_mul_ge {d : ℕ} {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (hG : IsQuasirandomGroup d G) (A B : Finset G) :
    d * #A * #B * Fintype.card G ≤
      (d * #A * #B + (Fintype.card G - #A) * (Fintype.card G - #B)) * #(A * B) := by
  let C : Finset G := Finset.univ \ (A * B)
  have hdisj : ∀ a ∈ A, ∀ b ∈ B, a * b ∉ C := by
    intro a ha b hb hc
    exact (Finset.mem_sdiff.mp hc).right (Finset.mul_mem_mul ha hb)
  have hcardC : #C = Fintype.card G - #(A * B) := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hleAB : #(A * B) ≤ Fintype.card G := Finset.card_le_univ (A * B)
  have hsubC : Fintype.card G - (Fintype.card G - #(A * B)) = #(A * B) :=
    Nat.sub_sub_self hleAB
  have h := gowers_card_mul_le_of_disjoint hG hdisj
  rw [hcardC, hsubC] at h
  have hZ : ((d * #A * #B : ℕ) : ℤ) * ((Fintype.card G : ℤ) - (#(A * B) : ℤ)) ≤
      (((Fintype.card G - #A) * (Fintype.card G - #B) : ℕ) : ℤ) * (#(A * B) : ℤ) := by
    rw [← Nat.cast_sub hleAB]
    exact_mod_cast h
  have hZ' : ((d * #A * #B * Fintype.card G : ℕ) : ℤ) ≤
      (((d * #A * #B + (Fintype.card G - #A) * (Fintype.card G - #B)) * #(A * B) : ℕ) : ℤ) := by
    push_cast at hZ ⊢
    linarith
  exact_mod_cast hZ'

/-- **Babai–Nikolov–Pyber / Nikolov–Pyber Centered Triple-Product Theorem (2008/2011):** whenever
`(|G| - #A)(|G| - #B)(|G| - #C) < d * #A * #B * #C`, we have `A * B * C = univ`. -/
theorem nikolov_pyber_mul_triple_eq_univ_centered {d : ℕ} {G : Type u}
    [Group G] [Fintype G] [DecidableEq G] (hG : IsQuasirandomGroup d G) {A B C : Finset G}
    (hcard : (Fintype.card G - #A) * (Fintype.card G - #B) * (Fintype.card G - #C) <
      d * #A * #B * #C) :
    A * B * C = univ := by
  ext z
  simp only [Finset.mem_univ, iff_true]
  by_contra hz
  let C' : Finset G := C.image (fun c => z * c⁻¹)
  have hC'_card : #C' = #C := by
    apply Finset.card_image_of_injective
    intro c₁ c₂ hEq
    exact inv_injective (mul_left_cancel hEq)
  have hdisj : ∀ a ∈ A, ∀ b ∈ B, a * b ∉ C' := by
    intro a ha b hb hc'
    rw [Finset.mem_image] at hc'
    obtain ⟨c, hc, hEq⟩ := hc'
    apply hz
    have hz_eq : a * b * c = z := by
      rw [← hEq, mul_assoc, inv_mul_cancel, mul_one]
    rw [← hz_eq]
    exact Finset.mul_mem_mul (Finset.mul_mem_mul ha hb) hc
  have h := gowers_card_mul_le_of_disjoint hG hdisj
  rw [hC'_card] at h
  omega

/-- **Nikolov–Pyber Triple-Product Theorem (2011):** whenever
`|G| ^ 3 ≤ d * #A * #B * #C`, we have `A * B * C = univ`. -/
theorem nikolov_pyber_mul_triple_eq_univ {d : ℕ} {G : Type u}
    [Group G] [Fintype G] [DecidableEq G] (hG : IsQuasirandomGroup d G)
    {A B C : Finset G} (hcard : Fintype.card G ^ 3 ≤ d * #A * #B * #C) :
    A * B * C = univ := by
  have hG_pos : 0 < Fintype.card G := Fintype.card_pos
  have hprod_pos : 0 < d * #A * #B * #C := lt_of_lt_of_le (pow_pos hG_pos 3) hcard
  have hA_pos : 0 < #A := by
    by_contra h0
    have : #A = 0 := by omega
    rw [this, mul_zero, zero_mul, zero_mul] at hprod_pos
    omega
  have hB_pos : 0 < #B := by
    by_contra h0
    have : #B = 0 := by omega
    rw [this, mul_zero, zero_mul] at hprod_pos
    omega
  have hC_pos : 0 < #C := by
    by_contra h0
    have : #C = 0 := by omega
    rw [this, mul_zero] at hprod_pos
    omega
  have hltA : Fintype.card G - #A < Fintype.card G := Nat.sub_lt hG_pos hA_pos
  have hltB : Fintype.card G - #B < Fintype.card G := Nat.sub_lt hG_pos hB_pos
  have hltC : Fintype.card G - #C < Fintype.card G := Nat.sub_lt hG_pos hC_pos
  have hstrict : (Fintype.card G - #A) * (Fintype.card G - #B) * (Fintype.card G - #C) <
      Fintype.card G ^ 3 := by
    calc
      (Fintype.card G - #A) * (Fintype.card G - #B) * (Fintype.card G - #C)
        ≤ (Fintype.card G - #A) * Fintype.card G * Fintype.card G :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_of_lt hltB)) (le_of_lt hltC)
      _ < Fintype.card G * Fintype.card G * Fintype.card G := by
          have hsq : 0 < Fintype.card G * Fintype.card G := mul_pos hG_pos hG_pos
          have h1 : (Fintype.card G - #A) * (Fintype.card G * Fintype.card G) <
              Fintype.card G * (Fintype.card G * Fintype.card G) :=
            Nat.mul_lt_mul_of_pos_right hltA hsq
          linarith
      _ = Fintype.card G ^ 3 := by ring
  exact nikolov_pyber_mul_triple_eq_univ_centered hG (lt_of_lt_of_le hstrict hcard)

/-- **Bipartite Cayley Zarankiewicz & Bipartite-Ramsey Bound:** in the bipartite Cayley graph
`(x, z) ↦ x⁻¹ * z ∈ S`, no `A ×ˢ C` is completely empty if `(|G|-#A)(|G|-#S)(|G|-#C) < d #A #S #C`,
and none is completely full if `(|G|-#A) #S (|G|-#C) < d #A (|G|-#S) #C`. -/
theorem gowers_cayley_biclique_free {d : ℕ} {G : Type u} [Group G] [Fintype G]
    (hG : IsQuasirandomGroup d G) (S A C : Finset G) :
    ((Fintype.card G - #A) * (Fintype.card G - #S) * (Fintype.card G - #C) < d * #A * #S * #C →
      ∃ a ∈ A, ∃ c ∈ C, a⁻¹ * c ∈ S) ∧
    ((Fintype.card G - #A) * #S * (Fintype.card G - #C) < d * #A * (Fintype.card G - #S) * #C →
      ∃ a ∈ A, ∃ c ∈ C, a⁻¹ * c ∉ S) := by
  classical
  constructor
  · intro hlt
    by_contra hno
    push Not at hno
    have hdisj : ∀ a ∈ A, ∀ s ∈ S, a * s ∉ C := by
      intro a ha s hs hmem
      exact hno a ha (a * s) hmem (by rw [inv_mul_cancel_left]; exact hs)
    have h := gowers_card_mul_le_of_disjoint hG hdisj
    omega
  · intro hlt
    by_contra hno
    push Not at hno
    let Sc : Finset G := Finset.univ \ S
    have hcardSc : #Sc = Fintype.card G - #S := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hsubSc : Fintype.card G - (Fintype.card G - #S) = #S :=
      Nat.sub_sub_self (Finset.card_le_univ S)
    have hdisj : ∀ a ∈ A, ∀ s ∈ Sc, a * s ∉ C := by
      intro a ha s hs hmem
      have hs_not : s ∉ S := (Finset.mem_sdiff.mp hs).right
      have hs_in : a⁻¹ * (a * s) ∈ S := hno a ha (a * s) hmem
      rw [inv_mul_cancel_left] at hs_in
      exact hs_not hs_in
    have h := gowers_card_mul_le_of_disjoint hG hdisj
    rw [hcardSc, hsubSc] at h
    omega

/-! ### Part 3. Frobenius's (1896/1901) Universal `SL₂(F)` & Alternating `Aₙ` Quasirandomness -/

private theorem mat2_ext {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  match i, j with
  | 0, 0 => exact h00
  | 0, 1 => exact h01
  | 1, 0 => exact h10
  | 1, 1 => exact h11

private theorem vec2_ext {R : Type*} {u v : Fin 2 → R}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  match i with
  | 0 => exact h0
  | 1 => exact h1

/-- Exact cardinality of `SL₂(F)` over any finite field `F`: `|SL₂(F)| = q (q² - 1)`. -/
theorem card_sl2_fin_two (F : Type u) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card (Matrix.SpecialLinearGroup (Fin 2) F) =
      Fintype.card F * (Fintype.card F ^ 2 - 1) := by
  have hmul := Matrix.card_SL_mul_card_units (n := Fin 2) (R := F)
  rw [Matrix.card_GL_field, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_units, Fin.prod_univ_two] at hmul
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one] at hmul
  have hpos : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hq2 : Fintype.card F ^ 2 - Fintype.card F = Fintype.card F * (Fintype.card F - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, sq]
  rw [hq2, ← mul_assoc, mul_comm (Fintype.card F ^ 2 - 1) (Fintype.card F)] at hmul
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

/-- Frobenius's exact minimal nontrivial representation dimension of `SL₂(F)`: `q - 1` in
characteristic `2` and `(q - 1) / 2` in odd characteristic. -/
@[expose] def frobeniusSL2Bound (charF q : ℕ) : ℕ :=
  if charF = 2 then q - 1 else (q - 1) / 2

private def sl2U {F : Type u} [Field F] (b : F) : Matrix.SpecialLinearGroup (Fin 2) F :=
  ⟨!![1, b; 0, 1], by
    rw [Matrix.det_fin_two]
    change (1 : F) * 1 - b * 0 = 1
    ring⟩

private def sl2T {F : Type u} [Field F] (a : Fˣ) : Matrix.SpecialLinearGroup (Fin 2) F :=
  ⟨!![(a : F), 0; 0, (a⁻¹ : F)], by
    rw [Matrix.det_fin_two]
    change (a : F) * (a : F)⁻¹ - 0 * 0 = 1
    rw [mul_zero, sub_zero]
    exact mul_inv_cancel₀ a.ne_zero⟩

private theorem sl2U_val {F : Type u} [Field F] (b : F) : (sl2U b).val = !![1, b; 0, 1] := rfl
private theorem sl2T_val {F : Type u} [Field F] (a : Fˣ) :
    (sl2T a).val = !![(a : F), 0; 0, (a⁻¹ : F)] := rfl

private theorem sl2U_zero {F : Type u} [Field F] : sl2U (0 : F) = 1 := by
  apply Subtype.ext
  apply mat2_ext <;> rfl

private theorem sl2U_add {F : Type u} [Field F] (b₁ b₂ : F) :
    sl2U (b₁ + b₂) = sl2U b₁ * sl2U b₂ := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, sl2U_val, sl2U_val, sl2U_val]
  apply mat2_ext <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    ring

private theorem sl2T_conj_sl2U {F : Type u} [Field F] (a : Fˣ) (b : F) :
    (sl2T a)⁻¹ * sl2U b * sl2T a = sl2U ((a⁻¹ : F) ^ 2 * b) := by
  have hmul : sl2U b * sl2T a = sl2T a * sl2U ((a⁻¹ : F) ^ 2 * b) := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, sl2U_val, sl2U_val,
      sl2T_val]
    have hinv : (a : F) * (a : F)⁻¹ = 1 := mul_inv_cancel₀ a.ne_zero
    apply mat2_ext <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · ring
    · linear_combination -(a : F)⁻¹ * b * hinv
    · ring
    · ring
  rw [mul_assoc, hmul, inv_mul_cancel_left]

private theorem sl2_eq_trivial_of_sl2U_trivial {F : Type u} [Field F]
    {K : Type} [Field K] {V : Type u} [AddCommGroup V] [Module K V]
    (ρ : Matrix.SpecialLinearGroup (Fin 2) F →* (V →ₗ[K] V))
    (hU : ∀ b : F, ρ (sl2U b) = LinearMap.id) :
    ∀ g : Matrix.SpecialLinearGroup (Fin 2) F, ρ g = LinearMap.id := by
  have hU_eq : ∀ b : F, Matrix.SpecialLinearGroup.transvection zero_ne_one b = sl2U b := fun b =>
    Subtype.ext <| mat2_ext
      (by simp [Matrix.SpecialLinearGroup.transvection_coe, sl2U_val])
      (by simp [Matrix.SpecialLinearGroup.transvection_coe, sl2U_val])
      (by simp [Matrix.SpecialLinearGroup.transvection_coe, sl2U_val])
      (by simp [Matrix.SpecialLinearGroup.transvection_coe, sl2U_val])
  let w : Matrix.SpecialLinearGroup (Fin 2) F := ⟨!![0, (1 : F); -1, 0], by
    rw [Matrix.det_fin_two]; change (0 : F) * 0 - 1 * (-1) = 1; ring⟩
  have hL_conj : ∀ c : F, Matrix.SpecialLinearGroup.transvection one_ne_zero c =
      w * sl2U (-c) * w⁻¹ := fun c => eq_mul_inv_of_mul_eq <| Subtype.ext <| by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.transvection_coe, sl2U_val]
    apply mat2_ext <;>
      simp [w, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single]
  intro g
  refine Matrix.SL2.transvection_induction (fun x => ρ x = LinearMap.id) (fun i j hij c => ?_)
    (fun A B hA hB => by rw [map_mul, hA, hB]; rfl) g
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · rw [hU_eq c, hU c]
  · rw [hL_conj c, map_mul, map_mul, hU (-c)]
    change ρ w * 1 * ρ w⁻¹ = 1
    rw [mul_one, ← map_mul, mul_inv_cancel, map_one]
  · exact absurd rfl hij

/-- Nonzero joint eigenvectors for pairwise distinct characters of a family of endomorphisms are
linearly independent over `K`. -/
private theorem linearIndependent_of_joint_eigenvectors {K : Type} [Field K]
    {V : Type u} [AddCommGroup V] [Module K V] {α : Type*} {I : Type*}
    (T : α → (V →ₗ[K] V)) (χ : I → α → K) (v : I → V)
    (hv_ne : ∀ i : I, v i ≠ 0)
    (hv_eig : ∀ (i : I) (a : α), T a (v i) = χ i a • v i)
    (hχ_inj : Function.Injective χ) :
    LinearIndependent K v := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => intro _ _ _ hi; exact absurd hi (Finset.notMem_empty _)
  | @insert i₀ s hi₀ ih =>
    intro c hc
    have hc_all_s : ∀ j ∈ s, c j = 0 := by
      intro j hj
      have hij' : i₀ ≠ j := fun h => hi₀ (h ▸ hj)
      have hex_a' : ∃ a' : α, χ i₀ a' ≠ χ j a' := by
        by_contra hall
        push Not at hall
        exact hij' (hχ_inj (funext hall))
      obtain ⟨a', ha'⟩ := hex_a'
      have hcomb' : ∑ k ∈ s, (c k * (χ k a' - χ i₀ a')) • v k = 0 := by
        have hT := congrArg (T a') hc
        rw [map_sum, map_zero, Finset.sum_insert hi₀, map_smul, hv_eig i₀ a'] at hT
        have hscaled := congrArg (fun x => χ i₀ a' • x) hc
        rw [smul_zero, Finset.smul_sum, Finset.sum_insert hi₀] at hscaled
        have hdiff : (c i₀ • (χ i₀ a' • v i₀) + ∑ x ∈ s, T a' (c x • v x)) -
            (χ i₀ a' • (c i₀ • v i₀) + ∑ x ∈ s, χ i₀ a' • (c x • v x)) = 0 := by
          rw [hT, hscaled, sub_self]
        have hcancel : c i₀ • (χ i₀ a' • v i₀) = χ i₀ a' • (c i₀ • v i₀) := by
          rw [smul_smul, smul_smul, mul_comm]
        rw [hcancel, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib] at hdiff
        rw [← hdiff]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, hv_eig k a', smul_smul, smul_smul, ← sub_smul]
        congr 1
        ring
      exact (mul_eq_zero.mp (ih _ hcomb' j hj)).resolve_right (sub_ne_zero.mpr ha'.symm)
    have hci₀ : c i₀ = 0 := by
      rw [Finset.sum_insert hi₀, Finset.sum_eq_zero (fun j hj => by rw [hc_all_s j hj, zero_smul]),
        add_zero] at hc
      exact (smul_eq_zero.mp hc).resolve_right (hv_ne i₀)
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hci₀
    · exact hc_all_s i his

/-- Core Frobenius unipotent-Fourier orbit lower bound for `SL₂(F)`: every nontrivial finite-dim
representation over an algebraically closed char-0 field has dimension at least the number of
nonzero squares `#{a ^ 2 | a : Fˣ}`. -/
private theorem card_squares_le_finrank_of_sl2_rep (F : Type u)
    [Field F] [Fintype F] [DecidableEq F]
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {V : Type u} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (ρ : Matrix.SpecialLinearGroup (Fin 2) F →* (V →ₗ[K] V))
    (hnt : ∃ g : Matrix.SpecialLinearGroup (Fin 2) F, ρ g ≠ LinearMap.id) :
    #(Finset.univ.image (fun a : Fˣ => a ^ 2)) ≤ Module.finrank K V := by
  classical
  have hU_nt : ∃ b₀ : F, ρ (sl2U b₀) ≠ LinearMap.id := by
    by_contra hall
    push Not at hall
    obtain ⟨g, hg⟩ := hnt
    exact hg (sl2_eq_trivial_of_sl2U_trivial ρ hall g)
  let p := ringChar F
  have hp_prime : p.Prime := CharP.prime_ringChar F
  have : Fact p.Prime := ⟨hp_prime⟩
  have : CharP F p := ringChar.charP F
  let _ : Algebra (ZMod p) F := (ZMod.castHom (dvd_refl p) F).toAlgebra
  let e := Module.finBasis (ZMod p) F
  let k := Module.finrank (ZMod p) F
  have hcardF_eq : Fintype.card F = p ^ k := by
    have h1 := Fintype.card_congr e.equivFun.toEquiv
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at h1
    exact h1
  obtain ⟨ζu, hζu_pow, hζu_ne1, hζu_sum⟩ :=
    exists_nontrivial_root_of_unity (K := K) hp_prime.two_le
  let ζ : K := (ζu : K)
  have hζ_pow : ζ ^ p = 1 := by
    simpa only [ζ, ← Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hζu_pow
  have hζ_ne1 : ζ ≠ 1 := fun h => hζu_ne1 (Units.ext h)
  have hζ_add : ∀ x y : ZMod p, ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := by
    intro x y
    rw [ZMod.val_add]
    have hdiv := (Nat.mod_add_div (x.val + y.val) p).symm
    calc
      ζ ^ ((x.val + y.val) % p)
        = ζ ^ ((x.val + y.val) % p) * (ζ ^ p) ^ ((x.val + y.val) / p) := by
          rw [hζ_pow, one_pow, mul_one]
      _ = ζ ^ ((x.val + y.val) % p + p * ((x.val + y.val) / p)) := by
          rw [← pow_mul, ← pow_add]
      _ = ζ ^ (x.val + y.val) := by rw [← hdiv]
      _ = ζ ^ x.val * ζ ^ y.val := pow_add ζ x.val y.val
  have hζ_sum_zmod : ∀ c : ZMod p,
      ∑ x : ZMod p, ζ ^ (x * c).val = if c = 0 then (p : K) else 0 := by
    intro c
    by_cases hc : c = 0
    · subst hc
      simp only [mul_zero, ZMod.val_zero, pow_zero, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul, mul_one, ite_true]
    · simp only [hc, ite_false]
      have hbij : ∑ x : ZMod p, ζ ^ (x * c).val = ∑ y : ZMod p, ζ ^ y.val :=
        Fintype.sum_equiv (Equiv.mulRight₀ c hc) _ _ fun _ => rfl
      rw [hbij]
      have hrange : ∑ y : ZMod p, ζ ^ y.val = ∑ i ∈ Finset.range p, ζ ^ i := by
        refine Finset.sum_bij (fun (y : ZMod p) _ => y.val) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro y _
          exact Finset.mem_range.mpr (ZMod.val_lt y)
        · intro y₁ _ y₂ _ hEq
          exact ZMod.val_injective p hEq
        · intro i hi
          refine ⟨(i : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)⟩
      rw [hrange]
      exact hζu_sum
  -- Additive characters χ a : F → K for a : Fin k → ZMod p
  let χ : (Fin k → ZMod p) → F → K := fun a b =>
    ζ ^ (∑ i : Fin k, a i * e.equivFun b i).val
  have hχ_prod : ∀ a b, χ a b = ∏ i : Fin k, ζ ^ (a i * e.equivFun b i).val := by
    intro a b
    dsimp only [χ]
    induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, ZMod.val_zero, pow_zero, Finset.prod_empty]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, hζ_add, Finset.prod_insert hi, ih]
  have hχ_add : ∀ a b₁ b₂, χ a (b₁ + b₂) = χ a b₁ * χ a b₂ := by
    intro a b₁ b₂
    simp only [χ, map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, hζ_add]
  have hχ_zero_arg : ∀ a, χ a 0 = 1 := fun a => by
    simp only [χ, map_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, ZMod.val_zero, pow_zero]
  have hχ_zero_idx : ∀ b, χ 0 b = 1 := fun b => by
    simp only [χ, Pi.zero_apply, zero_mul, Finset.sum_const_zero, ZMod.val_zero, pow_zero]
  have hχ_neg : ∀ a b, χ a (-b) * χ a b = 1 := fun a b => by
    rw [← hχ_add, neg_add_cancel, hχ_zero_arg]
  have hχ_orth : ∀ b : F,
      ∑ a : Fin k → ZMod p, χ a b = if b = 0 then (Fintype.card F : K) else 0 := by
    intro b
    have hprod_sum : ∑ a : Fin k → ZMod p, χ a b =
        ∏ i : Fin k, ∑ c : ZMod p, ζ ^ (c * e.equivFun b i).val := by
      calc
        ∑ a : Fin k → ZMod p, χ a b
          = ∑ a : Fin k → ZMod p, ∏ i : Fin k, ζ ^ (a i * e.equivFun b i).val :=
            Finset.sum_congr rfl fun a _ => hχ_prod a b
        _ = ∏ i : Fin k, ∑ c : ZMod p, ζ ^ (c * e.equivFun b i).val :=
            (Fintype.prod_sum fun i c => ζ ^ (c * e.equivFun b i).val).symm
    rw [hprod_sum]
    by_cases hb : b = 0
    · subst hb
      simp only [map_zero, Pi.zero_apply, hζ_sum_zmod, ite_true, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, hcardF_eq, Nat.cast_pow]
    · simp only [hb, ite_false]
      have hex_i : ∃ i : Fin k, e.equivFun b i ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hb
        apply e.equivFun.injective
        ext i
        simpa only [map_zero, Pi.zero_apply] using hall i
      obtain ⟨i₀, hi₀⟩ := hex_i
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [hζ_sum_zmod]
      simp only [hi₀, ite_false]
  -- Fourier projectors P a : V →ₗ[K] V
  have hcardF_K : (Fintype.card F : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let P : (Fin k → ZMod p) → (V →ₗ[K] V) := fun a =>
    ((Fintype.card F : K)⁻¹) • ∑ b : F, χ a (-b) • ρ (sl2U b)
  have hP_sum : ∑ a : Fin k → ZMod p, P a = LinearMap.id := by
    ext v
    simp only [P, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [← Finset.smul_sum, Finset.sum_comm]
    have hinner : ∀ b : F, ∑ a : Fin k → ZMod p, χ a (-b) • ρ (sl2U b) v =
        (∑ a : Fin k → ZMod p, χ a (-b)) • ρ (sl2U b) v := fun b =>
      Finset.sum_smul.symm
    simp only [hinner, hχ_orth]
    rw [Finset.sum_eq_single (0 : F)]
    · simp only [neg_zero, ite_true, sl2U_zero, map_one, one_apply_eq_self, smul_smul,
        inv_mul_cancel₀ hcardF_K, one_smul]
    · intro b _ hb
      have hnb : -b ≠ 0 := neg_ne_zero.mpr hb
      simp only [hnb, ite_false, zero_smul]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  have hP_eig : ∀ (a : Fin k → ZMod p) (c : F) (v : V),
      ρ (sl2U c) (P a v) = χ a c • P a v := by
    intro a c v
    simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    rw [smul_comm]
    congr 1
    calc
      ∑ b : F, χ a (-b) • ρ (sl2U c) (ρ (sl2U b) v)
        = ∑ b : F, χ a (-b) • ρ (sl2U (c + b)) v := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [sl2U_add, map_mul, mul_apply_eq_comp]
      _ = ∑ d : F, χ a (-(d - c)) • ρ (sl2U d) v :=
          Fintype.sum_equiv (Equiv.addLeft c) _ _ fun b => by
            change χ a (-b) • ρ (sl2U (c + b)) v = χ a (-((c + b) - c)) • ρ (sl2U (c + b)) v
            rw [add_sub_cancel_left]
      _ = ∑ d : F, χ a c • (χ a (-d) • ρ (sl2U d) v) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [smul_smul]
          congr 1
          have hsub : -(d - c) = c + -d := by abel
          rw [hsub, hχ_add]
      _ = χ a c • ∑ d : F, χ a (-d) • ρ (sl2U d) v := Finset.smul_sum.symm
  -- Find a₀ ≠ 0 and v₀ ≠ 0 with P a₀ v₀ ≠ 0
  have hex_a₀ : ∃ (a₀ : Fin k → ZMod p) (v : V), a₀ ≠ 0 ∧ P a₀ v ≠ 0 := by
    by_contra hall
    push Not at hall
    have hP0_id : P 0 = LinearMap.id := by
      rw [← hP_sum, Finset.sum_eq_single (0 : Fin k → ZMod p)]
      · intro a _ ha
        ext v
        exact hall a v ha
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    obtain ⟨b₀, hb₀⟩ := hU_nt
    apply hb₀
    ext v
    have h1 := hP_eig 0 b₀ v
    rw [hP0_id, LinearMap.id_apply, hχ_zero_idx, one_smul] at h1
    exact h1
  obtain ⟨a₀, v_raw, ha₀_ne, hv₀_ne⟩ := hex_a₀
  let v₀ : V := P a₀ v_raw
  have hv₀_eig : ∀ b : F, ρ (sl2U b) v₀ = χ a₀ b • v₀ := fun b => hP_eig a₀ b v_raw
  have hex_b₁ : ∃ b₁ : F, χ a₀ b₁ ≠ 1 := by
    have hex_i : ∃ i : Fin k, a₀ i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact ha₀_ne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex_i
    refine ⟨e i₀, ?_⟩
    have hsum : ∑ i : Fin k, a₀ i * e.equivFun (e i₀) i = a₀ i₀ := by
      rw [Finset.sum_eq_single i₀]
      · have h1 : e.equivFun (e i₀) i₀ = 1 := by
          change e.repr (e i₀) i₀ = 1
          rw [Module.Basis.repr_self, Finsupp.single_eq_same]
        rw [h1, mul_one]
      · intro i _ hi
        have h0 : e.equivFun (e i₀) i = 0 := by
          change e.repr (e i₀) i = 0
          rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne hi]
        rw [h0, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    change ζ ^ (∑ i : Fin k, a₀ i * e.equivFun (e i₀) i).val ≠ 1
    rw [hsum]
    intro hpow1
    have hord : orderOf ζ = p := by
      have hdvd : orderOf ζ ∣ p := orderOf_dvd_of_pow_eq_one hζ_pow
      rcases hp_prime.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
      · exact absurd (orderOf_eq_one_iff.mp h1) hζ_ne1
      · exact hp_eq
    have hdvd_val : p ∣ (a₀ i₀).val := by
      have h1 : orderOf ζ ∣ (a₀ i₀).val := orderOf_dvd_of_pow_eq_one hpow1
      rwa [hord] at h1
    have hlt : (a₀ i₀).val < p := ZMod.val_lt (a₀ i₀)
    have hpos : 0 < (a₀ i₀).val := Nat.pos_of_ne_zero (fun h0 => hi₀ ((ZMod.val_eq_zero _).mp h0))
    exact not_le_of_gt hlt (Nat.le_of_dvd hpos hdvd_val)
  obtain ⟨b₁, hb₁⟩ := hex_b₁
  -- Orbit of joint eigenvectors indexed by squares S = image (a ↦ a²)
  let S : Finset Fˣ := Finset.univ.image (fun a : Fˣ => a ^ 2)
  let pick : S → Fˣ := fun t => Classical.choose (Finset.mem_image.mp t.property)
  have hpick_sq : ∀ t : S, (pick t) ^ 2 = t.val := fun t =>
    (Classical.choose_spec (Finset.mem_image.mp t.property)).right
  let vec : S → V := fun t => ρ (sl2T (pick t)) v₀
  let ψ : S → F → K := fun t b => χ a₀ (((pick t)⁻¹ : F) ^ 2 * b)
  have hvec_ne : ∀ t : S, vec t ≠ 0 := by
    intro t h0
    apply hv₀_ne
    have h1 := congrArg (ρ (sl2T (pick t))⁻¹) h0
    rw [map_zero] at h1
    have h2 : ρ (sl2T (pick t))⁻¹ (ρ (sl2T (pick t)) v₀) = v₀ := by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
    exact h2.symm.trans h1
  have hvec_eig : ∀ (t : S) (b : F), ρ (sl2U b) (vec t) = ψ t b • vec t := by
    intro t b
    dsimp only [vec, ψ]
    have hconj : sl2U b * sl2T (pick t) = sl2T (pick t) * sl2U (((pick t)⁻¹ : F) ^ 2 * b) := by
      rw [← sl2T_conj_sl2U (pick t) b, ← mul_assoc, mul_inv_cancel_left]
    calc
      ρ (sl2U b) (ρ (sl2T (pick t)) v₀)
        = ρ (sl2U b * sl2T (pick t)) v₀ := by rw [map_mul, mul_apply_eq_comp]
      _ = ρ (sl2T (pick t) * sl2U (((pick t)⁻¹ : F) ^ 2 * b)) v₀ := by rw [hconj]
      _ = ρ (sl2T (pick t)) (ρ (sl2U (((pick t)⁻¹ : F) ^ 2 * b)) v₀) := by
          rw [map_mul, mul_apply_eq_comp]
      _ = ρ (sl2T (pick t)) (χ a₀ (((pick t)⁻¹ : F) ^ 2 * b) • v₀) := by rw [hv₀_eig]
      _ = χ a₀ (((pick t)⁻¹ : F) ^ 2 * b) • ρ (sl2T (pick t)) v₀ := map_smul _ _ _
  have hψ_inj : Function.Injective ψ := by
    intro t₁ t₂ hEq
    apply Subtype.ext
    rw [← hpick_sq t₁, ← hpick_sq t₂]
    by_contra hne
    let c : F := ((pick t₁)⁻¹ : F) ^ 2 - ((pick t₂)⁻¹ : F) ^ 2
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hne
      have hinv : ((pick t₁)⁻¹ : F) ^ 2 = ((pick t₂)⁻¹ : F) ^ 2 := sub_eq_zero.mp hc0
      have hsq : ((pick t₁ ^ 2 : Fˣ) : F) = ((pick t₂ ^ 2 : Fˣ) : F) := by
        have h1 : (((pick t₁ ^ 2)⁻¹ : Fˣ) : F) = (((pick t₂ ^ 2)⁻¹ : Fˣ) : F) := by
          simpa only [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, inv_pow] using hinv
        have h2 : (pick t₁ ^ 2)⁻¹ = (pick t₂ ^ 2)⁻¹ := Units.ext h1
        exact congrArg Units.val (inv_injective h2)
      exact Units.ext hsq
    have hval := congrFun hEq (c⁻¹ * b₁)
    dsimp only [ψ] at hval
    have hmul1 : χ a₀ (((pick t₁)⁻¹ : F) ^ 2 * (c⁻¹ * b₁)) *
        χ a₀ (-(((pick t₂)⁻¹ : F) ^ 2 * (c⁻¹ * b₁))) = 1 := by
      rw [hval, mul_comm, hχ_neg]
    rw [← hχ_add] at hmul1
    have harg : ((pick t₁)⁻¹ : F) ^ 2 * (c⁻¹ * b₁) +
        -(((pick t₂)⁻¹ : F) ^ 2 * (c⁻¹ * b₁)) = b₁ := by
      calc
        ((pick t₁)⁻¹ : F) ^ 2 * (c⁻¹ * b₁) + -(((pick t₂)⁻¹ : F) ^ 2 * (c⁻¹ * b₁))
          = (c * c⁻¹) * b₁ := by dsimp only [c]; ring
        _ = b₁ := by rw [mul_inv_cancel₀ hc_ne, one_mul]
    rw [harg] at hmul1
    exact hb₁ hmul1
  have hli := linearIndependent_of_joint_eigenvectors (fun b => ρ (sl2U b)) ψ vec hvec_ne hvec_eig
    hψ_inj
  have hle := hli.fintype_card_le_finrank
  simpa only [Fintype.card_coe] using hle

/-- **Frobenius's Theorem for Odd-Characteristic `SL₂(F)` (1896):** `SL₂(F)` is `((|F| - 1) / 2)`-
quasirandom for every finite field `F` with `ringChar F ≠ 2`. -/
theorem isQuasirandomGroup_sl2_odd (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) :
    IsQuasirandomGroup ((Fintype.card F - 1) / 2) (Matrix.SpecialLinearGroup (Fin 2) F) := by
  rw [isQuasirandomGroup_iff_forall_nontrivial_rep]
  intro K _ _ _ V _ _ _ ρ hnt
  have hbound := card_squares_le_finrank_of_sl2_rep F ρ hnt
  let S : Finset Fˣ := Finset.univ.image (fun a : Fˣ => a ^ 2)
  have htwo_ne : (2 : F) ≠ 0 := by
    intro h2
    have hdvd : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by simpa only [Nat.cast_ofNat] using h2)
    have hp_prime : (ringChar F).Prime := CharP.prime_ringChar F
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
    · exact hp_prime.ne_one h1
    · exact hchar h2'
  have hneg_ne : ∀ a : Fˣ, a ≠ -a := by
    intro a hEq
    have hval : (a : F) = -(a : F) := congrArg Units.val hEq
    have h2a : (2 : F) * (a : F) = 0 := by
      calc
        (2 : F) * (a : F) = (a : F) + (a : F) := two_mul (a : F)
        _ = (a : F) + -(a : F) := by conv_rhs => rw [← hval]
        _ = 0 := add_neg_cancel _
    exact (mul_eq_zero.mp h2a).elim htwo_ne a.ne_zero
  have hfib : ∀ t ∈ S, #{a : Fˣ | a ^ 2 = t} = 2 := by
    intro t ht
    obtain ⟨a₀, _, rfl⟩ := Finset.mem_image.mp ht
    have hset : Finset.univ.filter (fun a : Fˣ => a ^ 2 = a₀ ^ 2) = {a₀, -a₀} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hsq
        have hval : ((a : F) - (a₀ : F)) * ((a : F) + (a₀ : F)) = 0 := by
          have h1 : (a : F) ^ 2 = (a₀ : F) ^ 2 := by
            simpa only [Units.val_pow_eq_pow_val] using congrArg Units.val hsq
          linear_combination h1
        rcases mul_eq_zero.mp hval with hsub | hadd
        · exact Or.inl (Units.ext (sub_eq_zero.mp hsub))
        · exact Or.inr (Units.ext (eq_neg_of_add_eq_zero_left hadd))
      · rintro (rfl | rfl)
        · rfl
        · rw [neg_sq]
    rw [hset, Finset.card_pair (hneg_ne a₀)]
  have hsum_card : Fintype.card Fˣ = 2 * #S := by
    have hfw := Finset.card_eq_sum_card_fiberwise (f := fun a : Fˣ => a ^ 2)
      (s := Finset.univ) (t := S) (fun a _ => Finset.mem_image_of_mem _ (Finset.mem_univ a))
    rw [Finset.card_univ] at hfw
    rw [hfw, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard_units : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
  have hS_eq : #S = (Fintype.card F - 1) / 2 := by omega
  rw [← hS_eq]
  exact hbound

/-- **Frobenius's Theorem for Characteristic-`2` `SL₂(F)` (1896):** `SL₂(F)` is `(|F| - 1)`-
quasirandom for every finite field `F` with `ringChar F = 2`. -/
theorem isQuasirandomGroup_sl2_charTwo (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F = 2) :
    IsQuasirandomGroup (Fintype.card F - 1) (Matrix.SpecialLinearGroup (Fin 2) F) := by
  rw [isQuasirandomGroup_iff_forall_nontrivial_rep]
  intro K _ _ _ V _ _ _ ρ hnt
  have hbound := card_squares_le_finrank_of_sl2_rep F ρ hnt
  have htwo_zero : (2 : F) = 0 := by
    have h2 : ((2 : ℕ) : F) = 0 := (ringChar.spec F 2).mpr (by rw [hchar])
    simpa only [Nat.cast_ofNat] using h2
  have hsq_inj : Function.Injective (fun a : Fˣ => a ^ 2) := by
    intro a₁ a₂ hEq
    have hval : (a₁ : F) ^ 2 = (a₂ : F) ^ 2 := by
      simpa only [Units.val_pow_eq_pow_val] using congrArg Units.val hEq
    have hdiff_sq : ((a₁ : F) - (a₂ : F)) ^ 2 = 0 := by
      calc
        ((a₁ : F) - (a₂ : F)) ^ 2
          = (a₁ : F) ^ 2 - (2 : F) * (a₁ : F) * (a₂ : F) + (a₂ : F) ^ 2 := by ring
        _ = (a₁ : F) ^ 2 + (a₁ : F) ^ 2 := by rw [htwo_zero, zero_mul, zero_mul, sub_zero, hval]
        _ = (2 : F) * (a₁ : F) ^ 2 := (two_mul _).symm
        _ = 0 := by rw [htwo_zero, zero_mul]
    exact Units.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
  have hcardS : #(Finset.univ.image (fun a : Fˣ => a ^ 2)) = Fintype.card F - 1 := by
    rw [Finset.card_image_of_injective _ hsq_inj, Finset.card_univ, Fintype.card_units]
  rw [← hcardS]
  exact hbound

/-- **Universal Frobenius Theorem for `SL₂(F)` (1896):** across all finite fields `F`, `SL₂(F)` is
`frobeniusSL2Bound (ringChar F) (Fintype.card F)`-quasirandom. -/
theorem isQuasirandomGroup_sl2 (F : Type u) [Field F] [Fintype F] [DecidableEq F] :
    IsQuasirandomGroup (frobeniusSL2Bound (ringChar F) (Fintype.card F))
      (Matrix.SpecialLinearGroup (Fin 2) F) := by
  unfold frobeniusSL2Bound
  split_ifs with hchar
  · exact isQuasirandomGroup_sl2_charTwo F hchar
  · exact isQuasirandomGroup_sl2_odd F hchar

/-- Two-point alternating function `1_a - 1_b` has sum `0` over any finite type. -/
private theorem sum_indicator_sub_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    {K : Type*} [Ring K] {a b : α} (hab : a ≠ b) :
    ∑ x : α, (if x = a then (1 : K) else if x = b then -1 else 0) = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
  have hrest : ∑ x ∈ (Finset.univ.erase a).erase b,
      (if x = a then (1 : K) else if x = b then -1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxb : x ≠ b := (Finset.mem_erase.mp hx).left
    have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).right).left
    simp only [hxa, hxb, ite_false]
  simp only [ite_true, hab.symm, ite_false, hrest, add_zero, add_neg_cancel]

/-- Projective-line Steinberg ceiling: `SL₂(F)` is never `(|F| + 1)`-quasirandom. -/
theorem not_isQuasirandomGroup_card_succ_sl2 (F : Type u) [Field F] [Fintype F] [DecidableEq F] :
    ¬ IsQuasirandomGroup (Fintype.card F + 1) (Matrix.SpecialLinearGroup (Fin 2) F) := by
  intro hG
  rw [isQuasirandomGroup_iff_forall_nontrivial_rep] at hG
  let K := AlgebraicClosure ℚ
  let rep : F ⊕ Unit → (Fin 2 → F) := fun p =>
    match p with
    | Sum.inl x => ![x, 1]
    | Sum.inr () => ![1, 0]
  let proj : (Fin 2 → F) → F ⊕ Unit := fun v =>
    if v 1 = 0 then Sum.inr () else Sum.inl (v 0 * (v 1)⁻¹)
  have hproj_smul : ∀ (c : F) (v : Fin 2 → F), c ≠ 0 → proj (c • v) = proj v := by
    intro c v hc
    dsimp only [proj]
    simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero, hc, false_or]
    by_cases hv1 : v 1 = 0
    · simp only [hv1, ite_true]
    · simp only [hv1, ite_false]
      congr 1
      field_simp [hc, hv1]
  have hrep_proj : ∀ v : Fin 2 → F, v ≠ 0 → ∃ c : F, c ≠ 0 ∧ v = c • rep (proj v) := by
    intro v hv
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := by
        intro hv0
        exact hv (vec2_ext hv0 hv1)
      refine ⟨v 0, hv0, ?_⟩
      dsimp only [proj]
      simp only [hv1, ite_true, rep]
      apply vec2_ext
      · change v 0 = v 0 * 1; rw [mul_one]
      · change v 1 = v 0 * 0; rw [mul_zero, hv1]
    · refine ⟨v 1, hv1, ?_⟩
      dsimp only [proj]
      simp only [hv1, ite_false, rep]
      apply vec2_ext
      · change v 0 = v 1 * (v 0 * (v 1)⁻¹); field_simp [hv1]
      · change v 1 = v 1 * 1; rw [mul_one]
  have hrep_ne : ∀ p : F ⊕ Unit, rep p ≠ 0 := by
    intro p h0
    cases p with
    | inl x =>
      have h1 := congrFun h0 1
      exact one_ne_zero h1
    | inr u =>
      have h1 := congrFun h0 0
      exact one_ne_zero h1
  have hmulVec_ne : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) F) (v : Fin 2 → F),
      v ≠ 0 → g.val.mulVec v ≠ 0 := by
    intro g v hv h0
    apply hv
    have h1 := congrArg (g⁻¹.val.mulVec) h0
    rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  let act : Matrix.SpecialLinearGroup (Fin 2) F → F ⊕ Unit → F ⊕ Unit := fun g p =>
    proj (g.val.mulVec (rep p))
  have hact_one : ∀ p : F ⊕ Unit, act 1 p = p := by
    intro p
    cases p with
    | inl x =>
      simp only [act, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, rep, proj,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, one_ne_zero, ite_false,
        Matrix.cons_val_zero, inv_one, mul_one]
    | inr u =>
      cases u
      simp only [act, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, rep, proj,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, ite_true]
  have hact_mul : ∀ (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) F) (p : F ⊕ Unit),
      act (g₁ * g₂) p = act g₁ (act g₂ p) := by
    intro g₁ g₂ p
    dsimp only [act]
    rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
    obtain ⟨c, hc, hvc⟩ := hrep_proj (g₂.val.mulVec (rep p)) (hmulVec_ne g₂ _ (hrep_ne p))
    conv_lhs => rw [hvc, Matrix.mulVec_smul]
    exact hproj_smul c _ hc
  let V := groupAugSpace K (F ⊕ Unit)
  have hinv : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) F) (f : F ⊕ Unit → K),
      f ∈ V → (fun p => f (act g⁻¹ p)) ∈ V := by
    intro g f hf
    change ∑ p : F ⊕ Unit, f (act g⁻¹ p) = 0
    let eg : F ⊕ Unit ≃ F ⊕ Unit :=
      ⟨act g⁻¹, act g,
       fun p => by rw [← hact_mul, mul_inv_cancel, hact_one],
       fun p => by rw [← hact_mul, inv_mul_cancel, hact_one]⟩
    exact (Fintype.sum_equiv eg _ _ fun _ => rfl).trans hf
  let ρ : Matrix.SpecialLinearGroup (Fin 2) F →* (V →ₗ[K] V) :=
    { toFun := fun g =>
        { toFun := fun f => ⟨fun p => f.val (act g⁻¹ p), hinv g f.val f.property⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_one' := by
        ext f p
        simp only [LinearMap.coe_mk, AddHom.coe_mk, inv_one, hact_one, one_apply_eq_self]
      map_mul' := fun g₁ g₂ => by
        ext f p
        simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_inv_rev, hact_mul, mul_apply_eq_comp] }
  have hnt : ∃ g : Matrix.SpecialLinearGroup (Fin 2) F, ρ g ≠ LinearMap.id := by
    refine ⟨sl2U 1, fun hEq => ?_⟩
    let p₀ : F ⊕ Unit := Sum.inl 0
    let p₁ : F ⊕ Unit := Sum.inl (-1)
    have hp_ne : p₀ ≠ p₁ := fun h => by
      have h0 : (0 : F) = -1 := Sum.inl.inj h
      exact one_ne_zero (neg_eq_zero.mp h0.symm)
    let f : F ⊕ Unit → K := fun p => if p = p₀ then 1 else if p = p₁ then -1 else 0
    have hf_mem : f ∈ V := sum_indicator_sub_eq_zero hp_ne
    have hact_u1 : act (sl2U (1 : F))⁻¹ p₀ = p₁ := by
      have hinv_u : (sl2U (1 : F))⁻¹ = sl2U (-1 : F) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← sl2U_add, add_neg_cancel, sl2U_zero]
      rw [hinv_u]
      simp only [act, sl2U, rep, proj, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_zero, mul_one, zero_add, one_ne_zero, ite_false,
        inv_one, p₀, p₁]
    have hval := congrArg (fun T : V →ₗ[K] V => (T ⟨f, hf_mem⟩).val p₀) hEq
    simp only [ρ, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.id_coe, id_eq, hact_u1] at hval
    have hfp1 : f p₁ = -1 := by simp only [f, hp_ne.symm, ite_false, ite_true]
    have hfp0 : f p₀ = 1 := by simp only [f, ite_true]
    rw [hfp1, hfp0] at hval
    have h2 : (2 : K) = 0 := by linear_combination -hval
    exact two_ne_zero h2
  have hdimV : Module.finrank K V = Fintype.card F := by
    rw [finrank_groupAugSpace, Fintype.card_sum, Fintype.card_unit]
    omega
  have hle := hG K V ρ hnt
  omega

/-- **Universal `SL₂(F)` Nikolov–Pyber Theorem:** over every finite field `F` (`q := |F|`), any
three subsets `A, B, C ⊆ SL₂(F)` with `(q (q² - 1))³ ≤ frobeniusSL2Bound (ringChar F) q * #A #B #C`
satisfy `A * B * C = univ`. -/
theorem nikolov_pyber_sl2_eq_univ (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    {A B C : Finset (Matrix.SpecialLinearGroup (Fin 2) F)}
    (hcard : (Fintype.card F * (Fintype.card F ^ 2 - 1)) ^ 3 ≤
      frobeniusSL2Bound (ringChar F) (Fintype.card F) * #A * #B * #C) :
    A * B * C = univ := by
  rw [← card_sl2_fin_two F] at hcard
  exact nikolov_pyber_mul_triple_eq_univ (isQuasirandomGroup_sl2 F) hcard

/-! ### Part 3B. Alternating Group Quasirandomness (`Aₙ`, `n ≥ 5`) & Exact `d(A₅) = 3` -/

private theorem fin_mk_ne {n a b : ℕ} {ha : a < n} {hb : b < n} (h : a ≠ b) :
    (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ :=
  Fin.ne_of_val_ne h

private theorem prodEquivOfIsCompl_apply_eq {K : Type} [Field K]
    {V : Type} [AddCommGroup V] [Module K V] {W₁ W₂ : Submodule K V}
    (h : IsCompl W₁ W₂) (x : W₁ × W₂) :
    Submodule.prodEquivOfIsCompl W₁ W₂ h x = x.fst.val + x.snd.val :=
  rfl

/-- Explicit 3-cycle `(a b c)` inside `alternatingGroup (Fin n)`. -/
private def threeCycleAlt {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hbc : b ≠ c) :
    alternatingGroup (Fin n) :=
  ⟨Equiv.swap a b * Equiv.swap b c,
    Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨a, b, hab, rfl⟩ ⟨b, c, hbc, rfl⟩⟩

private theorem threeCycleAlt_apply_a {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : (threeCycleAlt a b c hab hbc).val a = b := by
  simp only [threeCycleAlt, Equiv.Perm.coe_mul, Function.comp_apply,
    Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left]

private theorem threeCycleAlt_apply_b {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : (threeCycleAlt a b c hab hbc).val b = c := by
  simp only [threeCycleAlt, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]

private theorem threeCycleAlt_apply_c {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) :
    (threeCycleAlt a b c hab hbc).val c = a := by
  simp only [threeCycleAlt, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right]

private theorem threeCycleAlt_apply_other {n : ℕ} {a b c x : Fin n} (hab : a ≠ b) (hbc : b ≠ c)
    (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) :
    (threeCycleAlt a b c hab hbc).val x = x := by
  simp only [threeCycleAlt, Equiv.Perm.coe_mul, Function.comp_apply,
    Equiv.swap_apply_of_ne_of_ne hb hc, Equiv.swap_apply_of_ne_of_ne ha hb]

private theorem threeCycleAlt_pow_three {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : threeCycleAlt a b c hab hbc ^ 3 = 1 := by
  apply Subtype.ext
  ext x
  simp only [pow_succ, pow_zero, one_mul, Subgroup.coe_mul, Subgroup.coe_one, Equiv.Perm.coe_mul,
    Equiv.Perm.coe_one, Function.comp_apply, id_eq]
  by_cases hxa : x = a
  · subst hxa
    rw [threeCycleAlt_apply_a hab hac hbc, threeCycleAlt_apply_b hab hac hbc,
      threeCycleAlt_apply_c hab hbc]
  · by_cases hxb : x = b
    · subst hxb
      rw [threeCycleAlt_apply_b hab hac hbc, threeCycleAlt_apply_c hab hbc,
        threeCycleAlt_apply_a hab hac hbc]
    · by_cases hxc : x = c
      · subst hxc
        rw [threeCycleAlt_apply_c hab hbc, threeCycleAlt_apply_a hab hac hbc,
          threeCycleAlt_apply_b hab hac hbc]
      · rw [threeCycleAlt_apply_other hab hbc hxa hxb hxc,
          threeCycleAlt_apply_other hab hbc hxa hxb hxc,
          threeCycleAlt_apply_other hab hbc hxa hxb hxc]

private theorem threeCycleAlt_ne_one {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : threeCycleAlt a b c hab hbc ≠ 1 := by
  intro h1
  have h := congrArg (fun g : alternatingGroup (Fin n) => g.val a) h1
  rw [threeCycleAlt_apply_a hab hac hbc] at h
  exact hab.symm h

private theorem threeCycleAlt_support {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : (threeCycleAlt a b c hab hbc).val.support = {a, b, c} := by
  ext x
  simp only [Equiv.Perm.mem_support, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hne
    by_contra hnot
    push Not at hnot
    exact hne (threeCycleAlt_apply_other hab hbc hnot.left hnot.right.left hnot.right.right)
  · rintro (rfl | rfl | rfl)
    · rw [threeCycleAlt_apply_a hab hac hbc]; exact hab.symm
    · rw [threeCycleAlt_apply_b hab hac hbc]; exact hbc.symm
    · rw [threeCycleAlt_apply_c hab hbc]; exact hac

private theorem threeCycleAlt_isThreeCycle {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : (threeCycleAlt a b c hab hbc).val.IsThreeCycle := by
  change (Equiv.swap a b * Equiv.swap b c).IsThreeCycle
  rw [Equiv.swap_comm a b]
  exact Equiv.Perm.isThreeCycle_swap_mul_swap_same hab.symm hbc hac

private theorem threeCycleAlt_conj {n : ℕ} (g : alternatingGroup (Fin n)) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    g * threeCycleAlt a b c hab hbc * g⁻¹ =
      threeCycleAlt (g.val a) (g.val b) (g.val c)
        (g.val.injective.ne hab) (g.val.injective.ne hbc) := by
  apply Subtype.ext
  ext x
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.coe_mul, Function.comp_apply]
  have hab' := g.val.injective.ne hab
  have hac' := g.val.injective.ne hac
  have hbc' := g.val.injective.ne hbc
  have hinv_l : ∀ y : Fin n, g.val⁻¹ (g.val y) = y := fun y => g.val.symm_apply_apply y
  have hinv_r : ∀ y : Fin n, g.val (g.val⁻¹ y) = y := fun y => g.val.apply_symm_apply y
  by_cases hxa : x = g.val a
  · subst hxa
    rw [hinv_l, threeCycleAlt_apply_a hab hac hbc, threeCycleAlt_apply_a hab' hac' hbc']
  · by_cases hxb : x = g.val b
    · subst hxb
      rw [hinv_l, threeCycleAlt_apply_b hab hac hbc, threeCycleAlt_apply_b hab' hac' hbc']
    · by_cases hxc : x = g.val c
      · subst hxc
        rw [hinv_l, threeCycleAlt_apply_c hab hbc, threeCycleAlt_apply_c hab' hbc']
      · have h1 : g.val⁻¹ x ≠ a := fun h => hxa (by rw [← h, hinv_r])
        have h2 : g.val⁻¹ x ≠ b := fun h => hxb (by rw [← h, hinv_r])
        have h3 : g.val⁻¹ x ≠ c := fun h => hxc (by rw [← h, hinv_r])
        rw [threeCycleAlt_apply_other hab hbc h1 h2 h3, hinv_r,
          threeCycleAlt_apply_other hab' hbc' hxa hxb hxc]

/-- Every nontrivial representation of `Aₙ` (`n ≥ 5`) is faithful. -/
private theorem injective_of_nontrivial_rep_alternatingGroup {n : ℕ} (hn : 5 ≤ n)
    {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
    (ρ : alternatingGroup (Fin n) →* (V →ₗ[K] V))
    (hnt : ∃ g : alternatingGroup (Fin n), ρ g ≠ LinearMap.id) :
    Function.Injective ρ := by
  have hsimple : IsSimpleGroup (alternatingGroup (Fin n)) :=
    alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; exact hn)
  rw [← MonoidHom.ker_eq_bot_iff]
  refine (hsimple.eq_bot_or_eq_top_of_normal ρ.ker).resolve_right fun htop => ?_
  obtain ⟨g, hg⟩ := hnt
  exact hg (MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top g))

/-- Any cube root of unity in a field containing a primitive cube root `ω` is `1`, `ω`, or `ω²`. -/
private theorem eq_one_or_omega_of_cube_eq_one {K : Type*} [Field K] {ω μ : K}
    (hω3 : ω ^ 3 = 1) (hω_sum : 1 + ω + ω ^ 2 = 0) (hμ3 : μ ^ 3 = 1) :
    μ = 1 ∨ μ = ω ∨ μ = ω ^ 2 := by
  have hprod : (μ - 1) * (μ - ω) * (μ - ω ^ 2) = 0 := by
    linear_combination hμ3 - μ ^ 2 * hω_sum + μ * ω * hω_sum - hω3
  rcases mul_eq_zero.mp hprod with h12 | h3'
  · rcases mul_eq_zero.mp h12 with h1' | h2'
    · exact Or.inl (sub_eq_zero.mp h1')
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2'))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h3'))

/-- Eigenspace decomposition of a linear operator `T` with `T ^ 3 = 1` over an algebraically
closed characteristic-zero field `K`. -/
private theorem order_three_eigenspace_decomp {K : Type} [Field K] [CharZero K]
    {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    {T : V →ₗ[K] V} (hT3 : T ^ 3 = 1)
    {ω : K} (hω3 : ω ^ 3 = 1) (hω_sum : 1 + ω + ω ^ 2 = 0) :
    let E1 := LinearMap.ker (T - LinearMap.id)
    let Eω := LinearMap.ker (T - ω • LinearMap.id)
    let Eω2 := LinearMap.ker (T - ω ^ 2 • LinearMap.id)
    Module.finrank K V = Module.finrank K E1 + Module.finrank K Eω + Module.finrank K Eω2 ∧
    LinearMap.range (T - LinearMap.id) = Eω ⊔ Eω2 ∧
    Eω ⊓ Eω2 = ⊥ ∧
    E1 ⊓ LinearMap.range (T - LinearMap.id) = ⊥ ∧
    Module.finrank K (LinearMap.range (T - LinearMap.id)) =
      Module.finrank K Eω + Module.finrank K Eω2 := by
  intro E1 Eω Eω2
  classical
  have h3 : (3 : K) ≠ 0 := by norm_num
  have hω_ne1 : ω ≠ 1 := by
    intro h1; rw [h1] at hω_sum; exact h3 (by linear_combination hω_sum)
  have hω2_ne1 : ω ^ 2 ≠ 1 := by
    intro h1
    have hω_eq : ω = -2 := by linear_combination hω_sum - h1
    have hpow : (-2 : K) ^ 2 = 1 := by rw [← hω_eq]; exact h1
    exact h3 (by linear_combination hpow)
  have hω_ne_ω2 : ω ≠ ω ^ 2 := by
    intro hEq
    have hmul : ω * (ω - 1) = 0 := by linear_combination -hEq
    rcases mul_eq_zero.mp hmul with h0 | h1
    · rw [h0, zero_pow (by omega : 3 ≠ 0)] at hω3; exact zero_ne_one hω3
    · exact hω_ne1 (sub_eq_zero.mp h1)
  let P1 : V →ₗ[K] V := (3 : K)⁻¹ • (LinearMap.id + T + T ^ 2)
  let Pω : V →ₗ[K] V := (3 : K)⁻¹ • (LinearMap.id + ω ^ 2 • T + ω • T ^ 2)
  let Pω2 : V →ₗ[K] V := (3 : K)⁻¹ • (LinearMap.id + ω • T + ω ^ 2 • T ^ 2)
  have hT3_apply : ∀ v : V, T (T (T v)) = v := fun v => by
    have h := congrArg (fun L : V →ₗ[K] V => L v) hT3
    simpa only [pow_succ, pow_zero, one_mul, mul_apply_eq_comp, one_apply_eq_self] using h
  have hT2_apply : ∀ v : V, (T ^ 2) v = T (T v) := fun v => by
    simp only [sq, mul_apply_eq_comp]
  have hsum_P : ∀ v : V, P1 v + Pω v + Pω2 v = v := by
    intro v
    simp only [P1, Pω, Pω2, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply]
    rw [← smul_add, ← smul_add]
    have hinner : (v + T v + (T ^ 2) v) + (v + ω ^ 2 • T v + ω • (T ^ 2) v) +
        (v + ω • T v + ω ^ 2 • (T ^ 2) v) = (3 : K) • v := by
      have hcoef : (1 + ω ^ 2 + ω : K) = 0 := by linear_combination hω_sum
      calc
        (v + T v + (T ^ 2) v) + (v + ω ^ 2 • T v + ω • (T ^ 2) v) +
            (v + ω • T v + ω ^ 2 • (T ^ 2) v)
          = ((1 : K) + 1 + 1) • v + (1 + ω ^ 2 + ω) • T v + (1 + ω + ω ^ 2) • (T ^ 2) v := by
            module
        _ = (3 : K) • v := by
            rw [hcoef, hω_sum, zero_smul, zero_smul, add_zero, add_zero]
            norm_num
    rw [hinner, smul_smul, inv_mul_cancel₀ h3, one_smul]
  have hP1_mem : ∀ v : V, P1 v ∈ E1 := by
    intro v
    rw [LinearMap.mem_ker]
    change T (P1 v) - P1 v = 0
    rw [sub_eq_zero]
    simp only [P1, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, map_smul, map_add,
      hT2_apply, hT3_apply]
    congr 1
    abel
  have hPω_mem : ∀ v : V, Pω v ∈ Eω := by
    intro v
    rw [LinearMap.mem_ker]
    change T (Pω v) - ω • Pω v = 0
    rw [sub_eq_zero]
    simp only [Pω, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, map_smul, map_add,
      hT2_apply, hT3_apply]
    rw [smul_comm ω (3 : K)⁻¹]
    congr 1
    have hω4 : ω * ω ^ 2 = 1 := by linear_combination hω3
    calc
      T v + ω ^ 2 • T (T v) + ω • v
        = ω • v + (ω * ω ^ 2) • T v + (ω * ω) • T (T v) := by
          rw [hω4, one_smul, ← sq]; abel
      _ = ω • (v + ω ^ 2 • T v + ω • T (T v)) := by module
  have hPω2_mem : ∀ v : V, Pω2 v ∈ Eω2 := by
    intro v
    rw [LinearMap.mem_ker]
    change T (Pω2 v) - ω ^ 2 • Pω2 v = 0
    rw [sub_eq_zero]
    simp only [Pω2, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, map_smul,
      map_add, hT2_apply, hT3_apply]
    rw [smul_comm (ω ^ 2) (3 : K)⁻¹]
    congr 1
    have hω4 : ω ^ 2 * ω = 1 := by linear_combination hω3
    have hω4' : ω ^ 2 * ω ^ 2 = ω := by linear_combination ω * hω3
    calc
      T v + ω • T (T v) + ω ^ 2 • v
        = ω ^ 2 • v + (ω ^ 2 * ω) • T v + (ω ^ 2 * ω ^ 2) • T (T v) := by
          rw [hω4, hω4', one_smul]; abel
      _ = ω ^ 2 • (v + ω • T v + ω ^ 2 • T (T v)) := by module
  have hP_on_eig : ∀ (v : V) (μ : K), T v = μ • v →
      P1 v = (if μ = 1 then v else 0) ∧
      Pω v = (if μ = ω then v else 0) ∧
      Pω2 v = (if μ = ω ^ 2 then v else 0) := by
    intro v μ hμ
    have hT2v : (T ^ 2) v = μ ^ 2 • v := by rw [hT2_apply, hμ, map_smul, hμ, smul_smul, sq]
    have hμ3 : μ ^ 3 = 1 ∨ v = 0 := by
      by_cases hv : v = 0
      · exact Or.inr hv
      · left
        have h1 : μ ^ 3 • v = v := by
          calc
            μ ^ 3 • v = T (T (T v)) := by
              rw [hμ, map_smul, map_smul, hμ, map_smul, hμ, smul_smul, smul_smul]
              congr 1; ring
            _ = v := hT3_apply v
        have h2 : (μ ^ 3 - 1) • v = 0 := by rw [sub_smul, one_smul, h1, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv)
    have h1e : P1 v = ((3 : K)⁻¹ * (1 + μ + μ ^ 2)) • v := by
      simp only [P1, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, hμ, hT2v]
      module
    have h2e : Pω v = ((3 : K)⁻¹ * (1 + ω ^ 2 * μ + ω * μ ^ 2)) • v := by
      simp only [Pω, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, hμ, hT2v]
      module
    have h3e : Pω2 v = ((3 : K)⁻¹ * (1 + ω * μ + ω ^ 2 * μ ^ 2)) • v := by
      simp only [Pω2, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, hμ, hT2v]
      module
    rcases hμ3 with hμ3 | rfl
    · have hcase : μ = 1 ∨ μ = ω ∨ μ = ω ^ 2 :=
        eq_one_or_omega_of_cube_eq_one hω3 hω_sum hμ3
      rcases hcase with hμ1 | hμω | hμω2
      · rw [hμ1] at h1e h2e h3e ⊢
        refine ⟨?_, ?_, ?_⟩
        · rw [h1e]; simp only [↓reduceIte]
          have : (3 : K)⁻¹ * (1 + 1 + 1 ^ 2) = 1 := by field_simp [h3]; ring
          rw [this, one_smul]
        · rw [h2e]; simp only [hω_ne1.symm, ↓reduceIte]
          have : (1 : K) + ω ^ 2 * 1 + ω * 1 ^ 2 = 0 := by linear_combination hω_sum
          rw [this, mul_zero, zero_smul]
        · rw [h3e]; simp only [hω2_ne1.symm, ↓reduceIte]
          have : (1 : K) + ω * 1 + ω ^ 2 * 1 ^ 2 = 0 := by linear_combination hω_sum
          rw [this, mul_zero, zero_smul]
      · rw [hμω] at h1e h2e h3e ⊢
        refine ⟨?_, ?_, ?_⟩
        · rw [h1e]; simp only [hω_ne1, ↓reduceIte, hω_sum, mul_zero, zero_smul]
        · rw [h2e]; simp only [↓reduceIte]
          have : (3 : K)⁻¹ * (1 + ω ^ 2 * ω + ω * ω ^ 2) = 1 := by
            have h1 : 1 + ω ^ 2 * ω + ω * ω ^ 2 = 3 := by linear_combination 2 * hω3
            rw [h1, inv_mul_cancel₀ h3]
          rw [this, one_smul]
        · rw [h3e]; simp only [hω_ne_ω2, ↓reduceIte]
          have : (1 : K) + ω * ω + ω ^ 2 * ω ^ 2 = 0 := by linear_combination hω_sum + ω * hω3
          rw [this, mul_zero, zero_smul]
      · rw [hμω2] at h1e h2e h3e ⊢
        refine ⟨?_, ?_, ?_⟩
        · rw [h1e]; simp only [hω2_ne1, ↓reduceIte]
          have : (1 : K) + ω ^ 2 + (ω ^ 2) ^ 2 = 0 := by linear_combination hω_sum + ω * hω3
          rw [this, mul_zero, zero_smul]
        · rw [h2e]; simp only [hω_ne_ω2.symm, ↓reduceIte]
          have : (1 : K) + ω ^ 2 * ω ^ 2 + ω * (ω ^ 2) ^ 2 = 0 := by
            linear_combination hω_sum + (ω + ω ^ 2) * hω3
          rw [this, mul_zero, zero_smul]
        · rw [h3e]; simp only [↓reduceIte]
          have : (3 : K)⁻¹ * (1 + ω * ω ^ 2 + ω ^ 2 * (ω ^ 2) ^ 2) = 1 := by
            have h1 : 1 + ω * ω ^ 2 + ω ^ 2 * (ω ^ 2) ^ 2 = 3 := by
              linear_combination (1 + ω ^ 3 + 1) * hω3
            rw [h1, inv_mul_cancel₀ h3]
          rw [this, one_smul]
    · simp only [map_zero, ite_self, and_self]
  let eV : V ≃ₗ[K] (E1 × (Eω × Eω2)) :=
    { toFun := fun v => (⟨P1 v, hP1_mem v⟩, (⟨Pω v, hPω_mem v⟩, ⟨Pω2 v, hPω2_mem v⟩))
      map_add' := fun v₁ v₂ => by
        apply Prod.ext
        · exact Subtype.ext (map_add P1 v₁ v₂)
        · exact Prod.ext (Subtype.ext (map_add Pω v₁ v₂)) (Subtype.ext (map_add Pω2 v₁ v₂))
      map_smul' := fun c v => by
        apply Prod.ext
        · exact Subtype.ext (map_smul P1 c v)
        · exact Prod.ext (Subtype.ext (map_smul Pω c v)) (Subtype.ext (map_smul Pω2 c v))
      invFun := fun x => x.fst.val + x.snd.fst.val + x.snd.snd.val
      left_inv := fun v => hsum_P v
      right_inv := fun ⟨v1, vω, vω2⟩ => by
        have h1 : T v1.val = (1 : K) • v1.val := by
          rw [one_smul]; exact sub_eq_zero.mp (LinearMap.mem_ker.mp v1.property)
        have hω : T vω.val = ω • vω.val := sub_eq_zero.mp (LinearMap.mem_ker.mp vω.property)
        have hω2 : T vω2.val = ω ^ 2 • vω2.val :=
          sub_eq_zero.mp (LinearMap.mem_ker.mp vω2.property)
        obtain ⟨a1, a2, a3⟩ := hP_on_eig v1.val 1 h1
        obtain ⟨b1, b2, b3⟩ := hP_on_eig vω.val ω hω
        obtain ⟨c1, c2, c3⟩ := hP_on_eig vω2.val (ω ^ 2) hω2
        simp only [↓reduceIte, hω_ne1, hω_ne1.symm, hω2_ne1, hω2_ne1.symm, hω_ne_ω2, hω_ne_ω2.symm]
          at a1 a2 a3 b1 b2 b3 c1 c2 c3
        apply Prod.ext
        · apply Subtype.ext
          change P1 (v1.val + vω.val + vω2.val) = v1.val
          simp only [map_add, a1, b1, c1, add_zero]
        · apply Prod.ext
          · apply Subtype.ext
            change Pω (v1.val + vω.val + vω2.val) = vω.val
            simp only [map_add, a2, b2, c2, zero_add, add_zero]
          · apply Subtype.ext
            change Pω2 (v1.val + vω.val + vω2.val) = vω2.val
            simp only [map_add, a3, b3, c3, zero_add] }
  have hdimV : Module.finrank K V =
      Module.finrank K E1 + Module.finrank K Eω + Module.finrank K Eω2 := by
    rw [LinearEquiv.finrank_eq eV, Module.finrank_prod, Module.finrank_prod, add_assoc]
  have hrange : LinearMap.range (T - LinearMap.id) = Eω ⊔ Eω2 := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hdecomp : T v - v = (ω - 1) • Pω v + (ω ^ 2 - 1) • Pω2 v := by
        have h1 : T (P1 v) = P1 v := sub_eq_zero.mp (LinearMap.mem_ker.mp (hP1_mem v))
        have h2 : T (Pω v) = ω • Pω v := sub_eq_zero.mp (LinearMap.mem_ker.mp (hPω_mem v))
        have h3 : T (Pω2 v) = ω ^ 2 • Pω2 v := sub_eq_zero.mp (LinearMap.mem_ker.mp (hPω2_mem v))
        have hTv : T v = P1 v + ω • Pω v + ω ^ 2 • Pω2 v := by
          conv_lhs => rw [← hsum_P v]
          rw [map_add, map_add, h1, h2, h3]
        rw [hTv]
        conv_lhs => rhs; rw [← hsum_P v]
        module
      change T v - v ∈ Eω ⊔ Eω2
      rw [hdecomp]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (hPω_mem v))
        (Submodule.smul_mem _ _ (hPω2_mem v))
    · rw [sup_le_iff]
      constructor
      · intro v hv
        have hTv : T v = ω • v := sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
        refine ⟨(ω - 1)⁻¹ • v, ?_⟩
        rw [LinearMap.sub_apply, LinearMap.id_apply, map_smul, hTv]
        have hmul : (ω - 1)⁻¹ * (ω - 1) = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr hω_ne1)
        calc
          (ω - 1)⁻¹ • ω • v - (ω - 1)⁻¹ • v = ((ω - 1)⁻¹ * (ω - 1)) • v := by module
          _ = v := by rw [hmul, one_smul]
      · intro v hv
        have hTv : T v = ω ^ 2 • v := sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
        refine ⟨(ω ^ 2 - 1)⁻¹ • v, ?_⟩
        rw [LinearMap.sub_apply, LinearMap.id_apply, map_smul, hTv]
        have hmul : (ω ^ 2 - 1)⁻¹ * (ω ^ 2 - 1) = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr hω2_ne1)
        calc
          (ω ^ 2 - 1)⁻¹ • ω ^ 2 • v - (ω ^ 2 - 1)⁻¹ • v = ((ω ^ 2 - 1)⁻¹ * (ω ^ 2 - 1)) • v := by
            module
          _ = v := by rw [hmul, one_smul]
  have hinf_ω : Eω ⊓ Eω2 = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro v ⟨hv1, hv2⟩
    have h1 : T v = ω • v := sub_eq_zero.mp (LinearMap.mem_ker.mp hv1)
    have h2 : T v = ω ^ 2 • v := sub_eq_zero.mp (LinearMap.mem_ker.mp hv2)
    have hsub : (ω - ω ^ 2) • v = 0 := by rw [sub_smul, ← h1, ← h2, sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hω_ne_ω2)
  have hinf_1 : E1 ⊓ LinearMap.range (T - LinearMap.id) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro v ⟨hv1, hvr⟩
    rw [hrange] at hvr
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hvr
    have h1 : P1 (u + w) = u + w := by
      have hTv : T (u + w) = (1 : K) • (u + w) := by
        rw [one_smul]; exact sub_eq_zero.mp (LinearMap.mem_ker.mp hv1)
      have hp := (hP_on_eig (u + w) 1 hTv).left
      simpa only [ite_true] using hp
    have hu0 : P1 u = 0 := by
      have hp := (hP_on_eig u ω (sub_eq_zero.mp (LinearMap.mem_ker.mp hu))).left
      simpa only [hω_ne1, ite_false] using hp
    have hw0 : P1 w = 0 := by
      have hp := (hP_on_eig w (ω ^ 2) (sub_eq_zero.mp (LinearMap.mem_ker.mp hw))).left
      simpa only [hω2_ne1, ite_false] using hp
    rw [map_add, hu0, hw0, add_zero] at h1
    exact h1.symm
  have hdim_range : Module.finrank K (LinearMap.range (T - LinearMap.id)) =
      Module.finrank K Eω + Module.finrank K Eω2 := by
    rw [hrange]
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq Eω Eω2
    rw [hinf_ω, finrank_bot, add_zero] at h1
    exact h1
  exact ⟨hdimV, hrange, hinf_ω, hinf_1, hdim_range⟩

/-- Conjugate elements of `Aₙ` (`n ≥ 5`) have equal eigenspace dimensions; in particular, every
3-cycle `c` has `finrank E_ω(c) = finrank E_{ω²}(c)`. -/
private theorem finrank_eigenspace_conj_eq {G : Type*} [Group G] {K : Type} [Field K]
    {V : Type} [AddCommGroup V] [Module K V]
    (ρ : G →* (V →ₗ[K] V)) {g h s : G} (hconj : s * g * s⁻¹ = h) (μ : K) :
    Module.finrank K (LinearMap.ker (ρ g - μ • LinearMap.id)) =
      Module.finrank K (LinearMap.ker (ρ h - μ • LinearMap.id)) := by
  have hmap : ∀ v ∈ LinearMap.ker (ρ g - μ • LinearMap.id),
      ρ s v ∈ LinearMap.ker (ρ h - μ • LinearMap.id) := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have hgv : ρ g v = μ • v := sub_eq_zero.mp hv
    change ρ h (ρ s v) - μ • ρ s v = 0
    rw [sub_eq_zero, ← hconj]
    calc
      ρ (s * g * s⁻¹) (ρ s v) = ρ (s * g) v := by
        rw [← mul_apply_eq_comp, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]
      _ = ρ s (ρ g v) := by rw [map_mul, mul_apply_eq_comp]
      _ = ρ s (μ • v) := by rw [hgv]
      _ = μ • ρ s v := map_smul _ _ _
  have hmap_inv : ∀ v ∈ LinearMap.ker (ρ h - μ • LinearMap.id),
      ρ s⁻¹ v ∈ LinearMap.ker (ρ g - μ • LinearMap.id) := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have hhv : ρ h v = μ • v := sub_eq_zero.mp hv
    change ρ g (ρ s⁻¹ v) - μ • ρ s⁻¹ v = 0
    rw [sub_eq_zero]
    have hconj' : s⁻¹ * h * s = g := by rw [← hconj]; group
    calc
      ρ g (ρ s⁻¹ v) = ρ (s⁻¹ * h * s) (ρ s⁻¹ v) := by rw [hconj']
      _ = ρ (s⁻¹ * h) v := by
        rw [← mul_apply_eq_comp, ← map_mul, mul_assoc, mul_inv_cancel, mul_one]
      _ = ρ s⁻¹ (ρ h v) := by rw [map_mul, mul_apply_eq_comp]
      _ = μ • ρ s⁻¹ v := by rw [hhv, map_smul]
  let e : LinearMap.ker (ρ g - μ • LinearMap.id) ≃ₗ[K] LinearMap.ker (ρ h - μ • LinearMap.id) :=
    { toFun := fun v => ⟨ρ s v.val, hmap v.val v.property⟩
      map_add' := fun v₁ v₂ => Subtype.ext (map_add (ρ s) v₁.val v₂.val)
      map_smul' := fun c v => Subtype.ext (map_smul (ρ s) c v.val)
      invFun := fun v => ⟨ρ s⁻¹ v.val, hmap_inv v.val v.property⟩
      left_inv := fun v => Subtype.ext (by
        change ρ s⁻¹ (ρ s v.val) = v.val
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self])
      right_inv := fun v => Subtype.ext (by
        change ρ s (ρ s⁻¹ v.val) = v.val
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]) }
  exact LinearEquiv.finrank_eq e

private theorem finrank_eigenspace_inv_eq {G : Type*} [Group G] {K : Type} [Field K]
    {V : Type} [AddCommGroup V] [Module K V]
    (ρ : G →* (V →ₗ[K] V)) (g : G) {μ : K} (hμ : μ ≠ 0) :
    LinearMap.ker (ρ g⁻¹ - μ⁻¹ • LinearMap.id) = LinearMap.ker (ρ g - μ • LinearMap.id) := by
  ext v
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero]
  constructor
  · intro h
    have h1 := congrArg (ρ g) h
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self, map_smul] at h1
    have h2 := congrArg (fun x => μ • x) h1
    rw [smul_smul, mul_inv_cancel₀ hμ, one_smul] at h2
    exact h2.symm
  · intro h
    have h1 := congrArg (ρ g⁻¹) h
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self, map_smul] at h1
    have h2 := congrArg (fun x => μ⁻¹ • x) h1
    rw [smul_smul, inv_mul_cancel₀ hμ, one_smul] at h2
    exact h2.symm

/-- Every 3-cycle in `Aₙ` (`n ≥ 5`) is conjugate to its inverse, so its `ω`- and `ω²`-eigenspaces
have equal dimension. -/
private theorem finrank_threeCycle_eigenspace_eq {n : ℕ} (hn : 5 ≤ n) {K : Type} [Field K]
    {V : Type} [AddCommGroup V] [Module K V]
    (ρ : alternatingGroup (Fin n) →* (V →ₗ[K] V)) {c : alternatingGroup (Fin n)}
    (hc : c.val.IsThreeCycle) {ω : K} (hω3 : ω ^ 3 = 1) (hω_ne0 : ω ≠ 0) :
    Module.finrank K (LinearMap.ker (ρ c - ω • LinearMap.id)) =
      Module.finrank K (LinearMap.ker (ρ c - ω ^ 2 • LinearMap.id)) := by
  have hconj : IsConj c c⁻¹ :=
    alternatingGroup.isThreeCycle_isConj
      (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega) hc hc.inv
  obtain ⟨sc, hsc⟩ := hconj
  have hsc_eq : (sc : alternatingGroup (Fin n)) * c *
      (sc : alternatingGroup (Fin n))⁻¹ = c⁻¹ := by
    rw [hsc.eq, mul_inv_cancel_right]
  have h1 := finrank_eigenspace_conj_eq ρ hsc_eq ω
  have h2 : LinearMap.ker (ρ c⁻¹ - ω • LinearMap.id) =
      LinearMap.ker (ρ c - ω ^ 2 • LinearMap.id) := by
    have := finrank_eigenspace_inv_eq ρ c (pow_ne_zero 2 hω_ne0)
    have hinv2 : (ω ^ 2)⁻¹ = ω := by
      apply inv_eq_of_mul_eq_one_right; linear_combination hω3
    rwa [hinv2] at this
  rw [h1, h2]

/-- In a faithful finite-dimensional representation, no nontrivial element has full `1`-eigenspace.
-/
private theorem finrank_ker_sub_id_lt_of_injective {G : Type*} [Group G] {K : Type} [Field K]
    {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    {ρ : G →* (V →ₗ[K] V)} (hinj : Function.Injective ρ) {g : G} (hg : g ≠ 1) :
    Module.finrank K (LinearMap.ker (ρ g - LinearMap.id)) < Module.finrank K V := by
  by_contra hge
  have heq : Module.finrank K (LinearMap.ker (ρ g - LinearMap.id)) = Module.finrank K V := by
    have hle := Submodule.finrank_le (LinearMap.ker (ρ g - LinearMap.id))
    omega
  have htop := Submodule.eq_top_of_finrank_eq heq
  have hρg1 : ρ g = LinearMap.id := by
    ext v
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top))
  exact hg (hinj (hρg1.trans (map_one ρ).symm))

/-- Base case `n = 5`: every nontrivial representation of `A₅` has dimension at least `3`. -/
private theorem three_le_finrank_of_nontrivial_rep_A5 {K : Type} [Field K]
    [CharZero K] {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (ρ : alternatingGroup (Fin 5) →* (V →ₗ[K] V))
    (hnt : ∃ g : alternatingGroup (Fin 5), ρ g ≠ LinearMap.id) :
    3 ≤ Module.finrank K V := by
  have hinj := injective_of_nontrivial_rep_alternatingGroup (le_refl 5) ρ hnt
  let v1 : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
      ⟨0, 1, by decide, rfl⟩ ⟨2, 3, by decide, rfl⟩⟩
  let v2 : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
      ⟨0, 2, by decide, rfl⟩ ⟨1, 3, by decide, rfl⟩⟩
  let v3 : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 0 3 * Equiv.swap 1 2, Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
      ⟨0, 3, by decide, rfl⟩ ⟨1, 2, by decide, rfl⟩⟩
  let c : alternatingGroup (Fin 5) := threeCycleAlt (0 : Fin 5) 1 2 (by decide) (by decide)
  have hv1_sq : v1 * v1 = 1 := Subtype.ext (by decide)
  have hv2_sq : v2 * v2 = 1 := Subtype.ext (by decide)
  have hv12_comm : v1 * v2 = v2 * v1 := Subtype.ext (by decide)
  have hv12_eq : v1 * v2 = v3 := Subtype.ext (by decide)
  have hc_v1 : c * v1 * c⁻¹ = v3 := Subtype.ext (by decide)
  have hc_v3 : c * v3 * c⁻¹ = v2 := Subtype.ext (by decide)
  have hc_v2 : c * v2 * c⁻¹ = v1 := Subtype.ext (by decide)
  have hv1_ne1 : v1 ≠ 1 := fun h => by
    have h0 := congrArg (fun g : alternatingGroup (Fin 5) => g.val 0) h
    exact (by decide : (1 : Fin 5) ≠ 0) h0
  -- Decompose V using the 4 Klein-four projectors Q s1 s2
  let Q : K → K → (V →ₗ[K] V) := fun s1 s2 =>
    (4 : K)⁻¹ • ((LinearMap.id + s1 • ρ v1).comp (LinearMap.id + s2 • ρ v2))
  have h4 : (4 : K) ≠ 0 := by norm_num
  have hQ_sum : ∀ v : V, Q 1 1 v + Q 1 (-1) v + Q (-1) 1 v + Q (-1) (-1) v = v := by
    intro v
    simp only [Q, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.id_apply, map_add, one_smul, neg_smul, LinearMap.neg_apply, map_neg]
    rw [← smul_add, ← smul_add, ← smul_add]
    have h4eq : (4 : K) = 1 + 1 + 1 + 1 := by norm_num
    trans (4 : K)⁻¹ • ((4 : K) • v)
    · congr 1; rw [h4eq]; module
    · rw [smul_smul, inv_mul_cancel₀ h4, one_smul]
  have hQ_eig : ∀ (s1 s2 : K), s1 ^ 2 = 1 → s2 ^ 2 = 1 → ∀ v : V,
      ρ v1 (Q s1 s2 v) = s1 • Q s1 s2 v ∧ ρ v2 (Q s1 s2 v) = s2 • Q s1 s2 v := by
    intro s1 s2 hs1 hs2 v
    have hρ1_sq : ∀ x : V, ρ v1 (ρ v1 x) = x := fun x => by
      rw [← mul_apply_eq_comp, ← map_mul, hv1_sq, map_one, one_apply_eq_self]
    have hρ2_sq : ∀ x : V, ρ v2 (ρ v2 x) = x := fun x => by
      rw [← mul_apply_eq_comp, ← map_mul, hv2_sq, map_one, one_apply_eq_self]
    have hρ12 : ∀ x : V, ρ v2 (ρ v1 x) = ρ v1 (ρ v2 x) := fun x => by
      rw [← mul_apply_eq_comp, ← map_mul, ← hv12_comm, map_mul, mul_apply_eq_comp]
    constructor
    · simp only [Q, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.id_apply, map_smul, map_add, hρ1_sq]
      rw [smul_comm s1 (4 : K)⁻¹]
      congr 1
      have h1 : s1 * s1 = 1 := by rw [← sq, hs1]
      calc
        ρ v1 v + s1 • v + s2 • (ρ v1 (ρ v2 v) + s1 • ρ v2 v)
          = (s1 * s1) • ρ v1 v + s1 • v + s2 • ((s1 * s1) • ρ v1 (ρ v2 v) + s1 • ρ v2 v) := by
            rw [h1, one_smul, one_smul]
        _ = s1 • (v + s1 • ρ v1 v + s2 • (ρ v2 v + s1 • ρ v1 (ρ v2 v))) := by module
    · simp only [Q, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.id_apply, map_smul, map_add, hρ12, hρ2_sq]
      rw [smul_comm s2 (4 : K)⁻¹]
      congr 1
      have h2 : s2 * s2 = 1 := by rw [← sq, hs2]
      calc
        ρ v2 v + s1 • ρ v1 (ρ v2 v) + s2 • (v + s1 • ρ v1 v)
          = (s2 * s2) • ρ v2 v + s1 • ((s2 * s2) • ρ v1 (ρ v2 v)) + s2 • (v + s1 • ρ v1 v) := by
            rw [h2, one_smul, one_smul]
        _ = s2 • (v + s1 • ρ v1 v + s2 • (ρ v2 v + s1 • ρ v1 (ρ v2 v))) := by module
  have hex_nt : ∃ (s1 s2 : K) (w : V), (s1 = 1 ∨ s1 = -1) ∧ (s2 = 1 ∨ s2 = -1) ∧
      ¬ (s1 = 1 ∧ s2 = 1) ∧ w ≠ 0 ∧ ρ v1 w = s1 • w ∧ ρ v2 w = s2 • w := by
    by_contra hall
    push Not at hall
    have hq1 : ∀ v : V, Q 1 (-1) v = 0 := fun v => by
      by_contra hne
      obtain ⟨h1, h2⟩ := hQ_eig 1 (-1) (by ring) (by ring) v
      exact hall 1 (-1) (Q 1 (-1) v) (Or.inl rfl) (Or.inr rfl)
        (fun _ => by norm_num) hne h1 h2
    have hq2 : ∀ v : V, Q (-1) 1 v = 0 := fun v => by
      by_contra hne
      obtain ⟨h1, h2⟩ := hQ_eig (-1) 1 (by ring) (by ring) v
      exact hall (-1) 1 (Q (-1) 1 v) (Or.inr rfl) (Or.inl rfl)
        (fun h => absurd h (by norm_num)) hne h1 h2
    have hq3 : ∀ v : V, Q (-1) (-1) v = 0 := fun v => by
      by_contra hne
      obtain ⟨h1, h2⟩ := hQ_eig (-1) (-1) (by ring) (by ring) v
      exact hall (-1) (-1) (Q (-1) (-1) v) (Or.inr rfl) (Or.inr rfl)
        (fun h => absurd h (by norm_num)) hne h1 h2
    have hv1_id : ρ v1 = LinearMap.id := by
      ext v
      have hqv : Q 1 1 v = v := by
        have hs := hQ_sum v
        rw [hq1 v, hq2 v, hq3 v, add_zero, add_zero, add_zero] at hs
        exact hs
      have h1 := (hQ_eig 1 1 (by ring) (by ring) v).left
      rw [hqv, one_smul] at h1
      exact h1
    exact hv1_ne1 (hinj (hv1_id.trans (map_one ρ).symm))
  obtain ⟨s1, s2, w, hs1, hs2, hnot11, hw_ne, hw1, hw2⟩ := hex_nt
  let s3 : K := s1 * s2
  have hw3 : ρ v3 w = s3 • w := by
    rw [← hv12_eq, map_mul, mul_apply_eq_comp, hw2, map_smul, hw1, smul_smul, mul_comm]
  let T : Fin 3 → (V →ₗ[K] V) := ![ρ v1, ρ v2, ρ v3]
  let vec : Fin 3 → V := ![w, ρ c w, ρ (c ^ 2) w]
  let χ : Fin 3 → Fin 3 → K := ![![s1, s2, s3], ![s2, s3, s1], ![s3, s1, s2]]
  have hvec_ne : ∀ i : Fin 3, vec i ≠ 0 := by
    intro i h0
    apply hw_ne
    match i with
    | 0 => exact h0
    | 1 =>
      change ρ c w = 0 at h0
      have h1 := congrArg (ρ c⁻¹) h0
      rw [map_zero, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
        one_apply_eq_self] at h1
      exact h1
    | 2 =>
      change ρ (c ^ 2) w = 0 at h0
      have h1 := congrArg (ρ (c ^ 2)⁻¹) h0
      rw [map_zero, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
        one_apply_eq_self] at h1
      exact h1
  have hconj_step : ∀ (g g' : alternatingGroup (Fin 5)) (μ : K) (x : V),
      c * g' * c⁻¹ = g → ρ g' x = μ • x → ρ g (ρ c x) = μ • ρ c x := by
    intro g g' μ x hcg hx
    rw [← hcg, ← mul_apply_eq_comp, ← map_mul, mul_assoc, inv_mul_cancel, mul_one,
      map_mul, mul_apply_eq_comp, hx, map_smul]
  have hvec_eig : ∀ i j : Fin 3, T j (vec i) = χ i j • vec i := by
    have h1_v1 : ρ v1 (ρ c w) = s2 • ρ c w := hconj_step v1 v2 s2 w hc_v2 hw2
    have h1_v2 : ρ v2 (ρ c w) = s3 • ρ c w := hconj_step v2 v3 s3 w hc_v3 hw3
    have h1_v3 : ρ v3 (ρ c w) = s1 • ρ c w := hconj_step v3 v1 s1 w hc_v1 hw1
    have h2_v1 : ρ v1 (ρ (c ^ 2) w) = s3 • ρ (c ^ 2) w := by
      rw [sq, map_mul, mul_apply_eq_comp]
      exact hconj_step v1 v2 s3 (ρ c w) hc_v2 h1_v2
    have h2_v2 : ρ v2 (ρ (c ^ 2) w) = s1 • ρ (c ^ 2) w := by
      rw [sq, map_mul, mul_apply_eq_comp]
      exact hconj_step v2 v3 s1 (ρ c w) hc_v3 h1_v3
    have h2_v3 : ρ v3 (ρ (c ^ 2) w) = s2 • ρ (c ^ 2) w := by
      rw [sq, map_mul, mul_apply_eq_comp]
      exact hconj_step v3 v1 s2 (ρ c w) hc_v1 h1_v1
    intro i j
    match i, j with
    | 0, 0 => exact hw1
    | 0, 1 => exact hw2
    | 0, 2 => exact hw3
    | 1, 0 => exact h1_v1
    | 1, 1 => exact h1_v2
    | 1, 2 => exact h1_v3
    | 2, 0 => exact h2_v1
    | 2, 1 => exact h2_v2
    | 2, 2 => exact h2_v3
  have hχ_inj : Function.Injective χ := by
    have hne : s1 ≠ s2 ∨ s2 ≠ s3 := by
      rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
      · exact absurd ⟨rfl, rfl⟩ hnot11
      · exact Or.inl (by norm_num)
      · exact Or.inl (by norm_num)
      · exact Or.inr (by dsimp only [s3]; norm_num)
    intro i j hEq
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso; rcases hne with h | h
      · exact h (congrFun hEq 0)
      · exact h (congrFun hEq 1)
    · exfalso; rcases hne with h | h
      · exact h (congrFun hEq 1).symm
      · exact h (congrFun hEq 2).symm
    · exfalso; rcases hne with h | h
      · exact h (congrFun hEq 0).symm
      · exact h (congrFun hEq 1).symm
    · rfl
    · exfalso; rcases hne with h | h
      · exact h (congrFun hEq 2)
      · exact h (congrFun hEq 0)
    · exfalso; rcases hne with h | h
      · exact h (congrFun hEq 1)
      · exact h (congrFun hEq 2)
    · exfalso; rcases hne with h | h
      · exact h (congrFun hEq 2).symm
      · exact h (congrFun hEq 0).symm
    · rfl
  have hli := linearIndependent_of_joint_eigenvectors T χ vec hvec_ne hvec_eig hχ_inj
  have hle := hli.fintype_card_le_finrank
  simpa only [Fintype.card_fin] using hle

/-- Primitive cube root of unity in an algebraically closed field of characteristic zero. -/
private theorem exists_primitive_cube_root {K : Type} [Field K] [IsAlgClosed K] [CharZero K] :
    ∃ ω : K, ω ^ 3 = 1 ∧ 1 + ω + ω ^ 2 = 0 ∧ ω ≠ 1 ∧ ω ≠ 0 := by
  obtain ⟨ωu, hωu3, hωu_ne1, hωu_sum⟩ :=
    exists_nontrivial_root_of_unity (K := K) (by omega : 2 ≤ 3)
  refine ⟨(ωu : K), ?_, ?_, fun h => hωu_ne1 (Units.ext h), ωu.ne_zero⟩
  · simpa only [← Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hωu3
  · simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one] using hωu_sum

/-- Restricting a faithful representation of `A_{k+1}` (`k ≥ 3`) to the point-stabilizer `A_k`
yields a nontrivial representation of `A_k` on the same space. -/
private theorem exists_nontrivial_rep_alternatingGroup_of_succ {K : Type} [Field K]
    {V : Type} [AddCommGroup V] [Module K V] {k : ℕ} (hk : 3 ≤ k)
    {ρ : alternatingGroup (Fin (k + 1)) →* (V →ₗ[K] V)} (hinj : Function.Injective ρ) :
    ∃ ρ' : alternatingGroup (Fin k) →* (V →ₗ[K] V),
      ∃ g : alternatingGroup (Fin k), ρ' g ≠ LinearMap.id := by
  let T : Finset (Fin (k + 1)) := Finset.univ.erase (Fin.last k)
  have hT_card : #T = k := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  let e : Fin k ≃ T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hT_card)).symm
  let emb : alternatingGroup (Fin k) →* alternatingGroup (Fin (k + 1)) :=
    (alternatingGroup.ofSubtype T).comp (Equiv.altCongrHom e).toMonoidHom
  have hemb_inj : Function.Injective emb :=
    alternatingGroup.ofSubtype_injective.comp (Equiv.altCongrHom e).injective
  let c := threeCycleAlt (⟨0, by omega⟩ : Fin k) ⟨1, by omega⟩ ⟨2, by omega⟩
    (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
  refine ⟨ρ.comp emb, c, fun h1 => threeCycleAlt_ne_one
    (a := (⟨0, by omega⟩ : Fin k)) (b := ⟨1, by omega⟩) (c := ⟨2, by omega⟩)
    (fin_mk_ne (by omega)) (fin_mk_ne (by omega)) (fin_mk_ne (by omega)) ?_⟩
  have hEq : emb c = emb 1 := by
    rw [map_one]
    exact hinj (h1.trans (map_one ρ).symm)
  exact hemb_inj hEq

/-- Base case `n = 6`: every nontrivial representation of `A₆` has dimension at least `4`. -/
private theorem four_le_finrank_of_nontrivial_rep_A6 {K : Type} [Field K] [IsAlgClosed K]
    [CharZero K] {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (ρ : alternatingGroup (Fin 6) →* (V →ₗ[K] V))
    (hnt : ∃ g : alternatingGroup (Fin 6), ρ g ≠ LinearMap.id) :
    4 ≤ Module.finrank K V := by
  have hinj := injective_of_nontrivial_rep_alternatingGroup (by omega : 5 ≤ 6) ρ hnt
  by_contra hlt
  have hdim_le3 : Module.finrank K V ≤ 3 := by omega
  obtain ⟨ρ5, hnt5⟩ := exists_nontrivial_rep_alternatingGroup_of_succ (by omega : 3 ≤ 5) hinj
  have h3_le : 3 ≤ Module.finrank K V := three_le_finrank_of_nontrivial_rep_A5 ρ5 hnt5
  have hdim3 : Module.finrank K V = 3 := by omega
  obtain ⟨ω, hω3, hω_sum, hω_ne1, hω_ne0⟩ := exists_primitive_cube_root (K := K)
  let r : alternatingGroup (Fin 6) := threeCycleAlt (0 : Fin 6) 1 2 (by decide) (by decide)
  let u : alternatingGroup (Fin 6) := threeCycleAlt (3 : Fin 6) 4 5 (by decide) (by decide)
  have hr3 : r ^ 3 = 1 := threeCycleAlt_pow_three (by decide) (by decide) (by decide)
  have hu3 : u ^ 3 = 1 := threeCycleAlt_pow_three (by decide) (by decide) (by decide)
  have hru_comm : r * u = u * r := Subtype.ext (by decide)
  have hρr3 : (ρ r) ^ 3 = 1 := by rw [← map_pow, hr3, map_one]
  have hρu3 : (ρ u) ^ 3 = 1 := by rw [← map_pow, hu3, map_one]
  obtain ⟨hdim_r, _, _, _, _⟩ := order_three_eigenspace_decomp hρr3 hω3 hω_sum
  have hr_tc : r.val.IsThreeCycle := threeCycleAlt_isThreeCycle (by decide) (by decide) (by decide)
  have hu_tc : u.val.IsThreeCycle := threeCycleAlt_isThreeCycle (by decide) (by decide) (by decide)
  have hconj_ru : IsConj r u :=
    alternatingGroup.isThreeCycle_isConj
      (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega) hr_tc hu_tc
  have hdim_ω_eq := finrank_threeCycle_eigenspace_eq (by omega) ρ hr_tc hω3 hω_ne0
  have hr_ne1 : r ≠ 1 := threeCycleAlt_ne_one (by decide) (by decide) (by decide)
  have hdim_E1_lt3 : Module.finrank K (LinearMap.ker (ρ r - LinearMap.id)) < 3 := by
    have hlt := finrank_ker_sub_id_lt_of_injective hinj hr_ne1
    omega
  have hdim_1 : Module.finrank K (LinearMap.ker (ρ r - LinearMap.id)) = 1 := by omega
  have hdim_ω : Module.finrank K (LinearMap.ker (ρ r - ω • LinearMap.id)) = 1 := by omega
  have hdim_ω2 : Module.finrank K (LinearMap.ker (ρ r - ω ^ 2 • LinearMap.id)) = 1 := by omega
  obtain ⟨e0, he0_mem, he0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show LinearMap.ker (ρ r - LinearMap.id) ≠ ⊥ by
      intro hb; rw [hb, finrank_bot] at hdim_1; omega)
  obtain ⟨e1, he1_mem, he1_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show LinearMap.ker (ρ r - ω • LinearMap.id) ≠ ⊥ by
      intro hb; rw [hb, finrank_bot] at hdim_ω; omega)
  obtain ⟨e2, he2_mem, he2_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show LinearMap.ker (ρ r - ω ^ 2 • LinearMap.id) ≠ ⊥ by
      intro hb; rw [hb, finrank_bot] at hdim_ω2; omega)
  have he0_r : ρ r e0 = e0 := sub_eq_zero.mp (LinearMap.mem_ker.mp he0_mem)
  have he1_r : ρ r e1 = ω • e1 := sub_eq_zero.mp (LinearMap.mem_ker.mp he1_mem)
  have he2_r : ρ r e2 = ω ^ 2 • e2 := sub_eq_zero.mp (LinearMap.mem_ker.mp he2_mem)
  have hscale_1d : ∀ (W : Submodule K V) (v : V), Module.finrank K W = 1 → v ∈ W → v ≠ 0 →
      ∀ w ∈ W, ∃ c : K, w = c • v := by
    intro W v hW1 hv_mem hv_ne w hw_mem
    have hspan_le : Submodule.span K {v} ≤ W :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem)
    have hspan_eq : Submodule.span K {v} = W :=
      Submodule.eq_of_le_of_finrank_le hspan_le (by rw [finrank_span_singleton hv_ne, hW1])
    have hw_span : w ∈ Submodule.span K {v} := hspan_eq.symm ▸ hw_mem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw_span
    exact ⟨c, hc.symm⟩
  have hρu_pres : ∀ (μ : K) (v : V), ρ r v = μ • v → ρ r (ρ u v) = μ • ρ u v := by
    intro μ v hv
    rw [← mul_apply_eq_comp, ← map_mul, hru_comm, map_mul, mul_apply_eq_comp, hv, map_smul]
  have he0_u_mem : ρ u e0 ∈ LinearMap.ker (ρ r - LinearMap.id) := by
    have h1 := hρu_pres 1 e0 (by simpa only [one_smul] using he0_r)
    rw [one_smul] at h1
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr h1)
  obtain ⟨c0, hc0⟩ := hscale_1d _ e0 hdim_1 he0_mem he0_ne (ρ u e0) he0_u_mem
  obtain ⟨c1, hc1⟩ := hscale_1d _ e1 hdim_ω he1_mem he1_ne (ρ u e1)
    (LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hρu_pres ω e1 he1_r)))
  obtain ⟨c2, hc2⟩ := hscale_1d _ e2 hdim_ω2 he2_mem he2_ne (ρ u e2)
    (LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hρu_pres (ω ^ 2) e2 he2_r)))
  have hc_mem : ∀ (μ : K) (v : V), v ≠ 0 → ρ u v = μ • v → μ = 1 ∨ μ = ω ∨ μ = ω ^ 2 := by
    intro μ v hv hμ
    have h3v : μ ^ 3 • v = v := by
      have h1 := congrArg (fun L : V →ₗ[K] V => L v) hρu3
      simp only [pow_succ, pow_zero, one_mul, mul_apply_eq_comp, one_apply_eq_self, hμ,
        map_smul, smul_smul] at h1
      simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using h1
    have hμ3 : μ ^ 3 = 1 :=
      sub_eq_zero.mp ((smul_eq_zero.mp
        (by rw [sub_smul, one_smul, h3v, sub_self])).resolve_right hv)
    exact eq_one_or_omega_of_cube_eq_one hω3 hω_sum hμ3
  have hω2_ne1 : ω ^ 2 ≠ 1 := by
    intro h1
    have hω_eq : ω = -2 := by linear_combination hω_sum - h1
    have hpow : (-2 : K) ^ 2 = 1 := by rw [← hω_eq]; exact h1
    exact (by norm_num : (3 : K) ≠ 0) (by linear_combination hpow)
  have hω_ne_ω2 : ω ≠ ω ^ 2 := by
    intro hEq
    have hmul : ω * (ω - 1) = 0 := by linear_combination -hEq
    exact hω_ne1 (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hω_ne0))
  let vec : Fin 3 → V := ![e0, e1, e2]
  have hli : LinearIndependent K vec := by
    refine linearIndependent_of_joint_eigenvectors (fun _ : Unit => ρ r)
      (fun i _ => ![1, ω, ω ^ 2] i) vec ?_ ?_ ?_
    · intro i; match i with | 0 => exact he0_ne | 1 => exact he1_ne | 2 => exact he2_ne
    · intro i _; match i with
      | 0 => simpa only [vec, Matrix.cons_val_zero, one_smul] using he0_r
      | 1 => exact he1_r
      | 2 => exact he2_r
    · intro i j hEq
      have h := congrFun hEq ()
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd h.symm hω_ne1
      · exact absurd h.symm hω2_ne1
      · exact absurd h hω_ne1
      · rfl
      · exact absurd h hω_ne_ω2
      · exact absurd h hω2_ne1
      · exact absurd h.symm hω_ne_ω2
      · rfl
  have hspan : Submodule.span K (Set.range vec) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, hdim3])
  obtain ⟨su, hsu⟩ := hconj_ru
  have hdim_u_le1 : ∀ μ : K, μ = 1 ∨ μ = ω ∨ μ = ω ^ 2 →
      Module.finrank K (LinearMap.ker (ρ u - μ • LinearMap.id)) = 1 := by
    intro μ hμ
    have hsu_eq : (su : alternatingGroup (Fin 6)) * r * (su : alternatingGroup (Fin 6))⁻¹ = u := by
      rw [hsu.eq, mul_inv_cancel_right]
    rw [← finrank_eigenspace_conj_eq ρ hsu_eq μ]
    rcases hμ with h1 | h2 | h3
    · rw [h1, one_smul]; exact hdim_1
    · rw [h2]; exact hdim_ω
    · rw [h3]; exact hdim_ω2
  have hpair_ne : ∀ (i j : Fin 3) (μ : K), i ≠ j → (μ = 1 ∨ μ = ω ∨ μ = ω ^ 2) →
      ρ u (vec i) = μ • vec i → ρ u (vec j) = μ • vec j → False := by
    intro i j μ hij hμ hi hj
    let W2 := Submodule.span K ({vec i, vec j} : Set V)
    have hW2_le : W2 ≤ LinearMap.ker (ρ u - μ • LinearMap.id) := by
      rw [Submodule.span_le]
      rintro x (rfl | rfl)
      · exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr hi)
      · exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr hj)
    have hli2 : LinearIndependent K ![vec i, vec j] := by
      have hinj2 : Function.Injective ![i, j] := by
        intro a b hEq
        fin_cases a <;> fin_cases b
        · rfl
        · exact absurd hEq hij
        · exact absurd hEq.symm hij
        · rfl
      have hc := hli.comp ![i, j] hinj2
      have heq2 : vec ∘ ![i, j] = ![vec i, vec j] := by
        ext a; match a with | 0 => rfl | 1 => rfl
      rwa [heq2] at hc
    have hdim2 : Module.finrank K W2 = 2 := by
      have hset : Set.range ![vec i, vec j] = ({vec i, vec j} : Set V) := by
        ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨a, rfl⟩; match a with | 0 => exact Or.inl rfl | 1 => exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
      have hcard := finrank_span_eq_card hli2
      rw [hset, Fintype.card_fin] at hcard
      exact hcard
    have hle := Submodule.finrank_mono hW2_le
    rw [hdim2, hdim_u_le1 μ hμ] at hle
    omega
  have hlin_ext : ∀ (A B : V →ₗ[K] V), A e0 = B e0 → A e1 = B e1 → A e2 = B e2 → A = B := by
    intro A B h0 h1 h2
    apply LinearMap.ext_on hspan
    rintro _ ⟨i, rfl⟩
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
  have hnot_scalar : ∀ (g : alternatingGroup (Fin 6)) (c : K),
      ρ g = c • LinearMap.id →
      ∀ h : alternatingGroup (Fin 6), g * h = h * g := by
    intro g c hgc h
    apply hinj
    rw [map_mul, map_mul, hgc]
    ext v
    simp only [mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
  let htest : alternatingGroup (Fin 6) := threeCycleAlt (0 : Fin 6) 1 3 (by decide) (by decide)
  have hru_nc : r * u * htest ≠ htest * (r * u) := fun h => by
    have := congrArg (fun g : alternatingGroup (Fin 6) => g.val) h
    exact (by decide : (r * u * htest).val ≠ (htest * (r * u)).val) this
  have hrinvu_nc : r⁻¹ * u * htest ≠ htest * (r⁻¹ * u) := fun h => by
    have := congrArg (fun g : alternatingGroup (Fin 6) => g.val) h
    exact (by decide : (r⁻¹ * u * htest).val ≠ (htest * (r⁻¹ * u)).val) this
  have hr_ne_u : r ≠ u := fun h =>
    (by decide : r.val ≠ u.val) (congrArg Subtype.val h)
  have hr2_ne_u : r ^ 2 ≠ u := fun h =>
    (by decide : (r ^ 2).val ≠ u.val) (congrArg Subtype.val h)
  have hc0_m := hc_mem c0 e0 he0_ne hc0
  have hc1_m := hc_mem c1 e1 he1_ne hc1
  have hc2_m := hc_mem c2 e2 he2_ne hc2
  have h01 : c0 ≠ c1 := fun h => hpair_ne 0 1 c0 (by decide) hc0_m hc0 (h ▸ hc1)
  have h02 : c0 ≠ c2 := fun h => hpair_ne 0 2 c0 (by decide) hc0_m hc0 (h ▸ hc2)
  have h12 : c1 ≠ c2 := fun h => hpair_ne 1 2 c1 (by decide) hc1_m hc1 (h ▸ hc2)
  have he0_rinv : ρ r⁻¹ e0 = e0 := by
    have := congrArg (ρ r⁻¹) he0_r
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at this
    exact this.symm
  have he1_rinv : ρ r⁻¹ e1 = ω ^ 2 • e1 := by
    have := congrArg (ρ r⁻¹) he1_r
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self,
      map_smul] at this
    have h2 := congrArg (fun x => ω ^ 2 • x) this
    rw [smul_smul, show ω ^ 2 * ω = 1 by linear_combination hω3, one_smul] at h2
    exact h2.symm
  have he2_rinv : ρ r⁻¹ e2 = ω • e2 := by
    have := congrArg (ρ r⁻¹) he2_r
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self,
      map_smul] at this
    have h2 := congrArg (fun x => ω • x) this
    rw [smul_smul, show ω * ω ^ 2 = 1 by linear_combination hω3, one_smul] at h2
    exact h2.symm
  rcases hc0_m with hc0e | hc0e | hc0e <;> subst c0 <;>
    rcases hc1_m with hc1e | hc1e | hc1e <;> subst c1 <;>
    rcases hc2_m with hc2e | hc2e | hc2e <;> subst c2
  all_goals try exact h01 rfl
  all_goals try exact h02 rfl
  all_goals try exact h12 rfl
  · exact hr_ne_u (hinj (hlin_ext (ρ r) (ρ u) (by rw [he0_r, hc0, one_smul])
      (by rw [he1_r, hc1]) (by rw [he2_r, hc2])))
  · have hEq : ρ (r ^ 2) = ρ u := hlin_ext _ _
      (by rw [sq, map_mul, mul_apply_eq_comp, he0_r, he0_r, hc0, one_smul])
      (by rw [sq, map_mul, mul_apply_eq_comp, he1_r, map_smul, he1_r, smul_smul, ← sq, hc1])
      (by rw [sq, map_mul, mul_apply_eq_comp, he2_r, map_smul, he2_r, smul_smul, hc2]; congr 1
          linear_combination ω * hω3)
    exact hr2_ne_u (hinj hEq)
  · have hEq : ρ (r * u) = ω • LinearMap.id := hlin_ext _ _
      (by rw [map_mul, mul_apply_eq_comp, hc0, map_smul, he0_r]; rfl)
      (by rw [map_mul, mul_apply_eq_comp, hc1, one_smul, he1_r]; rfl)
      (by rw [map_mul, mul_apply_eq_comp, hc2, map_smul, he2_r, smul_smul]
          change (ω ^ 2 * ω ^ 2) • e2 = ω • e2; congr 1; linear_combination ω * hω3)
    exact hru_nc (hnot_scalar (r * u) ω hEq htest)
  · have hEq : ρ (r⁻¹ * u) = ω • LinearMap.id := hlin_ext _ _
      (by rw [map_mul, mul_apply_eq_comp, hc0, map_smul, he0_rinv]; rfl)
      (by rw [map_mul, mul_apply_eq_comp, hc1, map_smul, he1_rinv, smul_smul]
          change (ω ^ 2 * ω ^ 2) • e1 = ω • e1; congr 1; linear_combination ω * hω3)
      (by rw [map_mul, mul_apply_eq_comp, hc2, one_smul, he2_rinv]; rfl)
    exact hrinvu_nc (hnot_scalar (r⁻¹ * u) ω hEq htest)
  · have hEq : ρ (r⁻¹ * u) = ω ^ 2 • LinearMap.id := hlin_ext _ _
      (by rw [map_mul, mul_apply_eq_comp, hc0, map_smul, he0_rinv]; rfl)
      (by rw [map_mul, mul_apply_eq_comp, hc1, one_smul, he1_rinv]; rfl)
      (by rw [map_mul, mul_apply_eq_comp, hc2, map_smul, he2_rinv, smul_smul, ← sq]; rfl)
    exact hrinvu_nc (hnot_scalar (r⁻¹ * u) (ω ^ 2) hEq htest)
  · have hEq : ρ (r * u) = ω ^ 2 • LinearMap.id := hlin_ext _ _
      (by rw [map_mul, mul_apply_eq_comp, hc0, map_smul, he0_r]; rfl)
      (by rw [map_mul, mul_apply_eq_comp, hc1, map_smul, he1_r, smul_smul, ← sq]; rfl)
      (by rw [map_mul, mul_apply_eq_comp, hc2, one_smul, he2_r]; rfl)
    exact hru_nc (hnot_scalar (r * u) (ω ^ 2) hEq htest)

/-- Base case `n = 7`: every nontrivial representation of `A₇` has dimension at least `5`. -/
private theorem five_le_finrank_of_nontrivial_rep_A7 {K : Type} [Field K] [IsAlgClosed K]
    [CharZero K] {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (ρ : alternatingGroup (Fin 7) →* (V →ₗ[K] V))
    (hnt : ∃ g : alternatingGroup (Fin 7), ρ g ≠ LinearMap.id) :
    5 ≤ Module.finrank K V := by
  have hinj := injective_of_nontrivial_rep_alternatingGroup (by omega : 5 ≤ 7) ρ hnt
  by_contra hlt
  have hdim_le4 : Module.finrank K V ≤ 4 := by omega
  obtain ⟨ρ6, hnt6⟩ := exists_nontrivial_rep_alternatingGroup_of_succ (by omega : 3 ≤ 6) hinj
  have h4_le : 4 ≤ Module.finrank K V := four_le_finrank_of_nontrivial_rep_A6 ρ6 hnt6
  have hdim4 : Module.finrank K V = 4 := by omega
  obtain ⟨ω, hω3, hω_sum, _, hω_ne0⟩ := exists_primitive_cube_root (K := K)
  let c : alternatingGroup (Fin 7) := threeCycleAlt (0 : Fin 7) 1 2 (by decide) (by decide)
  have hc3 : c ^ 3 = 1 := threeCycleAlt_pow_three (by decide) (by decide) (by decide)
  have hρc3 : (ρ c) ^ 3 = 1 := by rw [← map_pow, hc3, map_one]
  obtain ⟨hdim_c, _, _, _, _⟩ := order_three_eigenspace_decomp hρc3 hω3 hω_sum
  have hc_tc : c.val.IsThreeCycle := threeCycleAlt_isThreeCycle (by decide) (by decide) (by decide)
  have hdim_ω_eq := finrank_threeCycle_eigenspace_eq (by omega) ρ hc_tc hω3 hω_ne0
  have hc_ne1 : c ≠ 1 := threeCycleAlt_ne_one (by decide) (by decide) (by decide)
  have hdim_E1_lt4 : Module.finrank K (LinearMap.ker (ρ c - LinearMap.id)) < 4 := by
    have hlt := finrank_ker_sub_id_lt_of_injective hinj hc_ne1
    omega
  have hdim_E1_le2 : Module.finrank K (LinearMap.ker (ρ c - LinearMap.id)) ≤ 2 := by omega
  have hdim_Eω_le2 : Module.finrank K (LinearMap.ker (ρ c - ω • LinearMap.id)) ≤ 2 := by omega
  have hdim_Eω2_le2 : Module.finrank K (LinearMap.ker (ρ c - ω ^ 2 • LinearMap.id)) ≤ 2 := by omega
  let v1 : alternatingGroup (Fin 7) :=
    ⟨Equiv.swap 3 4 * Equiv.swap 5 6, Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
      ⟨3, 4, by decide, rfl⟩ ⟨5, 6, by decide, rfl⟩⟩
  let v2 : alternatingGroup (Fin 7) :=
    ⟨Equiv.swap 3 5 * Equiv.swap 4 6, Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
      ⟨3, 5, by decide, rfl⟩ ⟨4, 6, by decide, rfl⟩⟩
  let v3 : alternatingGroup (Fin 7) :=
    ⟨Equiv.swap 3 6 * Equiv.swap 4 5, Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
      ⟨3, 6, by decide, rfl⟩ ⟨4, 5, by decide, rfl⟩⟩
  let τ : alternatingGroup (Fin 7) := threeCycleAlt (3 : Fin 7) 4 5 (by decide) (by decide)
  have hv1_comm : v1 * c = c * v1 := Subtype.ext (by decide)
  have hv2_comm : v2 * c = c * v2 := Subtype.ext (by decide)
  have hv3_comm : v3 * c = c * v3 := Subtype.ext (by decide)
  have hτ_comm : τ * c = c * τ := Subtype.ext (by decide)
  have hv1_sq : v1 * v1 = 1 := Subtype.ext (by decide)
  have hv12_eq : v1 * v2 = v3 := Subtype.ext (by decide)
  have hτ_v1 : τ * v1 * τ⁻¹ = v3 := Subtype.ext (by decide)
  have hτ_v3 : τ * v3 * τ⁻¹ = v2 := Subtype.ext (by decide)
  have hτ_v2 : τ * v2 * τ⁻¹ = v1 := Subtype.ext (by decide)
  have hv1_is_comm : v1 = τ * v3 * τ⁻¹ * v3 := Subtype.ext (by decide)
  have hv1_ne1 : v1 ≠ 1 := fun h => by
    have h3 := congrArg (fun g : alternatingGroup (Fin 7) => g.val 3) h
    exact (by decide : (4 : Fin 7) ≠ 3) h3
  have hv1_triv_on : ∀ (U : Submodule K V), Module.finrank K U ≤ 2 →
      (∀ u ∈ U, ρ v1 u ∈ U) → (∀ u ∈ U, ρ v2 u ∈ U) →
      (∀ u ∈ U, ρ v3 u ∈ U) → (∀ u ∈ U, ρ τ u ∈ U) → (∀ u ∈ U, ρ τ⁻¹ u ∈ U) →
      ∀ u ∈ U, ρ v1 u = u := by
    intro U hU_dim hU1 hU2 hU3 hUτ hUτi
    let A1 : U →ₗ[K] U := (ρ v1).restrict hU1
    let A2 : U →ₗ[K] U := (ρ v2).restrict hU2
    let A3 : U →ₗ[K] U := (ρ v3).restrict hU3
    let B : U →ₗ[K] U := (ρ τ).restrict hUτ
    let Bi : U →ₗ[K] U := (ρ τ⁻¹).restrict hUτi
    have hA1_sq : ∀ x : U, A1 (A1 x) = x := fun x => Subtype.ext (by
      change ρ v1 (ρ v1 x.val) = x.val
      rw [← mul_apply_eq_comp, ← map_mul, hv1_sq, map_one, one_apply_eq_self])
    have hA1_comm : A1 = B * A3 * Bi * A3 := by
      ext x
      change ρ v1 x.val = ρ τ (ρ v3 (ρ τ⁻¹ (ρ v3 x.val)))
      calc
        ρ v1 x.val = ρ (τ * v3 * τ⁻¹ * v3) x.val := by rw [← hv1_is_comm]
        _ = ρ τ (ρ v3 (ρ τ⁻¹ (ρ v3 x.val))) := by simp only [map_mul, mul_apply_eq_comp]
    have hBBi : B * Bi = 1 := by
      ext x; change ρ τ (ρ τ⁻¹ x.val) = x.val
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    have hA3_sq : A3 * A3 = 1 := by
      have hv3_sq : v3 * v3 = 1 := Subtype.ext (by decide)
      ext x; change ρ v3 (ρ v3 x.val) = x.val
      rw [← mul_apply_eq_comp, ← map_mul, hv3_sq, map_one, one_apply_eq_self]
    let Ep := LinearMap.ker (A1 - LinearMap.id)
    let Em := LinearMap.ker (A1 + LinearMap.id)
    have hcompl : IsCompl Ep Em := by
      rw [isCompl_iff, disjoint_iff, codisjoint_iff]
      constructor
      · rw [Submodule.eq_bot_iff]
        rintro x ⟨hxp, hxm⟩
        have hp : A1 x = x := sub_eq_zero.mp (LinearMap.mem_ker.mp hxp)
        have hm : A1 x = -x := eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp hxm)
        have h2x : (2 : K) • x = 0 := by
          rw [two_smul]
          calc x + x = x + (-x) := by rw [← hm, hp]
            _ = 0 := add_neg_cancel _
        exact (smul_eq_zero.mp h2x).resolve_left two_ne_zero
      · rw [eq_top_iff]
        intro x _
        have hsum : (2 : K)⁻¹ • (x + A1 x) + (2 : K)⁻¹ • (x - A1 x) = x := by
          rw [← smul_add, show (x + A1 x) + (x - A1 x) = (2 : K) • x by
            rw [two_smul]; abel, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
        rw [← hsum]
        refine Submodule.add_mem_sup ?_ ?_
        · rw [LinearMap.mem_ker]; change A1 ((2 : K)⁻¹ • (x + A1 x)) - (2 : K)⁻¹ • (x + A1 x) = 0
          rw [map_smul, map_add, hA1_sq, add_comm (A1 x) x, sub_self]
        · rw [LinearMap.mem_ker]; change A1 ((2 : K)⁻¹ • (x - A1 x)) + (2 : K)⁻¹ • (x - A1 x) = 0
          rw [map_smul, map_sub, hA1_sq, ← smul_add, sub_add_sub_cancel', sub_self, smul_zero]
    let bp := Module.finBasis K Ep
    let bm := Module.finBasis K Em
    let eU := Submodule.prodEquivOfIsCompl Ep Em hcompl
    let b := (bp.prod bm).map eU
    have hdet1 : (LinearMap.toMatrix b b A1).det = 1 := by
      have hBdet : (LinearMap.toMatrix b b B).det * (LinearMap.toMatrix b b Bi).det = 1 := by
        rw [← Matrix.det_mul, ← LinearMap.toMatrix_mul, hBBi, LinearMap.toMatrix_one,
          Matrix.det_one]
      have hA3det : (LinearMap.toMatrix b b A3).det * (LinearMap.toMatrix b b A3).det = 1 := by
        rw [← Matrix.det_mul, ← LinearMap.toMatrix_mul, hA3_sq, LinearMap.toMatrix_one,
          Matrix.det_one]
      rw [hA1_comm, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul,
        Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
      calc
        (LinearMap.toMatrix b b B).det * (LinearMap.toMatrix b b A3).det *
            (LinearMap.toMatrix b b Bi).det * (LinearMap.toMatrix b b A3).det
          = ((LinearMap.toMatrix b b B).det * (LinearMap.toMatrix b b Bi).det) *
            ((LinearMap.toMatrix b b A3).det * (LinearMap.toMatrix b b A3).det) := by ring
        _ = 1 := by rw [hBdet, hA3det, mul_one]
    have hmat_diag : LinearMap.toMatrix b b A1 =
        Matrix.diagonal (Sum.elim (fun _ => (1 : K)) (fun _ => (-1 : K))) := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      have hbj : A1 (b j) = Sum.elim (fun _ => (1 : K)) (fun _ => (-1 : K)) j • b j := by
        cases j with
        | inl j1 =>
          have hj : A1 (bp j1).val = (bp j1).val :=
            sub_eq_zero.mp (LinearMap.mem_ker.mp (bp j1).property)
          have hb_eq : b (Sum.inl j1) = (bp j1).val := by
            dsimp only [b, eU]
            rw [Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply,
              LinearMap.inl_apply, prodEquivOfIsCompl_apply_eq]
            simp only [ZeroMemClass.coe_zero, add_zero]
          rw [hb_eq, Sum.elim_inl, one_smul]
          exact hj
        | inr j2 =>
          have hj : A1 (bm j2).val = -(bm j2).val :=
            eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp (bm j2).property)
          have hb_eq : b (Sum.inr j2) = (bm j2).val := by
            dsimp only [b, eU]
            rw [Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply,
              LinearMap.inr_apply, prodEquivOfIsCompl_apply_eq]
            simp only [ZeroMemClass.coe_zero, zero_add]
          rw [hb_eq, Sum.elim_inr, neg_smul, one_smul]
          exact hj
      rw [hbj, map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
        smul_eq_mul]
      by_cases hij : j = i
      · subst hij; simp only [ite_true, mul_one, Matrix.diagonal_apply_eq]
      · simp only [hij, ite_false, mul_zero, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
    have hdet_pow : (LinearMap.toMatrix b b A1).det = (-1 : K) ^ Module.finrank K Em := by
      rw [hmat_diag, Matrix.det_diagonal, Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one, one_mul, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    have hdim_sum : Module.finrank K Ep + Module.finrank K Em = Module.finrank K U := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq Ep Em
      rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h1
      exact h1.symm
    have hEm_ne1 : Module.finrank K Em ≠ 1 := by
      intro h1
      have hneg1 : (-1 : K) = 1 := by
        calc
          (-1 : K) = (-1 : K) ^ 1 := (pow_one _).symm
          _ = (-1 : K) ^ Module.finrank K Em := by rw [h1]
          _ = (LinearMap.toMatrix b b A1).det := hdet_pow.symm
          _ = 1 := hdet1
      exact (by norm_num : (2 : K) ≠ 0) (by linear_combination -hneg1)
    have hEm_0_or_2 : Module.finrank K Em = 0 ∨ Module.finrank K Ep = 0 := by omega
    rcases hEm_0_or_2 with hEm0 | hEp0
    · have hEp_top : Ep = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
      intro u hu
      have hmem : (⟨u, hu⟩ : U) ∈ Ep := hEp_top ▸ Submodule.mem_top
      exact congrArg Subtype.val (sub_eq_zero.mp (LinearMap.mem_ker.mp hmem))
    · have hEm_top : Em = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
      have hA1_neg : ∀ x : U, A1 x = -x := fun x =>
        eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp (hEm_top ▸ Submodule.mem_top))
      have hconj_neg : ∀ {g h : alternatingGroup (Fin 7)}, τ * g * τ⁻¹ = h →
          (∀ u ∈ U, ρ g u = -u) → ∀ u ∈ U, ρ h u = -u := by
        intro g h hgh hg u hu
        have h1 : ρ h u = ρ τ (ρ g (ρ τ⁻¹ u)) := by
          rw [← hgh, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
        rw [h1, hg _ (hUτi u hu), map_neg, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel,
          map_one, one_apply_eq_self]
      have hv1_neg : ∀ u ∈ U, ρ v1 u = -u := fun u hu =>
        congrArg Subtype.val (hA1_neg ⟨u, hu⟩)
      have hv3_neg : ∀ u ∈ U, ρ v3 u = -u := hconj_neg hτ_v1 hv1_neg
      have hv2_neg : ∀ u ∈ U, ρ v2 u = -u := hconj_neg hτ_v3 hv3_neg
      intro u hu
      have h3eq : ρ v3 u = u := by
        rw [← hv12_eq, map_mul, mul_apply_eq_comp, hv2_neg u hu, map_neg, hv1_neg u hu, neg_neg]
      have h3neg : ρ v3 u = -u := hv3_neg u hu
      have hu0 : u = 0 := by
        have h2u : (2 : K) • u = 0 := by
          rw [two_smul]
          calc u + u = u + (-u) := by rw [← h3neg, h3eq]
            _ = 0 := add_neg_cancel _
        exact (smul_eq_zero.mp h2u).resolve_left two_ne_zero
      rw [hu0, map_zero]
  have hpres : ∀ (g : alternatingGroup (Fin 7)) (μ : K), g * c = c * g →
      ∀ v ∈ LinearMap.ker (ρ c - μ • LinearMap.id),
      ρ g v ∈ LinearMap.ker (ρ c - μ • LinearMap.id) := by
    intro g μ hgc v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have hcv : ρ c v = μ • v := sub_eq_zero.mp hv
    change ρ c (ρ g v) - μ • ρ g v = 0
    rw [sub_eq_zero, ← mul_apply_eq_comp, ← map_mul, ← hgc, map_mul, mul_apply_eq_comp, hcv,
      map_smul]
  have hτi_comm : τ⁻¹ * c = c * τ⁻¹ := by
    have := congrArg (fun x => τ⁻¹ * x * τ⁻¹) hτ_comm
    simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one] using this.symm
  have hv1_E1 : ∀ v ∈ LinearMap.ker (ρ c - LinearMap.id), ρ v1 v = v := by
    have h1 : LinearMap.ker (ρ c - LinearMap.id) =
        LinearMap.ker (ρ c - (1 : K) • LinearMap.id) := by
      simp only [one_smul]
    rw [h1]
    exact hv1_triv_on _ (by rwa [← h1]) (hpres v1 1 hv1_comm) (hpres v2 1 hv2_comm)
      (hpres v3 1 hv3_comm) (hpres τ 1 hτ_comm) (hpres τ⁻¹ 1 hτi_comm)
  have hv1_Eω : ∀ v ∈ LinearMap.ker (ρ c - ω • LinearMap.id), ρ v1 v = v :=
    hv1_triv_on _ hdim_Eω_le2 (hpres v1 ω hv1_comm) (hpres v2 ω hv2_comm)
      (hpres v3 ω hv3_comm) (hpres τ ω hτ_comm) (hpres τ⁻¹ ω hτi_comm)
  have hv1_Eω2 : ∀ v ∈ LinearMap.ker (ρ c - ω ^ 2 • LinearMap.id), ρ v1 v = v :=
    hv1_triv_on _ hdim_Eω2_le2 (hpres v1 (ω ^ 2) hv1_comm) (hpres v2 (ω ^ 2) hv2_comm)
      (hpres v3 (ω ^ 2) hv3_comm) (hpres τ (ω ^ 2) hτ_comm) (hpres τ⁻¹ (ω ^ 2) hτi_comm)
  -- Since V = E1 ⊕ Eω ⊕ Eω2, ρ v1 = id, contradicting faithfulness!
  have hsup_top : LinearMap.ker (ρ c - LinearMap.id) ⊔
      LinearMap.range (ρ c - LinearMap.id) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    obtain ⟨hdimV, _, _, hinf1, hdimr⟩ := order_three_eigenspace_decomp hρc3 hω3 hω_sum
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.ker (ρ c - LinearMap.id)) (LinearMap.range (ρ c - LinearMap.id))
    rw [hinf1, finrank_bot, add_zero, hdimr] at h1
    omega
  have hv1_id : ρ v1 = LinearMap.id := by
    ext v
    have hv_mem : v ∈ LinearMap.ker (ρ c - LinearMap.id) ⊔ LinearMap.range (ρ c - LinearMap.id) :=
      hsup_top ▸ Submodule.mem_top
    obtain ⟨v_1, hv_1, v_r, hv_r, rfl⟩ := Submodule.mem_sup.mp hv_mem
    obtain ⟨_, hrange, _, _, _⟩ := order_three_eigenspace_decomp hρc3 hω3 hω_sum
    rw [hrange] at hv_r
    obtain ⟨v_ω, hv_ω, v_ω2, hv_ω2, rfl⟩ := Submodule.mem_sup.mp hv_r
    simp only [map_add, hv1_E1 v_1 hv_1, hv1_Eω v_ω hv_ω, hv1_Eω2 v_ω2 hv_ω2, LinearMap.id_apply]
  exact hv1_ne1 (hinj (hv1_id.trans (map_one ρ).symm))

/-- In `alternatingGroup (Fin 5)`, the three 3-cycles `(0 1 2)`, `(0 1 3)`, `(0 1 4)` generate
the entire group `A₅`. -/
private theorem closure_three_3cycles_eq_top_A5 :
    Subgroup.closure
      ({threeCycleAlt (0 : Fin 5) 1 2 (by decide) (by decide),
        threeCycleAlt (0 : Fin 5) 1 3 (by decide) (by decide),
        threeCycleAlt (0 : Fin 5) 1 4 (by decide) (by decide)} :
        Set (alternatingGroup (Fin 5))) = ⊤ := by
  let r2 := threeCycleAlt (0 : Fin 5) 1 2 (by decide) (by decide)
  let r3 := threeCycleAlt (0 : Fin 5) 1 3 (by decide) (by decide)
  let r4 := threeCycleAlt (0 : Fin 5) 1 4 (by decide) (by decide)
  let K0 := Subgroup.closure ({r2, r3, r4} : Set (alternatingGroup (Fin 5)))
  have hr2 : r2 ∈ K0 := Subgroup.subset_closure (by simp only [Set.mem_insert_iff, true_or])
  have hr3 : r3 ∈ K0 :=
    Subgroup.subset_closure (by simp only [Set.mem_insert_iff, true_or, or_true])
  have hr4 : r4 ∈ K0 :=
    Subgroup.subset_closure (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_true])
  have hinv_mem : ∀ {g : alternatingGroup (Fin 5)}, g ∈ K0 → g⁻¹ ∈ K0 := fun hg => K0.inv_mem hg
  have hmul_mem : ∀ {a b : alternatingGroup (Fin 5)}, a ∈ K0 → b ∈ K0 → a * b ∈ K0 :=
    fun ha hb => K0.mul_mem ha hb
  have htc_mem : ∀ g : alternatingGroup (Fin 5), g.val.IsThreeCycle → g ∈ K0 := by
    intro g hg
    have hne : g.val.support.Nonempty := Finset.card_pos.mp (by rw [hg.card_support]; omega)
    obtain ⟨a, ha_mem⟩ := hne
    let b := g.val a
    let c := g.val b
    have hsupp : g.val.support = {a, b, c} := hg.support_eq_iff_mem_support.mpr ha_mem
    have hnodup : [a, b, c].Nodup := hg.nodup_iff_mem_support.mpr ha_mem
    have hab : a ≠ b := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
      exact hnodup.left.left
    have hac : a ≠ c := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
      exact hnodup.left.right
    have hbc : b ≠ c := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
      exact hnodup.right.left
    have hgc : g.val c = a := by
      have hord3 : g.val ^ 3 = 1 := by rw [← hg.orderOf, pow_orderOf_eq_one]
      have h1 := congrArg (fun p : Equiv.Perm (Fin 5) => p a) hord3
      simpa only [pow_succ, pow_zero, one_mul, Equiv.Perm.coe_mul, Equiv.Perm.coe_one,
        Function.comp_apply, id_eq, b, c] using h1
    have hg_eq : g = threeCycleAlt a b c hab hbc := by
      apply Subtype.ext; apply Equiv.ext; intro x
      by_cases hxa : x = a
      · subst hxa; exact (threeCycleAlt_apply_a hab hac hbc).symm
      · by_cases hxb : x = b
        · subst hxb; exact (threeCycleAlt_apply_b hab hac hbc).symm
        · by_cases hxc : x = c
          · subst hxc; rw [hgc, threeCycleAlt_apply_c hab hbc]
          · have hxnot : x ∉ g.val.support := by
              rw [hsupp]
              simp only [Finset.mem_insert, Finset.mem_singleton, hxa, hxb, hxc, or_self,
                not_false_eq_true]
            rw [Equiv.Perm.notMem_support.mp hxnot, threeCycleAlt_apply_other hab hbc hxa hxb hxc]
    rw [hg_eq]
    have hr : ∀ (x : Fin 5) (_ : x ≠ 0) (hx1 : x ≠ 1),
        threeCycleAlt 0 1 x (by decide) hx1.symm ∈ K0 := by
      intro x hx0 hx1
      fin_cases x
      · exact absurd rfl hx0
      · exact absurd rfl hx1
      · exact hr2
      · exact hr3
      · exact hr4
    have h0jk : ∀ (j k : Fin 5) (hj0 : j ≠ 0) (hj1 : j ≠ 1) (hk0 : k ≠ 0) (hk1 : k ≠ 1)
        (hjk : j ≠ k), threeCycleAlt 0 j k hj0.symm hjk ∈ K0 := by
      intro j k hj0 hj1 hk0 hk1 hjk
      have hconj : (threeCycleAlt 0 1 k (by decide) hk1.symm)⁻¹ *
          threeCycleAlt 0 1 j (by decide) hj1.symm *
          threeCycleAlt 0 1 k (by decide) hk1.symm =
          threeCycleAlt 0 j k hj0.symm hjk := by
        have h1 : (threeCycleAlt 0 1 k (by decide) hk1.symm)⁻¹ *
            threeCycleAlt 0 1 j (by decide) hj1.symm *
            ((threeCycleAlt 0 1 k (by decide) hk1.symm)⁻¹)⁻¹ =
            threeCycleAlt 0 j k hj0.symm hjk := by
          rw [threeCycleAlt_conj _ (by decide) hj0.symm hj1.symm]
          have h0 : ((threeCycleAlt 0 1 k (by decide) hk1.symm)⁻¹).val 0 = k :=
            Equiv.Perm.inv_eq_iff_eq.mpr (threeCycleAlt_apply_c (by decide) hk1.symm).symm
          have h1' : ((threeCycleAlt 0 1 k (by decide) hk1.symm)⁻¹).val 1 = 0 :=
            Equiv.Perm.inv_eq_iff_eq.mpr (threeCycleAlt_apply_a (by decide) hk0.symm hk1.symm).symm
          have hj' : ((threeCycleAlt 0 1 k (by decide) hk1.symm)⁻¹).val j = j :=
            Equiv.Perm.inv_eq_iff_eq.mpr
              (threeCycleAlt_apply_other (by decide) hk1.symm hj0 hj1 hjk).symm
          apply Subtype.ext; apply Equiv.ext; intro x
          let gkinv := (threeCycleAlt 0 1 k (by decide) hk1.symm)⁻¹
          have hkeq : (threeCycleAlt (gkinv.val 0) (gkinv.val 1) (gkinv.val j)
              (gkinv.val.injective.ne (by decide)) (gkinv.val.injective.ne hj1.symm)).val =
              (threeCycleAlt k 0 j hk0 hj0.symm).val := by
            change Equiv.swap (gkinv.val 0) (gkinv.val 1) * Equiv.swap (gkinv.val 1) (gkinv.val j) =
              Equiv.swap k 0 * Equiv.swap 0 j
            rw [h0, h1', hj']
          change (threeCycleAlt (gkinv.val 0) (gkinv.val 1) (gkinv.val j)
            (gkinv.val.injective.ne (by decide)) (gkinv.val.injective.ne hj1.symm)).val x = _
          rw [hkeq]
          by_cases hxa : x = 0
          · subst hxa
            rw [threeCycleAlt_apply_b hk0 hjk.symm hj0.symm,
              threeCycleAlt_apply_a hj0.symm hk0.symm hjk]
          · by_cases hxj : x = j
            · subst hxj
              rw [threeCycleAlt_apply_c hk0 hj0.symm,
                threeCycleAlt_apply_b hj0.symm hk0.symm hjk]
            · by_cases hxk : x = k
              · subst hxk
                rw [threeCycleAlt_apply_a hk0 hjk.symm hj0.symm,
                  threeCycleAlt_apply_c hj0.symm hjk]
              · rw [threeCycleAlt_apply_other hk0 hj0.symm hxk hxa hxj,
                  threeCycleAlt_apply_other hj0.symm hjk hxa hxj hxk]
        simpa only [inv_inv] using h1
      rw [← hconj]
      exact hmul_mem (hmul_mem (hinv_mem (hr k hk0 hk1)) (hr j hj0 hj1)) (hr k hk0 hk1)
    have h1kj : ∀ (j k : Fin 5) (hj0 : j ≠ 0) (hj1 : j ≠ 1) (hk0 : k ≠ 0) (hk1 : k ≠ 1)
        (hjk : j ≠ k), threeCycleAlt 1 k j hk1.symm hjk.symm ∈ K0 := by
      intro j k hj0 hj1 hk0 hk1 hjk
      have hconj : threeCycleAlt 0 1 k (by decide) hk1.symm *
          threeCycleAlt 0 1 j (by decide) hj1.symm *
          (threeCycleAlt 0 1 k (by decide) hk1.symm)⁻¹ =
          threeCycleAlt 1 k j hk1.symm hjk.symm := by
        rw [threeCycleAlt_conj _ (by decide) hj0.symm hj1.symm]
        have h0 : (threeCycleAlt 0 1 k (by decide) hk1.symm).val 0 = 1 :=
          threeCycleAlt_apply_a (by decide) hk0.symm hk1.symm
        have h1' : (threeCycleAlt 0 1 k (by decide) hk1.symm).val 1 = k :=
          threeCycleAlt_apply_b (by decide) hk0.symm hk1.symm
        have hj' : (threeCycleAlt 0 1 k (by decide) hk1.symm).val j = j :=
          threeCycleAlt_apply_other (by decide) hk1.symm hj0 hj1 hjk
        apply Subtype.ext
        change Equiv.swap _ _ * Equiv.swap _ _ = Equiv.swap 1 k * Equiv.swap k j
        rw [h0, h1', hj']
      rw [← hconj]
      exact hmul_mem (hmul_mem (hr k hk0 hk1) (hr j hj0 hj1)) (hinv_mem (hr k hk0 hk1))
    have h234 : threeCycleAlt (2 : Fin 5) 3 4 (by decide) (by decide) ∈ K0 := by
      have h034 : threeCycleAlt (0 : Fin 5) 3 4 (by decide) (by decide) ∈ K0 :=
        h0jk 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      have hconj : r2⁻¹ * threeCycleAlt (0 : Fin 5) 3 4 (by decide) (by decide) * r2 =
          threeCycleAlt (2 : Fin 5) 3 4 (by decide) (by decide) := Subtype.ext (by decide)
      rw [← hconj]
      exact hmul_mem (hmul_mem (hinv_mem hr2) h034) hr2
    have h243 : threeCycleAlt (2 : Fin 5) 4 3 (by decide) (by decide) ∈ K0 := by
      have hinv : (threeCycleAlt (2 : Fin 5) 3 4 (by decide) (by decide))⁻¹ =
          threeCycleAlt (2 : Fin 5) 4 3 (by decide) (by decide) := Subtype.ext (by decide)
      rw [← hinv]
      exact hinv_mem h234
    have hmem_eq : ∀ {a' b' c' : Fin 5} {hab' : a' ≠ b'} {hbc' : b' ≠ c'}
        {y : alternatingGroup (Fin 5)},
        y ∈ K0 → Equiv.swap a' b' * Equiv.swap b' c' = y.val →
        threeCycleAlt a' b' c' hab' hbc' ∈ K0 := by
      intro a' b' c' hab' hbc' y hy h
      have heq : threeCycleAlt a' b' c' hab' hbc' = y := Subtype.ext h
      rwa [heq]
    have htriple : ∀ (a' b' c' : Fin 5) (hab' : a' ≠ b') (hac' : a' ≠ c') (hbc' : b' ≠ c'),
        threeCycleAlt a' b' c' hab' hbc' ∈ K0 := by
      intro a' b' c' hab' hac' hbc'
      fin_cases a' <;> fin_cases b' <;> fin_cases c'
      all_goals first
        | exact absurd rfl hab'
        | exact absurd rfl hac'
        | exact absurd rfl hbc'
        | exact hmem_eq hr2 (by decide)
        | exact hmem_eq hr3 (by decide)
        | exact hmem_eq hr4 (by decide)
        | exact hmem_eq (hinv_mem hr2) (by decide)
        | exact hmem_eq (hinv_mem hr3) (by decide)
        | exact hmem_eq (hinv_mem hr4) (by decide)
        | exact hmem_eq (h0jk 2 3 (by decide) (by decide) (by decide) (by decide) (by decide))
            (by decide)
        | exact hmem_eq (h0jk 3 2 (by decide) (by decide) (by decide) (by decide) (by decide))
            (by decide)
        | exact hmem_eq (h0jk 2 4 (by decide) (by decide) (by decide) (by decide) (by decide))
            (by decide)
        | exact hmem_eq (h0jk 4 2 (by decide) (by decide) (by decide) (by decide) (by decide))
            (by decide)
        | exact hmem_eq (h0jk 3 4 (by decide) (by decide) (by decide) (by decide) (by decide))
            (by decide)
        | exact hmem_eq (h0jk 4 3 (by decide) (by decide) (by decide) (by decide) (by decide))
            (by decide)
        | exact hmem_eq (h1kj 3 2 (by decide) (by decide) (by decide) (by decide) (by decide))
            (by decide)
        | exact hmem_eq (h1kj 2 3 (by decide) (by decide) (by decide) (by decide) (by decide))
            (by decide)
        | exact hmem_eq (h1kj 4 2 (by decide) (by decide) (by decide) (by decide) (by decide))
            (by decide)
        | exact hmem_eq (h1kj 2 4 (by decide) (by decide) (by decide) (by decide) (by decide))
            (by decide)
        | exact hmem_eq (h1kj 4 3 (by decide) (by decide) (by decide) (by decide) (by decide))
            (by decide)
        | exact hmem_eq (h1kj 3 4 (by decide) (by decide) (by decide) (by decide) (by decide))
            (by decide)
        | exact hmem_eq h234 (by decide)
        | exact hmem_eq h243 (by decide)
    exact htriple a b c hab hac hbc
  rw [eq_top_iff, ← alternatingGroup.closure_isThreeCycles_eq_top, Subgroup.closure_le]
  intro g hg
  exact htc_mem g hg

/-- **Alternating-Group Quasirandomness (`∀ n ≥ 5`):** `Aₙ` is `(n - 2)`-quasirandom (unit-exact at
`n = 5`, where `d(A₅) = 3`!). -/
theorem isQuasirandomGroup_alternatingGroup {n : ℕ} (hn : 5 ≤ n) :
    IsQuasirandomGroup (n - 2) (alternatingGroup (Fin n)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [isQuasirandomGroup_iff_forall_nontrivial_rep]
    intro K _ _ _ V _ _ _ ρ hnt
    by_cases hn5 : n = 5
    · subst hn5; exact three_le_finrank_of_nontrivial_rep_A5 ρ hnt
    · by_cases hn6 : n = 6
      · subst hn6; exact four_le_finrank_of_nontrivial_rep_A6 ρ hnt
      · by_cases hn7 : n = 7
        · subst hn7; exact five_le_finrank_of_nontrivial_rep_A7 ρ hnt
        · have hn8 : 8 ≤ n := by omega
          have hinj := injective_of_nontrivial_rep_alternatingGroup hn ρ hnt
          by_contra hlt
          have hdim_le : Module.finrank K V ≤ n - 3 := by omega
          obtain ⟨ω, hω3, hω_sum, _, hω_ne0⟩ := exists_primitive_cube_root (K := K)
          -- Key property for EVERY 3-cycle c = (a b d):
          -- (1) finrank (range (ρ c - id)) = 2
          -- (2) every g ∈ Aₙ with support disjoint from {a, b, d} fixes range (ρ c - id) pointwise
          have htc_prop : ∀ (a b d : Fin n) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d),
              let c := threeCycleAlt a b d hab hbd
              Module.finrank K (LinearMap.range (ρ c - LinearMap.id)) = 2 ∧
              ∀ (g : alternatingGroup (Fin n)), Disjoint g.val.support {a, b, d} →
                ∀ v ∈ LinearMap.range (ρ c - LinearMap.id), ρ g v = v := by
            intro a b d hab had hbd c
            have hc3 : c ^ 3 = 1 := threeCycleAlt_pow_three hab had hbd
            have hρc3 : (ρ c) ^ 3 = 1 := by rw [← map_pow, hc3, map_one]
            obtain ⟨hdimV, hrange_eq, _, _, hdim_range⟩ :=
              order_three_eigenspace_decomp hρc3 hω3 hω_sum
            have hc_tc : c.val.IsThreeCycle := threeCycleAlt_isThreeCycle hab had hbd
            have hdim_ω_eq := finrank_threeCycle_eigenspace_eq (by omega) ρ hc_tc hω3 hω_ne0
            -- Complement T = univ \ {a, b, d} has cardinality n - 3 ≥ 5
            let T : Finset (Fin n) := Finset.univ \ {a, b, d}
            have hT_card : #T = n - 3 := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
              have h3 : #({a, b, d} : Finset (Fin n)) = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_pair hbd]
                simp only [Finset.mem_insert, Finset.mem_singleton, hab, had, or_self,
                  not_false_eq_true]
              rw [h3]
            have hT_qr : IsQuasirandomGroup (n - 5) (alternatingGroup (Fin (n - 3))) := by
              have hih := ih (n - 3) (by omega) (by omega)
              have hsub : n - 3 - 2 = n - 5 := by omega
              rwa [hsub] at hih
            rw [isQuasirandomGroup_iff_forall_nontrivial_rep] at hT_qr
            let eT : Fin (n - 3) ≃ T :=
              (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hT_card)).symm
            let embT : alternatingGroup (Fin (n - 3)) →* alternatingGroup (Fin n) :=
              (alternatingGroup.ofSubtype T).comp (Equiv.altCongrHom eT).toMonoidHom
            have hembT_comm : ∀ x : alternatingGroup (Fin (n - 3)), embT x * c = c * embT x := by
              intro x
              apply Subtype.ext
              have hsupp_x : (embT x).val.support ⊆ T :=
                (alternatingGroup.mem_range_ofSubtype_iff T (embT x)).mp
                  ⟨Equiv.altCongrHom eT x, rfl⟩
              have hdisj : Disjoint (embT x).val.support c.val.support := by
                rw [threeCycleAlt_support hab had hbd]
                exact Finset.disjoint_of_subset_left hsupp_x disjoint_sdiff_self_left
              exact (Equiv.Perm.disjoint_iff_disjoint_support.mpr hdisj).commute.eq
            -- Every x ∈ A(T) preserves E1(c), Eω(c), Eω2(c)
            have hpres_T : ∀ (μ : K) (x : alternatingGroup (Fin (n - 3)))
                (v : V), v ∈ LinearMap.ker (ρ c - μ • LinearMap.id) →
                ρ (embT x) v ∈ LinearMap.ker (ρ c - μ • LinearMap.id) := by
              intro μ x v hv
              rw [LinearMap.mem_ker] at hv ⊢
              have hcv : ρ c v = μ • v := sub_eq_zero.mp hv
              change ρ c (ρ (embT x) v) - μ • ρ (embT x) v = 0
              rw [sub_eq_zero, ← mul_apply_eq_comp, ← map_mul, ← hembT_comm x, map_mul,
                mul_apply_eq_comp, hcv, map_smul]
            -- Since 2 * dim Eω ≤ n - 3 < 2 * (n - 5), A(T) acts trivially on Eω and Eω2
            have hEω_lt : Module.finrank K (LinearMap.ker (ρ c - ω • LinearMap.id)) < n - 5 := by
              omega
            have hT_triv_on : ∀ (μ : K),
                Module.finrank K (LinearMap.ker (ρ c - μ • LinearMap.id)) < n - 5 →
                ∀ (x : alternatingGroup (Fin (n - 3)))
                  (v : V), v ∈ LinearMap.ker (ρ c - μ • LinearMap.id) →
                  ρ (embT x) v = v := by
              intro μ hltμ x v hv
              let Wμ := LinearMap.ker (ρ c - μ • LinearMap.id)
              let ρμ : alternatingGroup (Fin (n - 3)) →* (Wμ →ₗ[K] Wμ) :=
                { toFun := fun y => (ρ (embT y)).restrict (hpres_T μ y)
                  map_one' := by
                    ext ⟨w, hw⟩; change ρ (embT 1) w = w
                    rw [map_one, map_one, one_apply_eq_self]
                  map_mul' := fun y₁ y₂ => by
                    ext ⟨w, hw⟩; change ρ (embT (y₁ * y₂)) w = ρ (embT y₁) (ρ (embT y₂) w)
                    rw [map_mul, map_mul, mul_apply_eq_comp] }
              have htriv : ∀ y, ρμ y = LinearMap.id := by
                by_contra hne
                push Not at hne
                have hle := hT_qr K Wμ ρμ hne
                dsimp only [Wμ] at hle
                omega
              have hx := congrArg (fun L : Wμ →ₗ[K] Wμ => (L ⟨v, hv⟩).val) (htriv x)
              exact hx
            have hT_triv_ω := hT_triv_on ω hEω_lt
            have hT_triv_ω2 := hT_triv_on (ω ^ 2) (by omega)
            have hT_triv_range : ∀ (x : alternatingGroup (Fin (n - 3))) (v : V),
                v ∈ LinearMap.range (ρ c - LinearMap.id) → ρ (embT x) v = v := by
              intro x v hv
              rw [hrange_eq] at hv
              obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
              rw [map_add, hT_triv_ω x u hu, hT_triv_ω2 x w hw]
            -- A(T) acts nontrivially on E1(c), hence n - 5 ≤ dim E1(c), forcing dim range = 2!
            have hdim_range_eq2 : Module.finrank K (LinearMap.range (ρ c - LinearMap.id)) = 2 := by
              let W1 := LinearMap.ker (ρ c - LinearMap.id)
              have hpres1 : ∀ y : alternatingGroup (Fin (n - 3)), ∀ v ∈ W1, ρ (embT y) v ∈ W1 := by
                intro y v hv
                have h1 : W1 = LinearMap.ker (ρ c - (1 : K) • LinearMap.id) := by
                  simp only [W1, one_smul]
                rw [h1] at hv ⊢
                exact hpres_T 1 y v hv
              let ρ1 : alternatingGroup (Fin (n - 3)) →* (W1 →ₗ[K] W1) :=
                { toFun := fun y => (ρ (embT y)).restrict (hpres1 y)
                  map_one' := by
                    ext ⟨w, hw⟩; change ρ (embT 1) w = w
                    rw [map_one, map_one, one_apply_eq_self]
                  map_mul' := fun y₁ y₂ => by
                    ext ⟨w, hw⟩; change ρ (embT (y₁ * y₂)) w = ρ (embT y₁) (ρ (embT y₂) w)
                    rw [map_mul, map_mul, mul_apply_eq_comp] }
              have hnt1 : ∃ y : alternatingGroup (Fin (n - 3)), ρ1 y ≠ LinearMap.id := by
                let y0 : alternatingGroup (Fin (n - 3)) :=
                  threeCycleAlt ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
                    (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
                refine ⟨y0, fun h1 => ?_⟩
                have hsup_top : W1 ⊔ LinearMap.range (ρ c - LinearMap.id) = ⊤ := by
                  apply Submodule.eq_top_of_finrank_eq
                  obtain ⟨_, _, _, hinf1, _⟩ := order_three_eigenspace_decomp hρc3 hω3 hω_sum
                  have hfs := Submodule.finrank_sup_add_finrank_inf_eq W1
                    (LinearMap.range (ρ c - LinearMap.id))
                  dsimp only [W1] at hfs ⊢
                  rw [hinf1, finrank_bot, add_zero, hdim_range] at hfs
                  omega
                have hρy0 : ρ (embT y0) = LinearMap.id := by
                  ext v
                  have hv_mem : v ∈ W1 ⊔ LinearMap.range (ρ c - LinearMap.id) :=
                    hsup_top ▸ Submodule.mem_top
                  obtain ⟨v1, hv1, vr, hvr, rfl⟩ := Submodule.mem_sup.mp hv_mem
                  have hv1' : ρ (embT y0) v1 = v1 :=
                    congrArg (fun L : W1 →ₗ[K] W1 => (L ⟨v1, hv1⟩).val) h1
                  rw [map_add, hv1', hT_triv_range y0 vr hvr, LinearMap.id_apply]
                have hy0_eq1 : y0 = 1 := by
                  have hEq : embT y0 = embT 1 := by
                    rw [map_one]; exact hinj (hρy0.trans (map_one ρ).symm)
                  exact (Equiv.altCongrHom eT).injective (alternatingGroup.ofSubtype_injective hEq)
                exact threeCycleAlt_ne_one
                  (fin_mk_ne (by omega))
                  (fin_mk_ne (by omega))
                  (fin_mk_ne (by omega)) hy0_eq1
              have hE1_ge : n - 5 ≤ Module.finrank K W1 := hT_qr K W1 ρ1 hnt1
              have hE1_eq : Module.finrank K W1 =
                  Module.finrank K (LinearMap.ker (ρ c - LinearMap.id)) :=
                rfl
              have hEω_pos : 1 ≤ Module.finrank K (LinearMap.ker (ρ c - ω • LinearMap.id)) := by
                by_contra h0
                have hzero : Module.finrank K (LinearMap.ker (ρ c - ω • LinearMap.id)) = 0 := by
                  omega
                have hW1_top : W1 = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
                have hρc1 : ρ c = LinearMap.id := by
                  ext v
                  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hW1_top ▸ Submodule.mem_top))
                exact threeCycleAlt_ne_one hab had hbd (hinj (hρc1.trans (map_one ρ).symm))
              omega
            refine ⟨hdim_range_eq2, fun g hdisj v hv => ?_⟩
            have hg_sub : g.val.support ⊆ T := by
              intro x hx
              rw [Finset.mem_sdiff]
              exact ⟨Finset.mem_univ x, Finset.disjoint_left.mp hdisj hx⟩
            obtain ⟨y, hy⟩ := (alternatingGroup.mem_range_ofSubtype_iff T g).mpr hg_sub
            have hg_eq : embT ((Equiv.altCongrHom eT).symm y) = g := by
              change alternatingGroup.ofSubtype T
                (Equiv.altCongrHom eT ((Equiv.altCongrHom eT).symm y)) = g
              rw [MulEquiv.apply_symm_apply, hy]
            rw [← hg_eq]
            exact hT_triv_range _ v hv
          let r : ∀ k : ℕ, 2 ≤ k → k < n → alternatingGroup (Fin n) := fun k hk1 hk2 =>
            threeCycleAlt ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨k, hk2⟩
              (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
          let U : ∀ k : ℕ, 2 ≤ k → k < n → Submodule K V := fun k hk1 hk2 =>
            LinearMap.range (ρ (r k hk1 hk2) - LinearMap.id)
          let Vm : ℕ → Submodule K V := fun m =>
            ⨆ (k : ℕ) (hk1 : 2 ≤ k) (_ : k ≤ m) (hk2 : k < n), U k hk1 hk2
          have hVm_le_ker_threeCycle : ∀ (m a b d : ℕ) (ha : a < n) (hb : b < n) (hd : d < n)
              (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d), m < a → m < b → m < d → 2 ≤ m →
              Vm m ≤ LinearMap.ker (ρ (threeCycleAlt ⟨a, ha⟩ ⟨b, hb⟩ ⟨d, hd⟩
                (fin_mk_ne hab) (fin_mk_ne hbd)) - LinearMap.id) := by
            intro m a b d ha hb hd hab had hbd hma hmb hmd hm2
            refine iSup_le fun k => iSup_le fun hk2 => iSup_le fun hkm => iSup_le fun hkn => ?_
            intro v hv
            rw [LinearMap.mem_ker]
            change ρ _ v - v = 0
            rw [sub_eq_zero]
            have hdisj : Disjoint
                (threeCycleAlt ⟨a, ha⟩ ⟨b, hb⟩ ⟨d, hd⟩ (fin_mk_ne hab) (fin_mk_ne hbd)).val.support
                ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨k, hkn⟩} : Finset (Fin n)) := by
              rw [threeCycleAlt_support (fin_mk_ne hab) (fin_mk_ne had) (fin_mk_ne hbd),
                Finset.disjoint_left]
              intro x hx1 hx2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
              rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h <;>
                (have hv' := congrArg Fin.val h; dsimp only at hv'; omega)
            exact (htc_prop ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨k, hkn⟩
              (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
              (fin_mk_ne (by omega))).right _ hdisj v hv
          have hVm_dim : ∀ m : ℕ, 2 ≤ m → m ≤ n - 4 → m ≤ Module.finrank K (Vm m) := by
            intro m hm2 hmn
            induction m with
            | zero => omega
            | succ m ihm =>
              by_cases hm_eq2 : m + 1 = 2
              · have hU2_le : U 2 (le_refl 2) (by omega) ≤ Vm (m + 1) :=
                  le_iSup_of_le 2 (le_iSup_of_le (le_refl 2)
                    (le_iSup_of_le (by omega) (le_iSup_of_le (by omega) le_rfl)))
                have hU2_dim : Module.finrank K (U 2 (le_refl 2) (by omega)) = 2 :=
                  (htc_prop ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
                    (fin_mk_ne (by omega))
                    (fin_mk_ne (by omega))
                    (fin_mk_ne (by omega))).left
                have hle := Submodule.finrank_mono hU2_le
                omega
              · have hm_ge2 : 2 ≤ m := by omega
                have hih := ihm hm_ge2 (by omega)
                have hVm_le : Vm m ≤ Vm (m + 1) := by
                  refine iSup_le fun k => iSup_le fun hk2 => iSup_le fun hkm =>
                    iSup_le fun hkn => ?_
                  exact le_iSup_of_le k (le_iSup_of_le hk2 (le_iSup_of_le (by omega)
                    (le_iSup_of_le hkn le_rfl)))
                have hU_le_succ : U (m + 1) (by omega) (by omega) ≤ Vm (m + 1) :=
                  le_iSup_of_le (m + 1) (le_iSup_of_le (by omega)
                    (le_iSup_of_le (le_refl _) (le_iSup_of_le (by omega) le_rfl)))
                by_cases hsub : U (m + 1) (by omega) (by omega) ≤ Vm m
                · exfalso
                  let c' : alternatingGroup (Fin n) :=
                    threeCycleAlt ⟨m + 1, by omega⟩ ⟨m + 2, by omega⟩ ⟨m + 3, by omega⟩
                      (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
                  have hc'_fix_Vm : ∀ v ∈ Vm m, ρ c' v = v := by
                    have hle_ker : Vm m ≤ LinearMap.ker (ρ c' - LinearMap.id) :=
                      hVm_le_ker_threeCycle m (m + 1) (m + 2) (m + 3) (by omega) (by omega)
                        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                        (by omega) hm_ge2
                    intro v hv
                    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hle_ker hv))
                  let W0 := U (m + 1) (by omega) (by omega)
                  have hc'_fix_W0 : ∀ v ∈ W0, ρ c' v = v := fun v hv => hc'_fix_Vm v (hsub hv)
                  have hU_conj : ∀ (j1 j2 : ℕ) (hj1 : 2 ≤ j1) (hj1n : j1 < n)
                      (hj2 : 2 ≤ j2) (hj2n : j2 < n),
                      c' * r j1 hj1 hj1n * c'⁻¹ = r j2 hj2 hj2n →
                      (∀ v ∈ U j1 hj1 hj1n, ρ c' v = v) →
                      U j2 hj2 hj2n = U j1 hj1 hj1n := by
                    intro j1 j2 hj1 hj1n hj2 hj2n hconj hfix
                    apply le_antisymm
                    · rintro _ ⟨v, rfl⟩
                      have h1 : ρ (r j2 hj2 hj2n) v - v =
                          ρ c' (ρ (r j1 hj1 hj1n) (ρ c'⁻¹ v) - ρ c'⁻¹ v) := by
                        rw [map_sub, ← hconj]
                        simp only [map_mul, mul_apply_eq_comp]
                        congr 1
                        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
                          one_apply_eq_self]
                      change ρ (r j2 hj2 hj2n) v - v ∈ U j1 hj1 hj1n
                      have hmem1 : ρ (r j1 hj1 hj1n) (ρ c'⁻¹ v) - ρ c'⁻¹ v ∈ U j1 hj1 hj1n :=
                        ⟨ρ c'⁻¹ v, rfl⟩
                      rw [h1, hfix _ hmem1]
                      exact hmem1
                    · intro v hv
                      obtain ⟨w, rfl⟩ := hv
                      refine ⟨ρ c' w, ?_⟩
                      change ρ (r j2 hj2 hj2n) (ρ c' w) - ρ c' w = ρ (r j1 hj1 hj1n) w - w
                      have h1 : ρ (r j2 hj2 hj2n) (ρ c' w) - ρ c' w =
                          ρ c' (ρ (r j1 hj1 hj1n) w - w) := by
                        rw [map_sub, ← hconj, ← mul_apply_eq_comp, ← map_mul, mul_assoc,
                          inv_mul_cancel, mul_one, map_mul, mul_apply_eq_comp]
                      have hmem1 : ρ (r j1 hj1 hj1n) w - w ∈ U j1 hj1 hj1n := ⟨w, rfl⟩
                      rw [h1, hfix _ hmem1]
                  have hc0 : c'.val ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
                    threeCycleAlt_apply_other _ _ (fin_mk_ne (by omega))
                      (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
                  have hc1 : c'.val ⟨1, by omega⟩ = ⟨1, by omega⟩ :=
                    threeCycleAlt_apply_other _ _ (fin_mk_ne (by omega))
                      (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
                  have hconj_r : ∀ (j1 j2 : ℕ) (hj1 : 2 ≤ j1) (hj1n : j1 < n)
                      (hj2 : 2 ≤ j2) (hj2n : j2 < n),
                      c'.val ⟨j1, hj1n⟩ = ⟨j2, hj2n⟩ →
                      c' * r j1 hj1 hj1n * c'⁻¹ = r j2 hj2 hj2n := by
                    intro j1 j2 hj1 hj1n hj2 hj2n hcj
                    dsimp only [r]
                    rw [threeCycleAlt_conj c' (fin_mk_ne (by omega))
                      (fin_mk_ne (by omega)) (fin_mk_ne (by omega))]
                    apply Subtype.ext; simp only [threeCycleAlt, hc0, hc1, hcj]
                  have hconj12 : c' * r (m + 1) (by omega) (by omega) * c'⁻¹ =
                      r (m + 2) (by omega) (by omega) :=
                    hconj_r (m + 1) (m + 2) (by omega) (by omega) (by omega) (by omega)
                      (threeCycleAlt_apply_a _ (fin_mk_ne (by omega)) _)
                  have hconj23 : c' * r (m + 2) (by omega) (by omega) * c'⁻¹ =
                      r (m + 3) (by omega) (by omega) :=
                    hconj_r (m + 2) (m + 3) (by omega) (by omega) (by omega) (by omega)
                      (threeCycleAlt_apply_b _ (fin_mk_ne (by omega)) _)
                  have hU2_eq : U (m + 2) (by omega) (by omega) = W0 :=
                    hU_conj (m + 1) (m + 2) (by omega) (by omega) (by omega) (by omega)
                      hconj12 hc'_fix_W0
                  have hU3_eq : U (m + 3) (by omega) (by omega) = W0 :=
                    (hU_conj (m + 2) (m + 3) (by omega) (by omega) (by omega) (by omega)
                      hconj23 (hU2_eq.symm ▸ hc'_fix_W0)).trans hU2_eq
                  have hpres_r : ∀ (j : ℕ) (hj1 : 2 ≤ j) (hj2 : j < n),
                      U j hj1 hj2 = W0 → ∀ v ∈ W0, ρ (r j hj1 hj2) v ∈ W0 := by
                    intro j hj1 hj2 hEq v hv
                    have hsub_mem : ρ (r j hj1 hj2) v - v ∈ W0 := hEq ▸ ⟨v, rfl⟩
                    have hadd := Submodule.add_mem W0 hsub_mem hv
                    rwa [sub_add_cancel] at hadd
                  let f5 : Fin 5 → Fin n :=
                    ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨m + 1, by omega⟩,
                      ⟨m + 2, by omega⟩, ⟨m + 3, by omega⟩]
                  have hf5_inj : Function.Injective f5 := by
                    intro ⟨i, hi⟩ ⟨j, hj⟩ hEq
                    have hv := congrArg Fin.val hEq
                    have hval : ∀ (k : ℕ) (hk : k < 5),
                        (f5 ⟨k, hk⟩).val = if k = 0 then 0 else if k = 1 then 1 else m + k - 1 := by
                      intro k hk
                      match k with
                      | 0 => rfl
                      | 1 => rfl
                      | 2 => rfl
                      | 3 => rfl
                      | 4 => rfl
                    rw [hval i hi, hval j hj] at hv
                    apply Fin.ext
                    dsimp only
                    split_ifs at hv <;> omega
                  let S5 : Finset (Fin n) := Finset.univ.image f5
                  let e5 : Fin 5 ≃ S5 :=
                    { toFun := fun i => ⟨f5 i, Finset.mem_image_of_mem f5 (Finset.mem_univ i)⟩
                      invFun := fun x => Classical.choose (Finset.mem_image.mp x.property)
                      left_inv := fun i => hf5_inj
                        (Classical.choose_spec (Finset.mem_image.mp
                          (Finset.mem_image_of_mem f5 (Finset.mem_univ i)))).right
                      right_inv := fun x => Subtype.ext
                        (Classical.choose_spec (Finset.mem_image.mp x.property)).right }
                  let emb5 : alternatingGroup (Fin 5) →* alternatingGroup (Fin n) :=
                    (alternatingGroup.ofSubtype S5).comp (Equiv.altCongrHom e5).toMonoidHom
                  have hemb5_r : ∀ (i : Fin 5) (hi0 : (0 : Fin 5) ≠ i) (hi1 : (1 : Fin 5) ≠ i),
                      emb5 (threeCycleAlt 0 1 i (by decide) hi1) =
                        threeCycleAlt (f5 0) (f5 1) (f5 i)
                          (hf5_inj.ne (by decide)) (hf5_inj.ne hi1) := by
                    intro i hi0 hi1
                    apply Subtype.ext; ext x
                    by_cases hx : x ∈ S5
                    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
                      have h1 : (emb5 (threeCycleAlt 0 1 i (by decide) hi1)).val (f5 j) =
                          f5 ((threeCycleAlt 0 1 i (by decide) hi1).val j) := by
                        change Equiv.Perm.ofSubtype
                          ((Equiv.altCongrHom e5
                            (threeCycleAlt 0 1 i (by decide) hi1)).val) (f5 j) = _
                        have hj : f5 j = (e5 j).val := rfl
                        rw [hj, Equiv.Perm.ofSubtype_apply_coe]
                        simp only [Equiv.altCongrHom_apply_coe, Equiv.permCongr_apply,
                          Equiv.symm_apply_apply]
                        rfl
                      rw [h1]
                      by_cases hj0 : j = 0
                      · subst hj0
                        rw [threeCycleAlt_apply_a (by decide) hi0 hi1,
                          threeCycleAlt_apply_a (hf5_inj.ne (by decide))
                            (hf5_inj.ne hi0) (hf5_inj.ne hi1)]
                      · by_cases hj1 : j = 1
                        · subst hj1
                          rw [threeCycleAlt_apply_b (by decide) hi0 hi1,
                            threeCycleAlt_apply_b (hf5_inj.ne (by decide))
                              (hf5_inj.ne hi0) (hf5_inj.ne hi1)]
                        · by_cases hji : j = i
                          · subst hji
                            rw [threeCycleAlt_apply_c (by decide) hi1,
                              threeCycleAlt_apply_c (hf5_inj.ne (by decide)) (hf5_inj.ne hi1)]
                          · rw [threeCycleAlt_apply_other (by decide) hi1 hj0 hj1 hji,
                              threeCycleAlt_apply_other (hf5_inj.ne (by decide)) (hf5_inj.ne hi1)
                                (hf5_inj.ne hj0) (hf5_inj.ne hj1) (hf5_inj.ne hji)]
                    · have h1 : (emb5 (threeCycleAlt 0 1 i (by decide) hi1)).val x = x :=
                        Equiv.Perm.ofSubtype_apply_of_not_mem _ hx
                      have hxa : x ≠ f5 0 :=
                        fun h => hx (h ▸ Finset.mem_image_of_mem f5 (Finset.mem_univ 0))
                      have hxb : x ≠ f5 1 :=
                        fun h => hx (h ▸ Finset.mem_image_of_mem f5 (Finset.mem_univ 1))
                      have hxc : x ≠ f5 i :=
                        fun h => hx (h ▸ Finset.mem_image_of_mem f5 (Finset.mem_univ i))
                      rw [h1, threeCycleAlt_apply_other _ _ hxa hxb hxc]
                  have hA5_pres : ∀ g : alternatingGroup (Fin 5), ∀ v ∈ W0, ρ (emb5 g) v ∈ W0 := by
                    let Hpres : Subgroup (alternatingGroup (Fin 5)) :=
                      { carrier := {g | ∀ v ∈ W0, ρ (emb5 g) v ∈ W0 ∧ ρ (emb5 g⁻¹) v ∈ W0}
                        mul_mem' := fun {a b} ha hb => by
                          intro v hv
                          rw [Set.mem_ofPred_eq] at ha hb
                          refine ⟨?_, ?_⟩
                          · rw [map_mul, map_mul, mul_apply_eq_comp]
                            exact (ha _ (hb v hv).left).left
                          · rw [mul_inv_rev, map_mul, map_mul, mul_apply_eq_comp]
                            exact (hb _ (ha v hv).right).right
                        one_mem' := by
                          intro v hv
                          rw [inv_one, map_one, map_one, one_apply_eq_self]
                          exact ⟨hv, hv⟩
                        inv_mem' := fun {a} ha => by
                          intro v hv
                          rw [inv_inv]
                          exact ⟨(ha v hv).right, (ha v hv).left⟩ }
                    have hgen_pres : ∀ (i : Fin 5) (hi0 : (0 : Fin 5) ≠ i) (hi1 : (1 : Fin 5) ≠ i),
                        (∀ v ∈ W0, ρ (emb5 (threeCycleAlt 0 1 i (by decide) hi1)) v ∈ W0) →
                        threeCycleAlt 0 1 i (by decide) hi1 ∈ Hpres := by
                      intro i hi0 hi1 hfwd v hv
                      refine ⟨hfwd v hv, ?_⟩
                      have hsq : (threeCycleAlt 0 1 i (by decide) hi1)⁻¹ =
                          threeCycleAlt 0 1 i (by decide) hi1 *
                            threeCycleAlt 0 1 i (by decide) hi1 := by
                        apply inv_eq_of_mul_eq_one_right
                        rw [← pow_two, ← pow_succ', threeCycleAlt_pow_three (by decide) hi0 hi1]
                      rw [hsq, map_mul, map_mul, mul_apply_eq_comp]
                      exact hfwd _ (hfwd v hv)
                    have htop : Hpres = ⊤ := by
                      rw [eq_top_iff, ← closure_three_3cycles_eq_top_A5, Subgroup.closure_le]
                      rintro g (rfl | rfl | rfl)
                      · exact hgen_pres 2 (by decide) (by decide) (by
                          rw [hemb5_r 2 (by decide) (by decide)]
                          exact hpres_r (m + 1) (by omega) (by omega) rfl)
                      · exact hgen_pres 3 (by decide) (by decide) (by
                          rw [hemb5_r 3 (by decide) (by decide)]
                          exact hpres_r (m + 2) (by omega) (by omega) hU2_eq)
                      · exact hgen_pres 4 (by decide) (by decide) (by
                          rw [hemb5_r 4 (by decide) (by decide)]
                          exact hpres_r (m + 3) (by omega) (by omega) hU3_eq)
                    intro g v hv
                    exact ((htop ▸ Subgroup.mem_top g : g ∈ Hpres) v hv).left
                  let ρ5 : alternatingGroup (Fin 5) →* (W0 →ₗ[K] W0) :=
                    { toFun := fun g => (ρ (emb5 g)).restrict (hA5_pres g)
                      map_one' := by
                        ext ⟨w, hw⟩; change ρ (emb5 1) w = w
                        rw [map_one, map_one, one_apply_eq_self]
                      map_mul' := fun g₁ g₂ => by
                        ext ⟨w, hw⟩; change ρ (emb5 (g₁ * g₂)) w = ρ (emb5 g₁) (ρ (emb5 g₂) w)
                        rw [map_mul, map_mul, mul_apply_eq_comp] }
                  have hW0_dim2 : Module.finrank K W0 = 2 :=
                    (htc_prop ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨m + 1, by omega⟩
                      (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
                      (fin_mk_ne (by omega))).left
                  have hρ5_triv : ∀ g : alternatingGroup (Fin 5), ρ5 g = LinearMap.id := by
                    by_contra hne
                    push Not at hne
                    have h3_le := three_le_finrank_of_nontrivial_rep_A5 ρ5 hne
                    omega
                  let g2 := threeCycleAlt (0 : Fin 5) 1 2 (by decide) (by decide)
                  have hg2_eq : emb5 g2 = r (m + 1) (by omega) (by omega) :=
                    hemb5_r 2 (by decide) (by decide)
                  have hfix_W0 : ∀ v ∈ W0, ρ (r (m + 1) (by omega) (by omega)) v = v := by
                    intro v hv
                    have h := congrArg (fun L : W0 →ₗ[K] W0 => (L ⟨v, hv⟩).val) (hρ5_triv g2)
                    change ρ (emb5 g2) v = v at h
                    rwa [hg2_eq] at h
                  have hrm1_id : ρ (r (m + 1) (by omega) (by omega)) = LinearMap.id := by
                    let R1 := ρ (r (m + 1) (by omega) (by omega))
                    have hR13 : R1 ^ 3 = 1 := by
                      rw [← map_pow, threeCycleAlt_pow_three (fin_mk_ne (by omega))
                        (fin_mk_ne (by omega)) (fin_mk_ne (by omega)), map_one]
                    ext v
                    let N := R1 v - v
                    have hRN : R1 N = N := hfix_W0 N ⟨v, rfl⟩
                    have hR2 : R1 (R1 v) = v + (2 : K) • N := by
                      have h1 : R1 (R1 v - v) = R1 v - v := hRN
                      rw [map_sub] at h1
                      have h2 : R1 (R1 v) = R1 v + N := by
                        calc R1 (R1 v) = R1 (R1 v) - R1 v + R1 v := (sub_add_cancel _ _).symm
                          _ = (R1 v - v) + R1 v := by rw [h1]
                          _ = R1 v + N := add_comm _ _
                      rw [h2, two_smul]
                      dsimp only [N]; abel
                    have hR3 : R1 (R1 (R1 v)) = v + (3 : K) • N := by
                      rw [hR2, map_add, map_smul, hRN]
                      have h3 : (3 : K) = 1 + 2 := by norm_num
                      rw [h3, add_smul, one_smul]
                      dsimp only [N]; abel
                    have hR3_id : R1 (R1 (R1 v)) = v := by
                      have h := congrArg (fun L : V →ₗ[K] V => L v) hR13
                      simpa only [pow_succ, pow_zero, one_mul, mul_apply_eq_comp,
                        one_apply_eq_self] using h
                    have h3N : (3 : K) • N = 0 := by
                      have h0 : v + (3 : K) • N = v := hR3.symm.trans hR3_id
                      exact add_left_cancel (h0.trans (add_zero v).symm)
                    have hN0 : N = 0 :=
                      (smul_eq_zero.mp h3N).resolve_left (by norm_num : (3 : K) ≠ 0)
                    exact sub_eq_zero.mp hN0
                  exact threeCycleAlt_ne_one (fin_mk_ne (by omega))
                    (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
                    (hinj (hrm1_id.trans (map_one ρ).symm))
                · have hlt_sub : Vm m < Vm (m + 1) := lt_of_le_of_ne hVm_le fun hEq =>
                    hsub (hEq ▸ hU_le_succ)
                  have hlt_dim := Submodule.finrank_lt_finrank_of_lt hlt_sub
                  omega
          let cStar : alternatingGroup (Fin n) :=
            threeCycleAlt ⟨n - 3, by omega⟩ ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
              (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
          have hVm_le_ker : Vm (n - 4) ≤ LinearMap.ker (ρ cStar - LinearMap.id) :=
            hVm_le_ker_threeCycle (n - 4) (n - 3) (n - 2) (n - 1) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega)
          have hcStar3 : (ρ cStar) ^ 3 = 1 := by
            rw [← map_pow, threeCycleAlt_pow_three (fin_mk_ne (by omega))
              (fin_mk_ne (by omega)) (fin_mk_ne (by omega)), map_one]
          obtain ⟨hdimV, _, _, _, hdim_r⟩ := order_three_eigenspace_decomp hcStar3 hω3 hω_sum
          have hcStar_dim2 : Module.finrank K (LinearMap.range (ρ cStar - LinearMap.id)) = 2 :=
            (htc_prop ⟨n - 3, by omega⟩ ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
              (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
              (fin_mk_ne (by omega))).left
          have hker_ge : n - 4 ≤ Module.finrank K (LinearMap.ker (ρ cStar - LinearMap.id)) :=
            le_trans (hVm_dim (n - 4) (by omega) (le_refl _)) (Submodule.finrank_mono hVm_le_ker)
          omega

/-- **Icosahedral Exactness at `n = 5`:** `A₅` is `3`-quasirandom but NOT `4`-quasirandom, proving
that the uniform `n ≥ 5` bound `n - 2` cannot be raised to `n - 1` at `n = 5`. -/
theorem not_isQuasirandomGroup_four_alternatingGroup_five :
    ¬ IsQuasirandomGroup 4 (alternatingGroup (Fin 5)) := by
  intro hG
  rw [isQuasirandomGroup_iff_forall_nontrivial_rep] at hG
  let ρ : alternatingGroup (Fin 5) →* ((Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) :=
    ((Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin 3)).toMonoidHom.comp
      Complex.ofRealHom.mapMatrix.toMonoidHom).comp
      (Matrix.SpecialLinearGroup.coeMonoidHom.comp Cslib.icosahedralRep)
  have hnt : ∃ g : alternatingGroup (Fin 5), ρ g ≠ LinearMap.id := by
    refine ⟨threeCycleAlt (0 : Fin 5) 1 2 (by decide) (by decide), fun hEq =>
      threeCycleAlt_ne_one (a := (0 : Fin 5)) (b := 1) (c := 2) (by decide) (by decide) (by decide)
        (Cslib.icosahedralRep_injective <| Subtype.ext ?_)⟩
    have hmat : ((Cslib.icosahedralRep _).val.map Complex.ofReal) = 1 :=
      Matrix.toLinAlgEquiv'.injective (by rw [Matrix.toLinAlgEquiv'_one]; exact hEq)
    rw [map_one, Matrix.SpecialLinearGroup.coe_one]
    ext i j
    have hij := congrFun (congrFun hmat i) j
    by_cases h : i = j
    · subst h
      simpa only [Matrix.map_apply, Matrix.one_apply_eq, ← Complex.ofReal_one,
        Complex.ofReal_inj] using hij
    · simpa only [Matrix.map_apply, Matrix.one_apply_ne h, ← Complex.ofReal_zero,
        Complex.ofReal_inj] using hij
  have hle := hG ℂ (Fin 3 → ℂ) ρ hnt
  rw [Module.finrank_fin_fun] at hle
  omega

/-- Standard `(n - 1)`-dimensional permutation ceiling: `Aₙ` is never `n`-quasirandom
(`∀ n ≥ 3`). -/
theorem not_isQuasirandomGroup_alternatingGroup {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsQuasirandomGroup n (alternatingGroup (Fin n)) := by
  intro hG
  rw [isQuasirandomGroup_iff_forall_nontrivial_rep] at hG
  let K := AlgebraicClosure ℚ
  let V := groupAugSpace K (Fin n)
  have hinv : ∀ (g : alternatingGroup (Fin n)) (f : Fin n → K),
      f ∈ V → (fun i => f (g.val⁻¹ i)) ∈ V := by
    intro g f hf
    change ∑ i : Fin n, f (g.val⁻¹ i) = 0
    exact (Fintype.sum_equiv g.val⁻¹ _ _ fun _ => rfl).trans hf
  let ρ : alternatingGroup (Fin n) →* (V →ₗ[K] V) :=
    { toFun := fun g =>
        { toFun := fun f => ⟨fun i => f.val (g.val⁻¹ i), hinv g f.val f.property⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_one' := by
        ext f i
        simp only [LinearMap.coe_mk, AddHom.coe_mk, inv_one, Subgroup.coe_one, Equiv.Perm.coe_one,
          id_eq, one_apply_eq_self]
      map_mul' := fun g₁ g₂ => by
        ext f i
        simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_inv_rev, Subgroup.coe_mul,
          Equiv.Perm.coe_mul, Function.comp_apply, mul_apply_eq_comp] }
  have hnt : ∃ g : alternatingGroup (Fin n), ρ g ≠ LinearMap.id := by
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    have h01 : i0 ≠ i1 := fin_mk_ne (by omega)
    have h02 : i0 ≠ i2 := fin_mk_ne (by omega)
    have h12 : i1 ≠ i2 := fin_mk_ne (by omega)
    let c := threeCycleAlt i0 i1 i2 h01 h12
    refine ⟨c, fun hEq => ?_⟩
    let f : Fin n → K := fun i => if i = i0 then 1 else if i = i1 then -1 else 0
    have hf_mem : f ∈ V := sum_indicator_sub_eq_zero h01
    have hc_inv0 : c.val⁻¹ i0 = i2 :=
      Equiv.Perm.inv_eq_iff_eq.mpr (threeCycleAlt_apply_c h01 h12).symm
    have hval := congrArg (fun T : V →ₗ[K] V => (T ⟨f, hf_mem⟩).val i0) hEq
    simp only [ρ, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.id_coe, id_eq, hc_inv0] at hval
    have hfi2 : f i2 = 0 := by simp only [f, h02.symm, h12.symm, ite_false]
    have hfi0 : f i0 = 1 := by simp only [f, ite_true]
    rw [hfi2, hfi0] at hval
    exact zero_ne_one hval
  have hdimV : Module.finrank K V = n - 1 := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    rw [finrank_groupAugSpace, Fintype.card_fin]
  have hle := hG K V ρ hnt
  omega

end Cslib.GroupTheory
