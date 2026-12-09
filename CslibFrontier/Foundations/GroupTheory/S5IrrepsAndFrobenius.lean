/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.IcosahedralRep
public import CslibFrontier.Foundations.GroupTheory.SL2F4Fourier
public import CslibFrontier.Foundations.RepresentationTheory.SchurOrthogonalityFrobeniusReciprocityMackeyAndBrauer
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.FDRep
public import Mathlib.RepresentationTheory.Induced
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RepresentationTheory.FinGroupCharZero
import Mathlib.RepresentationTheory.FiniteIndex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Irreducible representations of `S₅` (dimensions `[1, 1, 4, 4, 5, 5, 6]`) and Frobenius reciprocity

This module provides reusable non-Abelian representation-theory tools for finite-group harmonic
analysis and `S₅` / `A₅` branching:

1. **Character-theoretic Frobenius reciprocity** for any finite group `G` and subgroup `H ≤ G`,
   reusing the canonical character inner product
   `Cslib.RepresentationTheory.CharactersAndMackey.charInner`:
   * Explicit restriction `resChar` and induced character `indChar`, together with
     `finiteDimensional_indV` and `character_ind_eq_indChar` proving that `indChar` equals the
     trace of Mathlib's categorical induced representation `Representation.ind H.subtype V.ρ` in
     arbitrary coprime characteristic.
   * Character-theoretic Frobenius reciprocity (`frobenius_reciprocity_char`,
     `frobenius_reciprocity_fdRep`) and the equivariant-Hom dimension identity
     `frobenius_reciprocity_hom_finrank`.
2. **Pure-integer realizations of all 7 irreducible representations of `S₅ = Equiv.Perm (Fin 5)`**
   with exact character dimensions `s5IrrepDims = [1, 1, 4, 4, 5, 5, 6]`
   (`1² + 1² + 4² + 4² + 5² + 5² + 6² = 120 = |S₅|`):
   * `k = 0, 1` (dim `1`): trivial and sign representations,
   * `k = 2, 3` (dim `4`): standard permutation representation on `{v : Fin 5 → ℤ | ∑ v = 0}` in
     basis `e_j - e_4`, and its sign twist,
   * `k = 4, 5` (dim `5`): conjugation action on symmetric zero-diagonal zero-row-sum `5 × 5`
     integer matrices (integrally parameterized by `(X₀₁, X₀₂, X₀₃, X₁₂, X₁₃)`), and its sign
     twist,
   * `k = 6` (dim `6`): exterior square `Λ²(std)` realized by `2 × 2` minors of the standard `4 × 4`
     matrix, with trace computed algebraically via `2 * tr(Λ² M) = tr(M)² - tr(M²)`.
3. **Character orthonormality, Schur orthogonality, irreducibility, regular character, and complete
   classification of simple `FDRep K S5` modules** over every algebraically closed
   characteristic-zero field `K` (`s5_every_simple_fdRep_iso`, `s5_simple_fdRep_finrank_mem`).
4. **Complete `A₅ ≤ S₅` Clifford branching and Frobenius reciprocity specialization** linking the
   7 irreps of `S₅` to the 5 irreps `{1, icosahedralRep, icosahedralConjRep, stdPermRep4,
   symTracelessRep5}` of `A₅` from `CslibFrontier.Foundations.GroupTheory.IcosahedralRep` and
   `CslibFrontier.Foundations.GroupTheory.SL2F4Fourier`:
   * `Ind(1) = ρ₀ ⊕ ρ₁`, `Ind(ρ₄) = ρ₂ ⊕ ρ₃`, `Ind(ρ₅) = ρ₄ ⊕ ρ₅`, and
     `Ind(icosahedralRep) = ρ₆` (irreducible of dimension `6`, restricting on `A₅` to
     `icosahedralRep ⊕ icosahedralConjRep`).

## Main definitions

* `Cslib.resChar`, `Cslib.indChar`: subgroup restriction and induced class function.
* `Cslib.S5`, `Cslib.s5Dim`, `Cslib.s5IrrepDims`, `Cslib.s5FixCount`, `Cslib.s5Class`,
  `Cslib.s5CharTable`: `S₅` conjugacy-class partition and exact integer `7 × 7` character table.
* `Cslib.s5IrrepMatZ`, `Cslib.s5IrrepGL`, `Cslib.s5FDRep`: all 7 irreducible representations of
  `S₅` over `ℤ`, `GL(d, R)`, and `FDRep R S5`.

## Main results

* `Cslib.finiteDimensional_indV`, `Cslib.character_ind_eq_indChar`,
  `Cslib.frobenius_reciprocity_char`, `Cslib.frobenius_reciprocity_fdRep`,
  `Cslib.frobenius_reciprocity_hom_finrank`: induced-character bridge and character-theoretic
  Frobenius reciprocity.
* `Cslib.trace_s5IrrepMatZ_eq_table`, `Cslib.s5IrrepMatZ_trace_inner`,
  `Cslib.s5Irrep_charInner`: exact character values and orthonormality on `S₅`.
* `Cslib.s5Irrep_schur_cross`, `Cslib.s5Irrep_schur_self`: real Schur matrix-coefficient
  orthogonality on `S₅`.
* `Cslib.s5FDRep_simple`, `Cslib.s5FDRep_hom_finrank`, `Cslib.s5_regularChar`,
  `Cslib.s5_every_simple_fdRep_iso`, `Cslib.s5_simple_fdRep_finrank_mem`: irreducibility,
  regular character, and complete classification of simple representations of `S₅`.
* `Cslib.indChar_a5_apply`, `Cslib.indChar_a5_resChar`, `Cslib.trace_s5IrrepGL_two_a5`,
  `Cslib.trace_s5IrrepGL_four_a5`, `Cslib.trace_s5IrrepGL_six_a5`,
  `Cslib.indChar_icosahedralRep_eq_s5Irrep6`, `Cslib.a5_s5Irrep_frobenius_branching`: complete
  `A₅ ≤ S₅` Clifford branching via Frobenius reciprocity.
-/

public section

namespace Cslib

open CategoryTheory Equiv Equiv.Perm Finset Matrix
open Cslib.RepresentationTheory.CharactersAndMackey (charInner)

/-! ### Section 1: Character-theoretic Frobenius reciprocity -/

section Frobenius

/-- Restriction of a function `ψ : G → k` to a subgroup `H ≤ G`. -/
@[expose] def resChar {G : Type*} [Group G] (H : Subgroup G) {k : Type*} (ψ : G → k) : H → k :=
  fun h => ψ h.val

/-- Induced class function `Ind_H^G φ (g) = |H|⁻¹ ∑_{x : G, x⁻¹ g x ∈ H} φ (x⁻¹ g x)`. -/
@[expose] noncomputable def indChar {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [Fintype H] {k : Type*} [Field k] [DecidablePred (· ∈ H)]
    (φ : H → k) (g : G) : k :=
  (Fintype.card H : k)⁻¹ *
    ∑ x : G, if hx : x⁻¹ * g * x ∈ H then φ ⟨x⁻¹ * g * x, hx⟩ else 0

/-- The character inner product `charInner` is symmetric: `⟨φ, ψ⟩_G = ⟨ψ, φ⟩_G`. -/
theorem charInner_comm {G : Type*} [Group G] [Fintype G] {k : Type*} [Field k]
    (φ ψ : G → k) : charInner φ ψ = charInner ψ φ := by
  unfold charInner
  congr 1
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
  simp only [Equiv.inv_apply, inv_inv, mul_comm]

/-- `indChar H φ` is always a class function on `G`. -/
theorem indChar_conj {G : Type*} [Group G] [Fintype G] (H : Subgroup G) [Fintype H]
    {k : Type*} [Field k] [DecidablePred (· ∈ H)] (φ : H → k) (y g : G) :
    indChar H φ (y * g * y⁻¹) = indChar H φ g := by
  unfold indChar
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft y⁻¹) _ _ fun x => ?_
  have hconj : ((Equiv.mulLeft y⁻¹) x)⁻¹ * g * ((Equiv.mulLeft y⁻¹) x) =
      x⁻¹ * (y * g * y⁻¹) * x := by
    simp only [Equiv.coe_mulLeft]
    group
  by_cases h1 : x⁻¹ * (y * g * y⁻¹) * x ∈ H
  · have h2 : ((Equiv.mulLeft y⁻¹) x)⁻¹ * g * ((Equiv.mulLeft y⁻¹) x) ∈ H := hconj.symm ▸ h1
    rw [dite_eq_left h1, dite_eq_left h2]
    exact congrArg φ (Subtype.ext hconj.symm)
  · have h2 : ((Equiv.mulLeft y⁻¹) x)⁻¹ * g * ((Equiv.mulLeft y⁻¹) x) ∉ H := hconj.symm ▸ h1
    rw [dite_eq_right h1, dite_eq_right h2]

/-- Value of an induced character at the identity: `Ind_H^G φ (1) = (|G| / |H|) * φ 1`. -/
theorem indChar_one {G : Type*} [Group G] [Fintype G] (H : Subgroup G) [Fintype H]
    {k : Type*} [Field k] [DecidablePred (· ∈ H)] (φ : H → k) :
    indChar H φ 1 = ((Fintype.card G : k) / (Fintype.card H : k)) * φ 1 := by
  unfold indChar
  have hterm : ∀ x : G,
      (if hx : x⁻¹ * (1 : G) * x ∈ H then φ ⟨x⁻¹ * 1 * x, hx⟩ else 0) = φ 1 := fun x => by
    have h1 : x⁻¹ * (1 : G) * x = 1 := by group
    simp only [h1, H.one_mem, ↓reduceDIte]
    rfl
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_inv_mul]
  ring

private theorem finiteDimensional_coindV {k G : Type*} [Field k] [Group G] [Finite G]
    (H : Subgroup G) {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k H V) :
    FiniteDimensional k (Representation.coindV H.subtype ρ) := by
  let incl : Representation.coindV H.subtype ρ →ₗ[k] (G → V) :=
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact FiniteDimensional.of_injective incl Subtype.val_injective

private theorem card_subgroup_ne_zero {k G : Type*} [Field k] [Group G] [Fintype G]
    (H : Subgroup G) [Fintype H] (hcardG : (Fintype.card G : k) ≠ 0) :
    (Fintype.card H : k) ≠ 0 := by
  intro h0
  obtain ⟨m, hm⟩ := Subgroup.card_subgroup_dvd_card H
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hm
  have hc : (Fintype.card G : k) = (Fintype.card H : k) * (m : k) := by
    rw [hm, Nat.cast_mul]
  rw [h0, zero_mul] at hc
  exact hcardG hc

private noncomputable def indEquivCoind.{u} {k G : Type u} [Field k] [Group G] [Finite G]
    (H : Subgroup G) (V : FDRep k H) :
    Representation.Equiv (Representation.ind H.subtype V.ρ)
      (Representation.coind H.subtype V.ρ) := by
  classical
  let A : Rep.{u} k H := (forget₂ (FDRep k H) (Rep k H)).obj V
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let iso := Rep.indCoindIso A
  let e1 : Representation.IndV H.subtype V.ρ ≃ₗ[k] Representation.coindV H.subtype V.ρ :=
    LinearEquiv.ofLinearMap (Rep.indToCoind A) (Rep.coindToInd A)
      (Rep.coindToInd_indToCoind A) (Rep.indToCoind_coindToInd A)
  exact Representation.Equiv.mk e1 fun x => iso.hom.hom.isIntertwining' x

/-- The categorical induced representation `Representation.ind H.subtype V.ρ` of a
finite-dimensional representation `V : FDRep k H` of a subgroup `H ≤ G` of a finite group `G`
is finite-dimensional over `k`. -/
theorem finiteDimensional_indV.{u} {k G : Type u} [Field k] [Group G] [Finite G]
    (H : Subgroup G) (V : FDRep k H) :
    FiniteDimensional k (Representation.IndV H.subtype V.ρ) := by
  have : FiniteDimensional k (Representation.coindV H.subtype V.ρ) :=
    finiteDimensional_coindV H V.ρ
  exact (indEquivCoind H V).toLinearEquiv.symm.finiteDimensional

/-- **Character of the categorical induced representation `Representation.ind H.subtype V.ρ`:**
for any finite group `G`, subgroup `H ≤ G`, field `k` with `(Fintype.card H : k) ≠ 0`, and
`V : FDRep k H`, the character of `Representation.ind H.subtype V.ρ` equals
`indChar H V.character`. -/
theorem character_ind_eq_indChar.{u} {k G : Type u} [Field k] [Group G] [Fintype G]
    (H : Subgroup G) [Fintype H] [DecidablePred (· ∈ H)]
    (hcardH : (Fintype.card H : k) ≠ 0) (V : FDRep k H) (g : G) :
    (Representation.ind H.subtype V.ρ).character g = indChar H V.character g := by
  have : FiniteDimensional k (Representation.IndV H.subtype V.ρ) :=
    finiteDimensional_indV H V
  have : FiniteDimensional k (Representation.coindV H.subtype V.ρ) :=
    finiteDimensional_coindV H V.ρ
  have hchar_ind_coind :
      (Representation.ind H.subtype V.ρ).character g =
        (Representation.coind H.subtype V.ρ).character g :=
    congrFun (Representation.char_iso (indEquivCoind H V)) g
  have hinst : H.instFintypeSubtypeMemOfDecidablePred = ‹Fintype H› := Subsingleton.elim _ _
  have hcardH' : (@Fintype.card H H.instFintypeSubtypeMemOfDecidablePred : k) ≠ 0 := by
    rwa [hinst]
  have hcoind :=
    (Cslib.RepresentationTheory.CharactersAndMackey.coind_finrank_and_character H V.ρ).right
      hcardH' g
  rw [hchar_ind_coind, hcoind, hinst]
  unfold indChar
  congr 1
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun x => ?_
  simp only [Equiv.inv_apply, inv_inv]
  rfl

/-- **Character-theoretic Frobenius reciprocity:** for any finite group `G`, subgroup `H ≤ G`,
field `k` with `(Fintype.card G : k) ≠ 0`, function `φ : H → k`, and class function `ψ : G → k`,
`⟨Ind_H^G φ, ψ⟩_G = ⟨φ, Res_H^G ψ⟩_H`. -/
theorem frobenius_reciprocity_char {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [Fintype H] {k : Type*} [Field k]
    (hcardG : (Fintype.card G : k) ≠ 0) [DecidablePred (· ∈ H)]
    (φ : H → k) (ψ : G → k) (hψ : ∀ x g : G, ψ (x * g * x⁻¹) = ψ g) :
    charInner (indChar H φ) ψ = charInner φ (resChar H ψ) := by
  unfold charInner indChar resChar
  have hpull :
      (∑ g : G, ((Fintype.card H : k)⁻¹ *
          ∑ x : G, if hx : x⁻¹ * g * x ∈ H then φ ⟨x⁻¹ * g * x, hx⟩ else 0) * ψ g⁻¹) =
      (Fintype.card H : k)⁻¹ *
        ∑ x : G, ∑ g : G,
          (if hx : x⁻¹ * g * x ∈ H then φ ⟨x⁻¹ * g * x, hx⟩ else 0) * ψ g⁻¹ := by
    simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hpull]
  have hinner : ∀ x : G,
      (∑ g : G, (if hx : x⁻¹ * g * x ∈ H then φ ⟨x⁻¹ * g * x, hx⟩ else 0) * ψ g⁻¹) =
        ∑ h : H, φ h * ψ h.val⁻¹ := fun x => by
    let e : G ≃ G :=
      { toFun := fun y => x * y * x⁻¹
        invFun := fun g => x⁻¹ * g * x
        left_inv := fun y => by group
        right_inv := fun g => by group }
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
    have hterm : ∀ y : G,
        (if hx : x⁻¹ * (e y) * x ∈ H then φ ⟨x⁻¹ * (e y) * x, hx⟩ else 0) *
          ψ (e y)⁻¹ =
        if hy : y ∈ H then φ ⟨y, hy⟩ * ψ y⁻¹ else 0 := fun y => by
      have hconj : x⁻¹ * (e y) * x = y := by change x⁻¹ * (x * y * x⁻¹) * x = y; group
      have hinv : (e y)⁻¹ = x * y⁻¹ * x⁻¹ := by change (x * y * x⁻¹)⁻¹ = x * y⁻¹ * x⁻¹; group
      rw [hinv, hψ x y⁻¹]
      by_cases hy : y ∈ H
      · have h1 : x⁻¹ * (e y) * x ∈ H := by rwa [hconj]
        rw [dite_eq_left h1, dite_eq_left hy, show (⟨x⁻¹ * (e y) * x, h1⟩ : H) = ⟨y, hy⟩ from
          Subtype.ext hconj]
      · have h1 : x⁻¹ * (e y) * x ∉ H := by rwa [hconj]
        rw [dite_eq_right h1, dite_eq_right hy, zero_mul]
    simp_rw [hterm]
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ H)]
    have hneg : (∑ i : {y : G // ¬ y ∈ H},
        if hy : i.val ∈ H then φ ⟨i.val, hy⟩ * ψ i.val⁻¹ else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => dite_eq_right i.property
    rw [hneg, add_zero]
    exact Finset.sum_congr (congrArg (@Finset.univ H) (Subsingleton.elim _ _))
      fun h _ => dite_eq_left h.property
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc (Fintype.card G : k)⁻¹ * ((Fintype.card H : k)⁻¹ * ((Fintype.card G : k) *
          ∑ h : H, φ h * ψ h.val⁻¹))
      = ((Fintype.card G : k)⁻¹ * (Fintype.card G : k)) *
          ((Fintype.card H : k)⁻¹ * ∑ h : H, φ h * ψ h.val⁻¹) := by ring
    _ = (Fintype.card H : k)⁻¹ * ∑ h : H, φ h * ψ h.val⁻¹ := by
          rw [inv_mul_cancel₀ hcardG, one_mul]

/-- **Frobenius reciprocity for `FDRep` characters:** for `V : FDRep k H` and `W : FDRep k G`
over any field `k` with `(Fintype.card G : k) ≠ 0`,
`⟨Ind_H^G χ_V, χ_W⟩_G = ⟨χ_V, Res_H^G χ_W⟩_H`. -/
theorem frobenius_reciprocity_fdRep {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [Fintype H] {k : Type*} [Field k]
    (hcardG : (Fintype.card G : k) ≠ 0) [DecidablePred (· ∈ H)]
    (V : FDRep k H) (W : FDRep k G) :
    charInner (indChar H V.character) W.character =
      charInner V.character (resChar H W.character) :=
  frobenius_reciprocity_char H hcardG V.character W.character (fun x g => FDRep.char_conj W g x)

/-- **Frobenius reciprocity multiplicity identity:** for `V : FDRep k H` and `W : FDRep k G`
over any field `k` with `(Fintype.card G : k) ≠ 0`,
`⟨Ind_H^G χ_V, χ_W⟩_G = finrank_k Hom_H(V, Res_H^G W)`. -/
theorem frobenius_reciprocity_hom_finrank {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [Fintype H] {k : Type*} [Field k]
    (hcardG : (Fintype.card G : k) ≠ 0) [DecidablePred (· ∈ H)]
    (V : FDRep k H) (W : FDRep k G) :
    charInner (indChar H V.character) W.character =
      (Module.finrank k (V ⟶ FDRep.of (W.ρ.comp H.subtype)) : k) := by
  rw [frobenius_reciprocity_fdRep H hcardG, charInner_comm]
  let : Invertible (Nat.card H : k) := invertibleOfNonzero (by
    rw [Nat.card_eq_fintype_card]; exact card_subgroup_ne_zero H hcardG)
  have h := FDRep.scalar_product_char_eq_finrank_equivariant V (FDRep.of (W.ρ.comp H.subtype))
  rw [Nat.card_eq_fintype_card] at h
  exact h

end Frobenius

/-! ### Section 2: Pure-integer realizations of all 7 irreducible representations of `S₅` -/

/-- The symmetric group `S₅ = Equiv.Perm (Fin 5)`. -/
abbrev S5 : Type := Equiv.Perm (Fin 5)

/-- Dimensions `[1, 1, 4, 4, 5, 5, 6]` of the 7 irreducible representations of `S₅`. -/
@[expose] def s5Dim : Fin 7 → ℕ := ![1, 1, 4, 4, 5, 5, 6]

/-- List of the 7 irreducible representation dimensions of `S₅`. -/
@[expose] def s5IrrepDims : List ℕ := [1, 1, 4, 4, 5, 5, 6]

/-- Number of fixed points of a permutation `g : S5` on `Fin 5`. -/
@[expose] def s5FixCount (g : S5) : ℕ :=
  (Finset.univ.filter fun i : Fin 5 => g i = i).card

/-- Conjugacy-class index `0..6` of `g : S5`, uniquely determined by `(fix(g), fix(g²))`:
`0 = (1⁵)` (1), `1 = (2,1³)` (10), `2 = (2²,1)` (15), `3 = (3,1²)` (20),
`4 = (3,2)` (20), `5 = (4,1)` (30), `6 = (5)` (24). -/
@[expose] def s5Class (g : S5) : Fin 7 :=
  match s5FixCount g, s5FixCount (g ^ 2) with
  | 5, 5 => 0
  | 3, 5 => 1
  | 1, 5 => 2
  | 2, 2 => 3
  | 0, 2 => 4
  | 1, 1 => 5
  | _, _ => 6

/-- Exact integer `7 × 7` character table of `S₅` indexed by `(irrep : Fin 7, class : Fin 7)`. -/
@[expose] def s5CharTable (k c : Fin 7) : ℤ :=
  match k.val, c.val with
  | 0, _ => 1
  | 1, 0 => 1 | 1, 1 => -1 | 1, 2 => 1 | 1, 3 => 1 | 1, 4 => -1 | 1, 5 => -1 | 1, _ => 1
  | 2, 0 => 4 | 2, 1 => 2 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => -1 | 2, 5 => 0 | 2, _ => -1
  | 3, 0 => 4 | 3, 1 => -2 | 3, 2 => 0 | 3, 3 => 1 | 3, 4 => 1 | 3, 5 => 0 | 3, _ => -1
  | 4, 0 => 5 | 4, 1 => 1 | 4, 2 => 1 | 4, 3 => -1 | 4, 4 => 1 | 4, 5 => -1 | 4, _ => 0
  | 5, 0 => 5 | 5, 1 => -1 | 5, 2 => 1 | 5, 3 => -1 | 5, 4 => -1 | 5, 5 => 1 | 5, _ => 0
  | _, 0 => 6 | _, 1 => 0 | _, 2 => -2 | _, 3 => 0 | _, 4 => 0 | _, 5 => 0 | _, _ => 1

/-! #### 4D standard permutation representation over `ℤ` -/

/-- Pure-integer `4 × 4` matrix of `g : S5` on `{v : Fin 5 → ℤ | ∑ v = 0}` in basis `e_j - e_4`. -/
private def s5StdMatZ (g : S5) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j =>
    (if g j.castSucc = i.castSucc then (1 : ℤ) else 0) -
      (if g 4 = i.castSucc then 1 else 0)

private theorem s5StdMatZ_one : s5StdMatZ 1 = 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> decide

private theorem s5StdMatZ_mul (π σ : S5) :
    s5StdMatZ (π * σ) = s5StdMatZ π * s5StdMatZ σ := by
  refine Matrix.ext fun i j => ?_
  have hcol : ∀ a : Fin 5,
      (∑ k : Fin 4, s5StdMatZ π i k * (if a = k.castSucc then (1 : ℤ) else 0)) =
        (if π a = i.castSucc then (1 : ℤ) else 0) - (if π 4 = i.castSucc then 1 else 0) := by
    intro a
    let f : Fin 5 → ℤ := fun x =>
      ((if π x = i.castSucc then (1 : ℤ) else 0) - (if π 4 = i.castSucc then 1 else 0)) *
        (if a = x then 1 else 0)
    have hsplit : ∑ x : Fin 5, f x = (∑ k : Fin 4, f k.castSucc) + f 4 := Fin.sum_univ_castSucc f
    have hf4 : f 4 = 0 := by simp only [f, sub_self, zero_mul]
    have hfull : ∑ x : Fin 5, f x =
        (if π a = i.castSucc then (1 : ℤ) else 0) - (if π 4 = i.castSucc then 1 else 0) := by
      simp only [f, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    change ∑ k : Fin 4, f k.castSucc = _
    linarith
  simp only [Matrix.mul_apply]
  change _ = ∑ k : Fin 4, s5StdMatZ π i k *
    ((if σ j.castSucc = k.castSucc then (1 : ℤ) else 0) - (if σ 4 = k.castSucc then 1 else 0))
  simp only [mul_sub, Finset.sum_sub_distrib, hcol, sub_sub_sub_cancel_right]
  rfl

private theorem trace_s5StdMatZ (g : S5) : (s5StdMatZ g).trace = (s5FixCount g : ℤ) - 1 := by
  let f : Fin 5 → ℤ := fun a =>
    (if g a = a then (1 : ℤ) else 0) - (if g 4 = a then 1 else 0)
  have hsplit : ∑ a : Fin 5, f a = (∑ i : Fin 4, f i.castSucc) + f 4 := Fin.sum_univ_castSucc f
  have hf4 : f 4 = 0 := by simp only [f, sub_self]
  have hfull : ∑ a : Fin 5, f a = (s5FixCount g : ℤ) - 1 := by
    dsimp only [f]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _),
      Finset.sum_boole]
    rfl
  change ∑ i : Fin 4, f i.castSucc = _
  linarith

/-! #### 5D irreducible representation over `ℤ` (symmetric zero-diagonal zero-row-sum matrices) -/

/-- Pure-integer basis of the 5D space of symmetric zero-diagonal zero-row-sum `5 × 5` integer
matrices corresponding to the free coordinates `(X₀₁, X₀₂, X₀₃, X₁₂, X₁₃)`. -/
private def w5BasisZ : Fin 5 → Matrix (Fin 5) (Fin 5) ℤ
  | ⟨0, _⟩ => !![ 0,  1,  0,  0, -1;
                  1,  0,  0,  0, -1;
                  0,  0,  0, -1,  1;
                  0,  0, -1,  0,  1;
                 -1, -1,  1,  1,  0]
  | ⟨1, _⟩ => !![ 0,  0,  1,  0, -1;
                  0,  0,  0,  0,  0;
                  1,  0,  0, -1,  0;
                  0,  0, -1,  0,  1;
                 -1,  0,  0,  1,  0]
  | ⟨2, _⟩ => !![ 0,  0,  0,  1, -1;
                  0,  0,  0,  0,  0;
                  0,  0,  0, -1,  1;
                  1,  0, -1,  0,  0;
                 -1,  0,  1,  0,  0]
  | ⟨3, _⟩ => !![ 0,  0,  0,  0,  0;
                  0,  0,  1,  0, -1;
                  0,  1,  0, -1,  0;
                  0,  0, -1,  0,  1;
                  0, -1,  0,  1,  0]
  | ⟨4, _⟩ => !![ 0,  0,  0,  0,  0;
                  0,  0,  0,  1, -1;
                  0,  0,  0, -1,  1;
                  0,  1, -1,  0,  0;
                  0, -1,  1,  0,  0]

/-- Coordinate projection `(X₀₁, X₀₂, X₀₃, X₁₂, X₁₃)` on `5 × 5` integer matrices. -/
private def w5ProjZ (X : Matrix (Fin 5) (Fin 5) ℤ) : Fin 5 → ℤ
  | ⟨0, _⟩ => X 0 1
  | ⟨1, _⟩ => X 0 2
  | ⟨2, _⟩ => X 0 3
  | ⟨3, _⟩ => X 1 2
  | ⟨4, _⟩ => X 1 3

private theorem w5BasisZ_symm (k a b : Fin 5) : w5BasisZ k a b = w5BasisZ k b a := by
  fin_cases k <;> fin_cases a <;> fin_cases b <;> rfl

private theorem w5BasisZ_diag (k a : Fin 5) : w5BasisZ k a a = 0 := by
  fin_cases k <;> fin_cases a <;> rfl

private theorem w5BasisZ_row_sum (k a : Fin 5) : ∑ b : Fin 5, w5BasisZ k a b = 0 := by
  fin_cases k <;> fin_cases a <;> decide

private theorem w5ProjZ_w5BasisZ (k i : Fin 5) :
    w5ProjZ (w5BasisZ k) i = if i = k then 1 else 0 := by
  fin_cases k <;> fin_cases i <;> rfl

private theorem w5BasisZ_repr {X : Matrix (Fin 5) (Fin 5) ℤ}
    (hsym : ∀ a b, X a b = X b a) (hdiag : ∀ a, X a a = 0)
    (hrow : ∀ a, ∑ b : Fin 5, X a b = 0) (a b : Fin 5) :
    X a b = ∑ k : Fin 5, w5ProjZ X k * w5BasisZ k a b := by
  have hr0 := hrow 0; have hr1 := hrow 1; have hr2 := hrow 2
  have hr3 := hrow 3; have hr4 := hrow 4
  simp only [Fin.sum_univ_five, hdiag, zero_add, add_zero] at hr0 hr1 hr2 hr3 hr4
  have s10 := hsym 1 0; have s20 := hsym 2 0; have s30 := hsym 3 0; have s40 := hsym 4 0
  have s21 := hsym 2 1; have s31 := hsym 3 1; have s41 := hsym 4 1
  have s32 := hsym 3 2; have s42 := hsym 4 2; have s43 := hsym 4 3
  have d0 := hdiag 0; have d1 := hdiag 1; have d2 := hdiag 2; have d3 := hdiag 3; have d4 := hdiag 4
  fin_cases a <;> fin_cases b <;>
    (simp only [Fin.sum_univ_five, w5ProjZ, w5BasisZ, Matrix.of_apply,
      Matrix.cons_val_zero', Matrix.cons_val_succ']
     simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
     linarith)

private def permConj5 (g : S5) (X : Matrix (Fin 5) (Fin 5) ℤ) : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun a b => X (g⁻¹ a) (g⁻¹ b)

/-- Pure-integer `5 × 5` matrix of the 5D irreducible representation `W₅` of `S₅`. -/
private def s5IrrepMat5Z (g : S5) : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j => w5ProjZ (permConj5 g (w5BasisZ j)) i

private theorem s5IrrepMat5Z_one : s5IrrepMat5Z 1 = 1 := by
  refine Matrix.ext fun i j => ?_
  have h1 : permConj5 1 (w5BasisZ j) = w5BasisZ j := Matrix.ext fun _ _ => rfl
  simp only [s5IrrepMat5Z, h1, w5ProjZ_w5BasisZ, Matrix.of_apply, Matrix.one_apply]

private theorem s5IrrepMat5Z_mul (g h : S5) :
    s5IrrepMat5Z (g * h) = s5IrrepMat5Z g * s5IrrepMat5Z h := by
  refine Matrix.ext fun i j => ?_
  set Y := permConj5 h (w5BasisZ j)
  have hY_sym : ∀ a b, Y a b = Y b a := fun a b => w5BasisZ_symm j _ _
  have hY_diag : ∀ a, Y a a = 0 := fun a => w5BasisZ_diag j _
  have hY_row : ∀ a, ∑ b : Fin 5, Y a b = 0 := fun a => by
    change ∑ b : Fin 5, w5BasisZ j (h⁻¹ a) (h⁻¹ b) = 0
    rw [Fintype.sum_equiv h⁻¹ _ _ (fun _ => rfl)]
    exact w5BasisZ_row_sum j _
  have hdecomp : ∀ a b : Fin 5, Y a b = ∑ k : Fin 5, w5ProjZ Y k * w5BasisZ k a b := fun a b =>
    w5BasisZ_repr hY_sym hY_diag hY_row a b
  have hgh : ∀ a b : Fin 5, permConj5 (g * h) (w5BasisZ j) a b = Y (g⁻¹ a) (g⁻¹ b) := fun a b => by
    simp only [permConj5, Y, Matrix.of_apply, _root_.mul_inv_rev, Perm.mul_apply]
  have hproj : ∀ (f : Fin 5 → Matrix (Fin 5) (Fin 5) ℤ) (a : Fin 5),
      w5ProjZ (Matrix.of fun r s => ∑ k : Fin 5, w5ProjZ Y k * f k r s) a =
        ∑ k : Fin 5, w5ProjZ Y k * w5ProjZ (f k) a := fun f a => by
    fin_cases a <;> rfl
  have hlhs : permConj5 (g * h) (w5BasisZ j) =
      Matrix.of fun r s => ∑ k : Fin 5, w5ProjZ Y k * permConj5 g (w5BasisZ k) r s := by
    refine Matrix.ext fun r s => ?_
    rw [hgh, hdecomp]
    rfl
  simp only [s5IrrepMat5Z, Matrix.of_apply, Matrix.mul_apply, hlhs, hproj]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-! #### 6D exterior-square representation `Λ²(std)` over `ℤ` -/

/-- The 6 ordered pairs `(a, b)` with `0 ≤ a < b < 4` indexing `Λ²(ℤ⁴)`. -/
private def wedgePair4 : Fin 6 → Fin 4 × Fin 4
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (0, 2)
  | ⟨2, _⟩ => (0, 3)
  | ⟨3, _⟩ => (1, 2)
  | ⟨4, _⟩ => (1, 3)
  | ⟨5, _⟩ => (2, 3)

/-- Exterior square `Λ² M : Matrix (Fin 6) (Fin 6) ℤ` of a `4 × 4` integer matrix `M`
given by its `2 × 2` minors. -/
private def wedge2Mat4Z (M : Matrix (Fin 4) (Fin 4) ℤ) : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun p q =>
    M (wedgePair4 p).1 (wedgePair4 q).1 * M (wedgePair4 p).2 (wedgePair4 q).2 -
      M (wedgePair4 p).1 (wedgePair4 q).2 * M (wedgePair4 p).2 (wedgePair4 q).1

private theorem wedge2Mat4Z_one : wedge2Mat4Z 1 = 1 := by
  refine Matrix.ext fun p q => ?_
  fin_cases p <;> fin_cases q <;> decide

private theorem cauchy_binet_2x2 (A B : Matrix (Fin 4) (Fin 4) ℤ) (a b c d : Fin 4) :
    (A * B) a c * (A * B) b d - (A * B) a d * (A * B) b c =
      ∑ r : Fin 6,
        (A a (wedgePair4 r).1 * A b (wedgePair4 r).2 -
          A a (wedgePair4 r).2 * A b (wedgePair4 r).1) *
        (B (wedgePair4 r).1 c * B (wedgePair4 r).2 d -
          B (wedgePair4 r).1 d * B (wedgePair4 r).2 c) := by
  simp only [Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_four, wedgePair4]
  ring

private theorem wedge2Mat4Z_mul (A B : Matrix (Fin 4) (Fin 4) ℤ) :
    wedge2Mat4Z (A * B) = wedge2Mat4Z A * wedge2Mat4Z B := by
  refine Matrix.ext fun p q => ?_
  simpa only [wedge2Mat4Z, Matrix.of_apply, Matrix.mul_apply] using
    cauchy_binet_2x2 A B (wedgePair4 p).1 (wedgePair4 p).2 (wedgePair4 q).1 (wedgePair4 q).2

/-- Algebraic exterior-square trace identity `2 * tr(Λ² M) = tr(M)² - tr(M²)` for every
`4 × 4` integer matrix `M`. -/
private theorem two_mul_trace_wedge2Mat4Z (M : Matrix (Fin 4) (Fin 4) ℤ) :
    2 * (wedge2Mat4Z M).trace = M.trace ^ 2 - (M * M).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, wedge2Mat4Z, Matrix.of_apply, Matrix.mul_apply,
    Fin.sum_univ_six, Fin.sum_univ_four, wedgePair4]
  ring

/-! #### Unified family of all 7 pure-integer irreducible representations of `S₅` -/

/-- All 7 pure-integer irreducible matrix representations of `S₅`, indexed by `k : Fin 7`
with dimensions `[1, 1, 4, 4, 5, 5, 6]`. -/
def s5IrrepMatZ (k : Fin 7) : S5 →* Matrix (Fin (s5Dim k)) (Fin (s5Dim k)) ℤ :=
  match k with
  | ⟨0, _⟩ =>
    { toFun := fun _ => 1
      map_one' := rfl
      map_mul' := fun _ _ => (Matrix.mul_one 1).symm }
  | ⟨1, _⟩ =>
    { toFun := fun g => ((Perm.sign g : ℤ)) • (1 : Matrix (Fin 1) (Fin 1) ℤ)
      map_one' := by simp only [map_one, Units.val_one, one_smul]; rfl
      map_mul' := fun g h => by
        change ((Perm.sign (g * h) : ℤ)) • (1 : Matrix (Fin 1) (Fin 1) ℤ) =
          ((Perm.sign g : ℤ)) • (1 : Matrix (Fin 1) (Fin 1) ℤ) *
            ((Perm.sign h : ℤ)) • (1 : Matrix (Fin 1) (Fin 1) ℤ)
        rw [map_mul, Units.val_mul, smul_mul_smul_comm, Matrix.mul_one] }
  | ⟨2, _⟩ =>
    { toFun := s5StdMatZ
      map_one' := s5StdMatZ_one
      map_mul' := s5StdMatZ_mul }
  | ⟨3, _⟩ =>
    { toFun := fun g => ((Perm.sign g : ℤ)) • s5StdMatZ g
      map_one' := by simp only [map_one, Units.val_one, one_smul, s5StdMatZ_one]; rfl
      map_mul' := fun g h => by
        rw [map_mul, Units.val_mul, s5StdMatZ_mul, ← smul_mul_smul_comm]; rfl }
  | ⟨4, _⟩ =>
    { toFun := s5IrrepMat5Z
      map_one' := s5IrrepMat5Z_one
      map_mul' := s5IrrepMat5Z_mul }
  | ⟨5, _⟩ =>
    { toFun := fun g => ((Perm.sign g : ℤ)) • s5IrrepMat5Z g
      map_one' := by simp only [map_one, Units.val_one, one_smul, s5IrrepMat5Z_one]; rfl
      map_mul' := fun g h => by
        rw [map_mul, Units.val_mul, s5IrrepMat5Z_mul, ← smul_mul_smul_comm]; rfl }
  | ⟨6, _⟩ =>
    { toFun := fun g => wedge2Mat4Z (s5StdMatZ g)
      map_one' := by rw [s5StdMatZ_one, wedge2Mat4Z_one]; rfl
      map_mul' := fun g h => by rw [s5StdMatZ_mul, wedge2Mat4Z_mul]; rfl }

/-- Scalar-lifted invertible matrix representation `S₅ →* GL(s5Dim k, R)` over any commutative
ring `R`. -/
@[expose] def s5IrrepGL (R : Type*) [CommRing R] (k : Fin 7) :
    S5 →* Matrix.GeneralLinearGroup (Fin (s5Dim k)) R where
  toFun g :=
    { val := (Int.castRingHom R).mapMatrix (s5IrrepMatZ k g)
      inv := (Int.castRingHom R).mapMatrix (s5IrrepMatZ k g⁻¹)
      val_inv := by rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
      inv_val := by rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one] }
  map_one' := Units.ext (by
    change (Int.castRingHom R).mapMatrix (s5IrrepMatZ k 1) = 1
    rw [map_one, map_one])
  map_mul' g h := Units.ext (by
    change (Int.castRingHom R).mapMatrix (s5IrrepMatZ k (g * h)) =
      (Int.castRingHom R).mapMatrix (s5IrrepMatZ k g) *
        (Int.castRingHom R).mapMatrix (s5IrrepMatZ k h)
    rw [map_mul, map_mul])

/-- Underlying matrix of `s5IrrepGL R k g`. -/
@[simp] theorem s5IrrepGL_val (R : Type*) [CommRing R] (k : Fin 7) (g : S5) :
    (s5IrrepGL R k g).val = (Int.castRingHom R).mapMatrix (s5IrrepMatZ k g) := rfl

/-- Trace of `s5IrrepGL R k g` equals the cast of `(s5IrrepMatZ k g).trace`. -/
theorem trace_s5IrrepGL (R : Type*) [CommRing R] (k : Fin 7) (g : S5) :
    (s5IrrepGL R k g).val.trace = ((s5IrrepMatZ k g).trace : R) := by
  simp only [s5IrrepGL_val, Matrix.trace, Matrix.diag_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, Int.coe_castRingHom]
  exact (Int.cast_sum _ _).symm

/-- The 7 irreducible representations of `S₅` bundled as objects of `FDRep R S5`. -/
@[expose] noncomputable def s5FDRep (R : Type*) [CommRing R] (k : Fin 7) : FDRep R S5 :=
  FDRep.of
    { toFun := fun g => Matrix.mulVecLin (s5IrrepGL R k g).val
      map_one' := by simp only [map_one, Units.val_one, Matrix.mulVecLin_one]; rfl
      map_mul' := fun g h => by
        simp only [map_mul, Units.val_mul, Matrix.mulVecLin_mul]; rfl }

/-- Exact dimension of `s5FDRep R k`. -/
theorem finrank_s5FDRep (R : Type*) [CommRing R] [StrongRankCondition R] (k : Fin 7) :
    Module.finrank R (s5FDRep R k) = s5Dim k :=
  Module.finrank_fin_fun R

/-- Character of `s5FDRep K k` over any field `K` equals the cast of `(s5IrrepMatZ k g).trace`. -/
theorem character_s5FDRep (K : Type*) [Field K] (k : Fin 7) (g : S5) :
    (s5FDRep K k).character g = ((s5IrrepMatZ k g).trace : K) := by
  change LinearMap.trace K (Fin (s5Dim k) → K) (Matrix.mulVecLin (s5IrrepGL K k g).val) = _
  rw [Matrix.trace_mulVecLin_eq, trace_s5IrrepGL]

/-! ### Section 3: Exact character table, orthonormality, Schur orthogonality, and completeness -/

private def s5P2 : S5 := Equiv.swap 1 4 * Equiv.swap 2 3
private def s5P3 : S5 := Equiv.swap 1 4 * Equiv.swap 4 2
private def s5P5 : S5 := Equiv.addRight (1 : Fin 5)

private def s5Pv : Fin 4 → S5
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => s5P2
  | ⟨2, _⟩ => s5P3 * s5P2 * s5P3 ^ 2
  | ⟨3, _⟩ => s5P3 ^ 2 * s5P2 * s5P3

/-- Explicit bijection parameter `Fin 2 × Fin 5 × Fin 4 × Fin 3 → S5` splitting `S₅ = A₅ ∪ s·A₅`. -/
private def s5Param : Fin 2 × Fin 5 × Fin 4 × Fin 3 → S5
  | (b, j, i, c) =>
    (if b = 0 then (1 : S5) else Equiv.swap 0 1) * (s5P5 ^ j.val * (s5Pv i * s5P3 ^ c.val))

/-- Direct `Fin 5 → Fin 5` action matching `s5Param` without `Equiv.Perm` closure chains. -/
private def s5Act : Fin 2 × Fin 5 × Fin 4 × Fin 3 → Fin 5 → Fin 5
  | (b, j, i, c), x =>
    let x1 : Fin 5 := match c.val, x.val with
      | 0, _ => x
      | 1, 0 => 0 | 1, 1 => 4 | 1, 2 => 1 | 1, 3 => 3 | 1, _ => 2
      | _, 0 => 0 | _, 1 => 2 | _, 2 => 4 | _, 3 => 3 | _, _ => 1
    let x2 : Fin 5 := match i.val, x1.val with
      | 0, _ => x1
      | 1, 0 => 0 | 1, 1 => 4 | 1, 2 => 3 | 1, 3 => 2 | 1, _ => 1
      | 2, 0 => 0 | 2, 1 => 3 | 2, 2 => 4 | 2, 3 => 1 | 2, _ => 2
      | _, 0 => 0 | _, 1 => 2 | _, 2 => 1 | _, 3 => 4 | _, _ => 3
    let x3 : Fin 5 := x2 + j
    if b = 0 then x3 else match x3.val with | 0 => 1 | 1 => 0 | _ => x3

private theorem s5Param_eq_s5Act (p : Fin 2 × Fin 5 × Fin 4 × Fin 3) (x : Fin 5) :
    s5Param p x = s5Act p x := by
  rcases p with ⟨b, j, i, c⟩
  have h5 : ∀ (k y : Fin 5), (s5P5 ^ k.val) y = y + k := fun k y => by
    fin_cases k <;> fin_cases y <;> decide
  have hc : ∀ (d : Fin 3) (y : Fin 5), (s5P3 ^ d.val) y = s5Act (0, 0, 0, d) y := fun d y => by
    fin_cases d <;> fin_cases y <;> decide
  have hi : ∀ (a : Fin 4) (y : Fin 5), s5Pv a y = s5Act (0, 0, a, 0) y := fun a y => by
    fin_cases a <;> fin_cases y <;> decide
  have hsw : ∀ y : Fin 5, Equiv.swap (0 : Fin 5) 1 y =
      match y.val with | 0 => 1 | 1 => 0 | _ => y := fun y => by fin_cases y <;> decide
  change (if b = 0 then (1 : S5) else Equiv.swap 0 1)
    ((s5P5 ^ j.val) (s5Pv i ((s5P3 ^ c.val) x))) = s5Act (b, j, i, c) x
  rw [h5, hi, hc]
  fin_cases b
  · simp [s5Act]
  · simp [s5Act, hsw]

private theorem sign_s5Param (p : Fin 2 × Fin 5 × Fin 4 × Fin 3) :
    Perm.sign (s5Param p) = if p.1 = 0 then 1 else -1 := by
  rcases p with ⟨b, j, i, c⟩
  have hp2 : Perm.sign s5P2 = 1 := by decide
  have hp3 : Perm.sign s5P3 = 1 := by decide
  have hp5 : Perm.sign s5P5 = 1 := by decide
  have hpv : Perm.sign (s5Pv i) = 1 := by
    fin_cases i <;> simp [s5Pv, hp2, hp3]
  have hs01 : Perm.sign (Equiv.swap (0 : Fin 5) 1) = -1 := Perm.sign_swap (by decide)
  simp only [s5Param, map_mul, map_pow, hp5, hpv, hp3, one_pow, mul_one]
  fin_cases b
  · simp
  · simp [hs01]

private noncomputable def s5Equiv : Fin 2 × Fin 5 × Fin 4 × Fin 3 ≃ S5 :=
  Equiv.ofBijective s5Param
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨by
        rintro ⟨b₁, j₁, i₁, c₁⟩ ⟨b₂, j₂, i₂, c₂⟩ h
        have hsign : Perm.sign (s5Param (b₁, j₁, i₁, c₁)) =
            Perm.sign (s5Param (b₂, j₂, i₂, c₂)) := congrArg Perm.sign h
        rw [sign_s5Param, sign_s5Param] at hsign
        have hb : b₁ = b₂ := by
          fin_cases b₁ <;> fin_cases b₂
          · rfl
          · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte,
              Fin.reduceEq] at hsign
            exact absurd hsign (by decide)
          · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte,
              Fin.reduceEq] at hsign
            exact absurd hsign (by decide)
          · rfl
        subst hb
        have heven : s5Param (0, j₁, i₁, c₁) = s5Param (0, j₂, i₂, c₂) := by
          fin_cases b₁
          · exact h
          · simp only [s5Param, Fin.isValue, ↓reduceIte] at h ⊢
            exact mul_left_cancel h
        have h0 : s5Act (0, j₁, i₁, c₁) 0 = s5Act (0, j₂, i₂, c₂) 0 := by
          rw [← s5Param_eq_s5Act, ← s5Param_eq_s5Act, heven]
        have hj : j₁ = j₂ := by
          have ha : ∀ (j : Fin 5) (i : Fin 4) (c : Fin 3), s5Act (0, j, i, c) 0 = j := by
            decide
          rwa [ha, ha] at h0
        subst hj
        have hpt : ∀ x : Fin 5, s5Act (0, j₁, i₁, c₁) x = s5Act (0, j₁, i₂, c₂) x := fun x => by
          rw [← s5Param_eq_s5Act, ← s5Param_eq_s5Act, heven]
        have hinj12 : ∀ (j : Fin 5) (a₁ a₂ : Fin 4) (d₁ d₂ : Fin 3),
            (∀ x : Fin 5, s5Act (0, j, a₁, d₁) x = s5Act (0, j, a₂, d₂) x) →
            a₁ = a₂ ∧ d₁ = d₂ := by decide
        obtain ⟨hi, hc⟩ := hinj12 j₁ i₁ i₂ c₁ c₂ hpt
        subst hi; subst hc; rfl,
      by simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]; decide⟩)

private def s5ActFix (p : Fin 2 × Fin 5 × Fin 4 × Fin 3) : ℕ :=
  (Finset.univ.filter fun i : Fin 5 => s5Act p i = i).card

private def s5ActFix2 (p : Fin 2 × Fin 5 × Fin 4 × Fin 3) : ℕ :=
  (Finset.univ.filter fun i : Fin 5 => s5Act p (s5Act p i) = i).card

private def s5ActClass (p : Fin 2 × Fin 5 × Fin 4 × Fin 3) : Fin 7 :=
  match s5ActFix p, s5ActFix2 p with
  | 5, 5 => 0
  | 3, 5 => 1
  | 1, 5 => 2
  | 2, 2 => 3
  | 0, 2 => 4
  | 1, 1 => 5
  | _, _ => 6

private theorem s5FixCount_s5Equiv (p : Fin 2 × Fin 5 × Fin 4 × Fin 3) :
    s5FixCount (s5Equiv p) = s5ActFix p := by
  simp only [s5FixCount, s5ActFix, s5Equiv, Equiv.ofBijective_apply, s5Param_eq_s5Act]

private theorem s5FixCount_sq_s5Equiv (p : Fin 2 × Fin 5 × Fin 4 × Fin 3) :
    s5FixCount ((s5Equiv p) ^ 2) = s5ActFix2 p := by
  simp only [s5FixCount, s5ActFix2, s5Equiv, Equiv.ofBijective_apply, sq, Perm.mul_apply,
    s5Param_eq_s5Act]

private theorem s5Class_s5Equiv (p : Fin 2 × Fin 5 × Fin 4 × Fin 3) :
    s5Class (s5Equiv p) = s5ActClass p := by
  simp only [s5Class, s5ActClass, s5FixCount_s5Equiv, s5FixCount_sq_s5Equiv]

private theorem s5ActClass_cards :
    (Finset.univ.filter fun p => s5ActClass p = 0).card = 1 ∧
    (Finset.univ.filter fun p => s5ActClass p = 1).card = 10 ∧
    (Finset.univ.filter fun p => s5ActClass p = 2).card = 15 ∧
    (Finset.univ.filter fun p => s5ActClass p = 3).card = 20 ∧
    (Finset.univ.filter fun p => s5ActClass p = 4).card = 20 ∧
    (Finset.univ.filter fun p => s5ActClass p = 5).card = 30 ∧
    (Finset.univ.filter fun p => s5ActClass p = 6).card = 24 := by
  decide

private def s5ClassFixVal : Fin 7 → ℕ := ![5, 3, 1, 2, 0, 1, 0]
private def s5ClassFix2Val : Fin 7 → ℕ := ![5, 5, 5, 2, 2, 1, 0]
private def s5ClassParityBit : Fin 7 → Fin 2 := ![0, 1, 0, 0, 1, 1, 0]
private def s5ClassSignVal : Fin 7 → ℤˣ := ![1, -1, 1, 1, -1, -1, 1]

private theorem s5Act_class_stats (p : Fin 2 × Fin 5 × Fin 4 × Fin 3) :
    s5ActFix p = s5ClassFixVal (s5ActClass p) ∧
    s5ActFix2 p = s5ClassFix2Val (s5ActClass p) ∧
    p.1 = s5ClassParityBit (s5ActClass p) := by
  rcases p with ⟨b, j, i, c⟩
  fin_cases b <;> fin_cases j <;> revert i c <;> decide

private theorem s5Class_stats (g : S5) :
    s5FixCount g = s5ClassFixVal (s5Class g) ∧
    s5FixCount (g ^ 2) = s5ClassFix2Val (s5Class g) ∧
    Perm.sign g = s5ClassSignVal (s5Class g) := by
  obtain ⟨p, rfl⟩ := s5Equiv.surjective g
  rw [s5Class_s5Equiv, s5FixCount_s5Equiv, s5FixCount_sq_s5Equiv]
  obtain ⟨hf, hf2, hb⟩ := s5Act_class_stats p
  refine ⟨hf, hf2, ?_⟩
  have hs : Perm.sign (s5Equiv p) = if p.1 = 0 then 1 else -1 := sign_s5Param p
  rw [hs, hb]
  generalize s5ActClass p = c
  fin_cases c <;> decide

private theorem s5FixCount_inv (g : S5) : s5FixCount g⁻¹ = s5FixCount g := by
  unfold s5FixCount
  refine Finset.card_bij (fun i _ => i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (g.symm_apply_eq.mp hi).symm
  · intro _ _ _ _ h; exact h
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨i, g.symm_apply_eq.mpr hi.symm, rfl⟩

private theorem s5Class_inv (g : S5) : s5Class g⁻¹ = s5Class g := by
  unfold s5Class
  rw [s5FixCount_inv, inv_pow, s5FixCount_inv]

private theorem s5Class_eq_zero_iff (g : S5) : s5Class g = 0 ↔ g = 1 := by
  constructor
  · intro hc
    have h5 : s5FixCount g = 5 := by rw [(s5Class_stats g).left, hc]; rfl
    have hall : (Finset.univ.filter fun i : Fin 5 => g i = i) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simpa [s5FixCount] using h5.ge)
    refine Perm.ext fun i => ?_
    have hi : i ∈ Finset.univ.filter (fun j : Fin 5 => g j = j) := hall.symm ▸ Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).right
  · rintro rfl; decide

/-- Weighted class-sum formula on `S₅`:
`∑ g : S5, f (s5Class g) = f 0 + 10 f 1 + 15 f 2 + 20 f 3 + 20 f 4 + 30 f 5 + 24 f 6`. -/
private theorem sum_s5Class {R : Type*} [AddCommMonoid R] (f : Fin 7 → R) :
    (∑ g : S5, f (s5Class g)) =
      1 • f 0 + 10 • f 1 + 15 • f 2 + 20 • f 3 + 20 • f 4 + 30 • f 5 + 24 • f 6 := by
  rw [← Fintype.sum_equiv s5Equiv _ _ (fun _ => rfl)]
  simp_rw [s5Class_s5Equiv]
  rw [← Finset.sum_fiberwise_of_maps_to (g := s5ActClass) (fun _ _ => mem_univ _)]
  have hterm : ∀ c : Fin 7,
      (∑ p ∈ Finset.univ.filter (fun p => s5ActClass p = c), f (s5ActClass p)) =
        (Finset.univ.filter fun p => s5ActClass p = c).card • f c := fun c => by
    calc (∑ p ∈ Finset.univ.filter (fun p => s5ActClass p = c), f (s5ActClass p))
        = ∑ _p ∈ Finset.univ.filter (fun p => s5ActClass p = c), f c :=
            Finset.sum_congr rfl fun p hp => congrArg f (Finset.mem_filter.mp hp).right
      _ = (Finset.univ.filter fun p => s5ActClass p = c).card • f c := Finset.sum_const _
  simp_rw [hterm]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := s5ActClass_cards
  rw [Fin.sum_univ_seven, h0, h1, h2, h3, h4, h5, h6]

/-- Fast pointwise trace of `w5` evaluated via `s5Act` on `Fin 2 × Fin 5 × Fin 4 × Fin 3`. -/
private def w5ActTrace (p : Fin 2 × Fin 5 × Fin 4 × Fin 3) : ℤ :=
  let f := s5Act p
  w5BasisZ 0 (f 0) (f 1) +
  w5BasisZ 1 (f 0) (f 2) +
  w5BasisZ 2 (f 0) (f 3) +
  w5BasisZ 3 (f 1) (f 2) +
  w5BasisZ 4 (f 1) (f 3)

private theorem two_mul_w5ActTrace (p : Fin 2 × Fin 5 × Fin 4 × Fin 3) :
    2 * w5ActTrace p =
      (s5ActFix p : ℤ) ^ 2 - 4 * (s5ActFix p : ℤ) + (s5ActFix2 p : ℤ) := by
  rcases p with ⟨b, j, i, c⟩
  fin_cases b <;> fin_cases j <;> revert i c <;> decide

private theorem trace_s5IrrepMat5Z_inv_eq (p : Fin 2 × Fin 5 × Fin 4 × Fin 3) :
    (s5IrrepMat5Z (s5Equiv p)⁻¹).trace = w5ActTrace p := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_five, s5IrrepMat5Z, Matrix.of_apply,
    w5ProjZ, permConj5, inv_inv, w5ActTrace, s5Equiv, Equiv.ofBijective_apply, s5Param_eq_s5Act]

private theorem two_mul_trace_s5IrrepMat5Z (g : S5) :
    2 * (s5IrrepMat5Z g).trace =
      (s5FixCount g : ℤ) ^ 2 - 4 * (s5FixCount g : ℤ) + (s5FixCount (g ^ 2) : ℤ) := by
  obtain ⟨p, hp⟩ := s5Equiv.surjective g⁻¹
  have hg : g = (s5Equiv p)⁻¹ := by rw [hp, inv_inv]
  rw [hg, trace_s5IrrepMat5Z_inv_eq, two_mul_w5ActTrace]
  rw [s5FixCount_inv, s5FixCount_s5Equiv, inv_pow, s5FixCount_inv, s5FixCount_sq_s5Equiv]

private theorem card_s5_eq : Fintype.card S5 = 120 := by
  simp only [Fintype.card_perm, Fintype.card_fin]
  decide

/-- **Exact character table verification:** for every `k : Fin 7` and `g : S5`, the trace of
`s5IrrepMatZ k g` equals `s5CharTable k (s5Class g)`. -/
theorem trace_s5IrrepMatZ_eq_table (k : Fin 7) (g : S5) :
    (s5IrrepMatZ k g).trace = s5CharTable k (s5Class g) := by
  obtain ⟨hf, hf2, hs⟩ := s5Class_stats g
  have h5 : (s5IrrepMat5Z g).trace = s5CharTable 4 (s5Class g) := by
    have h2tr := two_mul_trace_s5IrrepMat5Z g
    rw [hf, hf2] at h2tr
    have hval : 2 * s5CharTable 4 (s5Class g) =
        (s5ClassFixVal (s5Class g) : ℤ) ^ 2 - 4 * (s5ClassFixVal (s5Class g) : ℤ) +
          (s5ClassFix2Val (s5Class g) : ℤ) := by
      generalize s5Class g = c; fin_cases c <;> decide
    omega
  fin_cases k <;> dsimp only
  · change (1 : Matrix (Fin 1) (Fin 1) ℤ).trace = s5CharTable 0 (s5Class g)
    rw [Matrix.trace_one, Fintype.card_fin]
    generalize s5Class g = c; fin_cases c <;> decide
  · change ((Perm.sign g : ℤ) • (1 : Matrix (Fin 1) (Fin 1) ℤ)).trace = s5CharTable 1 (s5Class g)
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, Nat.cast_one, mul_one,
      hs]
    generalize s5Class g = c; fin_cases c <;> decide
  · change (s5StdMatZ g).trace = s5CharTable 2 (s5Class g)
    rw [trace_s5StdMatZ, hf]
    generalize s5Class g = c; fin_cases c <;> decide
  · change ((Perm.sign g : ℤ) • s5StdMatZ g).trace = s5CharTable 3 (s5Class g)
    rw [Matrix.trace_smul, smul_eq_mul, trace_s5StdMatZ, hf, hs]
    generalize s5Class g = c; fin_cases c <;> decide
  · exact h5
  · change ((Perm.sign g : ℤ) • s5IrrepMat5Z g).trace = s5CharTable 5 (s5Class g)
    rw [Matrix.trace_smul, smul_eq_mul, h5, hs]
    generalize s5Class g = c; fin_cases c <;> decide
  · change (wedge2Mat4Z (s5StdMatZ g)).trace = s5CharTable 6 (s5Class g)
    have h2tr := two_mul_trace_wedge2Mat4Z (s5StdMatZ g)
    rw [← s5StdMatZ_mul, ← sq, trace_s5StdMatZ, trace_s5StdMatZ, hf, hf2] at h2tr
    have hval : 2 * s5CharTable 6 (s5Class g) =
        ((s5ClassFixVal (s5Class g) : ℤ) - 1) ^ 2 - ((s5ClassFix2Val (s5Class g) : ℤ) - 1) := by
      generalize s5Class g = c; fin_cases c <;> decide
    omega

/-- List of `Module.finrank K (s5FDRep K k)` over `k : Fin 7` equals `[1, 1, 4, 4, 5, 5, 6]`. -/
theorem s5IrrepDims_eq_finrank (K : Type*) [Field K] :
    List.ofFn (fun k : Fin 7 => Module.finrank K (s5FDRep K k)) = s5IrrepDims := by
  simp only [finrank_s5FDRep]
  decide

/-- Sum-of-squares identity `1² + 1² + 4² + 4² + 5² + 5² + 6² = 120 = Fintype.card S5`. -/
theorem s5IrrepDims_sq_sum : (s5IrrepDims.map (· ^ 2)).sum = Fintype.card S5 := by
  rw [card_s5_eq]
  decide

/-- Integer character orthogonality on `S₅`:
`∑ g : S5, tr(ρ_a g) * tr(ρ_b g⁻¹) = if a = b then 120 else 0`. -/
theorem s5IrrepMatZ_trace_inner (a b : Fin 7) :
    (∑ g : S5, (s5IrrepMatZ a g).trace * (s5IrrepMatZ b g⁻¹).trace) =
      if a = b then 120 else 0 := by
  simp_rw [trace_s5IrrepMatZ_eq_table, s5Class_inv]
  rw [sum_s5Class fun c => s5CharTable a c * s5CharTable b c]
  fin_cases a <;> fin_cases b <;> decide

/-- Normalized character orthonormality of `s5FDRep K` over any field `K` with `(120 : K) ≠ 0`. -/
theorem s5Irrep_charInner (K : Type*) [Field K] (h120 : (120 : K) ≠ 0) (a b : Fin 7) :
    charInner (s5FDRep K a).character (s5FDRep K b).character = if a = b then 1 else 0 := by
  unfold charInner
  simp_rw [character_s5FDRep]
  have hsum : (∑ g : S5, ((s5IrrepMatZ a g).trace : K) * ((s5IrrepMatZ b g⁻¹).trace : K)) =
      if a = b then (120 : K) else 0 := by
    have h := congrArg (Int.cast (R := K)) (s5IrrepMatZ_trace_inner a b)
    push_cast at h
    split_ifs at h ⊢ <;> simpa using h
  have hcard : (Fintype.card S5 : K) = 120 := by rw [card_s5_eq]; norm_num
  rw [hsum, hcard]
  split_ifs
  · exact inv_mul_cancel₀ h120
  · rw [mul_zero]

/-- **Real Schur cross-orthogonality on `S₅`:** matrix coefficients of distinct irreps `a ≠ b`
satisfy `∑ g : S5, (s5IrrepGL ℝ a g).val i j * (s5IrrepGL ℝ b g⁻¹).val l k = 0`. -/
theorem s5Irrep_schur_cross {a b : Fin 7} (hab : a ≠ b)
    (i j : Fin (s5Dim a)) (k l : Fin (s5Dim b)) :
    (∑ g : S5, (s5IrrepGL ℝ a g).val i j * (s5IrrepGL ℝ b g⁻¹).val l k) = 0 := by
  apply schur_matrixCoeff_cross_eq_zero (s5IrrepGL ℝ a) (s5IrrepGL ℝ b)
  simp_rw [trace_s5IrrepGL]
  have h := congrArg (Int.cast (R := ℝ)) (s5IrrepMatZ_trace_inner a b)
  rw [ite_eq_right hab] at h
  push_cast at h
  exact h

/-- **Real Schur self-orthogonality on `S₅`:** matrix coefficients of `s5IrrepGL ℝ a` satisfy
`∑ g : S5, (ρ_a g) i j * (ρ_a g⁻¹) l k = (120 / d_a) * δ_{i, k} * δ_{j, l}`. -/
theorem s5Irrep_schur_self (a : Fin 7) (i j k l : Fin (s5Dim a)) :
    (∑ g : S5, (s5IrrepGL ℝ a g).val i j * (s5IrrepGL ℝ a g⁻¹).val l k) =
      ((120 : ℝ) / (s5Dim a : ℝ)) * (if i = k then 1 else 0) * (if j = l then 1 else 0) := by
  have hcard : (Fintype.card S5 : ℝ) = 120 := by exact_mod_cast card_s5_eq
  have hchar : ∑ g : S5, (s5IrrepGL ℝ a g).val.trace * (s5IrrepGL ℝ a g⁻¹).val.trace =
      (Fintype.card S5 : ℝ) := by
    rw [hcard]
    simp_rw [trace_s5IrrepGL]
    have h := congrArg (Int.cast (R := ℝ)) (s5IrrepMatZ_trace_inner a a)
    rw [ite_eq_left rfl] at h
    push_cast at h
    exact h
  have h := schur_matrixCoeff_self (s5IrrepGL ℝ a) hchar i j k l
  rwa [hcard] at h

/-- All 7 representations `s5FDRep K k` are absolutely irreducible and pairwise non-isomorphic over
every characteristic-zero field `K`: `finrank_K Hom_{S₅}(ρ_a, ρ_b) = δ_{a, b}`. -/
theorem s5FDRep_hom_finrank (K : Type*) [Field K] [CharZero K] (a b : Fin 7) :
    Module.finrank K (s5FDRep K a ⟶ s5FDRep K b) = if a = b then 1 else 0 := by
  let : Invertible (Nat.card S5 : K) := invertibleOfNonzero (by
    rw [Nat.card_eq_fintype_card]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have h := FDRep.scalar_product_char_eq_finrank_equivariant (s5FDRep K a) (s5FDRep K b)
  rw [Nat.card_eq_fintype_card] at h
  change charInner (s5FDRep K b).character (s5FDRep K a).character = _ at h
  rw [charInner_comm, s5Irrep_charInner K (by norm_num) a b] at h
  split_ifs at h ⊢
  · exact Nat.cast_injective (R := K) (by simpa using h.symm)
  · exact Nat.cast_injective (R := K) (by simpa using h.symm)

/-- Over any algebraically closed characteristic-zero field `K`, each `s5FDRep K k` is simple. -/
theorem s5FDRep_simple (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (k : Fin 7) :
    Simple (s5FDRep K k) := by
  rw [FDRep.simple_iff_char_is_norm_one]
  simp_rw [character_s5FDRep]
  have h := congrArg (Int.cast (R := K)) (s5IrrepMatZ_trace_inner k k)
  rw [ite_eq_left rfl] at h
  push_cast at h
  have hcard : (Nat.card S5 : K) = 120 := by
    rw [Nat.card_eq_fintype_card]; exact_mod_cast card_s5_eq
  rw [h, hcard]

/-- **Regular-representation character identity on `S₅`:**
`∑ k : Fin 7, s5Dim k * tr(ρ_k g) = 120` when `g = 1`, and `0` otherwise. -/
theorem s5_regularChar (g : S5) :
    (∑ k : Fin 7, (s5Dim k : ℤ) * (s5IrrepMatZ k g).trace) = if g = 1 then 120 else 0 := by
  simp_rw [trace_s5IrrepMatZ_eq_table]
  generalize hc : s5Class g = c
  have h0 : g = 1 ↔ c = 0 := by rw [← hc, s5Class_eq_zero_iff]
  fin_cases c
  · rw [ite_eq_left (h0.mpr rfl)]; decide
  all_goals
    rw [ite_eq_right (mt h0.mp (by decide))]
    decide

/-- **Complete classification of irreducible representations of `S₅`:** over any algebraically
closed characteristic-zero field `K`, every simple `W : FDRep K S5` is isomorphic to `s5FDRep K k`
for a unique `k : Fin 7`. -/
theorem s5_every_simple_fdRep_iso (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    (W : FDRep K S5) [Simple W] :
    ∃! k : Fin 7, Nonempty (s5FDRep K k ≅ W) := by
  let : Invertible (Nat.card S5 : K) := invertibleOfNonzero (by
    rw [Nat.card_eq_fintype_card]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hex : ∃ k : Fin 7, Nonempty (s5FDRep K k ≅ W) := by
    by_contra hnone
    push Not at hnone
    have horth : ∀ k : Fin 7, ∑ g : S5, (s5FDRep K k).character g * W.character g⁻¹ = 0 := by
      intro k
      have : Simple (s5FDRep K k) := s5FDRep_simple K k
      have ho := FDRep.char_orthonormal (s5FDRep K k) W
      rw [ite_eq_right (not_nonempty_iff.mpr (hnone k))] at ho
      have hcard_ne : (Nat.card S5 : K)⁻¹ ≠ 0 := inv_ne_zero (by
        rw [Nat.card_eq_fintype_card]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      exact (mul_eq_zero.mp ho).resolve_left hcard_ne
    have hsum0 : (∑ g : S5, (∑ k : Fin 7, (s5Dim k : K) * (s5FDRep K k).character g) *
        W.character g⁻¹) = 0 := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← Finset.mul_sum, horth k, mul_zero]
    have hreg : ∀ g : S5, (∑ k : Fin 7, (s5Dim k : K) * (s5FDRep K k).character g) =
        if g = 1 then (120 : K) else 0 := fun g => by
      simp_rw [character_s5FDRep]
      have h := congrArg (Int.cast (R := K)) (s5_regularChar g)
      push_cast at h
      split_ifs at h ⊢ <;> simpa using h
    simp_rw [hreg] at hsum0
    rw [Finset.sum_eq_single (1 : S5)] at hsum0
    · simp only [↓reduceIte, inv_one, FDRep.char_one] at hsum0
      have hfin0 : Module.finrank K W = 0 :=
        Nat.cast_injective (R := K)
          (by simpa using (mul_eq_zero.mp hsum0).resolve_left (by norm_num))
      have hsubW : Subsingleton W := Module.finrank_zero_iff.mp hfin0
      have : Subsingleton (W ⟶ W) := ⟨fun f g => by ext x; exact Subsingleton.elim _ _⟩
      have hend0 : Module.finrank K (W ⟶ W) = 0 := Module.finrank_eq_zero_of_subsingleton K (W ⟶ W)
      have hend1 : Module.finrank K (W ⟶ W) = 1 :=
        (FDRep.simple_iff_end_is_rank_one W).mp inferInstance
      omega
    · intro g _ hg; simp [hg]
    · intro h; exact absurd (mem_univ (1 : S5)) h
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, hk, fun j hj => ?_⟩
  by_contra hne
  obtain ⟨i₁⟩ := hk
  obtain ⟨i₂⟩ := hj
  have hchar : (s5FDRep K j).character = (s5FDRep K k).character :=
    FDRep.char_iso (i₂ ≪≫ i₁.symm)
  have h0 := s5Irrep_charInner K (by norm_num) j k
  rw [hchar, s5Irrep_charInner K (by norm_num) k k, ite_eq_left rfl, ite_eq_right hne] at h0
  exact one_ne_zero h0

/-- Every simple `W : FDRep K S5` over an algebraically closed characteristic-zero field `K` has
dimension in `[1, 1, 4, 4, 5, 5, 6]`. -/
theorem s5_simple_fdRep_finrank_mem (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    (W : FDRep K S5) [Simple W] :
    Module.finrank K W ∈ s5IrrepDims := by
  obtain ⟨k, ⟨iso⟩, -⟩ := s5_every_simple_fdRep_iso K W
  have hdim : Module.finrank K W = s5Dim k := by
    rw [← (FDRep.isoToLinearEquiv iso).finrank_eq, finrank_s5FDRep]
  rw [hdim]
  fin_cases k <;> decide

/-! ### Section 4: `A₅ ≤ S₅` branching and Frobenius reciprocity specialization -/

/-- Auxiliary class-order properties on `S₅` for even classes `c ∈ {2, 3, 6}`:
class `2` has order `2`, class `3` has order `3`, and class `6` has order `5`. -/
private theorem s5Act_even_orders (p : Fin 2 × Fin 5 × Fin 4 × Fin 3) :
    let f := s5Act p
    (s5ActClass p = 2 → (∃ x : Fin 5, f x ≠ x) ∧ (∀ x : Fin 5, f (f x) = x)) ∧
    (s5ActClass p = 3 → (∃ x : Fin 5, f x ≠ x) ∧ (∀ x : Fin 5, f (f (f x)) = x)) ∧
    (s5ActClass p = 6 → (∃ x : Fin 5, f x ≠ x) ∧ (∀ x : Fin 5, f (f (f (f (f x)))) = x)) := by
  rcases p with ⟨b, j, i, c⟩
  fin_cases b <;> fin_cases j <;> revert i c <;> decide

private theorem s5Class_even_orders (g : S5) :
    (s5Class g = 2 → g ≠ 1 ∧ g * g = 1) ∧
    (s5Class g = 3 → g ≠ 1 ∧ g ^ 3 = 1) ∧
    (s5Class g = 6 → g ≠ 1 ∧ g ^ 5 = 1) := by
  obtain ⟨p, rfl⟩ := s5Equiv.surjective g
  rw [s5Class_s5Equiv]
  obtain ⟨h2, h3, h6⟩ := s5Act_even_orders p
  have hact : ∀ x, s5Equiv p x = s5Act p x := s5Param_eq_s5Act p
  have hpow : ∀ n x, (s5Equiv p ^ n) x = (s5Act p)^[n] x := fun n x => by
    rw [Perm.coe_pow, show (s5Equiv p : Fin 5 → Fin 5) = s5Act p from funext hact]
  refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
  · obtain ⟨⟨x, hx⟩, hsq⟩ := h2 hc
    exact ⟨fun h1 => hx (by rw [← hact, h1]; rfl),
      Perm.ext fun y => by rw [Perm.mul_apply, hact, hact]; exact hsq y⟩
  · obtain ⟨⟨x, hx⟩, hcube⟩ := h3 hc
    exact ⟨fun h1 => hx (by rw [← hact, h1]; rfl),
      Perm.ext fun y => by rw [hpow]; exact hcube y⟩
  · obtain ⟨⟨x, hx⟩, h5⟩ := h6 hc
    exact ⟨fun h1 => hx (by rw [← hact, h1]; rfl),
      Perm.ext fun y => by rw [hpow]; exact h5 y⟩

private theorem sign_eq_neg_one_of_not_mem_a5 {g : S5} (hg : g ∉ alternatingGroup (Fin 5)) :
    Perm.sign g = -1 := by
  rcases Int.units_eq_one_or (Perm.sign g) with h1 | hm1
  · exact absurd (Perm.mem_alternatingGroup.mpr h1) hg
  · exact hm1

private theorem conj_mem_a5_iff (x g : S5) :
    x⁻¹ * g * x ∈ alternatingGroup (Fin 5) ↔ g ∈ alternatingGroup (Fin 5) := by
  rw [Perm.mem_alternatingGroup, Perm.mem_alternatingGroup, map_mul, map_mul, map_inv]
  rcases Int.units_eq_one_or (Perm.sign x) with h | h <;> simp [h]

private theorem swap01_conj_mem_a5 {g : S5} (hg : g ∈ alternatingGroup (Fin 5)) :
    Equiv.swap (0 : Fin 5) 1 * g * (Equiv.swap (0 : Fin 5) 1)⁻¹ ∈ alternatingGroup (Fin 5) := by
  rw [Perm.mem_alternatingGroup, map_mul, map_mul, map_inv, Perm.mem_alternatingGroup.mp hg,
    mul_one, mul_inv_cancel]

/-- Explicit right-coset decomposition `A₅ ⊕ A₅ ≃ S₅` sending `inl y ↦ y` and
`inr y ↦ y * swap 0 1`. -/
private def a5SumEquivS5 [DecidablePred (· ∈ alternatingGroup (Fin 5))] :
    alternatingGroup (Fin 5) ⊕ alternatingGroup (Fin 5) ≃ S5 where
  toFun := Sum.elim Subtype.val (fun y => y.val * Equiv.swap 0 1)
  invFun x :=
    if hx : x ∈ alternatingGroup (Fin 5) then Sum.inl ⟨x, hx⟩
    else Sum.inr ⟨x * Equiv.swap 0 1, by
      have hs : Perm.sign (Equiv.swap (0 : Fin 5) 1) = -1 := Perm.sign_swap (by decide)
      rw [Perm.mem_alternatingGroup, map_mul, sign_eq_neg_one_of_not_mem_a5 hx, hs]
      decide⟩
  left_inv z := by
    have hs : Perm.sign (Equiv.swap (0 : Fin 5) 1) = -1 := Perm.sign_swap (by decide)
    have hsq : Equiv.swap (0 : Fin 5) 1 * Equiv.swap 0 1 = 1 := Equiv.swap_mul_self 0 1
    rcases z with y | y
    · simp only [Sum.elim_inl, y.property, ↓reduceDIte]
    · have hns : y.val * Equiv.swap 0 1 ∉ alternatingGroup (Fin 5) := by
        rw [Perm.mem_alternatingGroup, map_mul, Perm.mem_alternatingGroup.mp y.property, hs]
        decide
      simp only [Sum.elim_inr, hns, ↓reduceDIte, mul_assoc, hsq, mul_one, Subtype.coe_eta]
  right_inv x := by
    have hsq : Equiv.swap (0 : Fin 5) 1 * Equiv.swap 0 1 = 1 := Equiv.swap_mul_self 0 1
    by_cases hx : x ∈ alternatingGroup (Fin 5)
    · simp only [hx, ↓reduceDIte, Sum.elim_inl]
    · simp only [hx, ↓reduceDIte, Sum.elim_inr, mul_assoc, hsq, mul_one]

/-- **Explicit formula for `Ind_{A₅}^{S₅} φ` on any class function `φ : A₅ → k`:**
on even permutations `g ∈ A₅`, `Ind_{A₅}^{S₅} φ (g) = φ(g) + φ(s g s⁻¹)` where `s = swap 0 1`;
on odd permutations `g ∉ A₅`, `Ind_{A₅}^{S₅} φ (g) = 0`. -/
theorem indChar_a5_apply {k : Type*} [Field k] (h60 : (60 : k) ≠ 0)
    [DecidablePred (· ∈ alternatingGroup (Fin 5))]
    (φ : alternatingGroup (Fin 5) → k)
    (hφ : ∀ u v : alternatingGroup (Fin 5), φ (u⁻¹ * v * u) = φ v) (g : S5) :
    indChar (alternatingGroup (Fin 5)) φ g =
      if hg : g ∈ alternatingGroup (Fin 5) then
        φ ⟨g, hg⟩ +
          φ ⟨Equiv.swap (0 : Fin 5) 1 * g * (Equiv.swap (0 : Fin 5) 1)⁻¹, by
            rw [Perm.mem_alternatingGroup, map_mul, map_mul, map_inv,
              Perm.mem_alternatingGroup.mp hg, mul_one, mul_inv_cancel]⟩
      else 0 := by
  unfold indChar
  have hcardA5 : (Fintype.card (alternatingGroup (Fin 5)) : k) = 60 := by
    rw [card_alternatingGroup, Fintype.card_fin]; norm_num [Nat.factorial]
  rw [hcardA5]
  by_cases hg : g ∈ alternatingGroup (Fin 5)
  · rw [dite_eq_left hg]
    let s : S5 := Equiv.swap 0 1
    have hs_inv : s⁻¹ = s := inv_eq_of_mul_eq_one_left (Equiv.swap_mul_self 0 1)
    rw [← Fintype.sum_equiv a5SumEquivS5 _ _ (fun _ => rfl), Fintype.sum_sum_type]
    have hcoset : ∀ (t : S5) (y : alternatingGroup (Fin 5)),
        (if hx : (y.val * t)⁻¹ * g * (y.val * t) ∈ alternatingGroup (Fin 5)
          then φ ⟨(y.val * t)⁻¹ * g * (y.val * t), hx⟩ else 0) =
        φ ⟨t⁻¹ * g * t, (conj_mem_a5_iff t g).mpr hg⟩ := fun t y => by
      have hx : (y.val * t)⁻¹ * g * (y.val * t) ∈ alternatingGroup (Fin 5) :=
        (conj_mem_a5_iff _ g).mpr hg
      rw [dite_eq_left hx]
      let u : alternatingGroup (Fin 5) :=
        ⟨t⁻¹ * y.val * t, (conj_mem_a5_iff t y.val).mpr y.property⟩
      have heq : (⟨(y.val * t)⁻¹ * g * (y.val * t), hx⟩ : alternatingGroup (Fin 5)) =
          u⁻¹ * ⟨t⁻¹ * g * t, (conj_mem_a5_iff t g).mpr hg⟩ * u := by
        apply Subtype.ext; change (y.val * t)⁻¹ * g * (y.val * t) =
          (t⁻¹ * y.val * t)⁻¹ * (t⁻¹ * g * t) * (t⁻¹ * y.val * t); group
      rw [heq, hφ]
    have hL : ∀ y : alternatingGroup (Fin 5),
        (if hx : (a5SumEquivS5 (Sum.inl y))⁻¹ * g * a5SumEquivS5 (Sum.inl y) ∈
            alternatingGroup (Fin 5)
          then φ ⟨(a5SumEquivS5 (Sum.inl y))⁻¹ * g * a5SumEquivS5 (Sum.inl y), hx⟩ else 0) =
        φ ⟨g, hg⟩ := fun y => by
      have h1 : a5SumEquivS5 (Sum.inl y) = y.val * 1 := (mul_one y.val).symm
      rw [h1, hcoset 1 y]
      exact congrArg φ (Subtype.ext (by simp only [inv_one, one_mul, mul_one]))
    have hR : ∀ y : alternatingGroup (Fin 5),
        (if hx : (a5SumEquivS5 (Sum.inr y))⁻¹ * g * a5SumEquivS5 (Sum.inr y) ∈
            alternatingGroup (Fin 5)
          then φ ⟨(a5SumEquivS5 (Sum.inr y))⁻¹ * g * a5SumEquivS5 (Sum.inr y), hx⟩ else 0) =
        φ ⟨s * g * s⁻¹, swap01_conj_mem_a5 hg⟩ := fun y => by
      have hs1 : a5SumEquivS5 (Sum.inr y) = y.val * s := rfl
      rw [hs1, hcoset s y]
      exact congrArg φ (Subtype.ext (by simp only [hs_inv]))
    simp_rw [hL, hR, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardA5]
    rw [← mul_add, ← mul_assoc, inv_mul_cancel₀ h60, one_mul]
  · rw [dite_eq_right hg]
    have hterm : ∀ x : S5,
        (if hx : x⁻¹ * g * x ∈ alternatingGroup (Fin 5) then φ ⟨x⁻¹ * g * x, hx⟩ else 0) = 0 :=
      fun x => dite_eq_right (fun hx => hg ((conj_mem_a5_iff x g).mp hx))
    simp_rw [hterm, Finset.sum_const_zero, mul_zero]

/-- **Generic `A₅ ≤ S₅` induced-character identity for class functions extending to `S₅`:**
if `ψ : S5 → k` is a class function and `(60 : k) ≠ 0`, then
`Ind_{A₅}^{S₅}(Res_{A₅}^{S₅} ψ) g = (1 + sign g) * ψ g`.
In particular, for `k ∈ {0, 2, 4}`, `Ind_{A₅}^{S₅}(Res χ_k) = χ_k + χ_{k+1}`. -/
theorem indChar_a5_resChar {k : Type*} [Field k] (h60 : (60 : k) ≠ 0)
    [DecidablePred (· ∈ alternatingGroup (Fin 5))]
    (ψ : S5 → k) (hψ : ∀ x g : S5, ψ (x * g * x⁻¹) = ψ g) (g : S5) :
    indChar (alternatingGroup (Fin 5)) (resChar (alternatingGroup (Fin 5)) ψ) g =
      (1 + ((Perm.sign g : ℤ) : k)) * ψ g := by
  rw [indChar_a5_apply h60 _ (fun u v => by
    simpa only [resChar, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv] using hψ u.val⁻¹ v.val) g]
  by_cases hg : g ∈ alternatingGroup (Fin 5)
  · rw [dite_eq_left hg, resChar, resChar, hψ, Perm.mem_alternatingGroup.mp hg, Units.val_one,
      Int.cast_one]
    ring
  · rw [dite_eq_right hg, sign_eq_neg_one_of_not_mem_a5 hg, Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one, add_neg_cancel, zero_mul]

/-- Restriction of the 4D `S₅` irrep to `A₅` agrees on characters with `Cslib.stdPermRep4`. -/
theorem trace_s5IrrepGL_two_a5 (g : alternatingGroup (Fin 5)) :
    (s5IrrepGL ℝ 2 g.val).val.trace = (stdPermRep4 g).val.trace := by
  rw [trace_s5IrrepGL, trace_stdPermRep4]
  change ((s5StdMatZ g.val).trace : ℝ) = _
  rw [trace_s5StdMatZ]
  push_cast
  rfl

/-- Restriction of the 5D `S₅` irrep to `A₅` agrees on characters with `Cslib.symTracelessRep5`. -/
theorem trace_s5IrrepGL_four_a5 (g : alternatingGroup (Fin 5)) :
    (s5IrrepGL ℝ 4 g.val).val.trace = (symTracelessRep5 g).val.trace := by
  rw [trace_s5IrrepGL, trace_s5IrrepMatZ_eq_table, trace_symTracelessRep5]
  have hsign : s5ClassSignVal (s5Class g.val) = 1 :=
    (s5Class_stats g.val).right.right.symm.trans (Perm.mem_alternatingGroup.mp g.property)
  obtain ⟨ho2, ho3, ho6⟩ := s5Class_even_orders g.val
  generalize hc : s5Class g.val = c at hsign ⊢
  fin_cases c
  · have hg1 : g = 1 := Subtype.ext ((s5Class_eq_zero_iff g.val).mp hc)
    rw [hg1, one_pow, map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one,
      Fintype.card_fin]
    change ((5 : ℤ) : ℝ) = _; norm_num
  · exact absurd hsign (by decide)
  · obtain ⟨hne1, hsq1⟩ := ho2 hc
    have hsq : g * g = 1 := Subtype.ext hsq1
    rw [show g ^ 2 = g * g from sq g, hsq,
      trace_icosahedralRep_of_involution (fun h => hne1 (congrArg Subtype.val h)) hsq,
      map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one, Fintype.card_fin]
    change ((1 : ℤ) : ℝ) = _; norm_num
  · obtain ⟨hne1, hcube1⟩ := ho3 hc
    have hne : g ≠ 1 := fun h => hne1 (congrArg Subtype.val h)
    have hcube : g ^ 3 = 1 := Subtype.ext hcube1
    have hne2 : g ^ 2 ≠ 1 := fun h => hne (by
      calc g = g ^ 3 * g := by rw [hcube, one_mul]
        _ = (g ^ 2) ^ 2 := by rw [← pow_succ, ← pow_mul]
        _ = 1 := by rw [h, one_pow])
    have hcube2 : (g ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hcube, one_pow]
    rw [trace_icosahedralRep_of_cube hne hcube, trace_icosahedralRep_of_cube hne2 hcube2]
    change ((-1 : ℤ) : ℝ) = _; norm_num
  · exact absurd hsign (by decide)
  · exact absurd hsign (by decide)
  · obtain ⟨hne1, hfive1⟩ := ho6 hc
    obtain ⟨hquad, hsq⟩ :=
      trace_icosahedralRep_of_five_cycle (fun h => hne1 (congrArg Subtype.val h))
        (Subtype.ext hfive1)
    change ((0 : ℤ) : ℝ) = _; push_cast; linarith

/-- Restriction of the 6D `S₅` irrep `Λ²(std)` to `A₅` splits on characters as
`icosahedralRep + icosahedralConjRep`. -/
theorem trace_s5IrrepGL_six_a5 (g : alternatingGroup (Fin 5)) :
    (s5IrrepGL ℝ 6 g.val).val.trace =
      (icosahedralRep g).val.trace + (icosahedralConjRep g).val.trace := by
  have hreg := regularChar_a5 g
  rw [← trace_s5IrrepGL_two_a5 g, ← trace_s5IrrepGL_four_a5 g] at hreg
  rw [trace_s5IrrepGL, trace_s5IrrepMatZ_eq_table]
  rw [trace_s5IrrepGL, trace_s5IrrepMatZ_eq_table, trace_s5IrrepGL,
    trace_s5IrrepMatZ_eq_table] at hreg
  have hsign : s5ClassSignVal (s5Class g.val) = 1 :=
    (s5Class_stats g.val).right.right.symm.trans (Perm.mem_alternatingGroup.mp g.property)
  have h1iff : g = 1 ↔ s5Class g.val = 0 :=
    ⟨fun h => (s5Class_eq_zero_iff g.val).mpr (congrArg Subtype.val h),
     fun hc => Subtype.ext ((s5Class_eq_zero_iff g.val).mp hc)⟩
  generalize hc : s5Class g.val = c at hreg hsign h1iff ⊢
  fin_cases c
  · rw [ite_eq_left (h1iff.mpr rfl)] at hreg
    dsimp [s5CharTable] at hreg ⊢; push_cast at hreg ⊢; linarith
  · exact absurd hsign (by decide)
  · rw [ite_eq_right (mt h1iff.mp (by decide))] at hreg
    dsimp [s5CharTable] at hreg ⊢; push_cast at hreg ⊢; linarith
  · rw [ite_eq_right (mt h1iff.mp (by decide))] at hreg
    dsimp [s5CharTable] at hreg ⊢; push_cast at hreg ⊢; linarith
  · exact absurd hsign (by decide)
  · exact absurd hsign (by decide)
  · rw [ite_eq_right (mt h1iff.mp (by decide))] at hreg
    dsimp [s5CharTable] at hreg ⊢; push_cast at hreg ⊢; linarith

/-- **Induced character of the 3D icosahedral representation equals the 6D `S₅` irrep character:**
`Ind_{A₅}^{S₅}(χ_{ico}) = χ_{Λ²(std)}` pointwise on all of `S₅`. -/
theorem indChar_icosahedralRep_eq_s5Irrep6
    [DecidablePred (· ∈ alternatingGroup (Fin 5))] (g : S5) :
    indChar (alternatingGroup (Fin 5)) (fun a => (icosahedralRep a).val.trace) g =
      (s5IrrepGL ℝ 6 g).val.trace := by
  have hconj : ∀ u v : alternatingGroup (Fin 5),
      (icosahedralRep (u⁻¹ * v * u)).val.trace = (icosahedralRep v).val.trace := fun u v => by
    rw [map_mul, map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      show (icosahedralRep u).val * (icosahedralRep u)⁻¹.val = 1 from
        congrArg Subtype.val (mul_inv_cancel (icosahedralRep u)), Matrix.one_mul]
  rw [indChar_a5_apply (by norm_num) _ hconj g]
  by_cases hg : g ∈ alternatingGroup (Fin 5)
  · rw [dite_eq_left hg, ← icosahedralConjRep_apply ⟨g, hg⟩, ← trace_s5IrrepGL_six_a5 ⟨g, hg⟩]
  · rw [dite_eq_right hg, trace_s5IrrepGL, trace_s5IrrepMatZ_eq_table]
    have hsign : s5ClassSignVal (s5Class g) = -1 :=
      (s5Class_stats g).right.right.symm.trans (sign_eq_neg_one_of_not_mem_a5 hg)
    generalize s5Class g = c at hsign ⊢
    fin_cases c
    · exact absurd hsign (by decide)
    · change (0 : ℝ) = ((0 : ℤ) : ℝ); norm_num
    · exact absurd hsign (by decide)
    · exact absurd hsign (by decide)
    · change (0 : ℝ) = ((0 : ℤ) : ℝ); norm_num
    · change (0 : ℝ) = ((0 : ℤ) : ℝ); norm_num
    · exact absurd hsign (by decide)

/-- **Complete `A₅ ≤ S₅` Clifford branching table via Frobenius reciprocity:**
for every `k : Fin 7`, exact Frobenius inner products of induced `A₅` irreducible characters with
the 7 irreducible characters of `S₅`:
* `Ind(1) = ρ₀ ⊕ ρ₁` (dim `1 + 1 = 2`),
* `Ind(stdPermRep4) = ρ₂ ⊕ ρ₃` (dim `4 + 4 = 8`),
* `Ind(symTracelessRep5) = ρ₄ ⊕ ρ₅` (dim `5 + 5 = 10`),
* `Ind(icosahedralRep) = ρ₆` (dim `6`, irreducible). -/
theorem a5_s5Irrep_frobenius_branching
    [DecidablePred (· ∈ alternatingGroup (Fin 5))] (k : Fin 7) :
    charInner (indChar (alternatingGroup (Fin 5)) (fun _ => (1 : ℝ)))
      (s5FDRep ℝ k).character = (if k = 0 ∨ k = 1 then 1 else 0) ∧
    charInner (indChar (alternatingGroup (Fin 5)) (fun a => (stdPermRep4 a).val.trace))
      (s5FDRep ℝ k).character = (if k = 2 ∨ k = 3 then 1 else 0) ∧
    charInner (indChar (alternatingGroup (Fin 5)) (fun a => (symTracelessRep5 a).val.trace))
      (s5FDRep ℝ k).character = (if k = 4 ∨ k = 5 then 1 else 0) ∧
    charInner (indChar (alternatingGroup (Fin 5)) (fun a => (icosahedralRep a).val.trace))
      (s5FDRep ℝ k).character = (if k = 6 then 1 else 0) := by
  have hpair : ∀ (a b : Fin 7) (φ : alternatingGroup (Fin 5) → ℝ),
      (∀ g : alternatingGroup (Fin 5), φ g = (s5FDRep ℝ a).character g.val) →
      (∀ g : S5, (s5FDRep ℝ b).character g =
        ((Perm.sign g : ℤ) : ℝ) * (s5FDRep ℝ a).character g) →
      charInner (indChar (alternatingGroup (Fin 5)) φ) (s5FDRep ℝ k).character =
        (if a = k then (1 : ℝ) else 0) + (if b = k then 1 else 0) := by
    intro a b φ hres htwist
    have hfun : indChar (alternatingGroup (Fin 5)) φ =
        fun g => (s5FDRep ℝ a).character g + (s5FDRep ℝ b).character g := by
      funext g
      rw [show φ = resChar (alternatingGroup (Fin 5)) (s5FDRep ℝ a).character from funext hres,
        indChar_a5_resChar (by norm_num) _ (fun x y => FDRep.char_conj (s5FDRep ℝ a) y x), htwist]
      ring
    rw [hfun]
    have hadd : charInner (fun g => (s5FDRep ℝ a).character g + (s5FDRep ℝ b).character g)
        (s5FDRep ℝ k).character =
      charInner (s5FDRep ℝ a).character (s5FDRep ℝ k).character +
        charInner (s5FDRep ℝ b).character (s5FDRep ℝ k).character := by
      unfold charInner; simp_rw [add_mul, Finset.sum_add_distrib, mul_add]
    rw [hadd, s5Irrep_charInner ℝ (by norm_num) a k, s5Irrep_charInner ℝ (by norm_num) b k]
  have htwist : ∀ (a b : Fin 7),
      (∀ c : Fin 7, s5CharTable b c = (s5ClassSignVal c : ℤ) * s5CharTable a c) →
      ∀ g : S5, (s5FDRep ℝ b).character g =
        ((Perm.sign g : ℤ) : ℝ) * (s5FDRep ℝ a).character g := fun a b htab g => by
    rw [character_s5FDRep, character_s5FDRep, trace_s5IrrepMatZ_eq_table,
      trace_s5IrrepMatZ_eq_table, (s5Class_stats g).right.right, htab]
    push_cast; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpair 0 1 _ (fun g => by
      rw [character_s5FDRep, trace_s5IrrepMatZ_eq_table]
      have : ∀ c : Fin 7, s5CharTable 0 c = 1 := by decide
      rw [this]; norm_num) (htwist 0 1 (by decide))]
    fin_cases k <;> norm_num
  · rw [hpair 2 3 _ (fun g => by
      rw [character_s5FDRep, ← trace_s5IrrepGL ℝ 2 g.val, trace_s5IrrepGL_two_a5])
      (htwist 2 3 (by decide))]
    fin_cases k <;> norm_num
  · rw [hpair 4 5 _ (fun g => by
      rw [character_s5FDRep, ← trace_s5IrrepGL ℝ 4 g.val, trace_s5IrrepGL_four_a5])
      (htwist 4 5 (by decide))]
    fin_cases k <;> norm_num
  · rw [show indChar (alternatingGroup (Fin 5)) (fun a => (icosahedralRep a).val.trace) =
      (s5FDRep ℝ 6).character from funext fun g => by
        rw [indChar_icosahedralRep_eq_s5Irrep6, trace_s5IrrepGL, character_s5FDRep],
      s5Irrep_charInner ℝ (by norm_num) 6 k]
    fin_cases k <;> norm_num

end Cslib
