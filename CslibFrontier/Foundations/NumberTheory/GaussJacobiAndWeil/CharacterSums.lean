/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Finite-Field Additive and Multiplicative Characters (`0 Real`, `0 Complex`)

Purely algebraic, zero-`Real`, zero-`Complex` (`assert_not_exists Real`,
`assert_not_exists Complex`) theory of additive characters `ψ : Multiplicative F →* Lˣ` and
zero-extended multiplicative characters `χ : Fˣ →* Lˣ` over a finite field `F` with values in an
arbitrary field `L`:

* Evaluation definitions `evalFinAddChar`, `evalFinMulChar`, and basic homomorphism / conjugation
  identities.
* First orthogonality relations over `F` and `Fˣ`.
* Character completeness (`|Hom(Fˣ, Lˣ)| = q - 1`, `|Hom(Multiplicative F, Lˣ)| = q`), cyclic
  generation, dual orthogonality over algebraically closed `CharZero` fields, and concrete
  realization inside `AlgebraicClosure ℚ`.

## Main definitions

* `Cslib.NumberTheory.GaussJacobiAndWeil.evalFinAddChar`: evaluation of an additive character
  `ψ : Multiplicative F →* Lˣ` at `x : F`.
* `Cslib.NumberTheory.GaussJacobiAndWeil.evalFinMulChar`: evaluation of a multiplicative character
  `χ : Fˣ →* Lˣ` on `F`, extended by `0` at `0`.

## Main results

* `Cslib.NumberTheory.GaussJacobiAndWeil.sum_evalFinAddChar_one`,
  `Cslib.NumberTheory.GaussJacobiAndWeil.sum_evalFinAddChar_ne_one`: additive orthogonality.
* `Cslib.NumberTheory.GaussJacobiAndWeil.sum_finMulChar_units_one`,
  `Cslib.NumberTheory.GaussJacobiAndWeil.sum_finMulChar_units_ne_one`,
  `Cslib.NumberTheory.GaussJacobiAndWeil.sum_evalFinMulChar_ne_one`: multiplicative orthogonality.
* `Cslib.NumberTheory.GaussJacobiAndWeil.exists_finMulChar_generator`,
  `Cslib.NumberTheory.GaussJacobiAndWeil.finMulChar_dual_orthog`,
  `Cslib.NumberTheory.GaussJacobiAndWeil.card_finMulChar`,
  `Cslib.NumberTheory.GaussJacobiAndWeil.card_finAddChar`,
  `Cslib.NumberTheory.GaussJacobiAndWeil.exists_finAddChar_ne_one`: character completeness and
  dual orthogonality over any algebraically closed characteristic-zero field `L`.
* `Cslib.NumberTheory.GaussJacobiAndWeil.exists_finMulChar_orderOf_algClosureRat`: existence of an
  exact order-`g` character valued in `AlgebraicClosure ℚ` for every `g ∣ Fintype.card F - 1`.

## References

* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Graduate
  Texts in Mathematics 84, Springer, New York, 1990, Ch. 8.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.NumberTheory.GaussJacobiAndWeil

open scoped BigOperators

universe u v

/-! ### Evaluation definitions and homomorphism laws -/

/-- Evaluates an additive character `ψ : Multiplicative F →* Lˣ` at `x : F` inside `L`. -/
@[expose] def evalFinAddChar {F : Type u} {L : Type v} [AddGroup F] [Field L]
    (ψ : Multiplicative F →* Lˣ) (x : F) : L :=
  (ψ (Multiplicative.ofAdd x)).val

/-- Evaluates a multiplicative character `χ : Fˣ →* Lˣ` on all of `F`, extended by `0` at `0`
(including for `χ = 1`, so `evalFinMulChar χ` is completely multiplicative on `F`). -/
@[expose] def evalFinMulChar {F : Type u} {L : Type v} [Field F] [DecidableEq F] [Field L]
    (χ : Fˣ →* Lˣ) (x : F) : L :=
  if hx : x = 0 then 0 else (χ (Units.mk0 x hx)).val

theorem evalFinAddChar_zero {F : Type u} {L : Type v} [AddGroup F] [Field L]
    (ψ : Multiplicative F →* Lˣ) : evalFinAddChar ψ 0 = 1 := by
  simp only [evalFinAddChar, ofAdd_zero, map_one, Units.val_one]

theorem evalFinAddChar_ne_zero {F : Type u} {L : Type v} [AddGroup F] [Field L]
    (ψ : Multiplicative F →* Lˣ) (x : F) : evalFinAddChar ψ x ≠ 0 :=
  (ψ (Multiplicative.ofAdd x)).ne_zero

theorem evalFinAddChar_add {F : Type u} {L : Type v} [AddGroup F] [Field L]
    (ψ : Multiplicative F →* Lˣ) (x y : F) :
    evalFinAddChar ψ (x + y) = evalFinAddChar ψ x * evalFinAddChar ψ y := by
  simp only [evalFinAddChar, ofAdd_add, map_mul, Units.val_mul]

theorem evalFinAddChar_inv {F : Type u} {L : Type v} [AddGroup F] [Field L]
    (ψ : Multiplicative F →* Lˣ) (x : F) :
    evalFinAddChar ψ⁻¹ x = (evalFinAddChar ψ x)⁻¹ := by
  simp only [evalFinAddChar, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]

theorem evalFinAddChar_neg {F : Type u} {L : Type v} [AddGroup F] [Field L]
    (ψ : Multiplicative F →* Lˣ) (x : F) :
    evalFinAddChar ψ (-x) = (evalFinAddChar ψ x)⁻¹ := by
  simp only [evalFinAddChar, ofAdd_neg, map_inv, Units.val_inv_eq_inv_val]

theorem evalFinAddChar_one {F : Type u} {L : Type v} [AddGroup F] [Field L] (x : F) :
    evalFinAddChar (1 : Multiplicative F →* Lˣ) x = 1 :=
  rfl

theorem evalFinMulChar_zero {F : Type u} {L : Type v} [Field F] [DecidableEq F] [Field L]
    (χ : Fˣ →* Lˣ) : evalFinMulChar χ 0 = 0 :=
  dite_eq_left rfl

theorem evalFinMulChar_one {F : Type u} {L : Type v} [Field F] [DecidableEq F] [Field L]
    (χ : Fˣ →* Lˣ) : evalFinMulChar χ 1 = 1 := by
  simp only [evalFinMulChar, one_ne_zero, ↓reduceDIte, Units.mk0_one, map_one, Units.val_one]

theorem evalFinMulChar_units {F : Type u} {L : Type v} [Field F] [DecidableEq F] [Field L]
    (χ : Fˣ →* Lˣ) (u : Fˣ) : evalFinMulChar χ u.val = (χ u).val := by
  simp only [evalFinMulChar, Units.ne_zero, ↓reduceDIte, Units.mk0_val]

theorem evalFinMulChar_mul {F : Type u} {L : Type v} [Field F] [DecidableEq F] [Field L]
    (χ : Fˣ →* Lˣ) (x y : F) :
    evalFinMulChar χ (x * y) = evalFinMulChar χ x * evalFinMulChar χ y := by
  by_cases hx : x = 0
  · subst hx
    simp only [zero_mul, evalFinMulChar, ↓reduceDIte]
  · by_cases hy : y = 0
    · subst hy
      simp only [mul_zero, evalFinMulChar, ↓reduceDIte]
    · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
      simp only [evalFinMulChar, hx, hy, hxy, ↓reduceDIte]
      have hmk : Units.mk0 (x * y) hxy = Units.mk0 x hx * Units.mk0 y hy := Units.ext rfl
      rw [hmk, map_mul, Units.val_mul]

theorem evalFinMulChar_mul_apply {F : Type u} {L : Type v} [Field F] [DecidableEq F] [Field L]
    (χ χ' : Fˣ →* Lˣ) (x : F) :
    evalFinMulChar (χ * χ') x = evalFinMulChar χ x * evalFinMulChar χ' x := by
  by_cases hx : x = 0
  · subst hx
    simp only [evalFinMulChar, ↓reduceDIte, zero_mul]
  · simp only [evalFinMulChar, hx, ↓reduceDIte, MonoidHom.mul_apply, Units.val_mul]

theorem evalFinMulChar_inv {F : Type u} {L : Type v} [Field F] [DecidableEq F] [Field L]
    (χ : Fˣ →* Lˣ) (x : F) :
    evalFinMulChar χ⁻¹ x = (evalFinMulChar χ x)⁻¹ := by
  by_cases hx : x = 0
  · subst hx
    simp only [evalFinMulChar, ↓reduceDIte, inv_zero]
  · simp only [evalFinMulChar, hx, ↓reduceDIte, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]

/-! ### First orthogonality relations -/

/-- Sum of the trivial additive character over `F` equals `Fintype.card F`. -/
theorem sum_evalFinAddChar_one (F : Type u) (L : Type v) [Field F] [Fintype F] [Field L] :
    ∑ x : F, evalFinAddChar (1 : Multiplicative F →* Lˣ) x = (Fintype.card F : L) := by
  simp only [evalFinAddChar, MonoidHom.one_apply, Units.val_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Orthogonality of a nontrivial additive character over any finite field `F` and target `L`. -/
theorem sum_evalFinAddChar_ne_one {F : Type u} {L : Type v} [Field F] [Fintype F] [Field L]
    {ψ : Multiplicative F →* Lˣ} (hψ : ψ ≠ 1) :
    ∑ x : F, evalFinAddChar ψ x = 0 := by
  have hex : ∃ a : F, evalFinAddChar ψ a ≠ 1 := by
    by_contra! hall
    apply hψ
    refine MonoidHom.ext fun z => Units.ext ?_
    exact hall (Multiplicative.toAdd z)
  rcases hex with ⟨a, ha⟩
  have hshift : ∑ x : F, evalFinAddChar ψ (x + a) = ∑ x : F, evalFinAddChar ψ x :=
    Equiv.sum_comp (Equiv.addRight a) (evalFinAddChar ψ)
  have hmul : ∑ x : F, evalFinAddChar ψ (x + a) =
      (∑ x : F, evalFinAddChar ψ x) * evalFinAddChar ψ a := by
    simp_rw [evalFinAddChar_add, ← Finset.sum_mul]
  have hzero : (evalFinAddChar ψ a - 1) * ∑ x : F, evalFinAddChar ψ x = 0 := by
    linear_combination hmul.symm.trans hshift
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr ha)

theorem card_units_finite_field (F : Type u) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card Fˣ = Fintype.card F - 1 :=
  Fintype.card_units (α := F)

theorem cast_card_units_eq (F : Type u) (L : Type v) [Field F] [Fintype F] [Ring L] :
    ((Fintype.card F - 1 : ℕ) : L) = (Fintype.card F : L) - 1 := by
  have h1 : 1 ≤ Fintype.card F := Nat.one_le_of_lt Fintype.one_lt_card
  rw [Nat.cast_sub h1, Nat.cast_one]

/-- Sum of the trivial multiplicative character over `Fˣ` equals `Fintype.card F - 1`. -/
theorem sum_finMulChar_units_one (F : Type u) (L : Type v) [Field F] [Fintype F] [DecidableEq F]
    [Field L] :
    ∑ u : Fˣ, ((1 : Fˣ →* Lˣ) u).val = (Fintype.card F : L) - 1 := by
  simp only [MonoidHom.one_apply, Units.val_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, card_units_finite_field, cast_card_units_eq]

/-- Orthogonality of a nontrivial multiplicative character over `Fˣ`. -/
theorem sum_finMulChar_units_ne_one {F : Type u} {L : Type v} [Field F] [Fintype F]
    [DecidableEq F] [Field L] {χ : Fˣ →* Lˣ} (hχ : χ ≠ 1) :
    ∑ u : Fˣ, (χ u).val = 0 := by
  have hex : ∃ v : Fˣ, (χ v).val ≠ 1 := by
    by_contra! hall
    apply hχ
    exact MonoidHom.ext fun v => Units.ext (hall v)
  rcases hex with ⟨v, hv⟩
  have hshift : ∑ u : Fˣ, (χ (u * v)).val = ∑ u : Fˣ, (χ u).val :=
    Equiv.sum_comp (Equiv.mulRight v) (fun u => (χ u).val)
  have hmul : ∑ u : Fˣ, (χ (u * v)).val = (∑ u : Fˣ, (χ u).val) * (χ v).val := by
    simp_rw [map_mul, Units.val_mul, ← Finset.sum_mul]
  have hzero : ((χ v).val - 1) * ∑ u : Fˣ, (χ u).val = 0 := by
    linear_combination hmul.symm.trans hshift
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hv)

/-- Orthogonality of a nontrivial multiplicative character summed over all of `F`. -/
theorem sum_evalFinMulChar_ne_one {F : Type u} {L : Type v} [Field F] [Fintype F]
    [DecidableEq F] [Field L] {χ : Fˣ →* Lˣ} (hχ : χ ≠ 1) :
    ∑ x : F, evalFinMulChar χ x = 0 := by
  have hsum_eq : ∑ x : F, evalFinMulChar χ x = ∑ u : Fˣ, (χ u).val := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : F)), evalFinMulChar_zero, add_zero]
    refine Finset.sum_bij (fun x hx => Units.mk0 x (Finset.ne_of_mem_erase hx))
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ hab => congrArg Units.val hab)
      (fun u _ => ⟨u.val, Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩, Units.ext rfl⟩)
      (fun x hx => ?_)
    simp only [evalFinMulChar, Finset.ne_of_mem_erase hx, ↓reduceDIte]
  rw [hsum_eq, sum_finMulChar_units_ne_one hχ]

/-! ### Group-homomorphism and cyclic-generator helpers -/

theorem mulChar_inv_ne_one {M : Type*} {N : Type*} [Monoid M] [CommGroup N]
    {χ : M →* N} (h : χ ≠ 1) : χ⁻¹ ≠ 1 := by
  intro h1
  apply h
  exact MonoidHom.ext fun u => inv_eq_one.mp (congrArg (fun f : M →* N => f u) h1)

theorem mulChar_prod_inv {ι : Type*} {M : Type*} {N : Type*} [Monoid M] [CommGroup N]
    (s : Finset ι) (f : ι → M →* N) :
    (∏ i ∈ s, (f i)⁻¹) = (∏ i ∈ s, f i)⁻¹ :=
  MonoidHom.ext fun u => by
    simp only [MonoidHom.finsetProd_apply, MonoidHom.inv_apply, Finset.prod_inv_distrib]

theorem mulChar_eq_inv_of_mul_eq_one {M : Type*} {N : Type*} [Monoid M] [CommGroup N]
    {f g : M →* N} (h : f * g = 1) : f = g⁻¹ :=
  MonoidHom.ext fun u => eq_inv_of_mul_eq_one_left (congrArg (fun k : M →* N => k u) h)

theorem mulChar_inv_inv {M : Type*} {N : Type*} [Monoid M] [CommGroup N]
    (f : M →* N) : f⁻¹⁻¹ = f :=
  MonoidHom.ext fun u => inv_inv (f u)

theorem orderOf_unit_val {L : Type v} [Monoid L] (u : Lˣ) :
    orderOf u.val = orderOf u :=
  orderOf_injective (Units.coeHom L) Units.coeHom_injective u

theorem exists_primRoot_of_isAlgClosed {L : Type v} [Field L] [IsAlgClosed L]
    {n : ℕ} (hn : 1 ≤ n) (hchar : (n : L) ≠ 0) :
    ∃ ζ : L, IsPrimitiveRoot ζ n := by
  let _ : DecidableEq L := Classical.typeDecidableEq L
  have : NeZero n := ⟨by omega⟩
  rw [← card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot]
  have hsep : Polynomial.Separable (Polynomial.X ^ n - 1 : Polynomial L) :=
    Polynomial.separable_X_pow_sub_C (1 : L) hchar one_ne_zero
  have hdeg : (Polynomial.X ^ n - 1 : Polynomial L).natDegree = n :=
    Polynomial.natDegree_X_pow_sub_C (n := n) (a := (1 : L))
  have hroots : ((Polynomial.X ^ n - 1 : Polynomial L).roots).card = n := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hdeg]
  have hnodup : ((Polynomial.X ^ n - 1 : Polynomial L).roots).Nodup :=
    Polynomial.nodup_roots hsep
  have hnth : Polynomial.nthRoots n (1 : L) = (Polynomial.X ^ n - 1 : Polynomial L).roots := by
    simp only [Polynomial.nthRoots, Polynomial.C_1]
  let eqvSub : {x : L // x ∈ Polynomial.nthRoots n (1 : L)} ≃
      {x : L // x ∈ (Polynomial.nthRoots n (1 : L)).toFinset} :=
    Equiv.subtypeEquivRight fun _ => Multiset.mem_toFinset.symm
  rw [Nat.card_congr ((rootsOfUnityEquivNthRoots (R := L) (k := n)).trans eqvSub),
    Nat.card_eq_fintype_card, Fintype.card_coe, hnth, Multiset.toFinset_card_of_nodup hnodup,
    hroots]

theorem exists_cyclic_gen_units (F : Type u) [Field F] [Fintype F] :
    ∃ g₀ : Fˣ, orderOf g₀ = Fintype.card F - 1 ∧ ∀ u : Fˣ, u ∈ Subgroup.zpowers g₀ := by
  let _ : DecidableEq F := Classical.typeDecidableEq F
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := Fˣ)
  have htop : Subgroup.zpowers g₀ = ⊤ := (Subgroup.eq_top_iff' _).mpr hg₀
  have hord : orderOf g₀ = Fintype.card F - 1 := by
    rw [← Nat.card_zpowers, htop, Subgroup.card_top, Nat.card_eq_fintype_card,
      card_units_finite_field]
  exact ⟨g₀, hord, hg₀⟩

theorem pow_mem_of_zpowers {G : Type u} [Group G] {g u : G} {M : ℕ}
    (hM : 1 ≤ M) (hord : orderOf g = M) (hmem : u ∈ Subgroup.zpowers g) :
    ∃ k < M, g ^ k = u := by
  rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨z, hz⟩
  refine ⟨(z % (M : ℤ)).toNat, ?_, ?_⟩
  · have hlt : z % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos z (by omega)
    have hnn : 0 ≤ z % (M : ℤ) := Int.emod_nonneg z (by omega)
    omega
  · have hnn : 0 ≤ z % (M : ℤ) := Int.emod_nonneg z (by omega)
    rw [← hz, ← zpow_natCast, Int.toNat_of_nonneg hnn, zpow_eq_zpow_iff_modEq, hord]
    exact Int.mod_modEq z M

/-! ### Character completeness and dual orthogonality -/

/-- Existence of a cyclic generator `χ₁` of exact order `q - 1` generating `Fˣ →* Lˣ`. -/
theorem exists_finMulChar_generator (F : Type u) (L : Type v)
    [Field F] [Fintype F] [Field L] [CharZero L] [IsAlgClosed L] :
    ∃ χ₁ : Fˣ →* Lˣ,
      orderOf χ₁ = Fintype.card F - 1 ∧
        ∀ χ : Fˣ →* Lˣ, ∃ k < Fintype.card F - 1, χ = χ₁ ^ k := by
  set M := Fintype.card F - 1
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hM : 1 ≤ M := by omega
  have : NeZero M := ⟨by omega⟩
  obtain ⟨g₀, hord_g₀, hgen_g₀⟩ := exists_cyclic_gen_units F
  obtain ⟨ζ, hζ⟩ := exists_primRoot_of_isAlgClosed (L := L) hM (Nat.cast_ne_zero.mpr (by omega))
  let ζu : Lˣ := hζ.toRootsOfUnity.val
  have hζu_ord : orderOf ζu = M := by
    rw [← orderOf_unit_val, show ζu.val = ζ from rfl, hζ.eq_orderOf]
  have hζu_dvd : orderOf ζu ∣ orderOf g₀ := by rw [hζu_ord, hord_g₀]
  let χ₁ : Fˣ →* Lˣ := monoidHomOfForallMemZpowers hgen_g₀ hζu_dvd
  have hχ₁_g₀ : χ₁ g₀ = ζu := monoidHomOfForallMemZpowers_apply_gen hgen_g₀ hζu_dvd
  have hχ₁_pow_M : χ₁ ^ M = 1 := by
    apply (MonoidHom.eq_iff_eq_on_generator hgen_g₀ _ _).mpr
    rw [MonoidHom.pow_apply, MonoidHom.one_apply, hχ₁_g₀, ← orderOf_dvd_iff_pow_eq_one, hζu_ord]
  have hχ₁_ord : orderOf χ₁ = M := by
    apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hχ₁_pow_M)
    let ev₀ : (Fˣ →* Lˣ) →* Lˣ :=
      { toFun := fun χ => χ g₀, map_one' := rfl, map_mul' := fun _ _ => rfl }
    have hdvd : orderOf (ev₀ χ₁) ∣ orderOf χ₁ := orderOf_map_dvd ev₀ χ₁
    rwa [show ev₀ χ₁ = ζu from hχ₁_g₀, hζu_ord] at hdvd
  refine ⟨χ₁, hχ₁_ord, fun χ => ?_⟩
  have hpowM : (χ g₀) ^ M = 1 := by
    rw [← map_pow, show M = orderOf g₀ from hord_g₀.symm, pow_orderOf_eq_one, map_one]
  have hmem_z : χ g₀ ∈ Subgroup.zpowers ζu := by
    have hmem_r : χ g₀ ∈ rootsOfUnity M L := (mem_rootsOfUnity M (χ g₀)).mpr hpowM
    have hle : Subgroup.zpowers ζu ≤ rootsOfUnity M L := by
      rw [Subgroup.zpowers_le]
      exact (mem_rootsOfUnity M ζu).mpr (by rw [← hζu_ord, pow_orderOf_eq_one])
    have heq_sub : Subgroup.zpowers ζu = rootsOfUnity M L :=
      Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, hζu_ord, hζ.card_rootsOfUnity])
    rwa [← heq_sub] at hmem_r
  rcases pow_mem_of_zpowers hM hζu_ord hmem_z with ⟨k, hk, hgk⟩
  refine ⟨k, hk, (MonoidHom.eq_iff_eq_on_generator hgen_g₀ _ _).mpr ?_⟩
  rw [MonoidHom.pow_apply, hχ₁_g₀, hgk]

/-- Exact cardinality of the multiplicative character group `Fˣ →* Lˣ`. -/
theorem card_finMulChar (F : Type u) (L : Type v)
    [Field F] [Fintype F] [Field L] [CharZero L] [IsAlgClosed L] :
    Nat.card (Fˣ →* Lˣ) = Fintype.card F - 1 := by
  obtain ⟨χ₁, hχ₁_ord, hall_mul⟩ := exists_finMulChar_generator F L
  set M := Fintype.card F - 1
  let f : Fin M → (Fˣ →* Lˣ) := fun k => χ₁ ^ k.val
  have hbij : Function.Bijective f := by
    refine ⟨fun a b hab => ?_, fun χ => ?_⟩
    · ext
      have ha' : a.val < orderOf χ₁ := hχ₁_ord.symm ▸ a.isLt
      have hb' : b.val < orderOf χ₁ := hχ₁_ord.symm ▸ b.isLt
      exact pow_injOn_Iio_orderOf ha' hb' hab
    · rcases hall_mul χ with ⟨k, hk, rfl⟩
      exact ⟨⟨k, hk⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]

/-- Dual orthogonality of multiplicative characters generated by any order-`q - 1` character
`χ₁`. -/
theorem finMulChar_dual_orthog {F : Type u} {L : Type v} [Field F] [Fintype F] [DecidableEq F]
    [Field L] {χ₁ : Fˣ →* Lˣ} (hχ₁_ord : orderOf χ₁ = Fintype.card F - 1) (u v : Fˣ) :
    ∑ k ∈ Finset.range (Fintype.card F - 1), ((χ₁ ^ k) u).val * (((χ₁ ^ k)⁻¹) v).val =
      if u = v then ((Fintype.card F - 1 : ℕ) : L) else 0 := by
  set M := Fintype.card F - 1
  have hM : 1 ≤ M := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hχ₁_pow_M : χ₁ ^ M = 1 := by rw [← hχ₁_ord, pow_orderOf_eq_one]
  have hsum_congr : ∑ k ∈ Finset.range M, ((χ₁ ^ k) u).val * (((χ₁ ^ k)⁻¹) v).val =
      ∑ k : Fin M, (((χ₁ ^ k.val) (u * v⁻¹)).val : L) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, MonoidHom.inv_apply,
      Units.val_inv_eq_inv_val]
  rw [hsum_congr]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, mul_inv_cancel, map_one, Units.val_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · simp only [huv, ↓reduceIte]
    have hw_ne : u * v⁻¹ ≠ 1 := fun h1 => huv (eq_of_mul_inv_eq_one h1)
    obtain ⟨g₀, hord_g₀, hgen_g₀⟩ := exists_cyclic_gen_units F
    have hχ₁_g₀_ord : orderOf (χ₁ g₀) = M := by
      apply Nat.dvd_antisymm
      · exact orderOf_dvd_of_pow_eq_one
          (by rw [← map_pow, show M = orderOf g₀ from hord_g₀.symm, pow_orderOf_eq_one, map_one])
      · rw [← hχ₁_ord]
        apply orderOf_dvd_of_pow_eq_one
        apply (MonoidHom.eq_iff_eq_on_generator hgen_g₀ _ _).mpr
        rw [MonoidHom.pow_apply, MonoidHom.one_apply, pow_orderOf_eq_one]
    have hev_ne : χ₁ (u * v⁻¹) ≠ 1 := by
      intro h1
      rcases pow_mem_of_zpowers hM hord_g₀ (hgen_g₀ (u * v⁻¹)) with ⟨k, _, hgk⟩
      have hdvd_k : orderOf (χ₁ g₀) ∣ k := by
        apply orderOf_dvd_of_pow_eq_one
        rw [← map_pow, hgk]
        exact h1
      have hpow_g₀ : g₀ ^ k = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp ((hχ₁_g₀_ord.trans hord_g₀.symm) ▸ hdvd_k)
      exact hw_ne (hgk.symm.trans hpow_g₀)
    have hgeom : (χ₁ (u * v⁻¹)).val ≠ 1 := fun hv1 => hev_ne (Units.ext hv1)
    have hpow_M : ((χ₁ (u * v⁻¹)).val) ^ M = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, hχ₁_pow_M, MonoidHom.one_apply,
        Units.val_one]
    have hrew : ∑ k : Fin M, (((χ₁ ^ k.val) (u * v⁻¹)).val : L) =
        ∑ k ∈ Finset.range M, ((χ₁ (u * v⁻¹)).val) ^ k := by
      rw [Fin.sum_univ_eq_sum_range (fun k => (((χ₁ ^ k) (u * v⁻¹)).val : L))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [MonoidHom.pow_apply, Units.val_pow_eq_pow_val]
    rw [hrew]
    have hmul_zero : ((χ₁ (u * v⁻¹)).val - 1) * ∑ k ∈ Finset.range M, ((χ₁ (u * v⁻¹)).val) ^ k =
        0 := by
      rw [mul_comm, geom_sum_mul, hpow_M, sub_self]
    exact (mul_eq_zero.mp hmul_zero).resolve_left (sub_ne_zero.mpr hgeom)

private noncomputable def basisToFinAddChar {F : Type u} {L : Type v} [Field F]
    [Field L] {p r : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    (bFin : Module.Basis (Fin r) (ZMod p) F) (w : Fin r → rootsOfUnity p L) :
    Multiplicative F →* Lˣ where
  toFun x := ∏ i : Fin r, (w i).val ^ ZMod.val (bFin.equivFun (Multiplicative.toAdd x) i)
  map_one' := by
    change (∏ i : Fin r, (w i).val ^ ZMod.val (bFin.equivFun 0 i)) = 1
    simp only [map_zero, Pi.zero_apply, ZMod.val_zero, pow_zero, Finset.prod_const_one]
  map_mul' x y := by
    rw [toAdd_mul, map_add, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hwp : ((w i).val) ^ p = 1 := (mem_rootsOfUnity p (w i).val).mp (w i).prop
    have hdvd : orderOf (w i).val ∣ p := orderOf_dvd_of_pow_eq_one hwp
    rw [Pi.add_apply, ← pow_add, ← pow_mod_orderOf, ZMod.val_add,
      Nat.mod_mod_of_dvd _ hdvd, pow_mod_orderOf]

private theorem basisToFinAddChar_apply_basis {F : Type u} {L : Type v} [Field F]
    [Field L] {p r : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    (bFin : Module.Basis (Fin r) (ZMod p) F) (w : Fin r → rootsOfUnity p L) (i : Fin r) :
    basisToFinAddChar bFin w (Multiplicative.ofAdd (bFin i)) = (w i).val := by
  dsimp only [basisToFinAddChar, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [Finset.prod_eq_single i]
  · rw [bFin.equivFun_self, ite_eq_left rfl, ZMod.val_one, pow_one]
  · intro j _ hji
    rw [bFin.equivFun_self, ite_eq_right (Ne.symm hji), ZMod.val_zero, pow_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private theorem basisToFinAddChar_bijective {F : Type u} {L : Type v} [Field F]
    [Field L] {p r : ℕ} [Fact p.Prime] [CharP F p] [Algebra (ZMod p) F]
    (bFin : Module.Basis (Fin r) (ZMod p) F) :
    Function.Bijective (basisToFinAddChar (L := L) bFin) := by
  refine ⟨fun w₁ w₂ hw => ?_, fun ψ => ?_⟩
  · funext i
    apply Subtype.ext
    have happ := congrArg (fun f : Multiplicative F →* Lˣ => f (Multiplicative.ofAdd (bFin i))) hw
    rwa [basisToFinAddChar_apply_basis, basisToFinAddChar_apply_basis] at happ
  · have hψp : ∀ x : F, (ψ (Multiplicative.ofAdd x)) ^ p = 1 := fun x => by
      have hpx : p • x = 0 := by rw [nsmul_eq_mul, CharP.cast_eq_zero F p, zero_mul]
      rw [← map_pow, ← ofAdd_nsmul, hpx, ofAdd_zero, map_one]
    let w : Fin r → rootsOfUnity p L := fun i =>
      ⟨ψ (Multiplicative.ofAdd (bFin i)), (mem_rootsOfUnity p _).mpr (hψp (bFin i))⟩
    refine ⟨w, MonoidHom.ext fun z => ?_⟩
    set x := Multiplicative.toAdd z
    have hrepr : x = ∑ i : Fin r, bFin.equivFun x i • bFin i := (bFin.sum_equivFun x).symm
    conv_rhs => rw [show z = Multiplicative.ofAdd x from rfl, hrepr]
    have hmap_sum : ∀ s : Finset (Fin r),
        ψ (Multiplicative.ofAdd (∑ i ∈ s, bFin.equivFun x i • bFin i)) =
          ∏ i ∈ s, (w i).val ^ ZMod.val (bFin.equivFun x i) := fun s => by
      refine Finset.induction_on s (by rw [Finset.sum_empty, ofAdd_zero, map_one,
        Finset.prod_empty]) fun i s his ih => ?_
      rw [Finset.sum_insert his, ofAdd_add, map_mul, ih, Finset.prod_insert his]
      congr 1
      have hsmul : bFin.equivFun x i • bFin i = ZMod.val (bFin.equivFun x i) • bFin i := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (bFin.equivFun x i)]
        exact Nat.cast_smul_eq_nsmul (ZMod p) (ZMod.val (bFin.equivFun x i)) (bFin i)
      rw [hsmul, ofAdd_nsmul, map_pow]
    exact (hmap_sum Finset.univ).symm

/-- Exact cardinality of the additive character group `Multiplicative F →* Lˣ`. -/
theorem card_finAddChar (F : Type u) (L : Type v)
    [Field F] [Fintype F] [Field L] [CharZero L] [IsAlgClosed L] :
    Nat.card (Multiplicative F →* Lˣ) = Fintype.card F := by
  set p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  have : Fact p.Prime := ⟨hp⟩
  have : CharP F p := ringChar.charP F
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  obtain ⟨ζp, hζp⟩ := exists_primRoot_of_isAlgClosed (L := L) hp.one_lt.le
    (Nat.cast_ne_zero.mpr hp.ne_zero)
  let b := Module.Free.chooseBasis (ZMod p) F
  let ι := Module.Free.ChooseBasisIndex (ZMod p) F
  let r := Fintype.card ι
  have hr_eq : r = Module.finrank (ZMod p) F :=
    (Module.finrank_eq_card_chooseBasisIndex (ZMod p) F).symm
  let bFin : Module.Basis (Fin r) (ZMod p) F := b.reindex (Fintype.equivFin ι)
  have hcard_F : Fintype.card F = p ^ r := by rw [hr_eq, FiniteField.pow_finrank_eq_card p F]
  rw [← Nat.card_congr (Equiv.ofBijective _ (basisToFinAddChar_bijective (L := L) bFin)),
    Nat.card_fun, Nat.card_fin, hζp.card_rootsOfUnity, hcard_F]

/-- Existence of a nontrivial additive character `ψ : Multiplicative F →* Lˣ`. -/
theorem exists_finAddChar_ne_one (F : Type u) (L : Type v)
    [Field F] [Finite F] [Field L] [CharZero L] [IsAlgClosed L] :
    ∃ ψ : Multiplicative F →* Lˣ, ψ ≠ 1 := by
  have : Fintype F := Fintype.ofFinite F
  have hcard : 1 < Nat.card (Multiplicative F →* Lˣ) := by
    rw [card_finAddChar F L]; exact Fintype.one_lt_card
  have hnt : Nontrivial (Multiplicative F →* Lˣ) := Finite.one_lt_card_iff_nontrivial.mp hcard
  exact @exists_ne _ hnt 1

/-- Existence of an exact order-`g` multiplicative character valued in `AlgebraicClosure ℚ` for
every divisor `g ∣ Fintype.card F - 1`. -/
theorem exists_finMulChar_orderOf_algClosureRat (F : Type u) [Field F] [Fintype F]
    {g : ℕ} (hg : g ∣ Fintype.card F - 1) :
    ∃ χ : Fˣ →* (AlgebraicClosure ℚ)ˣ, orderOf χ = g := by
  obtain ⟨χ₁, hord_χ₁, _⟩ := exists_finMulChar_generator F (AlgebraicClosure ℚ)
  have hM : 1 ≤ Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  rcases hg with ⟨k, hk⟩
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_zero : k = 0 := by omega
    rw [hk_zero, mul_zero] at hk
    omega
  refine ⟨χ₁ ^ k, ?_⟩
  rw [orderOf_pow' χ₁ hk_pos.ne', hord_χ₁, hk, Nat.gcd_eq_right (dvd_mul_left k g),
    Nat.mul_div_cancel g hk_pos]

end Cslib.NumberTheory.GaussJacobiAndWeil

end
