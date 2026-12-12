/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import CslibFrontier.Tactic.NatDegree

/-!
# Canonical Trace Character, Additive Character Classification, and Gauss–Jacobi Sums

This module provides the finite-field character foundation shared across the Kloosterman, Salié,
diagonal-hypersurface, and Carlitz–Uchiyama developments:

* The canonical trace additive character `traceAddChar p F` on any finite `ZMod p`-field `F`,
  together with basic norm, conjugation, orthogonality, transport, and Artin–Schreier trace
  identities.
* Classification of all nontrivial additive characters on `F` as multiplicative shifts
  `(traceAddChar p F).mulShift u` (`u ≠ 0`).
* Exact Gauss and Jacobi sum norm and quadratic-square identities built directly atop Mathlib's
  `gaussSum` and `jacobiSum`.

## Main results

* `Cslib.NumberTheory.traceAddChar`: canonical additive trace character
  `x ↦ e_p(Tr_{F / ZMod p}(x))`.
* `Cslib.NumberTheory.exists_mulShift_traceAddChar`: every nontrivial `ψ : AddChar F ℂ` equals
  `(traceAddChar p F).mulShift u` for some `u ≠ 0`.
* `Cslib.NumberTheory.gaussSum_norm_sq`: exact `χ = 1` value (`-1`) and norm `‖G(χ, ψ)‖ = √|F|`
  for `χ ≠ 1`.
* `Cslib.NumberTheory.gaussSum_quadraticChar_sq`: quadratic Gauss sum square
  `G(χ₂, ψ) ^ 2 = χ₂(-1) * |F|` in odd characteristic.
* `Cslib.NumberTheory.jacobiSum_mul_gaussSum_and_norm`: Jacobi–Gauss factorization and norm
  `‖J(χ₁, χ₂)‖ = √|F|`.

## Implementation notes

Finite-field additive characters are kept in Mathlib's `AddChar F ℂ` form, with `traceAddChar`
exposed as `ZMod.stdAddChar.compAddMonoidHom (Algebra.trace (ZMod p) F).toAddMonoidHom` so
downstream proofs can rewrite directly via `Algebra.trace` and `ZMod.stdAddChar`. Helper lemmas
shared across sibling submodules (`addChar_norm_one`, `addChar_star_apply`,
`sum_units_eq_sum_sub_zero`, `sum_addChar_mul_left_eq_zero`, `trace_algEquiv`,
`trace_pow_sub_self`) are exported in `Cslib.NumberTheory` to avoid duplicating character
boilerplate.

## References

* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Graduate
  Texts in Mathematics 84, Springer, New York, 1990, Ch. 8.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications 20, Cambridge University Press, 1997, Ch. 5.
-/

public section

namespace Cslib.NumberTheory

open Finset Polynomial
open scoped BigOperators

universe u

/-- Canonical additive trace character `x ↦ e_p(Tr_{F / ZMod p}(x))` on any finite `ZMod p`-field
`F`. -/
@[expose] noncomputable def traceAddChar (p : ℕ) [NeZero p] (F : Type u) [Field F]
    [Algebra (ZMod p) F] : AddChar F ℂ :=
  ZMod.stdAddChar.compAddMonoidHom (Algebra.trace (ZMod p) F).toAddMonoidHom

/-! ### Finite-field additive and multiplicative character helpers -/

private theorem ringChar_pos_of_finite_field (F : Type*) [Field F] [Finite F] :
    0 < ringChar F :=
  (CharP.char_is_prime F (ringChar F)).pos

section CharacterHelpers

variable {F : Type*} [Field F]

/-- Every value of an additive character `ψ : AddChar F ℂ` on a finite field lies on the unit
circle. -/
theorem addChar_norm_one [Finite F] (ψ : AddChar F ℂ) (x : F) :
    ‖ψ x‖ = 1 := by
  let p := ringChar F
  have : CharP F p := ringChar.charP F
  have hpx : p • x = 0 := by
    rw [nsmul_eq_mul, CharP.cast_eq_zero F p, zero_mul]
  have hpow1 : (ψ x) ^ p = 1 := by
    rw [← ψ.map_nsmul_eq_pow, hpx, ψ.map_zero_eq_one]
  have hnorm_pow : ‖ψ x‖ ^ p = 1 := by
    rw [← norm_pow, hpow1, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (ringChar_pos_of_finite_field F).ne').mp hnorm_pow

/-- Complex conjugation of an additive character on a finite field negates its argument. -/
theorem addChar_star_apply [Finite F] (ψ : AddChar F ℂ) (x : F) :
    star (ψ x) = ψ (-x) :=
  AddChar.starComp_apply (ringChar_pos_of_finite_field F) x

/-- Every value of a multiplicative character `χ : MulChar F ℂ` on a unit of a finite field has
norm `1`. -/
theorem mulChar_unit_norm_one [Finite F] (χ : MulChar F ℂ) (u : Fˣ) :
    ‖χ u‖ = 1 := by
  cases nonempty_fintype F
  have hq_gt1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hpos : 0 < Fintype.card F - 1 := by omega
  have hpow1 : (χ u) ^ (Fintype.card F - 1) = 1 := by
    rw [← map_pow, FiniteField.pow_card_sub_one_eq_one u.val u.ne_zero, map_one]
  have hnorm_pow : ‖χ u‖ ^ (Fintype.card F - 1) = 1 := by
    rw [← norm_pow, hpow1, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hpos.ne').mp hnorm_pow

/-- Sum over the unit group `Fˣ` equals the full field sum minus the `0` term. -/
theorem sum_units_eq_sum_sub_zero [Fintype F] [DecidableEq F] (g : F → ℂ) :
    (∑ u : Fˣ, g (u : F)) = (∑ x : F, g x) - g 0 := by
  have hsub : (univ.image fun u : Fˣ => (u : F)) = univ.erase (0 : F) := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_erase, ne_eq]
    exact ⟨fun ⟨u, hu⟩ => ⟨hu ▸ u.ne_zero, trivial⟩,
      fun ⟨hx, _⟩ => ⟨Units.mk0 x hx, rfl⟩⟩
  rw [← sum_image (f := g) (fun _ _ _ _ huv => Units.ext huv), hsub,
    sum_erase_eq_sub (mem_univ (0 : F))]

/-- Orthogonality of a nontrivial additive character under nonzero left multiplication. -/
theorem sum_addChar_mul_left_eq_zero [Fintype F] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {c : F}
    (hc : c ≠ 0) :
    (∑ x : F, ψ (c * x)) = 0 := by
  have h : (∑ x : F, ψ (c * x)) = ∑ x : F, (ψ.mulShift c) x := rfl
  rw [h]
  exact AddChar.sum_eq_zero_of_ne_one ((AddChar.IsPrimitive.of_ne_one hψ) hc)

end CharacterHelpers

section TraceHelpers

variable (p : ℕ) [Fact p.Prime]

/-- The finite-field trace map `Algebra.trace (ZMod p) F` is not identically zero. -/
theorem exists_trace_ne_zero (F : Type*) [Field F] [Finite F] [Algebra (ZMod p) F] :
    ∃ x₀ : F, Algebra.trace (ZMod p) F x₀ ≠ 0 := by
  by_contra! hall
  exact Algebra.trace_ne_zero (ZMod p) F (LinearMap.ext hall)

/-- Cardinality of a finite `ZMod p`-field equals `p ^ finrank` with `finrank ≥ 1`. -/
theorem card_eq_pow_finrank_and_pos (F : Type*) [Field F] [Fintype F] [Algebra (ZMod p) F] :
    Fintype.card F = p ^ Module.finrank (ZMod p) F ∧ 1 ≤ Module.finrank (ZMod p) F := by
  have hcard : Fintype.card F = p ^ Module.finrank (ZMod p) F := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod p) (V := F),
      Nat.card_zmod]
  refine ⟨hcard, ?_⟩
  by_contra! hr0
  have hrz : Module.finrank (ZMod p) F = 0 := by omega
  rw [hrz, pow_zero] at hcard
  have : 1 < Fintype.card F := Fintype.one_lt_card
  omega

/-- The canonical trace character `traceAddChar p F` is nontrivial on every finite
`ZMod p`-field. -/
theorem traceAddChar_ne_one (F : Type u) [Field F] [Finite F] [Algebra (ZMod p) F] :
    traceAddChar p F ≠ 1 := by
  obtain ⟨x₀, hx₀⟩ := exists_trace_ne_zero p F
  intro h1
  have hx1 : traceAddChar p F x₀ = (1 : AddChar F ℂ) x₀ := DFunLike.congr_fun h1 x₀
  change ZMod.stdAddChar ((Algebra.trace (ZMod p) F) x₀) = 1 at hx1
  exact hx₀ (ZMod.injective_stdAddChar (hx1.trans ZMod.stdAddChar.map_zero_eq_one.symm))

/-- `Algebra.trace` is invariant under `(ZMod p)`-algebra equivalences of finite fields. -/
theorem trace_algEquiv {F₁ F₂ : Type*} [Field F₁] [Finite F₁] [Algebra (ZMod p) F₁]
    [Field F₂] [Finite F₂] [Algebra (ZMod p) F₂]
    (e : F₁ ≃ₐ[ZMod p] F₂) (y : F₁) :
    Algebra.trace (ZMod p) F₁ y = Algebra.trace (ZMod p) F₂ (e y) := by
  apply (algebraMap (ZMod p) F₂).injective
  have h1 := congrArg e (FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) F₁ y)
  have h2 := FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) F₂ (e y)
  have hfin : Module.finrank (ZMod p) F₁ = Module.finrank (ZMod p) F₂ :=
    LinearEquiv.finrank_eq e.toLinearEquiv
  rw [e.commutes, map_sum, hfin] at h1
  rw [h1, h2]
  exact sum_congr rfl fun _ _ => map_pow e y _

/-- Artin–Schreier telescoping identity: `Tr_{F / ZMod p}(y ^ p - y) = 0` for all `y : F`. -/
theorem trace_pow_sub_self (F : Type*) [Field F] [Finite F] [Algebra (ZMod p) F] (y : F) :
    Algebra.trace (ZMod p) F (y ^ p - y) = 0 := by
  let instFinF : Fintype F := Fintype.ofFinite F
  have hp_prime : p.Prime := Fact.out
  have hcharF : CharP F p := (Algebra.charP_iff (ZMod p) F p).mp (ZMod.charP p)
  have : ExpChar F p := ExpChar.prime hp_prime
  apply (algebraMap (ZMod p) F).injective
  rw [map_zero, FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) F (y ^ p - y), Nat.card_zmod]
  obtain ⟨hcard_F, _⟩ := card_eq_pow_finrank_and_pos p F
  have hstep : ∀ i : ℕ, (y ^ p - y) ^ (p ^ i) = y ^ (p ^ (i + 1)) - y ^ (p ^ i) := fun i => by
    rw [sub_pow_expChar_pow_of_commute _ _ (Commute.all _ _), ← pow_mul, pow_succ']
  simp_rw [hstep]
  rw [sum_range_sub (fun i => y ^ (p ^ i)), pow_zero, pow_one, ← hcard_F, FiniteField.pow_card,
    sub_self]

/-- Every nontrivial additive character `ψ : AddChar F ℂ` on a finite `ZMod p`-field `F` has the
form `(traceAddChar p F).mulShift u` for some nonzero `u : F`. -/
theorem exists_mulShift_traceAddChar (F : Type u) [Field F] [Finite F] [Algebra (ZMod p) F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    ∃ u : F, u ≠ 0 ∧ ψ = (traceAddChar p F).mulShift u := by
  classical
  let instFinF : Fintype F := Fintype.ofFinite F
  have hp_prime : p.Prime := Fact.out
  have : CharP F p := (Algebra.charP_iff (ZMod p) F p).mp (ZMod.charP p)
  -- Phase 1: lift each `ψ x` (a `p`-th root of unity) to a unique value in `ZMod p`.
  have hval_in_std : ∀ x : F, ∃ c : ZMod p, ZMod.stdAddChar c = ψ x := by
    have hpoly_ne : ((X : ℂ[X]) ^ p - 1) ≠ 0 := by
      intro h0
      have hd := congrArg (fun P : ℂ[X] => P.coeff p) h0
      rw [coeff_zero, coeff_sub, coeff_X_pow, ite_eq_left rfl,
        coeff_one, ite_eq_right hp_prime.ne_zero, sub_zero] at hd
      exact one_ne_zero hd
    have hdeg_le : ((X : ℂ[X]) ^ p - 1).natDegree ≤ p := by nat_degree
    have hsub : (univ : Finset (ZMod p)).image ZMod.stdAddChar ⊆
        ((X : ℂ[X]) ^ p - 1).roots.toFinset := by
      intro z hz
      obtain ⟨c, _, rfl⟩ := mem_image.mp hz
      rw [Multiset.mem_toFinset, mem_roots hpoly_ne, IsRoot.def, eval_sub, eval_X_pow, eval_one,
        ← ZMod.stdAddChar.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero (ZMod p) p, zero_mul,
        ZMod.stdAddChar.map_zero_eq_one, sub_self]
    have hcard_img : #((univ : Finset (ZMod p)).image ZMod.stdAddChar) = p := by
      rw [card_image_of_injective _ ZMod.injective_stdAddChar, card_univ, ZMod.card]
    have hcard_r : #((X : ℂ[X]) ^ p - 1).roots.toFinset ≤ p :=
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans hdeg_le)
    have heq_set : (univ : Finset (ZMod p)).image ZMod.stdAddChar =
        ((X : ℂ[X]) ^ p - 1).roots.toFinset :=
      eq_of_subset_of_card_le hsub (hcard_img.symm ▸ hcard_r)
    intro x
    have hpow1 : (ψ x) ^ p = 1 := by
      rw [← ψ.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero F p, zero_mul,
        ψ.map_zero_eq_one]
    have hmem : ψ x ∈ ((X : ℂ[X]) ^ p - 1).roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hpoly_ne, IsRoot.def, eval_sub, eval_X_pow, eval_one,
        hpow1, sub_self]
    rw [← heq_set, mem_image] at hmem
    obtain ⟨c, _, hc⟩ := hmem
    exact ⟨c, hc⟩
  -- Phase 2: package the lifted map as a `ZMod p`-linear functional `F →ₗ[ZMod p] ZMod p`.
  let ellFn (x : F) : ZMod p := (hval_in_std x).choose
  have hell_spec : ∀ x : F, ZMod.stdAddChar (ellFn x) = ψ x :=
    fun x => (hval_in_std x).choose_spec
  have hell_add : ∀ x y : F, ellFn (x + y) = ellFn x + ellFn y := by
    intro x y
    apply ZMod.injective_stdAddChar
    rw [ZMod.stdAddChar.map_add_eq_mul, hell_spec, hell_spec, hell_spec, ψ.map_add_eq_mul]
  let ellLin : F →ₗ[ZMod p] ZMod p :=
    { toFun := ellFn
      map_add' := hell_add
      map_smul' := fun c x => by
        apply ZMod.injective_stdAddChar
        have hc_val : (c.val : ZMod p) = c := ZMod.natCast_zmod_val c
        have hsmul_F : c • x = c.val • x := by
          conv_lhs => rw [← hc_val]
          rw [Nat.cast_smul_eq_nsmul]
        have hsmul_Z : c * ellFn x = c.val • ellFn x := by
          conv_lhs => rw [← hc_val]
          rw [nsmul_eq_mul]
        rw [RingHom.id_apply, smul_eq_mul, hsmul_F, hsmul_Z,
          ZMod.stdAddChar.map_nsmul_eq_pow, hell_spec, hell_spec, ψ.map_nsmul_eq_pow] }
  -- Phase 3: surjectivity of the nondegenerate trace pairing `u ↦ (x ↦ Tr(u * x))`.
  let trPair : F →ₗ[ZMod p] (F →ₗ[ZMod p] ZMod p) :=
    { toFun := fun u =>
        { toFun := fun x => Algebra.trace (ZMod p) F (u * x)
          map_add' := fun x y => by rw [mul_add, map_add]
          map_smul' := fun c x => by rw [mul_smul_comm, LinearMap.map_smul, RingHom.id_apply] }
      map_add' := fun u v => by
        ext x
        simp [add_mul]
      map_smul' := fun c u => by
        ext x
        simp }
  have htr_inj : Function.Injective trPair := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    by_contra hu_ne
    obtain ⟨x₀, hx₀⟩ := exists_trace_ne_zero p F
    have heval := LinearMap.congr_fun hu (u⁻¹ * x₀)
    simp only [trPair, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
      mul_inv_cancel_left₀ hu_ne] at heval
    exact hx₀ heval
  have hfin_eq : Module.finrank (ZMod p) F =
      Module.finrank (ZMod p) (F →ₗ[ZMod p] ZMod p) := by
    rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
  have htr_surj : Function.Surjective trPair :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp htr_inj
  obtain ⟨u, hu_eq⟩ := htr_surj ellLin
  have hψ_eq : ψ = (traceAddChar p F).mulShift u := by
    ext x
    rw [← hell_spec x]
    have hx := LinearMap.congr_fun hu_eq x
    dsimp only [trPair, ellLin, LinearMap.coe_mk, AddHom.coe_mk] at hx
    rw [← hx]
    rfl
  have hu_ne : u ≠ 0 := by
    intro hu0
    rw [hu0, AddChar.mulShift_zero] at hψ_eq
    exact hψ hψ_eq
  exact ⟨u, hu_ne, hψ_eq⟩

end TraceHelpers

/-! ### Gauss and Jacobi sum norm and quadratic-square identities -/

section GaussAndJacobi

variable {F : Type u} [Field F] [Fintype F]

/-- Exact Gauss sum evaluation for `χ = 1` (`-1`) and norm identity `G * star G = |F|`,
`‖G‖ = √|F|` for `χ ≠ 1` (built on Mathlib's `gaussSum`). -/
theorem gaussSum_norm_sq {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (χ : MulChar F ℂ) :
    (χ = 1 → gaussSum χ ψ = -1) ∧
      (χ ≠ 1 → gaussSum χ ψ * star (gaussSum χ ψ) = (Fintype.card F : ℂ) ∧
        ‖gaussSum χ ψ‖ = Real.sqrt (Fintype.card F)) := by
  refine ⟨fun hχ1 => hχ1 ▸ gaussSum_one_left hψ, fun hχ => ?_⟩
  have hnorm_sq : gaussSum χ ψ * star (gaussSum χ ψ) = (Fintype.card F : ℂ) := by
    rw [star_gaussSum_eq]
    exact gaussSum_mul_gaussSum_eq_card hχ (AddChar.IsPrimitive.of_ne_one hψ)
  refine ⟨hnorm_sq, ?_⟩
  have hconj : gaussSum χ ψ * star (gaussSum χ ψ) = ((‖gaussSum χ ψ‖ ^ 2 : ℝ) : ℂ) := by
    change gaussSum χ ψ * (starRingEnd ℂ) (gaussSum χ ψ) = _
    rw [Complex.mul_conj', Complex.ofReal_pow]
  have hreal_sq : ‖gaussSum χ ψ‖ ^ 2 = (Fintype.card F : ℝ) :=
    Complex.ofReal_injective (hconj.symm.trans hnorm_sq)
  rw [← hreal_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Exact quadratic Gauss sum square `G(χ₂, ψ) ^ 2 = χ₂(-1) * |F|` over odd-characteristic `F`. -/
theorem gaussSum_quadraticChar_sq (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) ψ ^ 2 =
      (quadraticChar F (-1) : ℂ) * (Fintype.card F : ℂ) := by
  let χ₂ : MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  have hχ₂_ne : χ₂ ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff (f := Int.castRingHom ℂ)
      Int.cast_injective).mpr (quadraticChar_ne_one hchar)
  have hχ₂_quad : χ₂.IsQuadratic := fun a => by
    rcases quadraticChar_isQuadratic F a with h | h | h
    · left
      change (quadraticChar F a : ℂ) = 0
      simp [h]
    · right
      left
      change (quadraticChar F a : ℂ) = 1
      simp [h]
    · right
      right
      change (quadraticChar F a : ℂ) = -1
      simp [h]
  exact gaussSum_sq hχ₂_ne hχ₂_quad (AddChar.IsPrimitive.of_ne_one hψ)

/-- Exact Jacobi–Gauss identity and norm `‖J(χ₁, χ₂)‖ = √|F|` over every finite field `F`
(built on Mathlib's `jacobiSum` and `gaussSum`). -/
theorem jacobiSum_mul_gaussSum_and_norm {χ₁ χ₂ : MulChar F ℂ}
    (h₁ : χ₁ ≠ 1) (h₂ : χ₂ ≠ 1) (h₁₂ : χ₁ * χ₂ ≠ 1)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    jacobiSum χ₁ χ₂ * gaussSum (χ₁ * χ₂) ψ = gaussSum χ₁ ψ * gaussSum χ₂ ψ ∧
      ‖jacobiSum χ₁ χ₂‖ = Real.sqrt (Fintype.card F) := by
  have hid : jacobiSum χ₁ χ₂ * gaussSum (χ₁ * χ₂) ψ = gaussSum χ₁ ψ * gaussSum χ₂ ψ := by
    rw [mul_comm]
    exact jacobiSum_mul_nontrivial h₁₂ ψ
  refine ⟨hid, ?_⟩
  have hn1 := ((gaussSum_norm_sq hψ χ₁).2 h₁).2
  have hn2 := ((gaussSum_norm_sq hψ χ₂).2 h₂).2
  have hn12 := ((gaussSum_norm_sq hψ (χ₁ * χ₂)).2 h₁₂).2
  have hnorm_eq := congrArg norm hid
  rw [norm_mul, norm_mul, hn1, hn2, hn12] at hnorm_eq
  have hpos : 0 < Real.sqrt (Fintype.card F) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  exact mul_right_cancel₀ hpos.ne' hnorm_eq

end GaussAndJacobi

end Cslib.NumberTheory
