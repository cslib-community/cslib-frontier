/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Range
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.RingTheory.Trace.Defs

import CslibFrontier.Foundations.NumberTheory.StepanovCharacterSum
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Weil Kloosterman bounds, Salié sums, diagonal hypersurfaces, and Carlitz–Uchiyama laws

This module develops a self-contained, zero-cohomology foundation for exponential sums over
arbitrary finite fields `F` (including characteristic `2`), combining Stepanov's Hasse-derivative
polynomial method over extension towers with Carlitz's finite-Euler-product `L`-functions and
pole-blowup amplification:

1. **Canonical trace character, Gauss & Jacobi sum norms, and Weil (1949) diagonal hypersurfaces:**
   Defines `traceAddChar`, builds directly atop Mathlib's `gaussSum` and `jacobiSum` to prove
   `gaussSum_norm_sq`, `gaussSum_quadraticChar_sq`, `jacobiSum_mul_gaussSum_and_norm`, and proves
   Weil's diagonal hypersurface point-count bound `abs_card_diagonal_hypersurface_sub_le` for both
   `b ≠ 0` and `b = 0`.
2. **Kloosterman moments, Salié (1931) closed form, and Weil's (1948) `2 √|F|` theorem:**
   Defines `kloostermanSum` and `salieSum`; proves exact 1st, 2nd, and 3rd moments
   (`kloostermanSum_moments`), Salié's twisted Kloosterman evaluation (`salieSum_eq_and_norm_le`),
   Frobenius eigenvalue factorization (`exists_kloosterman_frobenius_roots`), and Weil's bound
   `norm_kloostermanSum_le_two_mul_sqrt` across every finite field (including `CharP F 2`).
3. **Carlitz–Uchiyama (1957) `(deg f - 1) √|F|` bound, Artin–Schreier dichotomy, dual binary BCH
   weight sandwich, and modular inverses in short intervals:**
   Proves `norm_sum_addChar_eval_le`, `norm_sum_traceAddChar_eval_dichotomy`,
   `exists_noncanonical_addChar_artinSchreier_counterexample`,
   `carlitz_uchiyama_dual_bch_weight_sq_le`, and `abs_card_inv_mem_interval_sub_le`.

Cross-reference: `CslibFrontier.Foundations.NumberTheory.StepanovCharacterSum` develops Stepanov
bounds for multiplicative squarefree-product sums and Cauchy-kernel Artin–Schreier sums; this
module reuses its Hasse-derivative lemmas (`Polynomial.hasseDeriv_expand_char_pow` and
`Polynomial.hasseDeriv_pow_char_pow`) privately.

## References

* A. Weil, *On some exponential sums*, Proc. Nat. Acad. Sci. USA 34 (1948), 204–207.
* A. Weil, *Numbers of solutions of equations in finite fields*, Bull. Amer. Math. Soc. 55 (1949),
  497–508.
* H. Salié, *Über die Kloostermanschen Summen `S(u, v; q)`*, Math. Z. 34 (1931), 91–109.
* L. Carlitz and S. Uchiyama, *Bounds for exponential sums*, Duke Math. J. 24 (1957), 37–41.
* L. Carlitz, *Kloosterman sums and finite field extensions*, Acta Arith. 16 (1969), 179–194.
-/

public section

namespace Cslib.NumberTheory

open Finset Polynomial
open scoped BigOperators

universe u

/-! ### Part A. Canonical Trace Character, Gauss & Jacobi Sums, & Weil Diagonal Hypersurfaces -/

/-- Canonical additive trace character `x ↦ e_p(Tr_{F / ZMod p}(x))` on any finite `ZMod p`-field
`F`. -/
@[expose] noncomputable def traceAddChar (p : ℕ) [NeZero p] (F : Type u) [Field F]
    [Algebra (ZMod p) F] : AddChar F ℂ :=
  ZMod.stdAddChar.compAddMonoidHom (Algebra.trace (ZMod p) F).toAddMonoidHom

section PartAHelpers

private theorem ringChar_pos_of_finite_field (F : Type*) [Field F] [Finite F] :
    0 < ringChar F :=
  (CharP.char_is_prime F (ringChar F)).pos

private theorem addChar_norm_one {F : Type*} [Field F] [Finite F] (ψ : AddChar F ℂ) (x : F) :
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

private theorem addChar_star_apply {F : Type*} [Field F] [Finite F] (ψ : AddChar F ℂ) (x : F) :
    star (ψ x) = ψ (-x) :=
  AddChar.starComp_apply (ringChar_pos_of_finite_field F) x

private theorem mulChar_unit_norm_one {F : Type*} [Field F] [Finite F] (χ : MulChar F ℂ)
    (u : Fˣ) : ‖χ u‖ = 1 := by
  cases nonempty_fintype F
  have hq_gt1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hpos : 0 < Fintype.card F - 1 := by omega
  have hpow1 : (χ u) ^ (Fintype.card F - 1) = 1 := by
    rw [← map_pow, FiniteField.pow_card_sub_one_eq_one u.val u.ne_zero, map_one]
  have hnorm_pow : ‖χ u‖ ^ (Fintype.card F - 1) = 1 := by
    rw [← norm_pow, hpow1, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hpos.ne').mp hnorm_pow

private theorem sum_units_eq_sum_sub_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (g : F → ℂ) :
    (∑ u : Fˣ, g (u : F)) = (∑ x : F, g x) - g 0 := by
  have hsub : (univ.image fun u : Fˣ => (u : F)) = univ.erase (0 : F) := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_erase, ne_eq]
    exact ⟨fun ⟨u, hu⟩ => ⟨hu ▸ u.ne_zero, trivial⟩,
      fun ⟨hx, _⟩ => ⟨Units.mk0 x hx, rfl⟩⟩
  rw [← sum_image (f := g) (fun _ _ _ _ huv => Units.ext huv), hsub,
    sum_erase_eq_sub (mem_univ (0 : F))]

private theorem exists_trace_ne_zero (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Finite F]
    [Algebra (ZMod p) F] : ∃ x₀ : F, Algebra.trace (ZMod p) F x₀ ≠ 0 := by
  by_contra! hall
  exact Algebra.trace_ne_zero (ZMod p) F (LinearMap.ext hall)

private theorem card_eq_pow_finrank_and_pos (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Fintype F] [Algebra (ZMod p) F] :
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

private theorem traceAddChar_ne_one (p : ℕ) [Fact p.Prime] (F : Type u) [Field F] [Finite F]
    [Algebra (ZMod p) F] : traceAddChar p F ≠ 1 := by
  obtain ⟨x₀, hx₀⟩ := exists_trace_ne_zero p F
  intro h1
  have hx1 : traceAddChar p F x₀ = (1 : AddChar F ℂ) x₀ := DFunLike.congr_fun h1 x₀
  change ZMod.stdAddChar ((Algebra.trace (ZMod p) F) x₀) = 1 at hx1
  exact hx₀ (ZMod.injective_stdAddChar (hx1.trans ZMod.stdAddChar.map_zero_eq_one.symm))

private theorem exists_nontrivial_addChar (F : Type u) [Field F] [Finite F] :
    ∃ ψ : AddChar F ℂ, ψ ≠ 1 := by
  cases nonempty_fintype F
  let p := ringChar F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have : CharP F p := ringChar.charP F
  let instAlg : Algebra (ZMod p) F := ZMod.algebra F p
  exact ⟨traceAddChar p F, traceAddChar_ne_one p F⟩

private theorem sum_addChar_mul_left_eq_zero {F : Type*} [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {c : F} (hc : c ≠ 0) :
    (∑ x : F, ψ (c * x)) = 0 := by
  have h : (∑ x : F, ψ (c * x)) = ∑ x : F, (ψ.mulShift c) x := rfl
  rw [h]
  exact AddChar.sum_eq_zero_of_ne_one ((AddChar.IsPrimitive.of_ne_one hψ) hc)

private theorem sum_addChar_mul_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (w : F) :
    (∑ a : F, ψ (a * w)) = if w = 0 then (Fintype.card F : ℂ) else 0 := by
  have hsh : (∑ a : F, ψ (a * w)) = ∑ a : F, (ψ.mulShift w) a :=
    sum_congr rfl fun a _ => by rw [AddChar.mulShift_apply, mul_comm]
  rw [hsh]
  split_ifs with hw0
  · rw [hw0, AddChar.mulShift_zero, AddChar.sum_eq_card_of_eq_one rfl]
  · exact AddChar.sum_eq_zero_of_ne_one ((AddChar.IsPrimitive.of_ne_one hψ) hw0)

end PartAHelpers

/-- Exact Gauss sum evaluation for `χ = 1` (`-1`) and norm identity `G * star G = |F|`,
`‖G‖ = √|F|` for `χ ≠ 1` (built on Mathlib's `gaussSum`). -/
theorem gaussSum_norm_sq {F : Type u} [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (χ : MulChar F ℂ) :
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
    · left; change (quadraticChar F a : ℂ) = 0; simp [h]
    · right; left; change (quadraticChar F a : ℂ) = 1; simp [h]
    · right; right; change (quadraticChar F a : ℂ) = -1; simp [h]
  exact gaussSum_sq hχ₂_ne hχ₂_quad (AddChar.IsPrimitive.of_ne_one hψ)

/-- Exact Jacobi–Gauss identity and norm `‖J(χ₁, χ₂)‖ = √|F|` over every finite field `F`
(built on Mathlib's `jacobiSum` and `gaussSum`). -/
theorem jacobiSum_mul_gaussSum_and_norm {F : Type u} [Field F] [Fintype F]
    {χ₁ χ₂ : MulChar F ℂ} (h₁ : χ₁ ≠ 1) (h₂ : χ₂ ≠ 1) (h₁₂ : χ₁ * χ₂ ≠ 1)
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

section DiagonalHypersurfaceHelpers

private theorem exists_pow_char_gauss_expansion (F : Type u) [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {d : ℕ} (hd : 1 ≤ d) :
    let e := Nat.gcd d (Fintype.card F - 1)
    ∃ (S : Finset (MulChar F ℂ)),
      #S = e - 1 ∧
      (∀ χ ∈ S, χ ≠ 1) ∧
      ∀ {c : F}, c ≠ 0 →
        (∑ x : F, ψ (c * x ^ d)) = ∑ χ ∈ S, χ⁻¹ c * gaussSum χ ψ := by
  classical
  intro e
  let N := Nat.card Fˣ
  have hN_eq : N = Fintype.card F - 1 := by
    dsimp only [N]
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  have hN_pos : 0 < N := by
    have hq_gt1 : 1 < Fintype.card F := Fintype.one_lt_card
    omega
  have he_eq : e = Nat.gcd d N := by rw [hN_eq]
  have he_dvd_d : e ∣ d := Nat.gcd_dvd_left d (Fintype.card F - 1)
  have he_dvd_N : e ∣ N := he_eq ▸ Nat.gcd_dvd_right d N
  have he_pos : 0 < e := Nat.gcd_pos_of_pos_right d (hN_eq ▸ hN_pos)
  have : NeZero e := ⟨he_pos.ne'⟩
  have : NeZero N := ⟨hN_pos.ne'⟩
  let e_cyc : Multiplicative (ZMod N) ≃* Fˣ := zmodCyclicMulEquiv (inferInstance : IsCyclic Fˣ)
  let proj : ZMod N →+* ZMod e := ZMod.castHom he_dvd_N (ZMod e)
  let mkUnitHom (k : ZMod e) : Fˣ →* ℂˣ :=
    { toFun := fun u =>
        Units.mk0 (ZMod.stdAddChar (k * proj (Multiplicative.toAdd (e_cyc.symm u))))
          (by
            have hnorm : ‖ZMod.stdAddChar (k * proj (Multiplicative.toAdd (e_cyc.symm u)))‖ = 1 :=
              by rw [ZMod.stdAddChar_apply, Circle.norm_coe]
            intro h0
            rw [h0, norm_zero] at hnorm
            exact zero_ne_one hnorm)
      map_one' := by simp
      map_mul' := fun u v => by
        ext
        simp only [Units.val_mul, Units.val_mk0, map_mul, toAdd_mul, map_add, mul_add,
          ZMod.stdAddChar.map_add_eq_mul] }
  let χ_of (k : ZMod e) : MulChar F ℂ := MulChar.ofUnitHom (mkUnitHom k)
  have hχ_apply : ∀ (k : ZMod e) (u : Fˣ),
      χ_of k (u : F) = ZMod.stdAddChar (k * proj (Multiplicative.toAdd (e_cyc.symm u))) :=
    fun k u => MulChar.ofUnitHom_coe (mkUnitHom k) u
  have hχ_inj : Function.Injective χ_of := by
    intro k₁ k₂ hk
    have hu := congrArg (fun χ : MulChar F ℂ => χ (e_cyc (Multiplicative.ofAdd 1) : F)) hk
    simp only [hχ_apply, MulEquiv.symm_apply_apply, toAdd_ofAdd, map_one, mul_one] at hu
    exact ZMod.injective_stdAddChar hu
  have hχ_zero : χ_of 0 = 1 := by
    ext u
    rw [hχ_apply, zero_mul, ZMod.stdAddChar.map_zero_eq_one, MulChar.one_apply_coe]
  let S : Finset (MulChar F ℂ) := (univ.erase (0 : ZMod e)).image χ_of
  have hS_card : #S = e - 1 := by
    rw [card_image_of_injective _ hχ_inj, card_erase_of_mem (mem_univ (0 : ZMod e)),
      card_univ, ZMod.card]
  have hS_ne1 : ∀ χ ∈ S, χ ≠ 1 := by
    intro χ hχ h1
    obtain ⟨k, hk_mem, rfl⟩ := mem_image.mp hχ
    exact (mem_erase.mp hk_mem).1 (hχ_inj (h1.trans hχ_zero.symm))
  have hrange_iff : ∀ u : Fˣ,
      (∃ x : Fˣ, x ^ d = u) ↔ proj (Multiplicative.toAdd (e_cyc.symm u)) = 0 := by
    intro u
    constructor
    · rintro ⟨x, rfl⟩
      rw [map_pow, toAdd_pow, map_nsmul, nsmul_eq_mul]
      have hd0 : ((d : ℕ) : ZMod e) = 0 := (ZMod.natCast_eq_zero_iff d e).mpr he_dvd_d
      rw [hd0, zero_mul]
    · intro hz0
      let z : ZMod N := Multiplicative.toAdd (e_cyc.symm u)
      have hz_proj : ((z.val : ℕ) : ZMod e) = 0 := by
        rw [← map_natCast proj z.val, ZMod.natCast_zmod_val z]
        exact hz0
      obtain ⟨q_div, hq_div⟩ := (ZMod.natCast_eq_zero_iff z.val e).mp hz_proj
      have hbez : (e : ℤ) = (d : ℤ) * Nat.gcdA d N + (N : ℤ) * Nat.gcdB d N := by
        rw [he_eq]
        exact Nat.gcd_eq_gcd_ab d N
      let sZ : ZMod N := (Nat.gcdA d N : ZMod N) * (q_div : ZMod N)
      refine ⟨e_cyc (Multiplicative.ofAdd sZ), ?_⟩
      apply e_cyc.symm.injective
      apply Multiplicative.toAdd.injective
      rw [map_pow, MulEquiv.symm_apply_apply, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]
      have hbez_mod : (e : ZMod N) = (d : ZMod N) * (Nat.gcdA d N : ZMod N) := by
        have h := congrArg (Int.castRingHom (ZMod N)) hbez
        simp only [map_add, map_mul, Int.coe_castRingHom, Int.cast_natCast,
          CharP.cast_eq_zero (ZMod N) N, zero_mul, add_zero] at h
        exact h
      calc (d : ZMod N) * sZ
          = ((d : ZMod N) * (Nat.gcdA d N : ZMod N)) * (q_div : ZMod N) := by
              dsimp only [sZ]; ring
        _ = (e : ZMod N) * (q_div : ZMod N) := by rw [← hbez_mod]
        _ = ((e * q_div : ℕ) : ZMod N) := by push_cast; rfl
        _ = z := by rw [← hq_div, ZMod.natCast_zmod_val z]
  have hfiber_sum : ∀ u : Fˣ,
      ((#{x : Fˣ | x ^ d = u} : ℕ) : ℂ) = ∑ k : ZMod e, χ_of k (u : F) := by
    intro u
    have hchar_sum : (∑ k : ZMod e, χ_of k (u : F)) =
        if proj (Multiplicative.toAdd (e_cyc.symm u)) = 0 then (e : ℂ) else 0 := by
      simp_rw [hχ_apply]
      let w := proj (Multiplicative.toAdd (e_cyc.symm u))
      have hsh : (∑ k : ZMod e, ZMod.stdAddChar (k * w)) =
          ∑ k : ZMod e, (ZMod.stdAddChar.mulShift w) k :=
        sum_congr rfl fun k _ => by rw [AddChar.mulShift_apply, mul_comm]
      rw [hsh]
      split_ifs with hw0
      · have hw0' : w = 0 := hw0
        rw [hw0', AddChar.mulShift_zero, AddChar.sum_eq_card_of_eq_one rfl, ZMod.card]
      · exact AddChar.sum_eq_zero_of_ne_one ((ZMod.isPrimitive_stdAddChar e) hw0)
    rw [hchar_sum]
    split_ifs with hw0
    · obtain ⟨x₀, rfl⟩ := (hrange_iff u).mpr hw0
      have hker_card : Nat.card (powMonoidHom d : Fˣ →* Fˣ).ker = e := by
        rw [IsCyclic.card_powMonoidHom_ker (G := Fˣ) d, he_eq, Nat.gcd_comm]
      have hbij : #{x : Fˣ | x ^ d = x₀ ^ d} =
          Fintype.card (powMonoidHom d : Fˣ →* Fˣ).ker := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun x => ⟨x.val * x₀⁻¹, by
              change (x.val * x₀⁻¹) ^ d = 1
              rw [mul_pow, (mem_filter.mp x.property).2, inv_pow, mul_inv_cancel]⟩
            invFun := fun y => ⟨y.val * x₀, mem_filter.mpr ⟨mem_univ _, by
              have hy : y.val ^ d = 1 := y.property
              rw [mul_pow, hy, one_mul]⟩⟩
            left_inv := fun x => Subtype.ext (inv_mul_cancel_right x.val x₀)
            right_inv := fun y => Subtype.ext (mul_inv_cancel_right y.val x₀) }
      rw [hbij, ← Nat.card_eq_fintype_card, hker_card]
    · have hempty : ({x : Fˣ | x ^ d = u} : Finset Fˣ) = ∅ := by
        ext x
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        exact fun hxd => hw0 ((hrange_iff u).mp ⟨x, hxd⟩)
      rw [hempty, card_empty, Nat.cast_zero]
  refine ⟨S, hS_card, hS_ne1, fun {c} hc => ?_⟩
  have hd_ne : d ≠ 0 := by omega
  have hsplit0 : (∑ x : F, ψ (c * x ^ d)) = ψ (c * (0 : F) ^ d) + ∑ u : Fˣ, ψ (c * (u : F) ^ d) :=
    eq_add_of_sub_eq' (sum_units_eq_sum_sub_zero (fun x => ψ (c * x ^ d))).symm
  rw [hsplit0, zero_pow hd_ne, mul_zero, ψ.map_zero_eq_one]
  have hgroup : (∑ x : Fˣ, ψ (c * (x : F) ^ d)) =
      ∑ u : Fˣ, ((#{x : Fˣ | x ^ d = u} : ℕ) : ℂ) * ψ (c * (u : F)) := by
    have hpart := sum_fiberwise_of_maps_to (s := (univ : Finset Fˣ)) (t := (univ : Finset Fˣ))
      (g := fun x : Fˣ => x ^ d) (f := fun x : Fˣ => ψ (c * (x : F) ^ d))
      (fun _ _ => mem_univ _)
    rw [← hpart]
    refine sum_congr rfl fun u _ => ?_
    have hcongr : ∀ x ∈ ({x : Fˣ | x ^ d = u} : Finset Fˣ),
        ψ (c * (x : F) ^ d) = ψ (c * (u : F)) := by
      intro x hx
      have hxu : x ^ d = u := (mem_filter.mp hx).2
      rw [← Units.val_pow_eq_pow_val, hxu]
    rw [sum_congr rfl hcongr, sum_const, nsmul_eq_mul]
  rw [hgroup]
  simp_rw [hfiber_sum, sum_mul]
  rw [sum_comm, ← add_sum_erase univ _ (mem_univ (0 : ZMod e))]
  have hk0 : (1 : ℂ) + ∑ u : Fˣ, χ_of 0 (u : F) * ψ (c * (u : F)) = 0 := by
    rw [hχ_zero]
    have h1 : (∑ u : Fˣ, (1 : MulChar F ℂ) (u : F) * ψ (c * (u : F))) =
        ∑ u : Fˣ, ψ (c * (u : F)) :=
      sum_congr rfl fun u _ => by rw [MulChar.one_apply_coe, one_mul]
    rw [h1, sum_units_eq_sum_sub_zero (fun z => ψ (c * z)),
      sum_addChar_mul_left_eq_zero hψ hc,
      mul_zero, ψ.map_zero_eq_one, zero_sub, add_neg_cancel]
  have hassoc :
      (1 : ℂ) + ((∑ u : Fˣ, χ_of 0 (u : F) * ψ (c * (u : F))) +
        ∑ k ∈ univ.erase (0 : ZMod e), ∑ u : Fˣ, χ_of k (u : F) * ψ (c * (u : F))) =
      ((1 : ℂ) + ∑ u : Fˣ, χ_of 0 (u : F) * ψ (c * (u : F))) +
        ∑ k ∈ univ.erase (0 : ZMod e), ∑ u : Fˣ, χ_of k (u : F) * ψ (c * (u : F)) :=
    (add_assoc _ _ _).symm
  rw [hassoc, hk0, zero_add, sum_image (fun _ _ _ _ h => hχ_inj h)]
  refine sum_congr rfl fun k _ => ?_
  dsimp only [gaussSum]
  rw [mul_sum]
  have hsub_u := sum_units_eq_sum_sub_zero (fun x => (χ_of k)⁻¹ c * (χ_of k x * ψ x))
  rw [(χ_of k).map_zero, zero_mul, mul_zero, sub_zero] at hsub_u
  rw [← hsub_u]
  refine Fintype.sum_equiv (Equiv.mulLeft (Units.mk0 c hc)) _ _ fun u => ?_
  change χ_of k u * ψ (c * (u : F)) =
    (χ_of k)⁻¹ c * (χ_of k (c * (u : F)) * ψ (c * (u : F)))
  rw [map_mul (χ_of k)]
  have hinv_c : (χ_of k)⁻¹ c * χ_of k c = 1 := by
    rw [← MulChar.mul_apply, MulChar.inv_mul, MulChar.one_apply (IsUnit.mk0 c hc)]
  calc χ_of k u * ψ (c * (u : F))
      = 1 * χ_of k u * ψ (c * (u : F)) := by ring
    _ = ((χ_of k)⁻¹ c * χ_of k c) * χ_of k u * ψ (c * (u : F)) := by rw [hinv_c]
    _ = (χ_of k)⁻¹ c * (χ_of k c * χ_of k u * ψ (c * (u : F))) := by ring

end DiagonalHypersurfaceHelpers

/-- Weil's (1949) diagonal hypersurface point-count bound over every finite field `F` for both
`b ≠ 0` and `b = 0`. -/
theorem abs_card_diagonal_hypersurface_sub_le (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : 1 ≤ n) (a : Fin n → F) (ha : ∀ i, a i ≠ 0)
    (d : Fin n → ℕ) (hd : ∀ i, 1 ≤ d i) (b : F) :
    (b ≠ 0 →
      |(#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = b} : ℝ) -
          (Fintype.card F : ℝ) ^ (n - 1)| ≤
        (∏ i : Fin n, ((Nat.gcd (d i) (Fintype.card F - 1) - 1 : ℕ) : ℝ)) *
          (Fintype.card F : ℝ) ^ (((n : ℝ) - 1) / 2)) ∧
    (b = 0 → ∀ j : Fin n,
      |(#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = 0} : ℝ) -
          (Fintype.card F : ℝ) ^ (n - 1)| ≤
        ((Fintype.card F - 1 : ℕ) : ℝ) *
          (∏ i ∈ univ.erase j, ((Nat.gcd (d i) (Fintype.card F - 1) - 1 : ℕ) : ℝ)) *
          (Fintype.card F : ℝ) ^ (((n : ℝ) - 2) / 2)) := by
  classical
  obtain ⟨ψ, hψ⟩ := exists_nontrivial_addChar F
  let q := Fintype.card F
  have hq_pos : 0 < q := Fintype.card_pos
  have hq_real_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  choose S hS_card hS_ne1 hS_exp using
    fun i : Fin n => exists_pow_char_gauss_expansion F hψ (hd i)
  -- Orthogonality identity for `q * N - q ^ n` over `t : Fˣ`:
  have hortho : ∀ target : F,
      (q : ℂ) * ((#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = target} : ℕ) : ℂ) -
          (q : ℂ) ^ n =
        ∑ t : Fˣ, ψ (-target * (t : F)) *
          ∏ i : Fin n, ∑ x : F, ψ ((t : F) * a i * x ^ d i) := by
    intro target
    have htotal :
        (∑ t : F, ψ (-target * t) * ∏ i : Fin n, ∑ x : F, ψ (t * a i * x ^ d i)) =
          (q : ℂ) * ((#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = target} : ℕ) : ℂ) := by
      have hprod_expand : ∀ t : F,
          ψ (-target * t) * (∏ i : Fin n, ∑ x : F, ψ (t * a i * x ^ d i)) =
            ∑ x : Fin n → F, ψ (t * ((∑ i : Fin n, a i * x i ^ d i) - target)) := by
        intro t
        rw [Fintype.prod_sum, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        have hprod_psi : (∏ i : Fin n, ψ (t * a i * (x i) ^ d i)) =
            ψ (∑ i : Fin n, t * a i * (x i) ^ d i) := by
          have h := map_prod ψ.toMonoidHom
            (fun i : Fin n => Multiplicative.ofAdd (t * a i * (x i) ^ d i)) univ
          rw [← ofAdd_sum] at h
          exact h.symm
        rw [hprod_psi, ← ψ.map_add_eq_mul]
        congr 1
        rw [mul_sub]
        have htsum : t * ∑ i : Fin n, a i * (x i) ^ d i = ∑ i : Fin n, t * a i * (x i) ^ d i := by
          rw [mul_sum]
          exact sum_congr rfl fun i _ => by ring
        rw [htsum]
        ring
      simp_rw [hprod_expand]
      rw [sum_comm]
      have hinner : ∀ x : Fin n → F,
          (∑ t : F, ψ (t * ((∑ i : Fin n, a i * x i ^ d i) - target))) =
            if ∑ i : Fin n, a i * x i ^ d i = target then (q : ℂ) else 0 := by
        intro x
        rw [sum_addChar_mul_eq hψ]
        exact if_congr sub_eq_zero rfl rfl
      simp_rw [hinner]
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
    have ht0 : ψ (-target * 0) * (∏ _i : Fin n, ∑ _x : F, ψ (0 * a _i * _x ^ d _i)) =
        (q : ℂ) ^ n := by
      simp [q, ψ.map_zero_eq_one]
    have hsplit := sum_units_eq_sum_sub_zero
      (fun t : F => ψ (-target * t) * ∏ i : Fin n, ∑ x : F, ψ (t * a i * x ^ d i))
    rw [htotal, ht0] at hsplit
    exact hsplit.symm
  -- Rewrite the product over `i : Fin n` using `Fintype.piFinset S`:
  let TupSet : Finset (Fin n → MulChar F ℂ) := Fintype.piFinset S
  have hprod_S : ∀ t : Fˣ,
      (∏ i : Fin n, ∑ x : F, ψ ((t : F) * a i * x ^ d i)) =
        ∑ χv ∈ TupSet,
          (∏ i : Fin n, (χv i)⁻¹ (a i)) * ((∏ i : Fin n, (χv i)⁻¹) (t : F)) *
            ∏ i : Fin n, gaussSum (χv i) ψ := by
    intro t
    have hstep : ∀ i : Fin n,
        (∑ x : F, ψ ((t : F) * a i * x ^ d i)) =
          ∑ χ : ↥(S i), (χ.val)⁻¹ ((t : F) * a i) * gaussSum χ.val ψ := by
      intro i
      rw [hS_exp i (mul_ne_zero t.ne_zero (ha i)), ← sum_coe_sort (S i)]
    simp_rw [hstep]
    rw [Fintype.prod_sum]
    have hbij :
        (∑ χv : ∀ i : Fin n, ↥(S i),
            ∏ i : Fin n, ((χv i).val)⁻¹ ((t : F) * a i) * gaussSum (χv i).val ψ) =
          ∑ χv ∈ TupSet,
            ∏ i : Fin n, (χv i)⁻¹ ((t : F) * a i) * gaussSum (χv i) ψ := by
      refine sum_bij (fun χv _ i => (χv i).val) ?_ ?_ ?_ ?_
      · intro χv _; rw [Fintype.mem_piFinset]; exact fun i => (χv i).property
      · intro u₁ _ u₂ _ h
        funext i
        exact Subtype.ext (congrFun h i)
      · intro χv hχv
        exact ⟨fun i => ⟨χv i, Fintype.mem_piFinset.mp hχv i⟩, mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hbij]
    refine sum_congr rfl fun χv _ => ?_
    have h1 : (∏ i : Fin n, (χv i)⁻¹ ((t : F) * a i) * gaussSum (χv i) ψ) =
        (∏ i : Fin n, (χv i)⁻¹ (a i)) * (∏ i : Fin n, (χv i)⁻¹ (t : F)) *
          ∏ i : Fin n, gaussSum (χv i) ψ := by
      simp_rw [map_mul]
      rw [prod_mul_distrib, prod_mul_distrib]
      ring
    rw [h1]
    have hprod_eval : (∏ i : Fin n, (χv i)⁻¹ (t : F)) = (∏ i : Fin n, (χv i)⁻¹) (t : F) := by
      symm
      induction (univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp [MulChar.one_apply_coe]
      | insert k s hk ih =>
        rw [prod_insert hk, prod_insert hk, MulChar.mul_apply, ih]
    rw [hprod_eval]
  have hnorm_prod_G : ∀ χv ∈ TupSet,
      ‖∏ i : Fin n, gaussSum (χv i) ψ‖ = (Real.sqrt q) ^ n := by
    intro χv hχv
    rw [norm_prod]
    have hcongr : ∀ i ∈ (univ : Finset (Fin n)),
        ‖gaussSum (χv i) ψ‖ = Real.sqrt q := by
      intro i _
      have hmem : χv i ∈ S i := (Fintype.mem_piFinset.mp hχv) i
      exact ((gaussSum_norm_sq hψ (χv i)).2 (hS_ne1 i (χv i) hmem)).2
    rw [prod_congr rfl hcongr, prod_const, card_univ, Fintype.card_fin]
  have hnorm_coeff_a : ∀ χv ∈ TupSet, ‖∏ i : Fin n, (χv i)⁻¹ (a i)‖ = 1 := by
    intro χv _
    rw [norm_prod]
    have h1 : ∀ i ∈ (univ : Finset (Fin n)), ‖(χv i)⁻¹ (a i)‖ = 1 :=
      fun i _ => mulChar_unit_norm_one (χv i)⁻¹ (Units.mk0 (a i) (ha i))
    rw [prod_congr rfl h1, prod_const_one]
  have hlhs_eq : ∀ target : F,
      ‖(q : ℂ) * ((#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = target} : ℕ) : ℂ) -
          (q : ℂ) ^ n‖ =
        (q : ℝ) * |(#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = target} : ℝ) -
          (q : ℝ) ^ (n - 1)| := by
    intro target
    have hpow_n : (q : ℂ) ^ n = (q : ℂ) * (q : ℂ) ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    rw [hpow_n, ← mul_sub, norm_mul, Complex.norm_natCast]
    congr 1
    have hcast_eq :
        ((#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = target} : ℕ) : ℂ) - (q : ℂ) ^ (n - 1) =
          (((#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = target} : ℝ) -
            (q : ℝ) ^ (n - 1) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast_eq, Complex.norm_real, Real.norm_eq_abs]
  have hrhs_pow : ∀ k : ℕ, (Real.sqrt q) ^ k = (q : ℝ) * (q : ℝ) ^ (((k : ℝ) - 2) / 2) := by
    intro k
    calc (Real.sqrt q) ^ k
        = ((q : ℝ) ^ (1 / 2 : ℝ)) ^ (k : ℝ) := by
            rw [Real.sqrt_eq_rpow, Real.rpow_natCast]
      _ = (q : ℝ) ^ ((1 : ℝ) + ((k : ℝ) - 2) / 2) := by
            rw [← Real.rpow_mul hq_real_pos.le]
            congr 1
            ring
      _ = (q : ℝ) * (q : ℝ) ^ (((k : ℝ) - 2) / 2) := by
            rw [Real.rpow_add hq_real_pos, Real.rpow_one]
  constructor
  · intro hb
    have hsum_t_bound : ∀ χv ∈ TupSet,
        ‖∑ t : Fˣ, ψ (-b * (t : F)) * ((∏ i : Fin n, (χv i)⁻¹) (t : F))‖ ≤ Real.sqrt q := by
      intro χv _
      let χ_tot : MulChar F ℂ := ∏ i : Fin n, (χv i)⁻¹
      have hrew : (∑ t : Fˣ, ψ (-b * (t : F)) * χ_tot (t : F)) =
          gaussSum χ_tot (ψ.mulShift (-b)) := by
        dsimp only [gaussSum]
        have hu := sum_units_eq_sum_sub_zero (fun x => χ_tot x * (ψ.mulShift (-b)) x)
        rw [χ_tot.map_zero, zero_mul, sub_zero] at hu
        rw [← hu]
        exact sum_congr rfl fun t _ => by rw [AddChar.mulShift_apply, mul_comm]
      rw [hrew]
      have hψb : ψ.mulShift (-b) ≠ 1 :=
        (AddChar.IsPrimitive.of_ne_one hψ) (neg_ne_zero.mpr hb)
      by_cases hχ1 : χ_tot = 1
      · rw [(gaussSum_norm_sq hψb χ_tot).1 hχ1, norm_neg, norm_one]
        exact Real.one_le_sqrt.mpr (by exact_mod_cast hq_pos)
      · exact le_of_eq (((gaussSum_norm_sq hψb χ_tot).2 hχ1).2)
    have hmain_norm :
        ‖(q : ℂ) * ((#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = b} : ℕ) : ℂ) -
            (q : ℂ) ^ n‖ ≤
          (#TupSet : ℝ) * (Real.sqrt q) ^ (n + 1) := by
      rw [hortho b]
      simp_rw [hprod_S, mul_sum]
      rw [sum_comm]
      calc ‖∑ χv ∈ TupSet, ∑ t : Fˣ,
              ψ (-b * (t : F)) * ((∏ i, (χv i)⁻¹ (a i)) * ((∏ i, (χv i)⁻¹) (t : F)) *
                ∏ i, gaussSum (χv i) ψ)‖
          ≤ ∑ χv ∈ TupSet, ‖∑ t : Fˣ,
              ψ (-b * (t : F)) * ((∏ i, (χv i)⁻¹ (a i)) * ((∏ i, (χv i)⁻¹) (t : F)) *
                ∏ i, gaussSum (χv i) ψ)‖ := norm_sum_le _ _
        _ ≤ ∑ _χv ∈ TupSet, (Real.sqrt q) ^ (n + 1) := by
            refine sum_le_sum fun χv hχv => ?_
            have hpull :
                (∑ t : Fˣ, ψ (-b * (t : F)) *
                    ((∏ i, (χv i)⁻¹ (a i)) * ((∏ i, (χv i)⁻¹) (t : F)) *
                      ∏ i, gaussSum (χv i) ψ)) =
                  ((∏ i, (χv i)⁻¹ (a i)) * ∏ i, gaussSum (χv i) ψ) *
                    ∑ t : Fˣ, ψ (-b * (t : F)) * ((∏ i, (χv i)⁻¹) (t : F)) := by
              rw [mul_sum]
              exact sum_congr rfl fun t _ => by ring
            rw [hpull, norm_mul, norm_mul, hnorm_coeff_a χv hχv, one_mul,
              hnorm_prod_G χv hχv, pow_succ]
            exact mul_le_mul_of_nonneg_left (hsum_t_bound χv hχv) (by positivity)
        _ = (#TupSet : ℝ) * (Real.sqrt q) ^ (n + 1) := by
            rw [sum_const, nsmul_eq_mul]
    have hcard_Tup : (#TupSet : ℝ) =
        ∏ i : Fin n, ((Nat.gcd (d i) (q - 1) - 1 : ℕ) : ℝ) := by
      simp only [TupSet, Fintype.card_piFinset, Nat.cast_prod, hS_card]
      rfl
    have hrhs_pow1 : (Real.sqrt q) ^ (n + 1) = (q : ℝ) * (q : ℝ) ^ (((n : ℝ) - 1) / 2) := by
      simpa only [Nat.cast_add, Nat.cast_one, add_sub_assoc, show (1 : ℝ) - 2 = -1 by norm_num,
        ← sub_eq_add_neg] using hrhs_pow (n + 1)
    rw [hlhs_eq b, hcard_Tup, hrhs_pow1] at hmain_norm
    exact le_of_mul_le_mul_left (by rw [mul_left_comm] at hmain_norm; exact hmain_norm) hq_real_pos
  · intro hb0 j
    subst hb0
    -- When `b = 0`, `∑ t : Fˣ, (∏ i, (χv i)⁻¹) t` vanishes unless `∏ i, (χv i)⁻¹ = 1`,
    -- which uniquely determines `χv j` from `(χv i)_{i ≠ j}`!
    let GoodTup := TupSet.filter fun χv => (∏ i : Fin n, (χv i)⁻¹) = 1
    have hsum_t_zero : ∀ χv ∈ TupSet,
        (∑ t : Fˣ, ψ (-(0 : F) * (t : F)) * ((∏ i : Fin n, (χv i)⁻¹) (t : F))) =
          if (∏ i : Fin n, (χv i)⁻¹) = 1 then ((q - 1 : ℕ) : ℂ) else 0 := by
      intro χv _
      simp only [neg_zero, zero_mul, ψ.map_zero_eq_one, one_mul]
      split_ifs with h1
      · rw [h1]
        simp only [MulChar.one_apply_coe, sum_const, card_univ, nsmul_eq_mul, mul_one,
          Fintype.card_units]
        rfl
      · let χ_tot : MulChar F ℂ := ∏ i : Fin n, (χv i)⁻¹
        change (∑ t : Fˣ, χ_tot (t : F)) = 0
        rw [sum_units_eq_sum_sub_zero χ_tot, MulChar.sum_eq_zero_of_ne_one h1,
          χ_tot.map_zero, sub_zero]
    -- Map `GoodTup` injectively into `Fintype.piFinset (fun i : univ.erase j => S i.val)`!
    have hgood_card : #GoodTup ≤ ∏ i ∈ univ.erase j, (Nat.gcd (d i) (q - 1) - 1) := by
      have hinj : Set.InjOn (fun (χv : ∀ i : Fin n, MulChar F ℂ) (i : Fin n) =>
          if i = j then 1 else χv i) ↑GoodTup := by
        intro χ₁ h₁ χ₂ h₂ heq
        have hp₁ : (∏ i : Fin n, (χ₁ i)⁻¹) = 1 := (mem_filter.mp h₁).2
        have hp₂ : (∏ i : Fin n, (χ₂ i)⁻¹) = 1 := (mem_filter.mp h₂).2
        have hrest_eq : ∀ i ∈ univ.erase j, χ₁ i = χ₂ i := by
          intro i hi
          have hij : i ≠ j := (mem_erase.mp hi).1
          have h := congrFun heq i
          simpa only [hij, ↓reduceIte] using h
        funext i
        by_cases hij : i = j
        · subst hij
          rw [← mul_prod_erase univ (fun k => (χ₁ k)⁻¹) (mem_univ i)] at hp₁
          rw [← mul_prod_erase univ (fun k => (χ₂ k)⁻¹) (mem_univ i)] at hp₂
          have hpr_eq : (∏ k ∈ univ.erase i, (χ₁ k)⁻¹) = ∏ k ∈ univ.erase i, (χ₂ k)⁻¹ :=
            prod_congr rfl fun k hk => by rw [hrest_eq k hk]
          rw [hpr_eq] at hp₁
          have hinv_eq : (χ₁ i)⁻¹ = (χ₂ i)⁻¹ := mul_right_cancel (hp₁.trans hp₂.symm)
          exact inv_injective hinv_eq
        · exact hrest_eq i (mem_erase.mpr ⟨hij, mem_univ i⟩)
      have hmaps : ∀ χv ∈ GoodTup,
          (fun (i : Fin n) => if i = j then (1 : MulChar F ℂ) else χv i) ∈
            Fintype.piFinset (fun i : Fin n => if i = j then ({1} : Finset (MulChar F ℂ)) else S i)
            := by
        intro χv hχv
        rw [Fintype.mem_piFinset]
        intro i
        split_ifs with hij
        · exact mem_singleton_self 1
        · exact (Fintype.mem_piFinset.mp (mem_filter.mp hχv).1) i
      let updFn : (Fin n → MulChar F ℂ) → (Fin n → MulChar F ℂ) :=
        fun χv i => if i = j then (1 : MulChar F ℂ) else χv i
      have himg_sub : GoodTup.image updFn ⊆
          Fintype.piFinset (fun i : Fin n =>
            if i = j then ({1} : Finset (MulChar F ℂ)) else S i) :=
        image_subset_iff.mpr hmaps
      have hle : #GoodTup ≤ #(Fintype.piFinset fun i : Fin n =>
          if i = j then ({1} : Finset (MulChar F ℂ)) else S i) := by
        rw [← card_image_of_injOn hinj]
        exact card_le_card himg_sub
      rw [Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ j)] at hle
      simp only [↓reduceIte, card_singleton, one_mul] at hle
      refine hle.trans (le_of_eq ?_)
      refine prod_congr rfl fun i hi => ?_
      have hij : i ≠ j := (mem_erase.mp hi).1
      rw [ite_eq_right hij, hS_card i]
    have hmain_norm :
        ‖(q : ℂ) * ((#{x : Fin n → F | ∑ i : Fin n, a i * x i ^ d i = 0} : ℕ) : ℂ) -
            (q : ℂ) ^ n‖ ≤
          ((q - 1 : ℕ) : ℝ) *
            (∏ i ∈ univ.erase j, ((Nat.gcd (d i) (q - 1) - 1 : ℕ) : ℝ)) *
            (Real.sqrt q) ^ n := by
      rw [hortho 0]
      simp_rw [hprod_S, mul_sum]
      rw [sum_comm]
      have hfilter_eq :
          (∑ χv ∈ TupSet, ∑ t : Fˣ,
              ψ (-(0 : F) * (t : F)) * ((∏ i, (χv i)⁻¹ (a i)) * ((∏ i, (χv i)⁻¹) (t : F)) *
                ∏ i, gaussSum (χv i) ψ)) =
            ∑ χv ∈ GoodTup,
              ((q - 1 : ℕ) : ℂ) * (∏ i, (χv i)⁻¹ (a i)) * ∏ i, gaussSum (χv i) ψ := by
        have hcongr : ∀ χv ∈ TupSet,
            (∑ t : Fˣ, ψ (-(0 : F) * (t : F)) *
                ((∏ i, (χv i)⁻¹ (a i)) * ((∏ i, (χv i)⁻¹) (t : F)) *
                  ∏ i, gaussSum (χv i) ψ)) =
              if (∏ i : Fin n, (χv i)⁻¹) = 1 then
                ((q - 1 : ℕ) : ℂ) * (∏ i, (χv i)⁻¹ (a i)) * ∏ i, gaussSum (χv i) ψ
              else 0 := by
          intro χv hχv
          have hp :
              (∑ t : Fˣ, ψ (-(0 : F) * (t : F)) *
                  ((∏ i, (χv i)⁻¹ (a i)) * ((∏ i, (χv i)⁻¹) (t : F)) *
                    ∏ i, gaussSum (χv i) ψ)) =
                ((∏ i, (χv i)⁻¹ (a i)) * ∏ i, gaussSum (χv i) ψ) *
                  ∑ t : Fˣ, ψ (-(0 : F) * (t : F)) * ((∏ i, (χv i)⁻¹) (t : F)) := by
            rw [mul_sum]
            exact sum_congr rfl fun t _ => by ring
          rw [hp, hsum_t_zero χv hχv]
          split_ifs <;> ring
        rw [sum_congr rfl hcongr, sum_ite, sum_const_zero, add_zero]
      rw [hfilter_eq]
      calc ‖∑ χv ∈ GoodTup,
              ((q - 1 : ℕ) : ℂ) * (∏ i, (χv i)⁻¹ (a i)) * ∏ i, gaussSum (χv i) ψ‖
          ≤ ∑ χv ∈ GoodTup,
              ‖((q - 1 : ℕ) : ℂ) * (∏ i, (χv i)⁻¹ (a i)) * ∏ i, gaussSum (χv i) ψ‖ :=
            norm_sum_le _ _
        _ = (#GoodTup : ℝ) * (((q - 1 : ℕ) : ℝ) * (Real.sqrt q) ^ n) := by
            have hterm : ∀ χv ∈ GoodTup,
                ‖((q - 1 : ℕ) : ℂ) * (∏ i, (χv i)⁻¹ (a i)) * ∏ i, gaussSum (χv i) ψ‖ =
                  ((q - 1 : ℕ) : ℝ) * (Real.sqrt q) ^ n := by
              intro χv hχv
              have hmem : χv ∈ TupSet := (mem_filter.mp hχv).1
              rw [norm_mul, norm_mul, Complex.norm_natCast, hnorm_coeff_a χv hmem, mul_one,
                hnorm_prod_G χv hmem]
            rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
        _ ≤ ((q - 1 : ℕ) : ℝ) *
              (∏ i ∈ univ.erase j, ((Nat.gcd (d i) (q - 1) - 1 : ℕ) : ℝ)) *
              (Real.sqrt q) ^ n := by
            have hcast_le : (#GoodTup : ℝ) ≤
                ∏ i ∈ univ.erase j, ((Nat.gcd (d i) (q - 1) - 1 : ℕ) : ℝ) := by
              exact_mod_cast hgood_card
            have hnn : (0 : ℝ) ≤ ((q - 1 : ℕ) : ℝ) * (Real.sqrt q) ^ n := by positivity
            calc (#GoodTup : ℝ) * (((q - 1 : ℕ) : ℝ) * (Real.sqrt q) ^ n)
                ≤ (∏ i ∈ univ.erase j, ((Nat.gcd (d i) (q - 1) - 1 : ℕ) : ℝ)) *
                    (((q - 1 : ℕ) : ℝ) * (Real.sqrt q) ^ n) :=
                  mul_le_mul_of_nonneg_right hcast_le hnn
              _ = _ := by ring
    rw [hlhs_eq 0, hrhs_pow n] at hmain_norm
    exact le_of_mul_le_mul_left (by rw [mul_left_comm] at hmain_norm; exact hmain_norm) hq_real_pos

/-! ### Part B. Kloosterman Moments, Exact Salié (1931) Identity, & Weil's `2 √q` Theorem -/

/-- Kloosterman sum `K(a, b; ψ) = ∑ x : Fˣ, ψ (a * x + b * x⁻¹)` over any finite field `F`. -/
@[expose] noncomputable def kloostermanSum {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (ψ : AddChar F ℂ) (a b : F) : ℂ :=
  ∑ x : Fˣ, ψ (a * (x : F) + b * ((x⁻¹ : Fˣ) : F))

/-- Salié twisted Kloosterman sum `S(a, b; ψ) = ∑ x : Fˣ, χ₂(x) * ψ(a * x + b * x⁻¹)`. -/
@[expose] noncomputable def salieSum {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (ψ : AddChar F ℂ) (a b : F) : ℂ :=
  ∑ x : Fˣ, (quadraticChar F (x : F) : ℂ) * ψ (a * (x : F) + b * ((x⁻¹ : Fˣ) : F))

private theorem kloostermanSum_comm {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (ψ : AddChar F ℂ) (a b : F) :
    kloostermanSum ψ a b = kloostermanSum ψ b a := by
  dsimp only [kloostermanSum]
  refine Fintype.sum_equiv (Equiv.inv Fˣ) _ _ fun x => ?_
  simp only [Equiv.inv_apply, inv_inv]
  rw [add_comm]

private theorem kloostermanSum_one_eq_sum_ite {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (ψ : AddChar F ℂ) (a : F) :
    (∑ x : F, if x = 0 then (0 : ℂ) else ψ (x + a * x⁻¹)) = kloostermanSum ψ 1 a := by
  dsimp only [kloostermanSum]
  have hu := sum_units_eq_sum_sub_zero (fun x : F => if x = 0 then (0 : ℂ) else ψ (x + a * x⁻¹))
  simp only [↓reduceIte, sub_zero] at hu
  rw [← hu]
  refine sum_congr rfl fun u _ => ?_
  rw [ite_eq_right u.ne_zero, one_mul, Units.val_inv_eq_inv_val]

/-- Symmetry, reality, and exact 1st, 2nd, and Salié (1931) 3rd moments of Kloosterman sums over
every finite field `F` (including characteristics `2` and `3`). -/
theorem kloostermanSum_moments (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {b : F} (hb : b ≠ 0) :
    (∀ a : F, kloostermanSum ψ a b = kloostermanSum ψ b a ∧ (kloostermanSum ψ a b).im = 0) ∧
      kloostermanSum ψ 0 b = -1 ∧
      (∑ a : F, kloostermanSum ψ a b) = 0 ∧
      (∑ a : F, ‖kloostermanSum ψ a b‖ ^ 2) = (Fintype.card F : ℝ) ^ 2 - Fintype.card F ∧
      (∑ a : F, kloostermanSum ψ a b ^ 3) =
        (Fintype.card F : ℂ) ^ 2 * ((#{t : F | t ^ 2 + t + 1 = 0} : ℂ) - 1) +
          2 * (Fintype.card F : ℂ) := by
  let q := Fintype.card F
  have hsymm_real : ∀ a : F,
      kloostermanSum ψ a b = kloostermanSum ψ b a ∧ (kloostermanSum ψ a b).im = 0 := by
    intro a
    refine ⟨kloostermanSum_comm ψ a b, ?_⟩
    have hstar : star (kloostermanSum ψ a b) = kloostermanSum ψ a b := by
      dsimp only [kloostermanSum]
      rw [star_sum]
      let negEquiv : Fˣ ≃ Fˣ :=
        { toFun := fun x => -x
          invFun := fun x => -x
          left_inv := neg_neg
          right_inv := neg_neg }
      refine Fintype.sum_equiv negEquiv _ _ fun x => ?_
      change star (ψ (a * (x : F) + b * ((x⁻¹ : Fˣ) : F))) =
        ψ (a * ((-x : Fˣ) : F) + b * (((-x)⁻¹ : Fˣ) : F))
      rw [addChar_star_apply]
      congr 1
      have hneg_inv : (((-x)⁻¹ : Fˣ) : F) = -((x⁻¹ : Fˣ) : F) := by
        rw [Units.val_inv_eq_inv_val, Units.val_neg, inv_neg, Units.val_inv_eq_inv_val]
      rw [Units.val_neg, hneg_inv]
      ring
    exact Complex.conj_eq_iff_im.mp hstar
  have hk0 : kloostermanSum ψ 0 b = -1 := by
    dsimp only [kloostermanSum]
    simp only [zero_mul, zero_add]
    have hinv_sum : (∑ x : Fˣ, ψ (b * ((x⁻¹ : Fˣ) : F))) = ∑ y : Fˣ, ψ (b * (y : F)) :=
      Fintype.sum_equiv (Equiv.inv Fˣ) _ _ fun _ => rfl
    rw [hinv_sum, sum_units_eq_sum_sub_zero (fun y => ψ (b * y)),
      sum_addChar_mul_left_eq_zero hψ hb,
      mul_zero, ψ.map_zero_eq_one, zero_sub]
  have hm1 : (∑ a : F, kloostermanSum ψ a b) = 0 := by
    dsimp only [kloostermanSum]
    rw [sum_comm]
    refine sum_eq_zero fun x _ => ?_
    simp_rw [ψ.map_add_eq_mul, ← sum_mul]
    rw [sum_addChar_mul_eq hψ (x : F), ite_eq_right x.ne_zero, zero_mul]
  have hm2 : (∑ a : F, ‖kloostermanSum ψ a b‖ ^ 2) = (q : ℝ) ^ 2 - (q : ℝ) := by
    have hC : (∑ a : F, ((‖kloostermanSum ψ a b‖ ^ 2 : ℝ) : ℂ)) =
        (q : ℂ) ^ 2 - (q : ℂ) := by
      have hterm : ∀ a : F,
          ((‖kloostermanSum ψ a b‖ ^ 2 : ℝ) : ℂ) =
            kloostermanSum ψ a b * star (kloostermanSum ψ a b) := by
        intro a
        change _ = kloostermanSum ψ a b * (starRingEnd ℂ) (kloostermanSum ψ a b)
        rw [Complex.mul_conj', Complex.ofReal_pow]
      simp_rw [hterm]
      dsimp only [kloostermanSum]
      simp_rw [star_sum, sum_mul, mul_sum]
      rw [sum_comm]
      have hswap2 :
          (∑ x : Fˣ, ∑ a : F, ∑ y : Fˣ,
              ψ (a * (x : F) + b * ((x⁻¹ : Fˣ) : F)) *
                star (ψ (a * (y : F) + b * ((y⁻¹ : Fˣ) : F)))) =
            ∑ x : Fˣ, ∑ y : Fˣ,
              ψ (b * (((x⁻¹ : Fˣ) : F) - ((y⁻¹ : Fˣ) : F))) *
                ∑ a : F, ψ (a * ((x : F) - (y : F))) := by
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [addChar_star_apply, ← ψ.map_add_eq_mul, ← ψ.map_add_eq_mul]
        congr 1
        ring
      rw [hswap2]
      simp_rw [sum_addChar_mul_eq hψ, sub_eq_zero, Units.ext_iff.symm]
      have hdiag : ∀ x : Fˣ,
          (∑ y : Fˣ, ψ (b * (((x⁻¹ : Fˣ) : F) - ((y⁻¹ : Fˣ) : F))) *
              if x = y then (q : ℂ) else 0) = (q : ℂ) := by
        intro x
        rw [sum_eq_single x]
        · simp [ψ.map_zero_eq_one]
        · intro y _ hyx; rw [ite_eq_right hyx.symm, mul_zero]
        · intro hnot; exact absurd (mem_univ x) hnot
      have hdiag' : ∀ x : Fˣ,
          (∑ y : Fˣ, ψ (b * (((x⁻¹ : Fˣ) : F) - ((y⁻¹ : Fˣ) : F))) *
              if x = y then (Fintype.card F : ℂ) else 0) = (q : ℂ) := hdiag
      simp_rw [hdiag']
      rw [sum_const, card_univ, Fintype.card_units, nsmul_eq_mul]
      have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
      dsimp only [q]
      push_cast [hq1]
      ring
    rw [← Complex.ofReal_sum] at hC
    have hcast_rhs : (q : ℂ) ^ 2 - (q : ℂ) = (((q : ℝ) ^ 2 - (q : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    exact Complex.ofReal_injective (hC.trans hcast_rhs)
  have hm3 : (∑ a : F, kloostermanSum ψ a b ^ 3) =
      (q : ℂ) ^ 2 * ((#{t : F | t ^ 2 + t + 1 = 0} : ℂ) - 1) + 2 * (q : ℂ) := by
    have hexp3 : ∀ a : F, kloostermanSum ψ a b ^ 3 =
        ∑ x : Fˣ, ∑ y : Fˣ, ∑ z : Fˣ,
          ψ (b * (((x⁻¹ : Fˣ) : F) + ((y⁻¹ : Fˣ) : F) + ((z⁻¹ : Fˣ) : F))) *
            ψ (a * ((x : F) + (y : F) + (z : F))) := by
      intro a
      rw [pow_three]
      dsimp only [kloostermanSum]
      simp_rw [sum_mul, mul_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
      rw [← ψ.map_add_eq_mul, ← ψ.map_add_eq_mul, ← ψ.map_add_eq_mul]
      congr 1
      ring
    simp_rw [hexp3]
    rw [sum_comm]
    have hpull_a :
        (∑ x : Fˣ, ∑ a : F, ∑ y : Fˣ, ∑ z : Fˣ,
            ψ (b * (((x⁻¹ : Fˣ) : F) + ((y⁻¹ : Fˣ) : F) + ((z⁻¹ : Fˣ) : F))) *
              ψ (a * ((x : F) + (y : F) + (z : F)))) =
          ∑ x : Fˣ, ∑ y : Fˣ, ∑ z : Fˣ,
            ψ (b * (((x⁻¹ : Fˣ) : F) + ((y⁻¹ : Fˣ) : F) + ((z⁻¹ : Fˣ) : F))) *
              ∑ a : F, ψ (a * ((x : F) + (y : F) + (z : F))) := by
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun z _ => (mul_sum univ _ _).symm
    rw [hpull_a]
    simp_rw [sum_addChar_mul_eq hψ]
    -- Collapse `z : Fˣ` sum: nonzero iff `(x : F) + (y : F) ≠ 0`, at `z = -(x + y)`.
    have hcollapse_z : ∀ x y : Fˣ,
        (∑ z : Fˣ, ψ (b * (((x⁻¹ : Fˣ) : F) + ((y⁻¹ : Fˣ) : F) + ((z⁻¹ : Fˣ) : F))) *
            if (x : F) + (y : F) + (z : F) = 0 then (q : ℂ) else 0) =
          if (x : F) + (y : F) ≠ 0 then
            (q : ℂ) * ψ (b * (((x⁻¹ : Fˣ) : F) + ((y⁻¹ : Fˣ) : F) - ((x : F) + (y : F))⁻¹))
          else 0 := by
      intro x y
      split_ifs with hxy
      · let z₀ : Fˣ := Units.mk0 (-((x : F) + (y : F))) (neg_ne_zero.mpr hxy)
        rw [sum_eq_single z₀]
        · have hz0_eq : (x : F) + (y : F) + (z₀ : F) = 0 := by simp [z₀]
          have hz0_inv : ((z₀⁻¹ : Fˣ) : F) = -((x : F) + (y : F))⁻¹ := by
            rw [Units.val_inv_eq_inv_val]
            change (-((x : F) + (y : F)))⁻¹ = -((x : F) + (y : F))⁻¹
            exact neg_inv.symm
          rw [ite_eq_left hz0_eq, hz0_inv, mul_comm, ← sub_eq_add_neg]
        · intro z _ hzne
          have hsum_ne : (x : F) + (y : F) + (z : F) ≠ 0 := by
            intro h0
            apply hzne
            ext
            simp only [z₀, Units.val_mk0]
            exact eq_neg_of_add_eq_zero_right h0
          rw [ite_eq_right hsum_ne, mul_zero]
        · intro hnot; exact absurd (mem_univ z₀) hnot
      · push Not at hxy
        refine sum_eq_zero fun z _ => ?_
        have hne : (x : F) + (y : F) + (z : F) ≠ 0 := by rw [hxy, zero_add]; exact z.ne_zero
        rw [ite_eq_right hne, mul_zero]
    rw [sum_congr rfl fun x _ => sum_congr rfl fun y _ => hcollapse_z x y]
    -- Reindex `y : Fˣ` by `y = x * u` (`u : Fˣ`), then swap `x` and `u`:
    have hreindex_y : ∀ x : Fˣ,
        (∑ y : Fˣ, if (x : F) + (y : F) ≠ 0 then
            (q : ℂ) * ψ (b * (((x⁻¹ : Fˣ) : F) + ((y⁻¹ : Fˣ) : F) - ((x : F) + (y : F))⁻¹))
          else 0) =
          ∑ u : Fˣ, if (1 : F) + (u : F) ≠ 0 then
            (q : ℂ) * ψ (b * ((x⁻¹ : Fˣ) : F) *
              (((u : F) ^ 2 + (u : F) + 1) * ((u : F) * (1 + (u : F)))⁻¹))
          else 0 := by
      intro x
      refine (Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun u => ?_).symm
      symm
      change (if (x : F) + ↑(x * u) ≠ 0 then
          (q : ℂ) * ψ (b * (((x⁻¹ : Fˣ) : F) + (((x * u)⁻¹ : Fˣ) : F) -
            ((x : F) + ↑(x * u))⁻¹)) else 0) = _
      rw [Units.val_mul]
      have hcond : ((x : F) + (x : F) * (u : F) ≠ 0) ↔ ((1 : F) + (u : F) ≠ 0) := by
        have hfac : (x : F) + (x : F) * (u : F) = (x : F) * (1 + (u : F)) := by ring
        rw [hfac, mul_ne_zero_iff]
        exact ⟨fun h => h.2, fun h => ⟨x.ne_zero, h⟩⟩
      by_cases hu1 : (1 : F) + (u : F) ≠ 0
      · have hx1 : (x : F) + (x : F) * (u : F) ≠ 0 := hcond.mpr hu1
        rw [ite_eq_left hx1, ite_eq_left hu1]
        congr 2
        have hx_ne : (x : F) ≠ 0 := x.ne_zero
        have hu_ne : (u : F) ≠ 0 := u.ne_zero
        simp only [Units.val_mul, Units.val_inv_eq_inv_val]
        field_simp [hx_ne, hu_ne, hu1, hx1]
        ring
      · have hx1 : ¬ ((x : F) + (x : F) * (u : F) ≠ 0) := fun h => hu1 (hcond.mp h)
        rw [ite_eq_right hx1, ite_eq_right hu1]
    simp_rw [hreindex_y]
    rw [sum_comm]
    -- Evaluate inner sum over `x : Fˣ` for each `u : Fˣ`:
    let S_good : Finset Fˣ := univ.filter fun u : Fˣ => (1 : F) + (u : F) ≠ 0
    have hsum_u :
        (∑ u : Fˣ, ∑ x : Fˣ,
            if (1 : F) + (u : F) ≠ 0 then
              (q : ℂ) * ψ (b * ((x⁻¹ : Fˣ) : F) *
                (((u : F) ^ 2 + (u : F) + 1) * ((u : F) * (1 + (u : F)))⁻¹))
            else 0) =
          ∑ u ∈ S_good, (q : ℂ) *
            if (u : F) ^ 2 + (u : F) + 1 = 0 then ((q - 1 : ℕ) : ℂ) else -1 := by
      rw [← sum_filter_add_sum_filter_not univ (fun u : Fˣ => (1 : F) + (u : F) ≠ 0)]
      have hbad :
          (∑ u ∈ univ.filter (fun u : Fˣ => ¬ ((1 : F) + (u : F) ≠ 0)),
              ∑ x : Fˣ, if (1 : F) + (u : F) ≠ 0 then
                (q : ℂ) * ψ (b * ((x⁻¹ : Fˣ) : F) *
                  (((u : F) ^ 2 + (u : F) + 1) * ((u : F) * (1 + (u : F)))⁻¹))
              else 0) = 0 := by
        refine sum_eq_zero fun u hu => sum_eq_zero fun x _ => ?_
        have hnot : ¬ ((1 : F) + (u : F) ≠ 0) := (mem_filter.mp hu).2
        simp only [hnot, ↓reduceIte]
      rw [hbad, add_zero]
      refine sum_congr rfl fun u hu => ?_
      have hu1 : (1 : F) + (u : F) ≠ 0 := (mem_filter.mp hu).2
      simp_rw [ite_eq_left hu1]
      rw [← mul_sum]
      congr 1
      let w : F := b * (((u : F) ^ 2 + (u : F) + 1) * ((u : F) * (1 + (u : F)))⁻¹)
      have hinv_x :
          (∑ x : Fˣ, ψ (b * ((x⁻¹ : Fˣ) : F) *
              (((u : F) ^ 2 + (u : F) + 1) * ((u : F) * (1 + (u : F)))⁻¹))) =
            ∑ y : Fˣ, ψ (w * (y : F)) := by
        refine Fintype.sum_equiv (Equiv.inv Fˣ) _ _ fun y => ?_
        simp only [Equiv.inv_apply, w]
        congr 1
        ring
      rw [hinv_x]
      by_cases hquad : (u : F) ^ 2 + (u : F) + 1 = 0
      · have hw0 : w = 0 := by dsimp only [w]; rw [hquad, zero_mul, mul_zero]
        rw [ite_eq_left hquad]
        have hsum_w0 : (∑ y : Fˣ, ψ (w * (y : F))) = ((Fintype.card F - 1 : ℕ) : ℂ) := by
          simp_rw [hw0, zero_mul, ψ.map_zero_eq_one]
          rw [sum_const, card_univ, Fintype.card_units, nsmul_eq_mul, mul_one]
        exact hsum_w0
      · have hw_ne : w ≠ 0 :=
          mul_ne_zero hb (mul_ne_zero hquad (inv_ne_zero (mul_ne_zero u.ne_zero hu1)))
        rw [ite_eq_right hquad, sum_units_eq_sum_sub_zero (fun z => ψ (w * z)),
          sum_addChar_mul_left_eq_zero hψ hw_ne,
          mul_zero, ψ.map_zero_eq_one, zero_sub]
    rw [hsum_u]
    -- Count `#S_good = q - 2` and `#{u ∈ S_good | u^2 + u + 1 = 0} = N_3`:
    let R_roots : Finset F := {t : F | t ^ 2 + t + 1 = 0}
    let U_roots : Finset Fˣ := S_good.filter fun u : Fˣ => (u : F) ^ 2 + (u : F) + 1 = 0
    have hS_good_card : #S_good = q - 2 := by
      have himg : S_good.image (fun u : Fˣ => (u : F)) = (univ.erase (0 : F)).erase (-1 : F) := by
        ext t
        simp only [S_good, mem_image, mem_filter, mem_univ, true_and, mem_erase, ne_eq]
        constructor
        · rintro ⟨u, hu1, rfl⟩
          refine ⟨fun hneg => hu1 (by rw [hneg]; ring), u.ne_zero, trivial⟩
        · rintro ⟨ht_neg1, ht0, _⟩
          exact ⟨Units.mk0 t ht0, fun h1 => ht_neg1 (eq_neg_of_add_eq_zero_right h1), rfl⟩
      have h0_ne_neg1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      have hcard_img := congrArg Finset.card himg
      rw [card_image_of_injective _ Units.val_injective,
        card_erase_of_mem (mem_erase.mpr ⟨h0_ne_neg1, mem_univ _⟩),
        card_erase_of_mem (mem_univ (0 : F)), card_univ] at hcard_img
      exact hcard_img
    have hU_roots_card : #U_roots = #R_roots := by
      have himg : U_roots.image (fun u : Fˣ => (u : F)) = R_roots := by
        ext t
        simp only [U_roots, S_good, R_roots, mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨u, ⟨_, hq⟩, rfl⟩; exact hq
        · intro hq
          have ht0 : t ≠ 0 := fun h0 => by simp [h0] at hq
          have ht1 : (1 : F) + t ≠ 0 := fun h1 => by
            have ht_eq : t = -1 := eq_neg_of_add_eq_zero_right h1
            rw [ht_eq] at hq
            ring_nf at hq
            exact one_ne_zero hq
          exact ⟨Units.mk0 t ht0, ⟨ht1, hq⟩, rfl⟩
      rw [← himg, card_image_of_injective _ Units.val_injective]
    rw [← mul_sum, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hcomp_card : #(S_good.filter fun u : Fˣ => ¬ ((u : F) ^ 2 + (u : F) + 1 = 0)) =
        #S_good - #U_roots := by
      have htot := card_filter_add_card_filter_not (s := S_good)
        (p := fun u : Fˣ => (u : F) ^ 2 + (u : F) + 1 = 0)
      change #U_roots + _ = #S_good at htot
      omega
    have hU_le : #U_roots ≤ #S_good := card_filter_le _ _
    have hq_ge2 : 2 ≤ q := Fintype.one_lt_card
    have hq_ge1 : 1 ≤ q := by omega
    rw [hcomp_card, hU_roots_card]
    have hS_cast : ((#S_good - #R_roots : ℕ) : ℂ) = ((q - 2 : ℕ) : ℂ) - (#R_roots : ℂ) := by
      have hle : #R_roots ≤ q - 2 := by rw [← hU_roots_card, ← hS_good_card]; exact hU_le
      rw [hS_good_card]
      push_cast [hle]
      rfl
    rw [hS_cast]
    push_cast [hq_ge2, hq_ge1]
    ring
  exact ⟨hsymm_real, hk0, hm1, hm2, hm3⟩

/-- Salié's (1931) exact closed-form evaluation of twisted Kloosterman sums and `2 √|F|` bound
over every odd-characteristic finite field `F`. -/
theorem salieSum_eq_and_norm_le (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    salieSum ψ a b = (quadraticChar F a : ℂ) *
        gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) ψ *
        ∑ y ∈ univ.filter (fun y : F => y ^ 2 = a * b), ψ (2 * y) ∧
      ‖salieSum ψ a b‖ ≤ 2 * Real.sqrt (Fintype.card F) := by
  let χ₂ : MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  have hχ₂_apply : ∀ x : F, χ₂ x = (quadraticChar F x : ℂ) := fun _ => rfl
  have htwo_ne : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have hq_inv : ∀ {x : F}, x ≠ 0 → quadraticChar F x⁻¹ = quadraticChar F x := by
    intro x hx
    have h1 : quadraticChar F x * quadraticChar F x⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hx, map_one]
    calc quadraticChar F x⁻¹
        = quadraticChar F x ^ 2 * quadraticChar F x⁻¹ := by rw [quadraticChar_sq_one hx, one_mul]
      _ = quadraticChar F x * (quadraticChar F x * quadraticChar F x⁻¹) := by ring
      _ = quadraticChar F x := by rw [h1, mul_one]
  have hclosed :
      salieSum ψ a b = (quadraticChar F a : ℂ) * gaussSum χ₂ ψ *
        ∑ y ∈ univ.filter (fun y : F => y ^ 2 = a * b), ψ (2 * y) := by
    by_cases hsq : IsSquare (a * b)
    · obtain ⟨c, hc_mul⟩ := hsq
      have hc_sq : c ^ 2 = a * b := by rw [sq, ← hc_mul]
      have hc_ne : c ≠ 0 := fun hc0 =>
        mul_ne_zero ha hb (by rw [← hc_sq, hc0, zero_pow (by decide)])
      -- Filter `{y | y^2 = a * b}` equals `{c, -c}` with `c ≠ -c`:
      have hc_ne_neg : c ≠ -c := fun heq => by
        have h2c : (2 : F) * c = 0 := by linear_combination heq
        exact mul_ne_zero htwo_ne hc_ne h2c
      have hfilt : univ.filter (fun y : F => y ^ 2 = a * b) = {c, -c} := by
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, ← hc_sq,
          sq_eq_sq_iff_eq_or_eq_neg]
      rw [hfilt, sum_pair hc_ne_neg]
      -- Reindex `x = (c / a) * u`:
      let u_scale : Fˣ := Units.mk0 c hc_ne * (Units.mk0 a ha)⁻¹
      have hscale_salie :
          salieSum ψ a b =
            (quadraticChar F c : ℂ) * (quadraticChar F a : ℂ) *
              ∑ u : Fˣ, (quadraticChar F (u : F) : ℂ) *
                ψ (c * ((u : F) + ((u⁻¹ : Fˣ) : F))) := by
        dsimp only [salieSum]
        rw [mul_sum]
        refine (Fintype.sum_equiv (Equiv.mulLeft u_scale) _ _ fun u => ?_).symm
        change (quadraticChar F c : ℂ) * (quadraticChar F a : ℂ) *
            ((quadraticChar F (u : F) : ℂ) * ψ (c * ((u : F) + ((u⁻¹ : Fˣ) : F)))) =
          (quadraticChar F ((u_scale * u : Fˣ) : F) : ℂ) *
            ψ (a * ((u_scale * u : Fˣ) : F) + b * (((u_scale * u)⁻¹ : Fˣ) : F))
        have hval_s : (u_scale : F) = c * a⁻¹ := rfl
        have hinv_s : ((u_scale⁻¹ : Fˣ) : F) = a * c⁻¹ := by
          simp [u_scale, mul_inv_rev, mul_comm]
        have hquad_s : quadraticChar F ((u_scale * u : Fˣ) : F) =
            quadraticChar F c * quadraticChar F a * quadraticChar F (u : F) := by
          rw [Units.val_mul, map_mul, hval_s, map_mul, hq_inv ha]
        have harg : a * ((u_scale * u : Fˣ) : F) + b * (((u_scale * u)⁻¹ : Fˣ) : F) =
            c * ((u : F) + ((u⁻¹ : Fˣ) : F)) := by
          have hmul1 : ((u_scale * u : Fˣ) : F) = c * a⁻¹ * (u : F) := rfl
          have hmul2 : (((u_scale * u)⁻¹ : Fˣ) : F) = ((u⁻¹ : Fˣ) : F) * (a * c⁻¹) := by
            rw [mul_inv_rev, Units.val_mul, hinv_s]
          rw [hmul1, hmul2]
          have hb_eq : b = c ^ 2 * a⁻¹ := by
            rw [hc_sq, mul_comm a b, mul_assoc, mul_inv_cancel₀ ha, mul_one]
          rw [hb_eq]
          field_simp [ha, hc_ne]
        rw [hquad_s, harg]
        push_cast
        ring
      -- Fiber sum identity: `∑_{u : Fˣ, u + u⁻¹ - 2 = t} χ(u) = χ(t) + χ(t + 4)` for all `t : F`!
      have hfiber_quad : ∀ t : F,
          (∑ u ∈ univ.filter (fun u : Fˣ => (u : F) + ((u⁻¹ : Fˣ) : F) - 2 = t),
              (quadraticChar F (u : F) : ℂ)) =
            (quadraticChar F t : ℂ) + (quadraticChar F (t + 4) : ℂ) := by
        intro t
        have hu_eq_iff : ∀ u : Fˣ,
            ((u : F) + ((u⁻¹ : Fˣ) : F) - 2 = t) ↔
              ((u : F) - 1) ^ 2 = t * (u : F) := by
          intro u
          have hu_ne : (u : F) ≠ 0 := u.ne_zero
          rw [Units.val_inv_eq_inv_val]
          constructor <;> intro h
          · have hm : ((u : F) + (u : F)⁻¹ - 2) * (u : F) = t * (u : F) :=
              congrArg (· * (u : F)) h
            rw [sub_mul, add_mul, inv_mul_cancel₀ hu_ne] at hm
            linear_combination hm
          · apply mul_right_cancel₀ hu_ne
            rw [sub_mul, add_mul, inv_mul_cancel₀ hu_ne]
            linear_combination h
        by_cases ht0 : t = 0
        · subst ht0
          have hf0 : univ.filter (fun u : Fˣ => (u : F) + ((u⁻¹ : Fˣ) : F) - 2 = 0) = {1} := by
            ext u
            simp only [mem_filter, mem_univ, true_and, hu_eq_iff, zero_mul, sq_eq_zero_iff,
              sub_eq_zero, mem_singleton, Units.ext_iff, Units.val_one]
          have h4_sq : quadraticChar F (0 + 4) = 1 := by
            have h4 : (0 + 4 : F) = (2 : F) ^ 2 := by ring
            rw [h4, quadraticChar_sq_one' htwo_ne]
          rw [hf0, sum_singleton, Units.val_one, map_one, quadraticChar_zero, h4_sq]
          norm_num
        · by_cases ht4 : t + 4 = 0
          · have hf4 : univ.filter (fun u : Fˣ => (u : F) + ((u⁻¹ : Fˣ) : F) - 2 = t) = {-1} := by
              ext u
              simp only [mem_filter, mem_univ, true_and, hu_eq_iff, mem_singleton, Units.ext_iff,
                Units.val_neg, Units.val_one]
              have hplus :
                  ((u : F) - 1) ^ 2 - t * (u : F) = ((u : F) + 1) ^ 2 - (t + 4) * (u : F) :=
                by ring
              constructor
              · intro h
                have h2 : ((u : F) + 1) ^ 2 = 0 := by linear_combination h - hplus + u * ht4
                exact eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp h2)
              · intro hu_neg
                rw [hu_neg]
                linear_combination ht4
            have hq_t : quadraticChar F t = quadraticChar F (-1) := by
              have ht_eq : t = (-1 : F) * (2 : F) ^ 2 := by linear_combination ht4
              rw [ht_eq, map_mul, quadraticChar_sq_one' htwo_ne, mul_one]
            rw [hf4, sum_singleton, Units.val_neg, Units.val_one, ht4, quadraticChar_zero, hq_t]
            simp
          · -- General case `t ≠ 0` and `t + 4 ≠ 0`: every root `u` has `χ(u) = χ(t)`, and
            -- `#roots = 1 + quadraticChar F (t * (t + 4))`!
            have hval_const : ∀ u ∈ univ.filter (fun u : Fˣ => (u : F) + ((u⁻¹ : Fˣ) : F) - 2 = t),
                (quadraticChar F (u : F) : ℂ) = (quadraticChar F t : ℂ) := by
              intro u hu
              have hrel := (hu_eq_iff u).mp (mem_filter.mp hu).2
              have hu1_ne : (u : F) - 1 ≠ 0 := fun h0 => by
                rw [h0, zero_pow (by decide)] at hrel
                exact mul_ne_zero ht0 u.ne_zero hrel.symm
              have hq1 : quadraticChar F (((u : F) - 1) ^ 2) = 1 := quadraticChar_sq_one' hu1_ne
              rw [hrel, map_mul] at hq1
              have hqt2 := quadraticChar_sq_one ht0
              have heq_int : quadraticChar F (u : F) = quadraticChar F t := by
                calc quadraticChar F (u : F)
                    = quadraticChar F t ^ 2 * quadraticChar F (u : F) := by rw [hqt2, one_mul]
                  _ = quadraticChar F t * (quadraticChar F t * quadraticChar F (u : F)) := by ring
                  _ = quadraticChar F t := by rw [hq1, mul_one]
              rw [heq_int]
            rw [sum_congr rfl hval_const, sum_const, nsmul_eq_mul]
            -- Biject roots `u : Fˣ` with `{w : F | w ^ 2 = t * (t + 4)}` via `w = 2 * u - (t + 2)`:
            have hcard_roots :
                (#(univ.filter fun u : Fˣ => (u : F) + ((u⁻¹ : Fˣ) : F) - 2 = t) : ℤ) =
                  1 + quadraticChar F (t * (t + 4)) := by
              rw [add_comm 1, ← quadraticChar_card_sqrts hchar (t * (t + 4))]
              refine Nat.cast_inj.mpr ?_
              refine card_bij (fun u _ => 2 * (u : F) - (t + 2)) ?_ ?_ ?_
              · intro u hu
                rw [mem_filter] at hu
                rw [Set.mem_toFinset]
                have hrel : ((u : F) - 1) ^ 2 = t * (u : F) := (hu_eq_iff u).mp hu.2
                change (2 * (u : F) - (t + 2)) ^ 2 = t * (t + 4)
                linear_combination 4 * hrel
              · intro u₁ _ u₂ _ hw
                apply Units.ext
                apply mul_left_cancel₀ htwo_ne
                linear_combination hw
              · intro w hw
                let u_cand : F := (w + (t + 2)) * (2 : F)⁻¹
                have hsq_w : w ^ 2 = t * (t + 4) := Set.mem_toFinset.mp hw
                have hcand_eq : (u_cand - 1) ^ 2 = t * u_cand := by
                  dsimp only [u_cand]
                  field_simp [htwo_ne]
                  linear_combination hsq_w
                have hcand_ne : u_cand ≠ 0 := fun h0 => by
                  rw [h0] at hcand_eq
                  norm_num at hcand_eq
                refine ⟨Units.mk0 u_cand hcand_ne, ?_, ?_⟩
                · rw [mem_filter]
                  exact ⟨mem_univ _, (hu_eq_iff _).mpr hcand_eq⟩
                · dsimp only [u_cand]
                  simp only [Units.val_mk0]
                  field_simp [htwo_ne]
                  ring
            have hcast_card :
                ((#(univ.filter fun u : Fˣ => (u : F) + ((u⁻¹ : Fˣ) : F) - 2 = t) : ℕ) : ℂ) =
                  1 + (quadraticChar F t : ℂ) * (quadraticChar F (t + 4) : ℂ) := by
              have h := congrArg (Int.cast : ℤ → ℂ) hcard_roots
              rw [Int.cast_natCast, Int.cast_add, Int.cast_one, map_mul, Int.cast_mul] at h
              exact h
            rw [hcast_card]
            have hqt_sq : (quadraticChar F t : ℂ) * (quadraticChar F t : ℂ) = 1 := by
              rw [← Int.cast_mul, ← sq, quadraticChar_sq_one ht0, Int.cast_one]
            calc (1 + (quadraticChar F t : ℂ) * (quadraticChar F (t + 4) : ℂ)) *
                  (quadraticChar F t : ℂ)
                = (quadraticChar F t : ℂ) +
                    ((quadraticChar F t : ℂ) * (quadraticChar F t : ℂ)) *
                      (quadraticChar F (t + 4) : ℂ) := by ring
              _ = (quadraticChar F t : ℂ) + (quadraticChar F (t + 4) : ℂ) := by
                  rw [hqt_sq, one_mul]
      -- Sum over fibers of `u ↦ u + u⁻¹ - 2`:
      have hsum_fibers :
          (∑ u : Fˣ, (quadraticChar F (u : F) : ℂ) * ψ (c * ((u : F) + ((u⁻¹ : Fˣ) : F)))) =
            (ψ (2 * c) + ψ (2 * (-c))) * gaussSum χ₂ (ψ.mulShift c) := by
        have hpart := sum_fiberwise_of_maps_to (s := (univ : Finset Fˣ)) (t := (univ : Finset F))
          (g := fun u : Fˣ => (u : F) + ((u⁻¹ : Fˣ) : F) - 2)
          (f := fun u : Fˣ => (quadraticChar F (u : F) : ℂ) *
            ψ (c * ((u : F) + ((u⁻¹ : Fˣ) : F))))
          (fun _ _ => mem_univ _)
        rw [← hpart]
        have hcongr_t : ∀ t : F,
            (∑ u ∈ univ.filter (fun u : Fˣ => (u : F) + ((u⁻¹ : Fˣ) : F) - 2 = t),
                (quadraticChar F (u : F) : ℂ) * ψ (c * ((u : F) + ((u⁻¹ : Fˣ) : F)))) =
              ((quadraticChar F t : ℂ) + (quadraticChar F (t + 4) : ℂ)) * ψ (c * (t + 2)) := by
          intro t
          have h1 : ∀ u ∈ univ.filter (fun u : Fˣ => (u : F) + ((u⁻¹ : Fˣ) : F) - 2 = t),
              (quadraticChar F (u : F) : ℂ) * ψ (c * ((u : F) + ((u⁻¹ : Fˣ) : F))) =
                (quadraticChar F (u : F) : ℂ) * ψ (c * (t + 2)) := by
            intro u hu
            have hut : (u : F) + ((u⁻¹ : Fˣ) : F) = t + 2 :=
              eq_add_of_sub_eq (mem_filter.mp hu).2
            rw [hut]
          rw [sum_congr rfl h1, ← sum_mul, hfiber_quad t]
        simp_rw [hcongr_t, add_mul]
        rw [sum_add_distrib]
        have hs1 : (∑ t : F, (quadraticChar F t : ℂ) * ψ (c * (t + 2))) =
            ψ (2 * c) * gaussSum χ₂ (ψ.mulShift c) := by
          dsimp only [gaussSum]
          rw [mul_sum]
          refine sum_congr rfl fun t _ => ?_
          rw [hχ₂_apply, AddChar.mulShift_apply, mul_add, ψ.map_add_eq_mul, mul_comm c 2]
          ring
        have hs2 : (∑ t : F, (quadraticChar F (t + 4) : ℂ) * ψ (c * (t + 2))) =
            ψ (2 * (-c)) * gaussSum χ₂ (ψ.mulShift c) := by
          dsimp only [gaussSum]
          rw [mul_sum]
          refine Fintype.sum_equiv (Equiv.addRight (4 : F)) _ _ fun t => ?_
          change (quadraticChar F (t + 4) : ℂ) * ψ (c * (t + 2)) =
            ψ (2 * -c) * (χ₂ (t + 4) * (ψ.mulShift c) (t + 4))
          rw [hχ₂_apply, AddChar.mulShift_apply]
          have hexp : c * (t + 2) = 2 * (-c) + c * (t + 4) := by ring
          rw [hexp, ψ.map_add_eq_mul]
          ring
        rw [hs1, hs2, ← add_mul]
      -- Relate `gaussSum χ₂ (ψ.mulShift c)` to `(quadraticChar F c) * gaussSum χ₂ ψ`:
      have hgauss_shift :
          gaussSum χ₂ (ψ.mulShift c) = (quadraticChar F c : ℂ) * gaussSum χ₂ ψ := by
        dsimp only [gaussSum]
        rw [mul_sum]
        refine Fintype.sum_equiv (Equiv.mulLeft₀ c hc_ne) _ _ fun z => ?_
        change χ₂ z * (ψ.mulShift c) z =
          (quadraticChar F c : ℂ) * (χ₂ (c * z) * ψ (c * z))
        rw [AddChar.mulShift_apply, map_mul χ₂, hχ₂_apply, hχ₂_apply]
        have hcsq : (quadraticChar F c : ℂ) * (quadraticChar F c : ℂ) = 1 := by
          rw [← Int.cast_mul, ← sq, quadraticChar_sq_one hc_ne, Int.cast_one]
        calc (quadraticChar F z : ℂ) * ψ (c * z)
            = 1 * ((quadraticChar F z : ℂ) * ψ (c * z)) := (one_mul _).symm
          _ = ((quadraticChar F c : ℂ) * (quadraticChar F c : ℂ)) *
                ((quadraticChar F z : ℂ) * ψ (c * z)) := by rw [hcsq]
          _ = (quadraticChar F c : ℂ) *
                ((quadraticChar F c : ℂ) * (quadraticChar F z : ℂ) * ψ (c * z)) := by ring
      have hqc_sq : (quadraticChar F c : ℂ) * (quadraticChar F c : ℂ) = 1 := by
        rw [← Int.cast_mul, ← sq, quadraticChar_sq_one hc_ne, Int.cast_one]
      rw [hscale_salie, hsum_fibers, hgauss_shift]
      calc (quadraticChar F c : ℂ) * (quadraticChar F a : ℂ) *
            ((ψ (2 * c) + ψ (2 * -c)) * ((quadraticChar F c : ℂ) * gaussSum χ₂ ψ))
          = ((quadraticChar F c : ℂ) * (quadraticChar F c : ℂ)) *
              ((quadraticChar F a : ℂ) * gaussSum χ₂ ψ * (ψ (2 * c) + ψ (2 * -c))) := by
            ring
        _ = (quadraticChar F a : ℂ) * gaussSum χ₂ ψ * (ψ (2 * c) + ψ (2 * -c)) := by
            rw [hqc_sq, one_mul]
    · -- Non-square `a * b`: filter is empty and `S(a, b) = -S(a, b) = 0`.
      have hfilt_empty : univ.filter (fun y : F => y ^ 2 = a * b) = ∅ := by
        ext y
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        intro hy
        exact hsq ⟨y, by rw [← sq, hy]⟩
      rw [hfilt_empty, sum_empty, mul_zero]
      -- Involution `x ↦ (b / a) * x⁻¹` negates `salieSum ψ a b`:
      let u_ab : Fˣ := Units.mk0 b hb * (Units.mk0 a ha)⁻¹
      have hneg_self : salieSum ψ a b = -salieSum ψ a b := by
        dsimp only [salieSum]
        rw [← sum_neg_distrib]
        refine Fintype.sum_equiv ((Equiv.inv Fˣ).trans (Equiv.mulLeft u_ab)) _ _ fun x => ?_
        change (quadraticChar F (x : F) : ℂ) * ψ (a * (x : F) + b * ((x⁻¹ : Fˣ) : F)) =
          -((quadraticChar F ((u_ab * x⁻¹ : Fˣ) : F) : ℂ) *
            ψ (a * ((u_ab * x⁻¹ : Fˣ) : F) + b * (((u_ab * x⁻¹)⁻¹ : Fˣ) : F)))
        have hval_u : (u_ab : F) = b * a⁻¹ := rfl
        have hinv_u : (((u_ab * x⁻¹)⁻¹ : Fˣ) : F) = a * b⁻¹ * (x : F) := by
          simp [u_ab, mul_inv_rev, mul_comm]
        have harg :
            a * ((u_ab * x⁻¹ : Fˣ) : F) + b * (((u_ab * x⁻¹)⁻¹ : Fˣ) : F) =
              a * (x : F) + b * ((x⁻¹ : Fˣ) : F) := by
          rw [Units.val_mul, hval_u, hinv_u, Units.val_inv_eq_inv_val]
          field_simp [ha, hb]
          ring
        have hq_ab : quadraticChar F (a * b) = -1 :=
          quadraticChar_neg_one_iff_not_isSquare.mpr hsq
        have hq_u : quadraticChar F ((u_ab * x⁻¹ : Fˣ) : F) = -quadraticChar F (x : F) := by
          rw [Units.val_mul, map_mul, hval_u, Units.val_inv_eq_inv_val]
          have hba : quadraticChar F (b * a⁻¹) = -1 := by
            have hid_ba : b * a⁻¹ = (a * b) * (a⁻¹) ^ 2 := by field_simp [ha]
            rw [hid_ba, map_mul, hq_ab, quadraticChar_sq_one' (inv_ne_zero ha), mul_one]
          rw [hba, hq_inv x.ne_zero, neg_one_mul]
        rw [harg, hq_u, Int.cast_neg, neg_mul, neg_neg]
      have h2S : (2 : ℂ) * salieSum ψ a b = 0 := by linear_combination hneg_self
      exact (mul_eq_zero.mp h2S).resolve_left (by norm_num)
  refine ⟨hclosed, ?_⟩
  rw [hclosed, norm_mul, norm_mul]
  have hnorm_qa : ‖(quadraticChar F a : ℂ)‖ = 1 := by
    rcases quadraticChar_dichotomy ha with h1 | h2
    · simp [h1]
    · simp [h2]
  have hχ₂_ne : χ₂ ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff (f := Int.castRingHom ℂ)
      (by exact Int.cast_injective)).mpr (quadraticChar_ne_one hchar)
  have hnorm_G : ‖gaussSum χ₂ ψ‖ = Real.sqrt (Fintype.card F) :=
    ((gaussSum_norm_sq hψ χ₂).2 hχ₂_ne).2
  have hcard_le2 : #(univ.filter fun y : F => y ^ 2 = a * b) ≤ 2 := by
    by_cases hsq : IsSquare (a * b)
    · obtain ⟨c, hc_mul⟩ := hsq
      have hsub : univ.filter (fun y : F => y ^ 2 = a * b) ⊆ {c, -c} := by
        intro y hy
        have hyeq : y ^ 2 = c ^ 2 := by rw [(mem_filter.mp hy).2, sq, hc_mul]
        simpa only [mem_insert, mem_singleton, sq_eq_sq_iff_eq_or_eq_neg] using hyeq
      exact (card_le_card hsub).trans (card_insert_le c {-c})
    · have hempty : univ.filter (fun y : F => y ^ 2 = a * b) = ∅ := by
        ext y
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        exact fun hy => hsq ⟨y, by rw [← sq, hy]⟩
      rw [hempty, card_empty]
      decide
  have hnorm_sum : ‖∑ y ∈ univ.filter (fun y : F => y ^ 2 = a * b), ψ (2 * y)‖ ≤ 2 := by
    calc ‖∑ y ∈ univ.filter (fun y : F => y ^ 2 = a * b), ψ (2 * y)‖
        ≤ ∑ y ∈ univ.filter (fun y : F => y ^ 2 = a * b), ‖ψ (2 * y)‖ := norm_sum_le _ _
      _ = (#(univ.filter fun y : F => y ^ 2 = a * b) : ℝ) := by
          simp_rw [addChar_norm_one]
          simp
      _ ≤ 2 := by exact_mod_cast hcard_le2
  rw [hnorm_qa, one_mul, hnorm_G, mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left hnorm_sum (Real.sqrt_nonneg _)

/-! ### Part B2. Pole-Blowup Amplification, Stepanov Coarse Bounds, & Carlitz `L`-Functions -/

section PoleBlowup

/-- Elementary finite-geometric-sum pole-blowup amplification: if `‖∑ j, α j ^ m‖ ≤ C * R ^ m` for
all `m ≥ m₀` with `C ≥ 0` and `R > 0`, then `‖α j₀‖ ≤ R` for every `j₀`. -/
private theorem pole_blowup_norm_le {k : ℕ} (α : Fin k → ℂ) {C R : ℝ}
    (hC : 0 ≤ C) (hR : 0 < R) {m₀ : ℕ}
    (hpow : ∀ m : ℕ, m₀ ≤ m → ‖∑ j : Fin k, α j ^ m‖ ≤ C * R ^ m) :
    ∀ j₀ : Fin k, ‖α j₀‖ ≤ R := by
  classical
  intro j₀
  by_contra! hgt
  let ρ : ℝ := univ.sup' ⟨j₀, mem_univ j₀⟩ fun j => ‖α j‖
  have hρ_ge_j₀ : ‖α j₀‖ ≤ ρ := le_sup' (fun j => ‖α j‖) (mem_univ j₀)
  have hR_lt_ρ : R < ρ := hgt.trans_le hρ_ge_j₀
  have hρ_pos : 0 < ρ := hR.trans hR_lt_ρ
  obtain ⟨j_max, _, hj_max⟩ := exists_mem_eq_sup' ⟨j₀, mem_univ j₀⟩ fun j => ‖α j‖
  let β : ℂ := α j_max
  have hβ_norm : ‖β‖ = ρ := hj_max.symm
  have hβ_ne : β ≠ 0 := fun h0 => by rw [h0, norm_zero] at hβ_norm; linarith
  let w : Fin k → ℂ := fun j => α j * β⁻¹
  have hw_norm_le : ∀ j : Fin k, ‖w j‖ ≤ 1 := by
    intro j
    have hj_le : ‖α j‖ ≤ ρ := le_sup' (fun i => ‖α i‖) (mem_univ j)
    rw [norm_mul, norm_inv, hβ_norm]
    exact (mul_le_mul_of_nonneg_right hj_le (inv_nonneg.mpr hρ_pos.le)).trans_eq
      (mul_inv_cancel₀ hρ_pos.ne')
  let S_eq : Finset (Fin k) := univ.filter fun j => w j = 1
  let S_ne : Finset (Fin k) := univ.filter fun j => w j ≠ 1
  have hj_max_mem : j_max ∈ S_eq := by
    rw [mem_filter]
    exact ⟨mem_univ _, mul_inv_cancel₀ hβ_ne⟩
  have hS_eq_pos : 1 ≤ #S_eq := card_pos.mpr ⟨j_max, hj_max_mem⟩
  let q_rat : ℝ := R / ρ
  have hq_nn : 0 ≤ q_rat := div_nonneg hR.le hρ_pos.le
  have hq_lt1 : q_rat < 1 := (div_lt_one hρ_pos).mpr hR_lt_ρ
  have h1_sub_pos : 0 < 1 - q_rat := sub_pos.mpr hq_lt1
  have hgeom_ne : ∀ (z : ℂ) (N : ℕ), ‖z‖ ≤ 1 → z ≠ 1 →
      ‖∑ m ∈ range N, z ^ (m + 1)‖ ≤ 2 / ‖1 - z‖ := by
    intro z N hz1 hzne
    have h1z_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzne.symm)
    have htele : (1 - z) * (∑ m ∈ range N, z ^ (m + 1)) = z - z ^ (N + 1) := by
      simp_rw [pow_succ']
      rw [← mul_sum, mul_left_comm, mul_comm (1 - z), geom_sum_mul_neg, mul_sub, mul_one,
        ← pow_succ']
    have hprod_norm : ‖1 - z‖ * ‖∑ m ∈ range N, z ^ (m + 1)‖ ≤ 2 := by
      rw [← norm_mul, htele]
      calc ‖z - z ^ (N + 1)‖
          ≤ ‖z‖ + ‖z ^ (N + 1)‖ := norm_sub_le _ _
        _ = ‖z‖ + ‖z‖ ^ (N + 1) := by rw [norm_pow]
        _ ≤ 1 + 1 := add_le_add hz1 (pow_le_one₀ (norm_nonneg z) hz1)
        _ = 2 := by norm_num
    exact (le_div_iff₀' h1z_pos).mpr hprod_norm
  have hgeom_real : ∀ N : ℕ, (∑ m ∈ range N, q_rat ^ (m + 1)) ≤ 1 / (1 - q_rat) := by
    intro N
    have htele : (1 - q_rat) * (∑ m ∈ range N, q_rat ^ (m + 1)) =
        q_rat - q_rat ^ (N + 1) := by
      simp_rw [pow_succ']
      rw [← mul_sum, mul_left_comm, mul_comm (1 - q_rat), geom_sum_mul_neg, mul_sub, mul_one,
        ← pow_succ']
    have hle1 : (1 - q_rat) * (∑ m ∈ range N, q_rat ^ (m + 1)) ≤ 1 := by
      rw [htele]
      have hpow_nn : 0 ≤ q_rat ^ (N + 1) := pow_nonneg hq_nn _
      linarith only [hq_lt1, hpow_nn]
    exact (le_div_iff₀' h1_sub_pos).mpr hle1
  let B_const : ℝ := (m₀ : ℝ) * (k : ℝ) + C * (1 / (1 - q_rat)) +
    ∑ j ∈ S_ne, 2 / ‖1 - w j‖
  have hN_le_B : ∀ N : ℕ, (N : ℝ) ≤ B_const := by
    intro N
    let F_N : ℂ := ∑ m ∈ range N, ∑ j : Fin k, (w j) ^ (m + 1)
    -- Lower bound via `S_eq` and `S_ne`:
    have hsplit_FN : F_N = (#S_eq : ℂ) * (N : ℂ) +
        ∑ j ∈ S_ne, ∑ m ∈ range N, (w j) ^ (m + 1) := by
      dsimp only [F_N]
      rw [sum_comm, ← sum_filter_add_sum_filter_not univ (fun j : Fin k => w j = 1)]
      congr 1
      have heq_part : ∀ j ∈ S_eq, (∑ m ∈ range N, (w j) ^ (m + 1)) = (N : ℂ) := by
        intro j hj
        rw [(mem_filter.mp hj).2]
        simp
      rw [sum_congr rfl heq_part, sum_const, nsmul_eq_mul]
    have hSeq_norm : (#S_eq : ℝ) * (N : ℝ) ≤ ‖F_N‖ + ∑ j ∈ S_ne, 2 / ‖1 - w j‖ := by
      have hsub_eq : ((#S_eq : ℂ) * (N : ℂ)) =
          F_N - ∑ j ∈ S_ne, ∑ m ∈ range N, (w j) ^ (m + 1) := eq_sub_of_add_eq hsplit_FN.symm
      have hn1 : ‖(#S_eq : ℂ) * (N : ℂ)‖ = (#S_eq : ℝ) * (N : ℝ) := by
        rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      rw [← hn1, hsub_eq]
      calc ‖F_N - ∑ j ∈ S_ne, ∑ m ∈ range N, (w j) ^ (m + 1)‖
          ≤ ‖F_N‖ + ‖∑ j ∈ S_ne, ∑ m ∈ range N, (w j) ^ (m + 1)‖ := norm_sub_le _ _
        _ ≤ ‖F_N‖ + ∑ j ∈ S_ne, ‖∑ m ∈ range N, (w j) ^ (m + 1)‖ :=
            add_le_add le_rfl (norm_sum_le _ _)
        _ ≤ ‖F_N‖ + ∑ j ∈ S_ne, 2 / ‖1 - w j‖ :=
            add_le_add le_rfl
              (sum_le_sum fun j hj => hgeom_ne (w j) N (hw_norm_le j) (mem_filter.mp hj).2)
    -- Upper bound `‖F_N‖` via `m + 1 < m₀` and `m₀ ≤ m + 1`:
    have hFN_upper : ‖F_N‖ ≤ (m₀ : ℝ) * (k : ℝ) + C * (1 / (1 - q_rat)) := by
      calc ‖F_N‖
          ≤ ∑ m ∈ range N, ‖∑ j : Fin k, (w j) ^ (m + 1)‖ := norm_sum_le _ _
        _ = (∑ m ∈ (range N).filter (fun m => m + 1 < m₀),
              ‖∑ j : Fin k, (w j) ^ (m + 1)‖) +
            ∑ m ∈ (range N).filter (fun m => ¬ (m + 1 < m₀)),
              ‖∑ j : Fin k, (w j) ^ (m + 1)‖ :=
            (sum_filter_add_sum_filter_not _ _ _).symm
        _ ≤ (m₀ : ℝ) * (k : ℝ) + C * (1 / (1 - q_rat)) := by
            refine add_le_add ?_ ?_
            · have hsmall : ∀ m ∈ (range N).filter (fun m => m + 1 < m₀),
                  ‖∑ j : Fin k, (w j) ^ (m + 1)‖ ≤ (k : ℝ) := by
                intro m _
                calc ‖∑ j : Fin k, (w j) ^ (m + 1)‖
                    ≤ ∑ j : Fin k, ‖(w j) ^ (m + 1)‖ := norm_sum_le _ _
                  _ ≤ ∑ _j : Fin k, (1 : ℝ) := sum_le_sum fun j _ => by
                      rw [norm_pow]
                      exact pow_le_one₀ (norm_nonneg _) (hw_norm_le j)
                  _ = (k : ℝ) := by simp
              have hcard_le : #((range N).filter fun m => m + 1 < m₀) ≤ m₀ := by
                have hsub : ((range N).filter fun m => m + 1 < m₀) ⊆ range m₀ := by
                  intro m hm
                  rw [mem_range]
                  have := (mem_filter.mp hm).2
                  omega
                exact (card_le_card hsub).trans_eq (card_range m₀)
              calc (∑ m ∈ (range N).filter (fun m => m + 1 < m₀),
                      ‖∑ j : Fin k, (w j) ^ (m + 1)‖)
                  ≤ ∑ _m ∈ (range N).filter (fun m => m + 1 < m₀), (k : ℝ) :=
                    sum_le_sum hsmall
                _ = (#((range N).filter fun m => m + 1 < m₀) : ℝ) * (k : ℝ) := by
                    rw [sum_const, nsmul_eq_mul]
                _ ≤ (m₀ : ℝ) * (k : ℝ) :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (Nat.cast_nonneg k)
            · have hlarge : ∀ m ∈ (range N).filter (fun m => ¬ (m + 1 < m₀)),
                  ‖∑ j : Fin k, (w j) ^ (m + 1)‖ ≤ C * q_rat ^ (m + 1) := by
                intro m hm
                have hm_ge : m₀ ≤ m + 1 := Nat.not_lt.mp (mem_filter.mp hm).2
                have hfac : (∑ j : Fin k, (w j) ^ (m + 1)) =
                    (∑ j : Fin k, α j ^ (m + 1)) * (β⁻¹) ^ (m + 1) := by
                  rw [sum_mul]
                  exact sum_congr rfl fun j _ => mul_pow (α j) β⁻¹ (m + 1)
                rw [hfac, norm_mul, norm_pow, norm_inv, hβ_norm]
                calc ‖∑ j : Fin k, α j ^ (m + 1)‖ * ρ⁻¹ ^ (m + 1)
                    ≤ (C * R ^ (m + 1)) * ρ⁻¹ ^ (m + 1) :=
                      mul_le_mul_of_nonneg_right (hpow (m + 1) hm_ge) (by positivity)
                  _ = C * q_rat ^ (m + 1) := by
                      dsimp only [q_rat]
                      rw [div_eq_mul_inv, mul_pow, mul_assoc]
              calc (∑ m ∈ (range N).filter (fun m => ¬ (m + 1 < m₀)),
                      ‖∑ j : Fin k, (w j) ^ (m + 1)‖)
                  ≤ ∑ m ∈ (range N).filter (fun m => ¬ (m + 1 < m₀)),
                      C * q_rat ^ (m + 1) := sum_le_sum hlarge
                _ ≤ ∑ m ∈ range N, C * q_rat ^ (m + 1) :=
                    sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                      (fun _ _ _ => mul_nonneg hC (pow_nonneg hq_nn _))
                _ = C * ∑ m ∈ range N, q_rat ^ (m + 1) := (mul_sum _ _ C).symm
                _ ≤ C * (1 / (1 - q_rat)) := mul_le_mul_of_nonneg_left (hgeom_real N) hC
    have h1_le_Seq : (1 : ℝ) ≤ (#S_eq : ℝ) := by exact_mod_cast hS_eq_pos
    have hN_le_Seq : (N : ℝ) ≤ (#S_eq : ℝ) * (N : ℝ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h1_le_Seq (Nat.cast_nonneg N)
    dsimp only [B_const]
    linarith only [hN_le_Seq, hSeq_norm, hFN_upper]
  let N_bad : ℕ := Nat.floor (max 0 B_const) + 1
  have hlt : B_const < (N_bad : ℝ) := by
    dsimp only [N_bad]
    push_cast
    exact (le_max_right 0 B_const).trans_lt (Nat.lt_floor_add_one (max 0 B_const))
  exact not_lt_of_ge (hN_le_B N_bad) hlt

end PoleBlowup

section StepanovCoarse

private theorem natDegree_mul_le_local {R : Type*} [Semiring R] {A B : R[X]} {a b : ℕ}
    (hA : A.natDegree ≤ a) (hB : B.natDegree ≤ b) :
    (A * B).natDegree ≤ a + b :=
  natDegree_mul_le.trans (Nat.add_le_add hA hB)

private theorem coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (g : ι → R[X])
    (n : ℕ) : (∑ i ∈ s, g i).coeff n = ∑ i ∈ s, (g i).coeff n :=
  map_sum (lcoeff R n) g s

private theorem norm_sum_stdAddChar_fiber_le {p : ℕ} [Fact p.Prime] {α : Type*} [Fintype α]
    (trFn : α → ZMod p) {C_err : ℝ}
    (hfiber : ∀ c : ZMod p,
      ((#{x : α | trFn x = c} : ℕ) : ℝ) ≤ (Fintype.card α : ℝ) / (p : ℝ) + C_err) :
    ‖∑ x : α, ZMod.stdAddChar (trFn x)‖ ≤ (p : ℝ) * C_err := by
  classical
  have hp_prime : p.Prime := Fact.out
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  let B_up : ℝ := (Fintype.card α : ℝ) / (p : ℝ) + C_err
  have hzero_std : ∑ c : ZMod p, ZMod.stdAddChar c = 0 := by
    refine AddChar.sum_eq_zero_of_ne_one ?_
    have hprim := (ZMod.isPrimitive_stdAddChar p) (one_ne_zero : (1 : ZMod p) ≠ 0)
    intro h1
    apply hprim
    ext x
    simp [h1]
  have hpart : (∑ x : α, ZMod.stdAddChar (trFn x)) =
      -(∑ c : ZMod p, ((B_up - (#{x : α | trFn x = c} : ℕ) : ℝ) : ℂ) * ZMod.stdAddChar c) := by
    have hfib := sum_fiberwise_of_maps_to (s := (univ : Finset α)) (t := (univ : Finset (ZMod p)))
      (g := trFn) (f := fun x => ZMod.stdAddChar (trFn x)) (fun _ _ => mem_univ _)
    rw [← hfib]
    simp_rw [Complex.ofReal_sub, sub_mul]
    rw [sum_sub_distrib, ← mul_sum, hzero_std, mul_zero, zero_sub, neg_neg]
    refine sum_congr rfl fun c _ => ?_
    have hc_eq : ∀ x ∈ ({x : α | trFn x = c} : Finset α),
        ZMod.stdAddChar (trFn x) = ZMod.stdAddChar c :=
      fun x hx => by rw [(mem_filter.mp hx).2]
    rw [sum_congr rfl hc_eq, sum_const, nsmul_eq_mul, Complex.ofReal_natCast]
  have hcard_sum : (∑ c : ZMod p, ((#{x : α | trFn x = c} : ℕ) : ℝ)) = (Fintype.card α : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    have hc := card_eq_sum_card_fiberwise (s := (univ : Finset α)) (t := (univ : Finset (ZMod p)))
      (f := trFn) (fun _ _ => mem_univ _)
    simpa only [card_univ] using hc.symm
  rw [hpart, norm_neg]
  calc ‖∑ c : ZMod p, ((B_up - (#{x : α | trFn x = c} : ℕ) : ℝ) : ℂ) * ZMod.stdAddChar c‖
      ≤ ∑ c : ZMod p,
          ‖((B_up - (#{x : α | trFn x = c} : ℕ) : ℝ) : ℂ) * ZMod.stdAddChar c‖ :=
        norm_sum_le _ _
    _ = ∑ c : ZMod p, (B_up - (#{x : α | trFn x = c} : ℕ)) := by
        refine sum_congr rfl fun c _ => ?_
        have hnn : 0 ≤ B_up - (#{x : α | trFn x = c} : ℕ) := sub_nonneg.mpr (hfiber c)
        have hstd_norm : ‖ZMod.stdAddChar c‖ = 1 := by
          rw [ZMod.stdAddChar_apply, Circle.norm_coe]
        rw [norm_mul, hstd_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hnn]
    _ = (p : ℝ) * C_err := by
        rw [sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, hcard_sum]
        dsimp only [B_up]
        have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
        field_simp [hp_ne]
        ring

private theorem hasseDeriv_X_pow_local {R : Type*} [CommSemiring R] (b n : ℕ) :
    hasseDeriv b ((X : R[X]) ^ n) = C ((n.choose b : ℕ) : R) * X ^ (n - b) := by
  have h1 : (X : R[X]) ^ n = monomial n (1 : R) := (monomial_one_right_eq_X_pow n).symm
  rw [h1, hasseDeriv_monomial, mul_one, C_mul_X_pow_eq_monomial]

private theorem natDegree_sum_lt {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    {b : ℕ} (hb : 0 < b) (hf : ∀ i ∈ s, (f i).natDegree < b) :
    (∑ i ∈ s, f i).natDegree < b := by
  have hle : (∑ i ∈ s, f i).natDegree ≤ b - 1 :=
    natDegree_sum_le_of_forall_le s f fun i hi => Nat.le_sub_one_of_lt (hf i hi)
  omega

private theorem pow_sub_C_dvd_of_hasseDeriv_eval_eq_zero {R : Type*} [CommRing R]
    {P : R[X]} {x : R} {M : ℕ} (h : ∀ k < M, (hasseDeriv k P).eval x = 0) :
    (X - C x) ^ M ∣ P := by
  have hX : X ^ M ∣ taylor x P := by
    rw [X_pow_dvd_iff]
    intro d hd
    rw [taylor_coeff]
    exact h d hd
  obtain ⟨Q, hQ⟩ := hX
  have hinv : taylor (-x) (taylor x P) = P := by
    rw [taylor_taylor, neg_add_cancel, taylor_zero]
  refine ⟨taylor (-x) Q, ?_⟩
  rw [← hinv, hQ, taylor_mul, taylor_pow, taylor_X, C_neg, sub_eq_add_neg]

private theorem mul_card_le_natDegree_of_hasseDeriv_eval_eq_zero {F : Type*} [Field F]
    {P : F[X]} {S : Finset F} {M : ℕ} (hP : P ≠ 0)
    (h : ∀ x ∈ S, ∀ k < M, (hasseDeriv k P).eval x = 0) :
    M * S.card ≤ P.natDegree := by
  classical
  have hdvd : (∏ x ∈ S, (X - C x) ^ M) ∣ P := by
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab => ?_)
      (fun x hx => pow_sub_C_dvd_of_hasseDeriv_eval_eq_zero (h x hx))
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))).pow
  have hdeg_prod : (∏ x ∈ S, (X - C x) ^ M).natDegree = M * S.card := by
    rw [natDegree_prod_of_monic _ _ fun x _ => (monic_X_sub_C x).pow M]
    simp [Nat.mul_comm]
  exact hdeg_prod ▸ natDegree_le_of_dvd hdvd hP

private theorem exists_ne_zero_ker_poly {F Idx : Type*} [Field F] [Fintype Idx]
    {M D : ℕ} (hD : 0 < D) (hdim : M * D < Fintype.card Idx)
    (Φ : Fin M → Idx → F[X]) (hdeg : ∀ k i, (Φ k i).natDegree < D) :
    ∃ v : Idx → F, (∃ i, v i ≠ 0) ∧ ∀ k : Fin M, ∑ i : Idx, C (v i) * Φ k i = 0 := by
  classical
  let L : (Idx → F) →ₗ[F] (Fin M → Fin D → F) :=
    { toFun := fun v k d => ∑ i : Idx, v i * (Φ k i).coeff (d : ℕ)
      map_add' := fun v w => by ext k d; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v => by ext k d; simp [mul_assoc, Finset.mul_sum] }
  have hdom : Module.finrank F (Idx → F) = Fintype.card Idx :=
    Module.finrank_fintype_fun_eq_card F
  have hcod : Module.finrank F (Fin M → Fin D → F) = M * D := by
    simp [Module.finrank_pi_fintype]
  have hrange : Module.finrank F (LinearMap.range L) ≤ M * D :=
    hcod ▸ Submodule.finrank_le (LinearMap.range L)
  have hker_eq := L.finrank_range_add_finrank_ker
  have hker_ne_bot : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot, Nat.add_zero, hdom] at hker_eq
    omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  rw [LinearMap.mem_ker] at hv_mem
  have hv_ex : ∃ i, v i ≠ 0 := by
    by_contra! hall
    exact hv_ne (funext hall)
  refine ⟨v, hv_ex, fun k => ?_⟩
  have hsum_deg : (∑ i : Idx, C (v i) * Φ k i).natDegree < D :=
    natDegree_sum_lt _ _ hD fun i _ =>
      (natDegree_C_mul_le (v i) (Φ k i)).trans_lt (hdeg k i)
  ext m
  rw [coeff_zero]
  by_cases hm : m < D
  · have hval := congrFun (congrFun hv_mem k) ⟨m, hm⟩
    simpa [L, finsetSum_coeff] using hval
  · exact coeff_eq_zero_of_natDegree_lt (hsum_deg.trans_le (Nat.le_of_not_lt hm))

private theorem exists_stepanov_aux_poly {E : Type*} [Field E] [Fintype E]
    {p E_step L M B₀ : ℕ}
    (hL : 1 ≤ L) (hM_lt_q : M < Fintype.card E)
    (hdim : M * (L + B₀) < p * E_step * L)
    (G K_pole : E[X]) (pow_pole : Fin M → ℕ)
    (basisPoly : Fin p → Fin E_step → E[X])
    (hderiv : ∀ (m : Fin M) (e : Fin p) (j : Fin E_step),
      ∃ R W : E[X],
        hasseDeriv m.val (basisPoly e j) = G * R + K_pole ^ (pow_pole m) * W ∧
        W.natDegree < B₀) :
    ∃ A : Fin p → Fin E_step → E[X],
      (∃ e j, A e j ≠ 0) ∧
      (∀ e j, (A e j).natDegree < L) ∧
      ∀ x : E, G.eval x = 0 → ∀ b < M,
        (hasseDeriv b (∑ e : Fin p, ∑ j : Fin E_step,
            expand E (Fintype.card E) (A e j) * basisPoly e j)).eval x = 0 := by
  classical
  choose R_fn W_fn hRW using hderiv
  let Idx := Fin p × Fin E_step × Fin L
  have hcard_idx : Fintype.card Idx = p * E_step * L := by
    dsimp only [Idx]
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      mul_assoc]
  have hdeg_Φ : ∀ (m : Fin M) (idx : Idx),
      (X ^ idx.snd.snd.val * W_fn m idx.fst idx.snd.fst).natDegree < L + B₀ := fun m idx => by
    have h1 : ((X : E[X]) ^ idx.snd.snd.val).natDegree ≤ idx.snd.snd.val := by rw [natDegree_X_pow]
    have h2 : (W_fn m idx.fst idx.snd.fst).natDegree < B₀ := (hRW m idx.fst idx.snd.fst).2
    have h3 : idx.snd.snd.val < L := idx.snd.snd.isLt
    exact natDegree_mul_le.trans_lt (by omega)
  obtain ⟨v, hv_ne, hv_ker⟩ := exists_ne_zero_ker_poly (D := L + B₀) (by omega)
    (hcard_idx ▸ hdim) (fun m (idx : Idx) => X ^ idx.snd.snd.val * W_fn m idx.fst idx.snd.fst)
    hdeg_Φ
  let A (e : Fin p) (j : Fin E_step) : E[X] :=
    ∑ k : Fin L, C (v (e, j, k)) * X ^ k.val
  have hA_deg : ∀ e j, (A e j).natDegree < L := fun e j =>
    natDegree_sum_lt univ _ hL fun k _ =>
      (natDegree_C_mul_X_pow_le (v (e, j, k)) k.val).trans_lt k.isLt
  have hA_ne : ∃ e j, A e j ≠ 0 := by
    obtain ⟨⟨e₀, j₀, k₀⟩, hne0⟩ := hv_ne
    refine ⟨e₀, j₀, fun h0 => hne0 ?_⟩
    have hc := congrArg (fun P : E[X] => P.coeff k₀.val) h0
    rw [coeff_zero, coeff_finset_sum, sum_eq_single k₀] at hc
    · simpa only [coeff_C_mul, coeff_X_pow, ↓reduceIte, mul_one] using hc
    · intro k _ hk
      have hval_ne : k₀.val ≠ k.val := fun hv => hk (Fin.ext hv.symm)
      simp only [coeff_C_mul, coeff_X_pow, hval_ne, ↓reduceIte, mul_zero]
    · intro hnot; exact absurd (mem_univ k₀) hnot
  have hW_poly_zero : ∀ m : Fin M,
      (∑ e : Fin p, ∑ j : Fin E_step, A e j * W_fn m e j) = 0 := by
    intro m
    have hflat : (∑ e : Fin p, ∑ j : Fin E_step, A e j * W_fn m e j) =
        ∑ idx : Idx, C (v idx) * (X ^ idx.snd.snd.val * W_fn m idx.fst idx.snd.fst) := by
      dsimp only [A, Idx]
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun e _ => ?_
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun k _ => mul_assoc _ _ _
    rw [hflat, hv_ker m]
  refine ⟨A, hA_ne, hA_deg, fun x hxG b hbM => ?_⟩
  let m : Fin M := ⟨b, hbM⟩
  have hhd_sum :
      hasseDeriv b (∑ e : Fin p, ∑ j : Fin E_step,
          expand E (Fintype.card E) (A e j) * basisPoly e j) =
        ∑ e : Fin p, ∑ j : Fin E_step,
          expand E (Fintype.card E) (A e j) * hasseDeriv b (basisPoly e j) := by
    rw [map_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    let qChar := ringChar E
    have : Fact qChar.Prime := ⟨CharP.char_is_prime E qChar⟩
    have : CharP E qChar := ringChar.charP E
    obtain ⟨n_card, _, hn_card⟩ := FiniteField.card E qChar
    rw [hasseDeriv_mul, sum_eq_single (0, b)]
    · simp only [hasseDeriv_zero, LinearMap.id_apply]
    · intro uv huv hne
      rw [mem_antidiagonal] at huv
      have huv1 : 1 ≤ uv.fst := by
        by_contra h0; exact hne (Prod.ext (by omega) (by omega))
      have hndvd : ¬ qChar ^ (n_card : ℕ) ∣ uv.fst := by
        rw [← hn_card]; exact Nat.not_dvd_of_pos_of_lt huv1 (by omega)
      rw [hn_card, Polynomial.hasseDeriv_expand_char_pow, ite_eq_right hndvd, zero_mul]
    · intro hnot; exact absurd (mem_antidiagonal.mpr (Nat.zero_add b)) hnot
  rw [hhd_sum, ← coe_evalRingHom, map_sum (evalRingHom x)]
  have hterm_eval : ∀ (e : Fin p),
      evalRingHom x (∑ j : Fin E_step,
          expand E (Fintype.card E) (A e j) * hasseDeriv b (basisPoly e j)) =
        (K_pole.eval x) ^ (pow_pole m) *
          evalRingHom x (∑ j : Fin E_step, A e j * W_fn m e j) := by
    intro e
    rw [map_sum (evalRingHom x), map_sum (evalRingHom x), mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have hrw : hasseDeriv b (basisPoly e j) =
        G * R_fn m e j + K_pole ^ (pow_pole m) * W_fn m e j := (hRW m e j).1
    simp only [coe_evalRingHom]
    rw [eval_mul, expand_eval, FiniteField.pow_card, hrw, eval_add, eval_mul, hxG, zero_mul,
      zero_add, eval_mul, eval_pow, eval_mul]
    ring
  rw [sum_congr rfl fun e _ => hterm_eval e, ← mul_sum, ← map_sum (evalRingHom x),
    hW_poly_zero m, map_zero, mul_zero]

private theorem stepanov_fiber_bound_of_mul {p Q L M N C : ℕ}
    (hp_pos : 0 < p) (hM_pos : 0 < M) (hL2 : 2 ≤ L) (hM_half : p * L ≤ 2 * M)
    (h2pL_gt : Nat.sqrt Q < 2 * p * (L + 1)) (hp_mul_N : p * (M * N) ≤ M * Q + C * p * Q) :
    (N : ℝ) ≤ (Q : ℝ) / (p : ℝ) + 6 * (C : ℝ) * Real.sqrt Q := by
  have hQ_le_6M : (Q : ℝ) ≤ 6 * (M : ℝ) * Real.sqrt Q := by
    have hlt_sq : Q < (Nat.sqrt Q + 1) * (Nat.sqrt Q + 1) := Nat.lt_succ_sqrt Q
    have h6M_ge : Nat.sqrt Q + 1 ≤ 6 * M := by
      have h1 : 2 * p * (L + 1) ≤ 3 * (p * L) := by
        calc 2 * p * (L + 1) = 2 * (p * L) + p * 2 := by ring
          _ ≤ 2 * (p * L) + p * L := Nat.add_le_add_left (Nat.mul_le_mul_left p hL2) _
          _ = 3 * (p * L) := by ring
      calc Nat.sqrt Q + 1 ≤ 2 * p * (L + 1) := h2pL_gt
        _ ≤ 3 * (p * L) := h1
        _ ≤ 3 * (2 * M) := Nat.mul_le_mul_left 3 hM_half
        _ = 6 * M := by ring
    have hnat : Q ≤ (6 * M) ^ 2 :=
      hlt_sq.le.trans (by rw [sq]; exact Nat.mul_le_mul h6M_ge h6M_ge)
    have hsqrt_le : Real.sqrt Q ≤ 6 * (M : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      exact_mod_cast hnat
    calc (Q : ℝ) = Real.sqrt Q * Real.sqrt Q := (Real.mul_self_sqrt (Nat.cast_nonneg Q)).symm
      _ ≤ (6 * (M : ℝ)) * Real.sqrt Q :=
          mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg Q)
  have hcast : (p : ℝ) * ((M : ℝ) * (N : ℝ)) ≤
      (M : ℝ) * (Q : ℝ) + (C : ℝ) * (p : ℝ) * (Q : ℝ) := by
    exact_mod_cast hp_mul_N
  have hp_pos_r : (0 : ℝ) < (p : ℝ) := by positivity
  have hdiv : (p : ℝ) * ((M : ℝ) * ((Q : ℝ) / (p : ℝ))) = (M : ℝ) * (Q : ℝ) := by
    field_simp [hp_pos_r.ne']
  have hprod := mul_le_mul_of_nonneg_left hQ_le_6M (show (0 : ℝ) ≤ (C : ℝ) * (p : ℝ) by positivity)
  have hpM_pos : (0 : ℝ) < (p : ℝ) * (M : ℝ) := by positivity
  have h1 : ((p : ℝ) * (M : ℝ)) * (N : ℝ) ≤
      ((p : ℝ) * (M : ℝ)) * ((Q : ℝ) / (p : ℝ) + 6 * (C : ℝ) * Real.sqrt Q) := by
    linarith only [hcast, hdiv, hprod]
  exact le_of_mul_le_mul_left h1 hpM_pos

private theorem exists_stepanov_params {p Q E_step k_deg c_drop c_deg : ℕ}
    (hp2 : 2 ≤ p) (hc_drop : 1 ≤ c_drop) (hpE : p * E_step = Q)
    (hlarge : 4 * c_drop * p ^ 2 ≤ Nat.sqrt Q)
    (hcoef : p + k_deg * p ^ 2 < 4 * c_drop * p ^ 2) :
    ∃ L M : ℕ, 1 ≤ L ∧ 1 ≤ M ∧ 2 * M ≤ E_step ∧ M < Q ∧
      M * (L + (E_step + k_deg * M)) < p * E_step * L ∧
      (∀ N : ℕ, M * N ≤ L * Q + c_deg * Q →
        (N : ℝ) ≤ (Q : ℝ) / (p : ℝ) + 6 * ((c_drop + c_deg : ℕ) : ℝ) * Real.sqrt Q) := by
  have h2p_pos : 0 < 2 * p := by omega
  let L : ℕ := Nat.sqrt Q / (2 * p)
  have hL_ge : 2 * c_drop * p ≤ L := by
    have h1 : 2 * c_drop * p * (2 * p) ≤ Nat.sqrt Q :=
      (show 2 * c_drop * p * (2 * p) = 4 * c_drop * p ^ 2 by ring) ▸ hlarge
    have hdiv := Nat.div_le_div_right (c := 2 * p) h1
    rwa [Nat.mul_div_cancel _ h2p_pos] at hdiv
  have h2pL_le : 2 * p * L ≤ Nat.sqrt Q := Nat.mul_div_le (Nat.sqrt Q) (2 * p)
  have h2pL_gt : Nat.sqrt Q < 2 * p * (L + 1) := Nat.lt_mul_div_succ (Nat.sqrt Q) h2p_pos
  have h4pL2_le_E : 4 * p * L ^ 2 ≤ E_step :=
    Nat.le_of_mul_le_mul_left (by
      calc p * (4 * p * L ^ 2) = (2 * p * L) * (2 * p * L) := by ring
        _ ≤ Nat.sqrt Q * Nat.sqrt Q := Nat.mul_le_mul h2pL_le h2pL_le
        _ ≤ p * E_step := (Nat.sqrt_le Q).trans_eq hpE.symm) (by omega)
  have hL2 : 2 ≤ L :=
    ((show 2 ≤ 2 * 1 * 2 by decide).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hc_drop) hp2)).trans hL_ge
  have h2cp_le_pL : 2 * (c_drop * p) ≤ p * L :=
    calc 2 * (c_drop * p) = (2 * c_drop * p) * 1 := by ring
      _ ≤ (2 * c_drop * p) * p := Nat.mul_le_mul_left _ (by omega)
      _ = p * (2 * c_drop * p) := by ring
      _ ≤ p * L := Nat.mul_le_mul_left p hL_ge
  have hcp_pos : 1 ≤ c_drop * p := Nat.mul_pos hc_drop (by omega)
  let M : ℕ := p * L - c_drop * p
  have hM_add : M + c_drop * p = p * L := Nat.sub_add_cancel (by omega)
  have hM_le_pL : M ≤ p * L := Nat.sub_le _ _
  have h2M_le_E : 2 * M ≤ E_step :=
    (calc 2 * M ≤ (2 * p) * L := (Nat.mul_le_mul_left 2 hM_le_pL).trans_eq (by ring)
      _ ≤ (4 * p) * L ^ 2 := Nat.mul_le_mul (by omega) (Nat.le_self_pow (by decide) L)
      _ = 4 * p * L ^ 2 := by ring).trans h4pL2_le_E
  have hE_le : E_step ≤ Q := hpE ▸ Nat.le_mul_of_pos_left _ (by omega)
  have hdim : M * (L + (E_step + k_deg * M)) < p * E_step * L := by
    have hML : M * L ≤ p * L ^ 2 := (Nat.mul_le_mul_right L hM_le_pL).trans_eq (by ring)
    have hkM2 : k_deg * M ^ 2 ≤ k_deg * p ^ 2 * L ^ 2 :=
      (Nat.mul_le_mul_left k_deg (Nat.pow_le_pow_left hM_le_pL 2)).trans_eq (by ring)
    have hrem : M * L + k_deg * M ^ 2 < c_drop * p * E_step :=
      calc M * L + k_deg * M ^ 2
          ≤ (p + k_deg * p ^ 2) * L ^ 2 := (Nat.add_le_add hML hkM2).trans_eq (by ring)
        _ < (4 * c_drop * p ^ 2) * L ^ 2 := Nat.mul_lt_mul_of_pos_right hcoef (by positivity)
        _ = c_drop * p * (4 * p * L ^ 2) := by ring
        _ ≤ c_drop * p * E_step := Nat.mul_le_mul_left _ h4pL2_le_E
    calc M * (L + (E_step + k_deg * M))
        = M * E_step + (M * L + k_deg * M ^ 2) := by ring
      _ < M * E_step + c_drop * p * E_step := Nat.add_lt_add_left hrem _
      _ = (M + c_drop * p) * E_step := by ring
      _ = p * E_step * L := by rw [hM_add]; ring
  refine ⟨L, M, by omega, by omega, h2M_le_E, by omega, hdim, fun N hMN => ?_⟩
  have hp_mul_N : p * (M * N) ≤ M * Q + (c_drop + c_deg) * p * Q :=
    calc p * (M * N) ≤ p * (L * Q + c_deg * Q) := Nat.mul_le_mul_left p hMN
      _ = (M + c_drop * p) * Q + c_deg * p * Q := by rw [hM_add]; ring
      _ = M * Q + (c_drop + c_deg) * p * Q := by ring
  exact stepanov_fiber_bound_of_mul (C := c_drop + c_deg) (by omega) (by omega)
    hL2 (by omega) h2pL_gt hp_mul_N

private theorem finrank_ge_two_of_p_lt_sqrt (p : ℕ) [Fact p.Prime] (E : Type*) [Field E]
    [Fintype E] [Algebra (ZMod p) E] (hlt : p < Nat.sqrt (Fintype.card E)) :
    2 ≤ Module.finrank (ZMod p) E ∧ p * p ^ (Module.finrank (ZMod p) E - 1) = Fintype.card E := by
  have hp_prime : p.Prime := Fact.out
  obtain ⟨hcard, hn1⟩ := card_eq_pow_finrank_and_pos p E
  have hn2 : 2 ≤ Module.finrank (ZMod p) E := by
    by_contra! hlt2
    have hneq1 : Module.finrank (ZMod p) E = 1 := by omega
    rw [hneq1, pow_one] at hcard
    have := (Nat.sqrt_le_self (Fintype.card E)).trans_eq hcard
    omega
  refine ⟨hn2, ?_⟩
  rw [hcard, ← pow_succ',
    show Module.finrank (ZMod p) E - 1 + 1 = Module.finrank (ZMod p) E by omega]

private theorem exists_sum_poly_decomp_le {E : Type*} [Field E] {ι : Type*} (s : Finset ι)
    (f : ι → E[X]) (G K : E[X]) (B : ℕ)
    (h : ∀ i ∈ s, ∃ R W : E[X], f i = G * R + K * W ∧ W.natDegree ≤ B) :
    ∃ R W : E[X], (∑ i ∈ s, f i) = G * R + K * W ∧ W.natDegree ≤ B := by
  classical
  have h' : ∀ i : ι, ∃ R W : E[X], i ∈ s → f i = G * R + K * W ∧ W.natDegree ≤ B := fun i =>
    if hi : i ∈ s then
      let ⟨R, W, hRW⟩ := h i hi
      ⟨R, W, fun _ => hRW⟩
    else ⟨0, 0, fun h0 => absurd h0 hi⟩
  choose R W hRW using h'
  refine ⟨∑ i ∈ s, R i, ∑ i ∈ s, W i, ?_, ?_⟩
  · rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i hi => (hRW i hi).1
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => (hRW i hi).2

private theorem hasseDeriv_pow_decomp {E : Type*} [Field E] (Gc K : E[X])
    {M step c_sub c_deg : ℕ} (hsub_le : c_sub * M ≤ step)
    (hGc : ∀ b, 1 ≤ b → b < M →
      ∃ Z : E[X], hasseDeriv b Gc = K ^ (step - c_sub * b) * Z ∧ Z.natDegree ≤ c_deg * b) :
    ∀ (r : ℕ) {b₂ : ℕ}, b₂ < M →
      ∃ R W : E[X],
        hasseDeriv b₂ (Gc ^ r) = Gc * R + K ^ (r * step - c_sub * b₂) * W ∧
        W.natDegree ≤ c_deg * b₂ := by
  intro r
  induction r with
  | zero =>
    intro b₂ _
    by_cases hb0 : b₂ = 0
    · subst hb0; exact ⟨0, 1, by simp, by simp⟩
    · exact ⟨0, 0, by simp [hasseDeriv_apply_one _ (Nat.pos_of_ne_zero hb0)], by simp⟩
  | succ r ih =>
    intro b₂ hb₂
    rw [pow_succ', hasseDeriv_mul]
    refine exists_sum_poly_decomp_le (antidiagonal b₂) _ Gc (K ^ ((r + 1) * step - c_sub * b₂))
      (c_deg * b₂) fun uv huv => ?_
    rw [mem_antidiagonal] at huv
    by_cases hu0 : uv.fst = 0
    · refine ⟨hasseDeriv uv.snd (Gc ^ r), 0, ?_, by simp⟩
      rw [hu0, hasseDeriv_zero, LinearMap.id_apply, mul_zero, add_zero]
    · obtain ⟨Zu, hZu_eq, hZu_deg⟩ := hGc uv.fst (by omega) (by omega)
      by_cases hr0 : r = 0
      · subst hr0
        by_cases hv0 : uv.snd = 0
        · have hub : uv.fst = b₂ := by omega
          refine ⟨0, Zu, ?_, by simpa [hub] using hZu_deg⟩
          rw [hv0, pow_zero, hasseDeriv_zero, LinearMap.id_apply, mul_one, mul_zero, zero_add,
            zero_add, one_mul, hZu_eq, hub]
        · refine ⟨0, 0, ?_, by simp⟩
          rw [pow_zero, hasseDeriv_apply_one _ (Nat.pos_of_ne_zero hv0), mul_zero, mul_zero,
            mul_zero, add_zero]
      · obtain ⟨Rv, Wv, hRWv, hWv_deg⟩ := ih (by omega : uv.snd < M)
        have h1u : c_sub * uv.fst ≤ step :=
          (Nat.mul_le_mul_left c_sub (by omega : uv.fst ≤ M)).trans hsub_le
        have h1v : c_sub * uv.snd ≤ r * step := by
          calc c_sub * uv.snd ≤ c_sub * M := Nat.mul_le_mul_left c_sub (by omega)
            _ ≤ 1 * step := by simpa only [one_mul] using hsub_le
            _ ≤ r * step := Nat.mul_le_mul_right step (by omega)
        have hexp_sum : (step - c_sub * uv.fst) + (r * step - c_sub * uv.snd) =
            (r + 1) * step - c_sub * b₂ := by
          have h1 : (r + 1) * step = step + r * step := by ring
          have h2 : c_sub * b₂ = c_sub * uv.fst + c_sub * uv.snd := by rw [← huv, mul_add]
          omega
        refine ⟨K ^ (step - c_sub * uv.fst) * Zu * Rv, Zu * Wv, ?_, ?_⟩
        · rw [hZu_eq, hRWv]
          calc K ^ (step - c_sub * uv.fst) * Zu *
                (Gc * Rv + K ^ (r * step - c_sub * uv.snd) * Wv)
              = Gc * (K ^ (step - c_sub * uv.fst) * Zu * Rv) +
                  (K ^ (step - c_sub * uv.fst) * K ^ (r * step - c_sub * uv.snd)) * (Zu * Wv) := by
                ring
            _ = _ := by rw [← pow_add, hexp_sum]
        · calc (Zu * Wv).natDegree
              ≤ c_deg * uv.fst + c_deg * uv.snd := natDegree_mul_le_local hZu_deg hWv_deg
            _ = c_deg * b₂ := by rw [← mul_add, huv]

private theorem sum_prod_ne_zero_of_unique_coeff {E : Type*} [Field E] [DecidableEq E]
    {p E_step : ℕ}
    (A : Fin p → Fin E_step → E[X]) (termP : Fin p × Fin E_step → E[X])
    (hA_ne : ∃ e j, A e j ≠ 0)
    (hzero : ∀ e j, A e j = 0 → termP (e, j) = 0)
    (huniq : ∀ (nzSet : Finset (Fin p × Fin E_step)),
      nzSet = (univ.filter fun ej : Fin p × Fin E_step => A ej.fst ej.snd ≠ 0) →
      nzSet.Nonempty →
      ∃ u₀ ∈ nzSet, ∃ k₀ : ℕ,
        (termP u₀).coeff k₀ ≠ 0 ∧ ∀ u ∈ nzSet, u ≠ u₀ → (termP u).coeff k₀ = 0) :
    (∑ e : Fin p, ∑ j : Fin E_step, termP (e, j)) ≠ 0 := by
  rw [← Fintype.sum_prod_type]
  let nzSet : Finset (Fin p × Fin E_step) := univ.filter fun ej => A ej.fst ej.snd ≠ 0
  obtain ⟨e₀, j₀, hA₀⟩ := hA_ne
  have hnz_ne : nzSet.Nonempty := ⟨(e₀, j₀), mem_filter.mpr ⟨mem_univ _, hA₀⟩⟩
  have hsum_nz : (∑ ej : Fin p × Fin E_step, termP ej) = ∑ ej ∈ nzSet, termP ej := by
    rw [← sum_subset (subset_univ nzSet)]
    intro ej _ hej
    have hA0 : A ej.fst ej.snd = 0 := by
      by_contra hne
      exact hej (mem_filter.mpr ⟨mem_univ ej, hne⟩)
    exact hzero ej.fst ej.snd hA0
  rw [hsum_nz]
  obtain ⟨u₀, hu₀_mem, k₀, hc_ne, hc_other⟩ := huniq nzSet rfl hnz_ne
  intro hsum0
  have hc := congrArg (fun P : E[X] => P.coeff k₀) hsum0
  rw [coeff_zero, coeff_finset_sum, sum_eq_single u₀] at hc
  · exact hc_ne hc
  · intro u hu hne; exact hc_other u hu hne
  · intro hnot; exact absurd hu₀_mem hnot

private theorem mul_add_lt_mul {a b p E : ℕ} (ha : a < p) (hb : b < E) :
    a * E + b < p * E :=
  calc a * E + b < a * E + E := Nat.add_lt_add_left hb _
    _ = (a + 1) * E := (Nat.succ_mul a E).symm
    _ ≤ p * E := Nat.mul_le_mul_right E ha

private theorem stepanov_poly_trace_sum_le {p : ℕ} [Fact p.Prime]
    (E : Type*) [Field E] [Fintype E] [Algebra (ZMod p) E]
    (f : E[X]) (hd_pos : 1 ≤ f.natDegree) (hd_cop : ¬ p ∣ f.natDegree)
    (hlarge : 16 * p ^ 2 * f.natDegree ^ 2 ≤ Nat.sqrt (Fintype.card E)) :
    ‖∑ x : E, traceAddChar p E (f.eval x)‖ ≤
      18 * (p : ℝ) * (f.natDegree : ℝ) ^ 2 * Real.sqrt (Fintype.card E) := by
  classical
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have : CharP E p := (Algebra.charP_iff (ZMod p) E p).mp (ZMod.charP p)
  obtain ⟨d, hd_def⟩ : ∃ d : ℕ, d = f.natDegree := ⟨_, rfl⟩
  obtain ⟨Q, hQ_def⟩ : ∃ Q : ℕ, Q = Fintype.card E := ⟨_, rfl⟩
  obtain ⟨n, hn_def⟩ : ∃ n : ℕ, n = Module.finrank (ZMod p) E := ⟨_, rfl⟩
  have hd_pos' : 1 ≤ d := hd_def ▸ hd_pos
  have hd_cop' : ¬ p ∣ d := hd_def ▸ hd_cop
  have hlarge' : 16 * p ^ 2 * d ^ 2 ≤ Nat.sqrt Q := by rwa [hd_def, hQ_def]
  have hd2_pos : 1 ≤ d ^ 2 := one_le_pow₀ hd_pos'
  have hp_lt_2p2d2 : p < 2 * p ^ 2 * d ^ 2 := by
    have hgt1 : 1 < 2 * p * d ^ 2 :=
      calc 1 < 2 * 2 * 1 := by decide
        _ ≤ 2 * p * d ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hp2) hd2_pos
    calc p = p * 1 := (mul_one p).symm
      _ < p * (2 * p * d ^ 2) := Nat.mul_lt_mul_of_pos_left hgt1 hp_prime.pos
      _ = 2 * p ^ 2 * d ^ 2 := by ring
  have hp_lt_sqrt : p < Nat.sqrt (Fintype.card E) :=
    hp_lt_2p2d2.trans_le
      ((calc 2 * p ^ 2 * d ^ 2 = 2 * (p ^ 2 * d ^ 2) := by ring
        _ ≤ 16 * (p ^ 2 * d ^ 2) := Nat.mul_le_mul_right _ (by decide)
        _ = 16 * p ^ 2 * d ^ 2 := by ring).trans (hQ_def ▸ hlarge'))
  obtain ⟨hn_ge2', hpE'⟩ := finrank_ge_two_of_p_lt_sqrt p E hp_lt_sqrt
  have hn_ge2 : 2 ≤ n := hn_def ▸ hn_ge2'
  obtain ⟨E_step, hE_def⟩ : ∃ E_step : ℕ, E_step = p ^ (n - 1) := ⟨_, rfl⟩
  have hpE : p * E_step = Q := by rw [hE_def, hn_def, hQ_def]; exact hpE'
  have hE_pos : 0 < E_step := hE_def ▸ pow_pos hp_prime.pos _
  have hlarge_p : 4 * (2 * d ^ 2) * p ^ 2 ≤ Nat.sqrt Q :=
    (calc 4 * (2 * d ^ 2) * p ^ 2 = 8 * (p ^ 2 * d ^ 2) := by ring
      _ ≤ 16 * (p ^ 2 * d ^ 2) := Nat.mul_le_mul_right _ (by decide)
      _ = 16 * p ^ 2 * d ^ 2 := by ring).trans hlarge'
  have hcoef_p : p + d * p ^ 2 < 4 * (2 * d ^ 2) * p ^ 2 := by
    have h2 : d * p ^ 2 ≤ 6 * d ^ 2 * p ^ 2 :=
      calc d * p ^ 2 ≤ d ^ 2 * p ^ 2 := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) d)
        _ ≤ 6 * (d ^ 2 * p ^ 2) := Nat.le_mul_of_pos_left _ (by decide)
        _ = 6 * d ^ 2 * p ^ 2 := by ring
    calc p + d * p ^ 2 < 2 * p ^ 2 * d ^ 2 + 6 * d ^ 2 * p ^ 2 :=
          Nat.add_lt_add_of_lt_of_le hp_lt_2p2d2 h2
      _ = 4 * (2 * d ^ 2) * p ^ 2 := by ring
  obtain ⟨L, M, hL_pos, _, _, hM_lt_Q, hdim, hMN_bound⟩ :=
    exists_stepanov_params (k_deg := d) (c_drop := 2 * d ^ 2) (c_deg := d)
      hp2 (by omega) hpE hlarge_p hcoef_p
  obtain ⟨x₀, hx₀⟩ := exists_trace_ne_zero p E
  have hfiber_bound : ∀ c : ZMod p,
      ((#{x : E | Algebra.trace (ZMod p) E (f.eval x) = c} : ℕ) : ℝ) ≤
        (Fintype.card E : ℝ) / (p : ℝ) + 18 * (d : ℝ) ^ 2 * Real.sqrt Q := by
    intro c
    let γ_c : E := (c * (Algebra.trace (ZMod p) E x₀)⁻¹) • x₀
    have htr_γ : Algebra.trace (ZMod p) E γ_c = c := by
      simp only [γ_c, LinearMap.map_smul, smul_eq_mul, inv_mul_cancel_right₀ hx₀]
    let fc : E[X] := f - C γ_c
    have hfc_deg : fc.natDegree = d := by
      dsimp only [fc]
      rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt]
      · exact hd_def.symm
      · rw [natDegree_neg, natDegree_C γ_c]
        exact hd_pos
    have hfc_ne : fc ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hfc_deg; omega
    let Gc : E[X] := ∑ i ∈ range n, fc ^ (p ^ i)
    have hGc_deg : Gc.natDegree = E_step * d := by
      dsimp only [Gc]
      rw [← add_sum_erase (range n) _ (mem_range.mpr (by omega : n - 1 < n)), add_comm]
      have htop_deg : (fc ^ (p ^ (n - 1))).natDegree = E_step * d := by
        rw [natDegree_pow' (by simp [leadingCoeff_eq_zero.not.mpr hfc_ne]), hfc_deg, hE_def]
      have hrest_lt : (∑ i ∈ (range n).erase (n - 1), fc ^ (p ^ i)).natDegree < E_step * d := by
        have hle : (∑ i ∈ (range n).erase (n - 1), fc ^ (p ^ i)).natDegree ≤
            p ^ (n - 2) * d := by
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
          have hi_lt : i < n - 1 := by
            have h1 := (mem_erase.mp hi).1
            have h2 := mem_range.mp (mem_erase.mp hi).2
            omega
          have hpow_le : p ^ i ≤ p ^ (n - 2) := Nat.pow_le_pow_right (by omega) (by omega)
          exact natDegree_pow_le.trans (hfc_deg ▸ Nat.mul_le_mul_right d hpow_le)
        have hpow_lt : p ^ (n - 2) * d < E_step * d := by
          rw [hE_def]
          exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by omega) (by omega)) hd_pos'
        exact hle.trans_lt hpow_lt
      rw [natDegree_add_eq_right_of_natDegree_lt (htop_deg ▸ hrest_lt), htop_deg]
    have hGc_ne : Gc ≠ 0 := fun h0 => by
      rw [h0, natDegree_zero] at hGc_deg
      have : 0 < E_step * d := Nat.mul_pos hE_pos hd_pos'
      omega
    have hGc_zero : ∀ x : E, Algebra.trace (ZMod p) E (f.eval x) = c → Gc.eval x = 0 := by
      intro x hxc
      have htr0 : Algebra.trace (ZMod p) E (fc.eval x) = 0 := by
        dsimp only [fc]
        rw [eval_sub, eval_C, map_sub, hxc, htr_γ, sub_self]
      have hpow_sum := FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) E (fc.eval x)
      rw [htr0, map_zero, Nat.card_zmod, ← hn_def] at hpow_sum
      dsimp only [Gc]
      rw [← coe_evalRingHom, map_sum (evalRingHom x)]
      simpa only [coe_evalRingHom, eval_pow] using hpow_sum.symm
    have hGc_hd : ∀ b, 1 ≤ b → b < M →
        ∃ Z : E[X], hasseDeriv b Gc = (1 : E[X]) ^ (0 - 0 * b) * Z ∧ Z.natDegree ≤ d * b := by
      intro b _ _
      refine ⟨hasseDeriv b Gc, by simp, ?_⟩
      dsimp only [Gc]
      rw [map_sum]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      rw [Polynomial.hasseDeriv_pow_char_pow]
      split_ifs with hdiv
      · obtain ⟨s, hs_eq⟩ := hdiv
        have hs_pos : 1 ≤ s := by
          rcases s with _ | s
          · omega
          · exact Nat.succ_pos s
        have hpi_le_b : p ^ i ≤ b := by rw [hs_eq]; exact Nat.le_mul_of_pos_right _ hs_pos
        have hdeg_s : (hasseDeriv (b / p ^ i) fc).natDegree ≤ d :=
          (natDegree_hasseDeriv_le fc _).trans (hfc_deg ▸ Nat.sub_le _ _)
        exact natDegree_pow_le.trans ((Nat.mul_le_mul_left _ hdeg_s).trans
          ((Nat.mul_le_mul_right d hpi_le_b).trans_eq (Nat.mul_comm b d)))
      · simp
    have hpow_hd := hasseDeriv_pow_decomp Gc (1 : E[X]) (M := M) (step := 0) (c_sub := 0)
      (c_deg := d) (by simp) hGc_hd
    have hbasis_hd : ∀ (m : Fin M) (e : Fin p) (j : Fin E_step),
        ∃ R W : E[X],
          hasseDeriv m.val (X ^ j.val * Gc ^ e.val) = Gc * R + (1 : E[X]) ^ (0 : ℕ) * W ∧
          W.natDegree < E_step + d * M := by
      intro m e j
      rw [hasseDeriv_mul]
      obtain ⟨R, W, hRW, hW_le⟩ := exists_sum_poly_decomp_le (antidiagonal m.val)
        (fun uv => hasseDeriv uv.fst ((X : E[X]) ^ j.val) * hasseDeriv uv.snd (Gc ^ e.val))
        Gc ((1 : E[X]) ^ (0 : ℕ)) (E_step + d * M - 1) fun uv huv => by
        rw [mem_antidiagonal] at huv
        obtain ⟨Rv, Wv, hRWv, hdegW⟩ := hpow_hd e.val (by have := m.isLt; omega : uv.snd < M)
        simp only [mul_zero, Nat.zero_sub, pow_zero, one_mul] at hRWv
        refine ⟨hasseDeriv uv.fst (X ^ j.val) * Rv, hasseDeriv uv.fst (X ^ j.val) * Wv,
          by rw [pow_zero, one_mul, hRWv]; ring, ?_⟩
        have hdegX : (hasseDeriv uv.fst ((X : E[X]) ^ j.val)).natDegree ≤ j.val :=
          (natDegree_hasseDeriv_le _ _).trans (by rw [natDegree_X_pow]; exact Nat.sub_le _ _)
        have hj_lt : j.val < E_step := j.isLt
        have huv2_le : d * uv.snd ≤ d * M := Nat.mul_le_mul_left d (by have := m.isLt; omega)
        exact (natDegree_mul_le_local hdegX hdegW).trans (by omega)
      exact ⟨R, W, hRW, hW_le.trans_lt (by omega)⟩
    obtain ⟨A, hA_ne, hA_deg, hP_van⟩ :=
      exists_stepanov_aux_poly hL_pos (hQ_def ▸ hM_lt_Q) hdim
        Gc 1 (fun _ => 0) (fun e j => X ^ j.val * Gc ^ e.val) hbasis_hd
    let termP (ej : Fin p × Fin E_step) : E[X] :=
      expand E (Fintype.card E) (A ej.fst ej.snd) * (X ^ ej.snd.val * Gc ^ ej.fst.val)
    let P_tot : E[X] := ∑ e : Fin p, ∑ j : Fin E_step, termP (e, j)
    have hP_ne : P_tot ≠ 0 := by
      refine sum_prod_ne_zero_of_unique_coeff A termP hA_ne
        (fun e j hA0 => by simp [termP, hA0]) fun nzSet hnz_def hnz_ne => ?_
      have hterm_ne_deg : ∀ ej ∈ nzSet,
          termP ej ≠ 0 ∧
          (termP ej).natDegree =
            (A ej.fst ej.snd).natDegree * Q + ej.snd.val + ej.fst.val * (E_step * d) := by
        intro ej hej
        have hAej : A ej.fst ej.snd ≠ 0 := by
          rw [hnz_def, mem_filter] at hej; exact hej.2
        have hcard_pos : 0 < Fintype.card E := Fintype.card_pos
        have hexp_ne : expand E (Fintype.card E) (A ej.fst ej.snd) ≠ 0 :=
          (expand_ne_zero hcard_pos).mpr hAej
        have hX_ne : (X : E[X]) ^ ej.snd.val ≠ 0 := pow_ne_zero _ X_ne_zero
        have hG_pow_ne : Gc ^ ej.fst.val ≠ 0 := pow_ne_zero _ hGc_ne
        have hbas_ne : (X : E[X]) ^ ej.snd.val * Gc ^ ej.fst.val ≠ 0 := mul_ne_zero hX_ne hG_pow_ne
        refine ⟨mul_ne_zero hexp_ne hbas_ne, ?_⟩
        rw [natDegree_mul hexp_ne hbas_ne, natDegree_expand, ← hQ_def,
          natDegree_mul hX_ne hG_pow_ne, natDegree_X_pow,
          natDegree_pow' (by simp [leadingCoeff_eq_zero.not.mpr hGc_ne]), hGc_deg, add_assoc]
      have hdeg_inj : ∀ u₁ ∈ nzSet, ∀ u₂ ∈ nzSet,
          (termP u₁).natDegree = (termP u₂).natDegree → u₁ = u₂ := by
        intro u₁ hu₁ u₂ hu₂ hdeq
        have hd1 := (hterm_ne_deg u₁ hu₁).2
        have hd2 := (hterm_ne_deg u₂ hu₂).2
        have hmod : ∀ u : Fin p × Fin E_step,
            ((A u.fst u.snd).natDegree * Q + u.snd.val + u.fst.val * (E_step * d)) % Q =
              ((u.fst.val * d) % p) * E_step + u.snd.val := by
          intro u
          have hu_ed : u.fst.val * d = p * ((u.fst.val * d) / p) + (u.fst.val * d) % p :=
            (Nat.div_add_mod _ _).symm
          have hrew : (A u.fst u.snd).natDegree * Q + u.snd.val + u.fst.val * (E_step * d) =
              (((u.fst.val * d) % p) * E_step + u.snd.val) +
                Q * ((A u.fst u.snd).natDegree + (u.fst.val * d) / p) := by
            calc (A u.fst u.snd).natDegree * Q + u.snd.val + u.fst.val * (E_step * d)
                = (A u.fst u.snd).natDegree * Q + u.snd.val + (u.fst.val * d) * E_step := by ring
              _ = (A u.fst u.snd).natDegree * Q + u.snd.val +
                    (p * ((u.fst.val * d) / p) + (u.fst.val * d) % p) * E_step := by
                    conv_lhs => rw [hu_ed]
              _ = (((u.fst.val * d) % p) * E_step + u.snd.val) +
                    (p * E_step) * ((A u.fst u.snd).natDegree + (u.fst.val * d) / p) := by
                    conv_lhs => rw [← hpE]
                    ring
              _ = _ := by rw [hpE]
          have hlt_Q : ((u.fst.val * d) % p) * E_step + u.snd.val < Q :=
            hpE ▸ mul_add_lt_mul (Nat.mod_lt (u.fst.val * d) hp_prime.pos) u.snd.isLt
          rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_Q]
        have hm_eq : ((u₁.fst.val * d) % p) * E_step + u₁.snd.val =
            ((u₂.fst.val * d) % p) * E_step + u₂.snd.val := by
          rw [← hmod u₁, ← hd1, hdeq, hd2, hmod u₂]
        have hj_eq : u₁.snd.val = u₂.snd.val := by
          have h1 : (((u₁.fst.val * d) % p) * E_step + u₁.snd.val) % E_step =
              (((u₂.fst.val * d) % p) * E_step + u₂.snd.val) % E_step :=
            congrArg (· % E_step) hm_eq
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u₁.snd.isLt,
            Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u₂.snd.isLt] at h1
          exact h1
        have hdiv_eq : (u₁.fst.val * d) % p = (u₂.fst.val * d) % p :=
          Nat.eq_of_mul_eq_mul_right hE_pos (by omega)
        have he_eq : u₁.fst.val = u₂.fst.val := by
          have : NeZero p := ⟨hp_prime.ne_zero⟩
          have hd_zmod_ne : (d : ZMod p) ≠ 0 := fun h0 =>
            hd_cop' ((ZMod.natCast_eq_zero_iff d p).mp h0)
          have hcast_eq : ((u₁.fst.val * d : ℕ) : ZMod p) = ((u₂.fst.val * d : ℕ) : ZMod p) := by
            rw [← ZMod.natCast_mod, hdiv_eq, ZMod.natCast_mod]
          push_cast at hcast_eq
          have he_zmod : (u₁.fst.val : ZMod p) = (u₂.fst.val : ZMod p) :=
            mul_right_cancel₀ hd_zmod_ne hcast_eq
          rw [← ZMod.val_natCast_of_lt u₁.fst.isLt, ← ZMod.val_natCast_of_lt u₂.fst.isLt, he_zmod]
        exact Prod.ext (Fin.ext he_eq) (Fin.ext hj_eq)
      obtain ⟨u_max, hu_max_mem, hu_max_ge⟩ :=
        exists_max_image nzSet (fun u => (termP u).natDegree) hnz_ne
      refine ⟨u_max, hu_max_mem, (termP u_max).natDegree,
        leadingCoeff_ne_zero.mpr (hterm_ne_deg u_max hu_max_mem).1, fun u hu hne_u => ?_⟩
      exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne (hu_max_ge u hu) fun heq =>
        hne_u (hdeg_inj u hu u_max hu_max_mem heq))
    have hP_deg_le : P_tot.natDegree ≤ L * Q + d * Q := by
      dsimp only [P_tot]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun e _ =>
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      have h1 : (expand E (Fintype.card E) (A e j)).natDegree ≤ (L - 1) * Q := by
        rw [natDegree_expand, ← hQ_def]
        exact Nat.mul_le_mul_right Q (Nat.le_sub_one_of_lt (hA_deg e j))
      have h2 : (X ^ j.val * Gc ^ e.val).natDegree ≤ (E_step - 1) + (p - 1) * (E_step * d) := by
        have hx : ((X : E[X]) ^ j.val).natDegree ≤ E_step - 1 := by
          rw [natDegree_X_pow]; have := j.isLt; omega
        have hg : (Gc ^ e.val).natDegree ≤ (p - 1) * (E_step * d) :=
          natDegree_pow_le.trans (hGc_deg ▸ Nat.mul_le_mul_right _ (by have := e.isLt; omega))
        exact natDegree_mul_le_local hx hg
      have htot := natDegree_mul_le_local h1 h2
      have hL1 : (L - 1) * Q + Q = L * Q := by
        rw [← add_one_mul, Nat.sub_add_cancel hL_pos]
      have hcomb : (E_step - 1) + (p - 1) * (E_step * d) ≤ Q + d * Q := by
        have hp1 : (p - 1) * (E_step * d) ≤ d * Q := by
          calc (p - 1) * (E_step * d) ≤ p * (E_step * d) :=
                Nat.mul_le_mul_right _ (Nat.sub_le p 1)
            _ = d * (p * E_step) := by ring
            _ = d * Q := by rw [hpE]
        have hE_le_Q : E_step - 1 ≤ Q :=
          (Nat.sub_le _ _).trans ((Nat.le_mul_of_pos_left _ hp_prime.pos).trans_eq hpE)
        exact Nat.add_le_add hE_le_Q hp1
      calc (termP (e, j)).natDegree
          ≤ (L - 1) * Q + ((E_step - 1) + (p - 1) * (E_step * d)) := htot
        _ ≤ (L - 1) * Q + (Q + d * Q) := Nat.add_le_add_left hcomb _
        _ = L * Q + d * Q := by rw [← add_assoc, hL1]
    let Sc : Finset E := {x : E | Algebra.trace (ZMod p) E (f.eval x) = c}
    have hM_card : M * #Sc ≤ L * Q + d * Q :=
      (mul_card_le_natDegree_of_hasseDeriv_eval_eq_zero hP_ne fun x hx b hb =>
        hP_van x (hGc_zero x (mem_filter.mp hx).2) b hb).trans hP_deg_le
    have hbound := hMN_bound #Sc hM_card
    have hcoef_le : (6 : ℝ) * ((2 * d ^ 2 + d : ℕ) : ℝ) ≤ 18 * (d : ℝ) ^ 2 := by
      have hnat : 6 * (2 * d ^ 2 + d) ≤ 18 * d ^ 2 := by
        have hd_le : d ≤ d ^ 2 := Nat.le_self_pow (by decide) d
        omega
      exact_mod_cast hnat
    rw [← hQ_def]
    exact hbound.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoef_le (Real.sqrt_nonneg Q)))
  have hnorm := norm_sum_stdAddChar_fiber_le
    (fun x : E => Algebra.trace (ZMod p) E (f.eval x)) hfiber_bound
  have heq_sum : (∑ x : E, traceAddChar p E (f.eval x)) =
      ∑ x : E, ZMod.stdAddChar (Algebra.trace (ZMod p) E (f.eval x)) := rfl
  rw [heq_sum, ← hd_def, ← hQ_def]
  exact hnorm.trans_eq (by ring)

private theorem stepanov_kloosterman_trace_sum_le {p : ℕ} [Fact p.Prime]
    (E : Type*) [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) E]
    {a : E} (ha : a ≠ 0)
    (hlarge : 32 * p ^ 2 ≤ Nat.sqrt (Fintype.card E)) :
    ‖kloostermanSum (traceAddChar p E) 1 a‖ ≤
      62 * (p : ℝ) * Real.sqrt (Fintype.card E) := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have : CharP E p := (Algebra.charP_iff (ZMod p) E p).mp (ZMod.charP p)
  obtain ⟨Q, hQ_def⟩ : ∃ Q : ℕ, Q = Fintype.card E := ⟨_, rfl⟩
  obtain ⟨n, hn_def⟩ : ∃ n : ℕ, n = Module.finrank (ZMod p) E := ⟨_, rfl⟩
  have hlarge' : 32 * p ^ 2 ≤ Nat.sqrt Q := hQ_def ▸ hlarge
  have hp_lt_sqrt : p < Nat.sqrt (Fintype.card E) := by
    have hp_lt : p < 32 * p ^ 2 :=
      calc p = p * 1 := (mul_one p).symm
        _ < p * (32 * p) := Nat.mul_lt_mul_of_pos_left (by omega) hp_prime.pos
        _ = 32 * p ^ 2 := by ring
    exact hp_lt.trans_le (hQ_def ▸ hlarge')
  obtain ⟨hn_ge2', hpE'⟩ := finrank_ge_two_of_p_lt_sqrt p E hp_lt_sqrt
  have hn_ge2 : 2 ≤ n := hn_def ▸ hn_ge2'
  obtain ⟨E_step, hE_def⟩ : ∃ E_step : ℕ, E_step = p ^ (n - 1) := ⟨_, rfl⟩
  have hpE : p * E_step = Q := by rw [hE_def, hn_def, hQ_def]; exact hpE'
  have hE_pos : 0 < E_step := hE_def ▸ pow_pos hp_prime.pos _
  have hcoef_k : p + 4 * p ^ 2 < 4 * 8 * p ^ 2 := by
    have h1 : p < 28 * p ^ 2 :=
      calc p = p * 1 := (mul_one p).symm
        _ < p * (28 * p) := Nat.mul_lt_mul_of_pos_left (by omega) hp_prime.pos
        _ = 28 * p ^ 2 := by ring
    calc p + 4 * p ^ 2 < 28 * p ^ 2 + 4 * p ^ 2 := Nat.add_lt_add_right h1 _
      _ = 4 * 8 * p ^ 2 := by ring
  obtain ⟨L, M, hL_pos, _, h2M_le_E, hM_lt_Q, hdim, hMN_bound⟩ :=
    exists_stepanov_params (k_deg := 4) (c_drop := 8) (c_deg := 2)
      hp2 (by decide) hpE hlarge' hcoef_k
  obtain ⟨x₀, hx₀⟩ := exists_trace_ne_zero p E
  have h1_le_sqrtQ : (1 : ℝ) ≤ Real.sqrt Q :=
    Real.one_le_sqrt.mpr (by rw [hQ_def]; exact_mod_cast (Fintype.card_pos (α := E)))
  have hfiber_bound : ∀ c : ZMod p,
      ((#{x : E | Algebra.trace (ZMod p) E (x + a * x⁻¹) = c} : ℕ) : ℝ) ≤
        (Fintype.card E : ℝ) / (p : ℝ) + 61 * Real.sqrt Q := by
    intro c
    let γ_c : E := (c * (Algebra.trace (ZMod p) E x₀)⁻¹) • x₀
    have htr_γ : Algebra.trace (ZMod p) E γ_c = c := by
      simp only [γ_c, LinearMap.map_smul, smul_eq_mul, inv_mul_cancel_right₀ hx₀]
    let Ac : E[X] := X ^ 2 - C γ_c * X + C a
    have hAc_deg : Ac.natDegree ≤ 2 := by
      dsimp only [Ac]
      rw [sub_eq_add_neg]
      refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
      rw [natDegree_neg]
      exact (natDegree_C_mul_le _ _).trans (by simp)
    have hAc_c0 : Ac.coeff 0 = a := by simp [Ac]
    let Gc : E[X] := ∑ i ∈ range n, Ac ^ (p ^ i) * X ^ (E_step - p ^ i)
    have hGc_c0 : Gc.coeff 0 = a ^ E_step := by
      dsimp only [Gc]
      rw [coeff_finset_sum, sum_eq_single (n - 1)]
      · have hexp0 : E_step - p ^ (n - 1) = 0 := by rw [hE_def]; exact Nat.sub_self _
        rw [hexp0, pow_zero, mul_one, coeff_zero_eq_eval_zero, eval_pow,
          ← coeff_zero_eq_eval_zero, hAc_c0, ← hE_def]
      · intro i hi hi_ne
        have hi_lt : i < n - 1 := by have := mem_range.mp hi; omega
        have hpos_exp : 1 ≤ E_step - p ^ i := by
          have : p ^ i < E_step := hE_def ▸ Nat.pow_lt_pow_right (by omega) hi_lt
          omega
        rw [coeff_zero_eq_eval_zero, eval_mul, eval_X_pow,
          zero_pow (by omega), mul_zero]
      · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot
    have hGc_c0_ne : Gc.coeff 0 ≠ 0 := hGc_c0 ▸ pow_ne_zero _ ha
    have hGc_deg : Gc.natDegree ≤ 2 * E_step := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
      have hpi_le : p ^ i ≤ E_step :=
        hE_def ▸ Nat.pow_le_pow_right (by omega) (by have := mem_range.mp hi; omega)
      have h1 : (Ac ^ (p ^ i)).natDegree ≤ p ^ i * 2 :=
        natDegree_pow_le.trans (Nat.mul_le_mul_left _ hAc_deg)
      have h2 : ((X : E[X]) ^ (E_step - p ^ i)).natDegree ≤ E_step - p ^ i := by
        rw [natDegree_X_pow]
      have htot := natDegree_mul_le_local h1 h2
      omega
    have hGc_zero : ∀ x : E, x ≠ 0 →
        Algebra.trace (ZMod p) E (x + a * x⁻¹) = c → Gc.eval x = 0 := by
      intro x hx0 hxc
      have hAc_div : Ac.eval x * x⁻¹ = (x + a * x⁻¹) - γ_c := by
        dsimp only [Ac]
        simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_C, eval_X]
        field_simp [hx0]
        ring
      have htr0 : Algebra.trace (ZMod p) E (Ac.eval x * x⁻¹) = 0 := by
        rw [hAc_div, map_sub, hxc, htr_γ, sub_self]
      have hpow_sum := FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) E (Ac.eval x * x⁻¹)
      rw [htr0, map_zero, Nat.card_zmod, ← hn_def] at hpow_sum
      have hmul_xE : x ^ E_step * ∑ i ∈ range n, (Ac.eval x * x⁻¹) ^ (p ^ i) = 0 := by
        rw [← hpow_sum, mul_zero]
      rw [mul_sum] at hmul_xE
      dsimp only [Gc]
      rw [← coe_evalRingHom, map_sum (evalRingHom x), ← hmul_xE]
      simp only [coe_evalRingHom]
      refine sum_congr rfl fun i hi => ?_
      have hpi_le : p ^ i ≤ E_step :=
        hE_def ▸ Nat.pow_le_pow_right (by omega) (by have := mem_range.mp hi; omega)
      have hx_split : x ^ E_step = x ^ (E_step - p ^ i) * x ^ (p ^ i) := by
        rw [← pow_add, Nat.sub_add_cancel hpi_le]
      rw [eval_mul, eval_pow, eval_pow, eval_X, mul_pow, inv_pow, hx_split]
      have hx_pi_ne : x ^ (p ^ i) ≠ 0 := pow_ne_zero _ hx0
      calc (Ac.eval x) ^ (p ^ i) * x ^ (E_step - p ^ i)
          = x ^ (E_step - p ^ i) * (x ^ (p ^ i) * (x ^ (p ^ i))⁻¹) * (Ac.eval x) ^ (p ^ i) := by
              rw [mul_inv_cancel₀ hx_pi_ne, mul_one, mul_comm]
        _ = x ^ (E_step - p ^ i) * x ^ (p ^ i) * ((Ac.eval x) ^ (p ^ i) * (x ^ (p ^ i))⁻¹) := by
              ring
    have hGc_hd : ∀ b, 1 ≤ b → b < M →
        ∃ Z : E[X], hasseDeriv b Gc = X ^ (E_step - 2 * b) * Z ∧ Z.natDegree ≤ 4 * b := by
      intro b hb1 hbM
      dsimp only [Gc]
      rw [map_sum]
      obtain ⟨_, Z, hZ_eq, hZ_deg⟩ := exists_sum_poly_decomp_le (range n)
        (fun i => hasseDeriv b (Ac ^ (p ^ i) * (X : E[X]) ^ (E_step - p ^ i)))
        (0 : E[X]) (X ^ (E_step - 2 * b)) (4 * b) fun i hi => by
        have hi_lt : i < n := mem_range.mp hi
        have hexp_E : E_step = p ^ i * p ^ (n - 1 - i) := by
          rw [hE_def, ← pow_add, show i + (n - 1 - i) = n - 1 by omega]
        have hfac_pow : Ac ^ (p ^ i) * (X : E[X]) ^ (E_step - p ^ i) =
            (Ac * X ^ (p ^ (n - 1 - i) - 1)) ^ (p ^ i) := by
          rw [mul_pow, ← pow_mul]
          congr 2
          calc E_step - p ^ i
              = p ^ i * p ^ (n - 1 - i) - p ^ i * 1 := by rw [hexp_E, mul_one]
            _ = p ^ i * (p ^ (n - 1 - i) - 1) := (Nat.mul_sub_left_distrib _ _ _).symm
            _ = (p ^ (n - 1 - i) - 1) * p ^ i := Nat.mul_comm _ _
        rw [hfac_pow, Polynomial.hasseDeriv_pow_char_pow]
        split_ifs with hdiv
        · obtain ⟨s, hs_eq⟩ := hdiv
          have hs_pos : 1 ≤ s := by
            rcases s with _ | s
            · omega
            · exact Nat.succ_pos s
          have h2s_lt : 2 * s < p ^ (n - 1 - i) := by
            have hmul_lt : p ^ i * (2 * s) < p ^ i * p ^ (n - 1 - i) := by
              calc p ^ i * (2 * s) = 2 * b := by rw [hs_eq]; ring
                _ < 2 * M := Nat.mul_lt_mul_of_pos_left hbM (by decide)
                _ ≤ E_step := h2M_le_E
                _ = p ^ i * p ^ (n - 1 - i) := hexp_E
            exact lt_of_mul_lt_mul_left hmul_lt (Nat.zero_le _)
          have hdiv_s : b / p ^ i = s := by
            rw [hs_eq, Nat.mul_div_cancel_left s (pow_pos hp_prime.pos i)]
          rw [hdiv_s]
          let Ni := p ^ (n - 1 - i) - 1
          have hs_le_Ni : s ≤ Ni := by dsimp only [Ni]; omega
          have hhd_inner : ∃ W : E[X],
              hasseDeriv s (Ac * X ^ Ni) = X ^ (Ni - s) * W ∧ W.natDegree ≤ 2 + s := by
            rw [hasseDeriv_mul]
            obtain ⟨_, W, hW_eq, hW_deg⟩ := exists_sum_poly_decomp_le (antidiagonal s)
              (fun uv => hasseDeriv uv.fst Ac * hasseDeriv uv.snd ((X : E[X]) ^ Ni))
              (0 : E[X]) (X ^ (Ni - s)) (2 + s) fun uv huv => by
              rw [mem_antidiagonal] at huv
              have hexp_split : Ni - uv.snd = (Ni - s) + uv.fst := by omega
              refine ⟨0, hasseDeriv uv.fst Ac * C ((Ni.choose uv.snd : ℕ) : E) * X ^ uv.fst,
                ?_, ?_⟩
              · rw [zero_mul, zero_add, hasseDeriv_X_pow_local, hexp_split, pow_add]; ring
              · have hd1 : (hasseDeriv uv.fst Ac).natDegree ≤ 2 :=
                  (natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans hAc_deg)
                have hd2 : (hasseDeriv uv.fst Ac * C ((Ni.choose uv.snd : ℕ) : E)).natDegree ≤ 2 :=
                  (natDegree_mul_C_le _ _).trans hd1
                have hd3 : ((X : E[X]) ^ uv.fst).natDegree ≤ s := by rw [natDegree_X_pow]; omega
                exact natDegree_mul_le_local hd2 hd3
            exact ⟨W, by simpa only [zero_mul, zero_add] using hW_eq, hW_deg⟩
          obtain ⟨W, hW_eq, hW_deg⟩ := hhd_inner
          have hpi_le_b : p ^ i ≤ b := by rw [hs_eq]; exact Nat.le_mul_of_pos_right _ hs_pos
          refine ⟨0, X ^ (b - p ^ i) * W ^ (p ^ i), ?_, ?_⟩
          · have hexp_tot : (Ni - s) * p ^ i = (E_step - 2 * b) + (b - p ^ i) := by
              have h1 : (Ni - s) * p ^ i = E_step - p ^ i - b := by
                dsimp only [Ni]
                calc (p ^ (n - 1 - i) - 1 - s) * p ^ i
                    = p ^ i * (p ^ (n - 1 - i) - 1 - s) := Nat.mul_comm _ _
                  _ = p ^ i * (p ^ (n - 1 - i) - 1) - p ^ i * s := Nat.mul_sub_left_distrib _ _ _
                  _ = p ^ i * p ^ (n - 1 - i) - p ^ i * 1 - p ^ i * s := by
                      rw [Nat.mul_sub_left_distrib]
                  _ = E_step - p ^ i - b := by rw [mul_one, ← hexp_E, ← hs_eq]
              have h2b_le : 2 * b ≤ E_step := (Nat.mul_le_mul_left 2 hbM.le).trans h2M_le_E
              rw [h1]
              clear * - h2b_le hpi_le_b
              omega
            rw [zero_mul, zero_add, hW_eq, mul_pow, ← pow_mul, hexp_tot, pow_add]
            ring
          · have hd1 : ((X : E[X]) ^ (b - p ^ i)).natDegree ≤ b - p ^ i := by rw [natDegree_X_pow]
            have hd2 : (W ^ (p ^ i)).natDegree ≤ p ^ i * (2 + s) :=
              natDegree_pow_le.trans (Nat.mul_le_mul_left _ hW_deg)
            have hsum : (b - p ^ i) + p ^ i * (2 + s) ≤ 4 * b := by
              have : p ^ i * (2 + s) = 2 * p ^ i + b := by rw [hs_eq]; ring
              omega
            exact (natDegree_mul_le_local hd1 hd2).trans hsum
        · exact ⟨0, 0, by simp, by simp⟩
      exact ⟨Z, by simpa only [zero_mul, zero_add] using hZ_eq, hZ_deg⟩
    have hpow_hd := hasseDeriv_pow_decomp Gc (X : E[X]) (M := M) (step := E_step) (c_sub := 2)
      (c_deg := 4) h2M_le_E hGc_hd
    let basisK (e : Fin p) (j : Fin E_step) : E[X] :=
      X ^ (e.val * E_step + j.val) * Gc ^ (p - 1 - e.val)
    have hbasis_hd : ∀ (m : Fin M) (e : Fin p) (j : Fin E_step),
        ∃ R W : E[X],
          hasseDeriv m.val (basisK e j) =
            Gc * R + (X : E[X]) ^ ((p - 1) * E_step - 2 * m.val) * W ∧
          W.natDegree < E_step + 4 * M := by
      intro m e j
      dsimp only [basisK]
      rw [hasseDeriv_mul]
      obtain ⟨R, W, hRW, hW_le⟩ := exists_sum_poly_decomp_le (antidiagonal m.val)
        (fun uv => hasseDeriv uv.fst ((X : E[X]) ^ (e.val * E_step + j.val)) *
          hasseDeriv uv.snd (Gc ^ (p - 1 - e.val)))
        Gc ((X : E[X]) ^ ((p - 1) * E_step - 2 * m.val)) (E_step + 4 * M - 1) fun uv huv => by
        rw [mem_antidiagonal] at huv
        let degX := e.val * E_step + j.val
        by_cases huv1_le : uv.fst ≤ degX
        · obtain ⟨Rv, Wv, hRWv, hWv_deg⟩ :=
            hpow_hd (p - 1 - e.val) (by have := m.isLt; omega : uv.snd < M)
          by_cases he_top : e.val = p - 1 ∧ 1 ≤ uv.snd
          · refine ⟨0, 0, ?_, by simp only [natDegree_zero]; exact Nat.zero_le _⟩
            rw [he_top.1, Nat.sub_self, pow_zero,
              hasseDeriv_apply_one _ (by omega : 0 < uv.snd), mul_zero, mul_zero, mul_zero,
              add_zero]
          · have h2v_le : 2 * uv.snd ≤ (p - 1 - e.val) * E_step := by
              by_cases hv0 : uv.snd = 0
              · simp [hv0]
              · have he_lt : 1 ≤ p - 1 - e.val := by
                  have := e.isLt
                  by_contra hnot
                  exact he_top ⟨by omega, by omega⟩
                calc 2 * uv.snd ≤ 2 * M := Nat.mul_le_mul_left 2 (by have := m.isLt; omega)
                  _ ≤ 1 * E_step := by simpa only [one_mul] using h2M_le_E
                  _ ≤ (p - 1 - e.val) * E_step := Nat.mul_le_mul_right E_step he_lt
            have hexp_comb : (degX - uv.fst) + ((p - 1 - e.val) * E_step - 2 * uv.snd) =
                ((p - 1) * E_step - 2 * m.val) + (j.val + uv.fst) := by
              have hp1E : e.val * E_step + (p - 1 - e.val) * E_step = (p - 1) * E_step := by
                rw [← add_mul, Nat.add_sub_of_le (by have := e.isLt; omega)]
              have h2m_le : 2 * m.val ≤ (p - 1) * E_step := by
                calc 2 * m.val ≤ 2 * M := Nat.mul_le_mul_left 2 m.isLt.le
                  _ ≤ 1 * E_step := by simpa only [one_mul] using h2M_le_E
                  _ ≤ (p - 1) * E_step := Nat.mul_le_mul_right E_step (by omega)
              dsimp only [degX] at huv1_le ⊢
              clear * - huv huv1_le h2v_le hp1E h2m_le
              omega
            refine ⟨C ((degX.choose uv.fst : ℕ) : E) * X ^ (degX - uv.fst) * Rv,
              C ((degX.choose uv.fst : ℕ) : E) * X ^ (j.val + uv.fst) * Wv, ?_, ?_⟩
            · rw [hasseDeriv_X_pow_local, hRWv]
              calc C ((degX.choose uv.fst : ℕ) : E) * X ^ (degX - uv.fst) *
                    (Gc * Rv + X ^ ((p - 1 - e.val) * E_step - 2 * uv.snd) * Wv)
                  = Gc * (C ((degX.choose uv.fst : ℕ) : E) * X ^ (degX - uv.fst) * Rv) +
                      C ((degX.choose uv.fst : ℕ) : E) *
                        (X ^ (degX - uv.fst) *
                          X ^ ((p - 1 - e.val) * E_step - 2 * uv.snd)) * Wv := by ring
                _ = _ := by rw [← pow_add, hexp_comb, pow_add]; ring
            · have hdC : (C ((degX.choose uv.fst : ℕ) : E) * X ^ (j.val + uv.fst)).natDegree ≤
                  j.val + uv.fst := natDegree_C_mul_X_pow_le _ _
              have hj_lt : j.val < E_step := j.isLt
              have hm_lt : m.val < M := m.isLt
              exact (natDegree_mul_le_local hdC hWv_deg).trans (by omega)
        · have hdeg_lt : ((X : E[X]) ^ degX).natDegree < uv.fst := by rw [natDegree_X_pow]; omega
          refine ⟨0, 0, ?_, by simp only [natDegree_zero]; exact Nat.zero_le _⟩
          rw [hasseDeriv_eq_zero_of_lt_natDegree _ _ hdeg_lt, zero_mul, mul_zero, mul_zero,
            add_zero]
      exact ⟨R, W, hRW, hW_le.trans_lt (by omega)⟩
    obtain ⟨A, hA_ne, hA_deg, hP_van⟩ :=
      exists_stepanov_aux_poly hL_pos (hQ_def ▸ hM_lt_Q) hdim
        Gc X (fun m => (p - 1) * E_step - 2 * m.val) basisK hbasis_hd
    let termP (ej : Fin p × Fin E_step) : E[X] :=
      expand E (Fintype.card E) (A ej.fst ej.snd) * basisK ej.fst ej.snd
    let P_tot : E[X] := ∑ e : Fin p, ∑ j : Fin E_step, termP (e, j)
    have hP_ne : P_tot ≠ 0 := by
      refine sum_prod_ne_zero_of_unique_coeff A termP hA_ne
        (fun e j hA0 => by simp [termP, hA0]) fun nzSet hnz_def hnz_ne => ?_
      have hex_k : ∀ ej : Fin p × Fin E_step, A ej.fst ej.snd ≠ 0 →
          ∃ k : ℕ, (A ej.fst ej.snd).coeff k ≠ 0 := by
        intro ej hne
        by_contra! hall
        exact hne (by ext k; exact hall k)
      let kMin (ej : Fin p × Fin E_step) : ℕ :=
        if h : A ej.fst ej.snd ≠ 0 then Nat.find (hex_k ej h) else 0
      let expVal (ej : Fin p × Fin E_step) : ℕ :=
        kMin ej * Q + ej.fst.val * E_step + ej.snd.val
      obtain ⟨u_min, hu_min_mem, hu_min_le⟩ := exists_min_image nzSet expVal hnz_ne
      have hcoeff_below : ∀ u ∈ nzSet, ∀ m < expVal u, (termP u).coeff m = 0 := by
        intro u hu m hm
        have hAu_ne : A u.fst u.snd ≠ 0 := by
          rw [hnz_def, mem_filter] at hu; exact hu.2
        dsimp only [termP, basisK]
        rw [← mul_assoc _ (X ^ _), mul_comm (expand E _ _), mul_assoc, coeff_X_pow_mul']
        split_ifs with hle_m
        · rw [coeff_mul]
          refine sum_eq_zero fun ab hab => ?_
          rw [mem_antidiagonal] at hab
          have hcard_pos : 0 < Fintype.card E := Fintype.card_pos
          rw [coeff_expand hcard_pos]
          split_ifs with hQ_dvd
          · obtain ⟨k, hk_eq⟩ := hQ_dvd
            rw [hk_eq, Nat.mul_div_cancel_left _ hcard_pos]
            have hk_lt : k < kMin u := by
              rw [← hQ_def] at hk_eq
              dsimp only [expVal] at hm
              have hqk : k * Q ≤ m - (u.fst.val * E_step + u.snd.val) := by
                rw [mul_comm k Q, ← hk_eq]
                omega
              have hlt_q : k * Q < kMin u * Q := by omega
              exact lt_of_mul_lt_mul_right hlt_q (Nat.zero_le Q)
            have hk_zero : (A u.fst u.snd).coeff k = 0 := by
              dsimp only [kMin] at hk_lt
              rw [dite_eq_left hAu_ne] at hk_lt
              exact not_not.mp (Nat.find_min (hex_k u hAu_ne) hk_lt)
            rw [hk_zero, zero_mul]
          · rw [zero_mul]
        · rfl
      have hexp_inj : ∀ u₁ ∈ nzSet, ∀ u₂ ∈ nzSet, expVal u₁ = expVal u₂ → u₁ = u₂ := by
        intro u₁ _ u₂ _ heq
        dsimp only [expVal] at heq
        have hlt1 : u₁.fst.val * E_step + u₁.snd.val < Q :=
          hpE ▸ mul_add_lt_mul u₁.fst.isLt u₁.snd.isLt
        have hlt2 : u₂.fst.val * E_step + u₂.snd.val < Q :=
          hpE ▸ mul_add_lt_mul u₂.fst.isLt u₂.snd.isLt
        have hmod_eq : u₁.fst.val * E_step + u₁.snd.val = u₂.fst.val * E_step + u₂.snd.val := by
          have h1 : (kMin u₁ * Q + (u₁.fst.val * E_step + u₁.snd.val)) % Q =
              (kMin u₂ * Q + (u₂.fst.val * E_step + u₂.snd.val)) % Q := by
            rw [← add_assoc, ← add_assoc, heq]
          rwa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt1,
            Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt2] at h1
        have hj_eq : u₁.snd.val = u₂.snd.val := by
          have h1 : (u₁.fst.val * E_step + u₁.snd.val) % E_step =
              (u₂.fst.val * E_step + u₂.snd.val) % E_step :=
            congrArg (· % E_step) hmod_eq
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u₁.snd.isLt,
            Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u₂.snd.isLt] at h1
          exact h1
        have he_eq : u₁.fst.val = u₂.fst.val :=
          Nat.eq_of_mul_eq_mul_right hE_pos (by omega)
        exact Prod.ext (Fin.ext he_eq) (Fin.ext hj_eq)
      have hcoeff_min_ne : (termP u_min).coeff (expVal u_min) ≠ 0 := by
        have hAu_ne : A u_min.fst u_min.snd ≠ 0 := by
          rw [hnz_def, mem_filter] at hu_min_mem; exact hu_min_mem.2
        have hk_spec : (A u_min.fst u_min.snd).coeff (kMin u_min) ≠ 0 := by
          dsimp only [kMin]
          rw [dite_eq_left hAu_ne]
          exact Nat.find_spec (hex_k u_min hAu_ne)
        dsimp only [termP, basisK, expVal]
        rw [← mul_assoc _ (X ^ _), mul_comm (expand E _ _), mul_assoc, coeff_X_pow_mul']
        have hle_self : u_min.fst.val * E_step + u_min.snd.val ≤
            kMin u_min * Q + u_min.fst.val * E_step + u_min.snd.val := by omega
        rw [ite_eq_left hle_self]
        have hsub_eq : kMin u_min * Q + u_min.fst.val * E_step + u_min.snd.val -
            (u_min.fst.val * E_step + u_min.snd.val) = kMin u_min * Q := by omega
        rw [hsub_eq, coeff_mul, sum_eq_single (kMin u_min * Q, 0)]
        · have hcard_pos : 0 < Fintype.card E := Fintype.card_pos
          have hdvd_self : Fintype.card E ∣ kMin u_min * Q :=
            ⟨kMin u_min, by rw [← hQ_def, Nat.mul_comm]⟩
          have hdiv_self : kMin u_min * Q / Fintype.card E = kMin u_min := by
            rw [← hQ_def, Nat.mul_div_cancel _ (hQ_def ▸ hcard_pos)]
          rw [coeff_expand hcard_pos, ite_eq_left hdvd_self, hdiv_self,
            coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero]
          exact mul_ne_zero hk_spec (pow_ne_zero _ hGc_c0_ne)
        · intro ab hab hne_ab
          rw [mem_antidiagonal] at hab
          have hcard_pos : 0 < Fintype.card E := Fintype.card_pos
          rw [coeff_expand hcard_pos]
          split_ifs with hQdvd
          · obtain ⟨k, hk_eq⟩ := hQdvd
            rw [hk_eq, Nat.mul_div_cancel_left _ hcard_pos]
            have hk_lt : k < kMin u_min := by
              rw [← hQ_def] at hk_eq
              by_contra hge
              have hab1_ge : kMin u_min * Q ≤ ab.fst := by
                rw [hk_eq, mul_comm Q k]
                exact Nat.mul_le_mul_right Q (by omega)
              exact hne_ab (Prod.ext (by omega) (by omega))
            have hk0 : (A u_min.fst u_min.snd).coeff k = 0 := by
              dsimp only [kMin] at hk_lt
              rw [dite_eq_left hAu_ne] at hk_lt
              exact not_not.mp (Nat.find_min (hex_k u_min hAu_ne) hk_lt)
            rw [hk0, zero_mul]
          · rw [zero_mul]
        · intro hnot; exact absurd (mem_antidiagonal.mpr (Nat.add_zero (kMin u_min * Q))) hnot
      refine ⟨u_min, hu_min_mem, expVal u_min, hcoeff_min_ne, fun u hu hne_u => ?_⟩
      exact hcoeff_below u hu (expVal u_min) (lt_of_le_of_ne (hu_min_le u hu) fun heq =>
        hne_u (hexp_inj u hu u_min hu_min_mem heq.symm))
    have hP_deg_le : P_tot.natDegree ≤ L * Q + 2 * Q := by
      dsimp only [P_tot]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun e _ =>
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      have h1 : (expand E (Fintype.card E) (A e j)).natDegree ≤ (L - 1) * Q := by
        rw [natDegree_expand, ← hQ_def]
        exact Nat.mul_le_mul_right Q (Nat.le_sub_one_of_lt (hA_deg e j))
      have h2 : (basisK e j).natDegree ≤ 2 * Q := by
        dsimp only [basisK]
        have hx : ((X : E[X]) ^ (e.val * E_step + j.val)).natDegree ≤ e.val * E_step + j.val := by
          rw [natDegree_X_pow]
        have hg : (Gc ^ (p - 1 - e.val)).natDegree ≤ (p - 1 - e.val) * (2 * E_step) :=
          natDegree_pow_le.trans (Nat.mul_le_mul_left _ hGc_deg)
        have htot := natDegree_mul_le_local hx hg
        have he_le : e.val ≤ p - 1 := by have := e.isLt; omega
        have hj_lt : j.val < E_step := j.isLt
        have hcomb :
            e.val * E_step + j.val + (p - 1 - e.val) * (2 * E_step) ≤ 2 * (p * E_step) := by
          calc e.val * E_step + j.val + (p - 1 - e.val) * (2 * E_step)
              ≤ (e.val + 2 * (p - 1 - e.val)) * E_step + E_step := by
                have hlin : e.val * E_step + (p - 1 - e.val) * (2 * E_step) =
                    (e.val + 2 * (p - 1 - e.val)) * E_step := by ring
                rw [add_right_comm, hlin]
                exact Nat.add_le_add_left (le_of_lt hj_lt) _
            _ = (e.val + 2 * (p - 1 - e.val) + 1) * E_step := by ring
            _ ≤ (2 * p) * E_step := Nat.mul_le_mul_right E_step (by omega)
            _ = 2 * (p * E_step) := by ring
        exact htot.trans (hpE ▸ hcomb)
      have htot := natDegree_mul_le_local h1 h2
      have hL1 : (L - 1) * Q + Q = L * Q := by
        rw [← add_one_mul, Nat.sub_add_cancel hL_pos]
      calc (termP (e, j)).natDegree
          ≤ (L - 1) * Q + 2 * Q := htot
        _ = ((L - 1) * Q + Q) + Q := by ring
        _ ≤ L * Q + 2 * Q := by rw [hL1]; omega
    let Sc_nz : Finset E := {x : E | x ≠ 0 ∧ Algebra.trace (ZMod p) E (x + a * x⁻¹) = c}
    have hM_card : M * #Sc_nz ≤ L * Q + 2 * Q :=
      (mul_card_le_natDegree_of_hasseDeriv_eval_eq_zero hP_ne fun x hx b hb => by
        obtain ⟨_, hx0, htr⟩ := mem_filter.mp hx
        exact hP_van x (hGc_zero x hx0 htr) b hb).trans hP_deg_le
    have hSc_nz_le : (#Sc_nz : ℝ) ≤ (Q : ℝ) / (p : ℝ) + 60 * Real.sqrt Q := by
      simpa only [show (8 + 2 : ℕ) = 10 from rfl, Nat.cast_ofNat,
        show (6 : ℝ) * 10 * Real.sqrt Q = 60 * Real.sqrt Q by ring] using hMN_bound #Sc_nz hM_card
    have hcard_full_le : #{x : E | Algebra.trace (ZMod p) E (x + a * x⁻¹) = c} ≤ #Sc_nz + 1 := by
      have hsub : ({x : E | Algebra.trace (ZMod p) E (x + a * x⁻¹) = c} : Finset E) ⊆
          insert 0 Sc_nz := by
        intro x hx
        by_cases hx0 : x = 0
        · subst hx0; exact mem_insert_self 0 Sc_nz
        · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hx0, (mem_filter.mp hx).2⟩)
      exact (card_le_card hsub).trans (card_insert_le 0 Sc_nz)
    have hcast_full :
        ((#{x : E | Algebra.trace (ZMod p) E (x + a * x⁻¹) = c} : ℕ) : ℝ) ≤ (#Sc_nz : ℝ) + 1 := by
      exact_mod_cast hcard_full_le
    rw [← hQ_def]
    linarith only [hcast_full, hSc_nz_le, h1_le_sqrtQ]
  have hnorm_E := norm_sum_stdAddChar_fiber_le
    (fun x : E => Algebra.trace (ZMod p) E (x + a * x⁻¹)) hfiber_bound
  have hkloost_eq :
      kloostermanSum (traceAddChar p E) 1 a =
        (∑ x : E, ZMod.stdAddChar (Algebra.trace (ZMod p) E (x + a * x⁻¹))) - 1 := by
    rw [← kloostermanSum_one_eq_sum_ite]
    have h0 : traceAddChar p E ((0 : E) + a * (0 : E)⁻¹) = 1 := by simp [traceAddChar]
    rw [← add_sum_erase univ _ (mem_univ (0 : E)), ite_eq_left rfl, zero_add]
    have hsum_er :
        (∑ x ∈ univ.erase (0 : E),
            if x = 0 then (0 : ℂ) else traceAddChar p E (x + a * x⁻¹)) =
          ∑ x ∈ univ.erase (0 : E), traceAddChar p E (x + a * x⁻¹) :=
      sum_congr rfl fun x hx => ite_eq_right (mem_erase.mp hx).1
    rw [hsum_er, sum_erase_eq_sub (mem_univ (0 : E)), h0]
    rfl
  have h1_le_pQ : (1 : ℝ) ≤ (p : ℝ) * Real.sqrt Q :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hp_prime.one_lt.le) h1_le_sqrtQ
  rw [hkloost_eq, ← hQ_def]
  calc ‖(∑ x : E, ZMod.stdAddChar (Algebra.trace (ZMod p) E (x + a * x⁻¹))) - 1‖
      ≤ ‖∑ x : E, ZMod.stdAddChar (Algebra.trace (ZMod p) E (x + a * x⁻¹))‖ + ‖(1 : ℂ)‖ :=
        norm_sub_le _ _
    _ ≤ (p : ℝ) * (61 * Real.sqrt Q) + 1 := add_le_add hnorm_E (by simp)
    _ ≤ 62 * (p : ℝ) * Real.sqrt Q := by linarith only [h1_le_pQ]

end StepanovCoarse

section NewtonRecurrence

/-- Linear factorization of any monic degree-`D` polynomial over an algebraically closed field. -/
private theorem exists_algClosed_linear_factors {K : Type*} [Field K] [IsAlgClosed K] :
    ∀ (D : ℕ) (P : K[X]), P.Monic → P.natDegree = D →
      ∃ α : Fin D → K, P = ∏ i : Fin D, (X - C (α i)) ∧
        ∀ m : ℕ, (P.roots.map (· ^ m)).sum = ∑ i : Fin D, (α i) ^ m
  | 0, P, hmon, hdeg => by
    have hP1 : P = 1 := eq_one_of_monic_natDegree_zero hmon hdeg
    refine ⟨Fin.elim0, by rw [hP1, Fin.prod_univ_zero], fun m => ?_⟩
    simp [hP1]
  | D + 1, P, hmon, hdeg => by
    have hdeg_ne : P.degree ≠ 0 := by
      rw [degree_eq_natDegree hmon.ne_zero, hdeg]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero D)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P hdeg_ne
    obtain ⟨Q, hPQ⟩ := dvd_iff_isRoot.mpr hr
    have hX_mon : (X - C r : K[X]).Monic := monic_X_sub_C r
    have hQ_ne : Q ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hPQ
      exact hmon.ne_zero hPQ
    have hQ_mon : Q.Monic := by
      rw [Monic]
      have hlc : (X - C r).leadingCoeff * Q.leadingCoeff = P.leadingCoeff := by
        rw [← leadingCoeff_mul, ← hPQ]
      simpa only [hX_mon.leadingCoeff, one_mul, hmon.leadingCoeff] using hlc
    have hQ_deg : Q.natDegree = D := by
      have hd := congrArg natDegree hPQ
      rw [natDegree_mul hX_mon.ne_zero hQ_ne, natDegree_X_sub_C, hdeg] at hd
      omega
    obtain ⟨α', hQ_eq, hQ_sum⟩ := exists_algClosed_linear_factors D Q hQ_mon hQ_deg
    refine ⟨@Fin.cons D (fun _ => K) r α', ?_, fun m => ?_⟩
    · rw [Fin.prod_univ_succ, Fin.cons_zero]
      have htail :
          (∏ i : Fin D, (X - C ((@Fin.cons D (fun _ => K) r α') i.succ))) =
            ∏ i : Fin D, (X - C (α' i)) :=
        prod_congr rfl fun i _ => by rw [Fin.cons_succ]
      rw [htail, ← hQ_eq]
      exact hPQ
    · rw [hPQ, roots_mul (mul_ne_zero hX_mon.ne_zero hQ_ne), roots_X_sub_C,
        Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
        hQ_sum m, Fin.sum_univ_succ, Fin.cons_zero]
      congr 1

/-- Universal Newton–Girard identity for `P = ∏ i : Fin D, (X - C (α i))` over any commutative
ring `R`: setting `c k = P.coeff (D - k)` for `k ≤ D` and `0` for `k > D`, for every `n ≥ 1`,
`(n : R) * c n + ∑ m ∈ Ico 1 (n + 1), (∑ i : Fin D, (α i) ^ m) * c (n - m) = 0`. -/
private theorem newton_vieta_identity {R : Type*} [CommRing R] :
    ∀ (D : ℕ) (α : Fin D → R) (n : ℕ), 1 ≤ n →
      let P : R[X] := ∏ i : Fin D, (X - C (α i))
      let c (k : ℕ) : R := if k ≤ D then P.coeff (D - k) else 0
      (n : R) * c n + ∑ m ∈ Ico 1 (n + 1), (∑ i : Fin D, (α i) ^ m) * c (n - m) = 0
  | 0, α, n, hn1 => by
    dsimp only
    have hn_not : ¬ (n ≤ 0) := by omega
    simp only [hn_not, ↓reduceIte, mul_zero, zero_add]
    refine sum_eq_zero fun m _ => ?_
    simp
  | D + 1, α, n, hn1 => by
    intro P c
    by_cases hnt : Nontrivial R
    swap
    · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
      exact Subsingleton.elim _ _
    have : Nontrivial R := hnt
    let β : R := α 0
    let α' : Fin D → R := fun i => α i.succ
    let P' : R[X] := ∏ i : Fin D, (X - C (α' i))
    let c' (k : ℕ) : R := if k ≤ D then P'.coeff (D - k) else 0
    have hP_eq : P = (X - C β) * P' := Fin.prod_univ_succ _
    have hP'_mon : P'.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (α' i)
    have hP'_deg : P'.natDegree = D := by
      rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (α' i)]
      simp_rw [natDegree_X_sub_C]
      simp
    have hc'_0 : c' 0 = 1 := by
      dsimp only [c']
      rw [ite_eq_left (Nat.zero_le D), Nat.sub_zero]
      exact hP'_deg ▸ hP'_mon.coeff_natDegree
    have hc_rec : ∀ k : ℕ, c k = c' k - if 1 ≤ k then β * c' (k - 1) else 0 := by
      intro k
      by_cases hk0 : k = 0
      · subst hk0
        dsimp only [c]
        have hP_mon : P.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (α i)
        have hP_deg : P.natDegree = D + 1 := by
          rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (α i)]
          simp_rw [natDegree_X_sub_C]
          simp
        have hP_top : P.coeff (D + 1) = 1 := hP_deg ▸ hP_mon.coeff_natDegree
        rw [ite_eq_left (Nat.zero_le (D + 1)), Nat.sub_zero, hP_top, hc'_0]
        norm_num
      · have hk1 : 1 ≤ k := by omega
        rw [ite_eq_left hk1]
        by_cases hk_le : k ≤ D + 1
        · dsimp only [c, c']
          rw [ite_eq_left hk_le]
          by_cases hk_top : k = D + 1
          · subst hk_top
            have hnotD : ¬ (D + 1 ≤ D) := by omega
            have hleD : D + 1 - 1 ≤ D := by omega
            rw [ite_eq_right hnotD, ite_eq_left hleD, Nat.sub_self, Nat.add_sub_cancel,
              Nat.sub_self, hP_eq, sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul]
          · have hkD : k ≤ D := by omega
            have hk1D : k - 1 ≤ D := by omega
            rw [ite_eq_left hkD, ite_eq_left hk1D, hP_eq, sub_mul, coeff_sub, coeff_C_mul]
            have hsub1 : D + 1 - k = (D - k) + 1 := by omega
            have hsub2 : D + 1 - k = D - (k - 1) := by omega
            rw [hsub1, coeff_X_mul, ← hsub1, hsub2]
        · have hnot1 : ¬ (k ≤ D) := by omega
          have hnot2 : ¬ (k - 1 ≤ D) := by omega
          dsimp only [c, c']
          simp only [hk_le, hnot1, hnot2, ↓reduceIte, mul_zero, sub_self]
    have ih : ∀ r : ℕ, 1 ≤ r →
        (r : R) * c' r + ∑ m ∈ Ico 1 (r + 1), (∑ i : Fin D, (α' i) ^ m) * c' (r - m) = 0 :=
      fun r hr => newton_vieta_identity D α' r hr
    have hpow_split : ∀ m : ℕ, (∑ i : Fin (D + 1), (α i) ^ m) = β ^ m + ∑ i : Fin D, (α' i) ^ m :=
      fun m => Fin.sum_univ_succ _
    simp_rw [hpow_split]
    have hIco_split : Ico 1 (n + 1) = insert n (Ico 1 n) := by
      ext m
      simp only [mem_Ico, mem_insert]
      omega
    have hn_not_mem : n ∉ Ico 1 n := by simp
    rw [hIco_split, sum_insert hn_not_mem, Nat.sub_self]
    have hc_0 : c 0 = 1 := by
      rw [hc_rec 0, hc'_0]
      norm_num
    rw [hc_0, mul_one, hc_rec n, ite_eq_left hn1]
    have hrest :
        (∑ x ∈ Ico 1 n, (β ^ x + ∑ i : Fin D, (α' i) ^ x) * c (n - x)) =
          (∑ x ∈ Ico 1 n, (∑ i : Fin D, (α' i) ^ x) * c' (n - x)) -
            β * (∑ x ∈ Ico 1 n, (∑ i : Fin D, (α' i) ^ x) * c' (n - 1 - x)) +
            (∑ x ∈ Ico 1 n, β ^ x * c' (n - x)) -
            (∑ x ∈ Ico 1 n, β ^ (x + 1) * c' (n - 1 - x)) := by
      have hcongr : ∀ x ∈ Ico 1 n,
          (β ^ x + ∑ i : Fin D, (α' i) ^ x) * c (n - x) =
            (∑ i : Fin D, (α' i) ^ x) * c' (n - x) -
              β * ((∑ i : Fin D, (α' i) ^ x) * c' (n - 1 - x)) +
              β ^ x * c' (n - x) -
              β ^ (x + 1) * c' (n - 1 - x) := by
        intro x hx
        have hx_lt : x < n := (mem_Ico.mp hx).2
        have hnx1 : 1 ≤ n - x := by omega
        have hsub_eq : n - x - 1 = n - 1 - x := by omega
        rw [hc_rec (n - x), ite_eq_left hnx1, hsub_eq, pow_succ]
        ring
      rw [sum_congr rfl hcongr, sum_sub_distrib, sum_add_distrib, sum_sub_distrib, mul_sum]
    rw [hrest]
    have hsum1 :
        (∑ i : Fin D, (α' i) ^ n) + (∑ x ∈ Ico 1 n, (∑ i : Fin D, (α' i) ^ x) * c' (n - x)) =
          -(n : R) * c' n := by
      have h := ih n hn1
      rw [hIco_split, sum_insert hn_not_mem, Nat.sub_self, hc'_0, mul_one] at h
      linear_combination h
    have hsum2 :
        (∑ x ∈ Ico 1 n, (∑ i : Fin D, (α' i) ^ x) * c' (n - 1 - x)) =
          -(((n - 1 : ℕ) : R) * c' (n - 1)) := by
      by_cases hn2 : 2 ≤ n
      · have h := ih (n - 1) (by omega)
        have htop : n - 1 + 1 = n := by omega
        rw [htop] at h
        linear_combination h
      · have hn_eq1 : n = 1 := by omega
        subst hn_eq1
        simp
    have htele :
        β ^ n + (∑ x ∈ Ico 1 n, β ^ x * c' (n - x)) -
            (∑ x ∈ Ico 1 n, β ^ (x + 1) * c' (n - 1 - x)) =
          β * c' (n - 1) := by
      by_cases hn2 : 2 ≤ n
      · have hshift :
            (∑ x ∈ Ico 1 n, β ^ (x + 1) * c' (n - 1 - x)) =
              ∑ y ∈ Ico 2 (n + 1), β ^ y * c' (n - y) := by
          refine sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
          · intro x hx; rw [mem_Ico] at hx ⊢; omega
          · intro x₁ _ x₂ _ h; omega
          · intro y hy; rw [mem_Ico] at hy
            exact ⟨y - 1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro x hx
            have hsub : n - 1 - x = n - (x + 1) := by omega
            rw [hsub]
        have h1_split : Ico 1 n = insert 1 (Ico 2 n) := by
          ext x; simp only [mem_Ico, mem_insert]; omega
        have h2_split : Ico 2 (n + 1) = insert n (Ico 2 n) := by
          ext y; simp only [mem_Ico, mem_insert]; omega
        have h1_not : (1 : ℕ) ∉ Ico 2 n := by simp
        have hn_not2 : n ∉ Ico 2 n := by simp
        rw [hshift, h1_split, sum_insert h1_not, h2_split, sum_insert hn_not2,
          pow_one, Nat.sub_self, hc'_0, mul_one]
        ring
      · have hn_eq1 : n = 1 := by omega
        subst hn_eq1
        simp [hc'_0]
    have hcast_n1 : ((n - 1 : ℕ) : R) = (n : R) - 1 := by
      rw [Nat.cast_sub hn1, Nat.cast_one]
    rw [hcast_n1] at hsum2
    linear_combination hsum1 - β * hsum2 + htele

/-- If `(M_seq, S_seq)` satisfies `(n : ℂ) * M_seq n = ∑ m ∈ Ico 1 (n + 1), S_seq m * M_seq (n - m)`
with `M_seq 0 = 1` and `∏ i : Fin D, (X - C (α i))` having coefficients `M_seq k`, then
`S_seq m = -∑ i : Fin D, (α i) ^ m` for every `m ≥ 1`. -/
private theorem power_sums_eq_of_recurrence {D : ℕ} (M_seq S_seq : ℕ → ℂ) (α : Fin D → ℂ)
    (hc_match : ∀ k : ℕ,
      M_seq k = if k ≤ D then (∏ i : Fin D, (X - C (α i))).coeff (D - k) else 0)
    (hrec : ∀ n : ℕ, 1 ≤ n → (n : ℂ) * M_seq n = ∑ m ∈ Ico 1 (n + 1), S_seq m * M_seq (n - m)) :
    ∀ m : ℕ, 1 ≤ m → S_seq m = -∑ i : Fin D, (α i) ^ m := by
  have hM0 : M_seq 0 = 1 := by
    rw [hc_match 0]
    have hmon : (∏ i : Fin D, (X - C (α i))).Monic :=
      monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (α i)
    have hdeg : (∏ i : Fin D, (X - C (α i))).natDegree = D := by
      rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (α i)]
      simp_rw [natDegree_X_sub_C]
      simp
    rw [ite_eq_left (Nat.zero_le D), Nat.sub_zero]
    have hcoeff := hmon.coeff_natDegree
    rwa [hdeg] at hcoeff
  intro m₀ hm₀
  induction m₀ using Nat.strong_induction_on with
  | ind n ih =>
    have h1 := hrec n hm₀
    have h2 := newton_vieta_identity D α n hm₀
    dsimp only at h2
    simp_rw [← hc_match] at h2
    have hsplit : Ico 1 (n + 1) = insert n (Ico 1 n) := by
      ext m; simp only [mem_Ico, mem_insert]; omega
    have hnot : n ∉ Ico 1 n := by simp
    rw [hsplit, sum_insert hnot, Nat.sub_self, hM0, mul_one] at h1 h2
    have htail_eq :
        (∑ m ∈ Ico 1 n, S_seq m * M_seq (n - m)) =
          -(∑ m ∈ Ico 1 n, (∑ i : Fin D, (α i) ^ m) * M_seq (n - m)) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := (mem_Ico.mp hm).1
      have hmlt : m < n := (mem_Ico.mp hm).2
      rw [ih m hmlt hm1, neg_mul]
    rw [htail_eq] at h1
    linear_combination -h1 + h2

end NewtonRecurrence

section CarlitzFrobeniusBridge

private theorem monic_and_natDegree_X_pow_add {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} {P : R[X]} (hP : P.natDegree < n) :
    (X ^ n + P).Monic ∧ (X ^ n + P).natDegree = n := by
  have hdeg : (X ^ n + P).natDegree = n := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_X_pow]), natDegree_X_pow]
  refine ⟨?_, hdeg⟩
  rw [Monic, leadingCoeff, hdeg, coeff_add, coeff_X_pow, ite_eq_left rfl,
    coeff_eq_zero_of_natDegree_lt hP, add_zero]

private noncomputable def monicOfTuple {R : Type*} [CommRing R] (n : ℕ) (c : Fin n → R) : R[X] :=
  X ^ n + ∑ j : Fin n, C (c j) * X ^ j.val

private theorem monicOfTuple_monic_and_deg {R : Type*} [CommRing R] [Nontrivial R]
    (n : ℕ) (c : Fin n → R) :
    (monicOfTuple n c).Monic ∧ (monicOfTuple n c).natDegree = n := by
  by_cases hn0 : n = 0
  · subst hn0; simp [monicOfTuple]
  · exact monic_and_natDegree_X_pow_add
      (natDegree_sum_lt univ _ (by omega) fun j _ =>
        (natDegree_C_mul_X_pow_le (c j) j.val).trans_lt j.isLt)

private theorem monicOfTuple_coeff_lt {R : Type*} [CommRing R] {n : ℕ} (c : Fin n → R)
    {k : ℕ} (hk : k < n) :
    (monicOfTuple n c).coeff k = c ⟨k, hk⟩ := by
  dsimp only [monicOfTuple]
  rw [coeff_add, coeff_X_pow, ite_eq_right (by omega), zero_add, coeff_finset_sum,
    sum_eq_single ⟨k, hk⟩]
  · simp [coeff_C_mul, coeff_X_pow]
  · intro j _ hj
    have hne : k ≠ j.val := fun hv => hj (Fin.ext hv.symm)
    simp [coeff_C_mul, coeff_X_pow, hne]
  · intro hnot; exact absurd (mem_univ _) hnot

private theorem eq_monicOfTuple_of_monic_deg {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} {g : R[X]} (hmon : g.Monic) (hdeg : g.natDegree = n) :
    g = monicOfTuple n (fun j => g.coeff j.val) := by
  ext k
  rcases lt_trichotomy k n with hlt | heq | hgt
  · rw [monicOfTuple_coeff_lt _ hlt]
  · subst heq
    have h1 := monicOfTuple_monic_and_deg k (fun j => g.coeff j.val)
    have hc1 : g.coeff k = 1 := hdeg ▸ hmon.coeff_natDegree
    have hc2 : (monicOfTuple k (fun j => g.coeff j.val)).coeff k = 1 := by
      have hcoeff := h1.1.coeff_natDegree
      rwa [h1.2] at hcoeff
    rw [hc1, hc2]
  · have h1 := (monicOfTuple_monic_and_deg n (fun j => g.coeff j.val)).2
    rw [coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hgt),
      coeff_eq_zero_of_natDegree_lt (h1.symm ▸ hgt)]

private noncomputable def monicDegFinset (F₀ : Type*) [Field F₀] [Fintype F₀] [DecidableEq F₀]
    (n : ℕ) : Finset F₀[X] :=
  (univ : Finset (Fin n → F₀)).image (monicOfTuple n)

private theorem mem_monicDegFinset_iff {F₀ : Type*} [Field F₀] [Fintype F₀] [DecidableEq F₀]
    {n : ℕ} {g : F₀[X]} :
    g ∈ monicDegFinset F₀ n ↔ g.Monic ∧ g.natDegree = n := by
  simp only [monicDegFinset, mem_image, mem_univ, true_and]
  exact ⟨fun ⟨c, hc⟩ => hc ▸ monicOfTuple_monic_and_deg n c,
    fun ⟨hm, hd⟩ => ⟨fun j => g.coeff j.val, (eq_monicOfTuple_of_monic_deg hm hd).symm⟩⟩

private theorem monicOfTuple_injective {F₀ : Type*} [Field F₀] (n : ℕ) :
    Function.Injective (monicOfTuple (R := F₀) n) := by
  intro c₁ c₂ heq
  funext j
  have h := congrArg (fun P : F₀[X] => P.coeff j.val) heq
  rwa [monicOfTuple_coeff_lt c₁ j.isLt, monicOfTuple_coeff_lt c₂ j.isLt] at h

private theorem monicDegFinset_zero (F₀ : Type*) [Field F₀] [Fintype F₀] [DecidableEq F₀] :
    monicDegFinset F₀ 0 = {1} := by
  dsimp only [monicDegFinset]
  have huniv0 : (univ : Finset (Fin 0 → F₀)) = {Fin.elim0} := by ext f; simp [funext_iff]
  have hm0 : monicOfTuple (R := F₀) 0 Fin.elim0 = 1 := by simp [monicOfTuple]
  rw [huniv0, image_singleton, hm0]

private theorem pow_pow_eq_self {M : Type*} [Monoid M] {x : M} {q : ℕ} (hx : x ^ q = x) :
    ∀ t : ℕ, x ^ (q ^ t) = x
  | 0 => by simp
  | t + 1 => by rw [pow_succ, pow_mul, pow_pow_eq_self hx t, hx]

private theorem card_galoisField {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    [Fintype (GaloisField p n)] :
    Fintype.card (GaloisField p n) = p ^ n := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card p n (by omega)

/-- Fixed-point characterization in an algebraically closed field of characteristic `p`: if
`E` is a finite field of cardinality `Q ≥ 2` with an embedding `σ : E →+* K_alg`, then
`{z : K_alg | z ^ Q = z}` is finite of size `Q` and equals `Set.range σ`. -/
private theorem fixed_pow_eq_image_of_card {E K_alg : Type*} [Field E] [Fintype E]
    [Field K_alg] [DecidableEq K_alg]
    (σ : E →+* K_alg) {Q : ℕ} (hQ : Fintype.card E = Q) :
    ((X : K_alg[X]) ^ Q - X).roots.toFinset = univ.image σ ∧
      ∀ z : K_alg, z ^ Q = z ↔ z ∈ Set.range σ := by
  have hQ_gt1 : 1 < Q := hQ ▸ Fintype.one_lt_card
  have hpoly_ne : ((X : K_alg[X]) ^ Q - X) ≠ 0 :=
    (monic_X_pow_sub (by rw [degree_X]; exact Nat.cast_lt.mpr hQ_gt1)).ne_zero
  have hdeg_le : ((X : K_alg[X]) ^ Q - X).natDegree ≤ Q := by
    rw [sub_eq_add_neg]
    refine (natDegree_add_le _ _).trans (max_le (by rw [natDegree_X_pow]) ?_)
    rw [natDegree_neg, natDegree_X]
    omega
  have hsub : univ.image σ ⊆ ((X : K_alg[X]) ^ Q - X).roots.toFinset := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    rw [Multiset.mem_toFinset, mem_roots hpoly_ne, IsRoot.def, eval_sub, eval_X_pow, eval_X,
      ← map_pow, ← hQ, FiniteField.pow_card, sub_self]
  have hcard_img : #(univ.image σ) = Q := by
    rw [card_image_of_injective _ σ.injective, card_univ, hQ]
  have hcard_roots : #((X : K_alg[X]) ^ Q - X).roots.toFinset ≤ Q :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans hdeg_le)
  have heq_set : univ.image σ = ((X : K_alg[X]) ^ Q - X).roots.toFinset :=
    eq_of_subset_of_card_le hsub (hcard_img ▸ hcard_roots)
  refine ⟨heq_set.symm, fun z => ?_⟩
  have hmem_roots : z ^ Q = z ↔ z ∈ ((X : K_alg[X]) ^ Q - X).roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hpoly_ne, IsRoot.def, eval_sub, eval_X_pow, eval_X,
      sub_eq_zero]
  rw [hmem_roots, ← heq_set, mem_image]
  simp [Set.mem_range]

private theorem expChar_algebraicClosure_galoisField (p r : ℕ) [Fact p.Prime] :
    ExpChar (AlgebraicClosure (GaloisField p r)) p := by
  have hcharF : CharP (GaloisField p r) p :=
    (Algebra.charP_iff (ZMod p) (GaloisField p r) p).mp (ZMod.charP p)
  have : CharP (AlgebraicClosure (GaloisField p r)) p :=
    (Algebra.charP_iff (GaloisField p r) (AlgebraicClosure (GaloisField p r)) p).mp hcharF
  exact ExpChar.prime Fact.out

private theorem galoisField_map_iterateFrobenius {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r)
    [ExpChar (AlgebraicClosure (GaloisField p r)) p] (g : (GaloisField p r)[X]) :
    let F₀ := GaloisField p r
    let K_alg := AlgebraicClosure F₀
    let ι₀ : F₀ →+* K_alg := algebraMap F₀ K_alg
    (g.map ι₀).map (iterateFrobenius K_alg p r) = g.map ι₀ ∧
      (g.map ι₀).roots.map (iterateFrobenius K_alg p r) = (g.map ι₀).roots := by
  intro F₀ K_alg ι₀
  let instFinF₀ : Fintype F₀ := Fintype.ofFinite F₀
  have hcard_F₀ : Fintype.card F₀ = p ^ r := card_galoisField hr
  have hg_frob : (g.map ι₀).map (iterateFrobenius K_alg p r) = g.map ι₀ := by
    rw [Polynomial.map_map]
    congr 1
    ext x
    simp only [RingHom.comp_apply, iterateFrobenius_def, ← map_pow, ← hcard_F₀,
      FiniteField.pow_card]
  refine ⟨hg_frob, ?_⟩
  have h := roots_map_of_injective_of_card_eq_natDegree (iterateFrobenius K_alg p r).injective
    (IsAlgClosed.card_roots_eq_natDegree (p := g.map ι₀))
  rwa [hg_frob] at h

private theorem galoisField_ext_embed_props {p r m : ℕ} [Fact p.Prime] (hr : 1 ≤ r) (hm : 1 ≤ m)
    [Fintype (GaloisField p r)] [Fintype (GaloisField p (r * m))] :
    let F₀ := GaloisField p r
    let K_alg := AlgebraicClosure F₀
    let E_m := GaloisField p (r * m)
    have : Algebra.IsAlgebraic (ZMod p) E_m := Algebra.IsAlgebraic.of_finite (ZMod p) E_m
    let σ_m : E_m →ₐ[ZMod p] K_alg := IsAlgClosed.lift
    Fintype.card E_m = (Fintype.card F₀) ^ m ∧
      ∀ c : F₀, algebraMap F₀ K_alg c ∈ Set.range σ_m.toRingHom := by
  classical
  intro F₀ K_alg E_m _ σ_m
  have hcard_Em : Fintype.card E_m = (Fintype.card F₀) ^ m := by
    rw [card_galoisField (Nat.mul_pos hr hm), card_galoisField hr, ← pow_mul]
  refine ⟨hcard_Em, fun c => ?_⟩
  rw [← (fixed_pow_eq_image_of_card σ_m.toRingHom hcard_Em).2]
  have hc_q : (algebraMap F₀ K_alg c) ^ Fintype.card F₀ = algebraMap F₀ K_alg c := by
    rw [← map_pow, FiniteField.pow_card]
  exact pow_pow_eq_self hc_q m

private theorem le_sqrt_pow_of_two_mul_le {q B m : ℕ} (hq2 : 2 ≤ q) (hm : 2 * B ≤ m) :
    B ≤ Nat.sqrt (q ^ m) := by
  have hB2_le : B ^ 2 ≤ q ^ m :=
    calc B ^ 2 ≤ (2 ^ B) ^ 2 := Nat.pow_le_pow_left (Nat.lt_pow_self (by decide : 1 < 2)).le 2
      _ = 2 ^ (2 * B) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
      _ ≤ q ^ m := Nat.pow_le_pow_left hq2 m
  exact Nat.le_sqrt.mpr (by rwa [← sq])

private theorem sqrt_natCast_pow (q m : ℕ) : Real.sqrt ((q : ℝ) ^ m) = (Real.sqrt q) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]

/-- Double-sum reindexing `∑ i < r * m, f i = ∑ k < r, ∑ j < m, f (r * j + k)`. -/
private theorem sum_range_mul_add {M : Type*} [AddCommMonoid M] (r m : ℕ) (f : ℕ → M) :
    (∑ i ∈ range (r * m), f i) = ∑ k ∈ range r, ∑ j ∈ range m, f (r * j + k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp_rw [sum_range_succ]
    rw [sum_add_distrib]

/-- Frobenius orbit polynomial descent and multiplicity divisibility over `F₀ = GaloisField p r`:
for any `z ∈ K_alg` satisfying `∃ s ≥ 1, z ^ ((p ^ r) ^ s) = z`, the minimal positive period
`d_z` characterizes all positive periods (`z ^ ((p ^ r) ^ m) = z ↔ d_z ∣ m`),
`Q_z = ∏ j ∈ range d_z, (X - C (z ^ ((p ^ r) ^ j)))` descends to a monic `P_z : F₀[X]` of degree
`d_z`, and `P_z ^ k ∣ g ↔ k ≤ ((g.map ι₀).roots).count z`. -/
private theorem frobenius_orbit_poly_props {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r)
    {z : AlgebraicClosure (GaloisField p r)}
    [DecidableEq (AlgebraicClosure (GaloisField p r))]
    (hex_per : ∃ s : ℕ, 1 ≤ s ∧ z ^ ((p ^ r) ^ s) = z) :
    let F₀ := GaloisField p r
    let K_alg := AlgebraicClosure F₀
    let ι₀ : F₀ →+* K_alg := algebraMap F₀ K_alg
    ∃ (d_z : ℕ) (P_z : F₀[X]),
      1 ≤ d_z ∧
      (∀ m : ℕ, 1 ≤ m → (z ^ ((p ^ r) ^ m) = z ↔ d_z ∣ m)) ∧
      P_z.Monic ∧ P_z.natDegree = d_z ∧
      (P_z.coeff 0 = 0 ↔ z = 0) ∧
      P_z.map ι₀ = (∏ j ∈ range d_z, (X - C (z ^ ((p ^ r) ^ j)))) ∧
      (∀ (g : F₀[X]) (k : ℕ), g.Monic →
        (P_z ^ k ∣ g ↔ k ≤ ((g.map ι₀).roots).count z)) := by
  intro F₀ K_alg ι₀
  let instFinF₀ : Fintype F₀ := Fintype.ofFinite F₀
  have : ExpChar K_alg p := expChar_algebraicClosure_galoisField p r
  obtain ⟨q, hq_def⟩ : ∃ q : ℕ, q = p ^ r := ⟨_, rfl⟩
  have hq_pos : 0 < q := hq_def ▸ pow_pos (Fact.out : p.Prime).pos r
  have hcard_F₀ : Fintype.card F₀ = q := hq_def ▸ card_galoisField hr
  let frobHom : K_alg →+* K_alg := iterateFrobenius K_alg p r
  have hfrob_apply : ∀ w : K_alg, frobHom w = w ^ q := fun w => hq_def ▸ iterateFrobenius_def p r w
  have hfrob_bij : Function.Bijective frobHom :=
    ⟨frobHom.injective, fun w => by
      obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq w hq_pos
      exact ⟨u, (hfrob_apply u).trans hu⟩⟩
  let frobEquiv : K_alg ≃+* K_alg := RingEquiv.ofBijective frobHom hfrob_bij
  have hfrob_iter : ∀ (s : ℕ) (w : K_alg), (frobEquiv^[s]) w = w ^ (q ^ s) := by
    intro s
    induction s with
    | zero => intro w; simp
    | succ s ih =>
      intro w
      rw [Function.iterate_succ_apply', show frobEquiv _ = frobHom _ from rfl, hfrob_apply,
        ih w, ← pow_mul, pow_succ]
  have hex_q : ∃ s : ℕ, 1 ≤ s ∧ z ^ (q ^ s) = z := hq_def ▸ hex_per
  let d_z : ℕ := Nat.find hex_q
  obtain ⟨hd_pos, hd_pow⟩ := Nat.find_spec hex_q
  have hd_min : ∀ s : ℕ, s < d_z → 1 ≤ s → z ^ (q ^ s) ≠ z :=
    fun s hlt hs1 hpow => Nat.find_min hex_q hlt ⟨hs1, hpow⟩
  have hiter_mul : ∀ t : ℕ, z ^ (q ^ (d_z * t)) = z := fun t => by
    rw [pow_mul]
    exact pow_pow_eq_self hd_pow t
  have hd_iff : ∀ m : ℕ, 1 ≤ m → (z ^ ((p ^ r) ^ m) = z ↔ d_z ∣ m) := by
    intro m _
    rw [← hq_def]
    refine ⟨fun hzm => ?_, fun ⟨t, ht⟩ => ht ▸ hiter_mul t⟩
    have hdiv_mod : d_z * (m / d_z) + m % d_z = m := Nat.div_add_mod m d_z
    have hrem_pow : z ^ (q ^ (m % d_z)) = z := by
      have h1 : z ^ (q ^ m) = (z ^ (q ^ (d_z * (m / d_z)))) ^ (q ^ (m % d_z)) := by
        rw [← pow_mul, ← pow_add, hdiv_mod]
      rw [hzm, hiter_mul] at h1
      exact h1.symm
    have hmod_lt : m % d_z < d_z := Nat.mod_lt m hd_pos
    by_cases hmod0 : m % d_z = 0
    · exact Nat.dvd_of_mod_eq_zero hmod0
    · exact absurd hrem_pow (hd_min (m % d_z) hmod_lt (by omega))
  have horb_inj : ∀ i < d_z, ∀ j < d_z, z ^ (q ^ i) = z ^ (q ^ j) → i = j := by
    intro i hi j hj heq
    by_contra hij
    wlog hlt : i < j generalizing i j
    · exact this j hj i hi heq.symm (Ne.symm hij) (by omega)
    have hsub : j = i + (j - i) := by omega
    have hinj_i : Function.Injective (frobEquiv^[i]) := hfrob_bij.iterate i |>.injective
    have heq2 : (frobEquiv^[i]) z = (frobEquiv^[i]) (z ^ (q ^ (j - i))) := by
      rw [hfrob_iter, hfrob_iter, ← pow_mul, ← pow_add, add_comm (j - i) i, ← hsub]
      exact heq
    exact hd_min (j - i) (by omega) (by omega) (hinj_i heq2).symm
  let Q_z : K_alg[X] := ∏ j ∈ range d_z, (X - C (z ^ (q ^ j)))
  have hQz_frob : Q_z.map frobHom = Q_z := by
    dsimp only [Q_z]
    rw [Polynomial.map_prod]
    have hstep : ∀ j : ℕ, (X - C (z ^ (q ^ j))).map frobHom = X - C (z ^ (q ^ (j + 1))) := by
      intro j
      simp only [Polynomial.map_sub, map_X, map_C, hfrob_apply, ← pow_mul, pow_succ]
    simp_rw [hstep]
    refine prod_bij (fun j _ => (j + 1) % d_z) ?_ ?_ ?_ ?_
    · intro j _; exact mem_range.mpr (Nat.mod_lt _ hd_pos)
    · intro j₁ hj₁ j₂ hj₂ hm
      rw [mem_range] at hj₁ hj₂
      by_cases h1 : j₁ + 1 = d_z <;> by_cases h2 : j₂ + 1 = d_z
      · omega
      · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hm; omega
      · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hm; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm; omega
    · intro k hk
      rw [mem_range] at hk
      by_cases hk0 : k = 0
      · subst hk0
        exact ⟨d_z - 1, mem_range.mpr (by omega),
          by rw [Nat.sub_add_cancel hd_pos, Nat.mod_self]⟩
      · exact ⟨k - 1, mem_range.mpr (by omega),
          by rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hk]⟩
    · intro j hj
      rw [mem_range] at hj
      by_cases htop : j + 1 = d_z
      · rw [htop, Nat.mod_self, pow_zero, pow_one, hd_pow]
      · rw [Nat.mod_eq_of_lt (by omega)]
  have hfixed_F₀ := (fixed_pow_eq_image_of_card ι₀ hcard_F₀).2
  have hcoeff_mem : ∀ i : ℕ, Q_z.coeff i ∈ Set.range ι₀ := by
    intro i
    rw [← hfixed_F₀, ← hfrob_apply]
    have hc := congrArg (fun P : K_alg[X] => P.coeff i) hQz_frob
    rwa [coeff_map] at hc
  let P_z : F₀[X] := ∑ i ∈ Q_z.support, C (hcoeff_mem i).choose * X ^ i
  have hPz_map : P_z.map ι₀ = Q_z := by
    dsimp only [P_z]
    rw [Polynomial.map_sum]
    have hcongr : ∀ i ∈ Q_z.support,
        (C (hcoeff_mem i).choose * X ^ i).map ι₀ = C (Q_z.coeff i) * X ^ i := fun i _ => by
      rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, (hcoeff_mem i).choose_spec]
    rw [sum_congr rfl hcongr, ← Q_z.as_sum_support_C_mul_X_pow]
  have hQz_mon : Q_z.Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hQz_deg : Q_z.natDegree = d_z := by
    rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _]
    simp_rw [natDegree_X_sub_C]
    simp
  have hPz_deg : P_z.natDegree = d_z := by
    rw [← hQz_deg, ← hPz_map, natDegree_map_eq_of_injective ι₀.injective]
  have hPz_mon : P_z.Monic := by
    rw [Monic, leadingCoeff, hPz_deg]
    apply ι₀.injective
    rw [← coeff_map, hPz_map, ← hQz_deg, hQz_mon.coeff_natDegree, map_one]
  have hPz_c0 : P_z.coeff 0 = 0 ↔ z = 0 := by
    have hmap0 : ι₀ (P_z.coeff 0) = Q_z.coeff 0 := by rw [← coeff_map, hPz_map]
    have hQ0 : Q_z.coeff 0 = 0 ↔ z = 0 := by
      rw [coeff_zero_eq_eval_zero]
      dsimp only [Q_z]
      rw [eval_prod, prod_eq_zero_iff]
      simp only [mem_range, eval_sub, eval_X, eval_C, zero_sub, neg_eq_zero]
      exact ⟨fun ⟨j, _, hj0⟩ => eq_zero_of_pow_eq_zero hj0,
        fun hz0 => ⟨0, hd_pos, by rw [hz0, pow_zero, pow_one]⟩⟩
    rw [← map_eq_zero_iff ι₀ ι₀.injective, hmap0, hQ0]
  have hQz_roots : Q_z.roots = (range d_z).val.map (fun j => z ^ (q ^ j)) := by
    dsimp only [Q_z]
    rw [roots_prod _ _ hQz_mon.ne_zero]
    simp only [roots_X_sub_C, Multiset.bind_singleton]
  have hQz_nodup : Q_z.roots.Nodup := by
    rw [hQz_roots, Multiset.nodup_map_iff_inj_on (range d_z).nodup]
    intro i hi j hj heq
    exact horb_inj i (mem_range.mp hi) j (mem_range.mp hj) heq
  have hPz_map_pr : P_z.map ι₀ = (∏ j ∈ range d_z, (X - C (z ^ ((p ^ r) ^ j)))) :=
    hq_def ▸ hPz_map
  refine ⟨d_z, P_z, hd_pos, hd_iff, hPz_mon, hPz_deg, hPz_c0, hPz_map_pr, fun g k hg_mon => ?_⟩
  have hroots_frob : (g.map ι₀).roots.map frobHom = (g.map ι₀).roots :=
    (galoisField_map_iterateFrobenius hr g).2
  have hcount_orb : ∀ j : ℕ,
      ((g.map ι₀).roots).count (z ^ (q ^ j)) = ((g.map ι₀).roots).count z := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hstep : z ^ (q ^ (j + 1)) = frobHom (z ^ (q ^ j)) := by
        rw [hfrob_apply, ← pow_mul, pow_succ]
      rw [hstep, ← hroots_frob, Multiset.count_map_eq_count' frobHom _ frobHom.injective,
        hroots_frob, ih]
  have hdvd_map : P_z ^ k ∣ g ↔ Q_z ^ k ∣ g.map ι₀ := by
    rw [← hPz_map, ← Polynomial.map_pow]
    exact (Polynomial.map_dvd_map ι₀ ι₀.injective (hPz_mon.pow k)).symm
  have hQz_pow_ne : Q_z ^ k ≠ 0 := pow_ne_zero k hQz_mon.ne_zero
  have hg_map_ne : g.map ι₀ ≠ 0 := (hg_mon.map ι₀).ne_zero
  rw [hdvd_map, IsAlgClosed.dvd_iff_roots_le_roots hQz_pow_ne hg_map_ne, roots_pow,
    Multiset.le_iff_count]
  constructor
  · intro hle
    have hz_in : z ∈ Q_z.roots := by
      rw [hQz_roots, Multiset.mem_map]
      exact ⟨0, mem_range.mpr hd_pos, by simp⟩
    have hz_cnt : Q_z.roots.count z = 1 :=
      Multiset.count_eq_one_of_mem hQz_nodup hz_in
    have h := hle z
    rwa [Multiset.count_nsmul, hz_cnt, mul_one] at h
  · intro hk_le w
    rw [Multiset.count_nsmul]
    by_cases hw_mem : w ∈ Q_z.roots
    · have hw_cnt : Q_z.roots.count w = 1 :=
        Multiset.count_eq_one_of_mem hQz_nodup hw_mem
      rw [hw_cnt, mul_one]
      rw [hQz_roots, Multiset.mem_map] at hw_mem
      obtain ⟨j, _, rfl⟩ := hw_mem
      rwa [hcount_orb j]
    · rw [Multiset.count_eq_zero_of_notMem hw_mem, mul_zero]
      exact Nat.zero_le _

private theorem carlitz_frobenius_recurrence {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r)
    (allowZero : Bool)
    (θ : AlgebraicClosure (GaloisField p r) → AlgebraicClosure (GaloisField p r))
    (hθ_frob : ∀ z : AlgebraicClosure (GaloisField p r), θ (z ^ (p ^ r)) = (θ z) ^ (p ^ r)) :
    let F₀ := GaloisField p r
    let K_alg := AlgebraicClosure F₀
    let ι₀ : F₀ →+* K_alg := algebraMap F₀ K_alg
    letI : Fintype F₀ := Fintype.ofFinite F₀
    letI : DecidableEq F₀ := Classical.decEq F₀
    ∃ (Φ : F₀[X] → ℂ) (S_seq : ℕ → ℂ),
      Φ 1 = 1 ∧
      (∀ g : F₀[X], g.Monic →
        (allowZero = false ∧ g.coeff 0 = 0 → Φ g = 0) ∧
        ((allowZero = true ∨ g.coeff 0 ≠ 0) →
          ∃ s_F : F₀,
            ι₀ s_F = ((g.map ι₀).roots.map θ).sum ∧
            Φ g = traceAddChar p F₀ s_F)) ∧
      (∀ g₁ g₂ : F₀[X], g₁.Monic → g₂.Monic → Φ (g₁ * g₂) = Φ g₁ * Φ g₂) ∧
      (∀ m : ℕ, 1 ≤ m →
        let E_m := GaloisField p (r * m)
        letI : Fintype E_m := Fintype.ofFinite E_m
        letI : DecidableEq E_m := Classical.decEq E_m
        have : Algebra.IsAlgebraic (ZMod p) E_m :=
          Algebra.IsAlgebraic.of_finite (ZMod p) E_m
        let σ_m : E_m →ₐ[ZMod p] K_alg := IsAlgClosed.lift
        ∀ (θ_m : E_m → E_m),
          (∀ x : E_m, (allowZero = true ∨ x ≠ 0) → σ_m (θ_m x) = θ (σ_m x)) →
          S_seq m = ∑ x : E_m,
            if allowZero = false ∧ x = 0 then (0 : ℂ)
            else traceAddChar p E_m (θ_m x)) ∧
      ∀ n : ℕ, 1 ≤ n →
        let M_seq (k : ℕ) : ℂ := ∑ g ∈ monicDegFinset F₀ k, Φ g
        (n : ℂ) * M_seq n = ∑ m ∈ Ico 1 (n + 1), S_seq m * M_seq (n - m) := by
  classical
  intro F₀ K_alg ι₀
  let instFinF₀ : Fintype F₀ := Fintype.ofFinite F₀
  let instDecF₀ : DecidableEq F₀ := Classical.decEq F₀
  have : ExpChar K_alg p := expChar_algebraicClosure_galoisField p r
  obtain ⟨q, hq_def⟩ : ∃ q : ℕ, q = p ^ r := ⟨_, rfl⟩
  have hcard_F₀ : Fintype.card F₀ = q := hq_def ▸ card_galoisField hr
  have hq_pos : 0 < q := hq_def ▸ pow_pos (Fact.out : p.Prime).pos r
  let frobHom : K_alg →+* K_alg := iterateFrobenius K_alg p r
  have hfrob_apply : ∀ w : K_alg, frobHom w = w ^ q := fun w =>
    hq_def ▸ iterateFrobenius_def p r w
  have hfixed_F₀ := (fixed_pow_eq_image_of_card ι₀ hcard_F₀).2
  have hθ_frob_q : ∀ z : K_alg, θ (z ^ q) = (θ z) ^ q := hq_def ▸ hθ_frob
  have hθ_iter : ∀ (t : ℕ) (w : K_alg), θ (w ^ (q ^ t)) = (θ w) ^ (q ^ t) := by
    intro t
    induction t with
    | zero => simp
    | succ t iht =>
      intro w
      rw [pow_succ, pow_mul, hθ_frob_q, iht, ← pow_mul, ← pow_succ]
  have hsum_mem : ∀ g : F₀[X], g.Monic →
      ((g.map ι₀).roots.map θ).sum ∈ Set.range ι₀ := by
    intro g _
    rw [← hfixed_F₀, ← hfrob_apply]
    have hroots_frob : (g.map ι₀).roots.map frobHom = (g.map ι₀).roots :=
      (galoisField_map_iterateFrobenius hr g).2
    change frobHom.toAddMonoidHom (((g.map ι₀).roots.map θ).sum) = _
    rw [AddMonoidHom.map_multiset_sum frobHom.toAddMonoidHom, Multiset.map_map]
    have hcomp : (frobHom.toAddMonoidHom ∘ θ) = (θ ∘ frobHom) :=
      funext fun z => by
        change frobHom (θ z) = θ (frobHom z)
        rw [hfrob_apply, hfrob_apply, hθ_frob_q]
    rw [hcomp, ← Multiset.map_map, hroots_frob]
  let Φ (g : F₀[X]) : ℂ :=
    if hg : g.Monic then
      if allowZero = false ∧ g.coeff 0 = 0 then 0
      else traceAddChar p F₀ (hsum_mem g hg).choose
    else 0
  have hΦ_one : Φ 1 = 1 := by
    dsimp only [Φ]
    rw [dite_eq_left monic_one]
    have hc0 : (1 : F₀[X]).coeff 0 ≠ 0 := by simp
    have hnot : ¬ (allowZero = false ∧ (1 : F₀[X]).coeff 0 = 0) := fun h => hc0 h.2
    rw [ite_eq_right hnot]
    have h0 : (hsum_mem 1 monic_one).choose = 0 := by
      apply ι₀.injective
      rw [(hsum_mem 1 monic_one).choose_spec]
      simp
    rw [h0, (traceAddChar p F₀).map_zero_eq_one]
  have hΦ_spec : ∀ g : F₀[X], g.Monic →
      (allowZero = false ∧ g.coeff 0 = 0 → Φ g = 0) ∧
      ((allowZero = true ∨ g.coeff 0 ≠ 0) →
        ∃ s_F : F₀, ι₀ s_F = ((g.map ι₀).roots.map θ).sum ∧ Φ g = traceAddChar p F₀ s_F) := by
    intro g hg
    constructor
    · intro hcond; dsimp only [Φ]; rw [dite_eq_left hg, ite_eq_left hcond]
    · intro hok
      have hnot : ¬ (allowZero = false ∧ g.coeff 0 = 0) := by
        rintro ⟨hf, hc0⟩
        rcases hok with ht | hne
        · rw [hf] at ht; exact Bool.false_ne_true ht
        · exact hne hc0
      refine ⟨(hsum_mem g hg).choose, (hsum_mem g hg).choose_spec, ?_⟩
      dsimp only [Φ]
      rw [dite_eq_left hg, ite_eq_right hnot]
  have hΦ_mul : ∀ g₁ g₂ : F₀[X], g₁.Monic → g₂.Monic → Φ (g₁ * g₂) = Φ g₁ * Φ g₂ := by
    intro g₁ g₂ hg₁ hg₂
    have hg12 : (g₁ * g₂).Monic := hg₁.mul hg₂
    have hc0_mul : (g₁ * g₂).coeff 0 = g₁.coeff 0 * g₂.coeff 0 := mul_coeff_zero g₁ g₂
    by_cases hkill : allowZero = false ∧ (g₁.coeff 0 = 0 ∨ g₂.coeff 0 = 0)
    · have hkill12 : allowZero = false ∧ (g₁ * g₂).coeff 0 = 0 :=
        ⟨hkill.1, by rw [hc0_mul, mul_eq_zero]; exact hkill.2⟩
      rw [(hΦ_spec (g₁ * g₂) hg12).1 hkill12]
      rcases hkill.2 with hc1 | hc2
      · rw [(hΦ_spec g₁ hg₁).1 ⟨hkill.1, hc1⟩, zero_mul]
      · rw [(hΦ_spec g₂ hg₂).1 ⟨hkill.1, hc2⟩, mul_zero]
    · have hok1 : allowZero = true ∨ g₁.coeff 0 ≠ 0 := by
        cases h_az : allowZero
        · right; exact fun hc1 => hkill ⟨h_az, Or.inl hc1⟩
        · exact Or.inl rfl
      have hok2 : allowZero = true ∨ g₂.coeff 0 ≠ 0 := by
        cases h_az : allowZero
        · right; exact fun hc2 => hkill ⟨h_az, Or.inr hc2⟩
        · exact Or.inl rfl
      have hok12 : allowZero = true ∨ (g₁ * g₂).coeff 0 ≠ 0 := by
        cases h_az : allowZero
        · right
          rw [hc0_mul]
          exact mul_ne_zero (hok1.resolve_left (by simp [h_az]))
            (hok2.resolve_left (by simp [h_az]))
        · exact Or.inl rfl
      obtain ⟨s₁, hs₁, hΦ₁⟩ := (hΦ_spec g₁ hg₁).2 hok1
      obtain ⟨s₂, hs₂, hΦ₂⟩ := (hΦ_spec g₂ hg₂).2 hok2
      obtain ⟨s₁₂, hs₁₂, hΦ₁₂⟩ := (hΦ_spec (g₁ * g₂) hg12).2 hok12
      have hs_add : s₁₂ = s₁ + s₂ := by
        apply ι₀.injective
        rw [ι₀.map_add, hs₁₂, hs₁, hs₂, Polynomial.map_mul,
          roots_mul (mul_ne_zero (hg₁.map ι₀).ne_zero (hg₂.map ι₀).ne_zero),
          Multiset.map_add, Multiset.sum_add]
      rw [hΦ₁₂, hΦ₁, hΦ₂, hs_add, (traceAddChar p F₀).map_add_eq_mul]
  -- Define `U_set m := ((X : K_alg[X]) ^ (q ^ m) - X).roots.toFinset` and `S_seq m`:
  let U_set (m : ℕ) : Finset K_alg := ((X : K_alg[X]) ^ (q ^ m) - X).roots.toFinset
  have hmem_Uset : ∀ {m : ℕ} (_ : 1 ≤ m) (z : K_alg), z ∈ U_set m ↔ z ^ (q ^ m) = z := by
    intro m hm1 z
    have hq_gt1 : 1 < q ^ m := one_lt_pow₀ (hcard_F₀ ▸ Fintype.one_lt_card) (by omega)
    have hp_ne : ((X : K_alg[X]) ^ (q ^ m) - X) ≠ 0 :=
      (monic_X_pow_sub (by rw [degree_X]; exact Nat.cast_lt.mpr hq_gt1)).ne_zero
    rw [Multiset.mem_toFinset, mem_roots hp_ne, IsRoot.def, eval_sub, eval_X_pow, eval_X,
      sub_eq_zero]
  -- For any `z` with `∃ s ≥ 1, z ^ (q ^ s) = z`, let `orbP z` and `orbD z` be its orbit polynomial:
  let z_val (m : ℕ) (z : K_alg) : ℂ :=
    if h : 1 ≤ m ∧ z ^ (q ^ m) = z then
      let pr := frobenius_orbit_poly_props hr ⟨m, h.1, hq_def ▸ h.2⟩
      Φ (pr.choose_spec.choose ^ (m / pr.choose))
    else 0
  let S_seq (m : ℕ) : ℂ := ∑ z ∈ U_set m, z_val m z
  -- First prove `S_seq m` matches `∑ x : E_m, traceAddChar p E_m (θ_m x)` for all `m ≥ 1`!
  have hS_seq_eq : ∀ m : ℕ, 1 ≤ m →
      let E_m := GaloisField p (r * m)
      letI : Fintype E_m := Fintype.ofFinite E_m
      letI : DecidableEq E_m := Classical.decEq E_m
      have : Algebra.IsAlgebraic (ZMod p) E_m :=
        Algebra.IsAlgebraic.of_finite (ZMod p) E_m
      let σ_m : E_m →ₐ[ZMod p] K_alg := IsAlgClosed.lift
      ∀ (θ_m : E_m → E_m),
        (∀ x : E_m, (allowZero = true ∨ x ≠ 0) → σ_m (θ_m x) = θ (σ_m x)) →
        S_seq m = ∑ x : E_m,
          if allowZero = false ∧ x = 0 then (0 : ℂ)
          else traceAddChar p E_m (θ_m x) := by
    intro m hm1 E_m _ σ_m θ_m hθ_m
    let instFinEm : Fintype E_m := Fintype.ofFinite E_m
    let instDecEm : DecidableEq E_m := Classical.decEq E_m
    have hcard_Em : Fintype.card E_m = q ^ m := by
      rw [hq_def, ← pow_mul, ← Nat.card_eq_fintype_card]
      exact GaloisField.card p (r * m) (by positivity)
    have hU_eq : U_set m = univ.image σ_m.toRingHom :=
      (fixed_pow_eq_image_of_card σ_m.toRingHom hcard_Em).1
    dsimp only [S_seq]
    rw [hU_eq, sum_image (fun _ _ _ _ h => σ_m.injective h)]
    refine sum_congr rfl fun x _ => ?_
    have hzm : (σ_m x) ^ (q ^ m) = σ_m x := by
      rw [← map_pow, ← hcard_Em, FiniteField.pow_card]
    dsimp only [z_val]
    rw [dite_eq_left ⟨hm1, hzm⟩]
    set pr := frobenius_orbit_poly_props hr ⟨m, hm1, hq_def ▸ hzm⟩
    set d_z := pr.choose
    set P_z := pr.choose_spec.choose
    obtain ⟨hd_pos, hd_iff, hPz_mon, hPz_deg, hPz_c0, hPz_map, _⟩ := pr.choose_spec.choose_spec
    have hd_dvd : d_z ∣ m := (hd_iff m hm1).mp (hq_def ▸ hzm)
    have hk_pos : 1 ≤ m / d_z := Nat.div_pos (Nat.le_of_dvd hm1 hd_dvd) hd_pos
    have hpow_mon : (P_z ^ (m / d_z)).Monic := hPz_mon.pow _
    have hpow_c0 : (P_z ^ (m / d_z)).coeff 0 = (P_z.coeff 0) ^ (m / d_z) := by
      rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero]
    by_cases hkill : allowZero = false ∧ x = 0
    · rw [ite_eq_left hkill]
      have hz0 : σ_m x = 0 := by rw [hkill.2, map_zero]
      have hc0 : (P_z ^ (m / d_z)).coeff 0 = 0 := by
        rw [hpow_c0, hPz_c0.mpr hz0, zero_pow (by omega)]
      exact (hΦ_spec _ hpow_mon).1 ⟨hkill.1, hc0⟩
    · rw [ite_eq_right hkill]
      have hok_x : allowZero = true ∨ x ≠ 0 := by
        cases h_az : allowZero
        · right; exact fun hx0 => hkill ⟨h_az, hx0⟩
        · exact Or.inl rfl
      have hok_P : allowZero = true ∨ (P_z ^ (m / d_z)).coeff 0 ≠ 0 := by
        cases h_az : allowZero
        · right
          have hx_ne : x ≠ 0 := hok_x.resolve_left (by simp [h_az])
          have hz_ne : σ_m x ≠ 0 := (map_ne_zero_iff σ_m σ_m.injective).mpr hx_ne
          rw [hpow_c0]
          exact pow_ne_zero _ (mt hPz_c0.mp hz_ne)
        · exact Or.inl rfl
      obtain ⟨s_F, hs_F, hΦ_eq⟩ := (hΦ_spec _ hpow_mon).2 hok_P
      rw [hΦ_eq]
      -- Show `Algebra.trace (ZMod p) F₀ s_F = Algebra.trace (ZMod p) E_m (θ_m x)` via `K_alg`!
      dsimp only [traceAddChar]
      simp only [AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe]
      congr 1
      apply (algebraMap (ZMod p) K_alg).injective
      -- LHS in `K_alg`: `∑ a ∈ range r, (ι₀ s_F) ^ (p ^ a)`!
      have htr_F₀ : algebraMap (ZMod p) K_alg (Algebra.trace (ZMod p) F₀ s_F) =
          ∑ a ∈ range r, (ι₀ s_F) ^ (p ^ a) := by
        have h1 := FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) F₀ s_F
        have hfin_r : Module.finrank (ZMod p) F₀ = r := GaloisField.finrank p (by omega)
        rw [Nat.card_zmod, hfin_r] at h1
        have h2 := congrArg ι₀ h1
        rw [IsScalarTower.algebraMap_eq (ZMod p) F₀ K_alg, RingHom.comp_apply, h2, map_sum ι₀]
        exact sum_congr rfl fun a _ => map_pow ι₀ s_F (p ^ a)
      -- RHS in `K_alg`: `∑ i ∈ range (r * m), (θ (σ_m x)) ^ (p ^ i)`!
      have htr_Em : algebraMap (ZMod p) K_alg (Algebra.trace (ZMod p) E_m (θ_m x)) =
          ∑ i ∈ range (r * m), (θ (σ_m x)) ^ (p ^ i) := by
        have h1 := FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) E_m (θ_m x)
        have hfin_rm : Module.finrank (ZMod p) E_m = r * m :=
          GaloisField.finrank p (by positivity)
        rw [Nat.card_zmod, hfin_rm] at h1
        have h2 := congrArg σ_m.toRingHom h1
        have htower : algebraMap (ZMod p) K_alg = σ_m.toRingHom.comp (algebraMap (ZMod p) E_m) :=
          (σ_m.comp_algebraMap).symm
        rw [htower, RingHom.comp_apply, h2, map_sum σ_m.toRingHom]
        refine sum_congr rfl fun i _ => ?_
        rw [map_pow]
        exact congrArg (· ^ p ^ i) (hθ_m x hok_x)
      -- Compute `ι₀ s_F = ∑ j ∈ range m, (θ (σ_m x)) ^ (q ^ j)`:
      have hsF_sum : ι₀ s_F = ∑ j ∈ range m, (θ (σ_m x)) ^ (q ^ j) := by
        let Q_z : K_alg[X] := ∏ j ∈ range d_z, (X - C ((σ_m x) ^ (q ^ j)))
        have hPz_map_q : P_z.map ι₀ = Q_z := by
          rw [hPz_map]
          dsimp only [Q_z, d_z]
          exact prod_congr rfl fun j _ => by rw [hq_def]
        rw [hs_F, Polynomial.map_pow, hPz_map_q]
        have hQ_mon : Q_z.Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
        have hQ_roots : Q_z.roots = (range d_z).val.map (fun j => (σ_m x) ^ (q ^ j)) := by
          dsimp only [Q_z]
          rw [roots_prod _ _ hQ_mon.ne_zero]
          simp only [roots_X_sub_C, Multiset.bind_singleton]
        change (((Q_z ^ (m / d_z)).roots.map θ).sum) = _
        rw [roots_pow, Multiset.map_nsmul, Multiset.sum_nsmul, hQ_roots, Multiset.map_map]
        change (m / d_z) • (∑ j ∈ range d_z, θ ((σ_m x) ^ (q ^ j))) = _
        simp_rw [hθ_iter]
        -- Partition `range m = range (d_z * (m / d_z))` into `m / d_z` blocks of length `d_z`:
        have hm_eq : m = d_z * (m / d_z) := (Nat.mul_div_cancel' hd_dvd).symm
        have hrange_eq : range m = range (d_z * (m / d_z)) := congrArg range hm_eq
        conv_rhs => rw [hrange_eq, sum_range_mul_add d_z (m / d_z)]
        have hper_d : (σ_m x) ^ (q ^ d_z) = σ_m x :=
          hq_def.symm ▸ (hd_iff d_z hd_pos).mpr dvd_rfl
        have hblock : ∀ k ∈ range d_z,
            (∑ j ∈ range (m / d_z), (θ (σ_m x)) ^ (q ^ (d_z * j + k))) =
              (m / d_z) • ((θ (σ_m x)) ^ (q ^ k)) := by
          intro k _
          have h1 : ∀ j ∈ range (m / d_z),
              (θ (σ_m x)) ^ (q ^ (d_z * j + k)) = (θ (σ_m x)) ^ (q ^ k) := by
            intro j _
            rw [← hθ_iter, ← hθ_iter, pow_add, pow_mul, pow_mul q d_z j,
              pow_pow_eq_self hper_d j]
          rw [sum_congr rfl h1, sum_const, card_range]
        rw [sum_congr rfl hblock, ← smul_sum]
      rw [htr_F₀, htr_Em, hsF_sum, sum_range_mul_add r m]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_pow_char_pow]
      refine sum_congr rfl fun j _ => ?_
      rw [← pow_mul, hq_def, ← pow_mul, ← pow_add]
  refine ⟨Φ, S_seq, hΦ_one, hΦ_spec, hΦ_mul, hS_seq_eq, fun n hn1 => ?_⟩
  intro M_seq
  let U_all : Finset K_alg := (Ico 1 (n + 1)).biUnion U_set
  have hroot_in_Uall : ∀ g ∈ monicDegFinset F₀ n, ∀ z ∈ (g.map ι₀).roots, z ∈ U_all := by
    intro g hg z hz
    obtain ⟨hg_mon, hg_deg⟩ := mem_monicDegFinset_iff.mp hg
    have hz_int : IsIntegral F₀ z := by
      refine ⟨g, hg_mon, ?_⟩
      rw [← eval_map]
      exact isRoot_of_mem_roots hz
    let P_min := minpoly F₀ z
    have hP_dvd : P_min ∣ g := by
      refine minpoly.dvd F₀ z ?_
      rw [← eval_map_algebraMap]
      exact isRoot_of_mem_roots hz
    have hP_pos : 1 ≤ P_min.natDegree := minpoly.natDegree_pos hz_int
    have hP_le_n : P_min.natDegree ≤ n :=
      (natDegree_le_of_dvd hP_dvd hg_mon.ne_zero).trans_eq hg_deg
    let m := P_min.natDegree
    let L_sub := IntermediateField.adjoin F₀ ({z} : Set K_alg)
    have hfin_L : Module.finrank F₀ L_sub = m := IntermediateField.adjoin.finrank hz_int
    have : Module.Finite F₀ L_sub :=
      Module.finite_of_finrank_pos (by omega : 0 < Module.finrank F₀ L_sub)
    have hnat_L : Nat.card L_sub = q ^ m := by
      rw [Module.natCard_eq_pow_finrank (K := F₀) (V := L_sub),
        Nat.card_eq_fintype_card, hcard_F₀, hfin_L]
    have : Finite L_sub := Nat.finite_of_card_ne_zero (by rw [hnat_L]; positivity)
    let instFinL : Fintype L_sub := Fintype.ofFinite L_sub
    have hcard_L : Fintype.card L_sub = q ^ m := by
      rw [← Nat.card_eq_fintype_card, hnat_L]
    let z_L : L_sub := ⟨z, IntermediateField.subset_adjoin F₀ ({z} : Set K_alg) rfl⟩
    have hz_pow : z ^ (q ^ m) = z := by
      have hL := FiniteField.pow_card z_L
      rw [hcard_L] at hL
      exact congrArg Subtype.val hL
    rw [mem_biUnion]
    exact ⟨m, mem_Ico.mpr ⟨hP_pos, by omega⟩, (hmem_Uset hP_pos z).mpr hz_pow⟩
  have hlhs_count :
      (n : ℂ) * M_seq n =
        ∑ z ∈ U_all, ∑ k ∈ Ico 1 (n + 1),
          ∑ g ∈ (monicDegFinset F₀ n).filter (fun g =>
              k ≤ ((g.map ι₀).roots).count z), Φ g := by
    dsimp only [M_seq]
    rw [mul_sum]
    have hper_g : ∀ g ∈ monicDegFinset F₀ n,
        (n : ℂ) * Φ g =
          ∑ z ∈ U_all, (((g.map ι₀).roots.count z : ℕ) : ℂ) * Φ g := by
      intro g hg
      obtain ⟨_, hg_deg⟩ := mem_monicDegFinset_iff.mp hg
      rw [← sum_mul]
      congr 1
      rw [← Nat.cast_sum]
      congr 1
      have hcard_roots : ((g.map ι₀).roots).card = n := by
        rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map_eq_of_injective ι₀.injective, hg_deg]
      conv_lhs => rw [← hcard_roots, ← Multiset.toFinset_sum_count_eq ((g.map ι₀).roots)]
      refine sum_subset (fun z hz => ?_) (fun z _ hz => ?_)
      · exact hroot_in_Uall g hg z (Multiset.mem_toFinset.mp hz)
      · exact Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hz)
    rw [sum_congr rfl hper_g, sum_comm]
    refine sum_congr rfl fun z _ => ?_
    have htele_cnt : ∀ g ∈ monicDegFinset F₀ n,
        (((g.map ι₀).roots.count z : ℕ) : ℂ) * Φ g =
          ∑ k ∈ Ico 1 (n + 1), if k ≤ ((g.map ι₀).roots).count z then Φ g else 0 := by
      intro g hg
      obtain ⟨_, hg_deg⟩ := mem_monicDegFinset_iff.mp hg
      have hcnt_le : ((g.map ι₀).roots).count z ≤ n := by
        calc ((g.map ι₀).roots).count z
            ≤ ((g.map ι₀).roots).card := Multiset.count_le_card _ _
          _ = n := by
            rw [IsAlgClosed.card_roots_eq_natDegree,
              natDegree_map_eq_of_injective ι₀.injective, hg_deg]
      have hfilt_eq : (Ico 1 (n + 1)).filter (fun k => k ≤ ((g.map ι₀).roots).count z) =
          Ico 1 (((g.map ι₀).roots).count z + 1) := by
        ext k; simp only [mem_filter, mem_Ico]; omega
      rw [sum_ite, sum_const_zero, add_zero, hfilt_eq, sum_const, Nat.card_Ico,
        Nat.add_sub_cancel, nsmul_eq_mul]
    rw [sum_congr rfl htele_cnt, sum_comm]
    exact sum_congr rfl fun k _ => (sum_filter _ _).symm
  rw [hlhs_count]
  -- Evaluate the inner sum over `g ∈ monicDegFinset F₀ n` with `P_z ^ k ∣ g`:
  have hinner_zk : ∀ z (hz : z ∈ U_all), ∀ k ∈ Ico 1 (n + 1),
      (∑ g ∈ (monicDegFinset F₀ n).filter (fun g => k ≤ ((g.map ι₀).roots).count z), Φ g) =
        ∑ m ∈ Ico 1 (n + 1),
          if z ∈ U_set m ∧
              k * (frobenius_orbit_poly_props hr
                (by obtain ⟨m₀, hm₀, hzm₀⟩ := mem_biUnion.mp hz
                    exact ⟨m₀, (mem_Ico.mp hm₀).1,
                      hq_def ▸ (hmem_Uset (mem_Ico.mp hm₀).1 z).mp hzm₀⟩)).choose = m
          then z_val m z * M_seq (n - m) else 0 := by
    intro z hz k hk
    have hex_z : ∃ s : ℕ, 1 ≤ s ∧ z ^ ((p ^ r) ^ s) = z := by
      obtain ⟨m₀, hm₀, hzm₀⟩ := mem_biUnion.mp hz
      exact ⟨m₀, (mem_Ico.mp hm₀).1, hq_def ▸ (hmem_Uset (mem_Ico.mp hm₀).1 z).mp hzm₀⟩
    set pr := frobenius_orbit_poly_props hr hex_z
    set d_z := pr.choose
    set P_z := pr.choose_spec.choose
    obtain ⟨hd_pos, hd_iff, hPz_mon, hPz_deg, _, _, hPz_dvd⟩ := pr.choose_spec.choose_spec
    have hk1 : 1 ≤ k := (mem_Ico.mp hk).1
    let m_prod := k * d_z
    have hm_pos : 1 ≤ m_prod := Nat.mul_pos hk1 hd_pos
    by_cases hm_le : m_prod ≤ n
    · -- Unique `m = m_prod ∈ Ico 1 (n + 1)`:
      rw [sum_eq_single m_prod]
      · have hz_in_m : z ∈ U_set m_prod :=
          (hmem_Uset hm_pos z).mpr
            (hq_def.symm ▸ (hd_iff m_prod hm_pos).mpr ⟨k, (Nat.mul_comm _ _).symm⟩)
        rw [ite_eq_left ⟨hz_in_m, rfl⟩]
        -- Note `z_val m_prod z = Φ (P_z ^ k)` by proof irrelevance:
        have hzval_eq : z_val m_prod z = Φ (P_z ^ k) := by
          dsimp only [z_val]
          have hzm_p : z ^ (q ^ m_prod) = z := (hmem_Uset hm_pos z).mp hz_in_m
          rw [dite_eq_left ⟨hm_pos, hzm_p⟩]
          have hdiv_k : m_prod / d_z = k := Nat.mul_div_cancel k hd_pos
          -- By proof irrelevance on `hex_z : Prop`, `pr` matches:
          have hpr_eq : frobenius_orbit_poly_props hr ⟨m_prod, hm_pos, hq_def ▸ hzm_p⟩ = pr := rfl
          rw [hpr_eq]
          change Φ (P_z ^ (m_prod / d_z)) = Φ (P_z ^ k)
          rw [hdiv_k]
        rw [hzval_eq, mul_sum]
        -- Biject `h ∈ monicDegFinset F₀ (n - m_prod)` onto `g = P_z ^ k * h`!
        symm
        refine sum_bij (fun h _ => P_z ^ k * h) ?_ ?_ ?_ ?_
        · intro h hh
          obtain ⟨hh_mon, hh_deg⟩ := mem_monicDegFinset_iff.mp hh
          have hg_mon : (P_z ^ k * h).Monic := (hPz_mon.pow k).mul hh_mon
          have hg_deg : (P_z ^ k * h).natDegree = n := by
            rw [natDegree_mul (hPz_mon.pow k).ne_zero hh_mon.ne_zero,
              natDegree_pow, hPz_deg, hh_deg]
            dsimp only [m_prod, d_z] at hm_le ⊢
            omega
          rw [mem_filter, mem_monicDegFinset_iff]
          exact ⟨⟨hg_mon, hg_deg⟩, (hPz_dvd _ k hg_mon).mp ⟨h, rfl⟩⟩
        · intro h₁ _ h₂ _ heq
          exact mul_left_cancel₀ (hPz_mon.pow k).ne_zero heq
        · intro g hg
          rw [mem_filter, mem_monicDegFinset_iff] at hg
          obtain ⟨⟨hg_mon, hg_deg⟩, hcnt⟩ := hg
          obtain ⟨h, rfl⟩ := (hPz_dvd g k hg_mon).mpr hcnt
          have hh_ne : h ≠ 0 := right_ne_zero_of_mul hg_mon.ne_zero
          have hh_mon : h.Monic := by
            rw [Monic]
            have hlc : (P_z ^ k).leadingCoeff * h.leadingCoeff = 1 := by
              rw [← leadingCoeff_mul]
              exact hg_mon.leadingCoeff
            rwa [(hPz_mon.pow k).leadingCoeff, one_mul] at hlc
          have hh_deg : h.natDegree = n - m_prod := by
            rw [natDegree_mul (hPz_mon.pow k).ne_zero hh_ne,
              natDegree_pow, hPz_deg] at hg_deg
            dsimp only [m_prod, d_z] at hg_deg ⊢
            omega
          exact ⟨h, mem_monicDegFinset_iff.mpr ⟨hh_mon, hh_deg⟩, rfl⟩
        · intro h hh
          exact (hΦ_mul (P_z ^ k) h (hPz_mon.pow k) (mem_monicDegFinset_iff.mp hh).1).symm
      · intro m _ hm_ne
        exact ite_eq_right fun h => hm_ne h.2.symm
      · intro hnot; exact absurd (mem_Ico.mpr ⟨hm_pos, by omega⟩) hnot
    · -- `k * d_z > n`: filter is empty AND RHS sum is `0`!
      have hfilt_empty :
          (monicDegFinset F₀ n).filter (fun g => k ≤ ((g.map ι₀).roots).count z) = ∅ := by
        ext g
        simp only [mem_filter, notMem_empty, iff_false, not_and]
        intro hg hcnt
        obtain ⟨hg_mon, hg_deg⟩ := mem_monicDegFinset_iff.mp hg
        have hdvd := (hPz_dvd g k hg_mon).mpr hcnt
        have hle := (natDegree_le_of_dvd hdvd hg_mon.ne_zero).trans_eq hg_deg
        rw [natDegree_pow, hPz_deg] at hle
        exact hm_le hle
      rw [hfilt_empty, sum_empty, eq_comm]
      refine sum_eq_zero fun m hm => ite_eq_right fun h => ?_
      have hm_le_n : m ≤ n := by have := (mem_Ico.mp hm).2; omega
      exact hm_le (by dsimp only [m_prod]; rw [h.2]; exact hm_le_n)
  -- Swap sums `(z, k, m)` -> `(m, z, k)` and collapse the unique `k = m / d_z`!
  have hcongr_z : ∀ z ∈ U_all,
      (∑ k ∈ Ico 1 (n + 1),
          ∑ g ∈ (monicDegFinset F₀ n).filter (fun g => k ≤ ((g.map ι₀).roots).count z), Φ g) =
        ∑ m ∈ Ico 1 (n + 1), if z ∈ U_set m then z_val m z * M_seq (n - m) else 0 := by
    intro z hz
    rw [sum_congr rfl fun k hk => hinner_zk z hz k hk, sum_comm]
    refine sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (mem_Ico.mp hm).1
    have hm_le_n : m ≤ n := by have := (mem_Ico.mp hm).2; omega
    have hex_z : ∃ s : ℕ, 1 ≤ s ∧ z ^ ((p ^ r) ^ s) = z := by
      obtain ⟨m₀, hm₀, hzm₀⟩ := mem_biUnion.mp hz
      exact ⟨m₀, (mem_Ico.mp hm₀).1, hq_def ▸ (hmem_Uset (mem_Ico.mp hm₀).1 z).mp hzm₀⟩
    set pr := frobenius_orbit_poly_props hr hex_z
    set d_z := pr.choose
    obtain ⟨hd_pos, hd_iff, _⟩ := pr.choose_spec.choose_spec
    by_cases hzm : z ∈ U_set m
    · rw [ite_eq_left hzm]
      have hdvd : d_z ∣ m := (hd_iff m hm1).mp (hq_def ▸ (hmem_Uset hm1 z).mp hzm)
      let k₀ := m / d_z
      have hk₀_pos : 1 ≤ k₀ := Nat.div_pos (Nat.le_of_dvd hm1 hdvd) hd_pos
      have hk₀_le : k₀ ≤ n := (Nat.div_le_self m d_z).trans hm_le_n
      rw [sum_eq_single k₀]
      · exact ite_eq_left ⟨hzm, Nat.div_mul_cancel hdvd⟩
      · intro k _ hk_ne
        refine ite_eq_right fun ⟨_, hkm⟩ => hk_ne ?_
        have hk_eq : k = m / d_z := by rw [← hkm, Nat.mul_div_cancel _ hd_pos]
        exact hk_eq
      · intro hnot; exact absurd (mem_Ico.mpr ⟨hk₀_pos, by omega⟩) hnot
    · rw [ite_eq_right hzm]
      exact sum_eq_zero fun k _ => ite_eq_right fun h => hzm h.1
  rw [sum_congr rfl hcongr_z, sum_comm]
  refine sum_congr rfl fun m hm => ?_
  have hsub_m : U_set m ⊆ U_all := subset_biUnion_of_mem U_set hm
  rw [sum_ite, sum_const_zero, add_zero, ← sum_mul]
  have hfilt_U : U_all.filter (· ∈ U_set m) = U_set m := by
    ext z; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub_m h, h⟩⟩
  rw [hfilt_U]

end CarlitzFrobeniusBridge

section KloostermanFrobeniusHelpers

/-- Every nontrivial additive character `ψ : AddChar F ℂ` on a finite `ZMod p`-field `F` has the
form `(traceAddChar p F).mulShift u` for some nonzero `u : F`. -/
private theorem exists_mulShift_traceAddChar (p : ℕ) [Fact p.Prime]
    (F : Type u) [Field F] [Finite F] [Algebra (ZMod p) F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    ∃ u : F, u ≠ 0 ∧ ψ = (traceAddChar p F).mulShift u := by
  classical
  let instFinF : Fintype F := Fintype.ofFinite F
  have hp_prime : p.Prime := Fact.out
  have : CharP F p := (Algebra.charP_iff (ZMod p) F p).mp (ZMod.charP p)
  -- Every `ψ x` satisfies `(ψ x) ^ p = 1`, hence lies in `Set.range ZMod.stdAddChar`:
  have hval_in_std : ∀ x : F, ∃ c : ZMod p, ZMod.stdAddChar c = ψ x := by
    have hpoly_ne : ((X : ℂ[X]) ^ p - 1) ≠ 0 := by
      intro h0
      have hd := congrArg (fun P : ℂ[X] => P.coeff p) h0
      rw [coeff_zero, coeff_sub, coeff_X_pow, ite_eq_left rfl,
        coeff_one, ite_eq_right hp_prime.ne_zero, sub_zero] at hd
      exact one_ne_zero hd
    have hdeg_le : ((X : ℂ[X]) ^ p - 1).natDegree ≤ p := by
      rw [sub_eq_add_neg]
      refine (natDegree_add_le _ _).trans (max_le (by rw [natDegree_X_pow]) ?_)
      rw [natDegree_neg, natDegree_one]
      exact Nat.zero_le p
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
  -- Trace pairing `u ↦ (x ↦ trace (u * x))` is injective hence surjective on finite-dim `F`:
  let trPair : F →ₗ[ZMod p] (F →ₗ[ZMod p] ZMod p) :=
    { toFun := fun u =>
        { toFun := fun x => Algebra.trace (ZMod p) F (u * x)
          map_add' := fun x y => by rw [mul_add, map_add]
          map_smul' := fun c x => by rw [mul_smul_comm, LinearMap.map_smul, RingHom.id_apply] }
      map_add' := fun u v => by ext x; simp [add_mul]
      map_smul' := fun c u => by ext x; simp }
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

/-- Vieta formulas for the sum and reciprocal sum of a multiset of roots of a monic polynomial. -/
private theorem multiset_prod_roots_sum_and_inv_sum {K : Type*} [Field K] :
    ∀ (m : Multiset K), 1 ≤ m.card →
      let P : K[X] := (m.map fun z => X - C z).prod
      P.coeff (m.card - 1) = -m.sum ∧
        ((∀ z ∈ m, z ≠ 0) → -P.coeff 1 * (P.coeff 0)⁻¹ = (m.map Inv.inv).sum) := by
  intro m hm_pos
  induction m using Multiset.induction_on with
  | empty => simp at hm_pos
  | cons a s ih =>
    intro P
    have hP_def : P = (X - C a) * (s.map fun z => X - C z).prod := by
      dsimp only [P]
      rw [Multiset.map_cons, Multiset.prod_cons]
    let Ps : K[X] := (s.map fun z => X - C z).prod
    have hPs_mon : Ps.Monic := monic_multisetProd_X_sub_C s
    have hPs_deg : Ps.natDegree = s.card := by
      have hgen : ∀ t : Multiset K,
          ((t.map fun z => X - C z : Multiset K[X]).prod).natDegree = t.card := by
        intro t
        induction t using Multiset.induction_on with
        | empty => simp
        | cons b t iht =>
          rw [Multiset.map_cons, Multiset.prod_cons,
            natDegree_mul (X_sub_C_ne_zero b) (monic_multisetProd_X_sub_C t).ne_zero,
            natDegree_X_sub_C, iht, Multiset.card_cons, add_comm]
      exact hgen s
    by_cases hs0 : s.card = 0
    · have hs_emp : s = 0 := Multiset.card_eq_zero.mp hs0
      subst hs_emp
      have hP_lin : P = X - C a := by simp [hP_def]
      constructor
      · simp [hP_lin]
      · intro hnz
        have ha_ne : a ≠ 0 := hnz a (Multiset.mem_cons_self a 0)
        rw [hP_lin, sub_eq_add_neg, coeff_add, coeff_X_one, coeff_neg,
          coeff_C_of_ne_zero one_ne_zero,
          neg_zero, add_zero, coeff_add, coeff_X_zero, zero_add, coeff_neg, coeff_C_zero,
          Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero, add_zero]
        field_simp [ha_ne]
    · have hs1 : 1 ≤ s.card := by omega
      obtain ⟨ih_sum, ih_inv⟩ := ih hs1
      change Ps.coeff (s.card - 1) = -s.sum at ih_sum
      constructor
      · rw [Multiset.card_cons, Nat.add_sub_cancel, Multiset.sum_cons, hP_def]
        change ((X - C a) * Ps).coeff s.card = -(a + s.sum)
        have hsub : s.card = (s.card - 1) + 1 := by omega
        rw [sub_mul, coeff_sub, coeff_C_mul, ← hPs_deg, hPs_mon.coeff_natDegree, mul_one]
        conv_lhs => arg 1; rw [hPs_deg, hsub, coeff_X_mul]
        rw [ih_sum]
        ring
      · intro hnz
        have ha_ne : a ≠ 0 := hnz a (Multiset.mem_cons_self a s)
        have hs_nz : ∀ z ∈ s, z ≠ 0 := fun z hz => hnz z (Multiset.mem_cons_of_mem hz)
        have hPs_c0_ne : Ps.coeff 0 ≠ 0 := by
          rw [coeff_zero_eq_eval_zero]
          dsimp only [Ps]
          have hev : ∀ t : Multiset K, (∀ z ∈ t, z ≠ 0) →
              (t.map fun z => X - C z : Multiset K[X]).prod.eval 0 ≠ 0 := by
            intro t
            induction t using Multiset.induction_on with
            | empty => intro _; simp
            | cons b t iht =>
              intro hbt
              rw [Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_sub, eval_X, eval_C,
                zero_sub]
              exact mul_ne_zero (neg_ne_zero.mpr (hbt b (Multiset.mem_cons_self b t)))
                (iht fun z hz => hbt z (Multiset.mem_cons_of_mem hz))
          exact hev s hs_nz
        have hinv_s : -Ps.coeff 1 * (Ps.coeff 0)⁻¹ = (s.map Inv.inv).sum := ih_inv hs_nz
        rw [Multiset.map_cons, Multiset.sum_cons, ← hinv_s, hP_def]
        change -(((X - C a) * Ps).coeff 1) * (((X - C a) * Ps).coeff 0)⁻¹ = _
        have hc0 : ((X - C a) * Ps).coeff 0 = -a * Ps.coeff 0 := by
          rw [sub_mul, coeff_sub, coeff_X_mul_zero, zero_sub, coeff_C_mul, neg_mul]
        have hc1 : ((X - C a) * Ps).coeff 1 = Ps.coeff 0 - a * Ps.coeff 1 := by
          rw [sub_mul, coeff_sub, show (1 : ℕ) = 0 + 1 from rfl, coeff_X_mul, coeff_C_mul]
        rw [hc0, hc1]
        field_simp [ha_ne, hPs_c0_ne]
        ring

/-- `Algebra.trace` is invariant under `(ZMod p)`-algebra equivalences of finite fields. -/
private theorem trace_algEquiv {p : ℕ} [Fact p.Prime]
    {F₁ : Type*} {F₂ : Type*} [Field F₁] [Finite F₁] [Algebra (ZMod p) F₁]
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
  exact sum_congr rfl fun i _ => map_pow e y _

/-- Transport `kloostermanSum (traceAddChar p F) 1 a` along a `(ZMod p)`-algebra equivalence. -/
private theorem kloostermanSum_trace_algEquiv {p : ℕ} [Fact p.Prime]
    {F₁ : Type*} {F₂ : Type*} [Field F₁] [Fintype F₁] [DecidableEq F₁] [Algebra (ZMod p) F₁]
    [Field F₂] [Fintype F₂] [DecidableEq F₂] [Algebra (ZMod p) F₂]
    (e : F₁ ≃ₐ[ZMod p] F₂) (a : F₁) :
    kloostermanSum (traceAddChar p F₁) 1 a =
      kloostermanSum (traceAddChar p F₂) 1 (e a) := by
  dsimp only [kloostermanSum, traceAddChar]
  refine Fintype.sum_equiv (Units.mapEquiv e.toMulEquiv) _ _ fun x => ?_
  simp only [AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe]
  congr 1
  rw [trace_algEquiv e]
  congr 1
  rw [one_mul, one_mul, map_add, map_mul, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val,
    map_inv₀]
  rfl

end KloostermanFrobeniusHelpers

/-- Carlitz–Weil exact Frobenius eigenvalue factorization of Kloosterman sums over extensions:
for every `a ≠ 0`, there exist `α, β : ℂ` with `α + β = -K(1, a; traceAddChar p F)`,
`α * β = |F|`, and `‖α‖ = ‖β‖ = √|F|`. -/
theorem exists_kloosterman_frobenius_roots (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] {a : F} (ha : a ≠ 0) :
    ∃ α β : ℂ, α + β = -kloostermanSum (traceAddChar p F) 1 a ∧
      α * β = (Fintype.card F : ℂ) ∧
      ‖α‖ = Real.sqrt (Fintype.card F) ∧ ‖β‖ = Real.sqrt (Fintype.card F) := by
  classical
  have hp_prime : p.Prime := Fact.out
  have hcharF : CharP F p := (Algebra.charP_iff (ZMod p) F p).mp (ZMod.charP p)
  -- Transport `F : Type u` to `F₀ := GaloisField p r : Type 0`!
  let r := Module.finrank (ZMod p) F
  obtain ⟨hcard_F, hr_pos⟩ := card_eq_pow_finrank_and_pos p F
  let F₀ := GaloisField p r
  let instFinF₀ : Fintype F₀ := Fintype.ofFinite F₀
  let e₀ : F ≃ₐ[ZMod p] F₀ := GaloisField.algEquivGaloisFieldOfFintype p r hcard_F
  let a₀ : F₀ := e₀ a
  have ha₀ : a₀ ≠ 0 := (map_ne_zero_iff e₀ e₀.injective).mpr ha
  have hcard_eq : Fintype.card F = Fintype.card F₀ := Fintype.card_congr e₀.toEquiv
  have hK_eq : kloostermanSum (traceAddChar p F) 1 a =
      kloostermanSum (traceAddChar p F₀) 1 a₀ :=
    kloostermanSum_trace_algEquiv e₀ a
  rw [hK_eq, hcard_eq]
  -- Apply `carlitz_frobenius_recurrence` with `allowZero = false` and `θ z = z + ι₀ a₀ * z⁻¹`:
  let K_alg := AlgebraicClosure F₀
  let ι₀ : F₀ →+* K_alg := algebraMap F₀ K_alg
  have : ExpChar K_alg p := expChar_algebraicClosure_galoisField p r
  have hcard_F₀ : Fintype.card F₀ = p ^ r := hcard_eq ▸ hcard_F
  let θ_K (z : K_alg) : K_alg := z + ι₀ a₀ * z⁻¹
  have hθ_frob : ∀ z : K_alg, θ_K (z ^ (p ^ r)) = (θ_K z) ^ (p ^ r) := by
    intro z
    dsimp only [θ_K]
    have ha_pow : (ι₀ a₀) ^ (p ^ r) = ι₀ a₀ := by
      rw [← map_pow, ← hcard_F₀, FiniteField.pow_card]
    rw [add_pow_char_pow _ _ p r, mul_pow, inv_pow, ha_pow]
  obtain ⟨Φ, S_seq, hΦ_one, hΦ_spec, _, hS_ext, hS_rec⟩ :=
    carlitz_frobenius_recurrence hr_pos false θ_K hθ_frob
  -- Evaluate `Φ g` explicitly for monic `g : F₀[X]` of degree `n ≥ 1` with `g.coeff 0 ≠ 0`:
  have hΦ_closed : ∀ {n : ℕ} (_ : 1 ≤ n) {g : F₀[X]}, g.Monic → g.natDegree = n →
      Φ g = if g.coeff 0 = 0 then 0
        else traceAddChar p F₀ (-g.coeff (n - 1) - a₀ * g.coeff 1 * (g.coeff 0)⁻¹) := by
    intro n hn1 g hg_mon hg_deg
    split_ifs with hc0
    · exact (hΦ_spec g hg_mon).1 ⟨rfl, hc0⟩
    · obtain ⟨s_F, hs_F, hΦ_g⟩ := (hΦ_spec g hg_mon).2 (Or.inr hc0)
      rw [hΦ_g]
      congr 1
      apply ι₀.injective
      rw [hs_F]
      -- Express `(g.map ι₀)` as `((g.map ι₀).roots.map fun z => X - C z).prod`:
      let Rg := (g.map ι₀).roots
      have hRg_card : Rg.card = n := by
        rw [IsAlgClosed.card_roots_eq_natDegree,
          natDegree_map_eq_of_injective ι₀.injective, hg_deg]
      have hprod_Rg : (Rg.map fun z => X - C z).prod = g.map ι₀ :=
        prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hg_mon.map ι₀)
          IsAlgClosed.card_roots_eq_natDegree
      have hRg_nz : ∀ z ∈ Rg, z ≠ 0 := by
        intro z hz rfl
        have hroot := isRoot_of_mem_roots hz
        rw [IsRoot.def, ← coeff_zero_eq_eval_zero, coeff_map] at hroot
        exact hc0 (ι₀.injective (hroot.trans (map_zero ι₀).symm))
      have hboth := multiset_prod_roots_sum_and_inv_sum Rg (hRg_card ▸ hn1)
      dsimp only at hboth
      obtain ⟨hsum1, hsum_inv⟩ := hboth
      rw [hprod_Rg, hRg_card] at hsum1
      rw [hprod_Rg] at hsum_inv
      have hmap_sum : (Rg.map θ_K).sum = Rg.sum + ι₀ a₀ * (Rg.map Inv.inv).sum := by
        induction Rg using Multiset.induction_on with
        | empty => simp
        | cons b s ihs =>
          simp only [Multiset.map_cons, Multiset.sum_cons, θ_K]
          rw [ihs]
          ring
      rw [hmap_sum, ← hsum_inv hRg_nz]
      have hsum1' : Rg.sum = -ι₀ (g.coeff (n - 1)) := by
        rw [coeff_map] at hsum1
        linear_combination hsum1
      have hinv1' : -(g.map ι₀).coeff 1 * ((g.map ι₀).coeff 0)⁻¹ =
          -ι₀ (g.coeff 1) * (ι₀ (g.coeff 0))⁻¹ := by
        rw [coeff_map, coeff_map]
      rw [hsum1', hinv1', ι₀.map_sub, ι₀.map_neg, ι₀.map_mul, ι₀.map_mul, map_inv₀]
      ring
  -- Compute `M_seq 0 = 1`, `M_seq 1 = K_1`, `M_seq 2 = q`, and `M_seq n = 0` for `n ≥ 3`!
  let M_seq (k : ℕ) : ℂ := ∑ g ∈ monicDegFinset F₀ k, Φ g
  have hM0 : M_seq 0 = 1 := by
    rw [show M_seq 0 = ∑ g ∈ monicDegFinset F₀ 0, Φ g from rfl, monicDegFinset_zero,
      sum_singleton, hΦ_one]
  have hM_eval : ∀ (k : ℕ) (hk : 1 ≤ k),
      M_seq k = ∑ c : Fin k → F₀,
        if c ⟨0, hk⟩ = 0 then (0 : ℂ)
        else traceAddChar p F₀
          (-(monicOfTuple k c).coeff (k - 1) -
            a₀ * (monicOfTuple k c).coeff 1 * (c ⟨0, hk⟩)⁻¹) := by
    intro k hk
    dsimp only [M_seq, monicDegFinset]
    rw [sum_image (fun _ _ _ _ h => monicOfTuple_injective k h)]
    refine sum_congr rfl fun c _ => ?_
    obtain ⟨hm, hd⟩ := monicOfTuple_monic_and_deg k c
    rw [hΦ_closed hk hm hd, monicOfTuple_coeff_lt c hk]
  have hM1 : M_seq 1 = kloostermanSum (traceAddChar p F₀) 1 a₀ := by
    rw [hM_eval 1 le_rfl]
    have hsum1 :
        (∑ c : Fin 1 → F₀,
            if c ⟨0, (le_rfl : 1 ≤ 1)⟩ = 0 then (0 : ℂ)
            else traceAddChar p F₀
              (-(monicOfTuple 1 c).coeff (1 - 1) -
                a₀ * (monicOfTuple 1 c).coeff 1 * (c ⟨0, (le_rfl : 1 ≤ 1)⟩)⁻¹)) =
          ∑ c : Fin 1 → F₀,
            if c 0 = 0 then (0 : ℂ)
            else traceAddChar p F₀ (-c 0 + a₀ * (-c 0)⁻¹) := by
      refine sum_congr rfl fun c _ => ?_
      obtain ⟨hm, hd⟩ := monicOfTuple_monic_and_deg 1 c
      have hc0 : (monicOfTuple 1 c).coeff 0 = c 0 := monicOfTuple_coeff_lt c (by decide)
      have hc1 : (monicOfTuple 1 c).coeff 1 = 1 := by simpa only [hd] using hm.coeff_natDegree
      change (if c 0 = 0 then (0 : ℂ) else traceAddChar p F₀
        (-(monicOfTuple 1 c).coeff (1 - 1) - a₀ * (monicOfTuple 1 c).coeff 1 * (c 0)⁻¹)) = _
      rw [Nat.sub_self, hc0, hc1]
      split_ifs with hz
      · rfl
      · congr 2; field_simp [hz]; ring
    rw [hsum1]
    -- Biject `c : Fin 1 → F₀` with `y = -c 0 : F₀`, then restrict to `F₀ˣ`!
    let e_fin1 : (Fin 1 → F₀) ≃ F₀ :=
      { toFun := fun c => -c 0
        invFun := fun y _ => -y
        left_inv := fun c => by funext i; fin_cases i; simp
        right_inv := fun y => neg_neg y }
    rw [Fintype.sum_equiv e_fin1 _ (fun y : F₀ =>
      if y = 0 then (0 : ℂ) else traceAddChar p F₀ (y + a₀ * y⁻¹)) (fun c => by
        dsimp only [e_fin1, Equiv.coe_fn_mk]
        have h0_iff : (c 0 = 0) ↔ (-c 0 = 0) := neg_eq_zero.symm
        by_cases hc : c 0 = 0
        · rw [ite_eq_left hc, ite_eq_left (h0_iff.mp hc)]
        · rw [ite_eq_right hc, ite_eq_right (mt h0_iff.mpr hc)]),
      kloostermanSum_one_eq_sum_ite]
  have hM2 : M_seq 2 = (Fintype.card F₀ : ℂ) := by
    rw [hM_eval 2 (by decide)]
    have hsum2 :
        (∑ c : Fin 2 → F₀,
            if c ⟨0, by decide⟩ = 0 then (0 : ℂ)
            else traceAddChar p F₀
              (-(monicOfTuple 2 c).coeff (2 - 1) -
                a₀ * (monicOfTuple 2 c).coeff 1 * (c ⟨0, by decide⟩)⁻¹)) =
          ∑ c : Fin 2 → F₀,
            if c 0 = 0 then (0 : ℂ)
            else traceAddChar p F₀ (-c 1 * (1 + a₀ * (c 0)⁻¹)) := by
      refine sum_congr rfl fun c _ => ?_
      have hc1 : (monicOfTuple 2 c).coeff 1 = c 1 := monicOfTuple_coeff_lt c (by decide)
      change (if c 0 = 0 then (0 : ℂ) else traceAddChar p F₀
        (-(monicOfTuple 2 c).coeff (2 - 1) - a₀ * (monicOfTuple 2 c).coeff 1 * (c 0)⁻¹)) = _
      rw [show (2 - 1 : ℕ) = 1 from rfl, hc1]
      split_ifs with hz
      · rfl
      · congr 2; ring
    rw [hsum2]
    -- Split `Fin 2 → F₀` into `(c 0, c 1) : F₀ × F₀`:
    let e_fin2 : (Fin 2 → F₀) ≃ F₀ × F₀ :=
      { toFun := fun c => (c 0, c 1)
        invFun := fun pq i => if i = 0 then pq.fst else pq.snd
        left_inv := fun c => by funext i; fin_cases i <;> rfl
        right_inv := fun pq => by ext <;> rfl }
    have heq_e2 : (∑ c : Fin 2 → F₀,
        if c 0 = 0 then (0 : ℂ) else traceAddChar p F₀ (-c 1 * (1 + a₀ * (c 0)⁻¹))) =
        ∑ pq : F₀ × F₀,
          if pq.fst = 0 then (0 : ℂ) else traceAddChar p F₀ (-pq.snd * (1 + a₀ * (pq.fst)⁻¹)) :=
      Fintype.sum_equiv e_fin2 _ _ (fun _ => rfl)
    rw [heq_e2, Fintype.sum_prod_type]
    -- Sum over `c₁ : F₀` vanishes unless `c₀ = -a₀` (where `c₀ ≠ 0` since `a₀ ≠ 0`):
    rw [sum_eq_single (-a₀)]
    · have hna_ne : -a₀ ≠ 0 := neg_ne_zero.mpr ha₀
      have hinv_cancel : (1 : F₀) + a₀ * (-a₀)⁻¹ = 0 := by
        rw [inv_neg, mul_neg, mul_inv_cancel₀ ha₀, add_neg_cancel]
      simp only [hna_ne, ↓reduceIte, hinv_cancel, mul_zero, (traceAddChar p F₀).map_zero_eq_one,
        sum_const, card_univ, nsmul_eq_mul, mul_one]
    · intro c₀ _ hc_ne
      by_cases hc0 : c₀ = 0
      · simp [hc0]
      · simp only [hc0, ↓reduceIte]
        have hw_ne : (1 : F₀) + a₀ * c₀⁻¹ ≠ 0 := by
          intro h0
          apply hc_ne
          have h1 : a₀ * c₀⁻¹ = -1 := eq_neg_of_add_eq_zero_right h0
          have h2 := congrArg (· * c₀) h1
          rw [inv_mul_cancel_right₀ hc0, neg_one_mul] at h2
          linear_combination h2
        have hrew : (∑ c₁ : F₀, traceAddChar p F₀ (-c₁ * (1 + a₀ * c₀⁻¹))) =
            ∑ c₁ : F₀, traceAddChar p F₀ ((-(1 + a₀ * c₀⁻¹)) * c₁) :=
          sum_congr rfl fun c₁ _ => by congr 1; ring
        rw [hrew]
        exact sum_addChar_mul_left_eq_zero (traceAddChar_ne_one p F₀) (neg_ne_zero.mpr hw_ne)
    · intro hnot; exact absurd (mem_univ (-a₀)) hnot
  have hM_ge3 : ∀ n : ℕ, 3 ≤ n → M_seq n = 0 := by
    intro n hn3
    rw [hM_eval n (by omega)]
    have hterm_n : ∀ c : Fin n → F₀,
        (if c ⟨0, by omega⟩ = 0 then (0 : ℂ)
          else traceAddChar p F₀
            (-(monicOfTuple n c).coeff (n - 1) -
              a₀ * (monicOfTuple n c).coeff 1 * (c ⟨0, by omega⟩)⁻¹)) =
          if c ⟨0, by omega⟩ = 0 then 0
          else traceAddChar p F₀ (-c ⟨n - 1, by omega⟩) *
            traceAddChar p F₀ (-a₀ * c ⟨1, by omega⟩ * (c ⟨0, by omega⟩)⁻¹) := by
      intro c
      rw [monicOfTuple_coeff_lt c (by omega : 1 < n),
        monicOfTuple_coeff_lt c (by omega : n - 1 < n)]
      split_ifs with hz
      · rfl
      · rw [← (traceAddChar p F₀).map_add_eq_mul]
        congr 1
        ring
    simp_rw [hterm_n]
    -- Split `Fin n → F₀` at `idx_top := ⟨n - 1, by omega⟩`, which is distinct from `0` and `1`!
    let idx_top : Fin n := ⟨n - 1, by omega⟩
    rw [← (Equiv.piSplitAt idx_top fun _ : Fin n => F₀).symm.sum_comp]
    rw [Fintype.sum_prod_type]
    -- Swap so `c_top : F₀` is the inner sum!
    rw [sum_comm]
    refine sum_eq_zero fun c_rest _ => ?_
    have h0_ne : (⟨0, by omega⟩ : Fin n) ≠ idx_top := by
      intro h; have hv := congrArg Fin.val h; dsimp [idx_top] at hv; omega
    have h1_ne : (⟨1, by omega⟩ : Fin n) ≠ idx_top := by
      intro h; have hv := congrArg Fin.val h; dsimp [idx_top] at hv; omega
    have hpull :
        (∑ c_top : F₀,
            (fun c : Fin n → F₀ =>
              if c ⟨0, by omega⟩ = 0 then (0 : ℂ)
              else traceAddChar p F₀ (-c idx_top) *
                traceAddChar p F₀ (-a₀ * c ⟨1, by omega⟩ * (c ⟨0, by omega⟩)⁻¹))
            ((Equiv.piSplitAt idx_top fun _ => F₀).symm (c_top, c_rest))) =
          (if c_rest ⟨⟨0, by omega⟩, h0_ne⟩ = 0 then (0 : ℂ)
           else traceAddChar p F₀
             (-a₀ * c_rest ⟨⟨1, by omega⟩, h1_ne⟩ *
              (c_rest ⟨⟨0, by omega⟩, h0_ne⟩)⁻¹)) *
            ∑ c_top : F₀, traceAddChar p F₀ ((-1 : F₀) * c_top) := by
      rw [mul_sum]
      refine sum_congr rfl fun c_top _ => ?_
      dsimp only
      have htop_val :
          ((Equiv.piSplitAt idx_top fun _ => F₀).symm (c_top, c_rest)) idx_top = c_top := by
        simp [Equiv.piSplitAt]
      have h0_val :
          ((Equiv.piSplitAt idx_top fun _ => F₀).symm (c_top, c_rest)) ⟨0, by omega⟩ =
            c_rest ⟨⟨0, by omega⟩, h0_ne⟩ := by
        simp [Equiv.piSplitAt, h0_ne]
      have h1_val :
          ((Equiv.piSplitAt idx_top fun _ => F₀).symm (c_top, c_rest)) ⟨1, by omega⟩ =
            c_rest ⟨⟨1, by omega⟩, h1_ne⟩ := by
        simp [Equiv.piSplitAt, h1_ne]
      rw [htop_val, h0_val, h1_val, neg_one_mul]
      split_ifs <;> ring
    rw [hpull,
      sum_addChar_mul_left_eq_zero (traceAddChar_ne_one p F₀) (neg_ne_zero.mpr one_ne_zero),
      mul_zero]
  -- Factor `P_quad := X ^ 2 + (C (M_seq 1) * X + C (M_seq 2))` over `ℂ` into `(X - α) * (X - β)`!
  let P_quad : ℂ[X] := X ^ 2 + C (M_seq 1) * X + C (M_seq 2)
  have hPq_mon_deg : P_quad.Monic ∧ P_quad.natDegree = 2 := by
    have hrest_lt : (C (M_seq 1) * X + C (M_seq 2)).natDegree < 2 :=
      (natDegree_add_le _ _).trans_lt
        (max_lt ((natDegree_C_mul_le _ _).trans_lt (by simp)) (by simp))
    simpa only [P_quad, add_assoc] using monic_and_natDegree_X_pow_add hrest_lt
  have hPq_mon : P_quad.Monic := hPq_mon_deg.1
  have hPq_deg : P_quad.natDegree = 2 := hPq_mon_deg.2
  obtain ⟨α_vec, hPq_fac, _⟩ := exists_algClosed_linear_factors 2 P_quad hPq_mon hPq_deg
  let α := α_vec 0
  let β := α_vec 1
  have hfac2 : P_quad = (X - C α) * (X - C β) := by
    rw [hPq_fac, Fin.prod_univ_two]
  have hvieta_sum : α + β = -M_seq 1 := by
    have hc1 := congrArg (fun P : ℂ[X] => P.coeff 1) hfac2
    dsimp only [P_quad] at hc1
    rw [coeff_add, coeff_add, coeff_X_pow, ite_eq_right (by decide), zero_add, coeff_C_mul,
      coeff_X_one, mul_one, coeff_C, ite_eq_right (by decide), add_zero] at hc1
    have hrhs : ((X - C α) * (X - C β)).coeff 1 = -(α + β) := by
      have heq : (X - C α) * (X - C β) = X ^ 2 - C (α + β) * X + C (α * β) := by
        rw [map_add, map_mul]; ring
      rw [heq, coeff_add, coeff_sub, coeff_X_pow, ite_eq_right (by decide), zero_sub,
        coeff_C_mul, coeff_X_one, mul_one, coeff_C, ite_eq_right (by decide), add_zero]
    linear_combination hc1 + hrhs
  have hvieta_prod : α * β = M_seq 2 := by
    have hc0 := congrArg (fun P : ℂ[X] => P.coeff 0) hfac2
    rw [coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero] at hc0
    dsimp only [P_quad] at hc0
    simp only [eval_add, eval_pow, eval_mul, eval_sub, eval_C, eval_X,
      zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, zero_sub, neg_mul_neg] at hc0
    exact hc0.symm
  -- Match coefficients of `∏ i : Fin 2, (X - C (α_vec i))` with `M_seq`!
  have hc_match : ∀ k : ℕ,
      M_seq k = if k ≤ 2 then (∏ i : Fin 2, (X - C (α_vec i))).coeff (2 - k) else 0 := by
    intro k
    rw [← hPq_fac]
    by_cases hk2 : k ≤ 2
    · rw [ite_eq_left hk2]
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl | rfl
      · rw [Nat.sub_zero, hM0, ← hPq_deg, hPq_mon.coeff_natDegree]
      · dsimp only [P_quad]
        simp [coeff_X_pow, coeff_C]
      · rw [Nat.sub_self, coeff_zero_eq_eval_zero]
        dsimp only [P_quad]
        simp
    · rw [ite_eq_right hk2]
      exact hM_ge3 k (by omega)
  -- By `carlitz_frobenius_recurrence` + `power_sums_eq_of_recurrence`, for all `m ≥ 1`,
  -- `S_seq m = -(α ^ m + β ^ m)` AND `‖S_seq m‖ ≤ 62 * p * (√|F₀|) ^ m` for large `m`!
  have hpower_sum : ∀ m : ℕ, 1 ≤ m → S_seq m = -(α_vec 0 ^ m + α_vec 1 ^ m) := by
    intro m hm1
    have h := power_sums_eq_of_recurrence M_seq S_seq α_vec hc_match hS_rec m hm1
    rwa [Fin.sum_univ_two] at h
  -- Bound `‖α_vec 0 ^ m + α_vec 1 ^ m‖ ≤ 62 * p * (√|F₀|) ^ m` for sufficiently large `m`:
  let q₀ := Fintype.card F₀
  have hq₀_ge2 : 2 ≤ q₀ := Fintype.one_lt_card
  let m₀ : ℕ := 2 * (32 * p ^ 2 + 1)
  have hpow_bound : ∀ m : ℕ, m₀ ≤ m →
      ‖∑ i : Fin 2, α_vec i ^ m‖ ≤ (62 * (p : ℝ)) * (Real.sqrt q₀) ^ m := by
    intro m hm
    have hm1 : 1 ≤ m := by dsimp only [m₀] at hm; omega
    rw [Fin.sum_univ_two, ← norm_neg, ← hpower_sum m hm1]
    -- Identify `S_seq m` with `kloostermanSum (traceAddChar p E_m) 1 a_m` on `E_m`:
    let E_m := GaloisField p (r * m)
    let instFinEm : Fintype E_m := Fintype.ofFinite E_m
    let instDecEm : DecidableEq E_m := Classical.decEq E_m
    have : Algebra.IsAlgebraic (ZMod p) E_m := Algebra.IsAlgebraic.of_finite (ZMod p) E_m
    let σ_m : E_m →ₐ[ZMod p] K_alg := IsAlgClosed.lift
    obtain ⟨hcard_Em, hsub_Em⟩ := galoisField_ext_embed_props (p := p) hr_pos hm1
    have ha_in_Em : ι₀ a₀ ∈ Set.range σ_m.toRingHom := hsub_Em a₀
    let a_m : E_m := ha_in_Em.choose
    have ha_m_spec : σ_m a_m = ι₀ a₀ := ha_in_Em.choose_spec
    have ha_m_ne : a_m ≠ 0 := fun h0 => by
      rw [h0, map_zero] at ha_m_spec
      exact ha₀ (ι₀.injective (ha_m_spec.symm.trans (map_zero ι₀).symm))
    have hS_eq_K : S_seq m = kloostermanSum (traceAddChar p E_m) 1 a_m := by
      have hS := hS_ext m hm1 (fun x => x + a_m * x⁻¹) (fun x _ => by
        change σ_m.toRingHom (x + a_m * x⁻¹) = σ_m.toRingHom x + ι₀ a₀ * (σ_m.toRingHom x)⁻¹
        rw [σ_m.toRingHom.map_add, σ_m.toRingHom.map_mul, map_inv₀,
          show σ_m.toRingHom a_m = ι₀ a₀ from ha_m_spec])
      rw [hS]
      simp only [true_and]
      exact kloostermanSum_one_eq_sum_ite (traceAddChar p E_m) a_m
    -- Verify `32 * p ^ 2 ≤ Nat.sqrt (Fintype.card E_m)` for `m ≥ m₀`:
    have hlarge_m : 32 * p ^ 2 ≤ Nat.sqrt (Fintype.card E_m) := by
      rw [hcard_Em]
      exact le_sqrt_pow_of_two_mul_le hq₀_ge2 (by dsimp only [m₀] at hm; omega)
    rw [hS_eq_K]
    have hstep := stepanov_kloosterman_trace_sum_le E_m ha_m_ne hlarge_m
    have hsqrt_pow : Real.sqrt (Fintype.card E_m) = (Real.sqrt q₀) ^ m := by
      rw [hcard_Em, Nat.cast_pow, sqrt_natCast_pow]
    rwa [hsqrt_pow] at hstep
  have hsqrt_pos : 0 < Real.sqrt q₀ := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hall_le := pole_blowup_norm_le α_vec (by positivity) hsqrt_pos hpow_bound
  have hα_le : ‖α‖ ≤ Real.sqrt q₀ := hall_le 0
  have hβ_le : ‖β‖ ≤ Real.sqrt q₀ := hall_le 1
  have hprod_norm : ‖α‖ * ‖β‖ = Real.sqrt q₀ * Real.sqrt q₀ := by
    rw [← norm_mul, hvieta_prod, hM2, Complex.norm_natCast,
      Real.mul_self_sqrt (Nat.cast_nonneg q₀)]
  have hα_eq : ‖α‖ = Real.sqrt q₀ := le_antisymm hα_le (by
    by_contra! hlt
    have hprod_lt : ‖α‖ * ‖β‖ < Real.sqrt q₀ * Real.sqrt q₀ :=
      calc ‖α‖ * ‖β‖ ≤ ‖α‖ * Real.sqrt q₀ := mul_le_mul_of_nonneg_left hβ_le (norm_nonneg α)
        _ < Real.sqrt q₀ * Real.sqrt q₀ := mul_lt_mul_of_pos_right hlt hsqrt_pos
    exact hprod_lt.ne hprod_norm)
  have hβ_eq : ‖β‖ = Real.sqrt q₀ :=
    mul_left_cancel₀ hsqrt_pos.ne' (hα_eq ▸ hprod_norm)
  exact ⟨α, β, hvieta_sum.trans (congrArg Neg.neg hM1), hvieta_prod.trans hM2, hα_eq, hβ_eq⟩

/-- Weil's (1948) sharp Kloosterman sum bound `‖K(a, b; F)‖ ≤ 2 √|F|` and `(re K) ^ 2 ≤ 4 |F|`
over every finite field `F` (including characteristic `2`). -/
theorem norm_kloostermanSum_le_two_mul_sqrt (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {a b : F} (hab : a ≠ 0 ∨ b ≠ 0) :
    ‖kloostermanSum ψ a b‖ ≤ 2 * Real.sqrt (Fintype.card F) ∧
      (kloostermanSum ψ a b).re ^ 2 ≤ 4 * (Fintype.card F : ℝ) := by
  have hq1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card F) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos)
  have hnorm_le : ‖kloostermanSum ψ a b‖ ≤ 2 * Real.sqrt (Fintype.card F) := by
    by_cases ha0 : a = 0
    · have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha0)
      subst ha0
      obtain ⟨_, h0, _⟩ := kloostermanSum_moments F hψ hb
      rw [h0, norm_neg, norm_one]
      linarith only [hq1]
    · by_cases hb0 : b = 0
      · subst hb0
        obtain ⟨_, h0, _⟩ := kloostermanSum_moments F hψ ha0
        rw [kloostermanSum_comm, h0, norm_neg, norm_one]
        linarith only [hq1]
      · -- Both `a ≠ 0` and `b ≠ 0`: write `ψ = (traceAddChar p F).mulShift u` (`u ≠ 0`)!
        let p := ringChar F
        have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
        have : CharP F p := ringChar.charP F
        let instAlg : Algebra (ZMod p) F := ZMod.algebra F p
        obtain ⟨u, hu_ne, rfl⟩ := exists_mulShift_traceAddChar p F hψ
        let ua : F := u * a
        have hua_ne : ua ≠ 0 := mul_ne_zero hu_ne ha0
        let c_ab : F := u ^ 2 * a * b
        have hc_ne : c_ab ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hu_ne) ha0) hb0
        -- Reindex `x ↦ (Units.mk0 ua hua_ne)⁻¹ * y` so `K(a, b; ψ_u) = K(1, u^2 * a * b; ψ₀)`:
        have hscale : kloostermanSum ((traceAddChar p F).mulShift u) a b =
            kloostermanSum (traceAddChar p F) 1 c_ab := by
          dsimp only [kloostermanSum]
          refine (Fintype.sum_equiv (Equiv.mulLeft (Units.mk0 ua hua_ne)⁻¹) _ _
            fun y => ?_).symm
          change traceAddChar p F (1 * (y : F) + c_ab * ((y⁻¹ : Fˣ) : F)) =
            ((traceAddChar p F).mulShift u)
              (a * ((((Units.mk0 ua hua_ne)⁻¹ * y : Fˣ) : F)) +
                b * (((((Units.mk0 ua hua_ne)⁻¹ * y)⁻¹ : Fˣ) : F)))
          rw [AddChar.mulShift_apply, Units.val_mul, mul_inv_rev, Units.val_mul,
            Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, inv_inv, Units.val_mk0]
          congr 1
          dsimp only [ua, c_ab]
          field_simp [hu_ne, ha0]
        rw [hscale]
        obtain ⟨α, β, hsum, _, hα, hβ⟩ := exists_kloosterman_frobenius_roots F (p := p) hc_ne
        have heq_neg : kloostermanSum (traceAddChar p F) 1 c_ab = -(α + β) := by
          linear_combination hsum
        rw [heq_neg, norm_neg]
        calc ‖α + β‖ ≤ ‖α‖ + ‖β‖ := norm_add_le α β
          _ = 2 * Real.sqrt (Fintype.card F) := by rw [hα, hβ]; ring
  refine ⟨hnorm_le, ?_⟩
  have hre_le : |(kloostermanSum ψ a b).re| ≤ ‖kloostermanSum ψ a b‖ :=
    Complex.abs_re_le_norm _
  have habs_le : |(kloostermanSum ψ a b).re| ≤ 2 * Real.sqrt (Fintype.card F) :=
    hre_le.trans hnorm_le
  have hsq : |(kloostermanSum ψ a b).re| ^ 2 ≤ (2 * Real.sqrt (Fintype.card F)) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) habs_le 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
  linarith

/-! ### Part C. Exact Weil / Carlitz–Uchiyama (1957) Bound, Dual Binary BCH, & Modular Inverses -/

section CarlitzUchiyamaHelpers

private theorem sum_traceAddChar_eval_algEquiv {p : ℕ} [Fact p.Prime]
    {F₁ : Type*} {F₂ : Type*} [Field F₁] [Fintype F₁] [Algebra (ZMod p) F₁]
    [Field F₂] [Fintype F₂] [Algebra (ZMod p) F₂]
    (e : F₁ ≃ₐ[ZMod p] F₂) (f : F₁[X]) :
    (∑ x : F₁, traceAddChar p F₁ (f.eval x)) =
      ∑ y : F₂, traceAddChar p F₂ ((f.map e.toRingHom).eval y) := by
  dsimp only [traceAddChar]
  refine Fintype.sum_equiv e.toEquiv _ _ fun x => ?_
  simp only [AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe]
  change ZMod.stdAddChar (Algebra.trace (ZMod p) F₁ (f.eval x)) =
    ZMod.stdAddChar (Algebra.trace (ZMod p) F₂ ((f.map e.toRingHom).eval (e x)))
  congr 1
  rw [trace_algEquiv e]
  congr 1
  exact (Polynomial.eval_map_apply e.toRingHom x).symm

private theorem eq_C_mul_X_add_C_of_natDegree_eq_one {R : Type*} [CommRing R] {g : R[X]}
    (hg : g.natDegree = 1) :
    g = C (g.coeff 1) * X + C (g.coeff 0) := by
  ext k
  rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk2
  · simp
  · simp
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < k), coeff_add, coeff_C_mul,
      coeff_X, ite_eq_right (by omega), mul_zero, zero_add, coeff_C, ite_eq_right (by omega)]

/-- For a monic polynomial `P : K[X]` of degree `n` (`d ≤ n`) over `[IsAlgClosed K]`, the `d`-th
root power sum minus `-(d : K) * P.coeff (n - d)` depends only on the top `d - 1` coefficients
`P.coeff (n - 1), …, P.coeff (n - (d - 1))`. -/
private theorem power_sum_top_isolation {K : Type*} [Field K] [IsAlgClosed K]
    {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) {P₁ P₂ : K[X]}
    (hm₁ : P₁.Monic) (hdeg₁ : P₁.natDegree = n)
    (hm₂ : P₂.Monic) (hdeg₂ : P₂.natDegree = n)
    (htop : ∀ j : ℕ, 1 ≤ j → j < d → P₁.coeff (n - j) = P₂.coeff (n - j)) :
    (∀ m : ℕ, 1 ≤ m → m < d →
      (P₁.roots.map (· ^ m)).sum = (P₂.roots.map (· ^ m)).sum) ∧
    ((P₁.roots.map (· ^ d)).sum + (d : K) * P₁.coeff (n - d) =
      (P₂.roots.map (· ^ d)).sum + (d : K) * P₂.coeff (n - d)) := by
  obtain ⟨α₁, hfac₁, hsum₁⟩ := exists_algClosed_linear_factors n P₁ hm₁ hdeg₁
  obtain ⟨α₂, hfac₂, hsum₂⟩ := exists_algClosed_linear_factors n P₂ hm₂ hdeg₂
  have htop₁ : P₁.coeff n = 1 := hdeg₁ ▸ hm₁.coeff_natDegree
  have htop₂ : P₂.coeff n = 1 := hdeg₂ ▸ hm₂.coeff_natDegree
  have hiso : ∀ m : ℕ, 1 ≤ m → m ≤ d →
      (∀ x : ℕ, 1 ≤ x → x < m → (∑ i : Fin n, (α₁ i) ^ x) = ∑ i : Fin n, (α₂ i) ^ x) →
      (∑ i : Fin n, (α₁ i) ^ m) + (m : K) * P₁.coeff (n - m) =
        (∑ i : Fin n, (α₂ i) ^ m) + (m : K) * P₂.coeff (n - m) := by
    intro m hm1 hmd hprev
    have hn1 := newton_vieta_identity n α₁ m hm1
    have hn2 := newton_vieta_identity n α₂ m hm1
    dsimp only at hn1 hn2
    rw [← hfac₁] at hn1
    rw [← hfac₂] at hn2
    have hsplit : Ico 1 (m + 1) = insert m (Ico 1 m) := by
      ext x; simp only [mem_Ico, mem_insert]; omega
    have hnot : m ∉ Ico 1 m := by simp
    have hmn : m ≤ n := hmd.trans hdn
    rw [hsplit, sum_insert hnot, Nat.sub_self, ite_eq_left (Nat.zero_le n), ite_eq_left hmn,
      Nat.sub_zero, htop₁, mul_one] at hn1
    rw [hsplit, sum_insert hnot, Nat.sub_self, ite_eq_left (Nat.zero_le n), ite_eq_left hmn,
      Nat.sub_zero, htop₂, mul_one] at hn2
    have htail_eq :
        (∑ x ∈ Ico 1 m, (∑ i : Fin n, (α₁ i) ^ x) *
            (if m - x ≤ n then P₁.coeff (n - (m - x)) else 0)) =
          ∑ x ∈ Ico 1 m, (∑ i : Fin n, (α₂ i) ^ x) *
            (if m - x ≤ n then P₂.coeff (n - (m - x)) else 0) := by
      refine sum_congr rfl fun x hx => ?_
      have hx1 : 1 ≤ x := (mem_Ico.mp hx).1
      have hxm : x < m := (mem_Ico.mp hx).2
      have hmx_le : m - x ≤ n := by omega
      rw [hprev x hx1 hxm, ite_eq_left hmx_le, ite_eq_left hmx_le,
        htop (m - x) (by omega) (by omega)]
    rw [htail_eq] at hn1
    linear_combination hn1 - hn2
  have hlow : ∀ m : ℕ, 1 ≤ m → m < d →
      (∑ i : Fin n, (α₁ i) ^ m) = ∑ i : Fin n, (α₂ i) ^ m := by
    intro m₀ hm₀1 hm₀d
    induction m₀ using Nat.strong_induction_on with
    | ind m ih =>
      have h1 := hiso m hm₀1 hm₀d.le fun x hx1 hxm => ih x hxm hx1 (hxm.trans hm₀d)
      rw [htop m hm₀1 hm₀d] at h1
      exact add_right_cancel h1
  refine ⟨fun m hm1 hmd => by rw [hsum₁ m, hsum₂ m, hlow m hm1 hmd], ?_⟩
  rw [hsum₁ d, hsum₂ d]
  exact hiso d hd1 le_rfl hlow

private theorem trace_pow_sub_self (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Finite F]
    [Algebra (ZMod p) F] (y : F) :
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

end CarlitzUchiyamaHelpers

/-- Weil (1948) / Carlitz–Uchiyama (1957) sharp additive character sum bound for polynomials of
degree coprime to `ringChar F` over every finite field `F` (including characteristic `2`). -/
theorem norm_sum_addChar_eval_le (F : Type u) [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (f : F[X]) (hd : ¬ ringChar F ∣ f.natDegree) :
    ‖∑ x : F, ψ (f.eval x)‖ ≤ ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F) := by
  classical
  let p := ringChar F
  have hp_prime : p.Prime := CharP.char_is_prime F p
  have : Fact p.Prime := ⟨hp_prime⟩
  have hcharF : CharP F p := ringChar.charP F
  let instAlg : Algebra (ZMod p) F := ZMod.algebra F p
  have hd_pos : 1 ≤ f.natDegree := by
    by_contra! h0
    have hd0 : f.natDegree = 0 := by omega
    exact hd (hd0 ▸ dvd_zero p)
  -- Express `ψ = (traceAddChar p F).mulShift u` (`u ≠ 0`) and scale `f` to `C u * f`:
  obtain ⟨u, hu_ne, rfl⟩ := exists_mulShift_traceAddChar p F hψ
  let fu : F[X] := C u * f
  have hfu_deg : fu.natDegree = f.natDegree := natDegree_C_mul hu_ne
  have heval_fu : (∑ x : F, ((traceAddChar p F).mulShift u) (f.eval x)) =
      ∑ x : F, traceAddChar p F (fu.eval x) :=
    sum_congr rfl fun x _ => by rw [AddChar.mulShift_apply, eval_mul, eval_C]
  rw [heval_fu]
  -- Handle `f.natDegree = 1` directly (`0 * √|F| = 0`):
  by_cases hd_eq1 : f.natDegree = 1
  · have hfu_eq : fu = C (fu.coeff 1) * X + C (fu.coeff 0) :=
      eq_C_mul_X_add_C_of_natDegree_eq_one (hfu_deg.trans hd_eq1)
    have hc1_ne : fu.coeff 1 ≠ 0 := by
      have hd_fu : fu.natDegree = 1 := hfu_deg.trans hd_eq1
      rw [← hd_fu, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr fun h0 => by rw [h0, natDegree_zero] at hd_fu; omega
    have hsum0 : (∑ x : F, traceAddChar p F (fu.eval x)) = 0 := by
      conv_lhs => rw [hfu_eq]
      have hsplit : (∑ x : F, traceAddChar p F ((C (fu.coeff 1) * X + C (fu.coeff 0)).eval x)) =
          traceAddChar p F (fu.coeff 0) * ∑ x : F, traceAddChar p F (fu.coeff 1 * x) := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        simp only [eval_add, eval_mul, eval_C, eval_X]
        rw [(traceAddChar p F).map_add_eq_mul, mul_comm]
      rw [hsplit, sum_addChar_mul_left_eq_zero (traceAddChar_ne_one p F) hc1_ne, mul_zero]
    rw [hsum0, norm_zero, hd_eq1, Nat.sub_self, Nat.cast_zero, zero_mul]
  -- Now `d := f.natDegree ≥ 2` and `¬ p ∣ d`: transport to `F₀ := GaloisField p r`!
  have hd_ge2 : 2 ≤ f.natDegree := by omega
  let r := Module.finrank (ZMod p) F
  obtain ⟨hcard_F, hr_pos⟩ := card_eq_pow_finrank_and_pos p F
  let F₀ := GaloisField p r
  let instFinF₀ : Fintype F₀ := Fintype.ofFinite F₀
  let e₀ : F ≃ₐ[ZMod p] F₀ := GaloisField.algEquivGaloisFieldOfFintype p r hcard_F
  let f₀ : F₀[X] := fu.map e₀.toRingHom
  let d := f.natDegree
  have hf₀_deg : f₀.natDegree = d :=
    (natDegree_map_eq_of_injective e₀.injective fu).trans hfu_deg
  have hcard_eq : Fintype.card F = Fintype.card F₀ := Fintype.card_congr e₀.toEquiv
  rw [sum_traceAddChar_eval_algEquiv e₀ fu, hcard_eq]
  change ‖∑ y : F₀, traceAddChar p F₀ (f₀.eval y)‖ ≤
    ((d - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F₀)
  -- Apply `carlitz_frobenius_recurrence` with `allowZero = true`, `θ z = (f₀.map ι₀).eval z`:
  let K_alg := AlgebraicClosure F₀
  let ι₀ : F₀ →+* K_alg := algebraMap F₀ K_alg
  have : ExpChar K_alg p := expChar_algebraicClosure_galoisField p r
  have hcard_F₀ : Fintype.card F₀ = p ^ r := hcard_eq ▸ hcard_F
  let θ_P (z : K_alg) : K_alg := (f₀.map ι₀).eval z
  have hθ_frob : ∀ z : K_alg, θ_P (z ^ (p ^ r)) = (θ_P z) ^ (p ^ r) := fun z => by
    have hf₀_frob := (galoisField_map_iterateFrobenius hr_pos f₀).1
    have h1 := Polynomial.eval_map_apply (p := f₀.map ι₀) (iterateFrobenius K_alg p r) z
    rw [hf₀_frob, iterateFrobenius_def, iterateFrobenius_def] at h1
    exact h1
  obtain ⟨Φ, S_seq, hΦ_one, hΦ_spec, _, hS_ext, hS_rec⟩ :=
    carlitz_frobenius_recurrence hr_pos true θ_P hθ_frob
  let M_seq (k : ℕ) : ℂ := ∑ g ∈ monicDegFinset F₀ k, Φ g
  have hM0 : M_seq 0 = 1 := by
    rw [show M_seq 0 = ∑ g ∈ monicDegFinset F₀ 0, Φ g from rfl, monicDegFinset_zero,
      sum_singleton, hΦ_one]
  -- Show `M_seq n = 0` for `n ≥ d` by isolating `g.coeff (n - d)` via `power_sum_top_isolation`:
  have hM_ge_d : ∀ n : ℕ, d ≤ n → M_seq n = 0 := by
    intro n hdn
    dsimp only [M_seq, monicDegFinset]
    rw [sum_image (fun _ _ _ _ h => monicOfTuple_injective n h)]
    -- Express `((g.map ι₀).roots.map θ_P).sum` in terms of root power sums `1 ≤ m ≤ d`:
    have htheta_eval : ∀ z : K_alg,
        θ_P z = ι₀ (f₀.coeff 0) + ∑ m ∈ Ico 1 (d + 1), ι₀ (f₀.coeff m) * z ^ m := by
      intro z
      dsimp only [θ_P]
      have hdeg_map : (f₀.map ι₀).natDegree < d + 1 := by
        rw [natDegree_map_eq_of_injective ι₀.injective, hf₀_deg]; omega
      rw [Polynomial.eval_eq_sum_range' hdeg_map z]
      have hr_split : range (d + 1) = insert 0 (Ico 1 (d + 1)) := by
        ext m; simp only [mem_range, mem_insert, mem_Ico]; omega
      rw [hr_split, sum_insert (by simp), coeff_map, pow_zero, mul_one]
      congr 1
      exact sum_congr rfl fun m _ => by rw [coeff_map]
    have hroots_eval_expand : ∀ g : F₀[X], g.Monic → g.natDegree = n →
        (((g.map ι₀).roots.map θ_P).sum) =
          (n : K_alg) * ι₀ (f₀.coeff 0) +
            ∑ m ∈ Ico 1 (d + 1), ι₀ (f₀.coeff m) * (((g.map ι₀).roots.map (· ^ m)).sum) := by
      intro g hg_mon hg_deg
      let Rg := (g.map ι₀).roots
      have hRg_card : Rg.card = n := by
        rw [IsAlgClosed.card_roots_eq_natDegree,
          natDegree_map_eq_of_injective ι₀.injective, hg_deg]
      have hmultiset : ∀ s : Multiset K_alg,
          (s.map θ_P).sum = (s.card : K_alg) * ι₀ (f₀.coeff 0) +
            ∑ m ∈ Ico 1 (d + 1), ι₀ (f₀.coeff m) * (s.map (· ^ m)).sum := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons z s ihs =>
          rw [Multiset.map_cons, Multiset.sum_cons, ihs, Multiset.card_cons, Nat.cast_add,
            Nat.cast_one, htheta_eval z]
          have hcomb_s :
              (∑ m ∈ Ico 1 (d + 1), ι₀ (f₀.coeff m) * z ^ m) +
                (∑ m ∈ Ico 1 (d + 1), ι₀ (f₀.coeff m) * (s.map (· ^ m)).sum) =
              ∑ m ∈ Ico 1 (d + 1), ι₀ (f₀.coeff m) * ((z ::ₘ s).map (· ^ m)).sum := by
            rw [← sum_add_distrib]
            refine sum_congr rfl fun m _ => ?_
            rw [Multiset.map_cons, Multiset.sum_cons, mul_add]
          linear_combination hcomb_s
      rw [← hRg_card]
      exact hmultiset Rg
    -- Split `Fin n → F₀` at `idx_d := ⟨n - d, by omega⟩`!
    let idx_d : Fin n := ⟨n - d, by omega⟩
    rw [← (Equiv.piSplitAt idx_d fun _ : Fin n => F₀).symm.sum_comp, Fintype.sum_prod_type,
      sum_comm]
    refine sum_eq_zero fun c_rest _ => ?_
    -- Compare any `y : F₀` against `0 : F₀` at coordinate `idx_d`!
    let mkC (y : F₀) : Fin n → F₀ := (Equiv.piSplitAt idx_d fun _ => F₀).symm (y, c_rest)
    obtain ⟨s₀, hs₀, hΦ₀⟩ :=
      (hΦ_spec (monicOfTuple n (mkC 0)) (monicOfTuple_monic_and_deg n (mkC 0)).1).2 (Or.inl rfl)
    have hshift_y : ∀ y : F₀,
        Φ (monicOfTuple n (mkC y)) =
          traceAddChar p F₀ s₀ * traceAddChar p F₀ ((-(d : F₀) * f₀.coeff d) * y) := by
      intro y
      obtain ⟨hm_y, hd_y⟩ := monicOfTuple_monic_and_deg n (mkC y)
      obtain ⟨hm_0, hd_0⟩ := monicOfTuple_monic_and_deg n (mkC 0)
      obtain ⟨sy, hsy, hΦy⟩ := (hΦ_spec (monicOfTuple n (mkC y)) hm_y).2 (Or.inl rfl)
      have hsy_eq : sy = s₀ + (-(d : F₀) * f₀.coeff d) * y := by
        apply ι₀.injective
        rw [ι₀.map_add, ι₀.map_mul, ι₀.map_mul, ι₀.map_neg, map_natCast, hsy, hs₀,
          hroots_eval_expand _ hm_y hd_y, hroots_eval_expand _ hm_0 hd_0]
        -- Top `d - 1` coefficients (`1 ≤ j < d`) agree between `mkC y` and `mkC 0`:
        have htop_eq : ∀ j : ℕ, 1 ≤ j → j < d →
            ((monicOfTuple n (mkC y)).map ι₀).coeff (n - j) =
              ((monicOfTuple n (mkC 0)).map ι₀).coeff (n - j) := by
          intro j hj1 hjd
          rw [coeff_map, coeff_map, monicOfTuple_coeff_lt _ (by omega),
            monicOfTuple_coeff_lt _ (by omega)]
          congr 1
          have hne_idx : (⟨n - j, by omega⟩ : Fin n) ≠ idx_d := by
            intro h; have hv := congrArg Fin.val h; dsimp [idx_d] at hv; omega
          simp [mkC, Equiv.piSplitAt, hne_idx]
        obtain ⟨hlow_eq, htop_iso⟩ := power_sum_top_isolation (by omega : 1 ≤ d) hdn
          (hm_y.map ι₀) ((natDegree_map_eq_of_injective ι₀.injective _).trans hd_y)
          (hm_0.map ι₀) ((natDegree_map_eq_of_injective ι₀.injective _).trans hd_0) htop_eq
        have hcd_y : ((monicOfTuple n (mkC y)).map ι₀).coeff (n - d) = ι₀ y := by
          rw [coeff_map, monicOfTuple_coeff_lt _ (by omega)]
          have h_at : mkC y idx_d = y := by simp [mkC, Equiv.piSplitAt]
          exact congrArg ι₀ h_at
        have hcd_0 : ((monicOfTuple n (mkC 0)).map ι₀).coeff (n - d) = 0 := by
          rw [coeff_map, monicOfTuple_coeff_lt _ (by omega)]
          have h_at : mkC 0 idx_d = 0 := by simp [mkC, Equiv.piSplitAt]
          rw [h_at, map_zero]
        rw [hcd_y, hcd_0, mul_zero, add_zero] at htop_iso
        have hsplit_d : Ico 1 (d + 1) = insert d (Ico 1 d) := by
          ext m; simp only [mem_Ico, mem_insert]; omega
        rw [hsplit_d, sum_insert (by simp), sum_insert (by simp)]
        have hlow_sum :
            (∑ x ∈ Ico 1 d,
                ι₀ (f₀.coeff x) * (((monicOfTuple n (mkC y)).map ι₀).roots.map (· ^ x)).sum) =
              ∑ x ∈ Ico 1 d,
                ι₀ (f₀.coeff x) * (((monicOfTuple n (mkC 0)).map ι₀).roots.map (· ^ x)).sum :=
          sum_congr rfl fun x hx => by
            rw [hlow_eq x (mem_Ico.mp hx).1 (mem_Ico.mp hx).2]
        rw [hlow_sum]
        linear_combination ι₀ (f₀.coeff d) * htop_iso
      rw [hΦy, hsy_eq, (traceAddChar p F₀).map_add_eq_mul]
    simp_rw [show ∀ y : F₀,
        Φ (monicOfTuple n ((Equiv.piSplitAt idx_d fun _ => F₀).symm (y, c_rest))) =
        traceAddChar p F₀ s₀ * traceAddChar p F₀ ((-(d : F₀) * f₀.coeff d) * y) from hshift_y]
    rw [← mul_sum]
    have hcoef_ne : -(d : F₀) * f₀.coeff d ≠ 0 := by
      have hd_ne0 : (d : F₀) ≠ 0 := fun h0 => hd ((CharP.cast_eq_zero_iff F₀ p d).mp h0)
      have hlc_ne0 : f₀.coeff d ≠ 0 := by
        rw [← hf₀_deg]
        exact leadingCoeff_ne_zero.mpr fun h0 => by rw [h0, natDegree_zero] at hf₀_deg; omega
      exact mul_ne_zero (neg_ne_zero.mpr hd_ne0) hlc_ne0
    rw [sum_addChar_mul_left_eq_zero (traceAddChar_ne_one p F₀) hcoef_ne, mul_zero]
  -- Factor `P_L` of degree `D = d - 1` over `ℂ` into linear factors:
  let D := d - 1
  let P_L : ℂ[X] := X ^ D + ∑ k ∈ Ico 1 (D + 1), C (M_seq k) * X ^ (D - k)
  have hPL_deg_mon : P_L.Monic ∧ P_L.natDegree = D :=
    monic_and_natDegree_X_pow_add
      (natDegree_sum_lt (Ico 1 (D + 1)) _ (by dsimp only [D, d]; omega) fun k hk =>
        (natDegree_C_mul_X_pow_le _ _).trans_lt
          (by have := (mem_Ico.mp hk).1; dsimp only [D, d]; omega))
  obtain ⟨α_vec, hPL_fac, _⟩ := exists_algClosed_linear_factors D P_L hPL_deg_mon.1 hPL_deg_mon.2
  have hc_match : ∀ k : ℕ,
      M_seq k = if k ≤ D then (∏ i : Fin D, (X - C (α_vec i))).coeff (D - k) else 0 := by
    intro k
    rw [← hPL_fac]
    by_cases hkD : k ≤ D
    · rw [ite_eq_left hkD]
      by_cases hk0 : k = 0
      · subst hk0
        rw [Nat.sub_zero, hM0, ← hPL_deg_mon.2, hPL_deg_mon.1.coeff_natDegree]
      · dsimp only [P_L]
        rw [coeff_add, coeff_X_pow, ite_eq_right (by omega), zero_add, coeff_finset_sum,
          sum_eq_single k]
        · simp [coeff_C_mul, coeff_X_pow]
        · intro j hj hjk
          have hne_sub : D - k ≠ D - j := by
            have := (mem_Ico.mp hj).2
            omega
          simp [coeff_C_mul, coeff_X_pow, hne_sub]
        · intro hnot; exact absurd (mem_Ico.mpr ⟨by omega, by omega⟩) hnot
    · rw [ite_eq_right hkD]
      exact hM_ge_d k (by dsimp only [D] at hkD; omega)
  have hpower_sum : ∀ m : ℕ, 1 ≤ m → S_seq m = -∑ i : Fin D, α_vec i ^ m :=
    power_sums_eq_of_recurrence M_seq S_seq α_vec hc_match hS_rec
  -- Bound `‖∑ i : Fin D, α_vec i ^ m‖ ≤ 18 * p * d ^ 2 * (√|F₀|) ^ m` for large `m` via Stepanov!
  let q₀ := Fintype.card F₀
  have hq₀_ge2 : 2 ≤ q₀ := Fintype.one_lt_card
  let m₀ : ℕ := 2 * (16 * p ^ 2 * d ^ 2 + 1)
  have hpow_bound : ∀ m : ℕ, m₀ ≤ m →
      ‖∑ i : Fin D, α_vec i ^ m‖ ≤ (18 * (p : ℝ) * (d : ℝ) ^ 2) * (Real.sqrt q₀) ^ m := by
    intro m hm
    have hm1 : 1 ≤ m := by dsimp only [m₀] at hm; omega
    rw [← norm_neg, ← hpower_sum m hm1]
    let E_m := GaloisField p (r * m)
    let instFinEm : Fintype E_m := Fintype.ofFinite E_m
    have : Algebra.IsAlgebraic (ZMod p) E_m := Algebra.IsAlgebraic.of_finite (ZMod p) E_m
    let σ_m : E_m →ₐ[ZMod p] K_alg := IsAlgClosed.lift
    obtain ⟨hcard_Em, hsub_F_Em⟩ := galoisField_ext_embed_props (p := p) hr_pos hm1
    let liftCoeff (c : F₀) : E_m := (hsub_F_Em c).choose
    have hlift_spec : ∀ c : F₀, σ_m (liftCoeff c) = ι₀ c := fun c => (hsub_F_Em c).choose_spec
    let f_m : E_m[X] := ∑ k ∈ f₀.support, C (liftCoeff (f₀.coeff k)) * X ^ k
    have hfm_map : f_m.map σ_m.toRingHom = f₀.map ι₀ := by
      dsimp only [f_m]
      conv_rhs => rw [f₀.as_sum_support_C_mul_X_pow]
      rw [Polynomial.map_sum, Polynomial.map_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, Polynomial.map_mul, map_C,
        Polynomial.map_pow, map_X, show σ_m.toRingHom _ = σ_m _ from rfl, hlift_spec]
    have hfm_deg : f_m.natDegree = d := by
      rw [← natDegree_map_eq_of_injective σ_m.injective, hfm_map,
        natDegree_map_eq_of_injective ι₀.injective, hf₀_deg]
    have hS_eq_sum : S_seq m = ∑ x : E_m, traceAddChar p E_m (f_m.eval x) := by
      have hS := hS_ext m hm1 (fun x => f_m.eval x) (fun x _ => by
        dsimp only [θ_P]
        rw [← hfm_map]
        exact (Polynomial.eval_map_apply σ_m.toRingHom x).symm)
      simpa only [Bool.true_eq_false, false_and, ↓reduceIte] using hS
    have hlarge_m : 16 * p ^ 2 * f_m.natDegree ^ 2 ≤ Nat.sqrt (Fintype.card E_m) := by
      rw [hfm_deg, hcard_Em]
      exact le_sqrt_pow_of_two_mul_le hq₀_ge2 (by dsimp only [m₀] at hm; omega)
    rw [hS_eq_sum]
    have hstep := stepanov_poly_trace_sum_le E_m f_m (hfm_deg ▸ by omega) (hfm_deg ▸ hd) hlarge_m
    have hsqrt_pow : Real.sqrt (Fintype.card E_m) = (Real.sqrt q₀) ^ m := by
      rw [hcard_Em, Nat.cast_pow, sqrt_natCast_pow]
    rwa [hfm_deg, hsqrt_pow] at hstep
  have hsqrt_pos : 0 < Real.sqrt q₀ := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hall_le := pole_blowup_norm_le α_vec (by positivity) hsqrt_pos hpow_bound
  -- Finally evaluate `m = 1`!
  have hS1_eq : S_seq 1 = ∑ y : F₀, traceAddChar p F₀ (f₀.eval y) := by
    have h1 := hS_rec 1 le_rfl
    dsimp only at h1
    have hIco1 : Ico 1 (1 + 1) = {1} := by decide
    rw [hIco1, sum_singleton, Nat.sub_self, Nat.cast_one, one_mul] at h1
    change M_seq 1 = S_seq 1 * M_seq 0 at h1
    rw [hM0, mul_one] at h1
    rw [← h1]
    dsimp only [M_seq, monicDegFinset]
    rw [sum_image (fun _ _ _ _ h => monicOfTuple_injective 1 h)]
    let e_fin1 : (Fin 1 → F₀) ≃ F₀ :=
      { toFun := fun c => -c 0
        invFun := fun y _ => -y
        left_inv := fun c => by funext i; fin_cases i; simp
        right_inv := fun y => neg_neg y }
    refine Fintype.sum_equiv e_fin1 _ _ fun c => ?_
    dsimp only [e_fin1, Equiv.coe_fn_mk]
    obtain ⟨hm1, hd1⟩ := monicOfTuple_monic_and_deg 1 c
    obtain ⟨s_F, hs_F, hΦ_c⟩ := (hΦ_spec (monicOfTuple 1 c) hm1).2 (Or.inl rfl)
    rw [hΦ_c]
    congr 1
    apply ι₀.injective
    have hlin_eq : (monicOfTuple 1 c).map ι₀ = X - C (ι₀ (-c 0)) := by
      have hc0_eq : monicOfTuple 1 c = X + C (c 0) := by
        dsimp only [monicOfTuple]
        rw [pow_one, Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one]
      rw [hc0_eq, Polynomial.map_add, map_X, map_C, map_neg, C_neg, sub_neg_eq_add]
    rw [hs_F, hlin_eq, roots_X_sub_C, Multiset.map_singleton, Multiset.sum_singleton]
    dsimp only [θ_P]
    exact Polynomial.eval_map_apply ι₀ (-c 0)
  rw [← hS1_eq, hpower_sum 1 le_rfl, norm_neg]
  calc ‖∑ i : Fin D, α_vec i ^ 1‖
      ≤ ∑ i : Fin D, ‖α_vec i ^ 1‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin D, Real.sqrt q₀ := sum_le_sum fun i _ => by rw [pow_one]; exact hall_le i
    _ = ((d - 1 : ℕ) : ℝ) * Real.sqrt q₀ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Full Artin–Schreier Weil / Carlitz–Uchiyama dichotomy over every finite field `F` (handling
`p ∣ f.natDegree`). -/
theorem norm_sum_traceAddChar_eval_dichotomy (F : Type u) [Field F] [Fintype F]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (f : F[X]) :
    ((∀ (h : F[X]) (c : F), f ≠ h ^ p - h + C c) →
      ‖∑ x : F, traceAddChar p F (f.eval x)‖ ≤
        ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F)) ∧
    ((∃ (h : F[X]) (c : F), f = h ^ p - h + C c) →
      ‖∑ x : F, traceAddChar p F (f.eval x)‖ = (Fintype.card F : ℝ)) := by
  have hp_prime : p.Prime := Fact.out
  have hcharF : CharP F p := (Algebra.charP_iff (ZMod p) F p).mp (ZMod.charP p)
  have hp_eq_ringChar : p = ringChar F := CharP.eq F hcharF (ringChar.charP F)
  have htrace_as : ∀ y : F, Algebra.trace (ZMod p) F (y ^ p - y) = 0 := trace_pow_sub_self p F
  refine ⟨?_, ?_⟩
  · -- Strong induction on `n := f.natDegree`:
    suffices hgen : ∀ (n : ℕ) (g : F[X]), g.natDegree = n →
        (∀ (h : F[X]) (c : F), g ≠ h ^ p - h + C c) →
        ‖∑ x : F, traceAddChar p F (g.eval x)‖ ≤
          ((n - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F) from
      hgen f.natDegree f rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro g hgn hnot_as
      by_cases hn0 : n = 0
      · subst hn0
        exfalso
        apply hnot_as 0 (g.coeff 0)
        rw [zero_pow hp_prime.ne_zero, sub_zero, zero_add]
        exact eq_C_of_natDegree_eq_zero hgn
      · by_cases hdvd : p ∣ n
        · obtain ⟨k, rfl⟩ := hdvd
          have hk_pos : 1 ≤ k := by
            rcases k with _ | k
            · simp at hn0
            · exact Nat.succ_pos k
          -- Choose `b : F` with `b ^ p = g.leadingCoeff` via `b := g.leadingCoeff ^ (|F| / p)`!
          let r := Module.finrank (ZMod p) F
          obtain ⟨hcard_F, hr_pos⟩ := card_eq_pow_finrank_and_pos p F
          let b : F := g.leadingCoeff ^ (p ^ (r - 1))
          have hb_pow : b ^ p = g.leadingCoeff := by
            dsimp only [b]
            rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hr_pos, ← hcard_F,
              FiniteField.pow_card]
          let h_step : F[X] := C b * X ^ k
          let g_red : F[X] := g - (h_step ^ p - h_step)
          have hh_pow : h_step ^ p = C g.leadingCoeff * X ^ (p * k) := by
            dsimp only [h_step]
            rw [mul_pow, ← C_pow, hb_pow, ← pow_mul, mul_comm k p]
          have hg_red_lt : g_red.natDegree < p * k := by
            have hg_ne : g ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hgn; omega
            have hdiff_lt : (g - C g.leadingCoeff * X ^ (p * k)).natDegree < p * k := by
              have herase : g.eraseLead = g - C g.leadingCoeff * X ^ (p * k) :=
                eq_sub_of_add_eq (hgn ▸ eraseLead_add_C_mul_X_pow g)
              rw [← herase]
              rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero g with hlt | h0
              · exact hgn ▸ hlt
              · rw [h0, natDegree_zero]
                positivity
            have hg_red_eq : g_red = (g - C g.leadingCoeff * X ^ (p * k)) + h_step := by
              dsimp only [g_red]
              rw [hh_pow]
              ring
            have hh_lt : h_step.natDegree < p * k := by
              exact (natDegree_C_mul_X_pow_le b k).trans_lt
                (by calc k = 1 * k := (one_mul k).symm
                  _ < p * k := Nat.mul_lt_mul_of_pos_right hp_prime.one_lt hk_pos)
            rw [hg_red_eq]
            exact (natDegree_add_le _ _).trans_lt (max_lt hdiff_lt hh_lt)
          have hg_red_not_as : ∀ (h' : F[X]) (c : F), g_red ≠ h' ^ p - h' + C c := by
            intro h' c heq
            apply hnot_as (h' + h_step) c
            have hadd_p : (h' + h_step) ^ p = h' ^ p + h_step ^ p :=
              add_pow_char h' h_step p
            dsimp only [g_red] at heq
            linear_combination heq - hadd_p
          have hsum_eq : (∑ x : F, traceAddChar p F (g.eval x)) =
              ∑ x : F, traceAddChar p F (g_red.eval x) := by
            refine sum_congr rfl fun x _ => ?_
            have htr_diff : Algebra.trace (ZMod p) F (g.eval x - g_red.eval x) = 0 := by
              have hdiff : g.eval x - g_red.eval x = (h_step.eval x) ^ p - h_step.eval x := by
                dsimp only [g_red]
                simp only [eval_sub, eval_pow]
                ring
              rw [hdiff]
              exact htrace_as (h_step.eval x)
            rw [map_sub, sub_eq_zero] at htr_diff
            dsimp only [traceAddChar]
            simp only [AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe, htr_diff]
          rw [hsum_eq]
          have hih := ih g_red.natDegree hg_red_lt g_red rfl hg_red_not_as
          have hsub_le : ((g_red.natDegree - 1 : ℕ) : ℝ) ≤ ((p * k - 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.sub_le_sub_right hg_red_lt.le 1
          exact hih.trans (mul_le_mul_of_nonneg_right hsub_le (Real.sqrt_nonneg _))
        · rw [← hgn]
          exact norm_sum_addChar_eval_le F (traceAddChar_ne_one p F) g
            (hp_eq_ringChar ▸ hgn.symm ▸ hdvd)
  · rintro ⟨h, c, rfl⟩
    have hconst : ∀ x : F,
        traceAddChar p F ((h ^ p - h + C c).eval x) = traceAddChar p F c := by
      intro x
      simp only [eval_add, eval_sub, eval_pow, eval_C]
      rw [(traceAddChar p F).map_add_eq_mul]
      have h1 : traceAddChar p F ((h.eval x) ^ p - h.eval x) = 1 := by
        dsimp only [traceAddChar]
        simp only [AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe]
        rw [htrace_as, ZMod.stdAddChar.map_zero_eq_one]
      rw [h1, one_mul]
    simp_rw [hconst]
    rw [sum_const, card_univ, nsmul_eq_mul, norm_mul, Complex.norm_natCast,
      addChar_norm_one, mul_one]

/-- Non-canonical character sharpness witness over `𝔽₄`: exhibits `F = GaloisField 2 2` (`|F| = 4`),
`f = C (ω ^ 2) * X ^ 2 + X` (`deg f = 2`, `f ≠ h ^ 2 - h + C c`), and nontrivial `ψ : AddChar F ℂ`
with `‖∑ x : F, ψ (f.eval x)‖ = 4`. -/
theorem exists_noncanonical_addChar_artinSchreier_counterexample :
    ∃ (F : Type) (hF : Field F) (hfin : Fintype F),
      letI := hF; letI := hfin;
      Fintype.card F = 4 ∧
      ∃ (ψ : AddChar F ℂ) (f : F[X]),
        ψ ≠ 1 ∧ f.natDegree = 2 ∧
        (∀ (h : F[X]) (c : F), f ≠ h ^ 2 - h + C c) ∧
        ‖∑ x : F, ψ (f.eval x)‖ = 4 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F4 := GaloisField 2 2
  let hfin4 : Fintype F4 := Fintype.ofFinite F4
  have hcard4 : @Fintype.card F4 hfin4 = 4 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 2 (by decide)
  have hchar2 : CharP F4 2 := (Algebra.charP_iff (ZMod 2) F4 2).mp (ZMod.charP 2)
  refine ⟨F4, inferInstance, hfin4, hcard4, ?_⟩
  let instFin4 : Fintype F4 := hfin4
  -- Pick `ω ∈ F4 \ {0, 1}` (since `|F4| = 4 > 2`):
  have hex_ω : ∃ ω : F4, ω ≠ 0 ∧ ω ≠ 1 := by
    have hcard_gt2 : #({0, 1} : Finset F4) < #(univ : Finset F4) := by
      rw [card_univ, hcard4]
      exact (card_insert_le (0 : F4) {1}).trans_lt (by simp)
    obtain ⟨ω, _, hnot⟩ := exists_mem_notMem_of_card_lt_card hcard_gt2
    simp only [mem_insert, mem_singleton, not_or] at hnot
    exact ⟨ω, hnot.1, hnot.2⟩
  obtain ⟨ω, hω0, hω1⟩ := hex_ω
  -- Since `ω ^ 4 = ω` and `ω ≠ 0, 1`, `ω ^ 2 + ω + 1 = 0`, so `ω ^ 2 ≠ 0` and `ω ^ 2 ≠ 1`!
  have hω_quad : ω ^ 2 + ω + 1 = 0 := by
    have hpow4 : ω ^ 4 - ω = 0 := sub_eq_zero.mpr (hcard4 ▸ FiniteField.pow_card ω)
    have hfac : ω * (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 4 - ω := by ring
    rw [← hfac] at hpow4
    exact ((mul_eq_zero.mp hpow4).resolve_left
      (mul_ne_zero hω0 (sub_ne_zero.mpr hω1)))
  have hω2_ne0 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω0
  have hω2_ne1 : ω ^ 2 ≠ 1 := by
    intro h1
    rw [h1] at hω_quad
    have h20 : (1 : F4) + 1 = 0 := by
      rw [one_add_one_eq_two]
      exact CharP.cast_eq_zero F4 2
    have hω_zero : ω = 0 := by linear_combination hω_quad - h20
    exact hω0 hω_zero
  let ψ : AddChar F4 ℂ := (traceAddChar 2 F4).mulShift (ω ^ 2)
  have hψ_ne1 : ψ ≠ 1 :=
    (AddChar.IsPrimitive.of_ne_one (traceAddChar_ne_one 2 F4)) hω2_ne0
  let f : F4[X] := C (ω ^ 2) * X ^ 2 + X
  have hf_deg : f.natDegree = 2 := by
    dsimp only [f]
    have hd1 : (C (ω ^ 2) * X ^ 2).natDegree = 2 := by
      rw [C_mul_X_pow_eq_monomial, natDegree_monomial, ite_eq_right hω2_ne0]
    rw [natDegree_add_eq_left_of_natDegree_lt (natDegree_X_le.trans_lt (by rw [hd1]; decide)), hd1]
  have hf_not_as : ∀ (h : F4[X]) (c : F4), f ≠ h ^ 2 - h + C c := by
    intro h c heq
    by_cases hh0 : h = 0
    · subst hh0
      have hc2 := congrArg (fun P : F4[X] => P.coeff 2) heq
      dsimp only [f] at hc2
      rw [zero_pow (by decide : 2 ≠ 0), sub_zero, zero_add, coeff_add, coeff_C_mul, coeff_X_pow,
        ite_eq_left rfl, mul_one, coeff_X, ite_eq_right (by decide), add_zero, coeff_C,
        ite_eq_right (by decide)] at hc2
      exact hω2_ne0 hc2
    · by_cases hh_deg0 : h.natDegree = 0
      · obtain ⟨a, rfl⟩ := natDegree_eq_zero.mp hh_deg0
        have hc2 := congrArg (fun P : F4[X] => P.coeff 2) heq
        dsimp only [f] at hc2
        rw [← C_pow, ← C_sub, ← C_add, coeff_add, coeff_C_mul, coeff_X_pow, ite_eq_left rfl,
          mul_one, coeff_X, ite_eq_right (by decide), add_zero, coeff_C,
          ite_eq_right (by decide)] at hc2
        exact hω2_ne0 hc2
      · have hh_pos : 1 ≤ h.natDegree := by omega
        have hrhs_deg : (h ^ 2 - h + C c).natDegree = 2 * h.natDegree := by
          have hp2_deg : (h ^ 2).natDegree = 2 * h.natDegree :=
            natDegree_pow' (by simp [leadingCoeff_eq_zero.not.mpr hh0])
          have hsub_deg : (h ^ 2 - h).natDegree = 2 * h.natDegree := by
            rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt
              (by rw [natDegree_neg, hp2_deg]; omega), hp2_deg]
          rw [natDegree_add_eq_left_of_natDegree_lt
            (by rw [hsub_deg]; exact natDegree_C c ▸ by omega), hsub_deg]
        have hh_deg1 : h.natDegree = 1 := by
          have := congrArg natDegree heq
          rw [hf_deg, hrhs_deg] at this
          omega
        -- Compare coefficients `1` and `2`: in `CharP F4 2`, `(h ^ 2).coeff 1 = 0`, so
        -- `(h ^ 2 - h + C c).coeff 1 = -h.coeff 1 = h.coeff 1`, while `coeff 2 = (h.coeff 1) ^ 2`!
        have hh_expand : h = C (h.coeff 1) * X + C (h.coeff 0) :=
          eq_C_mul_X_add_C_of_natDegree_eq_one hh_deg1
        have hh2_eq : h ^ 2 = C (h.coeff 1 ^ 2) * X ^ 2 + C (h.coeff 0 ^ 2) := by
          conv_lhs => rw [hh_expand]
          rw [add_pow_char _ _ 2, mul_pow, ← C_pow, ← C_pow]
        have hc1_eq : h.coeff 1 = 1 := by
          have hc1 := congrArg (fun P : F4[X] => P.coeff 1) heq
          rw [hh2_eq] at hc1
          dsimp only [f] at hc1
          simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
            show ¬ (1 = 2) by decide, show ¬ (1 = 0) by decide, ↓reduceIte, mul_zero,
            add_zero, zero_add, zero_sub] at hc1
          -- In `CharP F4 2`, `-x = x`:
          have h2x : -(h.coeff 1) = h.coeff 1 := by
            have h20 : (2 : F4) = 0 := CharP.cast_eq_zero F4 2
            linear_combination -h20 * h.coeff 1
          rw [h2x] at hc1
          exact hc1.symm
        have hc2_eq : ω ^ 2 = h.coeff 1 ^ 2 := by
          have hc2 := congrArg (fun P : F4[X] => P.coeff 2) heq
          rw [hh2_eq] at hc2
          dsimp only [f] at hc2
          have h_c2 : h.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
          simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, h_c2,
            ↓reduceIte, show ¬ (1 = 2) by decide, show ¬ (2 = 0) by decide, mul_one,
            add_zero, sub_zero] at hc2
          exact hc2
        rw [hc1_eq, one_pow] at hc2_eq
        exact hω2_ne1 hc2_eq
  -- Finally, `ω ^ 2 * f.eval x = (ω ^ 2 * x) ^ 2 + ω ^ 2 * x = (ω ^ 2 * x) ^ 2 - (ω ^ 2 * x)`!
  have hsum_4 : ‖∑ x : F4, ψ (f.eval x)‖ = 4 := by
    have hval1 : ∀ x : F4, ψ (f.eval x) = 1 := by
      intro x
      dsimp only [ψ, f]
      rw [AddChar.mulShift_apply]
      have hid : ω ^ 2 * (C (ω ^ 2) * X ^ 2 + X).eval x = (ω ^ 2 * x) ^ 2 - (ω ^ 2 * x) := by
        simp only [eval_add, eval_mul, eval_C, eval_X_pow, eval_X]
        have hω4 : ω ^ 2 * ω ^ 2 = ω := by
          have h : (ω ^ 2 + ω + 1) * (ω - 1) = 0 := by rw [hω_quad, zero_mul]
          have hω3 : ω ^ 3 = 1 := by linear_combination h
          calc ω ^ 2 * ω ^ 2 = ω ^ 3 * ω := by ring
            _ = 1 * ω := by rw [hω3]
            _ = ω := one_mul ω
        have h20 : (2 : F4) = 0 := CharP.cast_eq_zero F4 2
        calc ω ^ 2 * (ω ^ 2 * x ^ 2 + x)
            = (ω ^ 2 * ω ^ 2) * x ^ 2 + ω ^ 2 * x := by ring
          _ = ω * x ^ 2 + ω ^ 2 * x := by rw [hω4]
          _ = (ω ^ 2) ^ 2 * x ^ 2 + ω ^ 2 * x := by rw [sq (ω ^ 2), hω4]
          _ = (ω ^ 2 * x) ^ 2 - (ω ^ 2 * x) := by linear_combination h20 * (ω ^ 2 * x)
      rw [hid]
      have htr0 : Algebra.trace (ZMod 2) F4 ((ω ^ 2 * x) ^ 2 - (ω ^ 2 * x)) = 0 :=
        trace_pow_sub_self 2 F4 (ω ^ 2 * x)
      dsimp only [traceAddChar]
      simp only [AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe, htr0,
        ZMod.stdAddChar.map_zero_eq_one]
    simp_rw [hval1]
    rw [sum_const, card_univ, hcard4, nsmul_eq_mul, mul_one]
    norm_num
  exact ⟨ψ, f, hψ_ne1, hf_deg, hf_not_as, hsum_4⟩

/-- Carlitz–Uchiyama (1957) exact dual binary BCH weight sandwich in pure `ℤ`: for every binary
field `F` of size `2 ^ r` (`1 ≤ r`), every `1 ≤ t`, and every nonzero odd-exponent polynomial
`f(X) = ∑_{j < t} c_j X ^ (2j + 1)`, the punctured Hamming weight satisfies
`(wt - 2 ^ (r - 1)) ^ 2 ≤ (t - 1) ^ 2 * 2 ^ r`. -/
theorem carlitz_uchiyama_dual_bch_weight_sq_le (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] {r t : ℕ} (hr : 1 ≤ r) (hcard : Fintype.card F = 2 ^ r)
    (ht : 1 ≤ t) (c : Fin t → F) (hc : ∃ j : Fin t, c j ≠ 0) :
    let f : F[X] := ∑ j : Fin t, C (c j) * X ^ (2 * j.val + 1)
    ((#{x : F | x ≠ 0 ∧ Algebra.trace (ZMod 2) F (f.eval x) ≠ 0} : ℤ) -
      (2 ^ (r - 1) : ℤ)) ^ 2 ≤ ((t - 1 : ℤ) ^ 2) * (2 ^ r : ℤ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hchar2 : CharP F 2 := (Algebra.charP_iff (ZMod 2) F 2).mp (ZMod.charP 2)
  have hringChar2 : ringChar F = 2 := CharP.eq F (ringChar.charP F) hchar2
  intro f_let
  obtain ⟨f, hf_def⟩ : ∃ f : F[X], f = f_let := ⟨_, rfl⟩
  rw [← hf_def]
  -- Determine exact odd degree `f.natDegree = 2 * j_max.val + 1 ≤ 2 * t - 1`:
  let nzJ : Finset (Fin t) := univ.filter fun j => c j ≠ 0
  obtain ⟨j₀, hj₀⟩ := hc
  have hnz_ne : nzJ.Nonempty := ⟨j₀, mem_filter.mpr ⟨mem_univ j₀, hj₀⟩⟩
  obtain ⟨j_max, hj_max_mem, hj_max_ge⟩ := exists_max_image nzJ Fin.val hnz_ne
  have hcj_max : c j_max ≠ 0 := (mem_filter.mp hj_max_mem).2
  have hf_deg : f.natDegree = 2 * j_max.val + 1 := by
    have hf_nz : f = ∑ j ∈ nzJ, C (c j) * X ^ (2 * j.val + 1) := by
      rw [hf_def]
      dsimp only [f_let]
      rw [← sum_subset (subset_univ nzJ)]
      intro j _ hj_not
      have hcj0 : c j = 0 := by simpa [nzJ] using hj_not
      rw [hcj0, map_zero, zero_mul]
    rw [hf_nz, ← add_sum_erase nzJ _ hj_max_mem]
    have htop_deg : (C (c j_max) * X ^ (2 * j_max.val + 1)).natDegree = 2 * j_max.val + 1 := by
      rw [C_mul_X_pow_eq_monomial, natDegree_monomial, ite_eq_right hcj_max]
    have hrest_lt :
        (∑ j ∈ nzJ.erase j_max, C (c j) * X ^ (2 * j.val + 1)).natDegree <
          (C (c j_max) * X ^ (2 * j_max.val + 1)).natDegree := by
      rw [htop_deg]
      refine natDegree_sum_lt _ _ (by omega) fun j hj => ?_
      have hj_ne : j ≠ j_max := (mem_erase.mp hj).1
      have hj_le : j.val ≤ j_max.val := hj_max_ge j (mem_erase.mp hj).2
      have hj_lt : j.val < j_max.val := lt_of_le_of_ne hj_le (Fin.val_inj.mp.mt hj_ne)
      exact (natDegree_C_mul_X_pow_le _ _).trans_lt (by omega)
    rw [natDegree_add_eq_left_of_natDegree_lt hrest_lt, htop_deg]
  have hd_not_dvd : ¬ ringChar F ∣ f.natDegree := by
    rw [hringChar2, hf_deg]
    omega
  have hd_sub_le : f.natDegree - 1 ≤ 2 * (t - 1) := by
    have := j_max.isLt
    omega
  -- Relate `∑ x : F, traceAddChar 2 F (f.eval x)` to `2 ^ r - 2 * wt`:
  have hf_zero : f.eval 0 = 0 := by
    rw [hf_def]
    dsimp only [f_let]
    rw [← coe_evalRingHom, map_sum (evalRingHom 0)]
    refine sum_eq_zero fun j _ => ?_
    rw [coe_evalRingHom, eval_mul, eval_X_pow, zero_pow (by omega), mul_zero]
  let W_set : Finset F :=
    univ.filter fun x : F => x ≠ 0 ∧ Algebra.trace (ZMod 2) F (f.eval x) ≠ 0
  have hW_def : W_set =
      univ.filter fun x : F => x ≠ 0 ∧ Algebra.trace (ZMod 2) F (f.eval x) ≠ 0 := rfl
  change ((#W_set : ℤ) - (2 ^ (r - 1) : ℤ)) ^ 2 ≤ ((t - 1 : ℤ) ^ 2) * (2 ^ r : ℤ)
  have hchar_val : ∀ x : F,
      traceAddChar 2 F (f.eval x) = if x ∈ W_set then -1 else 1 := by
    intro x
    dsimp only [traceAddChar]
    simp only [AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe]
    by_cases hx0 : x = 0
    · subst hx0
      have hnot : (0 : F) ∉ W_set := by rw [hW_def]; simp
      rw [ite_eq_right hnot, hf_zero, map_zero, ZMod.stdAddChar.map_zero_eq_one]
    · by_cases htr : Algebra.trace (ZMod 2) F (f.eval x) = 0
      · have hnot : x ∉ W_set := by rw [hW_def]; simp [htr]
        rw [ite_eq_right hnot, htr, ZMod.stdAddChar.map_zero_eq_one]
      · have hmem : x ∈ W_set := by rw [hW_def]; exact mem_filter.mpr ⟨mem_univ x, hx0, htr⟩
        have htr1 : Algebra.trace (ZMod 2) F (f.eval x) = 1 := by
          have hv := (Algebra.trace (ZMod 2) F (f.eval x)).val_lt
          have hcases : (Algebra.trace (ZMod 2) F (f.eval x)).val = 0 ∨
              (Algebra.trace (ZMod 2) F (f.eval x)).val = 1 := by omega
          rcases hcases with hv0 | hv1
          · exact absurd ((ZMod.val_eq_zero _).mp hv0) htr
          · rw [← ZMod.natCast_zmod_val (Algebra.trace (ZMod 2) F (f.eval x)), hv1, Nat.cast_one]
        have hstd1 : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
          simpa [mul_assoc, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℂ) ≠ 0),
            Complex.exp_pi_mul_I] using ZMod.stdAddChar_coe (N := 2) (1 : ℤ)
        rw [ite_eq_left hmem, htr1, hstd1]
  have hsum_eq_wt :
      (∑ x : F, traceAddChar 2 F (f.eval x)) =
        (((2 ^ r : ℤ) - 2 * (#W_set : ℤ) : ℤ) : ℂ) := by
    simp_rw [hchar_val]
    rw [sum_ite, filter_mem_eq_inter, univ_inter, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul, mul_one]
    have hcomp : #(univ.filter fun x : F => x ∉ W_set) = Fintype.card F - #W_set := by
      have htot := card_filter_add_card_filter_not (s := (univ : Finset F)) (p := (· ∈ W_set))
      have h1 : univ.filter (· ∈ W_set) = W_set := by ext x; simp
      rw [h1, card_univ] at htot
      omega
    have hle : #W_set ≤ 2 ^ r := hcard ▸ card_le_univ W_set
    rw [hcomp, hcard, Nat.cast_sub hle]
    push_cast
    ring
  have hcu := norm_sum_addChar_eval_le F (traceAddChar_ne_one 2 F) f hd_not_dvd
  rw [hsum_eq_wt, hcard, Complex.norm_intCast] at hcu
  have hsub_pow : (2 ^ r : ℤ) = 2 * (2 ^ (r - 1) : ℤ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
  have habs_le : (2 : ℝ) * |((#W_set : ℤ) - (2 ^ (r - 1) : ℤ) : ℝ)| ≤
      (2 : ℝ) * ((t - 1 : ℕ) : ℝ) * Real.sqrt ((2 ^ r : ℕ) : ℝ) := by
    have heq_abs :
        |(((2 ^ r : ℤ) - 2 * (#W_set : ℤ) : ℤ) : ℝ)| =
          (2 : ℝ) * |((#W_set : ℤ) - (2 ^ (r - 1) : ℤ) : ℝ)| := by
      have hrew : (((2 ^ r : ℤ) - 2 * (#W_set : ℤ) : ℤ) : ℝ) =
          -(2 : ℝ) * ((#W_set : ℤ) - (2 ^ (r - 1) : ℤ) : ℝ) := by
        have hsubZ : ((2 ^ r : ℤ) - 2 * (#W_set : ℤ)) =
            -2 * ((#W_set : ℤ) - (2 ^ (r - 1) : ℤ)) := by
          rw [hsub_pow]; ring
        exact_mod_cast hsubZ
      rw [hrew, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [← heq_abs]
    have hd_cast : ((f.natDegree - 1 : ℕ) : ℝ) ≤ (2 : ℝ) * ((t - 1 : ℕ) : ℝ) := by
      exact_mod_cast hd_sub_le
    exact hcu.trans (mul_le_mul_of_nonneg_right hd_cast (Real.sqrt_nonneg _))
  have habs_half : |((#W_set : ℤ) - (2 ^ (r - 1) : ℤ) : ℝ)| ≤
      ((t - 1 : ℕ) : ℝ) * Real.sqrt ((2 ^ r : ℕ) : ℝ) := by linarith
  have hsq_real :
      (((#W_set : ℤ) - (2 ^ (r - 1) : ℤ) : ℝ)) ^ 2 ≤
        (((t - 1 : ℕ) : ℝ) ^ 2) * ((2 ^ r : ℕ) : ℝ) := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) habs_half 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at h1
    exact h1
  have ht_sub : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
  have hcast_final :
      (((((#W_set : ℤ) - (2 ^ (r - 1) : ℤ)) ^ 2 : ℤ) : ℝ)) ≤
        (((((t : ℤ) - 1) ^ 2 * (2 ^ r : ℤ) : ℤ) : ℝ)) := by
    rw [← ht_sub]
    simpa only [Int.cast_pow, Int.cast_sub, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat,
      Nat.cast_pow, Nat.cast_ofNat] using hsq_real
  exact Int.cast_le.mp hcast_final

section ModInvShortInterval

private theorem injOn_add_natCast_range {p : ℕ} [Fact p.Prime] (c₀ : ZMod p) {K : ℕ}
    (hK : K ≤ p) : Set.InjOn (fun k : ℕ => c₀ + (k : ZMod p)) ↑(range K) := by
  intro k₁ hk₁ k₂ hk₂ heq
  rw [mem_coe, mem_range] at hk₁ hk₂
  have hcast : (k₁ : ZMod p) = (k₂ : ZMod p) := add_left_cancel heq
  rw [← ZMod.val_natCast_of_lt (hk₁.trans_le hK),
    ← ZMod.val_natCast_of_lt (hk₂.trans_le hK), hcast]

/-- Norm of `1 - exp (2 * θ * I)` equals `2 * sin θ` for `θ ∈ [0, π / 2]`. -/
private theorem norm_one_sub_exp_two_mul_I {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi / 2) :
    ‖(1 : ℂ) - Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)‖ = 2 * Real.sin θ := by
  have hsin_nn : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (hpi.trans (by linarith only [Real.pi_pos]))
  have hsq : ‖(1 : ℂ) - Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
      (2 * Real.sin θ) ^ 2 := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hsub : (1 : ℂ) - ((Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * Complex.I) =
        ((1 - Real.cos (2 * θ) : ℝ) : ℂ) + ((-Real.sin (2 * θ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hsub, Complex.sq_norm, Complex.normSq_add_mul_I]
    have hpyth := Real.cos_sq_add_sin_sq (2 * θ)
    have hdouble := Real.cos_two_mul_eq_one_sub θ
    linear_combination hpyth - 2 * hdouble
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Discrete Fourier L¹ bound for a modular interval `I = (range L).image (a₀ + ·)` in `ZMod p`
(`L ≤ p`): `(1 / p) * ∑ s ∈ univ.erase 0, ‖∑ x ∈ I, stdAddChar (s * x)‖ ≤ 1 + Real.log p`. -/
private theorem sum_norm_interval_fourier_le {p : ℕ} [Fact p.Prime]
    (a₀ : ZMod p) {L : ℕ} (hL : L ≤ p) :
    let I_set : Finset (ZMod p) := (range L).image fun k : ℕ => a₀ + (k : ZMod p)
    (1 / (p : ℝ)) * (∑ s ∈ (univ : Finset (ZMod p)).erase 0,
        ‖∑ x ∈ I_set, ZMod.stdAddChar (s * x)‖) ≤
      1 + Real.log p := by
  intro I_set
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  -- Note `k ↦ a₀ + (k : ZMod p)` is injective on `range L` since `L ≤ p`!
  have hinj_L : Set.InjOn (fun k : ℕ => a₀ + (k : ZMod p)) ↑(range L) :=
    injOn_add_natCast_range a₀ hL
  have hgeom_s : ∀ s ∈ (univ : Finset (ZMod p)).erase 0,
      ‖∑ x ∈ I_set, ZMod.stdAddChar (s * x)‖ ≤ 2 / ‖(1 : ℂ) - ZMod.stdAddChar s‖ := by
    intro s hs
    have hs0 : s ≠ 0 := (mem_erase.mp hs).1
    rw [sum_image hinj_L]
    have hfac : (∑ k ∈ range L, ZMod.stdAddChar (s * (a₀ + (k : ZMod p)))) =
        ZMod.stdAddChar (s * a₀) * ∑ k ∈ range L, (ZMod.stdAddChar s) ^ k := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_add, ZMod.stdAddChar.map_add_eq_mul, ← ZMod.stdAddChar.map_nsmul_eq_pow,
        nsmul_eq_mul, mul_comm (k : ZMod p) s]
    rw [hfac, norm_mul]
    have hn1 : ‖ZMod.stdAddChar (s * a₀)‖ = 1 := by
      rw [ZMod.stdAddChar_apply, Circle.norm_coe]
    rw [hn1, one_mul]
    let ζ : ℂ := ZMod.stdAddChar s
    have hζ_norm : ‖ζ‖ = 1 := by dsimp only [ζ]; rw [ZMod.stdAddChar_apply, Circle.norm_coe]
    have hζ_ne1 : ζ ≠ 1 := fun h1 =>
      hs0 (ZMod.injective_stdAddChar (h1.trans ZMod.stdAddChar.map_zero_eq_one.symm))
    have h1ζ_pos : 0 < ‖(1 : ℂ) - ζ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζ_ne1.symm)
    have htele : (1 - ζ) * (∑ k ∈ range L, ζ ^ k) = 1 - ζ ^ L := by
      rw [mul_comm, geom_sum_mul_neg]
    have hprod_le : ‖(1 : ℂ) - ζ‖ * ‖∑ k ∈ range L, ζ ^ k‖ ≤ 2 := by
      rw [← norm_mul, htele]
      calc ‖(1 : ℂ) - ζ ^ L‖ ≤ ‖(1 : ℂ)‖ + ‖ζ ^ L‖ := norm_sub_le _ _
        _ = 1 + ‖ζ‖ ^ L := by rw [norm_one, norm_pow]
        _ = 2 := by rw [hζ_norm, one_pow]; norm_num
    exact (le_div_iff₀' h1ζ_pos).mpr hprod_le
  -- Case `p = 2` vs odd prime `p ≥ 3`:
  rcases hp_prime.eq_two_or_odd' with rfl | hp_odd
  · -- For `p = 2`, `univ.erase 0 = {1}` and `‖∑_{x ∈ I} stdAddChar x‖ ≤ 1` (`L = 0, 1, 2`!):
    have herase2 : (univ : Finset (ZMod 2)).erase 0 = {1} := by
      ext z
      simp only [mem_erase, mem_univ, and_true, mem_singleton]
      exact ⟨fun hz => by
        have hv := z.val_lt
        have hc : z.val = 0 ∨ z.val = 1 := by omega
        rcases hc with h0 | h1
        · exact absurd ((ZMod.val_eq_zero z).mp h0) hz
        · rw [← ZMod.natCast_zmod_val z, h1, Nat.cast_one],
        fun hz => by rw [hz]; exact one_ne_zero⟩
    rw [herase2, sum_singleton]
    simp_rw [one_mul]
    have hnorm_le1 : ‖∑ x ∈ I_set, ZMod.stdAddChar x‖ ≤ 1 := by
      rw [sum_image hinj_L]
      have hcases_L : L = 0 ∨ L = 1 ∨ L = 2 := by omega
      rcases hcases_L with rfl | rfl | rfl
      · rw [range_zero, sum_empty, norm_zero]; exact zero_le_one
      · simp only [range_one, sum_singleton, Nat.cast_zero, add_zero]
        rw [ZMod.stdAddChar_apply, Circle.norm_coe]
      · have hr2 : range 2 = insert 0 {1} := rfl
        rw [hr2, sum_insert (by simp), sum_singleton, Nat.cast_zero, add_zero, Nat.cast_one]
        have hsum2 : ZMod.stdAddChar a₀ + ZMod.stdAddChar (a₀ + 1) = 0 := by
          have hstd1 : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
            simpa [mul_assoc, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℂ) ≠ 0),
              Complex.exp_pi_mul_I] using ZMod.stdAddChar_coe (N := 2) (1 : ℤ)
          rw [ZMod.stdAddChar.map_add_eq_mul, hstd1]
          ring
        rw [hsum2, norm_zero]
        exact zero_le_one
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith only [hnorm_le1, hlog2_nn]
  · -- Odd prime `p ≥ 3`: write `m := (p - 1) / 2 ≥ 1`, so `p = 2 * m + 1`!
    have hp_ge3 : 3 ≤ p := by obtain ⟨k, hk⟩ := hp_odd; have := hp_prime.two_le; omega
    let m : ℕ := (p - 1) / 2
    have hm_eq : 2 * m + 1 = p := by obtain ⟨k, hk⟩ := hp_odd; dsimp [m]; omega
    have hm_pos : 1 ≤ m := by omega
    -- Biject `(Icc 1 m) × Bool` onto `univ.erase 0` via `(r, b) ↦ ±(r : ZMod p)`:
    let pmMap (rb : ℕ × Bool) : ZMod p :=
      if rb.snd then (rb.fst : ZMod p) else -(rb.fst : ZMod p)
    have hpm_bij : ((Icc 1 m) ×ˢ (univ : Finset Bool)).image pmMap =
        (univ : Finset (ZMod p)).erase 0 := by
      ext s
      simp only [mem_image, mem_product, mem_Icc, mem_univ, and_true, Prod.exists,
        Bool.exists_bool, pmMap, Bool.false_eq_true, ↓reduceIte, mem_erase]
      constructor
      · rintro ⟨r, ⟨hr_mem, rfl⟩ | ⟨hr_mem, rfl⟩⟩
        · refine neg_ne_zero.mpr fun h0 => ?_
          have hv := congrArg ZMod.val h0
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
          omega
        · intro h0
          have hv := congrArg ZMod.val h0
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
          omega
      · intro hs0
        have hs_val_pos : 1 ≤ s.val :=
          Nat.pos_of_ne_zero fun h => hs0 ((ZMod.val_eq_zero s).mp h)
        have hs_lt : s.val < p := s.val_lt
        by_cases hle_m : s.val ≤ m
        · exact ⟨s.val, Or.inr ⟨⟨hs_val_pos, hle_m⟩, ZMod.natCast_zmod_val s⟩⟩
        · refine ⟨p - s.val, Or.inl ⟨⟨by omega, by omega⟩, ?_⟩⟩
          rw [Nat.cast_sub hs_lt.le, CharP.cast_eq_zero (ZMod p) p, zero_sub, neg_neg,
            ZMod.natCast_zmod_val s]
    -- Bound each term `s = ±(r : ZMod p)` (`1 ≤ r ≤ m`) by `(p : ℝ) / (2 * r)`:
    have hsin_bound : ∀ r ∈ Icc 1 m, ∀ b : Bool,
        ‖∑ x ∈ I_set, ZMod.stdAddChar (pmMap (r, b) * x)‖ ≤ (p : ℝ) / (2 * (r : ℝ)) := by
      intro r hr b
      have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
      have hrm : r ≤ m := (mem_Icc.mp hr).2
      have hpm_in : pmMap (r, b) ∈ (univ : Finset (ZMod p)).erase 0 := by
        rw [← hpm_bij, mem_image]
        exact ⟨(r, b), mem_product.mpr ⟨hr, mem_univ b⟩, rfl⟩
      have hg := hgeom_s (pmMap (r, b)) hpm_in
      -- Show `‖1 - ZMod.stdAddChar (pmMap (r, b))‖ = 2 * sin (π * r / p) ≥ 4 * r / p`!
      let θ : ℝ := Real.pi * (r : ℝ) / (p : ℝ)
      have hθ_nn : 0 ≤ θ := by dsimp only [θ]; positivity
      have hθ_le : θ ≤ Real.pi / 2 := by
        dsimp only [θ]
        rw [div_le_div_iff₀ hp_pos (by norm_num : (0 : ℝ) < 2)]
        have h2r : (r : ℝ) * 2 ≤ (p : ℝ) := by
          have hc : ((r * 2 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show r * 2 ≤ p by omega)
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using hc
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h2r Real.pi_pos.le
      have hnorm_denom : ‖(1 : ℂ) - ZMod.stdAddChar (pmMap (r, b))‖ = 2 * Real.sin θ := by
        have hpos_r : ‖(1 : ℂ) - ZMod.stdAddChar (r : ZMod p)‖ = 2 * Real.sin θ := by
          have hcoe := ZMod.stdAddChar_coe (N := p) (r : ℤ)
          rw [Int.cast_natCast, Int.cast_natCast] at hcoe
          rw [hcoe]
          have hexp_arg : 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (p : ℂ) =
              ((2 * θ : ℝ) : ℂ) * Complex.I := by
            dsimp only [θ]
            push_cast
            ring
          rw [hexp_arg]
          exact norm_one_sub_exp_two_mul_I hθ_nn hθ_le
        cases b
        · dsimp only [pmMap]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hconj : star ((1 : ℂ) - ZMod.stdAddChar (r : ZMod p)) =
              (1 : ℂ) - ZMod.stdAddChar (-(r : ZMod p)) := by
            rw [star_sub, star_one, addChar_star_apply]
          rw [← hconj, norm_star, hpos_r]
        · dsimp only [pmMap]
          simpa only [↓reduceIte] using hpos_r
      have hjordan : 2 * (r : ℝ) / (p : ℝ) ≤ Real.sin θ := by
        have hm_sin := Real.mul_le_sin hθ_nn hθ_le
        have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hsimp : 2 / Real.pi * θ = 2 * (r : ℝ) / (p : ℝ) := by
          dsimp only [θ]
          field_simp [hpi_ne, hp_pos.ne']
        rwa [hsimp] at hm_sin
      have hr_pos_real : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdenom_ge : 4 * (r : ℝ) / (p : ℝ) ≤ ‖(1 : ℂ) - ZMod.stdAddChar (pmMap (r, b))‖ := by
        rw [hnorm_denom]
        have hmul2 : 4 * (r : ℝ) / (p : ℝ) = 2 * (2 * (r : ℝ) / (p : ℝ)) := by ring
        linarith only [hmul2, hjordan]
      have h4r_pos : (0 : ℝ) < 4 * (r : ℝ) / (p : ℝ) := by positivity
      calc ‖∑ x ∈ I_set, ZMod.stdAddChar (pmMap (r, b) * x)‖
          ≤ 2 / ‖(1 : ℂ) - ZMod.stdAddChar (pmMap (r, b))‖ := hg
        _ ≤ 2 / (4 * (r : ℝ) / (p : ℝ)) :=
            div_le_div_of_nonneg_left (by norm_num) h4r_pos hdenom_ge
        _ = (p : ℝ) / (2 * (r : ℝ)) := by field_simp [hp_pos.ne', hr_pos_real.ne']; ring
    have hsum_img : ∑ s ∈ ((Icc 1 m) ×ˢ (univ : Finset Bool)).image pmMap,
          ‖∑ x ∈ I_set, ZMod.stdAddChar (s * x)‖ ≤
        ∑ rb ∈ (Icc 1 m) ×ˢ (univ : Finset Bool),
          ‖∑ x ∈ I_set, ZMod.stdAddChar (pmMap rb * x)‖ :=
      sum_image_le_of_nonneg fun _ _ => norm_nonneg _
    rw [← hpm_bij]
    calc (1 / (p : ℝ)) * ∑ s ∈ ((Icc 1 m) ×ˢ (univ : Finset Bool)).image pmMap,
            ‖∑ x ∈ I_set, ZMod.stdAddChar (s * x)‖
        ≤ (1 / (p : ℝ)) * ∑ rb ∈ (Icc 1 m) ×ˢ (univ : Finset Bool),
            ‖∑ x ∈ I_set, ZMod.stdAddChar (pmMap rb * x)‖ :=
          mul_le_mul_of_nonneg_left hsum_img (by positivity)
      _ ≤ (1 / (p : ℝ)) * ∑ rb ∈ (Icc 1 m) ×ˢ (univ : Finset Bool),
            ((p : ℝ) / (2 * (rb.fst : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (sum_le_sum fun rb hrb => hsin_bound rb.fst (mem_product.mp hrb).1 rb.snd)
            (by positivity)
      _ = ∑ r ∈ Icc 1 m, ((r : ℝ)⁻¹) := by
          rw [sum_product]
          have hinner : ∀ r ∈ Icc 1 m,
              (∑ _b ∈ (univ : Finset Bool), (p : ℝ) / (2 * (r : ℝ))) =
                (p : ℝ) * (r : ℝ)⁻¹ := by
            intro r _
            rw [Fintype.sum_bool]
            ring
          rw [sum_congr rfl hinner, ← mul_sum, one_div, inv_mul_cancel_left₀ hp_pos.ne']
      _ = (harmonic m : ℝ) := by
          rw [harmonic_eq_sum_Icc, Rat.cast_sum]
          exact sum_congr rfl fun r _ => by push_cast; rfl
      _ ≤ 1 + Real.log m := harmonic_le_one_add_log m
      _ ≤ 1 + Real.log p := by
          have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
          have hmp : (m : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show m ≤ p by omega)
          exact add_le_add le_rfl (Real.log_le_log hm_pos_r hmp)

end ModInvShortInterval

/-- Weil modular-inverse equidistribution in short intervals: for every prime `p` (including
`p = 2`), every `c ≠ 0`, and all modular intervals `I, J ⊆ ZMod p` of lengths `L, M ≤ p`,
`|#{x ∈ I | x ≠ 0 ∧ c * x⁻¹ ∈ J} - L * M / p| ≤ 2 * √p * (1 + log p) ^ 2 + 1`. -/
theorem abs_card_inv_mem_interval_sub_le {p : ℕ} [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0)
    (a₀ b₀ : ZMod p) {L M : ℕ} (hL : L ≤ p) (hM : M ≤ p) :
    let I : Finset (ZMod p) := (range L).image fun k : ℕ => a₀ + (k : ZMod p)
    let J : Finset (ZMod p) := (range M).image fun k : ℕ => b₀ + (k : ZMod p)
    |(#{x ∈ I | x ≠ 0 ∧ c * x⁻¹ ∈ J} : ℝ) - (L * M : ℝ) / p| ≤
      2 * Real.sqrt p * (1 + Real.log p) ^ 2 + 1 := by
  intro I J
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hp_ne_C : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  -- Check `#I = L` and `#J = M` since `L, M ≤ p`:
  have hcard_I : #I = L := by rw [card_image_of_injOn (injOn_add_natCast_range a₀ hL), card_range]
  have hcard_J : #J = M := by rw [card_image_of_injOn (injOn_add_natCast_range b₀ hM), card_range]
  let ψ : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  have hψ : ψ ≠ 1 := by
    have hprim := (ZMod.isPrimitive_stdAddChar p) (one_ne_zero : (1 : ZMod p) ≠ 0)
    intro h1; apply hprim; ext x; simp [ψ, h1]
  -- Fourier indicator identity on `(ZMod p)ˣ`:
  -- Expand `p ^ 2 * N` via additive character orthogonality over `(ZMod p)ˣ`:
  let N_cnt : ℕ := #{x ∈ I | x ≠ 0 ∧ c * x⁻¹ ∈ J}
  let fI (s : ZMod p) : ℂ := ∑ u ∈ I, ψ (-s * u)
  let fJ (t : ZMod p) : ℂ := ∑ v ∈ J, ψ (-t * v)
  have hN_fourier :
      ((p : ℂ) ^ 2) * (N_cnt : ℂ) =
        ∑ s : ZMod p, ∑ t : ZMod p,
          fI s * fJ t * kloostermanSum ψ s (t * c) := by
    have hN_units :
        N_cnt = #{x : (ZMod p)ˣ | (x : ZMod p) ∈ I ∧ c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p) ∈ J} := by
      dsimp only [N_cnt]
      refine card_bij
        (fun x hx => Units.mk0 x (by obtain ⟨_, hx0, _⟩ := mem_filter.mp hx; exact hx0)) ?_ ?_ ?_
      · intro x hx
        obtain ⟨hxI, hx0, hcxJ⟩ := mem_filter.mp hx
        refine mem_filter.mpr ⟨mem_univ _, hxI, ?_⟩
        rw [Units.val_inv_eq_inv_val]
        exact hcxJ
      · intro x₁ _ x₂ _ h
        exact congrArg Units.val h
      · intro u hu
        obtain ⟨_, huI, hcuJ⟩ := mem_filter.mp hu
        refine ⟨(u : ZMod p), mem_filter.mpr ⟨huI, u.ne_zero, ?_⟩, Units.ext rfl⟩
        rw [← Units.val_inv_eq_inv_val]
        exact hcuJ
    -- Expand RHS by swapping `(s, t)` inside `(u ∈ I, v ∈ J, x : (ZMod p)ˣ)`:
    symm
    dsimp only [fI, fJ, kloostermanSum]
    have hexpand :
        (∑ s : ZMod p, ∑ t : ZMod p,
            (∑ u ∈ I, ψ (-s * u)) * (∑ v ∈ J, ψ (-t * v)) *
              ∑ x : (ZMod p)ˣ, ψ (s * (x : ZMod p) + t * c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p))) =
          ∑ x : (ZMod p)ˣ,
            (∑ u ∈ I, ∑ s : ZMod p, ψ (s * ((x : ZMod p) - u))) *
              (∑ v ∈ J, ∑ t : ZMod p, ψ (t * (c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p) - v))) := by
      -- Factor `(∑ s, fI s * ψ (s * x)) * (∑ t, fJ t * ψ (t * c * x⁻¹))` for each `x`:
      calc (∑ s : ZMod p, ∑ t : ZMod p,
              (∑ u ∈ I, ψ (-s * u)) * (∑ v ∈ J, ψ (-t * v)) *
                ∑ x : (ZMod p)ˣ, ψ (s * (x : ZMod p) + t * c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p)))
          = ∑ s : ZMod p, ∑ x : (ZMod p)ˣ, ∑ t : ZMod p,
              ((∑ u ∈ I, ψ (-s * u)) * ψ (s * (x : ZMod p))) *
                ((∑ v ∈ J, ψ (-t * v)) * ψ (t * c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p))) := by
            refine sum_congr rfl fun s _ => ?_
            have h1 : ∀ t : ZMod p,
                (∑ u ∈ I, ψ (-s * u)) * (∑ v ∈ J, ψ (-t * v)) *
                    ∑ x : (ZMod p)ˣ,
                      ψ (s * (x : ZMod p) + t * c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p)) =
                  ∑ x : (ZMod p)ˣ,
                    ((∑ u ∈ I, ψ (-s * u)) * ψ (s * (x : ZMod p))) *
                      ((∑ v ∈ J, ψ (-t * v)) *
                        ψ (t * c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p))) := by
              intro t
              rw [mul_sum]
              refine sum_congr rfl fun x _ => ?_
              rw [ψ.map_add_eq_mul]
              ring
            rw [sum_congr rfl fun t _ => h1 t, sum_comm]
        _ = ∑ x : (ZMod p)ˣ,
              (∑ s : ZMod p, (∑ u ∈ I, ψ (-s * u)) * ψ (s * (x : ZMod p))) *
                (∑ t : ZMod p, (∑ v ∈ J, ψ (-t * v)) *
                  ψ (t * c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p))) := by
            rw [sum_comm]
            refine sum_congr rfl fun x _ => ?_
            simp_rw [← mul_sum]
            rw [← sum_mul]
        _ = _ := by
            refine sum_congr rfl fun x _ => congrArg₂ (· * ·) ?_ ?_
            · simp_rw [sum_mul]
              rw [sum_comm]
              refine sum_congr rfl fun u _ => sum_congr rfl fun s _ => ?_
              rw [← ψ.map_add_eq_mul]; congr 1; ring
            · simp_rw [sum_mul]
              rw [sum_comm]
              refine sum_congr rfl fun v _ => sum_congr rfl fun t _ => ?_
              rw [← ψ.map_add_eq_mul]; congr 1; ring
    rw [hexpand]
    simp_rw [sum_addChar_mul_eq hψ, sub_eq_zero, ZMod.card, Finset.sum_ite_eq]
    have hprod_ind : ∀ x : (ZMod p)ˣ,
        (if (x : ZMod p) ∈ I then (p : ℂ) else 0) *
            (if c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p) ∈ J then (p : ℂ) else 0) =
          if (x : ZMod p) ∈ I ∧ c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p) ∈ J
          then (p : ℂ) ^ 2 else 0 := by
      intro x
      by_cases h1 : (x : ZMod p) ∈ I <;>
        by_cases h2 : c * ((x⁻¹ : (ZMod p)ˣ) : ZMod p) ∈ J <;>
        simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte, mul_zero, zero_mul, sq]
    simp_rw [hprod_ind]
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, hN_units, mul_comm]
  -- Split `∑ s, ∑ t` into: `(0, 0)`, `(0, t ≠ 0)`, `(s ≠ 0, 0)`, and `(s ≠ 0, t ≠ 0)`!
  let nzZ : Finset (ZMod p) := univ.erase 0
  have hfI_0 : fI 0 = (L : ℂ) := by
    dsimp only [fI]
    simp [ψ, ZMod.stdAddChar.map_zero_eq_one, hcard_I]
  have hfJ_0 : fJ 0 = (M : ℂ) := by
    dsimp only [fJ]
    simp [ψ, ZMod.stdAddChar.map_zero_eq_one, hcard_J]
  have hsum_S_nz : ∀ (S : Finset (ZMod p)) (K : ℕ), #S = K →
      (∑ s ∈ nzZ, ∑ u ∈ S, ψ (-s * u)) = (if (0 : ZMod p) ∈ S then (p : ℂ) else 0) - (K : ℂ) := by
    intro S K hSK
    have h0 : (∑ u ∈ S, ψ (-(0 : ZMod p) * u)) = (K : ℂ) := by
      simp [ψ, ZMod.stdAddChar.map_zero_eq_one, hSK]
    have htot : (∑ s : ZMod p, ∑ u ∈ S, ψ (-s * u)) =
        if (0 : ZMod p) ∈ S then (p : ℂ) else 0 := by
      rw [sum_comm]
      have h1 : ∀ u ∈ S, (∑ s : ZMod p, ψ (-s * u)) = if u = 0 then (p : ℂ) else 0 := by
        intro u _
        have hneg_eq : (∑ s : ZMod p, ψ (-s * u)) = ∑ s : ZMod p, ψ (s * (-u)) :=
          sum_congr rfl fun s _ => by congr 1; ring
        simp only [hneg_eq, sum_addChar_mul_eq hψ, neg_eq_zero, ZMod.card]
      rw [sum_congr rfl h1, Finset.sum_ite_eq']
    have hsplit := add_sum_erase univ
      (fun s : ZMod p => ∑ u ∈ S, ψ (-s * u)) (mem_univ (0 : ZMod p))
    rw [h0, htot] at hsplit
    linear_combination hsplit
  have hsum_fI_nz : ∑ s ∈ nzZ, fI s = (if (0 : ZMod p) ∈ I then (p : ℂ) else 0) - (L : ℂ) :=
    hsum_S_nz I L hcard_I
  have hsum_fJ_nz : ∑ t ∈ nzZ, fJ t = (if (0 : ZMod p) ∈ J then (p : ℂ) else 0) - (M : ℂ) :=
    hsum_S_nz J M hcard_J
  have hK00 : kloostermanSum ψ 0 0 = ((p - 1 : ℕ) : ℂ) := by
    dsimp only [kloostermanSum]
    simp only [zero_mul, add_zero, ψ, ZMod.stdAddChar.map_zero_eq_one, sum_const, card_univ,
      Fintype.card_units, ZMod.card, nsmul_eq_mul, mul_one]
  have hK_0t : ∀ t ∈ nzZ, kloostermanSum ψ 0 (t * c) = -1 := by
    intro t ht
    have htc : t * c ≠ 0 := mul_ne_zero (mem_erase.mp ht).1 hc
    obtain ⟨_, h0, _⟩ := kloostermanSum_moments (ZMod p) hψ htc
    exact h0
  have hK_s0 : ∀ s ∈ nzZ, kloostermanSum ψ s 0 = -1 := by
    intro s hs
    obtain ⟨_, h0, _⟩ := kloostermanSum_moments (ZMod p) hψ (mem_erase.mp hs).1
    rw [kloostermanSum_comm, h0]
  -- Decompose `(p : ℂ) ^ 2 * N_cnt`:
  let errZero : ℝ :=
    ((L : ℝ) * (M : ℝ)) / ((p : ℝ) ^ 2) -
      (if (0 : ZMod p) ∈ J then (L : ℝ) / (p : ℝ) else 0) -
      (if (0 : ZMod p) ∈ I then (M : ℝ) / (p : ℝ) else 0)
  have herrZero_abs : |errZero| ≤ 1 := by
    dsimp only [errZero]
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hLp : (L : ℝ) ≤ (p : ℝ) := by exact_mod_cast hL
    have hMp : (M : ℝ) ≤ (p : ℝ) := by exact_mod_cast hM
    have hLp_div : (L : ℝ) / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr hLp
    have hMp_div : (M : ℝ) / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr hMp
    have hLM_div : ((L : ℝ) * (M : ℝ)) / ((p : ℝ) ^ 2) =
        ((L : ℝ) / (p : ℝ)) * ((M : ℝ) / (p : ℝ)) := by
      rw [sq, div_mul_div_comm]
    rw [hLM_div, abs_le]
    set uL := (L : ℝ) / (p : ℝ)
    set uM := (M : ℝ) / (p : ℝ)
    have huL_nn : 0 ≤ uL := div_nonneg hL_nn hp_pos.le
    have huM_nn : 0 ≤ uM := div_nonneg hM_nn hp_pos.le
    have h01 : 0 ≤ uL * uM := mul_nonneg huL_nn huM_nn
    have hle_uL : uL * uM ≤ uL := mul_le_of_le_one_right huL_nn hMp_div
    have hle_uM : uL * uM ≤ uM := mul_le_of_le_one_left huM_nn hLp_div
    have h11 : 0 ≤ (1 - uL) * (1 - uM) :=
      mul_nonneg (sub_nonneg.mpr hLp_div) (sub_nonneg.mpr hMp_div)
    split_ifs <;> constructor <;>
      linarith only [huL_nn, huM_nn, hLp_div, hMp_div, h01, hle_uL, hle_uM, h11]
  -- Isolate the `(s ≠ 0, t ≠ 0)` double sum!
  have hdecomp :
      ((p : ℂ) ^ 2) * (((N_cnt : ℝ) - ((L * M : ℝ) / (p : ℝ)) - errZero : ℝ) : ℂ) =
        ∑ s ∈ nzZ, ∑ t ∈ nzZ, fI s * fJ t * kloostermanSum ψ s (t * c) := by
    have hsplit_s := (add_sum_erase univ
      (fun s : ZMod p => ∑ t : ZMod p, fI s * fJ t * kloostermanSum ψ s (t * c))
      (mem_univ 0)).symm
    have hs0_part :
        (∑ t : ZMod p, fI 0 * fJ t * kloostermanSum ψ 0 (t * c)) =
          (L : ℂ) * (M : ℂ) * ((p - 1 : ℕ) : ℂ) -
            (L : ℂ) * ((if (0 : ZMod p) ∈ J then (p : ℂ) else 0) - (M : ℂ)) := by
      rw [← add_sum_erase univ _ (mem_univ (0 : ZMod p)), zero_mul, hK00, hfI_0, hfJ_0]
      have hcongr_t : ∀ t ∈ nzZ,
          (L : ℂ) * fJ t * kloostermanSum ψ 0 (t * c) = -(L : ℂ) * fJ t :=
        fun t ht => by rw [hK_0t t ht]; ring
      rw [sum_congr rfl hcongr_t, ← mul_sum, hsum_fJ_nz]
      ring
    have hsnz_part :
        (∑ s ∈ nzZ, ∑ t : ZMod p, fI s * fJ t * kloostermanSum ψ s (t * c)) =
          -(M : ℂ) * ((if (0 : ZMod p) ∈ I then (p : ℂ) else 0) - (L : ℂ)) +
            ∑ s ∈ nzZ, ∑ t ∈ nzZ, fI s * fJ t * kloostermanSum ψ s (t * c) := by
      have hper_s : ∀ s ∈ nzZ,
          (∑ t : ZMod p, fI s * fJ t * kloostermanSum ψ s (t * c)) =
            -(M : ℂ) * fI s + ∑ t ∈ nzZ, fI s * fJ t * kloostermanSum ψ s (t * c) := by
        intro s hs
        rw [← add_sum_erase univ _ (mem_univ (0 : ZMod p)), zero_mul, hK_s0 s hs, hfJ_0]
        ring
      rw [sum_congr rfl hper_s, sum_add_distrib, ← mul_sum, hsum_fI_nz]
    have hp1_cast : ((p - 1 : ℕ) : ℂ) = (p : ℂ) - 1 := by
      rw [Nat.cast_sub hp_prime.pos, Nat.cast_one]
    have herr_C :
        ((p : ℂ) ^ 2) * (errZero : ℂ) =
          (L : ℂ) * (M : ℂ) -
            (p : ℂ) * (L : ℂ) * (if (0 : ZMod p) ∈ J then 1 else 0) -
            (p : ℂ) * (M : ℂ) * (if (0 : ZMod p) ∈ I then 1 else 0) := by
      dsimp only [errZero]
      by_cases h0J : (0 : ZMod p) ∈ J <;> by_cases h0I : (0 : ZMod p) ∈ I <;>
        simp only [h0J, h0I, ↓reduceIte, mul_one, mul_zero, sub_zero] <;>
        (push_cast; field_simp [hp_ne_C])
    have hmain_C :
        ((p : ℂ) ^ 2) * (((N_cnt : ℝ) - ((L * M : ℝ) / (p : ℝ)) - errZero : ℝ) : ℂ) =
          ((p : ℂ) ^ 2) * (N_cnt : ℂ) - (p : ℂ) * (L : ℂ) * (M : ℂ) -
            ((p : ℂ) ^ 2) * (errZero : ℂ) := by
      push_cast
      field_simp [hp_ne_C]
    rw [hmain_C, hN_fourier, hsplit_s, hs0_part, hsnz_part, hp1_cast, herr_C]
    split_ifs <;> ring
  -- Bound the `(s ≠ 0, t ≠ 0)` double sum by `2 * √p * (∑_{s ≠ 0} ‖fI s‖) * (∑_{t ≠ 0} ‖fJ t‖)`:
  have hdouble_bound :
      ‖∑ s ∈ nzZ, ∑ t ∈ nzZ, fI s * fJ t * kloostermanSum ψ s (t * c)‖ ≤
        2 * Real.sqrt p * (∑ s ∈ nzZ, ‖fI s‖) * (∑ t ∈ nzZ, ‖fJ t‖) := by
    calc ‖∑ s ∈ nzZ, ∑ t ∈ nzZ, fI s * fJ t * kloostermanSum ψ s (t * c)‖
        ≤ ∑ s ∈ nzZ, ‖∑ t ∈ nzZ, fI s * fJ t * kloostermanSum ψ s (t * c)‖ := norm_sum_le _ _
      _ ≤ ∑ s ∈ nzZ, ∑ t ∈ nzZ, ‖fI s * fJ t * kloostermanSum ψ s (t * c)‖ :=
          sum_le_sum fun s _ => norm_sum_le _ _
      _ ≤ ∑ s ∈ nzZ, ∑ t ∈ nzZ, ‖fI s‖ * ‖fJ t‖ * (2 * Real.sqrt p) := by
          refine sum_le_sum fun s hs => sum_le_sum fun t _ => ?_
          rw [norm_mul, norm_mul]
          have hs0 : s ≠ 0 := (mem_erase.mp hs).1
          have hk_le :=
            (norm_kloostermanSum_le_two_mul_sqrt (ZMod p) hψ (a := s) (b := t * c) (Or.inl hs0)).1
          rw [ZMod.card] at hk_le
          exact mul_le_mul_of_nonneg_left hk_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = 2 * Real.sqrt p * (∑ s ∈ nzZ, ‖fI s‖) * (∑ t ∈ nzZ, ‖fJ t‖) := by
          have h1 : ∀ s ∈ nzZ,
              (∑ t ∈ nzZ, ‖fI s‖ * ‖fJ t‖ * (2 * Real.sqrt p)) =
                (2 * Real.sqrt p) * ‖fI s‖ * ∑ t ∈ nzZ, ‖fJ t‖ := by
            intro s _
            rw [mul_sum]
            exact sum_congr rfl fun t _ => by ring
          rw [sum_congr rfl h1, ← sum_mul, ← mul_sum]
  -- Relate `‖fI s‖` / `‖fJ t‖` to `sum_norm_interval_fourier_le` via `s ↦ -s` on `nzZ`!
  have hsum_neg_le : ∀ {K_len : ℕ} (c₀ : ZMod p) (hK : K_len ≤ p),
      let S_int : Finset (ZMod p) := (range K_len).image fun k : ℕ => c₀ + (k : ZMod p)
      (1 / (p : ℝ)) * (∑ s ∈ nzZ, ‖∑ x ∈ S_int, ZMod.stdAddChar ((-s) * x)‖) ≤
        1 + Real.log p := by
    intro K_len c₀ hK S_int
    have hperm : (∑ s ∈ nzZ, ‖∑ x ∈ S_int, ZMod.stdAddChar ((-s) * x)‖) =
        ∑ s ∈ nzZ, ‖∑ x ∈ S_int, ZMod.stdAddChar (s * x)‖ := by
      refine sum_bij (fun s _ => -s)
        (fun s hs => mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp hs).1, mem_univ _⟩)
        (fun _ _ _ _ h => neg_inj.mp h)
        (fun s hs => ⟨-s, mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp hs).1, mem_univ _⟩,
          neg_neg s⟩)
        (fun _ _ => rfl)
    rw [hperm]
    exact sum_norm_interval_fourier_le c₀ hK
  have hsum_fI_le : (1 / (p : ℝ)) * (∑ s ∈ nzZ, ‖fI s‖) ≤ 1 + Real.log p := hsum_neg_le a₀ hL
  have hsum_fJ_le : (1 / (p : ℝ)) * (∑ t ∈ nzZ, ‖fJ t‖) ≤ 1 + Real.log p := hsum_neg_le b₀ hM
  -- Divide `hdecomp` by `p ^ 2` and combine with `|errZero| ≤ 1`:
  have hnorm_decomp := congrArg norm hdecomp
  rw [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs] at hnorm_decomp
  have hquot_le :
      |(N_cnt : ℝ) - (L * M : ℝ) / (p : ℝ) - errZero| ≤
        2 * Real.sqrt p * (1 + Real.log p) ^ 2 := by
    have hp2_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
    have hmul_p2 :
        (p : ℝ) ^ 2 * |(N_cnt : ℝ) - (L * M : ℝ) / (p : ℝ) - errZero| ≤
          (p : ℝ) ^ 2 * (2 * Real.sqrt p * (1 + Real.log p) ^ 2) := by
      rw [hnorm_decomp]
      have hfI_p : (∑ s ∈ nzZ, ‖fI s‖) ≤ (p : ℝ) * (1 + Real.log p) := by
        have h := mul_le_mul_of_nonneg_left hsum_fI_le hp_pos.le
        rwa [← mul_assoc, mul_one_div_cancel hp_pos.ne', one_mul] at h
      have hfJ_p : (∑ t ∈ nzZ, ‖fJ t‖) ≤ (p : ℝ) * (1 + Real.log p) := by
        have h := mul_le_mul_of_nonneg_left hsum_fJ_le hp_pos.le
        rwa [← mul_assoc, mul_one_div_cancel hp_pos.ne', one_mul] at h
      have hprod_IJ :
          (∑ s ∈ nzZ, ‖fI s‖) * (∑ t ∈ nzZ, ‖fJ t‖) ≤
            ((p : ℝ) * (1 + Real.log p)) * ((p : ℝ) * (1 + Real.log p)) :=
        mul_le_mul hfI_p hfJ_p (sum_nonneg fun _ _ => norm_nonneg _)
          (mul_nonneg hp_pos.le (add_nonneg zero_le_one (Real.log_nonneg
            (by exact_mod_cast hp_prime.one_lt.le))))
      calc ‖∑ s ∈ nzZ, ∑ t ∈ nzZ, fI s * fJ t * kloostermanSum ψ s (t * c)‖
          ≤ (2 * Real.sqrt p) * ((∑ s ∈ nzZ, ‖fI s‖) * (∑ t ∈ nzZ, ‖fJ t‖)) := by
              rw [← mul_assoc]; exact hdouble_bound
        _ ≤ (2 * Real.sqrt p) * (((p : ℝ) * (1 + Real.log p)) * ((p : ℝ) * (1 + Real.log p))) :=
            mul_le_mul_of_nonneg_left hprod_IJ (by positivity)
        _ = (p : ℝ) ^ 2 * (2 * Real.sqrt p * (1 + Real.log p) ^ 2) := by ring
    exact le_of_mul_le_mul_left hmul_p2 hp2_pos
  have htri :
      |(N_cnt : ℝ) - (L * M : ℝ) / (p : ℝ)| ≤
        |(N_cnt : ℝ) - (L * M : ℝ) / (p : ℝ) - errZero| + |errZero| := by
    have hid : (N_cnt : ℝ) - (L * M : ℝ) / (p : ℝ) =
        ((N_cnt : ℝ) - (L * M : ℝ) / (p : ℝ) - errZero) + errZero := by ring
    conv_lhs => rw [hid]
    exact abs_add_le _ _
  linarith only [htri, hquot_le, herrZero_abs]

end Cslib.NumberTheory
