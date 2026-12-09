/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.SL2FpPrincipalSeries
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RepresentationTheory.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Odd Weil Half-Representation of `SL₂(𝔽_p)` (`p ≡ 1 (mod 4)`)

Constructs the finite-field Weil representation of `SL₂(𝔽_p)` on `ZMod p → ℂ` using Mathlib's
additive characters and quadratic Gauss sums (`Mathlib.NumberTheory.GaussSum`), restricts it to the
`((p - 1) / 2)`-dimensional odd subspace `{f : ZMod p → ℂ | ∀ x, f (-x) = -f x}`, and proves that
for every prime `p ≡ 1 (mod 4)` the resulting representation is faithful with `ρ (-1) = -id`
(yielding e.g. `D_faith(SL₂(𝔽₅)) ≤ 2`).
-/

public section

namespace Cslib.GroupTheory

private noncomputable def weilAddChar (p : ℕ) [hp : Fact p.Prime] : AddChar (ZMod p) ℂ :=
  AddChar.zmodChar p (Complex.isPrimitiveRoot_exp p hp.out.ne_zero).pow_eq_one

private lemma weilAddChar_isPrimitive (p : ℕ) [hp : Fact p.Prime] :
    (weilAddChar p).IsPrimitive :=
  AddChar.zmodChar_primitive_of_primitive_root p (Complex.isPrimitiveRoot_exp p hp.out.ne_zero)

private lemma weilAddChar_ne_zero (p : ℕ) [Fact p.Prime] (a : ZMod p) : weilAddChar p a ≠ 0 :=
  ((weilAddChar p).val_isUnit a).ne_zero

private noncomputable def weilGaussSum (p : ℕ) [Fact p.Prime] : ℂ :=
  gaussSum (quadCharComplex p) (weilAddChar p)

private lemma weilGaussSum_sq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    weilGaussSum p ^ 2 = quadCharComplex p (-1) * (p : ℂ) := by
  simpa [weilGaussSum, ZMod.card] using
    gaussSum_sq (quadCharComplex_ne_one p hp) (quadCharComplex_isQuadratic p)
      (weilAddChar_isPrimitive p)

private lemma weilGaussSum_ne_zero {p : ℕ} [hp : Fact p.Prime] (h2 : p ≠ 2) :
    weilGaussSum p ≠ 0 :=
  gaussSum_ne_zero_of_nontrivial (by simpa [ZMod.card] using hp.out.ne_zero)
    (quadCharComplex_ne_one p h2) (weilAddChar_isPrimitive p)

private lemma sum_sq_eq_sum_one_add_quadChar {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (f : ZMod p → ℂ) :
    ∑ x : ZMod p, f (x ^ 2) = ∑ t : ZMod p, (1 + quadCharComplex p t) * f t := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  have h2ne : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero hchar
  rw [← Finset.sum_fiberwise Finset.univ (fun x : ZMod p => x ^ 2) (fun x => f (x ^ 2))]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hfib : ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ^ 2 = t), f (x ^ 2) =
      ((Finset.univ.filter (fun x : ZMod p => x ^ 2 = t)).card : ℂ) * f t := by
    rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2],
      Finset.sum_const, nsmul_eq_mul]
  rw [hfib]; congr 1
  by_cases ht : t = 0
  · subst ht
    have hset : Finset.univ.filter (fun x : ZMod p => x ^ 2 = 0) = {0} := by
      ext x; simp
    rw [hset, Finset.card_singleton, MulChar.map_zero]; norm_num
  · by_cases hsq : IsSquare t
    · obtain ⟨r, hr⟩ := hsq
      have hr2 : r ^ 2 = t := by rw [sq, ← hr]
      have hr0 : r ≠ 0 := fun h0 => ht (by rw [← hr2, h0, zero_pow two_ne_zero])
      have hrneg : r ≠ -r := fun h => hr0 <|
        (mul_eq_zero.mp (show (2 : ZMod p) * r = 0 by linear_combination h)).resolve_left h2ne
      have hset : Finset.univ.filter (fun x : ZMod p => x ^ 2 = t) = {r, -r} := by
        ext x; simp [← hr2, sq_eq_sq_iff_eq_or_eq_neg]
      rw [hset, Finset.card_pair hrneg, quadCharComplex, MulChar.ringHomComp_apply,
        (quadraticChar_one_iff_isSquare ht).mpr ⟨r, hr⟩]
      norm_num
    · have hset : Finset.univ.filter (fun x : ZMod p => x ^ 2 = t) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro hx; exact hsq ⟨x, by rw [← hx, sq]⟩
      rw [hset, Finset.card_empty, quadCharComplex, MulChar.ringHomComp_apply,
        quadraticChar_neg_one_iff_not_isSquare.mpr hsq]
      norm_num

private lemma sum_weilAddChar_mul_sq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a : ZMod p} (ha : a ≠ 0) :
    ∑ x : ZMod p, weilAddChar p (a * x ^ 2) = quadCharComplex p a * weilGaussSum p := by
  rw [sum_sq_eq_sum_one_add_quadChar hp (fun t => weilAddChar p (a * t))]
  simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
  have hsum0 : ∑ t : ZMod p, weilAddChar p (a * t) = 0 := by
    simp_rw [mul_comm a]
    simpa [ha] using AddChar.sum_mulShift (R' := ℂ) a (weilAddChar_isPrimitive p)
  rw [hsum0, zero_add]
  have hgs : ∑ t : ZMod p, quadCharComplex p t * weilAddChar p (a * t) =
      gaussSum (quadCharComplex p) ((weilAddChar p).mulShift a) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [AddChar.mulShift_apply, mul_comm]
  rw [hgs, ← Units.val_mk0 ha, gaussSum_mulShift_eq, (quadCharComplex_isQuadratic p).inv,
    Units.val_mk0, weilGaussSum]

private lemma sum_weilAddChar_quad {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {α : ZMod p} (hα : α ≠ 0) (β : ZMod p) :
    ∑ z : ZMod p, weilAddChar p (α * z ^ 2 + β * z) =
      weilAddChar p (-(β ^ 2) / (4 * α)) * quadCharComplex p α * weilGaussSum p := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  have h2ne : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero hchar
  have h4ne : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by ring]; exact mul_ne_zero h2ne h2ne
  let u : ZMod p := β / (2 * α)
  have hshift : ∑ z : ZMod p, weilAddChar p (α * z ^ 2 + β * z) =
      ∑ w : ZMod p, weilAddChar p (α * (w - u) ^ 2 + β * (w - u)) :=
    (Fintype.sum_equiv (Equiv.subRight u) _ _ fun _ => rfl).symm
  rw [hshift]
  have hcomp : ∀ w : ZMod p,
      α * (w - u) ^ 2 + β * (w - u) = -(β ^ 2) / (4 * α) + α * w ^ 2 := fun w => by
    dsimp only [u]; field_simp [h2ne, h4ne, hα]; ring
  simp_rw [hcomp, AddChar.map_add_eq_mul, ← Finset.mul_sum, sum_weilAddChar_mul_sq hp hα, mul_assoc]

private lemma sl2_det_eq_one {p : ℕ} (g : SL2ZMod p) :
    g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
  rw [← Matrix.det_fin_two]; exact g.prop

private lemma sl2_upper_diag_ne_zero {p : ℕ} [Fact p.Prime] {g : SL2ZMod p}
    (hc : g.val 1 0 = 0) : g.val 0 0 * g.val 1 1 = 1 ∧ g.val 0 0 ≠ 0 ∧ g.val 1 1 ≠ 0 := by
  have hd := sl2_det_eq_one g; rw [hc, mul_zero, sub_zero] at hd
  exact ⟨hd, fun h => by rw [h, zero_mul] at hd; exact zero_ne_one hd,
    fun h => by rw [h, mul_zero] at hd; exact zero_ne_one hd⟩

private noncomputable def weilOp (p : ℕ) [Fact p.Prime] (g : SL2ZMod p) :
    (ZMod p → ℂ) →ₗ[ℂ] (ZMod p → ℂ) where
  toFun f x :=
    if g.val 1 0 = 0 then
      quadCharComplex p (g.val 0 0) * weilAddChar p (g.val 0 0 * g.val 0 1 * x ^ 2) *
        f (g.val 0 0 * x)
    else
      quadCharComplex p (g.val 1 0) / weilGaussSum p *
        ∑ y : ZMod p,
          weilAddChar p ((g.val 1 0)⁻¹ * (g.val 0 0 * x ^ 2 - 2 * x * y + g.val 1 1 * y ^ 2)) *
            f y
  map_add' _ _ := funext fun x => by
    by_cases hc : g.val 1 0 = 0 <;> simp [hc, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun x => by
    by_cases hc : g.val 1 0 = 0
    · simp only [hc, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
    · simp only [hc, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring

private lemma weilOp_mul_zero_zero {p : ℕ} [Fact p.Prime] {g₁ g₂ : SL2ZMod p}
    (hc₁ : g₁.val 1 0 = 0) (hc₂ : g₂.val 1 0 = 0) (f : ZMod p → ℂ) (x : ZMod p) :
    weilOp p (g₁ * g₂) f x = weilOp p g₁ (weilOp p g₂ f) x := by
  obtain ⟨hd₂, _, _⟩ := sl2_upper_diag_ne_zero hc₂
  have hc : (g₁ * g₂).val 1 0 = 0 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hc₁, hc₂]
  have ha : (g₁ * g₂).val 0 0 = g₁.val 0 0 * g₂.val 0 0 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hc₂]
  have hb : (g₁ * g₂).val 0 1 = g₁.val 0 0 * g₂.val 0 1 + g₁.val 0 1 * g₂.val 1 1 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hexp : (g₁ * g₂).val 0 0 * (g₁ * g₂).val 0 1 * x ^ 2 =
      g₁.val 0 0 * g₁.val 0 1 * x ^ 2 + g₂.val 0 0 * g₂.val 0 1 * (g₁.val 0 0 * x) ^ 2 := by
    rw [ha, hb]; linear_combination g₁.val 0 0 * g₁.val 0 1 * x ^ 2 * hd₂
  simp only [weilOp, LinearMap.coe_mk, AddHom.coe_mk, hc, hc₁, hc₂, ↓reduceIte]
  rw [hexp, ha, AddChar.map_add_eq_mul, map_mul,
    show g₂.val 0 0 * (g₁.val 0 0 * x) = g₁.val 0 0 * g₂.val 0 0 * x by ring]; ring

private lemma weilOp_mul_zero_ne {p : ℕ} [Fact p.Prime] {g₁ g₂ : SL2ZMod p}
    (hc₁ : g₁.val 1 0 = 0) (hc₂ : g₂.val 1 0 ≠ 0) (f : ZMod p → ℂ) (x : ZMod p) :
    weilOp p (g₁ * g₂) f x = weilOp p g₁ (weilOp p g₂ f) x := by
  obtain ⟨hd₁, ha₁, hd₁0⟩ := sl2_upper_diag_ne_zero hc₁
  have hc : (g₁ * g₂).val 1 0 = g₁.val 1 1 * g₂.val 1 0 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hc₁]
  have hc0 : (g₁ * g₂).val 1 0 ≠ 0 := by rw [hc]; exact mul_ne_zero hd₁0 hc₂
  have ha : (g₁ * g₂).val 0 0 = g₁.val 0 0 * g₂.val 0 0 + g₁.val 0 1 * g₂.val 1 0 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hd : (g₁ * g₂).val 1 1 = g₁.val 1 1 * g₂.val 1 1 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hc₁]
  have hχ : quadCharComplex p (g₁.val 1 1) = quadCharComplex p (g₁.val 0 0) := by
    have h1 : quadCharComplex p (g₁.val 0 0) * quadCharComplex p (g₁.val 1 1) = 1 := by
      rw [← map_mul, hd₁, map_one]
    linear_combination quadCharComplex p (g₁.val 0 0) * h1 -
      quadCharComplex p (g₁.val 1 1) * quadCharComplex_sq p ha₁
  simp only [weilOp, LinearMap.coe_mk, AddHom.coe_mk, hc₁, hc₂, hc0, ↓reduceIte, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hexp : ((g₁ * g₂).val 1 0)⁻¹ * ((g₁ * g₂).val 0 0 * x ^ 2 - 2 * x * y +
      (g₁ * g₂).val 1 1 * y ^ 2) = g₁.val 0 0 * g₁.val 0 1 * x ^ 2 +
      (g₂.val 1 0)⁻¹ * (g₂.val 0 0 * (g₁.val 0 0 * x) ^ 2 - 2 * (g₁.val 0 0 * x) * y +
        g₂.val 1 1 * y ^ 2) := by
    rw [hc, ha, hd]; field_simp [hd₁0, hc₂]
    linear_combination (2 * x * y - g₁.val 0 0 * g₂.val 0 0 * x ^ 2 -
      g₁.val 0 1 * g₂.val 1 0 * x ^ 2) * hd₁
  rw [hexp, AddChar.map_add_eq_mul, hc, map_mul, hχ]; ring

private lemma weilOp_mul_ne_zero {p : ℕ} [Fact p.Prime] {g₁ g₂ : SL2ZMod p}
    (hc₁ : g₁.val 1 0 ≠ 0) (hc₂ : g₂.val 1 0 = 0) (f : ZMod p → ℂ) (x : ZMod p) :
    weilOp p (g₁ * g₂) f x = weilOp p g₁ (weilOp p g₂ f) x := by
  obtain ⟨hd₂, ha₂, _⟩ := sl2_upper_diag_ne_zero hc₂
  have hc : (g₁ * g₂).val 1 0 = g₁.val 1 0 * g₂.val 0 0 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hc₂]
  have hc0 : (g₁ * g₂).val 1 0 ≠ 0 := by rw [hc]; exact mul_ne_zero hc₁ ha₂
  have ha : (g₁ * g₂).val 0 0 = g₁.val 0 0 * g₂.val 0 0 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hc₂]
  have hd : (g₁ * g₂).val 1 1 = g₁.val 1 0 * g₂.val 0 1 + g₁.val 1 1 * g₂.val 1 1 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [weilOp, LinearMap.coe_mk, AddHom.coe_mk, hc₁, hc₂, hc0, ↓reduceIte]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (Fintype.sum_equiv (Equiv.mulLeft₀ (g₂.val 0 0) ha₂) _ _ fun z => ?_).symm
  have hexp : ((g₁ * g₂).val 1 0)⁻¹ * ((g₁ * g₂).val 0 0 * x ^ 2 - 2 * x * (g₂.val 0 0 * z) +
      (g₁ * g₂).val 1 1 * (g₂.val 0 0 * z) ^ 2) =
      (g₁.val 1 0)⁻¹ * (g₁.val 0 0 * x ^ 2 - 2 * x * z + g₁.val 1 1 * z ^ 2) +
        g₂.val 0 0 * g₂.val 0 1 * z ^ 2 := by
    rw [hc, ha, hd]; field_simp [hc₁, ha₂]
    linear_combination g₁.val 1 1 * z ^ 2 * hd₂
  simp only [Equiv.mulLeft₀_apply]
  rw [hexp, AddChar.map_add_eq_mul, hc, map_mul (quadCharComplex p)]; ring

private lemma weilOp_mul_ne_ne_rhs {p : ℕ} [Fact p.Prime] {g₁ g₂ : SL2ZMod p}
    (hc₁ : g₁.val 1 0 ≠ 0) (hc₂ : g₂.val 1 0 ≠ 0) (f : ZMod p → ℂ) (x : ZMod p) :
    weilOp p g₁ (weilOp p g₂ f) x =
      quadCharComplex p (g₁.val 1 0 * g₂.val 1 0) / weilGaussSum p ^ 2 *
        ∑ y : ZMod p, f y * weilAddChar p ((g₁.val 1 0)⁻¹ * g₁.val 0 0 * x ^ 2 +
          (g₂.val 1 0)⁻¹ * g₂.val 1 1 * y ^ 2) *
          ∑ z : ZMod p, weilAddChar p (((g₁.val 1 0 * g₂.val 1 0)⁻¹ * (g₁ * g₂).val 1 0) * z ^ 2 +
            (-2 * ((g₁.val 1 0)⁻¹ * x + (g₂.val 1 0)⁻¹ * y)) * z) := by
  have hc_eq : (g₁ * g₂).val 1 0 = g₁.val 1 0 * g₂.val 0 0 + g₁.val 1 1 * g₂.val 1 0 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [weilOp, LinearMap.coe_mk, AddHom.coe_mk, hc₁, hc₂, ↓reduceIte]
  rw [Finset.mul_sum, Finset.mul_sum]
  have hL : ∀ z : ZMod p, quadCharComplex p (g₁.val 1 0) / weilGaussSum p *
      (weilAddChar p ((g₁.val 1 0)⁻¹ * (g₁.val 0 0 * x ^ 2 - 2 * x * z + g₁.val 1 1 * z ^ 2)) *
        (quadCharComplex p (g₂.val 1 0) / weilGaussSum p *
          ∑ y : ZMod p, weilAddChar p ((g₂.val 1 0)⁻¹ *
            (g₂.val 0 0 * z ^ 2 - 2 * z * y + g₂.val 1 1 * y ^ 2)) * f y)) =
      ∑ y : ZMod p, quadCharComplex p (g₁.val 1 0) / weilGaussSum p *
        (weilAddChar p ((g₁.val 1 0)⁻¹ * (g₁.val 0 0 * x ^ 2 - 2 * x * z + g₁.val 1 1 * z ^ 2)) *
          (quadCharComplex p (g₂.val 1 0) / weilGaussSum p *
            (weilAddChar p ((g₂.val 1 0)⁻¹ *
              (g₂.val 0 0 * z ^ 2 - 2 * z * y + g₂.val 1 1 * y ^ 2)) * f y))) := fun z => by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  simp_rw [hL]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
  have hexp : (g₁.val 1 0)⁻¹ * (g₁.val 0 0 * x ^ 2 - 2 * x * z + g₁.val 1 1 * z ^ 2) +
      (g₂.val 1 0)⁻¹ * (g₂.val 0 0 * z ^ 2 - 2 * z * y + g₂.val 1 1 * y ^ 2) =
      ((g₁.val 1 0)⁻¹ * g₁.val 0 0 * x ^ 2 + (g₂.val 1 0)⁻¹ * g₂.val 1 1 * y ^ 2) +
        ((g₁.val 1 0 * g₂.val 1 0)⁻¹ * (g₁ * g₂).val 1 0 * z ^ 2 +
          -2 * ((g₁.val 1 0)⁻¹ * x + (g₂.val 1 0)⁻¹ * y) * z) := by
    rw [hc_eq]; field_simp [hc₁, hc₂]; ring
  rw [map_mul (quadCharComplex p)]
  calc _ = quadCharComplex p (g₁.val 1 0) * quadCharComplex p (g₂.val 1 0) /
        weilGaussSum p ^ 2 * f y *
        (weilAddChar p ((g₁.val 1 0)⁻¹ * (g₁.val 0 0 * x ^ 2 - 2 * x * z + g₁.val 1 1 * z ^ 2)) *
          weilAddChar p ((g₂.val 1 0)⁻¹ * (g₂.val 0 0 * z ^ 2 - 2 * z * y + g₂.val 1 1 * y ^ 2))) :=
          by ring
    _ = _ := by rw [← AddChar.map_add_eq_mul, hexp, AddChar.map_add_eq_mul]; ring

private lemma weilOp_mul_ne_ne_zero {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {g₁ g₂ : SL2ZMod p}
    (hc₁ : g₁.val 1 0 ≠ 0) (hc₂ : g₂.val 1 0 ≠ 0) (hc0 : (g₁ * g₂).val 1 0 = 0)
    (f : ZMod p → ℂ) (x : ZMod p) :
    weilOp p (g₁ * g₂) f x = weilOp p g₁ (weilOp p g₂ f) x := by
  have hd₁ := sl2_det_eq_one g₁; have hd₂ := sl2_det_eq_one g₂
  have h2ne : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact hp)
  have hc_eq : g₁.val 1 0 * g₂.val 0 0 + g₁.val 1 1 * g₂.val 1 0 = 0 := by
    simpa [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] using hc0
  have ha_eq : (g₁ * g₂).val 0 0 = g₁.val 0 0 * g₂.val 0 0 + g₁.val 0 1 * g₂.val 1 0 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hca : g₁.val 1 0 * (g₁ * g₂).val 0 0 + g₂.val 1 0 = 0 := by
    rw [ha_eq]; linear_combination g₁.val 0 0 * hc_eq - g₂.val 1 0 * hd₁
  rw [weilOp_mul_ne_ne_rhs hc₁ hc₂]
  have hinner : ∀ y : ZMod p,
      ∑ z : ZMod p, weilAddChar p (((g₁.val 1 0 * g₂.val 1 0)⁻¹ * (g₁ * g₂).val 1 0) * z ^ 2 +
        (-2 * ((g₁.val 1 0)⁻¹ * x + (g₂.val 1 0)⁻¹ * y)) * z) =
      if y = (g₁ * g₂).val 0 0 * x then (p : ℂ) else 0 := fun y => by
    have hsimp : ∀ z : ZMod p, ((g₁.val 1 0 * g₂.val 1 0)⁻¹ * (g₁ * g₂).val 1 0) * z ^ 2 +
        (-2 * ((g₁.val 1 0)⁻¹ * x + (g₂.val 1 0)⁻¹ * y)) * z =
        z * (-2 * ((g₁.val 1 0)⁻¹ * x + (g₂.val 1 0)⁻¹ * y)) := fun z => by
      rw [hc0]; ring
    simp_rw [hsimp]
    rw [AddChar.sum_mulShift _ (weilAddChar_isPrimitive p), ZMod.card]
    have hiff : -2 * ((g₁.val 1 0)⁻¹ * x + (g₂.val 1 0)⁻¹ * y) = 0 ↔
        y = (g₁ * g₂).val 0 0 * x := by
      rw [mul_eq_zero, or_iff_right (neg_ne_zero.mpr h2ne)]
      constructor <;> intro h
      · have h1 : g₂.val 1 0 * x + g₁.val 1 0 * y = 0 := by
          have := congrArg (· * (g₁.val 1 0 * g₂.val 1 0)) h
          field_simp [hc₁, hc₂] at this; linear_combination this
        exact sub_eq_zero.mp ((mul_eq_zero.mp (show g₁.val 1 0 * (y - (g₁ * g₂).val 0 0 * x) = 0 by
          linear_combination h1 - x * hca)).resolve_left hc₁)
      · rw [h]; field_simp [hc₁, hc₂]; linear_combination x * hca
    simp only [hiff, apply_ite Nat.cast, Nat.cast_zero]
  simp_rw [hinner, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hb_eq : (g₁ * g₂).val 0 1 = g₁.val 0 0 * g₂.val 0 1 + g₁.val 0 1 * g₂.val 1 1 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hexp : (g₁.val 1 0)⁻¹ * g₁.val 0 0 * x ^ 2 +
      (g₂.val 1 0)⁻¹ * g₂.val 1 1 * ((g₁ * g₂).val 0 0 * x) ^ 2 =
      (g₁ * g₂).val 0 0 * (g₁ * g₂).val 0 1 * x ^ 2 := by
    have ha' : (g₁ * g₂).val 0 0 = -g₂.val 1 0 * (g₁.val 1 0)⁻¹ := by
      field_simp [hc₁]; linear_combination hca
    rw [ha', hb_eq]; field_simp [hc₁, hc₂]
    linear_combination (g₁.val 0 0 * g₂.val 1 1 * x ^ 2) * hc_eq -
      (g₁.val 0 0 * g₁.val 1 0 * x ^ 2) * hd₂ - (g₂.val 1 0 * g₂.val 1 1 * x ^ 2) * hd₁
  have hχ : quadCharComplex p (g₁.val 1 0 * g₂.val 1 0) / weilGaussSum p ^ 2 * (p : ℂ) =
      quadCharComplex p ((g₁ * g₂).val 0 0) := by
    have hneg : -(g₁.val 1 0 * g₂.val 1 0) = g₁.val 1 0 ^ 2 * (g₁ * g₂).val 0 0 := by
      linear_combination -g₁.val 1 0 * hca
    have hχneg := quadCharComplex_sq p (show (-1 : ZMod p) ≠ 0 from neg_ne_zero.mpr one_ne_zero)
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    rw [weilGaussSum_sq hp]
    have h1 : quadCharComplex p (g₁.val 1 0 * g₂.val 1 0) * quadCharComplex p (-1) =
        quadCharComplex p ((g₁ * g₂).val 0 0) := by
      rw [← map_mul, mul_neg_one, hneg, sq, map_mul, map_mul, quadCharComplex_sq p hc₁, one_mul]
    field_simp [hp0, (show quadCharComplex p (-1) ≠ 0 from fun h => by
      rw [h, zero_mul] at hχneg; exact zero_ne_one hχneg)]
    linear_combination h1 * quadCharComplex p (-1) -
      quadCharComplex p (g₁.val 1 0 * g₂.val 1 0) * hχneg
  simp only [weilOp, LinearMap.coe_mk, AddHom.coe_mk, hc0, ↓reduceIte, hexp]
  rw [← hχ]; ring

private lemma weilOp_mul_ne_ne_ne {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {g₁ g₂ : SL2ZMod p}
    (hc₁ : g₁.val 1 0 ≠ 0) (hc₂ : g₂.val 1 0 ≠ 0) (hc0 : (g₁ * g₂).val 1 0 ≠ 0)
    (f : ZMod p → ℂ) (x : ZMod p) :
    weilOp p (g₁ * g₂) f x = weilOp p g₁ (weilOp p g₂ f) x := by
  have hd₁ := sl2_det_eq_one g₁; have hd₂ := sl2_det_eq_one g₂
  have h2ne : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact hp)
  have h4ne : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by ring]; exact mul_ne_zero h2ne h2ne
  have hGne : weilGaussSum p ≠ 0 := weilGaussSum_ne_zero hp
  set c := (g₁ * g₂).val 1 0
  have hc_eq : c = g₁.val 1 0 * g₂.val 0 0 + g₁.val 1 1 * g₂.val 1 0 := by
    simp [c, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have ha_eq : (g₁ * g₂).val 0 0 = g₁.val 0 0 * g₂.val 0 0 + g₁.val 0 1 * g₂.val 1 0 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hd_eq : (g₁ * g₂).val 1 1 = g₁.val 1 0 * g₂.val 0 1 + g₁.val 1 1 * g₂.val 1 1 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hα : (g₁.val 1 0 * g₂.val 1 0)⁻¹ * c ≠ 0 :=
    mul_ne_zero (inv_ne_zero (mul_ne_zero hc₁ hc₂)) hc0
  have hχ : quadCharComplex p (g₁.val 1 0 * g₂.val 1 0) *
      quadCharComplex p ((g₁.val 1 0 * g₂.val 1 0)⁻¹ * c) = quadCharComplex p c := by
    rw [← map_mul, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hc₁ hc₂), one_mul]
  rw [weilOp_mul_ne_ne_rhs hc₁ hc₂]
  have hc0' : (g₁ * g₂).val 1 0 ≠ 0 := hc0
  simp only [weilOp, LinearMap.coe_mk, AddHom.coe_mk, hc0', ↓reduceIte]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [sum_weilAddChar_quad hp hα]
  have hexp : (g₁.val 1 0)⁻¹ * g₁.val 0 0 * x ^ 2 + (g₂.val 1 0)⁻¹ * g₂.val 1 1 * y ^ 2 +
      -((-2 * ((g₁.val 1 0)⁻¹ * x + (g₂.val 1 0)⁻¹ * y)) ^ 2) /
        (4 * ((g₁.val 1 0 * g₂.val 1 0)⁻¹ * c)) =
      c⁻¹ * ((g₁ * g₂).val 0 0 * x ^ 2 - 2 * x * y + (g₁ * g₂).val 1 1 * y ^ 2) := by
    rw [ha_eq, hd_eq]; field_simp [hc₁, hc₂, hc0, h4ne]
    linear_combination (4 * g₂.val 1 0 ^ 2 * x ^ 2) * hd₁ +
      (4 * g₁.val 1 0 ^ 2 * y ^ 2) * hd₂ +
      (4 * g₂.val 1 0 * g₁.val 0 0 * x ^ 2 + 4 * g₁.val 1 0 * g₂.val 1 1 * y ^ 2) * hc_eq
  calc _ = (quadCharComplex p c / weilGaussSum p) *
        weilAddChar p (c⁻¹ * ((g₁ * g₂).val 0 0 * x ^ 2 - 2 * x * y +
          (g₁ * g₂).val 1 1 * y ^ 2)) * f y := by ring
    _ = _ := by
        rw [← hexp, AddChar.map_add_eq_mul, ← hχ]; field_simp [hGne]

private noncomputable def weilRep (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    Representation ℂ (SL2ZMod p) (ZMod p → ℂ) where
  toFun := weilOp p
  map_one' := LinearMap.ext fun f => funext fun x => by
    simp [weilOp, map_one, AddChar.map_zero_eq_one]
  map_mul' g₁ g₂ := LinearMap.ext fun f => funext fun x => by
    by_cases hc₁ : g₁.val 1 0 = 0 <;> by_cases hc₂ : g₂.val 1 0 = 0
    · exact weilOp_mul_zero_zero hc₁ hc₂ f x
    · exact weilOp_mul_zero_ne hc₁ hc₂ f x
    · exact weilOp_mul_ne_zero hc₁ hc₂ f x
    · by_cases hc0 : (g₁ * g₂).val 1 0 = 0
      · exact weilOp_mul_ne_ne_zero hp hc₁ hc₂ hc0 f x
      · exact weilOp_mul_ne_ne_ne hp hc₁ hc₂ hc0 f x

private def oddFunSubmodule (p : ℕ) : Submodule ℂ (ZMod p → ℂ) where
  carrier := {f | ∀ x, f (-x) = -f x}
  add_mem' {f g} hf hg x := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at hf hg ⊢; rw [hf, hg, neg_add]
  zero_mem' _ := by simp
  smul_mem' r {f} hf x := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hf ⊢; rw [hf]; ring

private noncomputable def oddWeilSubrep (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    Subrepresentation (weilRep p hp) where
  toSubmodule := oddFunSubmodule p
  apply_mem_toSubmodule g f hf x := by
    have hodd : ∀ y, f (-y) = -f y := hf
    change weilOp p g f (-x) = -weilOp p g f x
    by_cases hc : g.val 1 0 = 0
    · simp only [weilOp, LinearMap.coe_mk, AddHom.coe_mk, hc, ↓reduceIte, neg_sq, mul_neg, hodd]
    · simp only [weilOp, LinearMap.coe_mk, AddHom.coe_mk, hc, ↓reduceIte]
      rw [← mul_neg, ← Finset.sum_neg_distrib]
      congr 1; refine (Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun y => ?_).symm
      simp only [Equiv.neg_apply, neg_sq, mul_neg, neg_mul, sub_neg_eq_add, hodd]
      rw [show g.val 0 0 * x ^ 2 + -(2 * x * y) + g.val 1 1 * y ^ 2 =
        g.val 0 0 * x ^ 2 - 2 * x * y + g.val 1 1 * y ^ 2 by ring]

private def oddFunEquiv (p : ℕ) [hp : Fact p.Prime] (h2 : p ≠ 2) :
    oddFunSubmodule p ≃ₗ[ℂ] (Fin ((p - 1) / 2) → ℂ) :=
  have hpodd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left h2
  { toFun f i := f.val ((i.val + 1 : ℕ) : ZMod p)
    invFun v := ⟨fun x =>
      if hx0 : x.val = 0 then 0
      else if hx : x.val ≤ (p - 1) / 2 then v ⟨x.val - 1, by omega⟩
      else -v ⟨p - x.val - 1, by have := ZMod.val_lt x; omega⟩, fun x => by
        by_cases hx : x = 0
        · subst hx; simp
        · have : NeZero x := ⟨hx⟩
          have hx0 : x.val ≠ 0 := (ZMod.val_eq_zero x).not.mpr hx
          have hnx0 : (-x).val ≠ 0 := (ZMod.val_eq_zero (-x)).not.mpr (neg_ne_zero.mpr hx)
          have hval : (-x).val = p - x.val := ZMod.val_neg_of_ne_zero x
          have hlt : x.val < p := ZMod.val_lt x
          by_cases hle : x.val ≤ (p - 1) / 2
          · have hnle : ¬(-x).val ≤ (p - 1) / 2 := by omega
            simp only [hx0, hnx0, hle, hnle, ↓reduceDIte]
            exact congrArg (fun i => -v i) (Fin.ext (by dsimp only; omega))
          · have hnle : (-x).val ≤ (p - 1) / 2 := by omega
            simp only [hx0, hnx0, hle, hnle, ↓reduceDIte, neg_neg]
            exact congrArg v (Fin.ext (by dsimp only; omega))⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    left_inv f := Subtype.ext <| funext fun x => by
      have hlt : x.val < p := ZMod.val_lt x
      by_cases hx0 : x.val = 0
      · have hx : x = 0 := (ZMod.val_eq_zero x).mp hx0
        have hf0 : f.val 0 = 0 := by
          have h := f.prop 0; rw [neg_zero] at h
          exact (mul_eq_zero.mp (show (2 : ℂ) * f.val 0 = 0 by linear_combination h)).resolve_left
            two_ne_zero
        simp [hx, hf0]
      · by_cases hle : x.val ≤ (p - 1) / 2
        · simp only [hx0, hle, ↓reduceDIte]
          have hcast : ((x.val - 1 + 1 : ℕ) : ZMod p) = x := by
            rw [Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val]
          rw [hcast]
        · simp only [hx0, hle, ↓reduceDIte]
          have : NeZero x := ⟨(ZMod.val_eq_zero x).not.mp hx0⟩
          have hcast : ((p - x.val - 1 + 1 : ℕ) : ZMod p) = -x := by
            rw [Nat.sub_add_cancel (by omega), ← ZMod.val_neg_of_ne_zero x, ZMod.natCast_zmod_val]
          rw [hcast, f.prop, neg_neg]
    right_inv v := funext fun i => by
      have hval : (((i.val + 1 : ℕ) : ZMod p)).val = i.val + 1 :=
        ZMod.val_natCast_of_lt (by omega)
      have h0 : (((i.val + 1 : ℕ) : ZMod p)).val ≠ 0 := by omega
      have hle : (((i.val + 1 : ℕ) : ZMod p)).val ≤ (p - 1) / 2 := by omega
      simp only [h0, hle, ↓reduceDIte]
      congr 1; ext; dsimp only; rw [hval]; omega }

private lemma quadCharComplex_neg_one_one_mod_four {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    quadCharComplex p (-1) = 1 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  simp [quadCharComplex, quadraticChar_neg_one hchar, ZMod.card, ZMod.χ₄_nat_one_mod_four hp4]

private def oddDeltaFun (p : ℕ) : oddFunSubmodule p :=
  ⟨fun x => (if x = 1 then 1 else 0) - (if x = -1 then 1 else 0),
    fun x => by simp [neg_eq_iff_eq_neg]⟩

private lemma oddWeilSubrep_lowerLeft_eq_zero {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1)
    {g : SL2ZMod p} (hfix2 : weilOp p g (oddDeltaFun p).val 2 = (oddDeltaFun p).val 2) :
    g.val 1 0 = 0 := by
  have h2p : p ≠ 2 := by omega
  have hp5 : 5 ≤ p := by have := hp.out.two_le; omega
  have h2ne : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)
  by_contra hc
  have h2v : weilOp p g (oddDeltaFun p).val 2 = 0 := by
    rw [hfix2]
    have h21 : (2 : ZMod p) ≠ 1 := fun h => one_ne_zero (show (1 : ZMod p) = 0 by
      linear_combination h)
    have h2n1 : (2 : ZMod p) ≠ -1 := fun h => by
      have h30 : (3 : ZMod p) = 0 := by linear_combination h
      have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h30)
      exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)
    simp [oddDeltaFun, h21, h2n1]
  simp only [weilOp, LinearMap.coe_mk, AddHom.coe_mk, hc, ↓reduceIte, oddDeltaFun, mul_sub,
    mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ] at h2v
  rw [← mul_sub] at h2v
  have hχc : quadCharComplex p (g.val 1 0) ≠ 0 := fun h => by
    have := quadCharComplex_sq p hc; rw [h, zero_mul] at this; exact zero_ne_one this
  have hdiff :
      weilAddChar p ((g.val 1 0)⁻¹ * (g.val 0 0 * 2 ^ 2 - 2 * 2 + g.val 1 1 * 1 ^ 2)) =
      weilAddChar p
        ((g.val 1 0)⁻¹ * (g.val 0 0 * 2 ^ 2 - 2 * 2 * (-1) + g.val 1 1 * (-1) ^ 2)) :=
    sub_eq_zero.mp ((mul_eq_zero.mp h2v).resolve_left
      (div_ne_zero hχc (weilGaussSum_ne_zero h2p)))
  have h8 : weilAddChar p ((g.val 1 0)⁻¹ * 8) = 1 := by
    have hsub := congrArg (· * weilAddChar p (-((g.val 1 0)⁻¹ *
      (g.val 0 0 * 2 ^ 2 - 2 * 2 + g.val 1 1 * 1 ^ 2)))) hdiff.symm
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, add_neg_cancel,
      AddChar.map_zero_eq_one] at hsub
    convert hsub using 2; ring
  have h8z : (g.val 1 0)⁻¹ * (8 : ZMod p) = 0 :=
    ((weilAddChar_isPrimitive p).zmod_char_eq_one_iff p _).mp h8
  have h8ne : (8 : ZMod p) ≠ 0 := by
    rw [show (8 : ZMod p) = 2 * 2 * 2 by ring]; exact mul_ne_zero (mul_ne_zero h2ne h2ne) h2ne
  exact absurd ((mul_eq_zero.mp h8z).resolve_right h8ne) (inv_ne_zero hc)

private lemma oddWeilSubrep_injective {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    Function.Injective (oddWeilSubrep p (by omega)).toRepresentation := by
  have h2p : p ≠ 2 := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)
  have hχneg : quadCharComplex p (-1) = 1 := quadCharComplex_neg_one_one_mod_four hp4
  have h1ne : (1 : ZMod p) ≠ -1 := fun h => h2ne (show (2 : ZMod p) = 0 by linear_combination h)
  have hδ1 : (oddDeltaFun p).val 1 = 1 := by simp [oddDeltaFun, h1ne]
  refine (injective_iff_map_eq_one _).mpr fun g hg => ?_
  have hfix : ∀ x : ZMod p, weilOp p g (oddDeltaFun p).val x = (oddDeltaFun p).val x := fun x =>
    congrArg (fun φ : oddFunSubmodule p →ₗ[ℂ] oddFunSubmodule p => (φ (oddDeltaFun p)).val x) hg
  have hc0 : g.val 1 0 = 0 := oddWeilSubrep_lowerLeft_eq_zero hp4 (hfix 2)
  obtain ⟨hd, ha0, _⟩ := sl2_upper_diag_ne_zero hc0
  have ha_pm : g.val 0 0 = 1 ∨ g.val 0 0 = -1 := by
    have hval := hfix (g.val 0 0)⁻¹
    simp only [weilOp, LinearMap.coe_mk, AddHom.coe_mk, hc0, ↓reduceIte,
      mul_inv_cancel₀ ha0, hδ1, mul_one] at hval
    have hne : (oddDeltaFun p).val (g.val 0 0)⁻¹ ≠ 0 := by
      rw [← hval]
      have hχa : quadCharComplex p (g.val 0 0) ≠ 0 := fun h => by
        have := quadCharComplex_sq p ha0; rw [h, zero_mul] at this; exact zero_ne_one this
      exact mul_ne_zero hχa (weilAddChar_ne_zero p _)
    by_cases h1 : (g.val 0 0)⁻¹ = 1
    · left; exact inv_eq_one.mp h1
    · by_cases hm1 : (g.val 0 0)⁻¹ = -1
      · right; exact (inv_eq_iff_eq_inv.mp hm1).trans inv_neg_one
      · exact absurd (by simp [oddDeltaFun, h1, hm1]) hne
  have ha1 : g.val 0 0 = 1 := ha_pm.resolve_right fun ham1 => by
    have hval := hfix 1
    simp only [weilOp, LinearMap.coe_mk, AddHom.coe_mk, hc0, ↓reduceIte, ham1, hχneg, one_mul,
      mul_one, one_pow, neg_one_mul, oddDeltaFun, h1ne, ↓reduceIte, h1ne.symm, zero_sub] at hval
    have hψm1 : weilAddChar p (-g.val 0 1) = -1 := by linear_combination -hval
    have hpow := congrArg (· ^ p) hψm1
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one,
      Odd.neg_one_pow (Nat.odd_iff.mpr (hp.out.eq_two_or_odd.resolve_left h2p))] at hpow
    norm_num at hpow
  have hd1 : g.val 1 1 = 1 := by rw [ha1, one_mul] at hd; exact hd
  have hb0 : g.val 0 1 = 0 := by
    have hval := hfix 1
    simp only [weilOp, LinearMap.coe_mk, AddHom.coe_mk, hc0, ↓reduceIte, ha1, map_one, one_mul,
      mul_one, one_pow, hδ1] at hval
    exact ((weilAddChar_isPrimitive p).zmod_char_eq_one_iff p _).mp hval
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [ha1, hb0, hc0, hd1]

/-- For every prime `p ≡ 1 (mod 4)`, the odd Weil half-representation gives a faithful
`((p - 1) / 2)`-dimensional complex representation of `SL₂(𝔽_p)` with `ρ (-1) = -id`. -/
theorem exists_weilOdd_faithful_rep (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    ∃ ρ : Representation ℂ (SL2ZMod p) (Fin ((p - 1) / 2) → ℂ),
      Function.Injective ρ ∧ ∀ v, ρ (-1) v = -v := by
  have h2 : p ≠ 2 := by omega
  have hχneg : quadCharComplex p (-1) = 1 := quadCharComplex_neg_one_one_mod_four hp4
  let eW := oddFunEquiv p h2
  let ρW := (oddWeilSubrep p h2).toRepresentation
  refine ⟨transportRep ρW eW, transportRep_injective eW (oddWeilSubrep_injective hp4), fun v => ?_⟩
  have hneg : ρW (-1) (eW.symm v) = -(eW.symm v) := Subtype.ext <| funext fun x => by
    change weilOp p (-1) (eW.symm v).val x = -(eW.symm v).val x
    have hc : (-1 : SL2ZMod p).val 1 0 = 0 := by simp
    have ha : (-1 : SL2ZMod p).val 0 0 = -1 := by simp
    have hb : (-1 : SL2ZMod p).val 0 1 = 0 := by simp
    simp only [weilOp, LinearMap.coe_mk, AddHom.coe_mk, hc, ha, hb, ↓reduceIte, hχneg, one_mul,
      mul_zero, zero_mul, AddChar.map_zero_eq_one, neg_one_mul]
    exact (eW.symm v).prop x
  change eW (ρW (-1) (eW.symm v)) = -v
  rw [hneg, map_neg, LinearEquiv.apply_symm_apply]

end Cslib.GroupTheory
