/-
Copyright (c) 2027 Nick Sullivan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick Sullivan
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import CslibFrontier.Foundations.NumberTheory.KloostermanSalieAndCarlitzUchiyama.CarlitzFrobenius
import CslibFrontier.Foundations.NumberTheory.StepanovCharacterSum
import CslibFrontier.Foundations.NumberTheory.WeilHyperelliptic.PolyCharEuler
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Weil Bound for Quadratic Character Sums and Hyperelliptic Curves

This module proves unconditionally the classical Weil character-sum bound
(Weil 1948; Bombieri 1973; [LidlNiederreiter1997], Ch. 5, §4, order-2 squarefree
specialization) for arbitrary squarefree polynomials `f : F[X]` (`1 ≤ f.natDegree`, monic or
non-monic) over any finite field `F` of odd characteristic (`ringChar F ≠ 2`):

  `|∑ x : F, (quadraticChar F (f.eval x) : ℝ)| ≤ (f.natDegree - 1) * √|F|`

together with the affine hyperelliptic curve point-count bound over any finite field `F`:

  `|#{(x, y) ∈ F × F : y² = f(x)} - |F|| ≤ (f.natDegree - 1) * √|F|`.

In characteristic 2, `frobenius F 2` (`y ↦ y ^ 2`) is bijective on any finite field `F`, so
`y² = f(x)` has exactly `|F|` affine solutions and trivially satisfies the bound with zero
error; smooth characteristic-2 Artin–Schreier curves `y² + h(x) y = f(x)` remain outside scope.

## Scope relative to the general multiplicative Weil bound

The general Weil bound for polynomial-argument multiplicative character sums
([LidlNiederreiter1997], Ch. 5, §4) holds for any nontrivial multiplicative character `χ` of
order `m` and any polynomial `f ∈ F[X]` that is not a constant multiple of an `m`-th power
`c * g ^ m`, with bound `(d - 1) * √|F|` where `d` is the number of distinct roots of `f` in an
algebraic closure of `F`. This module specializes to the order-2 quadratic character (`m = 2`)
and the strictly stronger hypothesis `Squarefree f` (for which `d = f.natDegree`; non-squarefree
non-square polynomials such as `X ^ 2 * (X - 1)`, characters of order `m > 2`, and smooth
characteristic-2 Artin–Schreier curves remain outside scope).

## Proof overview

1. The resultant polynomial character `polyChar`, its evaluation on minimal polynomials
   (`polyChar_minpoly_pow_eq_quadraticChar_field`), and vanishing of degree-`n` sums for
   `n ≥ deg f` (`PolyCharEuler`).
2. The shared combinatorial Carlitz–Frobenius Newton recurrence `monicDegSum_mul_recurrence`
   (`CarlitzFrobenius`), fed into `Cslib.NumberTheory.exists_frobenius_roots_of_finite_L_poly`
   (`PoleBlowupAndNewton`) to obtain `f.natDegree - 1` complex Frobenius eigenvalues whose power
   sums equal the extension character sums.
3. Splitting `f` over `f.SplittingField` to embed into every extension `GaloisField p (m * (k * t))`
   and applying `Cslib.ForMathlib.FiniteField.abs_sum_quadraticChar_prod_sub_le`
   (`StepanovCharacterSum`) uniformly for odd and even degrees.
4. Pole-blowup eigenvalue amplification (`Cslib.NumberTheory.pole_blowup_norm_le`), proving every
   eigenvalue satisfies `‖ω j‖ ≤ √|F|`.

## Main results

* `Cslib.NumberTheory.WeilHyperelliptic.weil_quadratic_char_sum_bound`: sharp Weil bound for
  arbitrary squarefree polynomials `f : F[X]` (`1 ≤ f.natDegree`) over any finite field `F` with
  `ringChar F ≠ 2`.
* `Cslib.NumberTheory.WeilHyperelliptic.weil_hyperelliptic_point_count_bound`: sharp Weil bound
  `|#{(x, y) : y² = f(x)} - |F|| ≤ (f.natDegree - 1) * √|F|` over any finite field `F`
  (trivial in characteristic 2 via bijection of `frobenius F 2`; smooth characteristic-2
  Artin–Schreier curves `y² + h(x) y = f(x)` remain out of scope).

## References

* [R. Lidl, H. Niederreiter, *Finite Fields*][LidlNiederreiter1997], Ch. 5, §4 (Character Sums
  with Polynomial Arguments).
-/

public section

namespace Cslib.NumberTheory.WeilHyperelliptic

open Polynomial BigOperators Finset Cslib.NumberTheory

private lemma quadraticChar_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Fintype F₁] [DecidableEq F₁]
    [Field F₂] [Fintype F₂] [DecidableEq F₂] (e : F₁ ≃+* F₂) (a : F₁) :
    quadraticChar F₂ (e a) = quadraticChar F₁ a := by
  by_cases ha : a = 0
  · simp [ha]
  · have hea : e a ≠ 0 := (map_ne_zero_iff e e.injective).mpr ha
    have hsq : quadraticChar F₂ (e a) = 1 ↔ quadraticChar F₁ a = 1 := by
      rw [quadraticChar_one_iff_isSquare hea, quadraticChar_one_iff_isSquare ha]
      exact ⟨fun ⟨r, hr⟩ => ⟨e.symm r, by apply e.injective; simpa [map_mul] using hr⟩,
        fun ⟨r, hr⟩ => ⟨e r, by simpa [map_mul] using congrArg e hr⟩⟩
    rcases quadraticChar_dichotomy ha with h1 | h1 <;>
    rcases quadraticChar_dichotomy hea with h2 | h2 <;> simp_all

private noncomputable def extEmbField (p m r : ℕ) [Fact p.Prime] (hm : 1 ≤ m) (hr : 1 ≤ r) :
    GaloisField p m →+* GaloisField p (m * r) :=
  letI : Fintype (GaloisField p m) := Fintype.ofFinite _
  letI : Fintype (GaloisField p (m * r)) := Fintype.ofFinite _
  have hsub := (galoisField_ext_embed_props (p := p) hm hr).2
  let φ : GaloisField p m → GaloisField p (m * r) := fun c => (Set.mem_range.mp (hsub c)).choose
  have hspec (c : GaloisField p m) :
      (galoisFieldLift p m r).toRingHom (φ c) =
        algebraMap (GaloisField p m) (AlgebraicClosure (GaloisField p m)) c :=
    (Set.mem_range.mp (hsub c)).choose_spec
  { toFun := φ
    map_one' := (galoisFieldLift p m r).toRingHom.injective (by rw [hspec, map_one, map_one])
    map_mul' := fun a b => (galoisFieldLift p m r).toRingHom.injective (by
      rw [hspec, map_mul, map_mul, hspec, hspec])
    map_zero' := (galoisFieldLift p m r).toRingHom.injective (by rw [hspec, map_zero, map_zero])
    map_add' := fun a b => (galoisFieldLift p m r).toRingHom.injective (by
      rw [hspec, map_add, map_add, hspec, hspec]) }

private lemma galoisFieldLift_extEmbField {p m r : ℕ} [Fact p.Prime] (hm : 1 ≤ m) (hr : 1 ≤ r)
    (c : GaloisField p m) :
    galoisFieldLift p m r (extEmbField p m r hm hr c) =
      algebraMap (GaloisField p m) (AlgebraicClosure (GaloisField p m)) c :=
  letI : Fintype (GaloisField p m) := Fintype.ofFinite _
  letI : Fintype (GaloisField p (m * r)) := Fintype.ofFinite _
  (Set.mem_range.mp ((galoisField_ext_embed_props (p := p) hm hr).2 c)).choose_spec

private noncomputable def charSumExtField (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m)
    (f : (GaloisField p m)[X]) (r : ℕ) : ℂ :=
  if hr : r = 0 then 0
  else
    letI : Fintype (GaloisField p (m * r)) := Fintype.ofFinite _
    letI : DecidableEq (GaloisField p (m * r)) := Classical.decEq _
    ∑ x : GaloisField p (m * r),
      (quadraticChar (GaloisField p (m * r))
        ((f.map (extEmbField p m r hm (Nat.pos_of_ne_zero hr))).eval x) : ℂ)

private lemma finrank_extEmbField {p m r : ℕ} [Fact p.Prime] (hm : 1 ≤ m) (hr : 1 ≤ r) :
    let _ : Algebra (GaloisField p m) (GaloisField p (m * r)) :=
      (extEmbField p m r hm hr).toAlgebra
    Module.finrank (GaloisField p m) (GaloisField p (m * r)) = r := by
  let _ : Fintype (GaloisField p m) := Fintype.ofFinite _
  let _ : Fintype (GaloisField p (m * r)) := Fintype.ofFinite _
  let _ : Algebra (GaloisField p m) (GaloisField p (m * r)) :=
    (extEmbField p m r hm hr).toAlgebra
  have h1 := Module.natCard_eq_pow_finrank (K := GaloisField p m) (V := GaloisField p (m * r))
  have h2 : Nat.card (GaloisField p (m * r)) = (Nat.card (GaloisField p m)) ^ r := by
    simpa only [Nat.card_eq_fintype_card] using (galoisField_ext_embed_props (p := p) hm hr).1
  exact Nat.pow_right_injective
    (Nat.card_eq_fintype_card (α := GaloisField p m) ▸ Fintype.one_lt_card) (h1.symm.trans h2)

private lemma ringChar_galoisField_ne_two {p m : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ringChar (GaloisField p m) ≠ 2 := by
  have : CharP (GaloisField p m) p := inferInstance
  rwa [ringChar.eq (GaloisField p m) p]

private lemma norm_le_of_mul_power_sum_bound {D k : ℕ} (hk : 1 ≤ k) {ω : Fin D → ℂ} {R C : ℝ}
    (hR : 0 < R)
    (hbound : ∀ m : ℕ, 1 ≤ m → ‖∑ j : Fin D, ω j ^ (k * m)‖ ≤ C * R ^ (k * m)) :
    ∀ j : Fin D, ‖ω j‖ ≤ R := by
  have hk_pow : ∀ j : Fin D, ‖ω j ^ k‖ ≤ R ^ k :=
    pole_blowup_norm_le (fun j => ω j ^ k) (pow_pos hR k) (m₀ := 1) fun m hm => by
      simpa only [← pow_mul] using hbound m hm
  intro j
  have hle : ‖ω j‖ ^ k ≤ R ^ k := by simpa only [norm_pow] using hk_pow j
  by_contra hgt
  push Not at hgt
  exact not_lt_of_ge hle (pow_lt_pow_left₀ hgt hR.le (by omega))

private lemma real_sqrt_pow_nat (Q r : ℕ) :
    Real.sqrt ((Q ^ r : ℕ) : ℝ) = Real.sqrt (Q : ℝ) ^ r := by
  rw [Nat.cast_pow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg Q), mul_comm, Real.rpow_mul (Nat.cast_nonneg Q),
    Real.rpow_natCast]

private lemma norm_charSumExtField_eq {p m r : ℕ} [Fact p.Prime] (hm : 1 ≤ m) (hr : 1 ≤ r)
    (f : (GaloisField p m)[X]) :
    letI : Fintype (GaloisField p (m * r)) := Fintype.ofFinite _
    letI : DecidableEq (GaloisField p (m * r)) := Classical.decEq _
    ‖charSumExtField p m hm f r‖ =
      |∑ x : GaloisField p (m * r),
        (quadraticChar (GaloisField p (m * r))
          ((f.map (extEmbField p m r hm hr)).eval x) : ℝ)| := by
  classical
  unfold charSumExtField
  rw [dite_eq_right (by omega : r ≠ 0)]
  let : Fintype (GaloisField p (m * r)) := Fintype.ofFinite _
  have heq_c : ∑ x : GaloisField p (m * r),
        (quadraticChar (GaloisField p (m * r))
          ((f.map (extEmbField p m r hm hr)).eval x) : ℂ) =
      ((∑ x : GaloisField p (m * r),
        (quadraticChar (GaloisField p (m * r))
          ((f.map (extEmbField p m r hm hr)).eval x) : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [heq_c, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_charSumExtField_one_eq {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    [Fintype (GaloisField p m)] [DecidableEq (GaloisField p m)] (f : (GaloisField p m)[X]) :
    ‖charSumExtField p m hm f 1‖ =
      |∑ x : GaloisField p m, (quadraticChar (GaloisField p m) (f.eval x) : ℝ)| := by
  classical
  let : Fintype (GaloisField p (m * 1)) := Fintype.ofFinite _
  let ι₁ := extEmbField p m 1 hm le_rfl
  let e₁ : GaloisField p m ≃+* GaloisField p (m * 1) := RingEquiv.ofBijective ι₁
    ((Fintype.bijective_iff_injective_and_card ι₁).mpr
      ⟨ι₁.injective, by rw [(galoisField_ext_embed_props hm le_rfl).1, pow_one]⟩)
  rw [norm_charSumExtField_eq hm le_rfl f]
  congr 1
  exact (Fintype.sum_equiv e₁.toEquiv _ _ fun y => by
    rw [show (f.map (extEmbField p m 1 hm le_rfl)).eval (e₁.toEquiv y) = e₁ (f.eval y) from
        Polynomial.eval_map_apply ι₁ y,
      quadraticChar_ringEquiv e₁ (f.eval y)]).symm

private theorem weil_quadratic_char_sum_bound_galoisField {p m : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hm : 1 ≤ m) [Fintype (GaloisField p m)] [DecidableEq (GaloisField p m)]
    {f : (GaloisField p m)[X]} (hf : f.Monic) (hsf : Squarefree f)
    (hd : 1 ≤ f.natDegree) :
    |∑ x : GaloisField p m, (quadraticChar (GaloisField p m) (f.eval x) : ℝ)| ≤
      ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card (GaloisField p m) : ℝ) := by
  classical
  let F₀ := GaloisField p m
  set Q := Fintype.card F₀
  obtain ⟨ω, _, hS_eq⟩ := exists_frobenius_roots_of_finite_L_poly (D := f.natDegree - 1)
    (monicDegSum fun g : F₀[X] => (polyChar f g : ℂ)) (charSumExtField p m hm f)
    (by simp [polyChar_one])
    (fun n hn => by
      rw [monicDegSum]
      exact_mod_cast sum_polyChar_monic_eq_zero_of_ge_field
        (ringChar_galoisField_ne_two hp) hf hsf hd (by omega))
    (fun n _ => monicDegSum_mul_recurrence hm (fun g => (polyChar f g : ℂ))
      (fun _ _ h₁ h₂ => by exact_mod_cast polyChar_mul h₁.ne_zero h₂.ne_zero)
      (charSumExtField p m hm f) (fun r hr1 instF => by
        unfold charSumExtField
        rw [dite_eq_right (by omega : r ≠ 0),
          Subsingleton.elim instF (Fintype.ofFinite (GaloisField p (m * r)))]
        let : Algebra F₀ (GaloisField p (m * r)) := (extEmbField p m r hm hr1).toAlgebra
        let σ_r : GaloisField p (m * r) →ₐ[F₀] AlgebraicClosure F₀ :=
          { (galoisFieldLift p m r).toRingHom with commutes' := galoisFieldLift_extEmbField hm hr1 }
        refine Finset.sum_congr rfl fun x _ => ?_
        have hpc := polyChar_minpoly_pow_eq_quadraticChar_field f x
        rw [finrank_extEmbField hm hr1, Polynomial.aeval_def] at hpc
        rw [show minpoly F₀ (galoisFieldLift p m r x) = minpoly F₀ x from
            minpoly.algHom_eq σ_r σ_r.injective x, Polynomial.eval_map, ← Int.cast_pow]
        exact congrArg Int.cast (by convert hpc.symm)) n)
  have := Polynomial.IsSplittingField.finiteDimensional f.SplittingField f
  set k := Module.finrank F₀ f.SplittingField
  have hω_le : ∀ j : Fin (f.natDegree - 1), ‖ω j‖ ≤ Real.sqrt (Q : ℝ) :=
    norm_le_of_mul_power_sum_bound (k := k) (R := Real.sqrt (Q : ℝ))
      (C := 16 * (f.natDegree : ℝ)) Module.finrank_pos
      (Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos (α := F₀))) fun t ht => by
      have hkt : 1 ≤ k * t := Nat.mul_pos Module.finrank_pos ht
      let E := GaloisField p (m * (k * t))
      let : Fintype E := Fintype.ofFinite _
      let : Algebra F₀ E := (extEmbField p m (k * t) hm hkt).toAlgebra
      obtain ⟨j⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := F₀) (K := f.SplittingField)
        (L := E) ((finrank_extEmbField (p := p) hm hkt).symm ▸ dvd_mul_right k t)
      rw [← norm_neg, ← hS_eq (k * t) hkt, norm_charSumExtField_eq hm hkt f]
      set f_t := f.map (extEmbField p m (k * t) hm hkt)
      have hf_t_splits : f_t.Splits :=
        (show f_t = (f.map (algebraMap F₀ f.SplittingField)).map j.toRingHom from
          (congrArg (f.map ·) (RingHom.ext fun c => (j.commutes c).symm)).trans
            (Polynomial.map_map ..).symm) ▸ (Polynomial.SplittingField.splits f).map j.toRingHom
      have hf_t_nd : f_t.roots.Nodup :=
        Polynomial.nodup_roots (PerfectField.separable_iff_squarefree.mpr hsf).map
      have hU_card : f_t.roots.toFinset.card = f.natDegree :=
        (Multiset.toFinset_card_of_nodup hf_t_nd).trans
          (hf_t_splits.natDegree_eq_card_roots.symm.trans (hf.natDegree_map _))
      have heval (x : E) : f_t.eval x = ∏ y ∈ f_t.roots.toFinset, (x - y) := by
        rw [← Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (p := f_t) (hf.map _)
          hf_t_splits.natDegree_eq_card_roots.symm]
        simp [Finset.prod_eq_multiset_prod, hf_t_nd.dedup, Polynomial.eval_multiset_prod,
          Multiset.map_map]
      rw [← hU_card, ← real_sqrt_pow_nat, ← (galoisField_ext_embed_props hm hkt).1]
      simpa only [heval] using Cslib.ForMathlib.FiniteField.abs_sum_quadraticChar_prod_sub_le
        (ringChar_galoisField_ne_two (m := m * (k * t)) hp)
        (Finset.card_pos.mp (hU_card.symm ▸ hd))
  rw [← norm_charSumExtField_one_eq hm f, hS_eq 1 le_rfl, norm_neg]
  simpa [Finset.sum_const, nsmul_eq_mul] using
    (norm_sum_le Finset.univ ω).trans (Finset.sum_le_sum fun j _ => hω_le j)

/-- **Classical Weil Quadratic Character-Sum Bound**: for every finite field `F` of odd
characteristic (`ringChar F ≠ 2`) and every squarefree polynomial `f : F[X]` (monic or non-monic)
with `1 ≤ f.natDegree`,
`|∑ x : F, (quadraticChar F (f.eval x) : ℝ)| ≤ (f.natDegree - 1) * √|F|`.

This formalizes the order-2 quadratic character specialization of the Weil character-sum bound
for polynomial arguments ([LidlNiederreiter1997], Ch. 5, §4) under the strictly stronger
hypothesis `Squarefree f` (for which the number `d` of distinct roots of `f` in an algebraic
closure equals `f.natDegree`).
-/
theorem weil_quadratic_char_sum_bound {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {f : F[X]} (hsf : Squarefree f) (hd : 1 ≤ f.natDegree) :
    |∑ x : F, (quadraticChar F (f.eval x) : ℝ)| ≤
      ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F : ℝ) := by
  classical
  have hlc_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hsf.ne_zero
  let g : F[X] := C f.leadingCoeff⁻¹ * f
  have hg_monic : g.Monic :=
    Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc_ne)
  have hg_deg : g.natDegree = f.natDegree := Polynomial.natDegree_C_mul (inv_ne_zero hlc_ne)
  have hg_sf : Squarefree g := hsf.squarefree_of_dvd ⟨C f.leadingCoeff, by
    rw [mul_comm, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hlc_ne, map_one, one_mul]⟩
  have hsum_g : |∑ x : F, (quadraticChar F (f.eval x) : ℝ)| =
      |∑ x : F, (quadraticChar F (g.eval x) : ℝ)| := by
    rw [show ∑ x : F, (quadraticChar F (g.eval x) : ℝ) =
        (quadraticChar F f.leadingCoeff⁻¹ : ℝ) * ∑ x : F, (quadraticChar F (f.eval x) : ℝ) by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by
        simp only [g, Polynomial.eval_mul, Polynomial.eval_C, map_mul, Int.cast_mul], abs_mul,
      show |(quadraticChar F f.leadingCoeff⁻¹ : ℝ)| = 1 by
        rcases quadraticChar_dichotomy (inv_ne_zero hlc_ne) with h1 | h1 <;> simp [h1], one_mul]
  obtain ⟨m, hp, hcard⟩ := FiniteField.card F (ringChar F)
  have : Fact (ringChar F).Prime := ⟨hp⟩
  let : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  let e := GaloisField.algEquivGaloisField (p := ringChar F) m.val
    (Nat.card_eq_fintype_card.trans hcard)
  let : Fintype (GaloisField (ringChar F) m.val) := Fintype.ofFinite _
  rw [hsum_g, Fintype.sum_equiv e.toEquiv _ (fun y =>
      (quadraticChar (GaloisField (ringChar F) m.val) ((g.map e.toRingHom).eval y) : ℝ)) fun x => by
    rw [show (g.map e.toRingHom).eval (e.toEquiv x) = e.toRingEquiv (g.eval x) from
        Polynomial.eval_map_apply e.toRingHom x,
      quadraticChar_ringEquiv e.toRingEquiv (g.eval x)],
    ← show Fintype.card (GaloisField (ringChar F) m.val) = Fintype.card F by
      rw [← Nat.card_eq_fintype_card, GaloisField.card (ringChar F) m.val m.pos.ne', hcard],
    ← hg_deg, ← hg_monic.natDegree_map e.toRingHom]
  exact weil_quadratic_char_sum_bound_galoisField hF m.pos (hg_monic.map e.toRingHom)
    (PerfectField.separable_iff_squarefree.mp (PerfectField.separable_iff_squarefree.mpr hg_sf).map)
    (by rw [hg_monic.natDegree_map, hg_deg]; exact hd)

/-- **Weil Bound for Affine Hyperelliptic Curves**: for any finite field `F` and any squarefree
polynomial `f : F[X]` with `1 ≤ f.natDegree`,
`|#{(x, y) ∈ F × F : y ^ 2 = f.eval x} - |F|| ≤ (f.natDegree - 1) * √|F|`.

In characteristic 2, `frobenius F 2` (`y ↦ y ^ 2`) is bijective on finite `F`, so the solution set
has cardinality `|F|` and the left-hand side vanishes identically; smooth characteristic-2
Artin–Schreier curves `y ^ 2 + h(x) * y = f(x)` remain out of scope. -/
theorem weil_hyperelliptic_point_count_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {f : F[X]} (hsf : Squarefree f) (hd : 1 ≤ f.natDegree) :
    |(Fintype.card {p : F × F // p.2 ^ 2 = f.eval p.1} : ℝ) - (Fintype.card F : ℝ)| ≤
      ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F : ℝ) := by
  by_cases hF : ringChar F = 2
  · have : CharP F 2 := hF ▸ ringChar.charP F
    have : ExpChar F 2 := ExpChar.prime Nat.prime_two
    let eF := Equiv.ofBijective (frobenius F 2)
      (Finite.injective_iff_bijective.mp (frobenius_inj F 2))
    let e : {p : F × F // p.2 ^ 2 = f.eval p.1} ≃ F :=
      { toFun := fun p => p.val.1
        invFun := fun x => ⟨⟨x, eF.symm (f.eval x)⟩, by
          rw [← frobenius_def (R := F) (p := 2)]
          exact eF.apply_symm_apply (f.eval x)⟩
        left_inv := fun ⟨⟨x, y⟩, h⟩ => Subtype.ext (Prod.ext rfl (eF.injective (by
          rw [eF.apply_symm_apply]
          change f.eval x = frobenius F 2 y
          rw [frobenius_def, h])))
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, sub_self, abs_zero]
    positivity
  · have hcnt_int : (Fintype.card {p : F × F // p.2 ^ 2 = f.eval p.1} : ℤ) =
        ∑ x : F, quadraticChar F (f.eval x) + (Fintype.card F : ℤ) := by
      rw [Fintype.card_subtype]
      exact quadraticChar_card_sqrts_comp hF f.eval
    have hcnt : (Fintype.card {p : F × F // p.2 ^ 2 = f.eval p.1} : ℝ) =
        ∑ x : F, (quadraticChar F (f.eval x) : ℝ) + (Fintype.card F : ℝ) := by
      exact_mod_cast hcnt_int
    rw [show (Fintype.card {p : F × F // p.2 ^ 2 = f.eval p.1} : ℝ) - (Fintype.card F : ℝ) =
        ∑ x : F, (quadraticChar F (f.eval x) : ℝ) by linarith]
    exact weil_quadratic_char_sum_bound hF hsf hd

/-! ### Non-vacuity and boundary witnesses -/

section NonVacuity

private example :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    |∑ x : ZMod 5, (quadraticChar (ZMod 5) ((X ^ 3 + 1 : (ZMod 5)[X]).eval x) : ℝ)| ≤
      2 * Real.sqrt 5 ∧
    |(Fintype.card {p : ZMod 5 × ZMod 5 //
        p.2 ^ 2 = (X ^ 3 + 1 : (ZMod 5)[X]).eval p.1} : ℝ) - 5| ≤ 2 * Real.sqrt 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5 : (5 : (ZMod 5)[X]) = 0 := by
    rw [show (5 : (ZMod 5)[X]) = C (5 : ZMod 5) from (map_ofNat C 5).symm,
      show (5 : ZMod 5) = 0 from ZMod.natCast_self 5, map_zero]
  have hsf : Squarefree (X ^ 3 + 1 : (ZMod 5)[X]) := Polynomial.Separable.squarefree
    ⟨1, 3 * X, by
      rw [show derivative (X ^ 3 + 1 : (ZMod 5)[X]) = 3 * X ^ 2 by simp [derivative_pow, map_ofNat]]
      calc 1 * (X ^ 3 + 1) + 3 * X * (3 * X ^ 2) = 1 + 2 * (5 : (ZMod 5)[X]) * X ^ 3 := by ring
        _ = 1 := by rw [h5]; ring⟩
  have hF : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hdeg : (X ^ 3 + 1 : (ZMod 5)[X]).natDegree = 3 := by compute_degree!
  have h1 := weil_quadratic_char_sum_bound hF hsf (by omega)
  have h2 := weil_hyperelliptic_point_count_bound hsf (by omega)
  rw [hdeg, ZMod.card] at h1 h2
  exact ⟨by simpa using h1, by simpa using h2⟩

private example :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    |∑ x : ZMod 7,
        (quadraticChar (ZMod 7) ((2 * X ^ 3 + 2 * X + 2 : (ZMod 7)[X]).eval x) : ℝ)| ≤
      2 * Real.sqrt 7 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h7 : (7 : (ZMod 7)[X]) = 0 := by
    rw [show (7 : (ZMod 7)[X]) = C (7 : ZMod 7) from (map_ofNat C 7).symm,
      show (7 : ZMod 7) = 0 from ZMod.natCast_self 7, map_zero]
  have hsf : Squarefree (2 * X ^ 3 + 2 * X + 2 : (ZMod 7)[X]) := Polynomial.Separable.squarefree
    ⟨4 * X + 1, X ^ 2 + 2 * X + 3, by
      have hd : derivative (2 * X ^ 3 + 2 * X + 2 : (ZMod 7)[X]) = 6 * X ^ 2 + 2 := by
        simp [derivative_pow, map_ofNat]
        ring
      rw [hd]
      calc (4 * X + 1) * (2 * X ^ 3 + 2 * X + 2) + (X ^ 2 + 2 * X + 3) * (6 * X ^ 2 + 2)
          = (7 : (ZMod 7)[X]) * (2 * X ^ 4 + 2 * X ^ 3 + 4 * X ^ 2 + 2 * X + 1) + 1 := by ring
        _ = 1 := by rw [h7]; ring⟩
  have hF : ringChar (ZMod 7) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hdeg : (2 * X ^ 3 + 2 * X + 2 : (ZMod 7)[X]).natDegree = 3 := by
    compute_degree!
    exact Ring.two_ne_zero hF
  have h := weil_quadratic_char_sum_bound hF hsf (by omega)
  rw [hdeg, ZMod.card] at h
  simpa using h

-- Quantitatively non-vacuous genus-2 witness (`4 * √17 ≈ 16.49 < 17`).
private example :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    |∑ x : ZMod 17, (quadraticChar (ZMod 17) ((X ^ 5 - X : (ZMod 17)[X]).eval x) : ℝ)| ≤
      4 * Real.sqrt 17 ∧
    (4 : ℝ) * Real.sqrt 17 < 17 ∧
    |(Fintype.card {p : ZMod 17 × ZMod 17 //
        p.2 ^ 2 = (X ^ 5 - X : (ZMod 17)[X]).eval p.1} : ℝ) - 17| ≤ 4 * Real.sqrt 17 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have h17 : (17 : (ZMod 17)[X]) = 0 := by
    rw [show (17 : (ZMod 17)[X]) = C (17 : ZMod 17) from (map_ofNat C 17).symm,
      show (17 : ZMod 17) = 0 from ZMod.natCast_self 17, map_zero]
  have hsf : Squarefree (X ^ 5 - X : (ZMod 17)[X]) := Polynomial.Separable.squarefree
    ⟨15 * X ^ 3, 14 * X ^ 4 - 1, by
      rw [show derivative (X ^ 5 - X : (ZMod 17)[X]) = 5 * X ^ 4 - 1 by
        simp [derivative_pow, map_ofNat]]
      calc 15 * X ^ 3 * (X ^ 5 - X) + (14 * X ^ 4 - 1) * (5 * X ^ 4 - 1)
          = (17 : (ZMod 17)[X]) * (5 * X ^ 8 - 2 * X ^ 4) + 1 := by ring
        _ = 1 := by rw [h17]; ring⟩
  have hF : ringChar (ZMod 17) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hdeg : (X ^ 5 - X : (ZMod 17)[X]).natDegree = 5 := by compute_degree!
  have h1 := weil_quadratic_char_sum_bound hF hsf (by omega)
  have h2 := weil_hyperelliptic_point_count_bound hsf (by omega)
  have hlt : (4 : ℝ) * Real.sqrt 17 < 17 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num), Real.sqrt_nonneg 17]
  rw [hdeg, ZMod.card] at h1 h2
  exact ⟨by simpa using h1, hlt, by simpa using h2⟩

private example :
    letI : Fact (Nat.Prime 3) := ⟨by decide⟩
    letI : Fintype (GaloisField 3 2) := Fintype.ofFinite _
    letI : DecidableEq (GaloisField 3 2) := Classical.decEq _
    |∑ x : GaloisField 3 2,
        (quadraticChar (GaloisField 3 2)
          ((X ^ 3 + X + 1 : (GaloisField 3 2)[X]).eval x) : ℝ)| ≤
      2 * Real.sqrt (Fintype.card (GaloisField 3 2) : ℝ) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fintype (GaloisField 3 2) := Fintype.ofFinite _
  let : DecidableEq (GaloisField 3 2) := Classical.decEq _
  have h3 : (3 : GaloisField 3 2) = 0 := CharP.cast_eq_zero (GaloisField 3 2) 3
  have hsf : Squarefree (X ^ 3 + X + 1 : (GaloisField 3 2)[X]) :=
    Polynomial.Separable.squarefree ⟨0, 1, by simp [derivative_pow, h3]⟩
  have hdeg : (X ^ 3 + X + 1 : (GaloisField 3 2)[X]).natDegree = 3 := by compute_degree!
  have h := weil_quadratic_char_sum_bound
    (ringChar_galoisField_ne_two (p := 3) (m := 2) (by decide)) hsf (by omega)
  rw [hdeg] at h
  simpa using h

-- Characteristic-2 witness for `weil_hyperelliptic_point_count_bound` (`y ^ 2 = x ^ 2 + x + 1`).
private example :
    letI : Fact (Nat.Prime 2) := ⟨by decide⟩
    |(Fintype.card {p : ZMod 2 × ZMod 2 //
        p.2 ^ 2 = (X ^ 2 + X + 1 : (ZMod 2)[X]).eval p.1} : ℝ) - 2| ≤ 1 * Real.sqrt 2 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h2 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
  have hsf : Squarefree (X ^ 2 + X + 1 : (ZMod 2)[X]) :=
    Polynomial.Separable.squarefree ⟨0, 1, by simp [derivative_pow, h2]⟩
  have hdeg : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
  have h := weil_hyperelliptic_point_count_bound hsf (by omega)
  rw [hdeg, ZMod.card] at h
  simpa using h

-- Boundary counterexample: without `Squarefree`, the Weil bound fails for `X ^ 2` over `ZMod 7`.
private example :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    ((2 - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card (ZMod 7) : ℝ) <
      |∑ x : ZMod 7, (quadraticChar (ZMod 7) ((X ^ 2 : (ZMod 7)[X]).eval x) : ℝ)| := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hsum : ∑ x : ZMod 7, quadraticChar (ZMod 7) ((X ^ 2 : (ZMod 7)[X]).eval x) = 6 := by
    have hterm : ∀ x : ZMod 7,
        quadraticChar (ZMod 7) ((X ^ 2 : (ZMod 7)[X]).eval x) = if x = 0 then 0 else 1 := by
      intro x
      by_cases hx : x = 0
      · simp [hx]
      · simp only [eval_pow, eval_X, hx, ite_false]
        exact quadraticChar_sq_one' hx
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter fun x : ZMod 7 => ¬x = 0).card = 6 := by
      rw [show Finset.univ.filter (fun x : ZMod 7 => ¬x = 0) = Finset.univ.erase (0 : ZMod 7) by
        ext x; simp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    exact_mod_cast hcard
  have hsumR : ∑ x : ZMod 7, (quadraticChar (ZMod 7) ((X ^ 2 : (ZMod 7)[X]).eval x) : ℝ) = 6 := by
    exact_mod_cast hsum
  rw [hsumR, ZMod.card]
  have hlt : Real.sqrt (7 : ℝ) < 6 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  simpa using hlt

end NonVacuity

end Cslib.NumberTheory.WeilHyperelliptic
