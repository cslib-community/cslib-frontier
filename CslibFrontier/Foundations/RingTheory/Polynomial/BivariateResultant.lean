/-
Copyright (c) 2026 Mayank Rathee, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee, Erik Demaine
-/

module
-- upstream: candidate (Mathlib, bivariate resultants)

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Bivariate
import CslibFrontier.Foundations.Algebra.Polynomial.BivariateSwap
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolynomialDegree
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Bivariate resultant bounds for slice divisibility

For relatively prime bivariate polynomials, enough univariate specialization identities
constrain the degrees of the denominator. The degree argument uses a padded Sylvester
resultant and its vanishing multiplicities, as in [BenSassonCarmonIshaiKoppartySaraf2020],
Lemma 4.4 (§4.2) and Appendix D of the JACM version.
-/

public section

namespace Polynomial.Bivariate

open Finset Polynomial
open scoped Polynomial.Bivariate

variable {F : Type*} [Field F]

private lemma isCoprime_map_fractionRing_of_isRelPrime {f g : F[X][Y]} (hfg : IsRelPrime f g) :
    IsCoprime (f.map (algebraMap F[X] (FractionRing F[X])))
      (g.map (algebraMap F[X] (FractionRing F[X]))) := by
  classical
  let K := FractionRing F[X]
  let i : F[X] →+* K := algebraMap F[X] K
  set d : K[X] := EuclideanDomain.gcd (f.map i) (g.map i)
  have hd_left : d ∣ f.map i := EuclideanDomain.gcd_dvd_left _ _
  have hd_right : d ∣ g.map i := EuclideanDomain.gcd_dvd_right _ _
  have hd_unit : IsUnit d := by
    by_cases hd0 : d = 0
    · have h0 : ∀ {p : F[X][Y]}, d ∣ p.map i → p = 0 := fun hp =>
        map_injective i (IsFractionRing.injective F[X] K) <| by
          simpa only [Polynomial.map_zero] using zero_dvd_iff.1 (hd0 ▸ hp)
      exact absurd (hfg (by rw [h0 hd_left]) (by rw [h0 hd_right])) not_isUnit_zero
    · let d₁ : F[X][Y] := IsLocalization.integerNormalization (nonZeroDivisors F[X]) d
      obtain ⟨c, hc0, hc⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors F[X]) d
      have hc_ne : i c ≠ 0 :=
        ((injective_iff_map_eq_zero i).1 (IsFractionRing.injective F[X] K) c).mt
          (nonZeroDivisors.ne_zero hc0)
      have hd_dvd : d₁.primPart.map i ∣ d := ⟨C ((i c)⁻¹ * i d₁.content), by
        have hmap : C (i c) * d = C (i d₁.content) * d₁.primPart.map i := by
          have h1 : d₁.map i = C (i c) * d := by
            simpa only [Algebra.smul_def, algebraMap_apply] using hc
          rw [← h1]; conv_lhs => rw [d₁.eq_C_content_mul_primPart]
          rw [Polynomial.map_mul, Polynomial.map_C]
        calc d = C (i c)⁻¹ * (C (i c) * d) := by
              rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc_ne, C_1, one_mul]
          _ = d₁.primPart.map i * C ((i c)⁻¹ * i d₁.content) := by
              rw [hmap, C_mul]; ring⟩
      exact isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart hd0
        (hfg (d₁.isPrimitive_primPart.dvd_of_fraction_map_dvd_fraction_map (hd_dvd.trans hd_left))
          (d₁.isPrimitive_primPart.dvd_of_fraction_map_dvd_fraction_map (hd_dvd.trans hd_right)))
  obtain ⟨u, hu⟩ := hd_unit
  refine ⟨↑u⁻¹ * EuclideanDomain.gcdA (f.map i) (g.map i),
    ↑u⁻¹ * EuclideanDomain.gcdB (f.map i) (g.map i), ?_⟩
  have hbez := EuclideanDomain.gcd_eq_gcd_ab (f.map i) (g.map i)
  calc _ = (↑u⁻¹ : K[X]) * (f.map i * EuclideanDomain.gcdA (f.map i) (g.map i) +
            g.map i * EuclideanDomain.gcdB (f.map i) (g.map i)) := by ring
    _ = ↑u⁻¹ * (u : K[X]) := by rw [← hbez, hu]
    _ = 1 := Units.inv_mul u

private lemma resultant_ne_zero_of_isRelPrime {f g : F[X][Y]} {M : ℕ}
    (hfg : IsRelPrime f g) (hg0 : g ≠ 0) (hfM : f.natDegree ≤ M) :
    Polynomial.resultant f g M g.natDegree ≠ 0 := by
  let i : F[X] →+* FractionRing F[X] := algebraMap F[X] _
  have hinj : Function.Injective i := IsFractionRing.injective F[X] _
  have hbase : Polynomial.resultant f g f.natDegree g.natDegree ≠ 0 := fun h0 => by
    have h1 := congrArg i h0
    rw [map_zero, ← Polynomial.resultant_map_map,
      ← natDegree_map_eq_of_injective hinj f, ← natDegree_map_eq_of_injective hinj g] at h1
    exact Polynomial.resultant_ne_zero _ _ (isCoprime_map_fractionRing_of_isRelPrime hfg) h1
  rw [← Nat.add_sub_of_le hfM, Polynomial.resultant_add_left_deg _ _ _ _ _ le_rfl]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    (pow_ne_zero _ (leadingCoeff_ne_zero.2 hg0))) hbase

/-- A zero specialization at `w` makes every coefficient divisible by `X - C w`. -/
theorem C_X_sub_C_dvd_of_map_evalRingHom_eq_zero {H : F[X][Y]} {w : F}
    (hH : H.map (evalRingHom w) = 0) : C (X - C w) ∣ H := by
  rw [C_dvd_iff_dvd_coeff]
  intro t
  rw [dvd_iff_isRoot, IsRoot.def]
  simpa only [coeff_map, coeff_zero, coe_evalRingHom] using congrArg (fun p : F[X] => p.coeff t) hH

private lemma X_sub_C_pow_dvd_resultant_of_map_eq_mul {f g : F[X][Y]} {M : ℕ} {w : F} {p : F[X]}
    (hpM : p.natDegree + g.natDegree ≤ M)
    (hmap : f.map (evalRingHom w) = g.map (evalRingHom w) * p) :
    (X - C w) ^ g.natDegree ∣ Polynomial.resultant f g M g.natDegree := by
  let pC : F[X][Y] := p.map C
  have hneg_deg : (-pC).natDegree + g.natDegree ≤ M := by
    rw [natDegree_neg]; exact (Nat.add_le_add_right natDegree_map_le _).trans hpM
  let H : F[X][Y] := f + g * (-pC)
  have hH_map : H.map (evalRingHom w) = 0 := by
    have hcomp : (evalRingHom w).comp C = RingHom.id F := by
      ext x; simp only [RingHom.comp_apply, coe_evalRingHom, eval_C, RingHom.id_apply]
    have hpC_map : pC.map (evalRingHom w) = p := by
      rw [Polynomial.map_map, hcomp, Polynomial.map_id]
    simp only [H, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_neg, hpC_map, hmap,
      mul_neg, add_neg_cancel]
  obtain ⟨H', hH'⟩ := C_X_sub_C_dvd_of_map_evalRingHom_eq_zero hH_map
  refine ⟨Polynomial.resultant H' g M g.natDegree, ?_⟩
  calc Polynomial.resultant f g M g.natDegree
      = Polynomial.resultant H g M g.natDegree :=
        (Polynomial.resultant_add_mul_left f g (-pC) M g.natDegree hneg_deg le_rfl).symm
    _ = Polynomial.resultant (C (X - C w) * H') g M g.natDegree := by rw [hH']
    _ = (X - C w) ^ g.natDegree * Polynomial.resultant H' g M g.natDegree :=
        Polynomial.resultant_C_mul_left H' g M g.natDegree (X - C w)

private lemma natDegree_resultant_le {f g : F[X][Y]} {M n a_T b_T : ℕ}
    (hf : ∀ t, (f.coeff t).natDegree ≤ a_T) (hg : ∀ t, (g.coeff t).natDegree ≤ b_T) :
    (Polynomial.resultant f g M n).natDegree ≤ M * b_T + n * a_T := by
  classical
  let d : Fin (M + n) → ℕ := Fin.addCases (fun _ => b_T) (fun _ => a_T)
  refine (Matrix.natDegree_det_le_sum (f.sylvester g M n) d fun i j => ?_).trans_eq ?_
  · induction j using Fin.addCases with
    | left j =>
      simp only [d, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs <;> [exact hg _; exact Nat.zero_le _]
    | right j =>
      simp only [d, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs <;> [exact hf _; exact Nat.zero_le _]
  · simp [d, Fin.sum_univ_add]

/-- A bound on the number of specializations where the relatively prime denominator
divides the numerator with a bounded-degree quotient. The padded resultant counts
each such point with multiplicity at least the outer degree of the denominator. -/
theorem card_mul_natDegree_le_of_isRelPrime_resultant {f g : F[X][Y]} {M a_T b_T : ℕ}
    {W : Finset F} (hfg : IsRelPrime f g) (hg0 : g ≠ 0) (hfM : f.natDegree ≤ M)
    (hfT : ∀ t, (f.coeff t).natDegree ≤ a_T) (hgT : ∀ t, (g.coeff t).natDegree ≤ b_T)
    (hW : ∀ w ∈ W, ∃ p : F[X], p.natDegree + g.natDegree ≤ M ∧
      f.map (evalRingHom w) = g.map (evalRingHom w) * p) :
    g.natDegree * W.card ≤ g.natDegree * a_T + M * b_T := by
  let R : F[X] := Polynomial.resultant f g M g.natDegree
  have hprod_dvd : (∏ w ∈ W, (X - C w) ^ g.natDegree) ∣ R :=
    Finset.prod_dvd_of_coprime
      (fun _ _ _ _ hne => (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 hne).isUnit).pow)
      fun w hw => let ⟨_, hpM, hmap⟩ := hW w hw; X_sub_C_pow_dvd_resultant_of_map_eq_mul hpM hmap
  have hprod_deg : (∏ w ∈ W, (X - C w) ^ g.natDegree).natDegree = g.natDegree * W.card := by
    rw [natDegree_prod_of_monic _ _ fun w _ => (monic_X_sub_C w).pow _]
    simp only [(monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C, one_mul,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hle1 : g.natDegree * W.card ≤ R.natDegree :=
    hprod_deg ▸ natDegree_le_of_dvd hprod_dvd (resultant_ne_zero_of_isRelPrime hfg hg0 hfM)
  have hle2 : R.natDegree ≤ M * b_T + g.natDegree * a_T := natDegree_resultant_le hfT hgT
  omega

/-- The relatively prime case of bivariate slice divisibility. If the slice quotients
fit within the numerator's degree budgets in both directions, and the sum of the
two numerator degree bounds relative to the grid sizes is less than one, the
nonzero denominator is a unit. The size condition is written without division. -/
theorem isUnit_of_isRelPrime_of_slice_mul {f g : F[X][Y]} {a b : ℕ} (A B : Finset F)
    (hfg : IsRelPrime f g) (hg : g ≠ 0) (hfX : (swap f).natDegree ≤ a) (hfY : f.natDegree ≤ b)
    (hsize : a * B.card + b * A.card < A.card * B.card)
    (hX : ∀ x ∈ A, ∃ p : F[X], p.natDegree + g.natDegree ≤ b ∧
      f.map (evalRingHom x) = g.map (evalRingHom x) * p)
    (hY : ∀ y ∈ B, ∃ p : F[X], p.natDegree + (swap g).natDegree ≤ a ∧
      f.eval (C y) = g.eval (C y) * p) : IsUnit g := by
  let dX := (swap g).natDegree
  let dY := g.natDegree
  let D := dY * a + dX * b
  have hfg' : IsRelPrime (swap f) (swap g) :=
    IsRelPrime.of_map swap (by simpa only [swap_swap_apply] using hfg)
  have hg' : swap g ≠ 0 := (map_ne_zero_iff swap swap.injective).2 hg
  have hA : dY * A.card ≤ D := by
    simpa only [D, Nat.mul_comm dX b] using
      card_mul_natDegree_le_of_isRelPrime_resultant hfg hg hfY
        ((natDegree_swap_le_iff f a).1 hfX) ((natDegree_swap_le_iff g dX).1 le_rfl) hX
  have hB : dX * B.card ≤ D := by
    have hcoeff (p : F[X][Y]) (j : ℕ) : ((swap p).coeff j).natDegree ≤ p.natDegree := by
      simpa only [swap_swap_apply] using natDegree_coeff_le_natDegree_swap (swap p) j
    have h := card_mul_natDegree_le_of_isRelPrime_resultant hfg' hg' hfX
      (fun j => (hcoeff f j).trans hfY) (hcoeff g)
      (fun y hy => by simpa only [← eval_C_eq_map_swap] using hY y hy)
    exact h.trans_eq (by
      dsimp only [D, dX, dY]
      ring)
  have hD : D = 0 := by
    by_contra hne
    have hle : D * (A.card * B.card) ≤ D * (a * B.card + b * A.card) := calc
      _ = (dY * A.card) * (a * B.card) + (dX * B.card) * (b * A.card) := by
        dsimp only [D]
        ring
      _ ≤ D * (a * B.card) + D * (b * A.card) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hA) (Nat.mul_le_mul_right _ hB)
      _ = _ := (Nat.mul_add ..).symm
    exact (Nat.mul_lt_mul_of_pos_left hsize (Nat.pos_of_ne_zero hne)).not_ge hle
  have hcards := Nat.ne_of_gt ((Nat.zero_le _).trans_lt hsize)
  have hApos : 0 < A.card := Nat.pos_of_ne_zero (fun h => hcards (by rw [h, zero_mul]))
  have hBpos : 0 < B.card := Nat.pos_of_ne_zero (fun h => hcards (by rw [h, mul_zero]))
  have hOuter : g.natDegree = 0 := by
    apply Nat.eq_zero_of_le_zero (Nat.le_of_mul_le_mul_right ?_ hApos)
    simpa only [hD, zero_mul] using hA
  have hInner : (swap g).natDegree = 0 := by
    apply Nat.eq_zero_of_le_zero (Nat.le_of_mul_le_mul_right ?_ hBpos)
    simpa only [hD, zero_mul] using hB
  obtain ⟨p, hp⟩ := natDegree_eq_zero.1 hOuter
  have hpdeg : p.natDegree = 0 := by
    have h := natDegree_coeff_le_natDegree_swap g 0
    rw [hInner, ← hp, coeff_C_zero] at h
    exact Nat.eq_zero_of_le_zero h
  obtain ⟨c, hc⟩ := natDegree_eq_zero.1 hpdeg
  have hcg : CC c = g := (congrArg C hc).trans hp
  have hc0 : c ≠ 0 := fun h => hg (by rw [← hp, ← hc, h, C_0, C_0])
  exact hcg ▸ isUnit_C.2 (isUnit_C.2 (isUnit_iff_ne_zero.2 hc0))

end Polynomial.Bivariate
