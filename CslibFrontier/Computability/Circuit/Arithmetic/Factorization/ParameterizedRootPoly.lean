/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Factorization.SymmetricRootFormula
public import CslibFrontier.Foundations.Data.MvPolynomial.Shift
public import CslibFrontier.Foundations.RingTheory.PowerSeries.MultivariateHensel
import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuitOps
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees -- shake: keep
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Foundations.Data.MvPolynomial.Units
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Rat.Init -- shake: keep
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure -- shake: keep
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.Polynomial.UniqueFactorization -- shake: keep
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Parameterized Power-Series Root Polynomials and Preprocessing Gadgets

This module provides an intermediate building-block construction for `#14351` (constant-depth
closure under polynomial factorization) inside `namespace Cslib.Circuits.Arithmetic`, inspired by
[AndrewsWigderson2024], [Furstenberg1967], and [Gessel2016]. Internal theorem and page locators
were not verified against the primary texts, and the explicit `paramRootPoly` formulation,
preprocessing input gadgets, and algebraic recovery bounds are original.

## Main definitions

* `Cslib.Circuits.Arithmetic.preprocInputFormula`,
  `Cslib.Circuits.Arithmetic.preprocInputCircuit`: depth-zero affine preprocessing input
  substitutions `X_i ↦ X_i + a_i Y + b_i`.
* `Cslib.Circuits.Arithmetic.paramRootPoly`: denominator-cleared parameterized implicit
  root truncation polynomial in `(MvPolynomial (Fin n) F)[Z]`.

## Main results

* `Cslib.Circuits.Arithmetic.natDegree_paramRootPoly_le`: univariate degree bound on
  `paramRootPoly d H` in the formal root parameter `Z`.
* `Cslib.Circuits.Arithmetic.eval_paramRootPoly_map`: specialization of `paramRootPoly` at a
  scalar `z₀` in any `F`-algebra `L`.
* `Cslib.Circuits.Arithmetic.eval_paramRootPoly_spec`: base-ring specialization identity and
  intermediate summand total-degree bounds for `paramRootPoly d H`.
* `Cslib.Circuits.Arithmetic.awPhiPoly_paramRootPoly_spec`: exact recovery of a multivariate
  factor `h ∣ f` over `F` from `awPhiPoly` applied to `paramRootPoly` whenever `(e : F) ≠ 0` and
  `(m.factorial : F) ≠ 0`.
* `Cslib.Circuits.Arithmetic.exists_irreducible_preproc_data`: existence of valid
  preprocessing parameters and denominator-cleared symmetric recovery data for an irreducible
  divisor `h ∣ f` under `CharZeroOrGt F (4 * d ^ 2 + 2 * d + 3)`.

## References

* [R. Andrews and A. Wigderson, *Constant-depth arithmetic circuits for linear algebra
  problems*][AndrewsWigderson2024].
* [H. Furstenberg, *Algebraic functions over finite fields*][Furstenberg1967].
* [I. M. Gessel, *Lagrange inversion*][Gessel2016].
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial Cslib.RingTheory.PowerSeries Cslib.Circuits

/-! ### Internal truncation and splitting helpers -/

section InternalHelpers

private theorem truncTotal_prod_eq_truncateTotalDegree {ι R : Type*} [CommRing R] {n : ℕ}
    (d : ℕ) (s : Finset ι) (φ : ι → MvPowerSeries (Fin n) R) :
    MvPowerSeries.truncTotal (d + 1) (∏ i ∈ s, φ i) =
      truncateTotalDegree d (∏ i ∈ s, MvPowerSeries.truncTotal (d + 1) (φ i)) := by
  have hmem : MvPowerSeries.truncTotal (d + 1) (∏ i ∈ s, φ i) -
      ∏ i ∈ s, MvPowerSeries.truncTotal (d + 1) (φ i) ∈
      MvPolynomial.idealOfVars (Fin n) R ^ (d + 1) := by
    have hq := map_prod (MvPowerSeries.truncTotalAlgHom (Fin n) R (d + 1)) φ s
    simp_rw [MvPowerSeries.truncTotalAlgHom_apply] at hq
    rw [← map_prod] at hq
    exact Ideal.Quotient.eq.mp hq
  ext u
  rw [coeff_truncateTotalDegree]
  by_cases hu : u.degree ≤ d
  · rw [ite_eq_left hu, ← sub_eq_zero]
    have h0 := (MvPolynomial.mem_pow_idealOfVars_iff' ..).mp hmem u (Nat.lt_succ_of_le hu)
    rwa [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] at h0
  · rw [ite_eq_right hu, MvPowerSeries.coeff_truncTotal_eq_ite, ite_eq_right (by omega)]

private theorem natDegree_specZeroPoly_le {R : Type*} [CommSemiring R] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) R) :
    (specZeroPoly P).natDegree ≤ P.totalDegree :=
  specZeroPoly_eq_map_constantCoeff P ▸ Polynomial.natDegree_map_le.trans
    ((natDegree_lastVariableEquiv P).le.trans (degreeOf_le_totalDegree _ _))

private theorem natDegree_specZeroPoly_deriv_pow_le {R : Type*} [CommSemiring R] {n d : ℕ}
    {H : MvPolynomial (Fin (n + 1)) R} (hH : H.totalDegree ≤ d) :
    ((specZeroPoly H).derivative ^ (2 * d + 1)).natDegree ≤ (2 * d + 1) * d + 1 :=
  (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _
    ((Polynomial.natDegree_derivative_le _).trans
      ((Nat.sub_le _ _).trans ((natDegree_specZeroPoly_le H).trans hH))))).trans
    (Nat.le_succ _)

open scoped Classical in
private theorem exists_fin_roots_of_monic_separable {F : Type*} [Field F] {n m : ℕ}
    {h₀ : Polynomial F} (hmon : h₀.Monic) (hdeg : h₀.natDegree = m) (hsep : h₀.Separable) :
    let L := AlgebraicClosure F
    let ι : F →+* L := algebraMap F L
    let Z := (h₀.map ι).roots.toFinset
    #Z = m ∧ ∃ (eqZ : Fin m ≃ Z),
      (∀ i : Fin m, (h₀.map ι).eval (eqZ i).val = 0) ∧
      (∀ r ≤ m, MvPolynomial.mapAlgHom (Algebra.ofId F L) (MvPolynomial.C (h₀.coeff r)) =
        (Polynomial.C (MvPolynomial.mapAlgHom (Algebra.ofId F L) (MvPolynomial.C (h₀.coeff m))) *
          ∏ i : Fin m, (Polynomial.X -
            Polynomial.C (MvPolynomial.C (eqZ i).val : MvPolynomial (Fin n) L))).coeff r) := by
  classical
  intro L ι Z
  set h₀L := h₀.map ι
  have hh₀L_mon : h₀L.Monic := hmon.map ι
  have hh₀L_sep : h₀L.Separable := hsep.map
  have hZ_card : #Z = m := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hh₀L_sep),
      ← (IsAlgClosed.splits h₀L).natDegree_eq_card_roots, (hmon.natDegree_map ι).trans hdeg]
  let eqZ : Fin m ≃ Z := Fintype.equivOfCardEq (by simp [hZ_card])
  have hprod : (∏ i : Fin m, (Polynomial.X - Polynomial.C (eqZ i).val)) = h₀L := by
    have hsp := (IsAlgClosed.splits h₀L).eq_prod_roots
    rw [hh₀L_mon.leadingCoeff, map_one, one_mul] at hsp
    have h2 : (∏ i : Fin m, (Polynomial.X - Polynomial.C (eqZ i).val)) =
        ∏ x ∈ Z, (Polynomial.X - Polynomial.C x) := by
      rw [← prod_coe_sort Z]
      exact eqZ.prod_comp fun x : Z => Polynomial.X - Polynomial.C x.val
    rw [h2, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr (Polynomial.nodup_roots hh₀L_sep), ← hsp]
  refine ⟨hZ_card, eqZ, fun i =>
    (Polynomial.mem_roots hh₀L_mon.ne_zero).mp (Multiset.mem_toFinset.mp (eqZ i).property),
    fun r _ => ?_⟩
  have hm1_coeff : h₀.coeff m = 1 := by rw [← hdeg]; exact hmon
  have hmapC : (∏ i : Fin m, (Polynomial.X -
      Polynomial.C (MvPolynomial.C (eqZ i).val : MvPolynomial (Fin n) L))) =
      (∏ i : Fin m, (Polynomial.X - Polynomial.C (eqZ i).val)).map MvPolynomial.C := by
    simp [Polynomial.map_prod]
  simp only [MvPolynomial.mapAlgHom_apply, hm1_coeff, map_one, one_mul, hmapC, hprod,
    Polynomial.coeff_map, map_C, h₀L, ι]
  rfl

end InternalHelpers

/-! ### Affine preprocessing input gadgets -/

section InputGadgets

/-- Unbounded-fan-in formula computing `X_i + a_i Y + b_i` in `n + 1` variables. -/
def preprocInputFormula {K : Type*} [One K] {n : ℕ} (a b : Fin n → K) (i : Fin n) :
    SPFormula K (n + 1) :=
  SPFormula.add ![1, a i, b i] ![.input i.castSucc, .input (Fin.last n), SPFormula.const 1]

/-- Unbounded-fan-in circuit computing `X_i + a_i Y + b_i` in `n + 1` variables. -/
noncomputable def preprocInputCircuit {K : Type*} [One K] {n : ℕ} (a b : Fin n → K) (i : Fin n) :
    SPCircuit K (n + 1) :=
  SPCircuit.add ![1, a i, b i]
    ![SPCircuit.input i.castSucc, SPCircuit.input (Fin.last n), SPCircuit.const 1]

@[simp] theorem polynomial_preprocInputFormula {K : Type*} [CommSemiring K] {n : ℕ}
    (a b : Fin n → K) (i : Fin n) :
    (preprocInputFormula a b i).polynomial =
      X i.castSucc + C (a i) * X (Fin.last n) + C (b i) := by
  simp [preprocInputFormula, Fin.sum_univ_three, add_assoc]

@[simp] theorem polynomial_preprocInputCircuit {K : Type*} [CommSemiring K] {n : ℕ}
    (a b : Fin n → K) (i : Fin n) :
    (preprocInputCircuit a b i).polynomial =
      X i.castSucc + C (a i) * X (Fin.last n) + C (b i) := by
  simp [preprocInputCircuit, Fin.sum_univ_three, add_assoc]

@[simp] theorem productDepth_preprocInputFormula {K : Type*} [One K] {n : ℕ}
    (a b : Fin n → K) (i : Fin n) :
    (preprocInputFormula a b i).productDepth = 0 := by
  rw [preprocInputFormula, SPFormula.productDepth_add]
  exact Nat.le_zero.mp (Finset.sup_le fun j _ => by fin_cases j <;> simp)

@[simp] theorem nodeCount_preprocInputFormula {K : Type*} [One K] {n : ℕ}
    (a b : Fin n → K) (i : Fin n) :
    (preprocInputFormula a b i).nodeCount = 4 := by
  simp [preprocInputFormula, Fin.sum_univ_three]

@[simp] theorem productDepth_preprocInputCircuit {K : Type*} [One K] {n : ℕ}
    (a b : Fin n → K) (i : Fin n) :
    (preprocInputCircuit a b i).productDepth = 0 :=
  Nat.eq_zero_of_le_zero <| SPCircuit.productDepth_add_le _ _ fun j => by fin_cases j <;> simp

theorem depth_preprocInputCircuit_le {K : Type*} [One K] {n : ℕ}
    (a b : Fin n → K) (i : Fin n) :
    (preprocInputCircuit a b i).depth ≤ 2 :=
  SPCircuit.depth_add_le _ _ fun j => by
    fin_cases j <;> simp [SPCircuit.depth_input, SPCircuit.depth_const]

theorem wireSize_preprocInputCircuit_le {K : Type*} [One K] {n : ℕ}
    (a b : Fin n → K) (i : Fin n) :
    SPCircuit.wireSize (preprocInputCircuit a b i) ≤ 4 * n + 9 := by
  refine (SPCircuit.wireSize_add_le _ _).trans ?_
  simp [Fin.sum_univ_three, SPCircuit.wireSize_input, SPCircuit.wireSize_const]
  omega

end InputGadgets

/-! ### Parameterized implicit-root polynomial and symmetric factor recovery -/

section ParameterizedRoot

private noncomputable def shiftLastAsPoly {R : Type*} [CommRing R] {n : ℕ}
    (G : MvPolynomial (Fin (n + 1)) R) : Polynomial (MvPolynomial (Fin (n + 1)) R) :=
  lastVariableEquiv R (n + 1)
    (aeval (R := R) (Fin.lastCases (X (Fin.last n).castSucc + X (Fin.last (n + 1)))
      fun k => X k.castSucc.castSucc) G)

private theorem natDegree_shiftLastAsPoly_le {R : Type*} [CommRing R] {n : ℕ}
    (G : MvPolynomial (Fin (n + 1)) R) :
    (shiftLastAsPoly G).natDegree ≤ G.totalDegree := by
  rw [shiftLastAsPoly, natDegree_lastVariableEquiv]
  refine (degreeOf_le_totalDegree _ _).trans
    (Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le (fun k => ?_) G)
  refine Fin.lastCases ?_ (fun i => ?_) k <;> [rw [Fin.lastCases_last]; rw [Fin.lastCases_castSucc]]
  all_goals total_degree

private theorem eval_map_shiftLastAsPoly {F L : Type*} [CommRing F] [CommRing L] [Algebra F L]
    {n : ℕ} (G : MvPolynomial (Fin (n + 1)) F) (z₀ : L) :
    ((shiftLastAsPoly G).map (MvPolynomial.map (algebraMap F L))).eval (MvPolynomial.C z₀) =
      MvPolynomial.shift (Fin.lastCases z₀ 0) (MvPolynomial.map (algebraMap F L) G) := by
  rw [shiftLastAsPoly, map_lastVariableEquiv, eval_lastVariableEquiv]
  have h : ((aeval (Fin.lastCases (MvPolynomial.C z₀) X) :
        MvPolynomial (Fin (n + 2)) L →ₐ[L] _).toRingHom.comp
      ((MvPolynomial.map (algebraMap F L)).comp
        (aeval (Fin.lastCases (X (Fin.last n).castSucc + X (Fin.last (n + 1)))
          fun k => X k.castSucc.castSucc) : MvPolynomial (Fin (n + 1)) F →ₐ[F] _).toRingHom)) =
      (MvPolynomial.shift (Fin.lastCases z₀ 0) :
        MvPolynomial (Fin (n + 1)) L →ₐ[L] _).toRingHom.comp (MvPolynomial.map (algebraMap F L)) :=
    ringHom_ext (fun c => by simp [MvPolynomial.shift]) fun k =>
      Fin.lastCases (by simp [MvPolynomial.shift]) (fun i => by simp [MvPolynomial.shift]) k
  exact RingHom.congr_fun h G

/-- Denominator-cleared implicit-root truncation polynomial `G(X, Z)` over a formal root
parameter `Z` for `H : MvPolynomial (Fin (n + 1)) F`. -/
noncomputable def paramRootPoly {F : Type*} [CommRing F] {n : ℕ} (d : ℕ)
    (H : MvPolynomial (Fin (n + 1)) F) : Polynomial (MvPolynomial (Fin n) F) :=
  let h₁ : Polynomial F := (specZeroPoly H).derivative
  let h₁X : Polynomial (MvPolynomial (Fin n) F) := h₁.map MvPolynomial.C
  let h₁XY : Polynomial (MvPolynomial (Fin (n + 1)) F) := h₁.map MvPolynomial.C
  let Hz : Polynomial (MvPolynomial (Fin (n + 1)) F) := shiftLastAsPoly H
  let dHz : Polynomial (MvPolynomial (Fin (n + 1)) F) :=
    shiftLastAsPoly (MvPolynomial.pderiv (Fin.last n) H)
  let Rem : Polynomial (MvPolynomial (Fin (n + 1)) F) :=
    h₁XY * Polynomial.C (MvPolynomial.X (Fin.last n)) - Hz
  let term (m : ℕ) : Polynomial (MvPolynomial (Fin (n + 1)) F) :=
    h₁XY ^ (2 * d - m) * dHz * Rem ^ m
  h₁X ^ (2 * d + 1) * Polynomial.X +
    ∑ m ∈ Icc 1 (2 * d), ∑ s ∈ range ((2 * d + 1) * d + 1),
      Polynomial.C
        (truncateTotalDegree d ((lastVariableEquiv F n ((term m).coeff s)).coeff (m - 1))) *
        Polynomial.X ^ s

/-- Univariate degree bound on `paramRootPoly d H` in the formal root parameter `Z`. -/
theorem natDegree_paramRootPoly_le {F : Type*} [CommRing F] {n d : ℕ}
    {H : MvPolynomial (Fin (n + 1)) F} (hH : H.totalDegree ≤ d) :
    (paramRootPoly d H).natDegree ≤ (2 * d + 1) * d + 1 := by
  have hh₁ : (specZeroPoly H).derivative.natDegree ≤ d :=
    (Polynomial.natDegree_derivative_le _).trans
      ((Nat.sub_le _ _).trans ((natDegree_specZeroPoly_le H).trans hH))
  have h1 : (((specZeroPoly H).derivative.map MvPolynomial.C :
      Polynomial (MvPolynomial (Fin n) F)) ^ (2 * d + 1) * Polynomial.X).natDegree ≤
      (2 * d + 1) * d + 1 := by
    have hmap_deg : ((specZeroPoly H).derivative.map
        (MvPolynomial.C : F →+* MvPolynomial (Fin n) F)).natDegree ≤ d :=
      Polynomial.natDegree_map_le.trans hh₁
    nat_degree
  refine (Polynomial.natDegree_add_le _ _).trans (max_le h1 ?_)
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ =>
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
        ((mem_range_succ_iff.mp hs).trans (Nat.le_succ _))

/-- Evaluating `paramRootPoly d H` at a scalar `z₀ : L` in any `F`-algebra `L` yields the
denominator-cleared implicit-root sum at `z₀`. -/
theorem eval_paramRootPoly_map {F L : Type*} [CommRing F] [CommRing L] [Algebra F L]
    {n d : ℕ} {H : MvPolynomial (Fin (n + 1)) F} (hH : H.totalDegree ≤ d) (z₀ : L) :
    let h₁L := ((specZeroPoly H).derivative.map (algebraMap F L)).eval z₀
    let H_z₀ := MvPolynomial.shift (Fin.lastCases z₀ 0) (MvPolynomial.map (algebraMap F L) H)
    ((paramRootPoly d H).map (MvPolynomial.map (algebraMap F L))).eval (MvPolynomial.C z₀) =
      MvPolynomial.C (h₁L ^ (2 * d + 1) * z₀) +
        truncateTotalDegree d (∑ m ∈ Icc 1 (2 * d),
          MvPolynomial.C (h₁L ^ (2 * d - m)) *
            (lastVariableEquiv L n
              (MvPolynomial.pderiv (Fin.last n) H_z₀ *
                (MvPolynomial.C h₁L * MvPolynomial.X (Fin.last n) - H_z₀) ^ m)).coeff (m - 1)) := by
  intro h₁L H_z₀
  set h₁ : Polynomial F := (specZeroPoly H).derivative
  have hh₁ : h₁.natDegree ≤ d :=
    (Polynomial.natDegree_derivative_le _).trans
      ((Nat.sub_le _ _).trans ((natDegree_specZeroPoly_le H).trans hH))
  let h₁XY : Polynomial (MvPolynomial (Fin (n + 1)) F) := h₁.map MvPolynomial.C
  let Hz : Polynomial (MvPolynomial (Fin (n + 1)) F) := shiftLastAsPoly H
  let dHz : Polynomial (MvPolynomial (Fin (n + 1)) F) :=
    shiftLastAsPoly (MvPolynomial.pderiv (Fin.last n) H)
  let Rem : Polynomial (MvPolynomial (Fin (n + 1)) F) :=
    h₁XY * Polynomial.C (MvPolynomial.X (Fin.last n)) - Hz
  let term (m : ℕ) : Polynomial (MvPolynomial (Fin (n + 1)) F) :=
    h₁XY ^ (2 * d - m) * dHz * Rem ^ m
  have hHz_deg : Hz.natDegree ≤ d := (natDegree_shiftLastAsPoly_le H).trans hH
  have hdHz_deg : dHz.natDegree ≤ d :=
    (natDegree_shiftLastAsPoly_le _).trans
      (polyHasseDerivLast_one H ▸ ((totalDegree_polyHasseDerivLast_le 1 H).trans
        (Nat.sub_le _ _)).trans hH)
  have hh₁XY_deg : h₁XY.natDegree ≤ d := Polynomial.natDegree_map_le.trans hh₁
  have hRem_deg : Rem.natDegree ≤ d := by dsimp only [Rem]; nat_degree
  have hterm_deg (m : ℕ) (hm : m ∈ Icc 1 (2 * d)) : (term m).natDegree ≤ (2 * d + 1) * d := by
    have hmul_sum : (2 * d - m) * d + d + m * d = (2 * d + 1) * d := by
      rw [show (2 * d - m) * d + d + m * d = ((2 * d - m) + m + 1) * d by ring,
        Nat.sub_add_cancel (mem_Icc.mp hm).2]
    dsimp only [term]; nat_degree
  have hev_C {k : ℕ} (p : Polynomial F) :
      ((p.map (MvPolynomial.C : F →+* MvPolynomial (Fin k) F)).map
        (MvPolynomial.map (algebraMap F L))).eval (MvPolynomial.C z₀) =
        MvPolynomial.C ((p.map (algebraMap F L)).eval z₀) := by
    rw [Polynomial.map_map, Polynomial.eval_map,
      show (MvPolynomial.map (algebraMap F L)).comp
          (MvPolynomial.C : F →+* MvPolynomial (Fin k) F) =
        MvPolynomial.C.comp (algebraMap F L) by ext x; simp,
      ← Polynomial.hom_eval₂, ← Polynomial.eval_map]
  have hdHz_ev : (dHz.map (MvPolynomial.map (algebraMap F L))).eval (MvPolynomial.C z₀) =
      MvPolynomial.pderiv (Fin.last n) H_z₀ := by
    rw [eval_map_shiftLastAsPoly, ← MvPolynomial.pderiv_map, ← MvPolynomial.pderiv_shift]
  unfold paramRootPoly
  dsimp only
  rw [Polynomial.map_add, Polynomial.eval_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    hev_C (specZeroPoly H).derivative, ← C_pow, ← C_mul, truncateTotalDegree_sum,
    Polynomial.map_sum, Polynomial.eval_finsetSum]
  congr 1
  refine sum_congr rfl fun m hm => ?_
  rw [Polynomial.map_sum, Polynomial.eval_finsetSum]
  have hterm_ev : ((term m).map (MvPolynomial.map (algebraMap F L))).eval (MvPolynomial.C z₀) =
      MvPolynomial.C (h₁L ^ (2 * d - m)) *
        (MvPolynomial.pderiv (Fin.last n) H_z₀ *
          (MvPolynomial.C h₁L * MvPolynomial.X (Fin.last n) - H_z₀) ^ m) := by
    simp only [term, Rem, h₁XY, Hz, h₁L, H_z₀, h₁, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_C, hev_C, hdHz_ev, eval_map_shiftLastAsPoly, map_X,
      ← C_pow, mul_assoc]
  have hdeg_map : ((term m).map (MvPolynomial.map (algebraMap F L))).natDegree ≤
      (2 * d + 1) * d := Polynomial.natDegree_map_le.trans (hterm_deg m hm)
  have hrhs_m : MvPolynomial.C (h₁L ^ (2 * d - m)) *
      (lastVariableEquiv L n (MvPolynomial.pderiv (Fin.last n) H_z₀ *
        (MvPolynomial.C h₁L * MvPolynomial.X (Fin.last n) - H_z₀) ^ m)).coeff (m - 1) =
      ∑ s ∈ range ((2 * d + 1) * d + 1),
        (lastVariableEquiv L n
          (((term m).map (MvPolynomial.map (algebraMap F L))).coeff s)).coeff (m - 1) *
          MvPolynomial.C (z₀ ^ s) := by
    rw [← Polynomial.coeff_C_mul, ← lastVariableEquiv_C, ← map_mul, ← hterm_ev,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_map), map_sum,
      Polynomial.finsetSum_coeff]
    refine sum_congr rfl fun s _ => ?_
    rw [← C_pow, mul_comm _ (MvPolynomial.C (z₀ ^ s)), map_mul, lastVariableEquiv_C,
      Polynomial.coeff_C_mul, mul_comm]
  rw [hrhs_m, truncateTotalDegree_sum]
  refine sum_congr rfl fun s _ => ?_
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.coeff_map, ← C_pow, mul_comm _ (MvPolynomial.C (z₀ ^ s)),
    truncateTotalDegree_C_mul, map_truncateTotalDegree]
  congr 2
  dsimp only [term, Rem, h₁XY, Hz, dHz, h₁]
  rw [← Polynomial.coeff_map, map_lastVariableEquiv]

open scoped Classical in
private theorem reconstruct_irred_from_awPhi_map {F : Type*} [Field F] {n d m : ℕ}
    {h : MvPolynomial (Fin n) F} (hh_deg_le : h.totalDegree ≤ d)
    {a b : Fin n → F} {c_m c_den : F} (hc_m : c_m ≠ 0) (hc_den_ne : c_den ≠ 0)
    (hPh_mon : (lastVariableEquiv F n (C c_m⁻¹ * preprocPoly a b h)).Monic)
    (hspec_sep : (specZeroPoly (C c_m⁻¹ * preprocPoly a b h)).Separable)
    (hZ_card : #((specZeroPoly (C c_m⁻¹ * preprocPoly a b h)).map
      (algebraMap F (AlgebraicClosure F))).roots.toFinset = m)
    {Phi_m : MvPolynomial (Fin n) F}
    (hPhim_L :
      let L := AlgebraicClosure F
      let ι : F →+* L := algebraMap F L
      let Z := ((specZeroPoly (C c_m⁻¹ * preprocPoly a b h)).map ι).roots.toFinset
      MvPolynomial.map ι Phi_m =
        MvPolynomial.C (ι c_den) *
          ∏ x ∈ Z, MvPowerSeries.truncTotal (d + 1)
            (mvHenselRoot (C c_m⁻¹ * preprocPoly a b h) x)) :
    MvPolynomial.shift (-b)
      (MvPolynomial.C ((-1 : F) ^ m * c_m * c_den⁻¹) * truncateTotalDegree d Phi_m) = h := by
  classical
  set P_h := C c_m⁻¹ * preprocPoly a b h
  let L := AlgebraicClosure F
  let ι : F →+* L := algebraMap F L
  set Z := ((specZeroPoly P_h).map ι).roots.toFinset
  apply MvPolynomial.map_injective ι ι.injective
  have hcoeff0 :=
    congrArg (fun P => P.coeff 0) (prod_X_sub_C_mvHenselRoot (L := L) hPh_mon hspec_sep)
  have hlhs0 : (mvPolyToPowerSeriesPoly (L := L) P_h).coeff 0 =
      (((MvPolynomial.C (ι c_m⁻¹) : MvPolynomial (Fin n) L) *
        MvPolynomial.shift (fun i => ι (b i)) (MvPolynomial.map ι h)) :
          MvPowerSeries (Fin n) L) := by
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_mvPolyToPowerSeriesPoly_eq_aeval,
      show MvPolynomial.map ι P_h =
        MvPolynomial.C (ι c_m⁻¹) * MvPolynomial.map ι (preprocPoly a b h) by simp [P_h],
      map_mul, aeval_C, MvPowerSeries.algebraMap_apply, MvPolynomial.coe_C]
    congr 1
    have hΩ : ((aeval (Fin.lastCases (0 : MvPowerSeries (Fin n) L) MvPowerSeries.X) :
          MvPolynomial (Fin (n + 1)) L →ₐ[L] _).toRingHom.comp
        ((MvPolynomial.map ι).comp (preprocPoly a b).toRingHom)) =
        MvPolynomial.coeToMvPowerSeries.ringHom.comp
          ((MvPolynomial.shift (fun i => ι (b i))).toRingHom.comp (MvPolynomial.map ι)) :=
      ringHom_ext (fun c => by simp [MvPolynomial.shift, MvPowerSeries.algebraMap_apply])
        fun i => by simp [MvPolynomial.shift, MvPowerSeries.algebraMap_apply]
    exact RingHom.congr_fun hΩ h
  have hrhs0 : (∏ x ∈ Z, (Polynomial.X -
      Polynomial.C (mvHenselRoot P_h x) : Polynomial (MvPowerSeries (Fin n) L))).coeff 0 =
      MvPowerSeries.C ((-1 : L) ^ m) * ∏ x ∈ Z, mvHenselRoot P_h x := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    simp [prod_neg, hZ_card]
  dsimp only [Z] at hrhs0
  rw [hlhs0, hrhs0] at hcoeff0
  have htrunc_eq := congrArg (MvPowerSeries.truncTotal (d + 1)) hcoeff0
  have hshift_h_deg : (MvPolynomial.C (ι c_m⁻¹) *
      MvPolynomial.shift (fun i => ι (b i)) (MvPolynomial.map ι h)).totalDegree ≤ d := by
    have : (MvPolynomial.shift (fun i => ι (b i)) (MvPolynomial.map ι h)).totalDegree ≤ d :=
      (Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le (fun _ => by total_degree) _).trans
        ((MvPolynomial.totalDegree_map_le ι h).trans hh_deg_le)
    total_degree
  rw [← MvPolynomial.coe_mul,
    (MvPowerSeries.truncTotal_coe_eq_self_iff _ (Nat.succ_ne_zero d)).mpr
      (Nat.lt_succ_of_le hshift_h_deg),
    ← MvPowerSeries.smul_eq_C_mul, LinearMap.map_smul, MvPolynomial.smul_eq_C_mul,
    truncTotal_prod_eq_truncateTotalDegree] at htrunc_eq
  have hmap_sh (p : MvPolynomial (Fin n) F) :
      MvPolynomial.map ι (MvPolynomial.shift (-b) p) =
        MvPolynomial.shift (fun i => -ι (b i)) (MvPolynomial.map ι p) :=
    RingHom.congr_fun (show (MvPolynomial.map ι).comp (MvPolynomial.shift (-b)).toRingHom =
      (MvPolynomial.shift (fun i => -ι (b i))).toRingHom.comp (MvPolynomial.map ι) from
      ringHom_ext (fun _ => by simp [MvPolynomial.shift])
        fun _ => by simp [MvPolynomial.shift]) p
  rw [hmap_sh, map_mul, map_C, map_truncateTotalDegree, hPhim_L, truncateTotalDegree_C_mul,
    ← mul_assoc, ← C_mul]
  have hscalar : ι ((-1 : F) ^ m * c_m * c_den⁻¹) * ι c_den = (-1 : L) ^ m * ι c_m := by
    rw [map_mul, map_mul, map_pow, map_neg, map_one, map_inv₀, mul_assoc,
      inv_mul_cancel₀ (fun h0 => hc_den_ne (ι.injective (by simpa using h0))), mul_one]
  rw [hscalar, mul_comm ((-1 : L) ^ m), C_mul, mul_assoc, ← htrunc_eq, ← mul_assoc, ← C_mul,
    map_inv₀, mul_inv_cancel₀ (fun h0 => hc_m (ι.injective (by simpa using h0))), map_one, one_mul]
  exact MvPolynomial.shift_neg_shift (fun i => ι (b i)) (MvPolynomial.map ι h)

private theorem eval_paramRootPoly_mul_inv {F L : Type*} [Field F] [Field L] [Algebra F L]
    {n d : ℕ} {H : MvPolynomial (Fin (n + 1)) F} (hH_deg : H.totalDegree ≤ d)
    {φ : MvPowerSeries (Fin n) L} (z₀ : L)
    (hψ0 : MvPowerSeries.constantCoeff (φ - MvPowerSeries.C z₀) = 0)
    (hH_root : MvPolynomial.aeval
      (Fin.lastCases (φ - MvPowerSeries.C z₀) MvPowerSeries.X)
      (MvPolynomial.shift (Fin.lastCases z₀ 0) (MvPolynomial.map (algebraMap F L) H)) = 0)
    (hcc_der : constantCoeff (MvPolynomial.pderiv (Fin.last n)
      (MvPolynomial.shift (Fin.lastCases z₀ 0) (MvPolynomial.map (algebraMap F L) H))) =
      ((specZeroPoly H).map (algebraMap F L)).derivative.eval z₀)
    (hγ_ne : ((specZeroPoly H).derivative.map (algebraMap F L)).eval z₀ ≠ 0) :
    let ι := algebraMap F L
    let γ := ((specZeroPoly H).derivative.map ι).eval z₀
    (∑ s ∈ range ((2 * d + 1) * d + 2),
        MvPolynomial.map ι ((paramRootPoly d H).coeff s) * MvPolynomial.C z₀ ^ s) *
        MvPolynomial.C ((γ ^ (2 * d + 1))⁻¹) =
      MvPowerSeries.truncTotal (d + 1) φ := by
  intro ι γ
  have hdeg_map : ((paramRootPoly d H).map (MvPolynomial.map ι)).natDegree <
      (2 * d + 1) * d + 2 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans (natDegree_paramRootPoly_le hH_deg))
  have hsum_eq : (∑ s ∈ range ((2 * d + 1) * d + 2),
      MvPolynomial.map ι ((paramRootPoly d H).coeff s) * MvPolynomial.C z₀ ^ s) =
      ((paramRootPoly d H).map (MvPolynomial.map ι)).eval (MvPolynomial.C z₀) := by
    rw [Polynomial.eval_eq_sum_range' hdeg_map]
    exact sum_congr rfl fun s _ => by rw [Polynomial.coeff_map, ← C_pow]
  rw [hsum_eq, eval_paramRootPoly_map hH_deg z₀]
  have hcc_γ : constantCoeff (MvPolynomial.pderiv (Fin.last n)
      (MvPolynomial.shift (Fin.lastCases z₀ 0) (MvPolynomial.map ι H))) = γ := by
    rw [hcc_der]; dsimp only [γ]; rw [Polynomial.derivative_map]
  have htrunc_ψ :=
    truncTotal_implicit_root_eq_sum hψ0 hH_root hcc_γ hγ_ne (d := d) (N := 2 * d) le_rfl
  have htr_scale : (truncateTotalDegree d (∑ m' ∈ Icc 1 (2 * d),
      MvPolynomial.C (γ ^ (2 * d - m')) *
        (lastVariableEquiv L n
          (MvPolynomial.pderiv (Fin.last n)
            (MvPolynomial.shift (Fin.lastCases z₀ 0) (MvPolynomial.map ι H)) *
            (MvPolynomial.C γ * MvPolynomial.X (Fin.last n) -
              MvPolynomial.shift (Fin.lastCases z₀ 0) (MvPolynomial.map ι H)) ^ m')).coeff
                (m' - 1))) *
      MvPolynomial.C ((γ ^ (2 * d + 1))⁻¹) =
      MvPowerSeries.truncTotal (d + 1) (φ - MvPowerSeries.C z₀) := by
    rw [htrunc_ψ, mul_comm, ← truncateTotalDegree_C_mul, mul_sum]
    congr 1
    refine sum_congr rfl fun m' hm' => ?_
    have hm2 : m' ≤ 2 * d := (mem_Icc.mp hm').2
    rw [← mul_assoc, ← C_mul, show 2 * d + 1 = (2 * d - m') + (m' + 1) by omega,
      pow_add, mul_inv, mul_comm (γ ^ (2 * d - m'))⁻¹, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hγ_ne), mul_one]
  rw [add_mul, htr_scale, ← C_mul, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ hγ_ne), one_mul]
  conv_rhs => rw [show φ = MvPowerSeries.C z₀ + (φ - MvPowerSeries.C z₀) by ring, map_add]
  congr 1
  simpa using ((MvPowerSeries.truncTotal_coe_eq_self_iff
    (MvPolynomial.C z₀ : MvPolynomial (Fin n) L) (Nat.succ_ne_zero d)).mpr
      (by rw [totalDegree_C]; exact Nat.succ_pos d)).symm

private theorem totalDegree_factor_le_of_preproc {F : Type*} [Field F] {n d m e : ℕ}
    {f h q : MvPolynomial (Fin n) F} (hf_deg : f.totalDegree ≤ d) (he1 : 1 ≤ e)
    (hf_eq : f = h ^ e * q) {a b : Fin n → F} {c_m : F} (hc_m : c_m ≠ 0)
    (hPh_mon : (lastVariableEquiv F n (C c_m⁻¹ * preprocPoly a b h)).Monic)
    (hspec_deg : (specZeroPoly (C c_m⁻¹ * preprocPoly a b h)).natDegree = m)
    (hspec_cop : IsCoprime (specZeroPoly (C c_m⁻¹ * preprocPoly a b h))
      (specZeroPoly (preprocPoly a b q))) :
    h.totalDegree ≤ d ∧ m ≤ d := by
  set P_h := C c_m⁻¹ * preprocPoly a b h
  have hh_deg_le : h.totalDegree ≤ d := by
    by_cases hq0 : q = 0
    · have hu : IsUnit (specZeroPoly P_h) :=
        isCoprime_zero_right.mp (by simpa [hq0] using hspec_cop)
      have hPh_deg0 : (lastVariableEquiv F n P_h).natDegree = 0 :=
        (hPh_mon.natDegree_map constantCoeff).symm.trans
          (specZeroPoly_eq_map_constantCoeff P_h ▸ Polynomial.natDegree_eq_zero_of_isUnit hu)
      have hP_h1 : P_h = 1 :=
        (lastVariableEquiv F n).injective (by simpa using
          Polynomial.eq_one_of_monic_natDegree_zero hPh_mon hPh_deg0)
      have hpre : preprocPoly a b h = C c_m := by
        have := congrArg (C c_m * ·) hP_h1
        simpa [P_h, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc_m] using this
      have hhC : h = C c_m := by
        rw [← unpreprocPoly_preprocPoly a b h, hpre]; simp [unpreprocPoly]
      rw [hhC, totalDegree_C]; exact Nat.zero_le d
    · have hh0 : h ≠ 0 := fun h0 => hPh_mon.ne_zero (by simp [P_h, h0])
      have hf_eq' : f = h * (h ^ (e - 1) * q) := by
        rw [hf_eq, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel he1]
      have htot := hf_eq' ▸ hf_deg
      rw [MvPolynomial.totalDegree_mul_of_isDomain hh0
        (mul_ne_zero (pow_ne_zero _ hh0) hq0)] at htot
      omega
  have hP_h_deg : P_h.totalDegree ≤ d := by
    have : (preprocPoly a b h).totalDegree ≤ d := (totalDegree_preprocPoly_le a b h).trans hh_deg_le
    dsimp only [P_h]; total_degree
  exact ⟨hh_deg_le, hspec_deg ▸ (natDegree_specZeroPoly_le P_h).trans hP_h_deg⟩

/-- Algebraic factor recovery identity for a multivariate factor `h ∣ f` via `awPhiPoly` and
`paramRootPoly`, assuming only `(e : F) ≠ 0` and `(m.factorial : F) ≠ 0`. -/
theorem awPhiPoly_paramRootPoly_spec {F : Type*} [Field F] {n d m e : ℕ}
    {f h q : MvPolynomial (Fin n) F} (hf_deg : f.totalDegree ≤ d)
    (he_ne : (e : F) ≠ 0) (hm_fac : (m.factorial : F) ≠ 0) (hf_eq : f = h ^ e * q)
    {a b : Fin n → F} {c_m : F} (hc_m : c_m ≠ 0)
    (hPh_mon : (lastVariableEquiv F n (C c_m⁻¹ * preprocPoly a b h)).Monic)
    (hspec_deg : (specZeroPoly (C c_m⁻¹ * preprocPoly a b h)).natDegree = m)
    (hspec_sep : (specZeroPoly (C c_m⁻¹ * preprocPoly a b h)).Separable)
    (hspec_cop : IsCoprime (specZeroPoly (C c_m⁻¹ * preprocPoly a b h))
      (specZeroPoly (preprocPoly a b q))) :
    let P_f := preprocPoly a b f
    let H := polyHasseDerivLast (e - 1) P_f
    let h₀ := specZeroPoly (C c_m⁻¹ * preprocPoly a b h)
    let h₁ := (specZeroPoly H).derivative
    let D_z := (2 * d + 1) * d + 1
    let D_den := h₁ ^ (2 * d + 1)
    let G_poly := paramRootPoly d H
    let Phi := awPhiPoly F m D_z
      (fun j => MvPolynomial.C (h₀.coeff j))
      (fun s => G_poly.coeff s)
      (fun s => MvPolynomial.C (D_den.coeff s))
    let c_den : F := constantCoeff (Phi.coeff 0)
    c_den ≠ 0 ∧ (Phi.coeff m).totalDegree ≤ d ^ 2 ∧
      MvPolynomial.shift (-b)
        (MvPolynomial.C ((-1 : F) ^ m * c_m * c_den⁻¹) *
          truncateTotalDegree d (Phi.coeff m)) = h := by
  classical
  intro P_f H h₀ h₁ D_z D_den G_poly Phi c_den
  have he1 : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr fun h0 => he_ne (by simp [h0])
  obtain ⟨hh_deg_le, hmd⟩ :=
    totalDegree_factor_le_of_preproc hf_deg he1 hf_eq hc_m hPh_mon hspec_deg hspec_cop
  set P_h := C c_m⁻¹ * preprocPoly a b h
  set P_q' := C (c_m ^ e) * preprocPoly a b q
  have hspec_mon : h₀.Monic := by
    rw [show h₀ = specZeroPoly P_h from rfl, specZeroPoly_eq_map_constantCoeff]
    exact hPh_mon.map constantCoeff
  have hH_deg : H.totalDegree ≤ d :=
    ((totalDegree_polyHasseDerivLast_le (e - 1) P_f).trans (Nat.sub_le _ _)).trans
      ((totalDegree_preprocPoly_le a b f).trans hf_deg)
  have hPf_fac : P_f = P_h ^ e * P_q' := by
    have hPh_mul : C c_m * P_h = preprocPoly a b h := by
      simp [P_h, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc_m]
    rw [show P_f = preprocPoly a b f from rfl, hf_eq, map_mul, map_pow, ← hPh_mul, mul_pow,
      ← C_pow, show P_q' = C (c_m ^ e) * preprocPoly a b q from rfl]
    ring
  have hcop' : IsCoprime h₀ (specZeroPoly P_q') := by
    rw [show specZeroPoly P_q' = Polynomial.C (c_m ^ e) * specZeroPoly (preprocPoly a b q) by
      simp [P_q', specZeroPoly]]
    exact (isCoprime_mul_unit_left_right (Polynomial.isUnit_C.mpr (pow_ne_zero e hc_m).isUnit)
      _ _).mpr hspec_cop
  let L := AlgebraicClosure F
  let ι : F →+* L := algebraMap F L
  let φ_map : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) L :=
    MvPolynomial.mapAlgHom (Algebra.ofId F L)
  obtain ⟨hZ_card, eqZ, hα_root, ha_hyp⟩ :=
    exists_fin_roots_of_monic_separable (n := n) hspec_mon hspec_deg hspec_sep
  let α : Fin m → L := fun i => (eqZ i).val
  have hDden_deg : D_den.natDegree ≤ D_z := natDegree_specZeroPoly_deriv_pow_le hH_deg
  let γ : Fin m → L := fun i => (h₁.map ι).eval (α i)
  have hγ_spec (i : Fin m) := pderiv_hasseDeriv_at_mvHenselRoot he1 hPf_fac hspec_sep (hα_root i)
  have hγ_ne (i : Fin m) : γ i ≠ 0 := by
    obtain ⟨_, _, _, hval⟩ := hγ_spec i
    have hev {p : Polynomial L} (hc : IsCoprime (h₀.map ι) p) : p.eval (α i) ≠ 0 := fun h0 => by
      obtain ⟨u, v, huv⟩ := hc
      have h1 := congrArg (Polynomial.eval (α i)) huv
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
        show Polynomial.eval (α i) (h₀.map ι) = 0 from hα_root i, h0, mul_zero, add_zero] at h1
      exact zero_ne_one h1
    rw [show γ i = ((specZeroPoly H).map ι).derivative.eval (α i) from
      congrArg (Polynomial.eval (α i)) (Polynomial.derivative_map (specZeroPoly H) ι).symm, hval]
    exact mul_ne_zero (mul_ne_zero (fun h0 => he_ne (ι.injective (by simpa using h0)))
      (pow_ne_zero e (hev hspec_sep.map))) (hev (hcop'.map (Polynomial.mapRingHom ι)))
  have hDden_sum (i : Fin m) : (∑ s ∈ range (D_z + 1),
      φ_map (C (D_den.coeff s)) * C (α i) ^ s) = C (γ i ^ (2 * d + 1)) := by
    rw [show C (γ i ^ (2 * d + 1)) = C ((D_den.map ι).eval (α i)) by simp [D_den, γ],
      Polynomial.eval_eq_sum_range'
        (Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans hDden_deg)), map_sum]
    exact sum_congr rfl fun s _ => by simp [φ_map, Polynomial.coeff_map, ι]
  have hu_hyp (i : Fin m) : (∑ s ∈ range (D_z + 1),
      φ_map (C (D_den.coeff s)) * C (α i) ^ s) * C ((γ i ^ (2 * d + 1))⁻¹) = 1 := by
    rw [hDden_sum i, ← C_mul, mul_inv_cancel₀ (pow_ne_zero _ (hγ_ne i)), map_one]
  have hG_sum (i : Fin m) : (∑ s ∈ range (D_z + 1),
      φ_map (G_poly.coeff s) * C (α i) ^ s) * C ((γ i ^ (2 * d + 1))⁻¹) =
      MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h (α i)) := by
    obtain ⟨hψ0, hH_root, hcc_der, _⟩ := hγ_spec i
    have hsh : aeval (Fin.lastCases (X (Fin.last n) + C (α i)) fun k => X k.castSucc)
        (MvPolynomial.map ι H) =
        MvPolynomial.shift (Fin.lastCases (α i) 0) (MvPolynomial.map ι H) :=
      congrArg (fun g => aeval g _) (funext (Fin.lastCases (by simp) fun _ => by simp))
    rw [hsh] at hH_root hcc_der
    exact eval_paramRootPoly_mul_inv hH_deg (α i) hψ0 hH_root hcc_der (hγ_ne i)
  obtain ⟨hPhi0, hPhim⟩ := coeff_awPhiPoly_map F φ_map hm_fac
    (fun i => C (α i)) (fun i => C ((γ i ^ (2 * d + 1))⁻¹)) ha_hyp hu_hyp
  have hden0_eq : φ_map (C (h₀.coeff m)) ^ (m * D_z) * ∏ i : Fin m,
      ∑ s ∈ range (D_z + 1), φ_map (C (D_den.coeff s)) * C (α i) ^ s =
      C (∏ i : Fin m, γ i ^ (2 * d + 1)) := by
    rw [show h₀.coeff m = 1 from hspec_deg ▸ hspec_mon, map_one, map_one, one_pow, one_mul,
      prod_congr rfl fun i _ => hDden_sum i, map_prod]
  have hc_den_L : ι c_den = ∏ i : Fin m, γ i ^ (2 * d + 1) := by
    simpa [c_den, φ_map] using congrArg MvPolynomial.constantCoeff (hPhi0.trans hden0_eq)
  have hc_den_ne : c_den ≠ 0 := fun h0 =>
    prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hγ_ne i)) (by rw [← hc_den_L, h0, map_zero])
  have hPhim_Z : MvPolynomial.map ι (Phi.coeff m) = C (ι c_den) *
      ∏ x ∈ ((specZeroPoly P_h).map ι).roots.toFinset,
        MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h x) := by
    have hm_esymm := hPhim m
    rw [hden0_eq, ← hc_den_L, Finset.esymm_map_val,
      show powersetCard m (univ : Finset (Fin m)) = {univ} by
        simpa using powersetCard_self (univ : Finset (Fin m)), sum_singleton] at hm_esymm
    refine hm_esymm.trans (congrArg _ ((prod_congr rfl fun i _ => hG_sum i).trans ?_))
    rw [← prod_coe_sort ((specZeroPoly P_h).map ι).roots.toFinset]
    exact eqZ.prod_comp fun x => MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h x.val)
  have hPhim_deg : (Phi.coeff m).totalDegree ≤ d ^ 2 := by
    have hprod_deg : (∏ x ∈ ((specZeroPoly P_h).map ι).roots.toFinset,
        MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h x)).totalDegree ≤ d ^ 2 :=
      (MvPolynomial.totalDegree_finsetProd_le_card_mul fun _ _ => Nat.lt_succ_iff.mp
        (MvPowerSeries.totalDegree_truncTotal_lt _ (Nat.succ_ne_zero d))).trans
        (hZ_card ▸ sq d ▸ Nat.mul_le_mul_right d hmd)
    refine le_trans (b := (MvPolynomial.map ι (Phi.coeff m)).totalDegree)
      (Finset.sup_le fun s hs => le_totalDegree (mem_support_iff.mpr fun h0 =>
        mem_support_iff.mp hs (ι.injective (by simpa [coeff_map] using h0)))) ?_
    rw [hPhim_Z]
    total_degree
  exact ⟨hc_den_ne, hPhim_deg,
    reconstruct_irred_from_awPhi_map hh_deg_le hc_m hc_den_ne hPh_mon hspec_sep hZ_card hPhim_Z⟩

/-- Specialization of `paramRootPoly d H` at a base-ring scalar `z₀ : F` together with total-degree
bounds on the intermediate implicit-root summands. -/
theorem eval_paramRootPoly_spec {F : Type*} [CommRing F] {n d : ℕ}
    {H : MvPolynomial (Fin (n + 1)) F} (hH_deg : H.totalDegree ≤ d) (z₀ : F) :
    let h₁ := (specZeroPoly H).derivative
    let H_z₀ := MvPolynomial.shift (Fin.lastCases z₀ 0) H
    let R_w := 2 * d ^ 2 + 3 * d
    H_z₀.totalDegree ≤ d ∧
      (∀ m' ∈ Icc 1 (2 * d),
        (MvPolynomial.pderiv (Fin.last n) H_z₀ *
          (MvPolynomial.C (h₁.eval z₀) * MvPolynomial.X (Fin.last n) - H_z₀) ^ m').totalDegree ≤
          R_w) ∧
      MvPolynomial.C (h₁.eval z₀ ^ (2 * d + 1) * z₀) +
        truncateTotalDegree d (∑ m' ∈ Icc 1 (2 * d),
          MvPolynomial.C (h₁.eval z₀ ^ (2 * d - m')) *
            (lastVariableEquiv F n
              (MvPolynomial.pderiv (Fin.last n) H_z₀ *
                (MvPolynomial.C (h₁.eval z₀) * MvPolynomial.X (Fin.last n) - H_z₀) ^ m')).coeff
              (m' - 1)) =
        (paramRootPoly d H).eval (MvPolynomial.C z₀) := by
  intro h₁ H_z₀ R_w
  have hHz₀_deg : H_z₀.totalDegree ≤ d :=
    (Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le (fun _ => by total_degree) H).trans hH_deg
  have hrem_deg : (MvPolynomial.C (h₁.eval z₀) * MvPolynomial.X (Fin.last n) - H_z₀).totalDegree ≤
      d + 1 := by total_degree
  have hdH_deg : (MvPolynomial.pderiv (Fin.last n) H_z₀).totalDegree ≤ d := by
    rw [← polyHasseDerivLast_one]
    exact ((totalDegree_polyHasseDerivLast_le 1 H_z₀).trans (Nat.sub_le _ _)).trans hHz₀_deg
  refine ⟨hHz₀_deg, fun m' hm' => ?_, ?_⟩
  · have hpow := (totalDegree_pow _ m').trans (Nat.mul_le_mul_left m' hrem_deg)
    have hle := Nat.mul_le_mul_right (d + 1) (mem_Icc.mp hm').2
    refine (totalDegree_mul _ _).trans ?_
    dsimp only [R_w]; linarith
  · have hev_id := eval_paramRootPoly_map (L := F) hH_deg z₀
    dsimp only at hev_id
    rw [Algebra.algebraMap_self, Polynomial.map_id,
      show MvPolynomial.map (RingHom.id F) = RingHom.id _ from RingHom.ext MvPolynomial.map_id,
      Polynomial.map_id, MvPolynomial.map_id] at hev_id
    exact hev_id.symm

/-- Existence of valid affine preprocessing parameters and denominator-cleared `awPhiPoly` recovery
data for an irreducible divisor `h ∣ f` under `CharZeroOrGt F (4 * d ^ 2 + 2 * d + 3)`. -/
theorem exists_irreducible_preproc_data {F : Type*} [Field F] {n d : ℕ}
    (hchar : CharZeroOrGt F (4 * d ^ 2 + 2 * d + 3))
    {f h : MvPolynomial (Fin n) F} (hf0 : f ≠ 0) (hd : f.totalDegree ≤ d)
    (hh_irr : Irreducible h) (hh_dvd_f : h ∣ f) :
    ∃ (e : ℕ) (a b : Fin n → F) (c_m c_den : F),
      let m := h.totalDegree
      let P_f := preprocPoly a b f
      let H := polyHasseDerivLast (e - 1) P_f
      let h₀ := specZeroPoly (C c_m⁻¹ * preprocPoly a b h)
      let h₁ := (specZeroPoly H).derivative
      let D_z := (2 * d + 1) * d + 1
      let D_den := h₁ ^ (2 * d + 1)
      let Phi := awPhiPoly F m D_z
        (fun r => MvPolynomial.C (h₀.coeff r))
        (fun s => (paramRootPoly d H).coeff s)
        (fun s => MvPolynomial.C (D_den.coeff s))
      m ≤ d ∧ 1 ≤ e ∧ e ≤ d ∧ c_m ≠ 0 ∧ c_den ≠ 0 ∧
      P_f.totalDegree ≤ d ∧ H.totalDegree ≤ d ∧
      h₀.natDegree = m ∧ D_den.natDegree ≤ D_z ∧
      (Phi.coeff m).totalDegree ≤ d ^ 2 ∧
      MvPolynomial.shift (-b)
        (MvPolynomial.C ((-1 : F) ^ m * c_m * c_den⁻¹) *
          truncateTotalDegree d (Phi.coeff m)) = h := by
  classical
  have hm1 : 1 ≤ h.totalDegree := Nat.one_le_iff_ne_zero.mpr fun h0 =>
    hh_irr.not_isUnit ((isUnit_iff_totalDegree_eq_zero_of_ne_zero hh_irr.ne_zero).mpr h0)
  obtain ⟨e, q, he1, hed_mul, hq0, hndvd, hf_eq⟩ :=
    exists_pow_mul_not_dvd_of_irreducible hh_irr hf0 hh_dvd_f
  set m := h.totalDegree
  have hmd : m ≤ d := (Nat.le_mul_of_pos_left m he1).trans (hed_mul.trans hd)
  have hed : e ≤ d := (Nat.le_mul_of_pos_right e hm1).trans (hed_mul.trans hd)
  have hq_deg : q.totalDegree ≤ d := by
    have htot := hf_eq ▸ hd
    rw [MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero e hh_irr.ne_zero) hq0] at htot; omega
  have hd_bound : d ≤ 4 * d ^ 2 + 2 * d + 3 := by nlinarith
  have hpderiv : ∃ i₀ : Fin n, pderiv i₀ h ≠ 0 :=
    exists_pderiv_ne_zero_of_natCast_ne_zero hm1 fun k hk1 hkm =>
      hchar.natCast_ne_zero hk1 (hkm.trans (hmd.trans hd_bound))
  let S_fin : Finset F := univ.map (hchar.natNodes (r := 4 * d ^ 2 + 2 * d + 3) le_rfl)
  have hS_card : 2 * d * (d + d) + d + d < #S_fin := by
    rw [card_map, card_univ, Fintype.card_fin]; nlinarith
  obtain ⟨a, b, c_m, -, -, -, hc_m, hPh_mon, -, -, -, hspec_deg, hspec_sep, -, hspec_cop⟩ :=
    exists_valid_preproc_finset hh_irr hmd hq_deg hndvd hpderiv S_fin hS_card
  obtain ⟨hc_den_ne, hPhim_deg, hrec_h⟩ :=
    awPhiPoly_paramRootPoly_spec hd
      (hchar.natCast_ne_zero he1 (hed.trans hd_bound))
      (hchar.factorial_ne_zero (hmd.trans hd_bound))
      hf_eq hc_m hPh_mon hspec_deg hspec_sep hspec_cop
  have hPf_deg : (preprocPoly a b f).totalDegree ≤ d := (totalDegree_preprocPoly_le a b f).trans hd
  have hH_deg : (polyHasseDerivLast (e - 1) (preprocPoly a b f)).totalDegree ≤ d :=
    ((totalDegree_polyHasseDerivLast_le _ _).trans (Nat.sub_le _ _)).trans hPf_deg
  exact ⟨e, a, b, c_m, _, hmd, he1, hed, hc_m, hc_den_ne, hPf_deg, hH_deg, hspec_deg,
    natDegree_specZeroPoly_deriv_pow_le hH_deg, hPhim_deg, hrec_h⟩

end ParameterizedRoot

section SanityChecks

private example :
    let h : MvPolynomial (Fin 2) ℚ := X 0 - X 1
    let f : MvPolynomial (Fin 2) ℚ := h * (X 0 + X 1)
    ∃ (e : ℕ) (a b : Fin 2 → ℚ) (c_m c_den : ℚ),
      let H := polyHasseDerivLast (e - 1) (preprocPoly a b f)
      let h₀ := specZeroPoly (C c_m⁻¹ * preprocPoly a b h)
      let D_den := (specZeroPoly H).derivative ^ 5
      let Phi := awPhiPoly ℚ h.totalDegree 11
        (fun r => MvPolynomial.C (h₀.coeff r))
        (fun s => (paramRootPoly 2 H).coeff s)
        (fun s => MvPolynomial.C (D_den.coeff s))
      c_m ≠ 0 ∧ c_den ≠ 0 ∧
      MvPolynomial.shift (-b)
        (MvPolynomial.C ((-1 : ℚ) ^ h.totalDegree * c_m * c_den⁻¹) *
          truncateTotalDegree 2 (Phi.coeff h.totalDegree)) = h := by
  intro h f
  have hh0 : h ≠ 0 := fun h0 => by
    have := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℚ)) h0
    norm_num [h] at this
  have hh_deg : h.totalDegree = 1 := le_antisymm (by dsimp only [h]; total_degree) <| by
    have hcoeff : h.coeff (Finsupp.single (0 : Fin 2) 1) = 1 := by
      simp [h, coeff_X, Finsupp.single_eq_single_iff]
    have hle := le_totalDegree (mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero))
    rwa [Finsupp.sum_single_index rfl] at hle
  have hh_irr : Irreducible h :=
    ⟨(isUnit_iff_totalDegree_eq_zero_of_ne_zero hh0).not.mpr (by omega), fun u v huv => by
      have hu : u ≠ 0 := fun h0 => hh0 (by simp [huv, h0])
      have hv : v ≠ 0 := fun h0 => hh0 (by simp [huv, h0])
      have htot := huv ▸ hh_deg
      rw [MvPolynomial.totalDegree_mul_of_isDomain hu hv] at htot
      rcases (by omega : u.totalDegree = 0 ∨ v.totalDegree = 0) with h0 | h0
      · exact Or.inl ((isUnit_iff_totalDegree_eq_zero_of_ne_zero hu).mpr h0)
      · exact Or.inr ((isUnit_iff_totalDegree_eq_zero_of_ne_zero hv).mpr h0)⟩
  have hf0 : f ≠ 0 := fun h0 => by
    have := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℚ)) h0
    norm_num [f, h] at this
  have hf_deg : f.totalDegree ≤ 2 := (totalDegree_mul _ _).trans <| by
    have : (X (0 : Fin 2) + X 1 : MvPolynomial (Fin 2) ℚ).totalDegree ≤ 1 := by total_degree
    omega
  obtain ⟨e, a, b, c_m, c_den, -, -, -, hc_m, hc_den, -, -, -, -, -, hrec⟩ :=
    exists_irreducible_preproc_data (d := 2) (CharZeroOrGt.of_charZero ℚ _) hf0 hf_deg hh_irr
      (dvd_mul_right h _)
  exact ⟨e, a, b, c_m, c_den, hc_m, hc_den, hrec⟩

end SanityChecks

end Cslib.Circuits.Arithmetic
