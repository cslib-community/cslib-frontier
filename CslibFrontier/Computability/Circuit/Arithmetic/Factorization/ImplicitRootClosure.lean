/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Border
public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuitOps
public import CslibFrontier.Foundations.RingTheory.PowerSeries.MultivariateImplicitRoot
public import Mathlib.RingTheory.PowerSeries.Substitution

import CslibFrontier.Computability.Circuit.Arithmetic.FormulaInterpolation
import CslibFrontier.Foundations.Data.Polynomial.InterpolationCoeff
import CslibFrontier.Tactic.TotalDegree
import Mathlib.FieldTheory.Finite.Basic -- shake: keep
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure -- shake: keep
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Border Interpolation and Constant-Depth Closure for Implicit Power-Series Roots

This module formalizes univariate and bivariate border interpolation and constant-depth
polynomial-size closure for degree-truncated implicit power-series roots over arbitrary fields
with sufficiently many elements (and over infinite positive-characteristic extensions for roots
with multiplicity) inside `namespace Cslib.Circuits.Arithmetic`.

### Scope note

These results are original explicit-bound building blocks supporting the border-complexity and
constant-depth polynomial factorization closure milestones tracked in `#14351`; they do not claim
to formalize the full factorization theorems of [Bürgisser][Burgisser2004] or
[Chou, Kumar, and Solomon][ChouKumarSolomon2019], and primary-source locators in those references
are not verified here.

## Main definitions

* `Cslib.Circuits.Arithmetic.borderInterpWeight`,
  `Cslib.Circuits.Arithmetic.evalLaurentLastTwo`: border interpolation weights and Laurent
  specializations.
* `Cslib.Circuits.Arithmetic.implicitSeriesNodesFormula`,
  `Cslib.Circuits.Arithmetic.implicitSeriesNodesCircuit`: unified constant-depth constructors
  for truncated implicit power-series roots.

## Main results

* `Cslib.Circuits.Arithmetic.exists_powerSeries_borderInterp`,
  `Cslib.Circuits.Arithmetic.approximates_bivarBorderInterp`: univariate and bivariate border
  interpolation.
* `Cslib.Circuits.Arithmetic.exists_spFormula_implicit_root`,
  `Cslib.Circuits.Arithmetic.exists_spCircuit_implicit_root`: constant-depth closure of
  truncated simple implicit power-series roots over any field admitting sufficiently many distinct
  evaluation nodes.
* `Cslib.Circuits.Arithmetic.exists_spFormula_implicit_root_charP`,
  `Cslib.Circuits.Arithmetic.exists_spCircuit_implicit_root_charP`: positive-characteristic
  constant-depth closure of $\varphi^{p^\ell}$ over any infinite field extension (such as
  $\overline{\mathbb{F}}$).

## References

* [P. Bürgisser, *The complexity of factors of multivariate polynomials*][Burgisser2004].
* [C.-N. Chou, M. Kumar, and N. Solomon, *Closure results for polynomial
  factorization*][ChouKumarSolomon2019].
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial Cslib.RingTheory.PowerSeries Cslib.Circuits
open scoped _root_.PowerSeries LaurentSeries

/-! ### Border interpolation for formal power series and Laurent approximations -/

section BorderInterpolation

/-- Lagrange interpolation weights extracting the `d`-th coefficient in the border limit from
evaluations at `ε * nodes j` (`j : Fin (d + 1)`). -/
noncomputable def borderInterpWeight {F : Type*} [Field F] {d : ℕ}
    (nodes : Fin (d + 1) ↪ F) (j : Fin (d + 1)) : F :=
  (Lagrange.basis univ nodes j).coeff d

/-- Orthogonality of `borderInterpWeight` against low-degree monomials `nodes j ^ k` (`k ≤ d`). -/
theorem sum_borderInterpWeight_mul_pow {F : Type*} [Field F] {d : ℕ}
    (nodes : Fin (d + 1) ↪ F) {k : ℕ} (hk : k ≤ d) :
    ∑ j : Fin (d + 1), borderInterpWeight nodes j * nodes j ^ k =
      if k = d then 1 else 0 := by
  have hdeg : (Polynomial.X ^ k : Polynomial F).natDegree < #(univ : Finset (Fin (d + 1))) := by
    simp only [Polynomial.natDegree_X_pow, card_univ, Fintype.card_fin]
    omega
  have h := Lagrange.coeff_eq_sum_coeff_basis_smul_eval (K := F) (R := F)
    (s := univ) (v := nodes) nodes.injective.injOn hdeg d
  simpa [borderInterpWeight, Polynomial.coeff_X_pow, eq_comm] using h.symm

private theorem coeff_subst_C_mul_X {R : Type*} [CommRing R] (c : R) (f : R⟦X⟧) (k : ℕ) :
    PowerSeries.coeff k (f.subst (PowerSeries.C c * PowerSeries.X)) =
      c ^ k * PowerSeries.coeff k f := by
  have hb : _root_.PowerSeries.HasSubst (PowerSeries.C c * PowerSeries.X) :=
    _root_.PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [_root_.PowerSeries.coeff_subst' hb f k, finsum_eq_single _ k]
  · rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_self,
      mul_one, smul_eq_mul, mul_comm]
  · intro m hm
    rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      ite_eq_right hm.symm, mul_zero, smul_zero]

/-- Low-degree coefficients (`k ≤ d`) of `∑ j, borderInterpWeight nodes j • f(ε * nodes j)` vanish
for `k < d` and equal `coeff d f` at `k = d`. -/
theorem coeff_sum_borderInterp_subst {F R : Type*} [Field F] [CommRing R] [Algebra F R] {d : ℕ}
    (nodes : Fin (d + 1) ↪ F) (f : R⟦X⟧) {k : ℕ} (hk : k ≤ d) :
    PowerSeries.coeff k
      (∑ j : Fin (d + 1), borderInterpWeight nodes j •
        f.subst (PowerSeries.C (algebraMap F R (nodes j)) * PowerSeries.X)) =
      if k = d then PowerSeries.coeff d f else 0 := by
  rw [map_sum]
  have hterm (j : Fin (d + 1)) :
      PowerSeries.coeff k
        (borderInterpWeight nodes j •
          f.subst (PowerSeries.C (algebraMap F R (nodes j)) * PowerSeries.X)) =
        (borderInterpWeight nodes j * nodes j ^ k) • PowerSeries.coeff k f := by
    rw [PowerSeries.coeff_smul, coeff_subst_C_mul_X, ← map_pow, ← Algebra.smul_def, smul_smul]
  simp_rw [hterm, ← sum_smul, sum_borderInterpWeight_mul_pow nodes hk]
  split_ifs with hkd
  · subst hkd
    simp
  · simp

/-- **Univariate border interpolation for formal power series.**
Given `d + 1` distinct scalars `nodes : Fin (d + 1) ↪ F` and any formal power series `f ∈ R⟦X⟧` over
a commutative `F`-algebra `R`, there exists a remainder series `rem ∈ R⟦X⟧` such that
`∑ j, β_j • f(X * α_j) = C (coeff d f) * X ^ d + X ^ (d + 1) * rem`. -/
theorem exists_powerSeries_borderInterp {F R : Type*} [Field F] [CommRing R] [Algebra F R]
    {d : ℕ} (nodes : Fin (d + 1) ↪ F) (f : R⟦X⟧) :
    ∃ rem : R⟦X⟧,
      (∑ j : Fin (d + 1), borderInterpWeight nodes j •
        f.subst (PowerSeries.C (algebraMap F R (nodes j)) * PowerSeries.X)) =
      PowerSeries.C (PowerSeries.coeff d f) * PowerSeries.X ^ d +
        PowerSeries.X ^ (d + 1) * rem := by
  set S : R⟦X⟧ := ∑ j : Fin (d + 1), borderInterpWeight nodes j •
    f.subst (PowerSeries.C (algebraMap F R (nodes j)) * PowerSeries.X)
  have hdvd : PowerSeries.X ^ (d + 1) ∣ S - PowerSeries.C (PowerSeries.coeff d f) *
      PowerSeries.X ^ d := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro k hk
    rw [map_sub, coeff_sum_borderInterp_subst nodes f (Nat.le_of_lt_succ hk),
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero, sub_self]
  obtain ⟨rem, hrem⟩ := hdvd
  exact ⟨rem, by linear_combination hrem⟩

/-- Specialize the last two variables `(t, y)` of `H : MvPolynomial (Fin (n + 2)) K` to the Laurent
monomials `(ε * α, ε * β)` in `MvPolynomial (Fin n) K⸨X⸩`. -/
@[expose] noncomputable def evalLaurentLastTwo {K : Type*} [CommRing K] {n : ℕ} (α β : K) :
    MvPolynomial (Fin (n + 2)) K →+* MvPolynomial (Fin n) K⸨X⸩ :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp HahnSeries.C)
    (Fin.lastCases (MvPolynomial.C (HahnSeries.single 1 β))
      (Fin.lastCases (MvPolynomial.C (HahnSeries.single 1 α)) MvPolynomial.X))

@[simp] theorem evalLaurentLastTwo_C {K : Type*} [CommRing K] {n : ℕ} (α β c : K) :
    evalLaurentLastTwo (n := n) α β (C c) = C (HahnSeries.C c) := by
  simp [evalLaurentLastTwo]

@[simp] theorem evalLaurentLastTwo_X_last {K : Type*} [CommRing K] {n : ℕ} (α β : K) :
    evalLaurentLastTwo (n := n) α β (X (Fin.last (n + 1))) = C (HahnSeries.single 1 β) := by
  simp [evalLaurentLastTwo]

@[simp] theorem evalLaurentLastTwo_X_castSucc_last {K : Type*} [CommRing K] {n : ℕ} (α β : K) :
    evalLaurentLastTwo (n := n) α β (X (Fin.last n).castSucc) = C (HahnSeries.single 1 α) := by
  simp [evalLaurentLastTwo]

@[simp] theorem evalLaurentLastTwo_X_castSucc_castSucc {K : Type*} [CommRing K] {n : ℕ}
    (α β : K) (i : Fin n) :
    evalLaurentLastTwo (n := n) α β (X i.castSucc.castSucc) = X i := by
  simp [evalLaurentLastTwo]

/-- Action of `evalLaurentLastTwo α β` on
`rename (castSucc ∘ castSucc) p * t ^ a * y ^ b`. -/
theorem evalLaurentLastTwo_rename_mul_pow {K : Type*} [CommRing K] {n : ℕ}
    (α β : K) (a b : ℕ) (p : MvPolynomial (Fin n) K) :
    evalLaurentLastTwo α β
      (MvPolynomial.rename (Fin.castSucc ∘ Fin.castSucc) p *
        MvPolynomial.X (Fin.last n).castSucc ^ a *
        MvPolynomial.X (Fin.last (n + 1)) ^ b) =
    MvPolynomial.C (HahnSeries.single ((a : ℤ) + (b : ℤ)) (α ^ a * β ^ b)) *
      MvPolynomial.map HahnSeries.C p := by
  have hren : evalLaurentLastTwo α β (MvPolynomial.rename (Fin.castSucc ∘ Fin.castSucc) p) =
      MvPolynomial.map HahnSeries.C p := by
    have h : (evalLaurentLastTwo (K := K) (n := n) α β).comp
        (MvPolynomial.rename (Fin.castSucc ∘ Fin.castSucc) :
          MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin (n + 2)) K).toRingHom =
        MvPolynomial.map HahnSeries.C :=
      ringHom_ext (fun _ => by simp) (fun _ => by simp [Function.comp_apply])
    exact RingHom.congr_fun h p
  rw [map_mul, map_mul, hren, map_pow, map_pow, evalLaurentLastTwo_X_castSucc_last,
    evalLaurentLastTwo_X_last, ← C_pow, ← C_pow, HahnSeries.single_pow, HahnSeries.single_pow,
    nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, mul_assoc, ← map_mul,
    HahnSeries.single_mul_single, mul_comm]

/-- Bivariate border interpolation (`Approximates`).
Evaluating `H(x, t, y)` at `(t, y) = (ε * nodes₁ i, ε * nodes₂ j)` and taking the weighted double
sum with `ε ^ (-2 * r) * w₁ i * w₂ j` approximates `[t ^ r y ^ r] H` in
`MvPolynomial (Fin n) K⸨X⸩`. -/
theorem approximates_bivarBorderInterp {K : Type*} [Field K] {n r : ℕ}
    (nodes₁ nodes₂ : Fin (r + 1) ↪ K) (H : MvPolynomial (Fin (n + 2)) K) :
    Approximates
      (∑ ij : Fin (r + 1) × Fin (r + 1),
        MvPolynomial.C (HahnSeries.single (-(2 * r : ℤ))
          (borderInterpWeight nodes₁ ij.1 * borderInterpWeight nodes₂ ij.2)) *
        evalLaurentLastTwo (nodes₁ ij.1) (nodes₂ ij.2) H)
      (bivarLastCoeff r r H) := by
  let A' := max (H.degreeOf (Fin.last n).castSucc) r
  let B' := max (H.degreeOf (Fin.last (n + 1))) r
  have hH' := bivar_decomp_lastTwo H (A := A') (B := B') (le_max_left _ r) (le_max_left _ r)
  intro d i_ord hi_ord
  conv_lhs => rw [hH']
  simp_rw [map_sum, Finset.mul_sum, evalLaurentLastTwo_rename_mul_pow]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := univ) (t := range (A' + 1))]
  have hsingle_ab (b a : ℕ) :
      ((∑ x : Fin (r + 1) × Fin (r + 1),
        (MvPolynomial.C (HahnSeries.single (-(2 * r : ℤ))
            (borderInterpWeight nodes₁ x.1 * borderInterpWeight nodes₂ x.2)) *
          (MvPolynomial.C (HahnSeries.single ((a : ℤ) + (b : ℤ))
              (nodes₁ x.1 ^ a * nodes₂ x.2 ^ b)) *
            MvPolynomial.map HahnSeries.C (bivarLastCoeff a b H)))).coeff d).coeff i_ord =
      if b = r ∧ a = r then (if i_ord = 0 then (bivarLastCoeff r r H).coeff d else 0) else 0 := by
    have hsimp (x : Fin (r + 1) × Fin (r + 1)) :
        (MvPolynomial.C (HahnSeries.single (-(2 * r : ℤ))
            (borderInterpWeight nodes₁ x.1 * borderInterpWeight nodes₂ x.2)) *
          (MvPolynomial.C (HahnSeries.single ((a : ℤ) + (b : ℤ))
              (nodes₁ x.1 ^ a * nodes₂ x.2 ^ b)) *
            MvPolynomial.map HahnSeries.C (bivarLastCoeff a b H))).coeff d =
        HahnSeries.single.addMonoidHom ((a : ℤ) + (b : ℤ) - 2 * r)
          ((borderInterpWeight nodes₁ x.1 * nodes₁ x.1 ^ a) *
            (borderInterpWeight nodes₂ x.2 * nodes₂ x.2 ^ b) *
            (bivarLastCoeff a b H).coeff d) := by
      rw [← mul_assoc, ← map_mul, HahnSeries.single_mul_single, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_map, HahnSeries.C_apply, HahnSeries.single_mul_single]
      change HahnSeries.single _ _ = HahnSeries.single _ _
      rw [show -(2 * (r : ℤ)) + ((a : ℤ) + (b : ℤ)) + 0 = (a : ℤ) + (b : ℤ) - 2 * r by ring]
      congr 1
      ring
    rw [MvPolynomial.coeff_sum]
    simp_rw [hsimp]
    rw [← map_sum, ← Finset.sum_mul, Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum]
    change (HahnSeries.single ((a : ℤ) + (b : ℤ) - 2 * r) _).coeff i_ord = _
    by_cases ha_lt : a < r
    · rw [sum_borderInterpWeight_mul_pow nodes₁ ha_lt.le, ite_eq_right ha_lt.ne,
        zero_mul, zero_mul, HahnSeries.coeff_single]
      simp [ha_lt.ne]
    · by_cases hb_lt : b < r
      · rw [sum_borderInterpWeight_mul_pow nodes₂ hb_lt.le, ite_eq_right hb_lt.ne,
          mul_zero, zero_mul, HahnSeries.coeff_single]
        simp [hb_lt.ne]
      · by_cases hboth : b = r ∧ a = r
        · obtain ⟨hb_eq, ha_eq⟩ := hboth
          rw [hb_eq, ha_eq, ite_eq_left ⟨rfl, rfl⟩, sum_borderInterpWeight_mul_pow nodes₁ le_rfl,
            sum_borderInterpWeight_mul_pow nodes₂ le_rfl,
            show (r : ℤ) + (r : ℤ) - 2 * r = 0 by ring, HahnSeries.coeff_single]
          simp only [↓reduceIte, one_mul]
        · rw [ite_eq_right hboth, HahnSeries.coeff_single, ite_eq_right]
          omega
  rw [MvPolynomial.coeff_sum, HahnSeries.coeff_sum, Finset.sum_eq_single r]
  · rw [MvPolynomial.coeff_sum, HahnSeries.coeff_sum, Finset.sum_eq_single r]
    · rw [hsingle_ab r r, ite_eq_left ⟨rfl, rfl⟩]
    · intro a _ har
      rw [hsingle_ab r a, ite_eq_right fun h => har h.2]
    · intro hrA'
      exact False.elim (hrA' (mem_range_succ_iff.mpr (le_max_right _ r)))
  · intro b _ hbr
    rw [MvPolynomial.coeff_sum, HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun a _ => by rw [hsingle_ab b a, ite_eq_right fun h => hbr h.1]
  · intro hrB'
    exact False.elim (hrB' (mem_range_succ_iff.mpr (le_max_right _ r)))

end BorderInterpolation

/-! ### Constant-depth formula and circuit closure for truncated implicit roots -/

section ImplicitRootCircuits

private theorem le_nodes_bound (D q e M_max : ℕ) :
    D + 1 ≤ (D + q * e + 1) * (M_max + 1) + 1 := by
  have h1 : D + q * e + 1 ≤ (D + q * e + 1) * (M_max + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos M_max)
  omega

private theorem totalDegree_implicitTerm_le {K : Type*} [CommRing K] {n D q e M_max m : ℕ}
    (α : K) {p : MvPolynomial (Fin (n + 1)) K} (hD : p.totalDegree ≤ D) (hm : m ≤ M_max) :
    (polyHasseDerivLast q p *
        (MvPolynomial.C α * MvPolynomial.X (Fin.last n) ^ (q * e) - p) ^ m).totalDegree ≤
      (D + q * e + 1) * (M_max + 1) := by
  have hDy : (polyHasseDerivLast q p).totalDegree ≤ D :=
    ((totalDegree_polyHasseDerivLast_le q p).trans (Nat.sub_le _ _)).trans hD
  have hA : (MvPolynomial.C α * MvPolynomial.X (Fin.last n) ^ (q * e) - p).totalDegree ≤
      D + q * e := by total_degree
  have hpow : ((MvPolynomial.C α * MvPolynomial.X (Fin.last n) ^ (q * e) - p) ^ m).totalDegree ≤
      M_max * (D + q * e) :=
    (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left m hA).trans (Nat.mul_le_mul_right _ hm))
  refine (totalDegree_mul _ _).trans ?_
  have : (D + q * e + 1) * (M_max + 1) = M_max * (D + q * e) + M_max + D + q * e + 1 := by ring
  omega

private theorem subsetDegree_implicitRawSum_le {K : Type*} [CommRing K] {n D q e M_max : ℕ}
    (c : ℕ → K) (α : K) {p : MvPolynomial (Fin (n + 1)) K} (hD : p.totalDegree ≤ D) :
    ∀ s ∈ (∑ m ∈ range (M_max + 1),
      let z : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
      if z < 0 then 0
      else MvPolynomial.C (c m) *
        (lastVariableEquiv K n
          (polyHasseDerivLast q p *
            (MvPolynomial.C α * MvPolynomial.X (Fin.last n) ^ (q * e) - p) ^ m)).coeff
          z.toNat).support,
      subsetDegree univ s ≤ (D + q * e + 1) * (M_max + 1) := by
  intro s hs
  rw [subsetDegree_univ]
  refine (le_totalDegree hs).trans (totalDegree_finsetSum_le fun m hm => ?_)
  dsimp only
  split_ifs
  · simp
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_coeff_lastVariableEquiv_le _ _).trans
      (totalDegree_implicitTerm_le α hD (mem_range_succ_iff.mp hm))

/-- Unified `SPFormula` realizing the truncated Hasse implicit-root sum using a supplied
embedding of `(D + q * e + 1) * (M_max + 1) + 1` evaluation nodes in `K`. -/
noncomputable def implicitSeriesNodesFormula {K : Type*} [Field K] {n : ℕ}
    (q e M_max d D : ℕ) (c : ℕ → K) (α : K)
    (nodes : Fin ((D + q * e + 1) * (M_max + 1) + 1) ↪ K)
    (F_in : SPFormula K (n + 1)) : SPFormula K n :=
  let nodesD : Fin (D + 1) ↪ K :=
    (Fin.castLEEmb (le_nodes_bound D q e M_max)).trans nodes
  let Dy : SPFormula K (n + 1) := SPFormula.hasseDerivLastNodes nodesD q F_in
  let yPow : SPFormula K (n + 1) :=
    SPFormula.prodOn (range (q * e)) fun _ => .input (Fin.last n)
  let A : SPFormula K (n + 1) := SPFormula.add ![α, -1] ![yPow, F_in]
  let rawSum : SPFormula K n :=
    SPFormula.sumOn (range (M_max + 1)) c fun m =>
      let z : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
      if z < 0 then SPFormula.zero
      else
        SPFormula.coeffLastNodes nodes z.toNat
          (SPFormula.mul ![Dy, SPFormula.prodOn (range m) fun _ => A])
  SPFormula.subsetLowPartNodes nodes univ d rawSum

/-- Unified `SPCircuit` realizing the truncated Hasse implicit-root sum using a supplied
embedding of `(D + q * e + 1) * (M_max + 1) + 1` evaluation nodes in `K`. -/
noncomputable def implicitSeriesNodesCircuit {K : Type*} [Field K] {n : ℕ}
    (q e M_max d D : ℕ) (c : ℕ → K) (α : K)
    (nodes : Fin ((D + q * e + 1) * (M_max + 1) + 1) ↪ K)
    (C_in : SPCircuit K (n + 1)) : SPCircuit K n :=
  let nodesD : Fin (D + 1) ↪ K :=
    (Fin.castLEEmb (le_nodes_bound D q e M_max)).trans nodes
  let Dy : SPCircuit K (n + 1) := SPCircuit.hasseDerivLastNodes nodesD q C_in
  let yPow : SPCircuit K (n + 1) :=
    SPCircuit.prodOn (range (q * e)) fun _ => SPCircuit.input (Fin.last n)
  let A : SPCircuit K (n + 1) := SPCircuit.add ![α, -1] ![yPow, C_in]
  let rawSum : SPCircuit K n :=
    SPCircuit.sumOn (range (M_max + 1)) c fun m =>
      let z : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
      if z < 0 then SPCircuit.const 0
      else
        SPCircuit.coeffLastNodes nodes z.toNat
          (SPCircuit.mul ![Dy, SPCircuit.prodOn (range m) fun _ => A])
  SPCircuit.subsetLowPartNodes nodes univ d rawSum

/-- Correctness of `implicitSeriesNodesFormula`. -/
theorem polynomial_implicitSeriesNodesFormula {K : Type*} [Field K] {n : ℕ}
    (q e M_max d D : ℕ) (c : ℕ → K) (α : K)
    (nodes : Fin ((D + q * e + 1) * (M_max + 1) + 1) ↪ K)
    {F_in : SPFormula K (n + 1)} (hD : F_in.polynomial.totalDegree ≤ D) :
    (implicitSeriesNodesFormula q e M_max d D c α nodes F_in).polynomial =
      truncateTotalDegree d (∑ m ∈ range (M_max + 1),
        let z : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
        if z < 0 then 0
        else MvPolynomial.C (c m) *
          (lastVariableEquiv K n
            (polyHasseDerivLast q F_in.polynomial *
              (MvPolynomial.C α * MvPolynomial.X (Fin.last n) ^ (q * e) -
                F_in.polynomial) ^ m)).coeff z.toNat) := by
  set nodesD : Fin (D + 1) ↪ K := (Fin.castLEEmb (le_nodes_bound D q e M_max)).trans nodes
  set Dy := SPFormula.hasseDerivLastNodes nodesD q F_in
  set A := SPFormula.add ![α, -1]
    ![SPFormula.prodOn (range (q * e)) fun _ => .input (Fin.last n), F_in]
  have hDy : Dy.polynomial = polyHasseDerivLast q F_in.polynomial :=
    (lastVariableEquiv K n).injective <| by
      rw [SPFormula.lastVariableEquiv_hasseDerivLastNodes nodesD q
          ((degreeOf_le_totalDegree _ _).trans hD), lastVariableEquiv_polyHasseDerivLast]
  have hA : A.polynomial =
      MvPolynomial.C α * MvPolynomial.X (Fin.last n) ^ (q * e) - F_in.polynomial := by
    simp [A, SPFormula.polynomial_prodOn, Fin.sum_univ_two, sub_eq_add_neg]
  have hraw : (SPFormula.sumOn (range (M_max + 1)) c fun m =>
      let z : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
      if z < 0 then SPFormula.zero
      else SPFormula.coeffLastNodes nodes z.toNat
        (SPFormula.mul ![Dy, SPFormula.prodOn (range m) fun _ => A])).polynomial =
      ∑ m ∈ range (M_max + 1),
        let z : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
        if z < 0 then 0
        else MvPolynomial.C (c m) *
          (lastVariableEquiv K n
            (polyHasseDerivLast q F_in.polynomial *
              (MvPolynomial.C α * MvPolynomial.X (Fin.last n) ^ (q * e) -
                F_in.polynomial) ^ m)).coeff z.toNat := by
    rw [SPFormula.polynomial_sumOn]
    refine sum_congr rfl fun m hm => ?_
    dsimp only
    split_ifs
    · simp
    · have hprod : (SPFormula.mul ![Dy, SPFormula.prodOn (range m) fun _ => A]).polynomial =
          polyHasseDerivLast q F_in.polynomial *
            (MvPolynomial.C α * MvPolynomial.X (Fin.last n) ^ (q * e) - F_in.polynomial) ^ m := by
        simp [Fin.prod_univ_two, SPFormula.polynomial_prodOn, hDy, hA]
      rw [SPFormula.polynomial_coeffLastNodes nodes ((degreeOf_le_totalDegree _ _).trans
        (hprod ▸ totalDegree_implicitTerm_le α hD (mem_range_succ_iff.mp hm))), hprod]
  unfold implicitSeriesNodesFormula
  rw [SPFormula.polynomial_subsetLowPartNodes nodes univ
    (hraw.symm ▸ subsetDegree_implicitRawSum_le c α hD) d, subsetLowPart_univ, hraw]

/-- Correctness of `implicitSeriesNodesCircuit`. -/
theorem polynomial_implicitSeriesNodesCircuit {K : Type*} [Field K] {n : ℕ}
    (q e M_max d D : ℕ) (c : ℕ → K) (α : K)
    (nodes : Fin ((D + q * e + 1) * (M_max + 1) + 1) ↪ K)
    {C_in : SPCircuit K (n + 1)} (hD : C_in.polynomial.totalDegree ≤ D) :
    (implicitSeriesNodesCircuit q e M_max d D c α nodes C_in).polynomial =
      truncateTotalDegree d (∑ m ∈ range (M_max + 1),
        let z : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
        if z < 0 then 0
        else MvPolynomial.C (c m) *
          (lastVariableEquiv K n
            (polyHasseDerivLast q C_in.polynomial *
              (MvPolynomial.C α * MvPolynomial.X (Fin.last n) ^ (q * e) -
                C_in.polynomial) ^ m)).coeff z.toNat) := by
  set nodesD : Fin (D + 1) ↪ K := (Fin.castLEEmb (le_nodes_bound D q e M_max)).trans nodes
  set Dy := SPCircuit.hasseDerivLastNodes nodesD q C_in
  set A := SPCircuit.add ![α, -1]
    ![SPCircuit.prodOn (range (q * e)) fun _ => SPCircuit.input (Fin.last n), C_in]
  have hDy : Dy.polynomial = polyHasseDerivLast q C_in.polynomial :=
    (lastVariableEquiv K n).injective <| by
      rw [SPCircuit.lastVariableEquiv_hasseDerivLastNodes nodesD q
          ((degreeOf_le_totalDegree _ _).trans hD), lastVariableEquiv_polyHasseDerivLast]
  have hA : A.polynomial =
      MvPolynomial.C α * MvPolynomial.X (Fin.last n) ^ (q * e) - C_in.polynomial := by
    simp [A, SPCircuit.polynomial_prodOn, Fin.sum_univ_two, sub_eq_add_neg]
  have hraw : (SPCircuit.sumOn (range (M_max + 1)) c fun m =>
      let z : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
      if z < 0 then SPCircuit.const 0
      else SPCircuit.coeffLastNodes nodes z.toNat
        (SPCircuit.mul ![Dy, SPCircuit.prodOn (range m) fun _ => A])).polynomial =
      ∑ m ∈ range (M_max + 1),
        let z : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
        if z < 0 then 0
        else MvPolynomial.C (c m) *
          (lastVariableEquiv K n
            (polyHasseDerivLast q C_in.polynomial *
              (MvPolynomial.C α * MvPolynomial.X (Fin.last n) ^ (q * e) -
                C_in.polynomial) ^ m)).coeff z.toNat := by
    rw [SPCircuit.polynomial_sumOn]
    refine sum_congr rfl fun m hm => ?_
    dsimp only
    split_ifs
    · simp
    · have hprod : (SPCircuit.mul ![Dy, SPCircuit.prodOn (range m) fun _ => A]).polynomial =
          polyHasseDerivLast q C_in.polynomial *
            (MvPolynomial.C α * MvPolynomial.X (Fin.last n) ^ (q * e) - C_in.polynomial) ^ m := by
        simp [Fin.prod_univ_two, SPCircuit.polynomial_prodOn, hDy, hA]
      rw [SPCircuit.polynomial_coeffLastNodes nodes ((degreeOf_le_totalDegree _ _).trans
        (hprod ▸ totalDegree_implicitTerm_le α hD (mem_range_succ_iff.mp hm))), hprod]
  unfold implicitSeriesNodesCircuit
  rw [SPCircuit.polynomial_subsetLowPartNodes nodes univ
    (hraw.symm ▸ subsetDegree_implicitRawSum_le c α hD) d, subsetLowPart_univ, hraw]

/-- Product-depth bound for `implicitSeriesNodesFormula`. -/
theorem productDepth_implicitSeriesNodesFormula_le {K : Type*} [Field K] {n : ℕ}
    (q e M_max d D : ℕ) (c : ℕ → K) (α : K)
    (nodes : Fin ((D + q * e + 1) * (M_max + 1) + 1) ↪ K)
    (F_in : SPFormula K (n + 1)) :
    (implicitSeriesNodesFormula q e M_max d D c α nodes F_in).productDepth ≤
      F_in.productDepth + 3 := by
  unfold implicitSeriesNodesFormula
  refine (SPFormula.productDepth_subsetLowPartNodes_le _ _ _ _).trans ?_
  refine SPFormula.productDepth_sumOn_le _ fun m _ => ?_
  dsimp only
  split_ifs
  · simp
  · refine (SPFormula.productDepth_coeffLastNodes_le _ _ _).trans ?_
    rw [SPFormula.productDepth_mul]
    refine Nat.add_le_add_right ?_ 1
    refine Finset.sup_le (Fin.forall_fin_two.mpr ⟨fun _ => ?_, fun _ => ?_⟩)
    · dsimp only [Matrix.cons_val_zero]
      exact (SPFormula.productDepth_hasseDerivLastNodes_le _ _ _).trans (by omega)
    · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      refine SPFormula.productDepth_prodOn_le (p := F_in.productDepth + 1) fun _ _ => ?_
      rw [SPFormula.productDepth_add]
      refine Finset.sup_le (Fin.forall_fin_two.mpr ⟨fun _ => ?_, fun _ => ?_⟩)
      · dsimp only [Matrix.cons_val_zero]
        exact (SPFormula.productDepth_prodOn_le (p := 0) fun _ _ => le_rfl).trans (by omega)
      · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        omega

/-- Node-count bound for `implicitSeriesNodesFormula`. -/
theorem nodeCount_implicitSeriesNodesFormula_le {K : Type*} [Field K] {n : ℕ}
    (q e M_max d D : ℕ) (c : ℕ → K) (α : K)
    (nodes : Fin ((D + q * e + 1) * (M_max + 1) + 1) ↪ K)
    (F_in : SPFormula K (n + 1)) :
    (implicitSeriesNodesFormula q e M_max d D c α nodes F_in).nodeCount ≤
      24 * ((D + q * e + 1) * (M_max + 1) + 2) ^ 5 * F_in.nodeCount := by
  have h1_mul : D + q * e + 1 ≤ (D + q * e + 1) * (M_max + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos M_max)
  have h2_mul : M_max + 1 ≤ (D + q * e + 1) * (M_max + 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  let R0 := (D + q * e + 1) * (M_max + 1) + 2
  have hF1 : 1 ≤ F_in.nodeCount := Formula.nodeCount_pos F_in
  have hR_bds : D + 2 ≤ R0 ∧ q * e + 1 ≤ R0 ∧ M_max + 1 ≤ R0 ∧
      (D + q * e + 1) * (M_max + 1) + 1 ≤ R0 ∧ 3 ≤ R0 := by omega
  change (implicitSeriesNodesFormula q e M_max d D c α nodes F_in).nodeCount ≤
    24 * R0 ^ 5 * F_in.nodeCount
  generalize (R0 : ℕ) = R at hR_bds ⊢
  obtain ⟨hDR, hqeR, hMR, hnodes_le, hR3⟩ := hR_bds
  let nodesD : Fin (D + 1) ↪ K := (Fin.castLEEmb (le_nodes_bound D q e M_max)).trans nodes
  let Dy := SPFormula.hasseDerivLastNodes nodesD q F_in
  let yPow := SPFormula.prodOn (range (q * e)) fun _ => (Formula.input (Fin.last n) : SPFormula K _)
  let A := SPFormula.add ![α, -1] ![yPow, F_in]
  have hDy : Dy.nodeCount ≤ 3 * R * F_in.nodeCount :=
    (SPFormula.nodeCount_hasseDerivLastNodes_le nodesD q F_in).trans (by nlinarith)
  have hA : A.nodeCount ≤ 2 * R * F_in.nodeCount := by
    have ha_eq : A.nodeCount = q * e + 1 + F_in.nodeCount + 1 := by
      simp [A, yPow, SPFormula.add, Formula.nodeCount_gate, Fin.sum_univ_two,
        SPFormula.nodeCount_prodOn]
    nlinarith
  have hterm : ∀ m ∈ range (M_max + 1),
      (let z : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
        if z < 0 then (SPFormula.zero : SPFormula K n)
        else SPFormula.coeffLastNodes nodes z.toNat
          (SPFormula.mul ![Dy, SPFormula.prodOn (range m) fun _ => A])).nodeCount ≤
      6 * R ^ 3 * F_in.nodeCount := by
    intro m hm
    have hmR : m ≤ R := (mem_range_succ_iff.mp hm).trans (by omega)
    dsimp only
    split_ifs
    · simp only [SPFormula.zero, Formula.nodeCount_gate, univ_eq_empty, sum_empty, zero_add]
      nlinarith [Nat.one_le_pow 3 R (by omega)]
    · refine (SPFormula.nodeCount_coeffLastNodes_le _ _ _).trans ?_
      have hmul_nc : (SPFormula.mul ![Dy, SPFormula.prodOn (range m) fun _ => A]).nodeCount ≤
          5 * R ^ 2 * F_in.nodeCount := by
        rw [SPFormula.mul, Formula.nodeCount_gate, Fin.sum_univ_two]
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [SPFormula.nodeCount_prodOn, sum_const, card_range, smul_eq_mul]
        nlinarith [Nat.mul_le_mul hmR hA]
      nlinarith [Nat.mul_le_mul hnodes_le hmul_nc, Nat.one_le_pow 3 R (by omega)]
  unfold implicitSeriesNodesFormula
  refine (SPFormula.nodeCount_subsetLowPartNodes_le _ _ _ _).trans ?_
  rw [SPFormula.nodeCount_sumOn]
  have hs : (∑ m ∈ range (M_max + 1),
      (let z : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
        if z < 0 then (SPFormula.zero : SPFormula K n)
        else SPFormula.coeffLastNodes nodes z.toNat
          (SPFormula.mul ![Dy, SPFormula.prodOn (range m) fun _ => A])).nodeCount) ≤
      6 * R ^ 4 * F_in.nodeCount :=
    ((sum_le_sum hterm).trans_eq (by rw [sum_const, card_range, smul_eq_mul])).trans
      ((Nat.mul_le_mul_right _ hMR).trans_eq (by ring))
  have hsum : (∑ m ∈ range (M_max + 1),
      (let z : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
        if z < 0 then (SPFormula.zero : SPFormula K n)
        else SPFormula.coeffLastNodes nodes z.toNat
          (SPFormula.mul ![Dy, SPFormula.prodOn (range m) fun _ => A])).nodeCount) + 1 ≤
      7 * R ^ 4 * F_in.nodeCount := by
    nlinarith [Nat.one_le_pow 4 R (by omega)]
  nlinarith [Nat.mul_le_mul (Nat.mul_le_mul_left 3 hnodes_le) hsum, Nat.one_le_pow 5 R (by omega)]

/-- Product-depth bound for `implicitSeriesNodesCircuit`. -/
theorem productDepth_implicitSeriesNodesCircuit_le {K : Type*} [Field K] {n : ℕ}
    (q e M_max d D : ℕ) (c : ℕ → K) (α : K)
    (nodes : Fin ((D + q * e + 1) * (M_max + 1) + 1) ↪ K)
    (C_in : SPCircuit K (n + 1)) :
    (implicitSeriesNodesCircuit q e M_max d D c α nodes C_in).productDepth ≤
      C_in.productDepth + 3 := by
  unfold implicitSeriesNodesCircuit
  refine (SPCircuit.productDepth_subsetLowPartNodes_le _ _ _ _).trans ?_
  refine SPCircuit.productDepth_sumOn_le _ fun m _ => ?_
  dsimp only
  split_ifs
  · simp
  · refine (SPCircuit.productDepth_coeffLastNodes_le _ _ _).trans ?_
    refine SPCircuit.productDepth_mul_le _ (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · dsimp only [Matrix.cons_val_zero]
      exact (SPCircuit.productDepth_hasseDerivLastNodes_le _ _ _).trans (by omega)
    · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      refine SPCircuit.productDepth_prodOn_le (Δ := C_in.productDepth + 1) fun _ _ => ?_
      refine SPCircuit.productDepth_add_le _ _ (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · dsimp only [Matrix.cons_val_zero]
        exact (SPCircuit.productDepth_prodOn_le (Δ := 0)
          fun _ _ => (SPCircuit.productDepth_input _).le).trans (by omega)
      · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        omega

/-- Total-depth bound for `implicitSeriesNodesCircuit`. -/
theorem depth_implicitSeriesNodesCircuit_le {K : Type*} [Field K] {n : ℕ}
    (q e M_max d D : ℕ) (c : ℕ → K) (α : K)
    (nodes : Fin ((D + q * e + 1) * (M_max + 1) + 1) ↪ K)
    (C_in : SPCircuit K (n + 1)) :
    (implicitSeriesNodesCircuit q e M_max d D c α nodes C_in).depth ≤
      C_in.depth + 11 := by
  unfold implicitSeriesNodesCircuit
  refine (SPCircuit.depth_subsetLowPartNodes_le _ _ _ _).trans ?_
  refine (Nat.add_le_add_right (m := C_in.depth + 8) ?_ 3).trans (by omega)
  refine SPCircuit.depth_sumOn_le (D := C_in.depth + 7) _ fun m _ => ?_
  dsimp only
  split_ifs
  · rw [SPCircuit.depth_const]
    omega
  · refine (SPCircuit.depth_coeffLastNodes_le _ _ _).trans ?_
    refine (Nat.add_le_add_right (m := C_in.depth + 5) ?_ 2).trans (by omega)
    refine SPCircuit.depth_mul_le (D := C_in.depth + 4) _ (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · dsimp only [Matrix.cons_val_zero]
      exact (SPCircuit.depth_hasseDerivLastNodes_le _ _ _).trans (by omega)
    · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      refine SPCircuit.depth_prodOn_le (D := C_in.depth + 3) fun _ _ => ?_
      refine SPCircuit.depth_add_le (D := C_in.depth + 2) _ _ (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · dsimp only [Matrix.cons_val_zero]
        refine (SPCircuit.depth_prodOn_le (D := 0) fun _ _ => ?_).trans (by omega)
        rw [SPCircuit.depth_input]
      · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        omega

/-- Wire-size bound for `implicitSeriesNodesCircuit`. -/
theorem wireSize_implicitSeriesNodesCircuit_le {K : Type*} [Field K] {n : ℕ}
    (q e M_max d D : ℕ) (c : ℕ → K) (α : K)
    (nodes : Fin ((D + q * e + 1) * (M_max + 1) + 1) ↪ K)
    (C_in : SPCircuit K (n + 1)) :
    (implicitSeriesNodesCircuit q e M_max d D c α nodes C_in).wireSize ≤
      24 * ((D + q * e + 1) * (M_max + 1) + n + 3) ^ 6 * C_in.wireSize := by
  have h1_mul : D + q * e + 1 ≤ (D + q * e + 1) * (M_max + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos M_max)
  have h2_mul : M_max + 1 ≤ (D + q * e + 1) * (M_max + 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  let R0 := (D + q * e + 1) * (M_max + 1) + n + 3
  have hW1 : 1 ≤ C_in.wireSize := SPCircuit.wireSize_pos C_in
  have hR_bds : n + 2 ≤ R0 ∧ 3 ≤ R0 ∧ D + 1 ≤ R0 ∧ q * e ≤ R0 ∧ M_max + 1 ≤ R0 ∧
      (D + q * e + 1) * (M_max + 1) + 1 ≤ R0 := by omega
  change (implicitSeriesNodesCircuit q e M_max d D c α nodes C_in).wireSize ≤
    24 * R0 ^ 6 * C_in.wireSize
  generalize (R0 : ℕ) = R at hR_bds ⊢
  obtain ⟨hnR, hR3, hDR, hqeR, hMR, hnodes_le⟩ := hR_bds
  have hR_pow (k : ℕ) (hk : 2 ≤ k) : 3 * R ≤ R ^ k * C_in.wireSize := by
    have h2 : 3 * R ≤ R ^ (k - 1) * R :=
      Nat.mul_le_mul_right R (hR3.trans (Nat.le_self_pow (by omega) R))
    rw [← pow_succ, Nat.sub_add_cancel (by omega)] at h2
    exact h2.trans (Nat.le_mul_of_pos_right _ hW1)
  unfold implicitSeriesNodesCircuit
  dsimp only
  set Dy := SPCircuit.hasseDerivLastNodes
    ((Fin.castLEEmb (le_nodes_bound D q e M_max)).trans nodes) q C_in
  set yPow := SPCircuit.prodOn (range (q * e)) fun _ =>
    (SPCircuit.input (Fin.last n) : SPCircuit K (n + 1))
  set A := SPCircuit.add ![α, -1] ![yPow, C_in]
  have hDy : Dy.wireSize ≤ 8 * R ^ 3 * C_in.wireSize := by
    have h1 := SPCircuit.wireSize_hasseDerivLastNodes_le
      ((Fin.castLEEmb (le_nodes_bound D q e M_max)).trans nodes) q C_in
    have hstep : C_in.wireSize + 6 * (n + 2) ^ 2 ≤ 7 * R ^ 2 * C_in.wireSize := by
      nlinarith [Nat.pow_le_pow_left hnR 2, Nat.one_le_pow 2 R (by omega)]
    nlinarith [Nat.mul_le_mul hDR hstep, hR_pow 3 (by omega)]
  have hA : A.wireSize ≤ 4 * R ^ 2 * C_in.wireSize := by
    have hyPow : yPow.wireSize ≤ 2 * R ^ 2 := by
      have h1 := SPCircuit.wireSize_prodOn_le (range (q * e))
        (fun _ => (SPCircuit.input (Fin.last n) : SPCircuit K (n + 1)))
      simp only [SPCircuit.wireSize_input, sum_const, card_range, smul_eq_mul] at h1
      nlinarith [Nat.mul_le_mul hqeR (by omega : n + 1 ≤ R)]
    have h1 := SPCircuit.wireSize_add_le ![α, -1] ![yPow, C_in]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    nlinarith [Nat.one_le_pow 2 R (by omega)]
  have hterm : ∀ m ∈ range (M_max + 1),
      (let z : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
        if z < 0 then (SPCircuit.const 0 : SPCircuit K n)
        else SPCircuit.coeffLastNodes nodes z.toNat
          (SPCircuit.mul ![Dy, SPCircuit.prodOn (range m) fun _ => A])).wireSize ≤
      16 * R ^ 4 * C_in.wireSize := by
    intro m hm
    have hmR : m ≤ R := (mem_range_succ_iff.mp hm).trans (by omega)
    dsimp only
    split_ifs
    · rw [SPCircuit.wireSize_const]
      linarith [hR_pow 4 (by omega)]
    · refine (SPCircuit.wireSize_coeffLastNodes_le _ _ _).trans ?_
      have hprodA : (SPCircuit.prodOn (range m) fun _ => A).wireSize ≤
          5 * R ^ 3 * C_in.wireSize := by
        refine (SPCircuit.wireSize_prodOn_le _ _).trans ?_
        have hsA : ∑ _i ∈ range m, A.wireSize ≤ 4 * R ^ 3 * C_in.wireSize :=
          ((sum_le_sum fun _ _ => hA).trans_eq (by rw [sum_const, card_range, smul_eq_mul])).trans
            ((Nat.mul_le_mul_right _ hmR).trans_eq (by ring))
        rw [card_range]
        linarith [hR_pow 3 (by omega)]
      have hmulC := SPCircuit.wireSize_mul_le ![Dy, SPCircuit.prodOn (range m) fun _ => A]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hmulC
      have hinner : (SPCircuit.mul ![Dy, SPCircuit.prodOn (range m) fun _ => A]).wireSize +
          (n + 1) ^ 2 + n ≤ 15 * R ^ 3 * C_in.wireSize := by
        have h2 : (n + 1) ^ 2 + n ≤ R ^ 3 * C_in.wireSize := by
          have : (n + 1) ^ 2 + n ≤ 2 * R ^ 2 := by
            nlinarith [Nat.pow_le_pow_left (by omega : n + 1 ≤ R) 2]
          nlinarith [Nat.mul_le_mul_right (R ^ 2) (by omega : 2 ≤ R),
            Nat.mul_le_mul_left (R ^ 3) hW1]
        linarith [hR_pow 3 (by omega)]
      nlinarith [Nat.mul_le_mul hnodes_le hinner, hR_pow 4 (by omega)]
  refine (SPCircuit.wireSize_subsetLowPartNodes_le _ _ _ _).trans ?_
  have hraw : (SPCircuit.sumOn (range (M_max + 1)) c fun m =>
      let z : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
      if z < 0 then SPCircuit.const 0
      else SPCircuit.coeffLastNodes nodes z.toNat
        (SPCircuit.mul ![Dy, SPCircuit.prodOn (range m) fun _ => A])).wireSize ≤
      17 * R ^ 5 * C_in.wireSize := by
    refine (SPCircuit.wireSize_sumOn_le _ _ _).trans ?_
    have hs : ∑ m ∈ range (M_max + 1), _ ≤ 16 * R ^ 5 * C_in.wireSize :=
      ((sum_le_sum hterm).trans_eq (by rw [sum_const, card_range, smul_eq_mul])).trans
        ((Nat.mul_le_mul_right _ hMR).trans_eq (by ring))
    rw [card_range]
    linarith [hR_pow 5 (by omega)]
  have h4 : 4 * (n + 1) ^ 2 ≤ 4 * R ^ 5 * C_in.wireSize :=
    ((Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)).trans
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by omega) (by omega)))).trans
      ((mul_one _).symm.le.trans (Nat.mul_le_mul_left _ hW1))
  have hmul_out := Nat.mul_le_mul hnodes_le
    (show _ + 4 * (n + 1) ^ 2 ≤ 21 * R ^ 5 * C_in.wireSize by linarith)
  nlinarith [hmul_out, hR_pow 6 (by omega)]

private theorem sum_implicit_root_simple_eq {F : Type*} [Field F] {n : ℕ} (d : ℕ)
    (P : MvPolynomial (Fin (n + 1)) F) (α : F) :
    (∑ m ∈ range (2 * d + 1),
        let z : ℤ := ((1 : ℕ) : ℤ) * (((1 : ℕ) : ℤ) * ((m : ℤ) + 1) - 2)
        if z < 0 then (0 : MvPolynomial (Fin n) F)
        else MvPolynomial.C ((α ^ (m + 1))⁻¹) *
          (lastVariableEquiv F n
            (MvPolynomial.pderiv (Fin.last n) P *
              (MvPolynomial.C α * MvPolynomial.X (Fin.last n) ^ (1 * 1) - P) ^ m)).coeff z.toNat) =
      ∑ m ∈ Icc 1 (2 * d), MvPolynomial.C ((α ^ (m + 1))⁻¹) *
        (lastVariableEquiv F n
          (MvPolynomial.pderiv (Fin.last n) P *
            (MvPolynomial.C α * MvPolynomial.X (Fin.last n) - P) ^ m)).coeff (m - 1) := by
  have hrange : range (2 * d + 1) = insert 0 (Icc 1 (2 * d)) := by
    ext m
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp)]
  refine (add_eq_right.mpr (by norm_num)).trans ?_
  refine sum_congr rfl fun m hm => ?_
  have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
  have hz_nn : ¬ (((1 : ℕ) : ℤ) * (((1 : ℕ) : ℤ) * ((m : ℤ) + 1) - 2) < 0) := by omega
  have hz_nat : (((1 : ℕ) : ℤ) * (((1 : ℕ) : ℤ) * ((m : ℤ) + 1) - 2)).toNat = m - 1 := by omega
  rw [ite_eq_right hz_nn, hz_nat, mul_one, pow_one]

/-- Constant-depth `SPFormula` closure for simple implicit power-series roots over any field
admitting `(D + 2) * (2 * d + 1) + 1` distinct evaluation nodes. -/
theorem exists_spFormula_implicit_root {F : Type*} [Field F] {n d D : ℕ}
    (nodes : Fin ((D + 2) * (2 * d + 1) + 1) ↪ F)
    (F_in : SPFormula F (n + 1)) (hD : F_in.polynomial.totalDegree ≤ D)
    {φ : MvPowerSeries (Fin n) F}
    (hφ0 : MvPowerSeries.constantCoeff φ = 0)
    (hroot : MvPolynomial.aeval (Fin.lastCases φ MvPowerSeries.X) F_in.polynomial = 0)
    (hα : MvPolynomial.constantCoeff (MvPolynomial.pderiv (Fin.last n) F_in.polynomial) ≠ 0) :
    ∃ F_out : SPFormula F n,
      F_out.polynomial = MvPowerSeries.truncTotal (d + 1) φ ∧
      F_out.productDepth ≤ F_in.productDepth + 3 ∧
      F_out.nodeCount ≤ 24 * ((D + 2) * (2 * d + 1) + 2) ^ 5 * F_in.nodeCount := by
  let α : F := MvPolynomial.constantCoeff (MvPolynomial.pderiv (Fin.last n) F_in.polynomial)
  let nodes' : Fin ((D + 1 * 1 + 1) * (2 * d + 1) + 1) ↪ F :=
    (Fin.castLEEmb (by simp only [mul_one]; exact le_rfl)).trans nodes
  let c : ℕ → F := fun m => (α ^ (m + 1))⁻¹
  refine ⟨implicitSeriesNodesFormula 1 1 (2 * d) d D c α nodes' F_in, ?_,
    productDepth_implicitSeriesNodesFormula_le 1 1 (2 * d) d D c α nodes' F_in,
    by simpa using nodeCount_implicitSeriesNodesFormula_le 1 1 (2 * d) d D c α nodes' F_in⟩
  rw [polynomial_implicitSeriesNodesFormula 1 1 (2 * d) d D c α nodes' hD,
    truncTotal_implicit_root_eq_sum hφ0 hroot rfl hα (d := d) (N := 2 * d) le_rfl,
    polyHasseDerivLast_one]
  exact congrArg (truncateTotalDegree d) (sum_implicit_root_simple_eq d F_in.polynomial α)

/-- Constant-depth `SPCircuit` closure for simple implicit power-series roots over any field
admitting `(D + 2) * (2 * d + 1) + 1` distinct evaluation nodes. -/
theorem exists_spCircuit_implicit_root {F : Type*} [Field F] {n d D : ℕ}
    (nodes : Fin ((D + 2) * (2 * d + 1) + 1) ↪ F)
    (C_in : SPCircuit F (n + 1)) (hD : C_in.polynomial.totalDegree ≤ D)
    {φ : MvPowerSeries (Fin n) F}
    (hφ0 : MvPowerSeries.constantCoeff φ = 0)
    (hroot : MvPolynomial.aeval (Fin.lastCases φ MvPowerSeries.X) C_in.polynomial = 0)
    (hα : MvPolynomial.constantCoeff (MvPolynomial.pderiv (Fin.last n) C_in.polynomial) ≠ 0) :
    ∃ C_out : SPCircuit F n,
      C_out.polynomial = MvPowerSeries.truncTotal (d + 1) φ ∧
      C_out.productDepth ≤ C_in.productDepth + 3 ∧
      C_out.depth ≤ C_in.depth + 11 ∧
      C_out.wireSize ≤ 24 * ((D + 2) * (2 * d + 1) + n + 3) ^ 6 * C_in.wireSize := by
  let α : F := MvPolynomial.constantCoeff (MvPolynomial.pderiv (Fin.last n) C_in.polynomial)
  let nodes' : Fin ((D + 1 * 1 + 1) * (2 * d + 1) + 1) ↪ F :=
    (Fin.castLEEmb (by simp only [mul_one]; exact le_rfl)).trans nodes
  let c : ℕ → F := fun m => (α ^ (m + 1))⁻¹
  refine ⟨implicitSeriesNodesCircuit 1 1 (2 * d) d D c α nodes' C_in, ?_,
    productDepth_implicitSeriesNodesCircuit_le 1 1 (2 * d) d D c α nodes' C_in,
    depth_implicitSeriesNodesCircuit_le 1 1 (2 * d) d D c α nodes' C_in,
    by simpa using wireSize_implicitSeriesNodesCircuit_le 1 1 (2 * d) d D c α nodes' C_in⟩
  rw [polynomial_implicitSeriesNodesCircuit 1 1 (2 * d) d D c α nodes' hD,
    truncTotal_implicit_root_eq_sum hφ0 hroot rfl hα (d := d) (N := 2 * d) le_rfl,
    polyHasseDerivLast_one]
  exact congrArg (truncateTotalDegree d) (sum_implicit_root_simple_eq d C_in.polynomial α)

/-- Positive-characteristic constant-depth `SPFormula` closure for implicit roots with
multiplicity over any infinite extension `L / F` (e.g. `AlgebraicClosure F`). -/
theorem exists_spFormula_implicit_root_charP {F L : Type*} [Field F] {p : ℕ} [CharP F p]
    (hp : 0 < p) [Field L] [Infinite L] [Algebra F L] {n d D ℓ e : ℕ}
    (hpe : Nat.Coprime p e)
    (F_in : SPFormula F (n + 1)) (hD : F_in.polynomial.totalDegree ≤ D)
    {Q : MvPowerSeries (Fin (n + 1)) L} {φ : MvPowerSeries (Fin n) L}
    (hφ0 : MvPowerSeries.constantCoeff φ = 0)
    (hQ0 : MvPowerSeries.constantCoeff Q ≠ 0)
    (hfac : ((MvPolynomial.map (algebraMap F L) F_in.polynomial) : MvPowerSeries (Fin (n + 1)) L) =
      (MvPowerSeries.X (Fin.last n) - MvPowerSeries.rename Fin.castSucc φ) ^ (p ^ ℓ * e) * Q) :
    ∃ F_out : SPFormula L n,
      F_out.polynomial = MvPowerSeries.truncTotal (d + 1) (φ ^ (p ^ ℓ)) ∧
      F_out.productDepth ≤ F_in.productDepth + 3 ∧
      F_out.nodeCount ≤
        24 * ((D + p ^ ℓ * e + 1) * (2 * e * (d + p ^ ℓ) + 1) + 2) ^ 5 * F_in.nodeCount := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
  have hFL_deg : (F_in.mapScalars (algebraMap F L)).polynomial.totalDegree ≤ D :=
    SPFormula.polynomial_mapScalars (algebraMap F L) F_in ▸ (totalDegree_map_le _ _).trans hD
  let α : L := MvPowerSeries.constantCoeff Q
  refine ⟨implicitSeriesNodesFormula (p ^ ℓ) e (2 * e * (d + p ^ ℓ)) d D
      (fun m => (e : L)⁻¹ * (α ^ (m + 1))⁻¹) α (Fin.valEmbedding.trans (Infinite.natEmbedding L))
      (F_in.mapScalars (algebraMap F L)),
    ?_,
    (productDepth_implicitSeriesNodesFormula_le _ _ _ _ _ _ _ _ _).trans (by simp),
    (nodeCount_implicitSeriesNodesFormula_le _ _ _ _ _ _ _ _ _).trans (by simp)⟩
  rw [polynomial_implicitSeriesNodesFormula (p ^ ℓ) e (2 * e * (d + p ^ ℓ)) d D _ α _ hFL_deg,
    SPFormula.polynomial_mapScalars]
  exact (truncTotal_implicit_root_charP_eq_sum hp hpe hφ0 rfl hQ0 hfac
    (d := d) (N := 2 * e * (d + p ^ ℓ)) le_rfl).symm

/-- Positive-characteristic constant-depth `SPCircuit` closure for implicit roots with
multiplicity over any infinite extension `L / F` (e.g. `AlgebraicClosure F`). -/
theorem exists_spCircuit_implicit_root_charP {F L : Type*} [Field F] {p : ℕ} [CharP F p]
    (hp : 0 < p) [Field L] [Infinite L] [Algebra F L] {n d D ℓ e : ℕ}
    (hpe : Nat.Coprime p e)
    (C_in : SPCircuit F (n + 1)) (hD : C_in.polynomial.totalDegree ≤ D)
    {Q : MvPowerSeries (Fin (n + 1)) L} {φ : MvPowerSeries (Fin n) L}
    (hφ0 : MvPowerSeries.constantCoeff φ = 0)
    (hQ0 : MvPowerSeries.constantCoeff Q ≠ 0)
    (hfac : ((MvPolynomial.map (algebraMap F L) C_in.polynomial) : MvPowerSeries (Fin (n + 1)) L) =
      (MvPowerSeries.X (Fin.last n) - MvPowerSeries.rename Fin.castSucc φ) ^ (p ^ ℓ * e) * Q) :
    ∃ C_out : SPCircuit L n,
      C_out.polynomial = MvPowerSeries.truncTotal (d + 1) (φ ^ (p ^ ℓ)) ∧
      C_out.productDepth ≤ C_in.productDepth + 3 ∧
      C_out.depth ≤ C_in.depth + 11 ∧
      C_out.wireSize ≤
        24 * ((D + p ^ ℓ * e + 1) * (2 * e * (d + p ^ ℓ) + 1) + n + 3) ^ 6 * C_in.wireSize := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
  have hCL_deg : (C_in.mapScalars (algebraMap F L)).polynomial.totalDegree ≤ D :=
    SPCircuit.polynomial_mapScalars (algebraMap F L) C_in ▸ (totalDegree_map_le _ _).trans hD
  let α : L := MvPowerSeries.constantCoeff Q
  refine ⟨implicitSeriesNodesCircuit (p ^ ℓ) e (2 * e * (d + p ^ ℓ)) d D
      (fun m => (e : L)⁻¹ * (α ^ (m + 1))⁻¹) α (Fin.valEmbedding.trans (Infinite.natEmbedding L))
      (C_in.mapScalars (algebraMap F L)),
    ?_,
    (productDepth_implicitSeriesNodesCircuit_le _ _ _ _ _ _ _ _ _).trans (by simp),
    (depth_implicitSeriesNodesCircuit_le _ _ _ _ _ _ _ _ _).trans (by simp),
    (wireSize_implicitSeriesNodesCircuit_le _ _ _ _ _ _ _ _ _).trans (by simp)⟩
  rw [polynomial_implicitSeriesNodesCircuit (p ^ ℓ) e (2 * e * (d + p ^ ℓ)) d D _ α _ hCL_deg,
    SPCircuit.polynomial_mapScalars]
  exact (truncTotal_implicit_root_charP_eq_sum hp hpe hφ0 rfl hQ0 hfac
    (d := d) (N := 2 * e * (d + p ^ ℓ)) le_rfl).symm

end ImplicitRootCircuits

section SanityChecks

private example :
    let nodes : Fin 3 ↪ ℚ := ⟨fun i => (i : ℚ), fun _ _ h => Fin.ext (Nat.cast_injective h)⟩
    let H : MvPolynomial (Fin 3) ℚ := X 0 * X 1 ^ 2 * X 2 ^ 2
    Approximates
      (∑ ij : Fin 3 × Fin 3,
        MvPolynomial.C (HahnSeries.single (-(2 * 2 : ℤ))
          (borderInterpWeight nodes ij.1 * borderInterpWeight nodes ij.2)) *
        evalLaurentLastTwo (nodes ij.1) (nodes ij.2) H)
      (bivarLastCoeff 2 2 H) :=
  approximates_bivarBorderInterp _ _ _

private example (d : ℕ) :
    let F_in : SPFormula ℚ 2 := SPFormula.add ![1, -1] ![.input 1, .input 0]
    let C_in : SPCircuit ℚ 2 := F_in.toCircuit
    (∃ F_out : SPFormula ℚ 1,
      F_out.polynomial = MvPowerSeries.truncTotal (d + 1) (MvPowerSeries.X (0 : Fin 1)) ∧
      F_out.productDepth ≤ F_in.productDepth + 3) ∧
    (∃ C_out : SPCircuit ℚ 1,
      C_out.polynomial = MvPowerSeries.truncTotal (d + 1) (MvPowerSeries.X (0 : Fin 1)) ∧
      C_out.productDepth ≤ C_in.productDepth + 3) := by
  intro F_in C_in
  let nodes : Fin ((1 + 2) * (2 * d + 1) + 1) ↪ ℚ :=
    ⟨fun i => (i : ℚ), fun _ _ h => Fin.ext (Nat.cast_injective h)⟩
  have hpoly : F_in.polynomial = MvPolynomial.X (1 : Fin 2) - MvPolynomial.X (0 : Fin 2) := by
    simp [F_in, SPFormula.polynomial_add, Fin.sum_univ_two, sub_eq_add_neg]
  have hD : F_in.polynomial.totalDegree ≤ 1 := by
    rw [hpoly]
    total_degree
  have hφ0 : MvPowerSeries.constantCoeff (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) ℚ) =
      0 := MvPowerSeries.constantCoeff_X 0
  have hroot : MvPolynomial.aeval
      (Fin.lastCases (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) ℚ) MvPowerSeries.X)
      F_in.polynomial = 0 := by
    rw [hpoly, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact sub_self _
  have hα : MvPolynomial.constantCoeff (MvPolynomial.pderiv (Fin.last 1) F_in.polynomial) ≠ 0 := by
    rw [hpoly, map_sub, show (1 : Fin 2) = Fin.last 1 from rfl, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ Fin.last 1), sub_zero, map_one]
    exact one_ne_zero
  refine ⟨?_, ?_⟩
  · obtain ⟨F_out, hp, hd, _⟩ := exists_spFormula_implicit_root nodes F_in hD hφ0 hroot hα
    exact ⟨F_out, hp, hd⟩
  · obtain ⟨C_out, hp, hd, _, _⟩ := exists_spCircuit_implicit_root nodes C_in
      (by simpa [C_in, SPCircuit.polynomial_toCircuit] using hD) hφ0
      (by simpa [C_in, SPCircuit.polynomial_toCircuit] using hroot)
      (by simpa [C_in, SPCircuit.polynomial_toCircuit] using hα)
    exact ⟨C_out, hp, hd⟩

private example (d : ℕ) :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let F_in : SPFormula (ZMod 2) 2 :=
      SPFormula.add ![1, 1] ![SPFormula.mul ![.input 1, .input 1],
        SPFormula.mul ![.input 0, .input 0]]
    let C_in : SPCircuit (ZMod 2) 2 := F_in.toCircuit
    (∃ F_out : SPFormula (AlgebraicClosure (ZMod 2)) 1,
      F_out.polynomial =
        MvPowerSeries.truncTotal (d + 1) ((MvPowerSeries.X (0 : Fin 1)) ^ 2) ∧
      F_out.productDepth ≤ F_in.productDepth + 3) ∧
    (∃ C_out : SPCircuit (AlgebraicClosure (ZMod 2)) 1,
      C_out.polynomial =
        MvPowerSeries.truncTotal (d + 1) ((MvPowerSeries.X (0 : Fin 1)) ^ 2) ∧
      C_out.productDepth ≤ C_in.productDepth + 3) := by
  intro F_in C_in
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let L := AlgebraicClosure (ZMod 2)
  have hpoly : F_in.polynomial =
      MvPolynomial.X (1 : Fin 2) ^ 2 + MvPolynomial.X (0 : Fin 2) ^ 2 := by
    simp [F_in, SPFormula.polynomial_add, SPFormula.polynomial_mul, Fin.sum_univ_two,
      Fin.prod_univ_two, pow_two]
  have hD : F_in.polynomial.totalDegree ≤ 2 := by
    rw [hpoly]
    total_degree
  have hfac : ((MvPolynomial.map (algebraMap (ZMod 2) L) F_in.polynomial) :
        MvPowerSeries (Fin 2) L) =
      (MvPowerSeries.X (Fin.last 1) -
        MvPowerSeries.rename Fin.castSucc (MvPowerSeries.X (0 : Fin 1))) ^ (2 ^ 1 * 1) * 1 := by
    have h2L : (2 : MvPowerSeries (Fin 2) L) = 0 := by
      have hchar : CharP L 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) L).injective 2
      simpa only [map_natCast, Nat.cast_ofNat, map_ofNat, map_zero] using
        congrArg (MvPowerSeries.C (σ := Fin 2)) (CharP.cast_eq_zero L 2)
    rw [hpoly, map_add, map_pow, map_pow, MvPolynomial.map_X, MvPolynomial.map_X,
      MvPolynomial.coe_add, MvPolynomial.coe_pow, MvPolynomial.coe_pow, MvPolynomial.coe_X,
      MvPolynomial.coe_X, MvPowerSeries.rename_X, mul_one, pow_one, mul_one]
    change MvPowerSeries.X (Fin.last 1) ^ 2 + MvPowerSeries.X (0 : Fin 2) ^ 2 =
      (MvPowerSeries.X (Fin.last 1) - MvPowerSeries.X (0 : Fin 2)) ^ 2
    linear_combination MvPowerSeries.X (Fin.last 1) * MvPowerSeries.X (0 : Fin 2) * h2L
  have hφ0 : MvPowerSeries.constantCoeff (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) L) =
      0 := MvPowerSeries.constantCoeff_X 0
  have hQ0 : MvPowerSeries.constantCoeff (1 : MvPowerSeries (Fin 2) L) ≠ 0 := by
    simp
  refine ⟨?_, ?_⟩
  · obtain ⟨F_out, hp, hd, _⟩ := exists_spFormula_implicit_root_charP (p := 2) (ℓ := 1) (e := 1)
      (by omega) (by decide) F_in hD hφ0 hQ0 hfac
    exact ⟨F_out, by simpa using hp, hd⟩
  · obtain ⟨C_out, hp, hd, _, _⟩ := exists_spCircuit_implicit_root_charP (p := 2) (ℓ := 1) (e := 1)
      (by omega) (by decide) C_in
      (by simpa [C_in, SPCircuit.polynomial_toCircuit] using hD) hφ0 hQ0
      (by simpa [C_in, SPCircuit.polynomial_toCircuit] using hfac)
    exact ⟨C_out, by simpa using hp, hd⟩

end SanityChecks

end Cslib.Circuits.Arithmetic
