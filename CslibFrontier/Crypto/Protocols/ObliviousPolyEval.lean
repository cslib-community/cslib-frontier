/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Oblivious polynomial evaluation (Naor–Pinkas polynomial-masking core)

This module formalizes the standalone algebraic and exact-`PMF` polynomial-masking core of Naor
and Pinkas's oblivious polynomial evaluation (OPE) protocol (STOC 1999;
*SIAM Journal on Computing*, 2006) over a field `F`, reusing
`Cslib.Crypto.Protocols.SecretSharing.Shamir` (`Params`, `Randomness`,
`uniformOfFintype_map_restrict_share`) and
`Cslib.Crypto.Protocols.SecretSharing.Shamir.Polynomial` (`tailPolynomial`, `sharingPolynomial`,
`reconstruct`).

A sender holds a polynomial `P : Polynomial F` (`P.natDegree ≤ dP`) and samples a zero-constant-term
masking polynomial `R = X * R'` with `R'` of degree `< dR` (`dP * k ≤ dR`). A receiver holds a
secret evaluation point `α : F`, hides it as the constant term of a Shamir curve `S` of degree at
most `k` (`S.eval 0 = α`), and queries `n ≥ dR + 1` coordinates `(pts i, S.eval (pts i))`.
Evaluating the bivariate masking polynomial `Q(x, y) = R(x) + P(y)` (`evalPoint`) along the curve
yields values of the univariate masked composition `maskedCurve P R S = R + P.comp S`, whose
constant term `P.eval α` the receiver recovers via `Shamir.Polynomial.reconstruct`.

## Scope

* **Algebraic recovery completeness:** `reconstruct_evalPoint_eq` recovers
  `R.eval 0 + P.eval (S.eval 0)` from `evalPoint P R (pts i) (S.eval (pts i))` whenever `pts` is
  injective and `(maskedCurve P R S).degree < Fintype.card ι` (`0 ∈ Set.range pts` is allowed for
  recovery). Coupling `dP * k ≤ dR` gives `reconstruct_ope_complete` and the Shamir instantiation
  `reconstruct_ope_shamir_complete`.
* **Exact `PMF` sender simulation and marginal uniformity:** Over any finite field `F`, drawing the
  `dR` mask coefficients uniformly (`maskedCurveDist`) makes the masked polynomial equal to the
  exact simulator `simCurveDist dR (P.eval (S.eval 0))` whenever `(P.comp S).degree < dR + 1`
  (`maskedCurveDist_eq_simCurveDist`), which is uniform over all `|F| ^ dR` polynomials of degree
  `≤ dR` evaluating to `P.eval (S.eval 0)` at `0` (`simCurveDist_apply_of_mem`,
  `simCurveDist_apply_of_not_mem`). Pushing forward to the `n`-point evaluation transcript gives
  exact simulation (`evalViewDist_eq_simViewDist`), and any subset of at most `dR` nonzero
  evaluation responses is uniform on `I → F` (`evalViewDist_eq_uniform_of_le`).
* **Sharp insufficient-mask boundary:** When `dR < m` and
  `(P₁.comp S).coeff m ≠ (P₂.comp S).coeff m`, both `maskedCurveDist`
  (`maskedCurveDist_ne_of_coeff_ne`) and `evalViewDist` on enough distinct points
  (`evalViewDist_ne_of_coeff_ne`) distinguish `P₁` from `P₂`, even when
  `P₁.eval (S.eval 0) = P₂.eval (S.eval 0)`.
* **Receiver curve uniformity and out-of-scope protocol layers:** Receiver-side marginal uniformity
  on any `≤ k` nonzero curve coordinates comes directly from
  `Shamir.uniformOfFintype_map_restrict_share`
  (`CslibFrontier/Crypto/Protocols/SecretSharing/Shamir/Linear.lean`). Embedding curve values into a
  chaff table across `n > k` rows, full chaff-table receiver privacy under noisy polynomial
  interpolation or oblivious transfer, malicious-party checks, and computational PPT efficiency
  certificates are out of scope for this idealized masking core.

## Main definitions

* `Cslib.Crypto.Protocols.ObliviousPolyEval.maskedCurve`: univariate masked composition
  `R + P.comp S`.
* `Cslib.Crypto.Protocols.ObliviousPolyEval.evalPoint`: bivariate evaluation `R.eval x + P.eval y`.
* `Cslib.Crypto.Protocols.ObliviousPolyEval.maskedCurveDist`: distribution of `maskedCurve P R S`
  under uniform degree-`< dR` mask tail coefficients.
* `Cslib.Crypto.Protocols.ObliviousPolyEval.simCurveDist`: exact simulator sampling a uniform
  polynomial of degree `≤ dR` with constant term `y`.
* `Cslib.Crypto.Protocols.ObliviousPolyEval.evalViewDist`: receiver's `n`-point evaluation
  transcript distribution induced by `maskedCurveDist`.
* `Cslib.Crypto.Protocols.ObliviousPolyEval.simViewDist`: exact simulator for the receiver's
  `n`-point evaluation transcript depending only on `dR`, `pts`, and `y`.

## Main results

* `Cslib.Crypto.Protocols.ObliviousPolyEval.reconstruct_evalPoint_eq`:
  `Shamir.Polynomial.reconstruct` returns `R.eval 0 + P.eval (S.eval 0)`.
* `Cslib.Crypto.Protocols.ObliviousPolyEval.reconstruct_ope_complete`: exact recovery of `P.eval α`.
* `Cslib.Crypto.Protocols.ObliviousPolyEval.reconstruct_ope_shamir_complete`: end-to-end recovery
  for Shamir sharing and masking polynomials.
* `Cslib.Crypto.Protocols.ObliviousPolyEval.simCurveDist_apply_of_mem`: uniform point mass
  `(Fintype.card F : ℝ≥0∞)⁻¹ ^ dR` on every degree-`≤ dR` polynomial with `U.eval 0 = y`.
* `Cslib.Crypto.Protocols.ObliviousPolyEval.simCurveDist_apply_of_not_mem`: zero probability mass
  outside `{U | U.degree < dR + 1 ∧ U.eval 0 = y}`.
* `Cslib.Crypto.Protocols.ObliviousPolyEval.maskedCurveDist_eq_simCurveDist`: exact polynomial-level
  sender simulation.
* `Cslib.Crypto.Protocols.ObliviousPolyEval.evalViewDist_eq_simViewDist`: exact evaluation-view
  sender simulation.
* `Cslib.Crypto.Protocols.ObliviousPolyEval.evalViewDist_eq_uniform_of_le`: uniformity of any at
  most `dR` nonzero evaluation responses.
* `Cslib.Crypto.Protocols.ObliviousPolyEval.maskedCurveDist_ne_of_coeff_ne`: insufficient mask
  degree distinguishes `maskedCurveDist`.
* `Cslib.Crypto.Protocols.ObliviousPolyEval.evalViewDist_ne_of_coeff_ne`: insufficient mask degree
  distinguishes `evalViewDist` on sufficiently many distinct points.

## References

* Moni Naor and Benny Pinkas, *Oblivious Transfer and Polynomial Evaluation*, STOC 1999.
* Moni Naor and Benny Pinkas, *Oblivious Polynomial Evaluation*, *SIAM Journal on Computing*, 2006.
-/

public section

namespace Cslib.Crypto.Protocols.ObliviousPolyEval

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability
open scoped ENNReal

section Algebraic

variable {F : Type*} [CommSemiring F]

/-- Univariate masked composition polynomial `Q(X, S(X)) = R(X) + P(S(X))`. -/
@[expose] noncomputable def maskedCurve (P R S : Polynomial F) : Polynomial F :=
  R + P.comp S

/-- Evaluation of the sender's bivariate masking polynomial `Q(x, y) = R(x) + P(y)`. -/
@[expose] def evalPoint (P R : Polynomial F) (x y : F) : F :=
  R.eval x + P.eval y

/-- Evaluating `maskedCurve P R S` at `x` equals `evalPoint P R x (S.eval x)`. -/
@[simp]
theorem eval_maskedCurve (P R S : Polynomial F) (x : F) :
    (maskedCurve P R S).eval x = evalPoint P R x (S.eval x) := by
  simp only [maskedCurve, evalPoint, Polynomial.eval_add, Polynomial.eval_comp]

/-- If `P.natDegree ≤ dP`, `S.natDegree ≤ k`, `R.natDegree ≤ dR`, and `dP * k ≤ dR`, then
`maskedCurve P R S` has natural degree at most `dR`. -/
theorem natDegree_maskedCurve_le {P R S : Polynomial F} {dP k dR : ℕ}
    (hP : P.natDegree ≤ dP) (hS : S.natDegree ≤ k) (hR : R.natDegree ≤ dR)
    (hdeg : dP * k ≤ dR) :
    (maskedCurve P R S).natDegree ≤ dR := by
  rw [maskedCurve]
  refine (Polynomial.natDegree_add_le R (P.comp S)).trans (max_le hR ?_)
  exact Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul hP hS).trans hdeg)

/-- Degree-in-`WithBot ℕ` form of `natDegree_maskedCurve_le`: `(maskedCurve P R S).degree < dR + 1`
(including the zero-polynomial case). -/
theorem degree_maskedCurve_lt_succ {P R S : Polynomial F} {dP k dR : ℕ}
    (hP : P.natDegree ≤ dP) (hS : S.natDegree ≤ k) (hR : R.natDegree ≤ dR)
    (hdeg : dP * k ≤ dR) :
    (maskedCurve P R S).degree < (dR + 1 : ℕ) :=
  Polynomial.degree_le_natDegree.trans_lt
    (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (natDegree_maskedCurve_le hP hS hR hdeg)))

end Algebraic

section Reconstruction

variable {F : Type*} [Field F]

/-- Interpolating the evaluations `evalPoint P R (pts i) (S.eval (pts i))` at `0` via
`Shamir.Polynomial.reconstruct` returns `R.eval 0 + P.eval (S.eval 0)` whenever `pts` is injective
and `(maskedCurve P R S).degree < Fintype.card ι`. -/
theorem reconstruct_evalPoint_eq {ι : Type*} [Fintype ι] {P R S : Polynomial F} {pts : ι → F}
    (hpts : Function.Injective pts)
    (hdeg : (maskedCurve P R S).degree < Fintype.card ι) :
    Shamir.Polynomial.reconstruct pts (fun i => evalPoint P R (pts i) (S.eval (pts i))) =
      R.eval 0 + P.eval (S.eval 0) := by
  have heq : (fun i => evalPoint P R (pts i) (S.eval (pts i))) =
      fun i => (maskedCurve P R S).eval (pts i) :=
    funext fun i => (eval_maskedCurve P R S (pts i)).symm
  rw [heq, Shamir.Polynomial.reconstruct_eq_constantCoeff_of_eval_eq hpts hdeg,
    Polynomial.constantCoeff_apply, Polynomial.coeff_zero_eq_eval_zero, eval_maskedCurve, evalPoint]

/-- **Exact OPE reconstruction completeness:** on any `n ≥ dR + 1` distinct evaluation points `pts`
(allowing `0 ∈ Set.range pts`; nonzero points are required for privacy, not recovery), interpolating
`evalPoint P R (pts i) (S.eval (pts i))` at `0` recovers `P.eval α`. -/
theorem reconstruct_ope_complete {ι : Type*} [Fintype ι] {P R S : Polynomial F}
    {dP k dR : ℕ} {α : F} {pts : ι → F}
    (hP : P.natDegree ≤ dP) (hS : S.natDegree ≤ k) (hR : R.natDegree ≤ dR)
    (hdeg : dP * k ≤ dR) (hR0 : R.eval 0 = 0) (hS0 : S.eval 0 = α)
    (hpts : Function.Injective pts) (hcard : dR + 1 ≤ Fintype.card ι) :
    Shamir.Polynomial.reconstruct pts (fun i => evalPoint P R (pts i) (S.eval (pts i))) =
      P.eval α := by
  have hlt : (maskedCurve P R S).degree < Fintype.card ι :=
    (degree_maskedCurve_lt_succ hP hS hR hdeg).trans_le (WithBot.coe_le_coe.mpr hcard)
  rw [reconstruct_evalPoint_eq hpts hlt, hR0, hS0, zero_add]

/-- End-to-end OPE completeness instantiated with `Shamir.Polynomial.tailPolynomial` mask
`X * tailPolynomial dR r` and Shamir hiding curve `sharingPolynomial α (tailPolynomial k s)`. -/
theorem reconstruct_ope_shamir_complete {ι : Type*} [Fintype ι] {P : Polynomial F}
    {dP k dR : ℕ} (r : Fin dR → F) (s : Fin k → F) (α : F) {pts : ι → F}
    (hP : P.natDegree ≤ dP) (hdeg : dP * k ≤ dR)
    (hpts : Function.Injective pts) (hcard : dR + 1 ≤ Fintype.card ι) :
    Shamir.Polynomial.reconstruct pts
      (fun i => evalPoint P (Polynomial.X * Shamir.Polynomial.tailPolynomial dR r) (pts i)
        ((Shamir.Polynomial.sharingPolynomial α
          (Shamir.Polynomial.tailPolynomial k s)).eval (pts i))) =
      P.eval α := by
  have hR : (Polynomial.X * Shamir.Polynomial.tailPolynomial dR r).natDegree ≤ dR := by
    have h0 := Shamir.Polynomial.natDegree_sharingPolynomial_le (0 : F)
      (Shamir.Polynomial.tailPolynomial dR r) (Shamir.Polynomial.tailPolynomial_degree_lt dR r)
    simpa only [Shamir.Polynomial.sharingPolynomial, map_zero, zero_add] using h0
  have hS : (Shamir.Polynomial.sharingPolynomial α
      (Shamir.Polynomial.tailPolynomial k s)).natDegree ≤ k :=
    Shamir.Polynomial.natDegree_sharingPolynomial_le α (Shamir.Polynomial.tailPolynomial k s)
      (Shamir.Polynomial.tailPolynomial_degree_lt k s)
  refine reconstruct_ope_complete hP hS hR hdeg ?_ ?_ hpts hcard
  · simp only [Polynomial.eval_mul, Polynomial.eval_X, zero_mul]
  · simp only [Shamir.Polynomial.sharingPolynomial_eval, zero_mul, add_zero]

end Reconstruction

section Privacy

variable {F : Type*} [Field F]

private theorem degree_divX_lt {dR : ℕ} {U : Polynomial F} (hdeg : U.degree < (dR + 1 : ℕ)) :
    U.divX.degree < dR := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [Polynomial.coeff_divX]
  exact Polynomial.coeff_eq_zero_of_degree_lt
    (hdeg.trans_le (WithBot.coe_le_coe.mpr (Nat.succ_le_succ hm)))

private theorem sharingPolynomial_tailVec_eq {dR : ℕ} {U : Polynomial F}
    (hdeg : U.degree < (dR + 1 : ℕ)) :
    Shamir.Polynomial.sharingPolynomial (U.eval 0)
      (Shamir.Polynomial.tailPolynomial dR
        (Polynomial.degreeLTEquiv F dR
          ⟨U.divX, Polynomial.mem_degreeLT.mpr (degree_divX_lt hdeg)⟩)) = U := by
  have htail :
      Shamir.Polynomial.tailPolynomial dR
        (Polynomial.degreeLTEquiv F dR
          ⟨U.divX, Polynomial.mem_degreeLT.mpr (degree_divX_lt hdeg)⟩) = U.divX := by
    simp only [Shamir.Polynomial.tailPolynomial, LinearEquiv.symm_apply_apply]
  rw [Shamir.Polynomial.sharingPolynomial, htail]
  ext n
  cases n with
  | zero =>
    rw [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero, add_zero,
      Polynomial.coeff_zero_eq_eval_zero]
  | succ n =>
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_X_mul,
      Polynomial.coeff_divX]

private theorem degree_X_mul_tailPolynomial_lt (dR : ℕ) (r : Fin dR → F) :
    (Polynomial.X * Shamir.Polynomial.tailPolynomial dR r).degree < ((dR + 1 : ℕ) : WithBot ℕ) := by
  have h0 := Shamir.Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ (0 : F) dR r
  rw [Shamir.Polynomial.sharingPolynomial, map_zero, zero_add] at h0
  exact_mod_cast h0

private theorem sharingPolynomial_tailPolynomial_injective (dR : ℕ) (y : F) :
    Function.Injective (fun u : Fin dR → F =>
      Shamir.Polynomial.sharingPolynomial y (Shamir.Polynomial.tailPolynomial dR u)) := by
  intro u₁ u₂ h
  funext i
  have hcoeff := congrArg (fun p : Polynomial F => p.coeff (i.val + 1)) h
  simpa only [Shamir.Polynomial.sharingPolynomial, Polynomial.coeff_add, Polynomial.coeff_C_succ,
    zero_add, Polynomial.coeff_X_mul, Shamir.Polynomial.tailPolynomial_coeff] using hcoeff

private theorem coeff_maskedCurve_tail_eq {dR m : ℕ} (hm : dR < m) (r : Fin dR → F)
    (P S : Polynomial F) :
    (maskedCurve P (Polynomial.X * Shamir.Polynomial.tailPolynomial dR r) S).coeff m =
      (P.comp S).coeff m := by
  have hdeg : (Polynomial.X * Shamir.Polynomial.tailPolynomial dR r).degree < (m : WithBot ℕ) :=
    (degree_X_mul_tailPolynomial_lt dR r).trans_le (WithBot.coe_le_coe.mpr hm)
  rw [maskedCurve, Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_degree_lt hdeg, zero_add]

/-- Distribution of `maskedCurve P (X * tailPolynomial dR r) S` when the sender draws the `dR` mask
tail coefficients `r : Fin dR → F` uniformly at random. -/
@[expose] noncomputable def maskedCurveDist [Fintype F] (dR : ℕ)
    (P S : Polynomial F) : PMF (Polynomial F) :=
  (PMF.uniformOfFintype (Fin dR → F)).map fun r =>
    maskedCurve P (Polynomial.X * Shamir.Polynomial.tailPolynomial dR r) S

/-- Exact polynomial-level simulator: samples a uniform polynomial of degree at most `dR` with
constant term `y`. -/
@[expose] noncomputable def simCurveDist [Fintype F] (dR : ℕ) (y : F) : PMF (Polynomial F) :=
  (PMF.uniformOfFintype (Fin dR → F)).map fun u =>
    Shamir.Polynomial.sharingPolynomial y (Shamir.Polynomial.tailPolynomial dR u)

/-- Distribution of the receiver's idealized evaluation transcript
`i ↦ (maskedCurve P R S).eval (pts i)` under uniform degree-`< dR` mask tail coefficients. -/
@[expose] noncomputable def evalViewDist [Fintype F] {ι : Type*} (dR : ℕ) (pts : ι → F)
    (P S : Polynomial F) : PMF (ι → F) :=
  (maskedCurveDist dR P S).map fun U i => U.eval (pts i)

/-- Exact evaluation-view simulator depending only on `dR`, the query coordinates `pts`, and the
target value `y = P.eval α`. -/
@[expose] noncomputable def simViewDist [Fintype F] {ι : Type*} (dR : ℕ) (pts : ι → F)
    (y : F) : PMF (ι → F) :=
  (simCurveDist dR y).map fun U i => U.eval (pts i)

/-- `evalViewDist` pushes uniform mask coefficients directly through pointwise `evalPoint`. -/
theorem evalViewDist_eq_map_evalPoint [Fintype F] {ι : Type*} (dR : ℕ) (pts : ι → F)
    (P S : Polynomial F) :
    evalViewDist dR pts P S =
      (PMF.uniformOfFintype (Fin dR → F)).map fun r i =>
        evalPoint P (Polynomial.X * Shamir.Polynomial.tailPolynomial dR r) (pts i)
          (S.eval (pts i)) := by
  rw [evalViewDist, maskedCurveDist, PMF.map_comp]
  congr 1
  funext r i
  exact eval_maskedCurve P (Polynomial.X * Shamir.Polynomial.tailPolynomial dR r) S (pts i)

/-- `simCurveDist dR y` assigns exact uniform mass `(Fintype.card F : ℝ≥0∞)⁻¹ ^ dR` to every
polynomial `U` with `U.degree < dR + 1` and `U.eval 0 = y`. -/
theorem simCurveDist_apply_of_mem [Fintype F] {dR : ℕ} {y : F} {U : Polynomial F}
    (hdeg : U.degree < (dR + 1 : ℕ)) (h0 : U.eval 0 = y) :
    simCurveDist dR y U = (Fintype.card F : ℝ≥0∞)⁻¹ ^ dR := by
  let u₀ : Fin dR → F :=
    Polynomial.degreeLTEquiv F dR ⟨U.divX, Polynomial.mem_degreeLT.mpr (degree_divX_lt hdeg)⟩
  have hu : Shamir.Polynomial.sharingPolynomial y (Shamir.Polynomial.tailPolynomial dR u₀) = U := by
    rw [← h0]
    exact sharingPolynomial_tailVec_eq hdeg
  rw [simCurveDist, ← hu,
    PMF.map_apply_of_injective _ (sharingPolynomial_tailPolynomial_injective dR y),
    PMF.uniformOfFintype_apply]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow]

/-- `simCurveDist dR y` assigns probability `0` to every polynomial failing `U.degree < dR + 1` or
`U.eval 0 = y`. -/
theorem simCurveDist_apply_of_not_mem [Fintype F] {dR : ℕ} {y : F} {U : Polynomial F}
    (h : ¬ (U.degree < (dR + 1 : ℕ) ∧ U.eval 0 = y)) :
    simCurveDist dR y U = 0 := by
  classical
  rw [simCurveDist, PMF.map_apply, tsum_eq_zero_iff]
  intro u
  have hneq : ¬ U = Shamir.Polynomial.sharingPolynomial y
      (Shamir.Polynomial.tailPolynomial dR u) := by
    rintro rfl
    refine h ⟨?_, ?_⟩
    · exact_mod_cast Shamir.Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ y dR u
    · simp only [Shamir.Polynomial.sharingPolynomial_eval, zero_mul, add_zero]
  simp only [hneq, ↓reduceIte]

/-- **Exact polynomial-level sender privacy (simulation):** whenever `(P.comp S).degree < dR + 1`,
`maskedCurveDist dR P S` equals `simCurveDist dR (P.eval (S.eval 0))`, depending only on `dR` and
`P.eval (S.eval 0)`. -/
theorem maskedCurveDist_eq_simCurveDist [Fintype F] {dR : ℕ} {P S : Polynomial F}
    (hcomp : (P.comp S).degree < (dR + 1 : ℕ)) :
    maskedCurveDist dR P S = simCurveDist dR (P.eval (S.eval 0)) := by
  let c : Fin dR → F :=
    Polynomial.degreeLTEquiv F dR
      ⟨(P.comp S).divX, Polynomial.mem_degreeLT.mpr (degree_divX_lt hcomp)⟩
  have hshift :
      (fun r : Fin dR → F =>
        maskedCurve P (Polynomial.X * Shamir.Polynomial.tailPolynomial dR r) S) =
      (fun u : Fin dR → F =>
        Shamir.Polynomial.sharingPolynomial (P.eval (S.eval 0))
          (Shamir.Polynomial.tailPolynomial dR u)) ∘
        Equiv.addRight c := by
    funext r
    have hdecomp := sharingPolynomial_tailVec_eq hcomp
    rw [Polynomial.eval_comp] at hdecomp
    simp only [Function.comp_apply, Equiv.coe_addRight, Shamir.Polynomial.tailPolynomial_add,
      Shamir.Polynomial.sharingPolynomial, maskedCurve]
    calc Polynomial.X * Shamir.Polynomial.tailPolynomial dR r + P.comp S
        = Polynomial.X * Shamir.Polynomial.tailPolynomial dR r +
            (Polynomial.C (P.eval (S.eval 0)) +
              Polynomial.X * Shamir.Polynomial.tailPolynomial dR c) :=
          congrArg (Polynomial.X * Shamir.Polynomial.tailPolynomial dR r + ·) hdecomp.symm
      _ = Polynomial.C (P.eval (S.eval 0)) +
            Polynomial.X * (Shamir.Polynomial.tailPolynomial dR r +
              Shamir.Polynomial.tailPolynomial dR c) := by
            rw [mul_add, add_left_comm]
  rw [maskedCurveDist, simCurveDist, hshift, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv]

/-- **Exact evaluation-view sender privacy (simulation):** whenever `(P.comp S).degree < dR + 1`,
the receiver's `n`-point evaluation transcript equals `simViewDist dR pts (P.eval (S.eval 0))`. -/
theorem evalViewDist_eq_simViewDist [Fintype F] {ι : Type*} {dR : ℕ} (pts : ι → F)
    {P S : Polynomial F} (hcomp : (P.comp S).degree < (dR + 1 : ℕ)) :
    evalViewDist dR pts P S = simViewDist dR pts (P.eval (S.eval 0)) := by
  rw [evalViewDist, simViewDist, maskedCurveDist_eq_simCurveDist hcomp]

/-- Any subset `I` of at most `dR = params.threshold` nonzero evaluation responses is uniformly
distributed on `I → F` (hiding even `P.eval (S.eval 0)` until `dR + 1` points are collected). -/
theorem evalViewDist_eq_uniform_of_le [Fintype F] {Party : Type*} [Fintype Party]
    [DecidableEq Party] (params : Shamir.Params F Party) (I : Finset Party)
    (hI : I.card ≤ params.threshold) {P S : Polynomial F}
    (hcomp : (P.comp S).degree < (params.threshold + 1 : ℕ)) :
    evalViewDist params.threshold (fun i : I => params.point i.val) P S =
      PMF.uniformOfFintype (I → F) := by
  rw [evalViewDist, maskedCurveDist_eq_simCurveDist hcomp, simCurveDist, PMF.map_comp]
  exact Shamir.uniformOfFintype_map_restrict_share params I hI (P.eval (S.eval 0))

end Privacy

section Boundaries

variable {F : Type*} [Field F]

/-- **Negative boundary (insufficient mask degree, curve level):** if `dR < m` and `P₁.comp S` and
`P₂.comp S` differ in coefficient `m`, then `maskedCurveDist dR P₁ S ≠ maskedCurveDist dR P₂ S`
(even when `P₁.eval (S.eval 0) = P₂.eval (S.eval 0)`). -/
theorem maskedCurveDist_ne_of_coeff_ne [Fintype F] {dR m : ℕ} {P₁ P₂ S : Polynomial F}
    (hm : dR < m) (hcoeff : (P₁.comp S).coeff m ≠ (P₂.comp S).coeff m) :
    maskedCurveDist dR P₁ S ≠ maskedCurveDist dR P₂ S := by
  intro heq
  have hmem₁ : P₁.comp S ∈ (maskedCurveDist dR P₁ S).support := by
    rw [maskedCurveDist, PMF.mem_support_map_iff]
    refine ⟨0, PMF.mem_support_uniformOfFintype 0, ?_⟩
    simp only [maskedCurve, Shamir.Polynomial.tailPolynomial_zero, mul_zero, zero_add]
  rw [heq, maskedCurveDist, PMF.mem_support_map_iff] at hmem₁
  obtain ⟨r₂, _, hr₂⟩ := hmem₁
  have hc := congrArg (fun p : Polynomial F => p.coeff m) hr₂
  rw [coeff_maskedCurve_tail_eq hm r₂ P₂ S] at hc
  exact hcoeff hc.symm

/-- **Negative boundary (insufficient mask degree, evaluation-view level):** if `dR < m`,
`P₁.comp S` and `P₂.comp S` differ in coefficient `m`, and `pts` has strictly more distinct points
than `dR` and the degrees of `P₁.comp S`, `P₂.comp S`, then the receiver's evaluation-view
distributions `evalViewDist dR pts P₁ S` and `evalViewDist dR pts P₂ S` are distinct. -/
theorem evalViewDist_ne_of_coeff_ne [Fintype F] {ι : Type*} [Fintype ι] {dR m : ℕ}
    {pts : ι → F} {P₁ P₂ S : Polynomial F}
    (hpts : Function.Injective pts)
    (hdeg₁ : (P₁.comp S).degree < Fintype.card ι)
    (hdeg₂ : (P₂.comp S).degree < Fintype.card ι)
    (hcard : dR + 1 ≤ Fintype.card ι)
    (hm : dR < m) (hcoeff : (P₁.comp S).coeff m ≠ (P₂.comp S).coeff m) :
    evalViewDist dR pts P₁ S ≠ evalViewDist dR pts P₂ S := by
  classical
  intro heq
  have hinterp : ∀ P : Polynomial F, (P.comp S).degree < Fintype.card ι →
      (evalViewDist dR pts P S).map (Lagrange.interpolate Finset.univ pts) =
        maskedCurveDist dR P S := by
    intro P hdegP
    rw [evalViewDist, PMF.map_comp]
    refine (PMF.map_congr_on_support _ _ id fun U hU => ?_).trans (PMF.map_id _)
    rw [maskedCurveDist, PMF.mem_support_map_iff] at hU
    obtain ⟨r, _, rfl⟩ := hU
    have hmask : (Polynomial.X * Shamir.Polynomial.tailPolynomial dR r).degree <
        (Fintype.card ι : WithBot ℕ) :=
      (degree_X_mul_tailPolynomial_lt dR r).trans_le (WithBot.coe_le_coe.mpr hcard)
    have hUdeg : (maskedCurve P (Polynomial.X * Shamir.Polynomial.tailPolynomial dR r) S).degree <
        (Finset.univ : Finset ι).card := by
      simpa only [Finset.card_univ, maskedCurve] using
        (Polynomial.degree_add_le _ _).trans_lt (max_lt hmask hdegP)
    exact (Lagrange.eq_interpolate hpts.injOn hUdeg).symm
  exact maskedCurveDist_ne_of_coeff_ne hm hcoeff
    ((hinterp P₁ hdeg₁).symm.trans ((congrArg _ heq).trans (hinterp P₂ hdeg₂)))

end Boundaries

end Cslib.Crypto.Protocols.ObliviousPolyEval
