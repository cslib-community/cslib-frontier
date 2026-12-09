/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Computability.WordRAM.Function
public import CslibFrontier.Computability.WordRAM.Notation
public import CslibFrontier.Foundations.RingTheory.AlgebraicIndependent.Jacobian
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Log

import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.LowerBound
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.Determinant
import CslibFrontier.Foundations.Data.MvPolynomial.HessianChainRule
import CslibFrontier.Foundations.Data.MvPolynomial.PDerivDegree
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Foundations.RingTheory.AlgebraicIndependent.Faithful
import CslibFrontier.Foundations.RingTheory.AlgebraicIndependent.PositiveCharJacobianAndBMS
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots

/-!
# All-Characteristic Jacobian Soundness, Perron Threshold, and Finite-Field BMS Depth-4 PIT

This module develops positive-characteristic algebraic independence criteria and explicit
finite-field black-box hitting sets for locally low-algebraic-rank depth-four polynomials
(`ΣΠΣΠ^{[r]}` with algebraic rank at most `R` among bottom gates), paired with a certified
unit-word `Cslib.WordRAM` modular-exponentiation kernel (`O(max(log p, R log n))`-bit words
instead of `Θ(n ^ R log s)`-bit integer Kronecker coordinates):

1. **Unconditional all-characteristic Jacobian soundness**
   (`Cslib.Circuits.Arithmetic.exists_jacobian_minor_ne_zero_imp_algebraicIndependent`): over
   *every* field `F` (including `ZMod 2` and every finite field `𝔽_q`), a nonvanishing `m × m`
   Jacobian minor implies `AlgebraicIndependent F g`.
2. **Positive-characteristic Perron Jacobian criterion**
   (`Cslib.Circuits.Arithmetic.algebraicIndependent_iff_exists_jacobian_minor_ne_zero_of_charP_gt`):
   over any field `F` of characteristic `p = 0 ∨ r ^ m < p` (`1 ≤ r`), algebraic independence of
   degree-`≤ r` polynomials coincides with existence of a nonvanishing `m × m` Jacobian minor
   (after [BeeckenMittmannSaxena2013], exact theorem locator not verified against PDF).
3. **Two sharp positive-characteristic Jacobian obstructions**:
   - `Cslib.Circuits.Arithmetic.koszul_jacobian_wedge_obstruction_charP`: for every prime `p`,
     `X 0 ^ p + X 2` and `X 1 ^ p + X 2` over `ZMod p` are irreducible and algebraically
     independent yet have identically vanishing `2 × 2` Jacobian minors (`r = p, m = 2`).
   - `Cslib.Circuits.Arithmetic.naive_char_gt_deg_refuted_mod_five`: over `ZMod 5`, three
     degree-`≤ 3` monomials (`X 1 * X 2`, `X 0 * X 2 ^ 2`, `X 0 ^ 2 * X 1`) are algebraically
     independent yet have vanishing `3 × 3` Jacobian determinant, refuting naive `p > r`.
4. **Computable finite-field BMS depth-4 hitting set & Heintz–Schnorr–Agrawal lower bound**:
   using sparse shifts `bmsSparseShift` and base-`n` Vandermonde-Kronecker exponents
   `s ^ (i * n ^ j)` (requiring no Lagrange node distinctness condition `n ≤ p`),
   `Cslib.Circuits.Arithmetic.isHittingSet_bmsFiniteFieldHittingSet` hits
   `BoundedAlgRankDepthFourSet F n r R m d` over every field `F` with `p = 0 ∨ r ^ R < p`
   (including extension fields `𝔽_{p^k}` with `p < n`), and
   `Cslib.Circuits.Arithmetic.exists_notMem_boundedAlgRankDepthFourSet_of_card_lt` yields a
   Heintz–Schnorr–Agrawal lower-bound polynomial outside the class.
5. **Certified `Cslib.WordRAM` modular exponentiation aligned with `Turing.MultiTapeTM.powMod`**:
   `Cslib.Algorithms.WordRAM.BMSModPow.modPowCode` computes `powMod x.modulus x.base x.exp` in
   `O(log (x.exp + 2))` unit-cost instructions on `Basis.standard` whenever `x.modulus ^ 2 < 2 ^ w`
   (`modPow_computesInTime`), directly evaluating the Kronecker powers `s ^ (i * n ^ j) % p`
   in `O(R * log n)` instructions on `O(max(log p, R log n))`-bit words
   (`modPow_computesInTime_bmsKronecker`).

## Main definitions

* `Cslib.Circuits.Arithmetic.BoundedAlgRankDepthFourWitness`: locally bounded-algebraic-rank
  depth-4 witness (`bottom`, `topPoly`, degree bounds, and `algRank_le`).
* `Cslib.Circuits.Arithmetic.BoundedAlgRankDepthFourSet`: class of polynomials represented by a
  `BoundedAlgRankDepthFourWitness`.
* `Cslib.Circuits.Arithmetic.bmsSparseShift`, `Cslib.Circuits.Arithmetic.bmsFieldPoint`,
  `Cslib.Circuits.Arithmetic.bmsFiniteFieldHittingSet`: computable sparse-shift and base-`n`
  Kronecker hitting-set construction over any `CommRing`.
* `Cslib.Algorithms.WordRAM.BMSModPow.ModPowInput`, `encodeModPow`, `modPowCode`:
  modular-exponentiation input record, word-list encoding, and structured `WordRAM` program.

## Main results

* `Cslib.Circuits.Arithmetic.exists_jacobian_minor_ne_zero_imp_algebraicIndependent`
* `Cslib.Circuits.Arithmetic.algebraicIndependent_iff_exists_jacobian_minor_ne_zero_of_charP_gt`
* `Cslib.Circuits.Arithmetic.koszul_jacobian_wedge_obstruction_charP`
* `Cslib.Circuits.Arithmetic.naive_char_gt_deg_refuted_mod_five`
* `Cslib.Circuits.Arithmetic.isHittingSet_bmsFiniteFieldHittingSet`
* `Cslib.Circuits.Arithmetic.exists_notMem_boundedAlgRankDepthFourSet_of_card_lt`
* `Cslib.Algorithms.WordRAM.BMSModPow.modPow_computesInTime`
* `Cslib.Algorithms.WordRAM.BMSModPow.modPow_computesInTime_bmsKronecker`

## References

* **Positive-characteristic Jacobian criterion & BMS faithfulness:** After [M. Beecken,
  J. Mittmann, and N. Saxena, *Algebraic independence and blackbox identity
  testing*][BeeckenMittmannSaxena2013] (exact theorem locator not verified against PDF).
* **Hitting sets to lower bounds:** [J. Heintz, C.-P. Schnorr, *Testing polynomials which are
  easy to compute*][HeintzSchnorr1980]; [M. Agrawal, *Proving lower bounds via pseudo-random
  generators*][Agrawal2005].
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial Matrix

/-! ## §1. Locally Bounded-Algebraic-Rank Depth-4 Polynomials & Computable Hitting Set -/

/-- Locally bounded-algebraic-rank `ΣΠΣΠ^{[r]}` polynomial witness over any field `F`:
`P = aeval bottom topPoly`, where every bottom polynomial `bottom a` has total degree at most `r`,
`topPoly` has total degree at most `d`, and every `F`-algebraically independent subfamily of
`bottom` has cardinality at most `R` (after [BeeckenMittmannSaxena2013], exact theorem locator
not verified against PDF). -/
structure BoundedAlgRankDepthFourWitness (F : Type*) [Field F] (n r R m d : ℕ) where
  /-- The `m` bottom polynomials of total degree at most `r`. -/
  bottom : Fin m → MvPolynomial (Fin n) F
  /-- The top combining polynomial of total degree at most `d`. -/
  topPoly : MvPolynomial (Fin m) F
  /-- Individual total-degree bound on each bottom polynomial. -/
  bottom_deg_le : ∀ a : Fin m, (bottom a).totalDegree ≤ r
  /-- Total-degree bound on the top polynomial. -/
  top_deg_le : topPoly.totalDegree ≤ d
  /-- Algebraic-rank ceiling: every independent subfamily of `bottom` has size `≤ R`. -/
  algRank_le : ∀ S : Finset (Fin m),
    AlgebraicIndependent F (fun s : S => bottom s.val) → S.card ≤ R

/-- The class of polynomials in `MvPolynomial (Fin n) F` admitting a
`BoundedAlgRankDepthFourWitness F n r R m d`. -/
@[expose] def BoundedAlgRankDepthFourSet (F : Type*) [Field F] (n r R m d : ℕ) :
    Set (MvPolynomial (Fin n) F) :=
  {P | ∃ W : BoundedAlgRankDepthFourWitness F n r R m d, aeval W.bottom W.topPoly = P}

/-- A `W`-sparse shift vector in `Fin n → A` formed by placing `vals ℓ` at coordinate `supp ℓ`
and summing. Computable over every `CommRing A`. -/
@[expose] def bmsSparseShift {A : Type*} [CommRing A] (n W : ℕ)
    (supp : Fin W → Fin n) (vals : Fin W → A) (i : Fin n) : A :=
  ∑ ℓ : Fin W, if supp ℓ = i then vals ℓ else 0

/-- Single finite-field BMS depth-4 evaluation point over any `CommRing A`:
`x_i = a i + ∑_{j : Fin R} s ^ (i.val * n ^ j.val) * t j`.
Using base-`n` Vandermonde-Kronecker exponents avoids Lagrange node distinctness (`n ≤ p`) so the
map works over every field characteristic (including finite extensions `𝔽_{p^k}` with `p < n`). -/
@[expose] def bmsFieldPoint {A : Type*} [CommRing A] (n R : ℕ)
    (a : Fin n → A) (s : A) (t : Fin R → A) (i : Fin n) : A :=
  a i + ∑ j : Fin R, s ^ (i.val * n ^ j.val) * t j

/-- Computable explicit finite-field BMS hitting set `Finset (Fin n → F)` built from a shift grid
`T_shift`, a Kronecker parameter grid `T_param`, and a reduced-variable evaluation grid `T_eval`. -/
@[expose] def bmsFiniteFieldHittingSet (F : Type*) [CommRing F] [DecidableEq F]
    (n r R : ℕ) (T_shift T_param T_eval : Finset F) : Finset (Fin n → F) :=
  let W := R * (r - 1)
  let shifts : Finset (Fin n → F) :=
    ((Fintype.piFinset fun _ : Fin W => (Finset.univ : Finset (Fin n))) ×ˢ
      (Fintype.piFinset fun _ : Fin W => insert (0 : F) T_shift)).image
        fun p => bmsSparseShift n W p.fst p.snd
  shifts.biUnion fun a =>
    T_param.biUnion fun s =>
      (Fintype.piFinset fun _ : Fin R => T_eval).image (bmsFieldPoint n R a s)

/-! ## §2. All-Characteristic Jacobian Soundness & Positive-Characteristic Perron Criterion -/

/-- **Unconditional All-Characteristic Jacobian Soundness (valid over EVERY field `F`, including
`ZMod 2`):** a nonvanishing `m × m` Jacobian minor of `g : Fin m → MvPolynomial (Fin n) F` implies
`AlgebraicIndependent F g` with zero characteristic assumption. -/
theorem exists_jacobian_minor_ne_zero_imp_algebraicIndependent {F : Type*} [Field F] {m n : ℕ}
    (g : Fin m → MvPolynomial (Fin n) F)
    (hminor : ∃ c : Fin m ↪ Fin n, ((jacobianMatrix g).submatrix id c).det ≠ 0) :
    AlgebraicIndependent F g :=
  algebraicIndependent_of_exists_jacobian_minor_ne_zero hminor

/-- **Positive-Characteristic Perron Jacobian Criterion (after [BeeckenMittmannSaxena2013], exact
theorem locator not verified against PDF):** over any field `F` of characteristic `p` with
`p = 0 ∨ r ^ m < p` (`1 ≤ r`), algebraic independence of degree-`≤ r` polynomials coincides with
existence of a nonvanishing `m × m` Jacobian minor. -/
theorem algebraicIndependent_iff_exists_jacobian_minor_ne_zero_of_charP_gt {F : Type*} [Field F]
    {p m n r : ℕ} [CharP F p] (hr : 1 ≤ r) (hp : p = 0 ∨ r ^ m < p)
    (g : Fin m → MvPolynomial (Fin n) F) (hdeg : ∀ a : Fin m, (g a).totalDegree ≤ r) :
    AlgebraicIndependent F g ↔
      ∃ c : Fin m ↪ Fin n, ((jacobianMatrix g).submatrix id c).det ≠ 0 := by
  refine algebraicIndependent_iff_exists_jacobian_minor_ne_zero_of_charP p g (hp.imp_right ?_)
  intro hlt
  refine lt_of_le_of_lt ?_ hlt
  calc (∏ a : Fin m, max 1 (g a).totalDegree)
      ≤ ∏ _a : Fin m, r := Finset.prod_le_prod fun a _ => max_le hr (hdeg a)
    _ = r ^ m := by simp

/-! ## §3. Sharp Positive-Characteristic Jacobian Obstructions -/

private theorem irreducible_X_zero_add {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (q : MvPolynomial (Fin n) R) :
    Irreducible (X 0 + rename Fin.succ q : MvPolynomial (Fin (n + 1)) R) := by
  let e := MvPolynomial.finSuccEquiv R n
  rw [← MulEquiv.irreducible_iff e.toMulEquiv]
  have hren : e (rename Fin.succ q) = Polynomial.C q := by
    have hcomp : e.toAlgHom.comp (MvPolynomial.rename Fin.succ) =
        Polynomial.CAlgHom (R := R) (A := MvPolynomial (Fin n) R) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, rename_X]
      exact MvPolynomial.finSuccEquiv_X_succ
    exact AlgHom.congr_fun hcomp q
  have he : e.toMulEquiv (X 0 + rename Fin.succ q) = Polynomial.X + Polynomial.C q := by
    change e (X 0 + rename Fin.succ q) = Polynomial.X + Polynomial.C q
    rw [map_add, MvPolynomial.finSuccEquiv_X_zero, hren]
  rw [he]
  exact (Polynomial.monic_X_add_C q).irreducible_of_degree_eq_one (Polynomial.degree_X_add_C q)

/-- **Sharp Kähler–Koszul Wedge Obstruction at `r = p, m = 2`:** for every prime `p`,
`g 0 = X 0 ^ p + X 2` and `g 1 = X 1 ^ p + X 2` in `MvPolynomial (Fin 3) (ZMod p)` are irreducible
and algebraically independent over `ZMod p`, yet every `2 × 2` Jacobian minor vanishes. -/
theorem koszul_jacobian_wedge_obstruction_charP (p : ℕ) [Fact p.Prime] :
    let g : Fin 2 → MvPolynomial (Fin 3) (ZMod p) :=
      ![X 0 ^ p + X 2, X 1 ^ p + X 2]
    Irreducible (g 0) ∧ Irreducible (g 1) ∧
      AlgebraicIndependent (ZMod p) g ∧
      ∀ c : Fin 2 ↪ Fin 3, ((jacobianMatrix g).submatrix id c).det = 0 := by
  classical
  have hp : p.Prime := Fact.out
  intro g
  let σ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 2
  let eσ := MvPolynomial.renameEquiv (ZMod p) σ
  have hirr0 : Irreducible (g 0) := by
    have h0 : eσ.toMulEquiv
        (X 0 + rename Fin.succ (X (1 : Fin 2) ^ p : MvPolynomial (Fin 2) (ZMod p))) = g 0 := by
      change eσ (X 0 + rename Fin.succ (X (1 : Fin 2) ^ p)) = g 0
      simp [eσ, σ, g, add_comm]
    rw [← h0, MulEquiv.irreducible_iff eσ.toMulEquiv]
    exact irreducible_X_zero_add _
  have hirr1 : Irreducible (g 1) := by
    have h1 : eσ.toMulEquiv
        (X 0 + rename Fin.succ (X (0 : Fin 2) ^ p : MvPolynomial (Fin 2) (ZMod p))) = g 1 := by
      change eσ (X 0 + rename Fin.succ (X (0 : Fin 2) ^ p)) = g 1
      have hswap1 : σ 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
      have hswap0 : σ 0 = 2 := Equiv.swap_apply_left (0 : Fin 3) 2
      simp only [eσ, renameEquiv_apply, map_add, map_pow, rename_X, Fin.succ_zero_eq_one,
        hswap0, hswap1, g, Matrix.cons_val_one, Matrix.cons_val_zero, add_comm]
    rw [← h1, MulEquiv.irreducible_iff eσ.toMulEquiv]
    exact irreducible_X_zero_add _
  have hind : AlgebraicIndependent (ZMod p) g := by
    rw [algebraicIndependent_iff]
    intro Q hQ
    let ev0 : MvPolynomial (Fin 3) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin 2) (ZMod p) :=
      aeval ![X 0, X 1, 0]
    let fpow : Fin 2 → MvPolynomial (Fin 2) (ZMod p) := ![X 0 ^ p, X 1 ^ p]
    have hQ' : aeval fpow Q = 0 := by
      have hcomp : aeval fpow Q = ev0 (aeval g Q) := by
        rw [comp_aeval_apply g ev0 Q]
        congr 2
        funext i
        fin_cases i <;> simp [ev0, g, fpow]
      rw [hcomp, hQ, map_zero]
    have hsmul_inj : Function.Injective (fun μ : Fin 2 →₀ ℕ => p • μ) := by
      intro μ₁ μ₂ h
      ext i
      have hi := congrArg (fun f : Fin 2 →₀ ℕ => f i) h
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hi
      exact Nat.mul_left_cancel hp.pos hi
    ext μ
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    have hcoeff : (aeval fpow Q).coeff (p • μ) = Q.coeff μ := by
      conv_lhs => rw [Q.as_sum, map_sum, coeff_sum]
      have hterm (ν : Fin 2 →₀ ℕ) :
          aeval fpow (monomial ν (Q.coeff ν)) = monomial (p • ν) (Q.coeff ν) := by
        rw [aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_two]
        simp only [fpow, Matrix.cons_val_zero, Matrix.cons_val_one, X,
          monomial_pow, monomial_mul_monomial, one_pow, mul_one, C_mul_monomial]
        refine congrArg (fun e => monomial e (Q.coeff ν)) (Finsupp.ext fun i => ?_)
        fin_cases i <;> simp [mul_comm]
      by_cases hμ : μ ∈ Q.support
      · rw [Finset.sum_eq_single μ]
        · rw [hterm, coeff_monomial, ite_eq_left rfl]
        · intro ν _ hne
          rw [hterm, coeff_monomial, ite_eq_right fun h => hne (hsmul_inj h)]
        · intro hnot; exact absurd hμ hnot
      · rw [notMem_support_iff.mp hμ]
        refine Finset.sum_eq_zero fun ν hν => ?_
        have hne : ν ≠ μ := fun h => hμ (h ▸ hν)
        rw [hterm, coeff_monomial, ite_eq_right fun h => hne (hsmul_inj h)]
    rw [← hcoeff, hQ', AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hdet : ∀ c : Fin 2 ↪ Fin 3, ((jacobianMatrix g).submatrix id c).det = 0 := by
    intro c
    have hrow : ∀ j : Fin 3, jacobianMatrix g 0 j = jacobianMatrix g 1 j := by
      intro j
      simp only [jacobianMatrix, Matrix.of_apply, g, Matrix.cons_val_zero, Matrix.cons_val_one,
        map_add, pderiv_pow]
      have hp0 : (p : MvPolynomial (Fin 3) (ZMod p)) = 0 := by
        rw [show (p : MvPolynomial (Fin 3) (ZMod p)) = C (p : ZMod p) from (map_natCast C p).symm,
          CharP.cast_eq_zero (ZMod p) p, map_zero]
      simp only [hp0, zero_mul, zero_add]
    exact Matrix.det_zero_of_row_eq (by decide : (0 : Fin 2) ≠ 1)
      (funext fun j => hrow (c j))
  exact ⟨hirr0, hirr1, hind, hdet⟩

/-- **Sharp Refutation of Naive `p > r` (`r = 3, m = 3, p = 5 > 3`):** the three degree-`≤ 3`
monomials `X 1 * X 2`, `X 0 * X 2 ^ 2`, `X 0 ^ 2 * X 1` over `ZMod 5` are algebraically
independent (`det_ℤ [[0,1,1],[1,0,2],[2,1,0]] = 5 ≠ 0`), yet their `3 × 3` Jacobian determinant
vanishes identically (`5 * X 0 ^ 2 * X 1 * X 2 ^ 2 = 0` in `ZMod 5`). -/
theorem naive_char_gt_deg_refuted_mod_five :
    let g : Fin 3 → MvPolynomial (Fin 3) (ZMod 5) :=
      ![X 1 * X 2, X 0 * X 2 ^ 2, X 0 ^ 2 * X 1]
    (∀ a : Fin 3, (g a).totalDegree ≤ 3) ∧
      AlgebraicIndependent (ZMod 5) g ∧
      (jacobianMatrix g).det = 0 := by
  classical
  intro g
  have hdeg : ∀ a : Fin 3, (g a).totalDegree ≤ 3 := by
    intro a
    fin_cases a
    · exact (totalDegree_mul _ _).trans (by
        have h1 := totalDegree_X_le (R := ZMod 5) (1 : Fin 3)
        have h2 := totalDegree_X_le (R := ZMod 5) (2 : Fin 3)
        omega)
    · exact (totalDegree_mul _ _).trans (by
        have h1 := totalDegree_X_le (R := ZMod 5) (0 : Fin 3)
        have h2 := (totalDegree_pow (X (2 : Fin 3) : MvPolynomial (Fin 3) (ZMod 5)) 2).trans
          (Nat.mul_le_mul_left 2 (totalDegree_X_le (2 : Fin 3)))
        omega)
    · exact (totalDegree_mul _ _).trans (by
        have h1 := (totalDegree_pow (X (0 : Fin 3) : MvPolynomial (Fin 3) (ZMod 5)) 2).trans
          (Nat.mul_le_mul_left 2 (totalDegree_X_le (0 : Fin 3)))
        have h2 := totalDegree_X_le (R := ZMod 5) (1 : Fin 3)
        omega)
  have hind : AlgebraicIndependent (ZMod 5) g := by
    rw [algebraicIndependent_iff]
    intro Q hQ
    let mapExp : (Fin 3 →₀ ℕ) → (Fin 3 →₀ ℕ) := fun μ =>
      Finsupp.equivFunOnFinite.symm ![μ 1 + 2 * μ 2, μ 0 + μ 2, μ 0 + 2 * μ 1]
    have hmap_inj : Function.Injective mapExp := by
      intro μ ν h
      have h0 : μ 1 + 2 * μ 2 = ν 1 + 2 * ν 2 :=
        congrArg (fun f : Fin 3 →₀ ℕ => f 0) h
      have h1 : μ 0 + μ 2 = ν 0 + ν 2 :=
        congrArg (fun f : Fin 3 →₀ ℕ => f 1) h
      have h2 : μ 0 + 2 * μ 1 = ν 0 + 2 * ν 1 :=
        congrArg (fun f : Fin 3 →₀ ℕ => f 2) h
      ext i
      fin_cases i
      · change μ 0 = ν 0; omega
      · change μ 1 = ν 1; omega
      · change μ 2 = ν 2; omega
    have hterm (ν : Fin 3 →₀ ℕ) :
        aeval g (monomial ν (Q.coeff ν)) = monomial (mapExp ν) (Q.coeff ν) := by
      rw [aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_three]
      simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        X, monomial_pow, monomial_mul_monomial, one_pow, mul_one, C_mul_monomial]
      refine congrArg (fun e => monomial e (Q.coeff ν)) (Finsupp.ext fun i => ?_)
      fin_cases i <;> simp [mapExp] <;> ring
    ext μ
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    have hcoeff : (aeval g Q).coeff (mapExp μ) = Q.coeff μ := by
      conv_lhs => rw [Q.as_sum, map_sum, coeff_sum]
      by_cases hμ : μ ∈ Q.support
      · rw [Finset.sum_eq_single μ]
        · rw [hterm, coeff_monomial, ite_eq_left rfl]
        · intro ν _ hne
          rw [hterm, coeff_monomial, ite_eq_right fun h => hne (hmap_inj h)]
        · intro hnot; exact absurd hμ hnot
      · rw [notMem_support_iff.mp hμ]
        refine Finset.sum_eq_zero fun ν hν => ?_
        have hne : ν ≠ μ := fun h => hμ (h ▸ hν)
        rw [hterm, coeff_monomial, ite_eq_right fun h => hne (hmap_inj h)]
    rw [← hcoeff, hQ, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hdet : (jacobianMatrix g).det = 0 := by
    rw [Matrix.det_fin_three]
    have hp00 : jacobianMatrix g 0 0 = 0 := by simp [jacobianMatrix, g, pderiv_X]
    have hp01 : jacobianMatrix g 0 1 = X 2 := by simp [jacobianMatrix, g, pderiv_X]
    have hp02 : jacobianMatrix g 0 2 = X 1 := by simp [jacobianMatrix, g, pderiv_X]
    have hp10 : jacobianMatrix g 1 0 = X 2 ^ 2 := by simp [jacobianMatrix, g, pderiv_X]
    have hp11 : jacobianMatrix g 1 1 = 0 := by simp [jacobianMatrix, g, pderiv_X]
    have hp12 : jacobianMatrix g 1 2 = 2 * X 0 * X 2 := by simp [jacobianMatrix, g, pderiv_X]; ring
    have hp20 : jacobianMatrix g 2 0 = 2 * X 0 * X 1 := by simp [jacobianMatrix, g, pderiv_X]; ring
    have hp21 : jacobianMatrix g 2 1 = X 0 ^ 2 := by simp [jacobianMatrix, g, pderiv_X]
    have hp22 : jacobianMatrix g 2 2 = 0 := by simp [jacobianMatrix, g, pderiv_X]
    rw [hp00, hp01, hp02, hp10, hp11, hp12, hp20, hp21, hp22]
    have h5 : (5 : MvPolynomial (Fin 3) (ZMod 5)) = 0 := by
      rw [show (5 : MvPolynomial (Fin 3) (ZMod 5)) = C (5 : ZMod 5) from (map_natCast C 5).symm,
        show (5 : ZMod 5) = 0 from rfl, map_zero]
    calc (0 : MvPolynomial (Fin 3) (ZMod 5)) * 0 * 0 - 0 * (2 * X 0 * X 2) * X 0 ^ 2 -
          X 2 * X 2 ^ 2 * 0 + X 2 * (2 * X 0 * X 2) * (2 * X 0 * X 1) +
          X 1 * X 2 ^ 2 * X 0 ^ 2 - X 1 * 0 * (2 * X 0 * X 1)
        = (5 : MvPolynomial (Fin 3) (ZMod 5)) * (X 0 ^ 2 * X 1 * X 2 ^ 2) := by ring
      _ = 0 := by rw [h5, zero_mul]
  exact ⟨hdeg, hind, hdet⟩

/-! ## §4. Finite-Field BMS Depth-4 Hitting Set & Heintz–Schnorr–Agrawal Lower Bound -/

/-- Sparse Schwartz–Zippel shift existence: every nonzero polynomial `P` of total degree at most `W`
is nonvanishing on some `W`-sparse shift `bmsSparseShift n W supp vals` with entries in
`insert 0 T_shift`, provided `W = 0 ∨ W < T_shift.card`. -/
private theorem exists_bmsSparseShift_eval_ne_zero {F : Type*} [Field F] [DecidableEq F]
    {n W : ℕ} (hn : 1 ≤ n) {P : MvPolynomial (Fin n) F} (hP : P ≠ 0) (hdeg : P.totalDegree ≤ W)
    {T_shift : Finset F} (hT : W = 0 ∨ W < T_shift.card) :
    ∃ (supp : Fin W → Fin n) (vals : Fin W → F),
      (∀ ℓ, vals ℓ ∈ insert (0 : F) T_shift) ∧
        MvPolynomial.eval (bmsSparseShift n W supp vals) P ≠ 0 := by
  classical
  rcases hT with rfl | hT_lt
  · refine ⟨Fin.elim0, Fin.elim0, fun ℓ => Fin.elim0 ℓ, ?_⟩
    have hdg0 : P.totalDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    rw [totalDegree_eq_zero_iff_eq_C] at hdg0
    rw [hdg0, eval_C]
    intro hc0
    apply hP
    rw [hdg0, hc0, map_zero]
  obtain ⟨μ, hμ⟩ := support_nonempty.mpr hP
  have hcard : μ.support.card ≤ W := by
    have h1 : μ.support.card ≤ μ.sum fun _ e => e := by
      rw [Finsupp.sum]
      calc μ.support.card = ∑ _i ∈ μ.support, 1 := by simp
        _ ≤ ∑ i ∈ μ.support, μ i := Finset.sum_le_sum fun i hi =>
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    exact h1.trans ((le_totalDegree hμ).trans hdeg)
  let restrict : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial μ.support F :=
    aeval fun i : Fin n => if hi : i ∈ μ.support then X ⟨i, hi⟩ else 0
  let μ' : μ.support →₀ ℕ := μ.comapDomain Subtype.val Subtype.val_injective.injOn
  have hrest_coeff : (restrict P).coeff μ' = P.coeff μ := by
    conv_lhs => rw [P.as_sum, map_sum, coeff_sum]
    rw [Finset.sum_eq_single μ]
    · rw [aeval_monomial, algebraMap_eq, coeff_C_mul]
      have hprod : (μ.prod fun i k =>
            (if hi : i ∈ μ.support then (X ⟨i, hi⟩ : MvPolynomial μ.support F) else 0) ^ k) =
          monomial μ' 1 := by
        rw [monomial_eq, map_one, one_mul, Finsupp.prod,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        refine Finset.prod_bij (fun i hi => ⟨i, hi⟩) (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun u _ => ⟨u.val, u.property, Subtype.ext rfl⟩) (fun i hi => ?_)
        simp only [dite_eq_left hi, μ', Finsupp.comapDomain_apply]
      rw [hprod, coeff_monomial, ite_eq_left rfl, mul_one]
    · intro ν hν hne
      rw [aeval_monomial, algebraMap_eq, coeff_C_mul]
      by_cases hsub : ν.support ⊆ μ.support
      · let ν' : μ.support →₀ ℕ := ν.comapDomain Subtype.val Subtype.val_injective.injOn
        have hprod : (ν.prod fun i k =>
              (if hi : i ∈ μ.support then (X ⟨i, hi⟩ : MvPolynomial μ.support F) else 0) ^ k) =
            monomial ν' 1 := by
          rw [monomial_eq, map_one, one_mul,
            Finsupp.prod_of_support_subset _ hsub _ (fun _ _ => pow_zero _),
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
          refine Finset.prod_bij (fun i hi => ⟨i, hi⟩) (fun _ _ => mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun u _ => ⟨u.val, u.property, Subtype.ext rfl⟩) (fun i hi => ?_)
          simp only [dite_eq_left hi, ν', Finsupp.comapDomain_apply]
        have hν'_ne : ν' ≠ μ' := by
          intro heq
          apply hne
          ext i
          by_cases hi : i ∈ μ.support
          · have h1 := congrArg (fun f : μ.support →₀ ℕ => f ⟨i, hi⟩) heq
            simpa only [ν', μ', Finsupp.comapDomain_apply] using h1
          · have hi' : i ∉ ν.support := fun h => hi (hsub h)
            rw [Finsupp.notMem_support_iff.mp hi', Finsupp.notMem_support_iff.mp hi]
        rw [hprod, coeff_monomial, ite_eq_right hν'_ne, mul_zero]
      · rw [Finset.not_subset] at hsub
        obtain ⟨i₀, hi₀_ν, hi₀_μ⟩ := hsub
        have hzero : (ν.prod fun i k =>
              (if hi : i ∈ μ.support then (X ⟨i, hi⟩ : MvPolynomial μ.support F) else 0) ^ k) =
            0 := by
          rw [Finsupp.prod]
          refine Finset.prod_eq_zero hi₀_ν ?_
          rw [dite_eq_right hi₀_μ, zero_pow (Finsupp.mem_support_iff.mp hi₀_ν)]
        rw [hzero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, mul_zero]
    · intro hnot; exact absurd hμ hnot
  have hrest_ne : restrict P ≠ 0 := by
    intro h0
    have hc := hrest_coeff
    rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    exact mem_support_iff.mp hμ hc.symm
  have hrest_deg : (restrict P).totalDegree ≤ W := by
    refine (totalDegree_aeval_le (fun i => ?_) P).trans hdeg
    split_ifs
    · exact totalDegree_X_le _
    · simp
  obtain ⟨b, hb_mem, hb_ne⟩ :=
    MvPolynomial.exists_eval_ne_zero_of_totalDegree_lt_card hrest_ne
      (lt_of_le_of_lt hrest_deg hT_lt)
  let eμ : Fin μ.support.card ≃ μ.support :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe μ.support)).symm
  let supp : Fin W → Fin n := fun ℓ =>
    if h : ℓ.val < μ.support.card then (eμ ⟨ℓ.val, h⟩).val else ⟨0, hn⟩
  let vals : Fin W → F := fun ℓ =>
    if h : ℓ.val < μ.support.card then b (eμ ⟨ℓ.val, h⟩) else 0
  refine ⟨supp, vals, ?_, ?_⟩
  · intro ℓ
    dsimp only [vals]
    split_ifs
    · exact Finset.mem_insert_of_mem (hb_mem _)
    · exact Finset.mem_insert_self _ _
  · have hev_eq : MvPolynomial.eval (bmsSparseShift n W supp vals) P =
        MvPolynomial.eval b (restrict P) := by
      rw [MvPolynomial.eval_aeval]
      congr 2
      funext i
      unfold bmsSparseShift
      by_cases hi : i ∈ μ.support
      · rw [dite_eq_left hi, eval_X]
        let ℓ₀ : Fin W := ⟨(eμ.symm ⟨i, hi⟩).val, lt_of_lt_of_le (eμ.symm ⟨i, hi⟩).isLt hcard⟩
        rw [Finset.sum_eq_single ℓ₀]
        · have hlt : ℓ₀.val < μ.support.card := (eμ.symm ⟨i, hi⟩).isLt
          have heq : eμ ⟨ℓ₀.val, hlt⟩ = ⟨i, hi⟩ := by
            change eμ (eμ.symm ⟨i, hi⟩) = ⟨i, hi⟩
            exact eμ.apply_symm_apply ⟨i, hi⟩
          simp only [supp, vals, dite_eq_left hlt, heq, ↓reduceIte]
        · intro ℓ _ hne
          by_cases hlt : ℓ.val < μ.support.card
          · have hneq : supp ℓ ≠ i := by
              intro hsi
              apply hne
              have heq : eμ ⟨ℓ.val, hlt⟩ = ⟨i, hi⟩ := by
                apply Subtype.ext
                simpa only [supp, dite_eq_left hlt] using hsi
              have hidx := congrArg eμ.symm heq
              rw [eμ.symm_apply_apply] at hidx
              exact Fin.ext (congrArg (Fin.val : Fin μ.support.card → ℕ) hidx)
            rw [ite_eq_right hneq]
          · simp only [vals, dite_eq_right hlt, ite_self]
        · intro hnot; exact absurd (mem_univ ℓ₀) hnot
      · rw [dite_eq_right hi, map_zero]
        refine Finset.sum_eq_zero fun ℓ _ => ?_
        by_cases hlt : ℓ.val < μ.support.card
        · have hneq : supp ℓ ≠ i := by
            intro hsi
            have hsi' : (eμ ⟨ℓ.val, hlt⟩).val = i := by
              simpa only [supp, dite_eq_left hlt] using hsi
            exact hi (hsi' ▸ (eμ ⟨ℓ.val, hlt⟩).property)
          rw [ite_eq_right hneq]
        · simp only [vals, dite_eq_right hlt, ite_self]
    rw [hev_eq]
    exact hb_ne

private def mixedRadixWeight {k : ℕ} (rad : Fin k → ℕ) (i : Fin k) : ℕ :=
  ∏ j ∈ Finset.univ.filter (· < i), rad j

private theorem sum_prefix_mixedRadixWeight_lt {k : ℕ} (rad : Fin k → ℕ) (m : Fin k →₀ ℕ)
    (hm : ∀ i, m i < rad i) :
    ∀ b : ℕ, b ≤ k →
      ∑ i ∈ Finset.univ.filter (fun j : Fin k => j.val < b), m i * mixedRadixWeight rad i <
        ∏ j ∈ Finset.univ.filter (fun j : Fin k => j.val < b), rad j := by
  intro b
  induction b with
  | zero =>
    intro _
    simp
  | succ b ih =>
    intro hbk
    let i₀ : Fin k := ⟨b, hbk⟩
    have hfilt : Finset.univ.filter (fun j : Fin k => j.val < b + 1) =
        insert i₀ (Finset.univ.filter (fun j : Fin k => j.val < b)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, i₀]
      omega
    have hi₀_not : i₀ ∉ Finset.univ.filter (fun j : Fin k => j.val < b) := by
      simp [i₀]
    have hwi₀ : mixedRadixWeight rad i₀ =
        ∏ j ∈ Finset.univ.filter (fun j : Fin k => j.val < b), rad j := rfl
    rw [hfilt, Finset.sum_insert hi₀_not, Finset.prod_insert hi₀_not]
    have hlt := ih (Nat.le_of_succ_le hbk)
    rw [← hwi₀] at hlt ⊢
    have hstep : m i₀ * mixedRadixWeight rad i₀ + mixedRadixWeight rad i₀ =
        (m i₀ + 1) * mixedRadixWeight rad i₀ := by ring
    have hle : (m i₀ + 1) * mixedRadixWeight rad i₀ ≤ rad i₀ * mixedRadixWeight rad i₀ :=
      Nat.mul_le_mul_right _ (hm i₀)
    omega

private theorem weight_mixedRadixWeight_lt_prod {k : ℕ} (rad : Fin k → ℕ) (m : Fin k →₀ ℕ)
    (hm : ∀ i, m i < rad i) :
    Finsupp.weight (mixedRadixWeight rad) m < ∏ i : Fin k, rad i := by
  have h := sum_prefix_mixedRadixWeight_lt rad m hm k (le_refl k)
  have hall : Finset.univ.filter (fun j : Fin k => j.val < k) = Finset.univ := by
    ext j; simp
  rw [hall] at h
  have hw : Finsupp.weight (mixedRadixWeight rad) m =
      ∑ i : Fin k, m i * mixedRadixWeight rad i := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    refine Finset.sum_congr rfl fun i _ => by simp
  rwa [hw]

private theorem weight_mixedRadixWeight_lt_of_max_diff {k : ℕ} (rad : Fin k → ℕ)
    {m₁ m₂ : Fin k →₀ ℕ} (hm₁ : ∀ i, m₁ i < rad i)
    {i₀ : Fin k} (hlt : m₁ i₀ < m₂ i₀) (heq : ∀ i : Fin k, i₀ < i → m₁ i = m₂ i) :
    Finsupp.weight (mixedRadixWeight rad) m₁ < Finsupp.weight (mixedRadixWeight rad) m₂ := by
  have hw (m : Fin k →₀ ℕ) : Finsupp.weight (mixedRadixWeight rad) m =
      ∑ i ∈ Finset.univ.filter (fun j : Fin k => j.val < i₀.val), m i * mixedRadixWeight rad i +
      m i₀ * mixedRadixWeight rad i₀ +
      ∑ i ∈ Finset.univ.filter (fun j : Fin k => i₀ < j), m i * mixedRadixWeight rad i := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    have hsplit : (Finset.univ : Finset (Fin k)) =
        insert i₀ (Finset.univ.filter (fun j : Fin k => j.val < i₀.val) ∪
          Finset.univ.filter (fun j : Fin k => i₀ < j)) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]
      rcases lt_trichotomy j.val i₀.val with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inr h)
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin k => j.val < i₀.val))
        (Finset.univ.filter (fun j : Fin k => i₀ < j)) := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2
      have h2' : i₀.val < j.val := h2
      omega
    have hi₀_not : i₀ ∉ Finset.univ.filter (fun j : Fin k => j.val < i₀.val) ∪
        Finset.univ.filter (fun j : Fin k => i₀ < j) := by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl,
        or_self, not_false_eq_true]
    conv_lhs => rw [hsplit]
    rw [Finset.sum_insert hi₀_not, Finset.sum_union hdisj]
    have hterm : ∀ x : Fin k, m x • mixedRadixWeight rad x = m x * mixedRadixWeight rad x :=
      fun _ => smul_eq_mul _ _
    simp only [hterm]
    ring
  rw [hw m₁, hw m₂]
  have hupper : ∑ i ∈ Finset.univ.filter (fun j : Fin k => i₀ < j), m₁ i * mixedRadixWeight rad i =
      ∑ i ∈ Finset.univ.filter (fun j : Fin k => i₀ < j), m₂ i * mixedRadixWeight rad i :=
    Finset.sum_congr rfl fun i hi => by rw [heq i (Finset.mem_filter.mp hi).2]
  have hlow := sum_prefix_mixedRadixWeight_lt rad m₁ hm₁ i₀.val (le_of_lt i₀.isLt)
  have hwi₀ : mixedRadixWeight rad i₀ =
      ∏ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i₀.val), rad j := rfl
  rw [← hwi₀] at hlow
  have hmid : (m₁ i₀ + 1) * mixedRadixWeight rad i₀ ≤ m₂ i₀ * mixedRadixWeight rad i₀ :=
    Nat.mul_le_mul_right _ hlt
  have hstep : mixedRadixWeight rad i₀ + m₁ i₀ * mixedRadixWeight rad i₀ =
      (m₁ i₀ + 1) * mixedRadixWeight rad i₀ := by ring
  omega

private theorem weight_mixedRadixWeight_injOn {k : ℕ} (rad : Fin k → ℕ)
    {m₁ m₂ : Fin k →₀ ℕ} (hm₁ : ∀ i, m₁ i < rad i) (hm₂ : ∀ i, m₂ i < rad i)
    (heq : Finsupp.weight (mixedRadixWeight rad) m₁ = Finsupp.weight (mixedRadixWeight rad) m₂) :
    m₁ = m₂ := by
  by_contra hne
  have hdiff : (Finset.univ.filter fun i : Fin k => m₁ i ≠ m₂ i).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    exact hne (Finsupp.ext fun i => not_not.mp (hemp (Finset.mem_univ i)))
  let i₀ := (Finset.univ.filter fun i : Fin k => m₁ i ≠ m₂ i).max' hdiff
  have hi₀_mem : i₀ ∈ Finset.univ.filter fun i : Fin k => m₁ i ≠ m₂ i := Finset.max'_mem _ hdiff
  have hi₀_ne : m₁ i₀ ≠ m₂ i₀ := (Finset.mem_filter.mp hi₀_mem).2
  have hgt_eq : ∀ i : Fin k, i₀ < i → m₁ i = m₂ i := by
    intro i hi
    by_contra hneq
    have hle := Finset.le_max' (Finset.univ.filter fun j : Fin k => m₁ j ≠ m₂ j) i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneq⟩)
    exact (not_le_of_gt hi) hle
  rcases Nat.lt_or_gt_of_ne hi₀_ne with hlt | hgt
  · exact (ne_of_lt (weight_mixedRadixWeight_lt_of_max_diff rad hm₁ hlt hgt_eq)) heq
  · exact (ne_of_gt (weight_mixedRadixWeight_lt_of_max_diff rad hm₂ hgt
      fun i hi => (hgt_eq i hi).symm)) heq

/-- Base-`n` mixed-radix weights equal `n ^ j.val`. -/
private theorem mixedRadixWeight_const (n q : ℕ) (j : Fin q) :
    mixedRadixWeight (fun _ : Fin q => n) j = n ^ j.val := by
  unfold mixedRadixWeight
  rw [Finset.prod_const]
  congr 1
  have hbij : (Finset.univ.filter (· < j)).card = (Finset.range j.val).card := by
    refine Finset.card_bij (fun k _ => k.val)
      (fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
      (fun a _ b _ h => Fin.ext h)
      (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.mp hm) j.isLt⟩,
        Finset.mem_filter.mpr ⟨mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
  rw [hbij, Finset.card_range]

/-- **Base-`n` Vandermonde-Kronecker determinant expansion:** for any `q × n` matrix `A` over a
commutative ring `F`, the univariate polynomial `det (A * V(X))` where `V(X)_{i, j} = X^{i * n^j}`
has coefficient `(A.submatrix id c₀).det` at degree `∑ j, (c₀ j).val * n ^ j.val` and has
`natDegree < n ^ q` whenever `1 ≤ n`. -/
private theorem coeff_and_natDegree_det_mul_vandermondeKronecker {F : Type*} [CommRing F]
    {n q : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin q) (Fin n) F) :
    let V : Matrix (Fin n) (Fin q) (Polynomial F) :=
      Matrix.of fun i j => Polynomial.X ^ (i.val * n ^ j.val)
    let Q : Polynomial F := (A.map Polynomial.C * V).det
    (∀ c₀ : Fin q → Fin n,
      Q.coeff (∑ j : Fin q, (c₀ j).val * n ^ j.val) = (A.submatrix id c₀).det) ∧
    (Q = 0 ∨ Q.natDegree < n ^ q) := by
  classical
  intro V Q
  let E : (Fin q → Fin n) → ℕ := fun c => ∑ j : Fin q, (c j).val * n ^ j.val
  have hE_eq (c : Fin q → Fin n) :
      E c = Finsupp.weight (mixedRadixWeight (fun _ : Fin q => n))
        (Finsupp.equivFunOnFinite.symm fun j => (c j).val) := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_mul, mixedRadixWeight_const]
    rfl
  have hE_inj : Function.Injective E := by
    intro c₁ c₂ h
    rw [hE_eq, hE_eq] at h
    have hfs := weight_mixedRadixWeight_injOn (fun _ : Fin q => n)
      (fun j => (c₁ j).isLt) (fun j => (c₂ j).isLt) h
    funext j
    have hj := congrArg (fun f : Fin q →₀ ℕ => f j) hfs
    exact Fin.ext hj
  have hE_lt (c : Fin q → Fin n) : E c < n ^ q := by
    rw [hE_eq]
    have hlt := weight_mixedRadixWeight_lt_prod (fun _ : Fin q => n)
      (Finsupp.equivFunOnFinite.symm fun j => (c j).val) (fun j => (c j).isLt)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hlt
  have hQ_eq : Q = ∑ c : Fin q → Fin n, Polynomial.C ((A.submatrix id c).det) *
      Polynomial.X ^ E c := by
    dsimp only [Q]
    rw [Matrix.det_apply]
    have hprod_sum (σ : Equiv.Perm (Fin q)) :
        (∏ j : Fin q, (A.map Polynomial.C * V) (σ j) j) =
        ∑ c : Fin q → Fin n,
          Polynomial.C (∏ j : Fin q, A (σ j) (c j)) * Polynomial.X ^ E c := by
      have hentry (j : Fin q) :
          (A.map Polynomial.C * V) (σ j) j =
          ∑ i : Fin n, Polynomial.C (A (σ j) i) * Polynomial.X ^ (i.val * n ^ j.val) := by
        simp only [Matrix.mul_apply, Matrix.map_apply, V, Matrix.of_apply]
      simp_rw [hentry]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
    simp_rw [hprod_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.det_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul, Units.smul_def, zsmul_eq_mul, map_mul, map_intCast, mul_assoc]
    simp only [Matrix.submatrix_apply, id_eq]
  refine ⟨fun c₀ => ?_, ?_⟩
  · change Q.coeff (E c₀) = (A.submatrix id c₀).det
    rw [hQ_eq]
    have hsum_coeff :
        (∑ c : Fin q → Fin n, Polynomial.C ((A.submatrix id c).det) * Polynomial.X ^ E c).coeff
          (E c₀) =
        ∑ c : Fin q → Fin n,
          (Polynomial.C ((A.submatrix id c).det) * Polynomial.X ^ E c).coeff (E c₀) :=
      map_sum (Polynomial.lcoeff F (E c₀)) _ _
    rw [hsum_coeff, Finset.sum_eq_single c₀]
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro c _ hne
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right fun h => hne (hE_inj h.symm)]
    · intro hnot; exact absurd (mem_univ c₀) hnot
  · by_cases hQ0 : Q = 0
    · exact Or.inl hQ0
    · right
      rw [hQ_eq]
      have hpos : 0 < n ^ q := Nat.pow_pos hn
      refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun c _ => ?_).trans_lt
        (Nat.sub_lt hpos Nat.zero_lt_one)
      have hlt : (Polynomial.C ((A.submatrix id c).det) * Polynomial.X ^ E c).natDegree < n ^ q :=
        (Polynomial.natDegree_C_mul_le _ _).trans_lt
          ((Polynomial.natDegree_X_pow_le _).trans_lt (hE_lt c))
      omega

/-- **Finite-Field BMS Depth-4 Hitting-Set Soundness & Polynomial Cardinality:** over any field `F`
(finite prime field `ZMod p`, finite extension `𝔽_{p^k}` even with `p < n`, or characteristic zero)
with `p = 0 ∨ r ^ R < p` (`1 ≤ n`, `1 ≤ r`), `bmsFiniteFieldHittingSet` hits
`BoundedAlgRankDepthFourSet F n r R m d` whenever `R * (r - 1) = 0 ∨ R * (r - 1) < T_shift.card`,
`n ^ R ≤ T_param.card`, and `r * d < T_eval.card`, with explicit cardinality ceiling
`n ^ (R * (r - 1)) * (T_shift.card + 1) ^ (R * (r - 1)) * T_param.card * T_eval.card ^ R`. -/
theorem isHittingSet_bmsFiniteFieldHittingSet {F : Type*} [Field F] [DecidableEq F]
    {p n r R m d : ℕ} [CharP F p] (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hp : p = 0 ∨ r ^ R < p) {T_shift T_param T_eval : Finset F}
    (hshift : R * (r - 1) = 0 ∨ R * (r - 1) < T_shift.card)
    (hparam : n ^ R ≤ T_param.card)
    (heval : r * d < T_eval.card) :
    IsHittingSet (bmsFiniteFieldHittingSet F n r R T_shift T_param T_eval)
      (BoundedAlgRankDepthFourSet F n r R m d) ∧
    (bmsFiniteFieldHittingSet F n r R T_shift T_param T_eval).card ≤
      n ^ (R * (r - 1)) * (T_shift.card + 1) ^ (R * (r - 1)) *
        T_param.card * T_eval.card ^ R := by
  classical
  set W := R * (r - 1)
  let shifts : Finset (Fin n → F) :=
    ((Fintype.piFinset fun _ : Fin W => (Finset.univ : Finset (Fin n))) ×ˢ
      (Fintype.piFinset fun _ : Fin W => insert (0 : F) T_shift)).image
        fun q => bmsSparseShift n W q.fst q.snd
  refine ⟨?_, ?_⟩
  · -- Soundness: every nonzero `P ∈ BoundedAlgRankDepthFourSet` is hit.
    rintro P ⟨witness, rfl⟩ hP
    -- Step 1: pick a maximum-cardinality independent subfamily `B` of `witness.bottom`.
    let indSets : Finset (Finset (Fin m)) :=
      Finset.univ.filter fun S => AlgebraicIndependent F (fun b : S => witness.bottom b.val)
    have hEmptyMem : (∅ : Finset (Fin m)) ∈ indSets := by
      rw [Finset.mem_filter]
      refine ⟨mem_univ _, ?_⟩
      let fEmpty : (∅ : Finset (Fin m)) → (∅ : Set (MvPolynomial (Fin n) F)) := fun b =>
        False.elim (Finset.notMem_empty b.val b.property)
      have hEq : (fun b : (∅ : Finset (Fin m)) => witness.bottom b.val) = Subtype.val ∘ fEmpty :=
        funext fun b => False.elim (Finset.notMem_empty b.val b.property)
      rw [hEq]
      exact ((algebraicIndependent_empty_iff F (MvPolynomial (Fin n) F)).mpr
        (FaithfulSMul.algebraMap_injective F _)).comp fEmpty
          (fun b => False.elim (Finset.notMem_empty b.val b.property))
    obtain ⟨B, hBMem, hBMax⟩ := Finset.exists_max_image indSets Finset.card ⟨∅, hEmptyMem⟩
    have hBInd : AlgebraicIndependent F (fun b : B => witness.bottom b.val) :=
      (Finset.mem_filter.mp hBMem).2
    have hBMaxAll : ∀ S : Finset (Fin m),
        AlgebraicIndependent F (fun b : S => witness.bottom b.val) → S.card ≤ B.card :=
      fun S hS => hBMax S (Finset.mem_filter.mpr ⟨mem_univ _, hS⟩)
    set q := B.card
    have hqR : q ≤ R := witness.algRank_le B hBInd
    let eB : Fin q ≃ B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
    let f : Fin q → MvPolynomial (Fin n) F := fun u => witness.bottom (eB u).val
    have hf_ind : AlgebraicIndependent F f := hBInd.comp eB eB.injective
    have hf_deg : ∀ u : Fin q, (f u).totalDegree ≤ r := fun u => witness.bottom_deg_le (eB u).val
    -- Step 2: Perron Jacobian criterion gives a nonvanishing `q × q` Jacobian minor `D_poly`.
    have hp_q : p = 0 ∨ r ^ q < p := hp.imp id fun hlt =>
      lt_of_le_of_lt (Nat.pow_le_pow_right hr hqR) hlt
    obtain ⟨ι, hdet_ne⟩ :=
      (algebraicIndependent_iff_exists_jacobian_minor_ne_zero_of_charP_gt hr hp_q f hf_deg).mp
        hf_ind
    let D_poly : MvPolynomial (Fin n) F := ((jacobianMatrix f).submatrix id ι).det
    have hD_deg : D_poly.totalDegree ≤ W := by
      have h1 : D_poly.totalDegree ≤ Fintype.card (Fin q) * (r - 1) :=
        MvPolynomial.totalDegree_det_le ((jacobianMatrix f).submatrix id ι) (r - 1) fun a b =>
          (totalDegree_pderiv_le (f a) (ι b)).trans (Nat.sub_le_sub_right (hf_deg a) 1)
      rw [Fintype.card_fin] at h1
      exact h1.trans (Nat.mul_le_mul_right (r - 1) hqR)
    -- Step 3: sparse Schwartz–Zippel finds `a ∈ shifts` where `eval a D_poly ≠ 0`.
    obtain ⟨supp, vals, hvals_mem, ha_ne⟩ :=
      exists_bmsSparseShift_eval_ne_zero hn hdet_ne hD_deg hshift
    let a : Fin n → F := bmsSparseShift n W supp vals
    have ha_mem : a ∈ shifts := by
      refine Finset.mem_image.mpr ⟨(supp, vals), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
      · exact Fintype.mem_piFinset.mpr fun _ => mem_univ _
      · exact Fintype.mem_piFinset.mpr hvals_mem
    -- Step 4: base-`n` Vandermonde-Kronecker finds `s ∈ T_param` keeping `det ≠ 0`.
    let A : Matrix (Fin q) (Fin n) F := (jacobianMatrix f).map (MvPolynomial.eval a)
    have hA_minor : (A.submatrix id ι).det ≠ 0 := by
      change ((MvPolynomial.eval a).mapMatrix ((jacobianMatrix f).submatrix id ι)).det ≠ 0
      rw [← RingHom.map_det]
      exact ha_ne
    let V_poly : Matrix (Fin n) (Fin q) (Polynomial F) :=
      Matrix.of fun i j => Polynomial.X ^ (i.val * n ^ j.val)
    let Q_s : Polynomial F := (A.map Polynomial.C * V_poly).det
    obtain ⟨hQ_coeff, hQ_deg⟩ := coeff_and_natDegree_det_mul_vandermondeKronecker hn A
    have hQ_ne : Q_s ≠ 0 := by
      intro h0
      have hc : Q_s.coeff (∑ j : Fin q, (ι j).val * n ^ j.val) = (A.submatrix id ι).det :=
        hQ_coeff ι
      rw [h0, Polynomial.coeff_zero] at hc
      exact hA_minor hc.symm
    have hQ_lt : Q_s.natDegree < n ^ R :=
      lt_of_lt_of_le (hQ_deg.resolve_left hQ_ne) (Nat.pow_le_pow_right hn hqR)
    have hex_s : ∃ s ∈ T_param, Polynomial.eval s Q_s ≠ 0 := by
      by_contra hno
      push Not at hno
      have hsub : T_param.val ⊆ Q_s.roots := by
        intro s hs
        rw [Polynomial.mem_roots hQ_ne]
        exact hno s (Finset.mem_def.mpr hs)
      have hcard_le : T_param.card ≤ Q_s.roots.card := by
        have hnd : T_param.val.Nodup := T_param.nodup
        exact Multiset.card_le_card ((Multiset.le_iff_subset hnd).mpr hsub)
      have hroots_le := Polynomial.card_roots' Q_s
      omega
    obtain ⟨s, hs_mem, hs_ne⟩ := hex_s
    -- Step 5: affine-linear map `Φ : F[x_0..x_{n-1}] →ₐ[F] F[t_0..t_{R-1}]` preserves `B`.
    let Φ : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin R) F :=
      aeval fun i : Fin n => C (a i) + ∑ j : Fin R, C (s ^ (i.val * n ^ j.val)) * X j
    let jEmb : Fin q ↪ Fin R := Fin.castLEEmb hqR
    have hΦf_minor : ((jacobianMatrix (fun u : Fin q => Φ (f u))).submatrix id jEmb).det ≠ 0 := by
      intro hdet0
      apply hs_ne
      have hev0 : MvPolynomial.eval (0 : Fin R → F)
          ((jacobianMatrix (fun u : Fin q => Φ (f u))).submatrix id jEmb).det =
          Polynomial.eval s Q_s := by
        change (MvPolynomial.eval (0 : Fin R → F)) _ =
          (Polynomial.evalRingHom s) (A.map Polynomial.C * V_poly).det
        rw [RingHom.map_det (MvPolynomial.eval (0 : Fin R → F)),
          RingHom.map_det (Polynomial.evalRingHom s)]
        congr 1
        ext u j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq,
          jacobianMatrix, Matrix.of_apply, Matrix.mul_apply, V_poly, A]
        dsimp only [Φ]
        rw [pderiv_aeval, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, MvPolynomial.eval_aeval, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        have hpderiv_lin : pderiv (jEmb j)
            (C (a i) + ∑ k : Fin R, C (s ^ (i.val * n ^ k.val)) * X k) =
            C (s ^ (i.val * n ^ j.val)) := by
          rw [map_add, pderiv_C, zero_add, map_sum, Finset.sum_eq_single (jEmb j)]
          · rw [pderiv_C_mul, pderiv_X, Pi.single_eq_same, mul_one]; rfl
          · intro k _ hne
            rw [pderiv_C_mul, pderiv_X, Pi.single_eq_of_ne hne, mul_zero]
          · intro hnot; exact absurd (mem_univ _) hnot
        rw [hpderiv_lin, eval_C]
        congr 1
        congr 2
        funext l
        simp only [map_add, eval_C, map_sum, map_mul, eval_X, Pi.zero_apply, mul_zero,
          Finset.sum_const_zero, add_zero]
      rw [← hev0, hdet0, map_zero]
    have hΦB_ind : AlgebraicIndependent F (fun b : B => Φ (witness.bottom b.val)) := by
      have hcomp : (fun b : B => Φ (witness.bottom b.val)) =
          (fun u : Fin q => Φ (f u)) ∘ eB.symm := by
        funext b; simp [f]
      rw [hcomp]
      exact (exists_jacobian_minor_ne_zero_imp_algebraicIndependent _ ⟨jEmb, hΦf_minor⟩).comp
        eB.symm eB.symm.injective
    -- Step 6: BMS faithfulness preserves nonvanishing of `Φ P`.
    have hΦP_ne : Φ (aeval witness.bottom witness.topPoly) ≠ 0 := by
      intro h0
      exact hP ((aeval_map_eq_zero_iff_of_max_algebraicIndependent witness.bottom Φ B
        hBMaxAll hΦB_ind witness.topPoly).mp h0)
    -- Step 7: Schwartz–Zippel on `T_eval ^ R` hits `Φ P`, matching `bmsFieldPoint n R a s t`.
    have hΦP_deg : (Φ (aeval witness.bottom witness.topPoly)).totalDegree ≤ r * d := by
      have hΦ_deg : ∀ i : Fin n,
          (C (a i) + ∑ j : Fin R, C (s ^ (i.val * n ^ j.val)) * X j :
            MvPolynomial (Fin R) F).totalDegree ≤ 1 := by
        intro i
        refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
        refine totalDegree_finsetSum_le fun j _ => ?_
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add]
        exact totalDegree_X_le j
      have h1 := totalDegree_aeval_le hΦ_deg (aeval witness.bottom witness.topPoly)
      have h2 := totalDegree_aeval_le_mul witness.bottom_deg_le witness.topPoly
      exact h1.trans (h2.trans (by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_left r witness.top_deg_le))
    obtain ⟨t, ht_mem, ht_ne⟩ :=
      MvPolynomial.exists_eval_ne_zero_of_totalDegree_lt_card hΦP_ne (lt_of_le_of_lt hΦP_deg heval)
    refine ⟨bmsFieldPoint n R a s t, ?_, ?_⟩
    · unfold bmsFiniteFieldHittingSet
      dsimp only
      refine Finset.mem_biUnion.mpr ⟨a, ha_mem, Finset.mem_biUnion.mpr ⟨s, hs_mem, ?_⟩⟩
      exact Finset.mem_image.mpr ⟨t, Fintype.mem_piFinset.mpr ht_mem, rfl⟩
    · have heval_eq : MvPolynomial.eval t (Φ (aeval witness.bottom witness.topPoly)) =
          MvPolynomial.eval (bmsFieldPoint n R a s t) (aeval witness.bottom witness.topPoly) := by
        have hgen (Q : MvPolynomial (Fin n) F) :
            MvPolynomial.eval t (Φ Q) = MvPolynomial.eval (bmsFieldPoint n R a s t) Q := by
          dsimp only [Φ]
          rw [MvPolynomial.eval_aeval]
          congr 2
          funext i
          simp only [map_add, eval_C, map_sum, map_mul, eval_X, bmsFieldPoint]
        exact hgen _
      rw [← heval_eq]
      exact ht_ne
  · -- Cardinality ceiling.
    unfold bmsFiniteFieldHittingSet
    dsimp only
    have hshifts : shifts.card ≤ n ^ W * (T_shift.card + 1) ^ W := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Finset.card_insert_le _ _) W)
    calc (shifts.biUnion fun a => T_param.biUnion fun s =>
            (Fintype.piFinset fun _ : Fin R => T_eval).image (bmsFieldPoint n R a s)).card
        ≤ ∑ a ∈ shifts, (T_param.biUnion fun s =>
            (Fintype.piFinset fun _ : Fin R => T_eval).image (bmsFieldPoint n R a s)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ shifts, (T_param.card * T_eval.card ^ R) := by
          refine Finset.sum_le_sum fun a _ => Finset.card_biUnion_le.trans ?_
          calc ∑ s ∈ T_param, ((Fintype.piFinset fun _ : Fin R => T_eval).image
                  (bmsFieldPoint n R a s)).card
              ≤ ∑ _s ∈ T_param, (Fintype.piFinset fun _ : Fin R => T_eval).card :=
                Finset.sum_le_sum fun _ _ => Finset.card_image_le
            _ = T_param.card * T_eval.card ^ R := by
                rw [Finset.sum_const, smul_eq_mul, Fintype.card_piFinset]
                simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = shifts.card * (T_param.card * T_eval.card ^ R) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (n ^ W * (T_shift.card + 1) ^ W) * (T_param.card * T_eval.card ^ R) :=
          Nat.mul_le_mul_right _ hshifts
      _ = n ^ W * (T_shift.card + 1) ^ W * T_param.card * T_eval.card ^ R := by ring

/-- **Finite-Field Heintz–Schnorr–Agrawal Lower Bound:** over any field `F` with
`p = 0 ∨ r ^ R < p` and any monomial support `T` larger than the BMS hitting-set cardinality
ceiling, there exists a nonzero polynomial `f` supported on `T` that does not belong to
`BoundedAlgRankDepthFourSet F n r R m d`. -/
theorem exists_notMem_boundedAlgRankDepthFourSet_of_card_lt {F : Type*} [Field F]
    {p n r R m d : ℕ} [CharP F p] (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hp : p = 0 ∨ r ^ R < p) {T_shift T_param T_eval : Finset F}
    (hshift : R * (r - 1) = 0 ∨ R * (r - 1) < T_shift.card)
    (hparam : n ^ R ≤ T_param.card)
    (heval : r * d < T_eval.card)
    (T : Finset (Fin n →₀ ℕ))
    (hT : n ^ (R * (r - 1)) * (T_shift.card + 1) ^ (R * (r - 1)) *
      T_param.card * T_eval.card ^ R < T.card) :
    ∃ f : MvPolynomial (Fin n) F,
      f ≠ 0 ∧ f.support ⊆ T ∧ f ∉ BoundedAlgRankDepthFourSet F n r R m d := by
  classical
  obtain ⟨hhit, hcard⟩ :=
    isHittingSet_bmsFiniteFieldHittingSet (F := F) (p := p) (n := n) (r := r) (R := R) (m := m)
      (d := d) hn hr hp hshift hparam heval
  exact hhit.exists_notMem T (lt_of_le_of_lt hcard hT)

end Cslib.Circuits.Arithmetic

/-! ## §5. Certified Unit-Word `WordRAM` Modular Exponentiation -/

namespace Cslib.Algorithms.WordRAM.BMSModPow

open Cslib.WordRAM Turing.MultiTapeTM

/-- Input record for the unit-word modular binary-exponentiation kernel `powMod modulus base exp`
used to evaluate finite-field Kronecker powers `s ^ (i * n ^ j) % p` in
`O(max(log p, R log n))`-bit machine words without `Θ(n ^ R log s)`-bit integer blowup. -/
@[ext]
structure ModPowInput where
  /-- Base `s`. -/
  base : ℕ
  /-- Exponent `e`. -/
  exp : ℕ
  /-- Modulus `m`. -/
  modulus : ℕ

/-- Encode `ModPowInput` as the three-word input list `[base, exp, modulus]` on `WordRAM`. -/
@[expose] def encodeModPow (_ : ℕ) (x : ModPowInput) : List ℕ :=
  [x.base, x.exp, x.modulus]

/-- Canonical `Basis.standard` structured `WordRAM` program computing
`Turing.MultiTapeTM.powMod x.modulus x.base x.exp` (returning `1` at `modulus = 0`, and
`x.base ^ x.exp % x.modulus` for `1 ≤ modulus`) by binary square-and-multiply in
`O(log (x.exp + 2))` unit-cost instructions whenever `x.modulus ^ 2 < 2 ^ w` (zero overflow). -/
@[expose] def modPowCode : Code .standard 8 :=
  let rBase : Fin 8 := 0
  let rExp : Fin 8 := 1
  let rMod : Fin 8 := 2
  let rAcc : Fin 8 := 3
  let rZero : Fin 8 := 4
  let rOne : Fin 8 := 5
  let rTwo : Fin 8 := 6
  let rBit : Fin 8 := 7
  ram[
    rBase ← #1; rBase ← *rBase;
    rExp ← #2; rExp ← *rExp;
    rMod ← #3; rMod ← *rMod;
    rZero ← #0;
    rOne ← #1;
    rTwo ← #2;
    if rMod = rZero then [
      rAcc ← #1
    ] else [
      rAcc ← #1;
      rAcc ← rAcc % rMod;
      rBase ← rBase % rMod;
      while rZero < rExp do [
        rBit ← rExp % rTwo;
        if rBit = rOne then [
          rAcc ← rAcc * rBase;
          rAcc ← rAcc % rMod
        ] else [
          rBit ← rBit
        ];
        rBase ← rBase * rBase;
        rBase ← rBase % rMod;
        rExp ← rExp / rTwo
      ]
    ];
    rBase ← rAcc
  ]

private theorem modPowCode_execWithin (x : ModPowInput) (w : ℕ)
    (hmod_sq : x.modulus ^ 2 < 2 ^ w) (hin : InputFits w (encodeModPow w x)) :
    ∃ y, ExecWithin w modPowCode (.init (encodeModPow w x)) y
      (32 * (Nat.log 2 x.exp + 2) - 1) ∧
      y.regs 0 = powMod x.modulus x.base x.exp := by
  have hfits3 : Fits w 3 := hin.1
  have hfitsBase : Fits w x.base := hin.2 x.base (by simp [encodeModPow])
  have hfitsExp : Fits w x.exp := hin.2 x.exp (by simp [encodeModPow])
  have hfitsMod : Fits w x.modulus := hin.2 x.modulus (by simp [encodeModPow])
  have hfits0 : Fits w 0 := fits_zero w
  have hfits1 : Fits w 1 := lt_trans (by omega) hfits3
  have hfits2 : Fits w 2 := lt_trans (by omega) hfits3
  have hmem1 : (Data.init (encodeModPow w x) : Data 8).mem 1 = x.base := rfl
  have hmem2 : (Data.init (encodeModPow w x) : Data 8).mem 2 = x.exp := rfl
  have hmem3 : (Data.init (encodeModPow w x) : Data 8).mem 3 = x.modulus := rfl
  let rBase : Fin 8 := 0
  let rExp : Fin 8 := 1
  let rMod : Fin 8 := 2
  let rAcc : Fin 8 := 3
  let rZero : Fin 8 := 4
  let rOne : Fin 8 := 5
  let rTwo : Fin 8 := 6
  let rBit : Fin 8 := 7
  unfold modPowCode
  apply WP.exists_execWithin
  wram_exec [hmem1, hmem2, hmem3, hfits0, hfits1, hfits2, hfits3]
  · -- Case `x.modulus = 0`: returns `1 = powMod 0 x.base x.exp`.
    unfold powMod
    rw [ite_eq_left (by omega)]
    wram_simp
  · -- Case `1 ≤ x.modulus`: execute the binary square-and-multiply loop.
    have hm_pos : 0 < x.modulus := Nat.pos_of_ne_zero (by omega)
    have h1m_lt : 1 % x.modulus < x.modulus := Nat.mod_lt 1 hm_pos
    have hbm_lt : x.base % x.modulus < x.modulus := Nat.mod_lt _ hm_pos
    let I (d : Data 8) : Prop :=
      d.regs 2 = x.modulus ∧ d.regs 4 = 0 ∧ d.regs 5 = 1 ∧ d.regs 6 = 2 ∧
      d.regs 3 < x.modulus ∧ d.regs 0 < x.modulus ∧ d.regs 1 < 2 ^ w ∧
      (d.regs 3 * d.regs 0 ^ d.regs 1) % x.modulus = x.base ^ x.exp % x.modulus
    let μ (d : Data 8) : ℕ := if d.regs 1 = 0 then 0 else Nat.log 2 (d.regs 1) + 1
    refine WP.name fun d0 hd0 => ?_
    have hloop : ∃ z, ExecWithin w
        (.loop (.lt 4 1) ram[
          rBit ← rExp % rTwo;
          if rBit = rOne then [
            rAcc ← rAcc * rBase;
            rAcc ← rAcc % rMod
          ] else [
            rBit ← rBit
          ];
          rBase ← rBase * rBase;
          rBase ← rBase % rMod;
          rExp ← rExp / rTwo
        ])
        d0 z (μ d0 * (7 + 2) + 2) ∧ I z ∧ ¬ (Cond.lt 4 1).Holds z := by
      refine ExecWithin.loop_invariant I μ (T := 7) ?_ ?_
      · -- Loop body preserves `I` and strictly decreases `μ` within `7` instructions.
        intro d hd hcond
        obtain ⟨hdm, hd0', hd1, hd2, hdacc, hdbase, hde_fit, hinv⟩ := hd
        have he_pos : 0 < d.regs 1 := by
          have : d.regs 4 < d.regs 1 := hcond
          omega
        have hfits_bit : Fits w (d.regs 1 % 2) :=
          lt_trans (Nat.mod_lt _ (by decide : 0 < 2)) hfits2
        have hfits_bb : Fits w (d.regs 0 * d.regs 0) := by
          change d.regs 0 * d.regs 0 < 2 ^ w
          calc d.regs 0 * d.regs 0 < x.modulus * x.modulus := Nat.mul_lt_mul'' hdbase hdbase
            _ = x.modulus ^ 2 := (sq x.modulus).symm
            _ < 2 ^ w := hmod_sq
        have hfits_bbm : Fits w (d.regs 0 * d.regs 0 % x.modulus) :=
          lt_trans (Nat.mod_lt _ hm_pos) hfitsMod
        have hfits_half : Fits w (d.regs 1 / 2) :=
          lt_of_le_of_lt (Nat.div_le_self _ _) hde_fit
        have hμ_lt : (if d.regs 1 / 2 = 0 then 0 else Nat.log 2 (d.regs 1 / 2) + 1) < μ d := by
          dsimp only [μ]
          rw [ite_eq_right (show d.regs 1 ≠ 0 by omega)]
          by_cases he2 : d.regs 1 < 2
          · have hdiv0 : d.regs 1 / 2 = 0 := Nat.div_eq_of_lt he2
            rw [ite_eq_left hdiv0]
            omega
          · have hge2 : 2 ≤ d.regs 1 := by omega
            have hdiv_pos : 0 < d.regs 1 / 2 := Nat.div_pos hge2 (by decide)
            rw [ite_eq_right (show d.regs 1 / 2 ≠ 0 by omega)]
            have hlog : Nat.log 2 (d.regs 1) = Nat.log 2 (d.regs 1 / 2) + 1 :=
              Nat.log_of_one_lt_of_le (by decide) hge2
            omega
        have hfits_ab : Fits w (d.regs 3 * d.regs 0) := by
          change d.regs 3 * d.regs 0 < 2 ^ w
          calc d.regs 3 * d.regs 0 < x.modulus * x.modulus := Nat.mul_lt_mul'' hdacc hdbase
            _ = x.modulus ^ 2 := (sq x.modulus).symm
            _ < 2 ^ w := hmod_sq
        have hfits_abm : Fits w (d.regs 3 * d.regs 0 % x.modulus) :=
          lt_trans (Nat.mod_lt _ hm_pos) hfitsMod
        apply WP.exists_execWithin
        dsimp only [rBase, rExp, rMod, rAcc, rZero, rOne, rTwo, rBit]
        wram_exec [hdm, hd0', hd1, hd2, hfits_bit, hfits_ab, hfits_abm, hfits_bb, hfits_bbm,
          hfits_half]
        · -- Odd exponent (`d.regs 1 % 2 = 1`).
          refine ⟨?_, ?_⟩
          · dsimp only [I]
            wram_simp [hdm, hd0', hd1, hd2]
            refine ⟨Nat.mod_lt _ hm_pos, Nat.mod_lt _ hm_pos, hfits_half, ?_⟩
            have hdivmod : 2 * (d.regs 1 / 2) + 1 = d.regs 1 := by omega
            calc ((d.regs 3 * d.regs 0 % x.modulus) *
                    (d.regs 0 * d.regs 0 % x.modulus) ^ (d.regs 1 / 2)) % x.modulus
                = (((d.regs 3 * d.regs 0 % x.modulus) % x.modulus) *
                    (((d.regs 0 * d.regs 0 % x.modulus) ^ (d.regs 1 / 2)) % x.modulus)) %
                    x.modulus :=
                  Nat.mul_mod _ _ _
              _ = ((d.regs 3 * d.regs 0 % x.modulus) *
                    ((d.regs 0 * d.regs 0) ^ (d.regs 1 / 2) % x.modulus)) % x.modulus := by
                  rw [Nat.mod_mod, ← Nat.pow_mod]
              _ = ((d.regs 3 * d.regs 0) * (d.regs 0 * d.regs 0) ^ (d.regs 1 / 2)) % x.modulus :=
                  (Nat.mul_mod _ _ _).symm
              _ = (d.regs 3 * d.regs 0 ^ (2 * (d.regs 1 / 2) + 1)) % x.modulus := by
                  congr 1
                  rw [← sq (d.regs 0), ← pow_mul, pow_succ]
                  ring
              _ = x.base ^ x.exp % x.modulus := by rw [hdivmod, hinv]
          · dsimp only [μ]
            wram_simp
            exact hμ_lt
        · -- Even exponent (`d.regs 1 % 2 = 0`).
          refine ⟨?_, ?_⟩
          · dsimp only [I]
            wram_simp [hdm, hd0', hd1, hd2]
            refine ⟨hdacc, Nat.mod_lt _ hm_pos, hfits_half, ?_⟩
            have hdivmod : 2 * (d.regs 1 / 2) = d.regs 1 := by omega
            calc (d.regs 3 * (d.regs 0 * d.regs 0 % x.modulus) ^ (d.regs 1 / 2)) % x.modulus
                = ((d.regs 3 % x.modulus) *
                    (((d.regs 0 * d.regs 0 % x.modulus) ^ (d.regs 1 / 2)) % x.modulus)) %
                    x.modulus :=
                  Nat.mul_mod _ _ _
              _ = ((d.regs 3 % x.modulus) *
                    ((d.regs 0 * d.regs 0) ^ (d.regs 1 / 2) % x.modulus)) % x.modulus := by
                  rw [← Nat.pow_mod]
              _ = (d.regs 3 * (d.regs 0 * d.regs 0) ^ (d.regs 1 / 2)) % x.modulus :=
                  (Nat.mul_mod _ _ _).symm
              _ = (d.regs 3 * d.regs 0 ^ (2 * (d.regs 1 / 2))) % x.modulus := by
                  congr 1
                  rw [← sq (d.regs 0), ← pow_mul]
              _ = x.base ^ x.exp % x.modulus := by rw [hdivmod, hinv]
          · dsimp only [μ]
            wram_simp
            exact hμ_lt
      · -- Initial loop invariant holds.
        subst hd0
        dsimp only [I]
        wram_simp
        refine ⟨h1m_lt, hbm_lt, hfitsExp, ?_⟩
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, one_mul]
    obtain ⟨z, hz_exec, hz_I, hz_exit⟩ := hloop
    refine WP.of_execWithin hz_exec ?_
    wram_exec
    refine ⟨?_, ?_⟩
    · have hμ_le : μ d0 ≤ Nat.log 2 x.exp + 1 := by
        subst hd0
        dsimp only [μ]
        wram_simp
        split_ifs <;> omega
      omega
    · have he0 : z.regs 1 = 0 := by
        have : ¬ z.regs 4 < z.regs 1 := hz_exit
        omega
      have hres : z.regs 3 = x.base ^ x.exp % x.modulus := by
        obtain ⟨_, _, _, _, hz_acc, _, _, hinv⟩ := hz_I
        rw [he0, pow_zero, mul_one, Nat.mod_eq_of_lt hz_acc] at hinv
        exact hinv
      rw [powMod_of_ne_zero (by omega)]
      wram_simp [hres]

/-- **Certified `WordRAM` runtime & correctness:** `modPowCode.program 0` computes
`Turing.MultiTapeTM.powMod x.modulus x.base x.exp` (`x.base ^ x.exp % x.modulus` for `1 ≤ modulus`,
and `1` for `modulus = 0`) within `32 * (Nat.log 2 x.exp + 2)` unit-cost instructions at every
word width `w` with `x.modulus ^ 2 < 2 ^ w`. -/
theorem modPow_computesInTime :
    (modPowCode.program 0).ComputesInTime encodeModPow
      (fun x _ => 32 * (Nat.log 2 x.exp + 2))
      (fun x w => x.modulus ^ 2 < 2 ^ w)
      (fun x => powMod x.modulus x.base x.exp) :=
  (modPowCode.computesInTime_program 0
    (encode := encodeModPow)
    (time := fun x _ => 32 * (Nat.log 2 x.exp + 2) - 1)
    (allowed := fun x w => x.modulus ^ 2 < 2 ^ w)
    (f := fun x => powMod x.modulus x.base x.exp)
    fun x w hw hin => modPowCode_execWithin x w hw hin).mono
      (fun _ _ => by omega) (fun _ _ h => h)

/-- **BMS Kronecker coordinate evaluation in `O(R * log n)` instructions on
`O(max(log p, R log n))`-bit words:** at any modulus `p ≥ 1` and width `w` fitting both
`p ^ 2 < 2 ^ w` and the input triple `[s, i.val * n ^ j.val, p]` (`w = Ω(max(log p, R log n))`),
`modPowCode.program 0` computes the residue representing `(s : ZMod p) ^ (i.val * n ^ j.val)` in
`bmsFieldPoint` within `32 * ((R + 1) * (Nat.log 2 n + 1) + 2)` unit-cost instructions. -/
theorem modPow_computesInTime_bmsKronecker {n R p s w : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    (i : Fin n) (j : Fin R) (hfit_sq : p ^ 2 < 2 ^ w)
    (hin : InputFits w [s, i.val * n ^ j.val, p]) :
    ∃ steps,
      Executes w (modPowCode.program 0) (.init [s, i.val * n ^ j.val, p])
        (s ^ (i.val * n ^ j.val) % p) steps ∧
      steps ≤ 32 * ((R + 1) * (Nat.log 2 n + 1) + 2) ∧
      ((s ^ (i.val * n ^ j.val) % p : ℕ) : ZMod p) = (s : ZMod p) ^ (i.val * n ^ j.val) := by
  let inp : ModPowInput := ⟨s, i.val * n ^ j.val, p⟩
  obtain ⟨steps, hexec, hsteps⟩ := modPow_computesInTime inp w hfit_sq hin
  have hlog : Nat.log 2 (i.val * n ^ j.val) ≤ (R + 1) * (Nat.log 2 n + 1) := by
    have hlt_n : i.val * n ^ j.val < n ^ R := by
      calc i.val * n ^ j.val < n * n ^ j.val :=
            Nat.mul_lt_mul_of_pos_right i.isLt (Nat.pow_pos hn)
        _ = n ^ (j.val + 1) := (pow_succ' n j.val).symm
        _ ≤ n ^ R := Nat.pow_le_pow_right hn j.isLt
    have hn_lt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have hlt_pow : i.val * n ^ j.val < 2 ^ (R * (Nat.log 2 n + 1)) := by
      calc i.val * n ^ j.val < n ^ R := hlt_n
        _ ≤ (2 ^ (Nat.log 2 n + 1)) ^ R := Nat.pow_le_pow_left (le_of_lt hn_lt) R
        _ = 2 ^ (R * (Nat.log 2 n + 1)) := by rw [← pow_mul, mul_comm]
    have hlog_le : Nat.log 2 (i.val * n ^ j.val) ≤ R * (Nat.log 2 n + 1) := by
      by_cases h0 : i.val * n ^ j.val = 0
      · rw [h0, Nat.log_zero_right]; exact Nat.zero_le _
      · exact le_of_lt (Nat.log_lt_of_lt_pow h0 hlt_pow)
    calc Nat.log 2 (i.val * n ^ j.val) ≤ R * (Nat.log 2 n + 1) := hlog_le
      _ ≤ (R + 1) * (Nat.log 2 n + 1) := Nat.mul_le_mul_right _ (Nat.le_succ R)
  have hpow : powMod inp.modulus inp.base inp.exp = s ^ (i.val * n ^ j.val) % p :=
    powMod_of_ne_zero (Nat.ne_of_gt hp) _ _
  have hsteps_le : steps ≤ 32 * ((R + 1) * (Nat.log 2 n + 1) + 2) :=
    hsteps.trans (Nat.mul_le_mul_left 32 (Nat.add_le_add_right hlog 2))
  refine ⟨steps, hpow ▸ hexec, hsteps_le, ?_⟩
  rw [ZMod.natCast_mod, Nat.cast_pow]

end Cslib.Algorithms.WordRAM.BMSModPow
